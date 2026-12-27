#!/usr/bin/env python3
"""
Snow Check: snow and avalanche warning signs for the Crater Lake, Mt. McLoughlin,
Brown Mountain and Mt. Shasta areas.

THIS IS NOT AN AVALANCHE FORECAST. It gathers public data and flags known warning
signs. It cannot see weak layers, bonding, or the slope you are standing on.
"No flags" never means "safe".

Run:        python snow_check.py
Fake data:  python snow_check.py --demo      (to see the page without internet)
Options:    --out FILE.html   --no-open

Needs Python 3.9 or newer. Nothing else to install.
"""
import argparse
import functools
import html
import json
import math
import ssl
import statistics
import sys
import urllib.parse
import urllib.request
import webbrowser
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timedelta, timezone
from pathlib import Path

# ---------------------------------------------------------------- SETTINGS
# Add or change places here:
# (area, name, latitude, longitude, low elevation ft, high elevation ft)
# Locations are approximate. They pick the weather grid square and nearby
# stations; do not navigate with them.
SPOTS = [
    ("Crater Lake", "Applegate Peak", 42.8998, -122.1050, 6500, 8126),
    ("Crater Lake", "Garfield Peak", 42.9040, -122.1233, 7100, 8054),
    ("Crater Lake", "Sun Notch / Dutton Ridge", 42.8960, -122.0900, 6500, 8147),
    ("Crater Lake", "The Watchman", 42.9426, -122.1714, 7100, 8013),
    ("Crater Lake", "Hillman Peak", 42.9518, -122.1693, 7100, 8151),
    ("Crater Lake", "Mount Scott", 42.9230, -122.0160, 7000, 8929),
    ("Crater Lake", "Union Peak", 42.8311, -122.2233, 6200, 7709),
    ("Southern Cascades", "Mt. McLoughlin", 42.4445, -122.3160, 5600, 9493),
    ("Southern Cascades", "Brown Mountain", 42.3634, -122.2714, 5000, 7344),
    ("Mt. Shasta", "Avalanche Gulch / Bunny Flat", 41.3850, -122.2150, 6950, 12000),
    ("Mt. Shasta", "Green Butte / Old Ski Bowl", 41.3750, -122.1980, 7000, 10200),
    ("Mt. Shasta", "Hidden Valley / Cascade Gulch", 41.4050, -122.2300, 7000, 11000),
    ("Mt. Shasta", "Castle Lake area", 41.2250, -122.3830, 5400, 6500),
]

# Rules of thumb, not safety cutoffs.
SWE_WATCH, SWE_STRONG = 0.5, 1.0        # inches of water gained in 24 h
SWE_72H = 2.0                           # inches of water gained in 72 h
SNOW_WATCH, SNOW_STRONG = 6, 12         # inches of new snow in 24 h
WIND_MPH = 15                           # sustained wind that can move snow
GUST_MPH = 40                           # gusts strong enough to flag alone
PAST_WIND_HOURS = 48                    # how far back to check measured wind
WIND_STATION_DROP_FT = 1500             # skip wind stations further than this below a spot
FACET_DAYS = 7                          # days of weak-layer weather before flagging
WARM_RISE_F = 15                        # 24 h rise that ends above freezing
RAIN_IN = 0.2                           # inches of rain on snow
MAX_STATION_MILES = 25
STATIONS_PER_SPOT = 2
STALE_HOURS = 6

AWDB = "https://wcc.sc.egov.usda.gov/awdbRestApi/services/v1"
NWS = "https://api.weather.gov"
AVY = "https://api.avalanche.org/v2/public/products/map-layer"
PST = timezone(timedelta(hours=-8))     # SNOTEL reports in standard time
OBS_LINKS = [
    ("Southern Oregon observations", "https://www.oregonsnow.org/observations/#/view/observations"),
    ("Mount Shasta Avalanche Center", "https://www.shastaavalanche.org/"),
    ("Avalanche.org map", "https://avalanche.org/"),
]
SPORTS = {
    "Ski / splitboard touring": "Compare the wind-loaded aspects with your planned descent AND your "
        "skin track. Look for recent slides, shooting cracks and collapsing before committing.",
    "Snowmobiling": "You cover ground fast and can cross into different snow quickly. One rider at a "
        "time on or below steep slopes, and never park in a runout. Check closures: machines are "
        "restricted in the national park and in wilderness.",
    "Snowshoeing": "The danger is usually above you. Check whether the trail crosses under slopes "
        "steeper than 30 degrees, open gullies, or corniced rims, even if the trail is flat.",
}


# ---------------------------------------------------------------- HELPERS
def make_ssl_context():
    """Normal certificate checking, plus the certifi list if it is installed."""
    ctx = ssl.create_default_context()
    try:
        import certifi
        ctx.load_verify_locations(certifi.where())
    except (ImportError, OSError):
        pass
    return ctx


SSL_CONTEXT = make_ssl_context()


def get_json(url):
    req = urllib.request.Request(url, headers={
        "User-Agent": "snow-check/1.0 (personal snow conditions script)",
        "Accept": "application/geo+json, application/json"})
    last = None
    for _ in range(2):
        try:
            with urllib.request.urlopen(req, timeout=40, context=SSL_CONTEXT) as r:
                return json.load(r)
        except Exception as e:          # reported on the page as missing data
            last = e
    raise RuntimeError(f"{type(last).__name__}: {last}")


def miles(a, b, c, d):
    p1, p2 = math.radians(a), math.radians(c)
    h = (math.sin((p2 - p1) / 2) ** 2
         + math.cos(p1) * math.cos(p2) * math.sin(math.radians(d - b) / 2) ** 2)
    return 3958.8 * 2 * math.asin(math.sqrt(h))


def compass(deg):
    return ["N", "NE", "E", "SE", "S", "SW", "W", "NW"][round(deg / 45) % 8]


def wind_summary(winds):
    """winds: list of (mph, degrees it blows from). Averages the strong hours."""
    strong = [w for w in winds if w[0] >= WIND_MPH]
    use = strong or winds
    x = sum(s * math.sin(math.radians(w)) for s, w in use)
    y = sum(s * math.cos(math.radians(w)) for s, w in use)
    frm = math.degrees(math.atan2(x, y)) % 360
    total = sum(s for s, _ in use)
    steady = total > 0 and math.hypot(x, y) / total >= 0.6
    return {"from": compass(frm) if steady else "shifting", "windy_hours": len(strong),
            "lee": " / ".join(compass(frm + 180 + o) for o in (-45, 0, 45)) if steady
            else "several different"}


def in_ring(x, y, ring):
    hit, j = False, len(ring) - 1
    for i in range(len(ring)):
        xi, yi, xj, yj = ring[i][0], ring[i][1], ring[j][0], ring[j][1]
        if (yi > y) != (yj > y) and x < (xj - xi) * (y - yi) / (yj - yi) + xi:
            hit = not hit
        j = i
    return hit


def in_geometry(x, y, geom):
    if not geom:
        return False
    polys = {"Polygon": [geom.get("coordinates")],
             "MultiPolygon": geom.get("coordinates")}.get(geom.get("type"), [])
    return any(p and in_ring(x, y, p[0]) and not any(in_ring(x, y, h) for h in p[1:])
               for p in polys)


# ---------------------------------------------------------------- SNOTEL
def load_stations():
    out = []
    for state in ("OR", "CA"):
        q = urllib.parse.urlencode({"stationTriplets": f"*:{state}:SNTL", "activeOnly": "true"})
        out += get_json(f"{AWDB}/stations?{q}")
    return out


def load_snotel(triplets, now):
    q = urllib.parse.urlencode({
        "stationTriplets": ",".join(triplets), "elements": "WTEQ,SNWD,TOBS,PREC",
        "duration": "HOURLY",
        "beginDate": (now - timedelta(days=4)).astimezone(PST).strftime("%Y-%m-%d"),
        "endDate": (now + timedelta(days=1)).astimezone(PST).strftime("%Y-%m-%d")})
    result = {}
    for st in get_json(f"{AWDB}/data?{q}"):
        series = {}
        for el in st.get("data", []):
            pts = []
            for v in el.get("values", []):
                if v.get("value") is None:
                    continue
                t = datetime.strptime(v["date"][:16], "%Y-%m-%d %H:%M").replace(tzinfo=PST)
                if t <= now + timedelta(hours=1):
                    pts.append((t, float(v["value"])))
            series[el["stationElement"]["elementCode"]] = sorted(pts)
        result[st["stationTriplet"]] = series
    return result


def load_weak_layer_days(triplets, now):
    """Days in the last 30 cold and shallow enough to grow weak, sugary snow.

    Rule of thumb: average temperature gradient through the snow of 10 C per meter or
    more, assuming the ground is at 0 C and the snow surface matches the air."""
    q = urllib.parse.urlencode({
        "stationTriplets": ",".join(triplets), "elements": "SNWD,TAVG", "duration": "DAILY",
        "beginDate": (now - timedelta(days=30)).astimezone(PST).strftime("%Y-%m-%d"),
        "endDate": now.astimezone(PST).strftime("%Y-%m-%d")})
    out = {}
    for st in get_json(f"{AWDB}/data?{q}"):
        el = {x["stationElement"]["elementCode"]:
              {v["date"][:10]: v["value"] for v in x.get("values", []) if v.get("value") is not None}
              for x in st.get("data", [])}
        depth, temp = el.get("SNWD", {}), el.get("TAVG", {})
        days = depth.keys() & temp.keys()
        if len(days) >= 20:
            out[st["stationTriplet"]] = sum(
                1 for d in days if depth[d] >= 8
                and (32 - temp[d]) * 5 / 9 / (depth[d] * 0.0254) >= 10)
    return out


def around(pts, t, hours=2):
    """Median within +/- hours of t. Smooths single-reading sensor spikes."""
    vals = [v for (when, v) in pts if abs((when - t).total_seconds()) <= hours * 3600]
    return statistics.median(vals) if vals else None


def analyze_station(series, now):
    swe = series.get("WTEQ", [])
    fresh = lambda p: bool(p) and (now - p[-1][0]) <= timedelta(hours=STALE_HOURS)
    r = {"fresh": fresh(swe), "last": swe[-1][0] if swe else None}

    def change(pts, hours):
        if not fresh(pts):
            return None
        end = pts[-1][0]
        a, b = around(pts, end - timedelta(hours=hours)), around(pts, end)
        return None if a is None or b is None else round(b - a, 1)

    depth, temp, prec = (series.get(k, []) for k in ("SNWD", "TOBS", "PREC"))
    r["swe"] = swe[-1][1] if fresh(swe) else None
    r["depth"] = around(depth, depth[-1][0]) if fresh(depth) else None
    r["temp"] = temp[-1][1] if fresh(temp) else None
    for h in (24, 48, 72):
        r[f"swe{h}"] = change(swe, h)
    r["depth24"] = change(depth, 24)

    r["max24"] = r["prevmax"] = None
    if fresh(temp):
        end = temp[-1][0]
        a = [v for t, v in temp if end - timedelta(hours=24) < t <= end]
        b = [v for t, v in temp if end - timedelta(hours=48) < t <= end - timedelta(hours=24)]
        r["max24"] = max(a) if len(a) >= 18 else None
        r["prevmax"] = max(b) if len(b) >= 18 else None

    # Likely rain: precipitation in 6-hour blocks averaging 34 F or warmer
    r["rain48"] = None
    if fresh(temp) and fresh(prec):
        end, rain, complete = prec[-1][0], 0.0, True
        for k in range(8):
            t1 = end - timedelta(hours=6 * k)
            t0 = t1 - timedelta(hours=6)
            p0, p1 = around(prec, t0, 1), around(prec, t1, 1)
            temps = [v for t, v in temp if t0 <= t <= t1]
            if p0 is None or p1 is None or not temps:
                complete = False
            elif statistics.mean(temps) >= 34:
                rain += max(0, p1 - p0)
        rain = round(rain, 1)
        # An incomplete record can prove rain, but cannot rule it out
        r["rain48"] = rain if complete or rain >= RAIN_IN else None
    return r


# ---------------------------------------------------------------- WEATHER SERVICE
def parse_period(s):
    start, dur = s.split("/")
    days, _, clock = dur[1:].partition("T")
    hours = int(days[:-1]) * 24 if days else 0
    num = ""
    for ch in clock:
        if ch.isdigit():
            num += ch
        else:
            hours += int(num) * {"H": 1, "M": 1 / 60, "S": 1 / 3600}[ch]
            num = ""
    t = datetime.fromisoformat(start.replace("Z", "+00:00"))
    return t, t + timedelta(hours=hours)


def load_weather(lat, lon):
    pt = get_json(f"{NWS}/points/{round(lat, 4)},{round(lon, 4)}")
    return get_json(pt["properties"]["forecastGridData"])["properties"], pt["properties"]


@functools.lru_cache(maxsize=None)
def load_observations(station_id, start):
    q = urllib.parse.urlencode({"start": start, "limit": 500})
    return get_json(f"{NWS}/stations/{station_id}/observations?{q}")


def hourly_wind(obs, now):
    """Average readings into hours: list of (mph, degrees), plus the top gust."""
    def mph(q):
        if not q or q.get("value") is None or q.get("qualityControl") in ("X", "Q"):
            return None
        return q["value"] * (2.237 if "m_s-1" in q.get("unitCode", "") else 1 / 1.609)
    bins, gusts = {}, []
    for f in obs.get("features", []):
        p = f["properties"]
        age = (now - datetime.fromisoformat(p["timestamp"].replace("Z", "+00:00"))).total_seconds() / 3600
        if not 0 <= age < PAST_WIND_HOURS:
            continue
        speed, gust = mph(p.get("windSpeed")), mph(p.get("windGust"))
        deg = (p.get("windDirection") or {}).get("value")
        if speed is not None and (deg is not None or speed < 1):
            bins.setdefault(int(age), []).append((speed, deg or 0))
        if gust is not None:
            gusts.append(gust)
    hours = []
    for vals in bins.values():
        x = sum(v * math.sin(math.radians(d)) for v, d in vals)
        y = sum(v * math.cos(math.radians(d)) for v, d in vals)
        hours.append((sum(v for v, _ in vals) / len(vals), math.degrees(math.atan2(x, y)) % 360))
    return hours, max(gusts) if gusts else None


def load_past_wind(spot, stations_url, now):
    """Up to two nearby stations that are not far below the spot."""
    found = []
    for f in get_json(stations_url).get("features", []):
        p, (lon, lat) = f["properties"], f["geometry"]["coordinates"][:2]
        elev = (p.get("elevation") or {}).get("value")
        dist = miles(spot[2], spot[3], lat, lon)
        if elev is not None and dist <= MAX_STATION_MILES \
                and elev * 3.281 >= spot[4] - WIND_STATION_DROP_FT:
            found.append((dist, p["stationIdentifier"], p.get("name") or "", elev * 3.281))
    start = (now - timedelta(hours=PAST_WIND_HOURS)).strftime("%Y-%m-%dT%H:00:00Z")
    out, failed = [], None
    for dist, sid, name, elev in sorted(found)[:5]:
        try:
            hours, gust = hourly_wind(load_observations(sid, start), now)
        except Exception as ex:
            failed = ex
            continue
        if len(hours) >= 6:
            out.append({"name": f"{name} ({sid})", "dist": dist, "elev": elev, "hours": len(hours),
                        "max": max(s for s, _ in hours), "gust": gust, **wind_summary(hours)})
        if len(out) == 2:
            break
    if not out and failed:
        raise RuntimeError(failed)
    return out


def load_alerts(lat, lon):
    data = get_json(f"{NWS}/alerts/active?point={round(lat, 4)},{round(lon, 4)}")
    return [(p.get("event") or "Alert", p.get("headline") or "")
            for p in (f["properties"] for f in data.get("features", []))]


def analyze_weather(p, now):
    def periods(key):
        out = []
        for v in (p.get(key) or {}).get("values", []):
            if v.get("value") is not None:
                out.append((*parse_period(v["validTime"]), float(v["value"])))
        return out

    def covered(key, a, b):
        """True only when the forecast has values for nearly all of a..b."""
        got = sum(max(0, (min(e, b) - max(s, a)).total_seconds()) for s, e, _ in periods(key))
        return got >= 0.9 * (b - a).total_seconds()

    def total(key, a, b):
        if not covered(key, a, b):
            return None
        return sum(v * max(0, (min(e, b) - max(s, a)).total_seconds()) / (e - s).total_seconds()
                   for s, e, v in periods(key) if e > s)

    def at(key, t):
        return next((v for s, e, v in periods(key) if s <= t < e), None)

    def conv(x, f, nd=0):
        return None if x is None else round(f(x), nd)

    f_ = lambda c: c * 9 / 5 + 32
    r = {}
    for d in (1, 2, 3):
        a, b = now + timedelta(days=d - 1), now + timedelta(days=d)
        steps = [a + timedelta(hours=h) for h in range(24)]
        temps = [x for x in (at("temperature", t) for t in steps) if x is not None]
        winds = [(at("windSpeed", t), at("windDirection", t)) for t in steps]
        winds = [(s / 1.609, w) for s, w in winds if s is not None and w is not None]
        levels = [x * 3.281 for x in (at("snowLevel", t) for t in steps) if x is not None]
        day = {
            "snow": conv(total("snowfallAmount", a, b), lambda x: x / 25.4, 1),
            "water": conv(total("quantitativePrecipitation", a, b), lambda x: x / 25.4, 2),
            "tmax": conv(max(temps), f_) if len(temps) >= 20 else None,
            "tmin": conv(min(temps), f_) if len(temps) >= 20 else None,
            "gust": None, "wind": None, "from": None, "lee": None, "windy_hours": None,
            "snowlevel": round(max(levels), -2) if len(levels) >= 20 else None}
        if len(winds) >= 20:
            day.update(wind=round(max(s for s, _ in winds)), **wind_summary(winds))
        gusts = [x / 1.609 for x in (at("windGust", t) for t in steps) if x is not None]
        if len(gusts) >= 20:
            day["gust"] = round(max(gusts))
        r[d] = day
    elev = (p.get("elevation") or {}).get("value")
    r["elev"] = conv(elev, lambda m: m * 3.281)
    return r


# ---------------------------------------------------------------- OFFICIAL FORECAST
def official(layer, lat, lon, now):
    for f in layer.get("features", []):
        if not in_geometry(lon, lat, f.get("geometry")):
            continue
        p = f["properties"]
        out = {"zone": p.get("name"), "center": p.get("center"), "link": p.get("link"),
               "advice": p.get("travel_advice"), "level": None, "end": p.get("end_date"),
               "status": "none"}
        level = p.get("danger_level")
        if p.get("off_season") or level is None or level < 1:
            return out
        try:
            end = datetime.fromisoformat(p["end_date"].replace("Z", "+00:00"))
            if end.tzinfo is None:
                end = end.replace(tzinfo=PST)   # both local centers use Pacific time
            current = end > now
        except (KeyError, TypeError, ValueError, AttributeError):
            current = False
        out.update(level=level, danger=p.get("danger"), status="current" if current else "expired")
        return out
    return None


# ---------------------------------------------------------------- WARNING SIGNS
def find_flags(spot, stations, wx, wx_err, snotel_err, past=None, past_err=None,
               alerts=None, alerts_err=None):
    """Returns (flags, unknowns). Flags are (is_strong, text)."""
    low, high = spot[4], spot[5]
    flags, unknown = [], []

    for event, headline in alerts or []:
        serious = "Avalanche" in event or event.endswith("Warning")
        flags.append((serious, f"National Weather Service: {headline or event}"))
    if alerts is None:
        unknown.append(alerts_err or "Weather Service alerts were not checked.")

    if not stations:
        unknown.append(snotel_err or
                       f"No SNOTEL station within {MAX_STATION_MILES} miles, so recent loading, "
                       "rain and warming on the ground are not measured here.")
    for name, r in stations:
        if not r["fresh"]:
            unknown.append(f"{name}: snow data is missing or more than {STALE_HOURS} hours old.")
            continue
        s24, s72, d24 = r["swe24"], r["swe72"], r["depth24"]
        if s24 is None:
            unknown.append(f"{name}: 24-hour loading could not be calculated.")
        elif s24 >= SWE_WATCH:
            flags.append((s24 >= SWE_STRONG, f"{name}: snowpack gained {s24:.1f} in of water in 24 h."))
        if s72 is None:
            unknown.append(f"{name}: 72-hour loading could not be calculated.")
        elif s72 >= SWE_72H:
            flags.append((True, f"{name}: gained {s72:.1f} in of water in 72 h."))
        if d24 is None:
            unknown.append(f"{name}: 24-hour depth change is not available.")
        elif d24 >= SNOW_WATCH:
            flags.append((d24 >= SNOW_STRONG, f"{name}: depth rose {d24:.0f} in in 24 h."))
        if r["rain48"] is None:
            unknown.append(f"{name}: recent rain could not be checked.")
        elif r["rain48"] >= RAIN_IN and r["swe"]:
            flags.append((True, f"{name}: about {r['rain48']:.1f} in of likely rain on snow in 48 h "
                                "(may have been snow higher up)."))
        if r["max24"] is None or r["prevmax"] is None:
            unknown.append(f"{name}: warming trend could not be checked.")
        elif r["max24"] > 32 and r["max24"] - r["prevmax"] >= WARM_RISE_F:
            flags.append((True, f"{name}: rapid warming, high of {r['max24']:.0f} F after "
                                f"{r['prevmax']:.0f} F the day before."))

        facets = r.get("facet_days")
        if facets is None:
            unknown.append(f"{name}: weak-layer weather in the last 30 days could not be checked.")
        elif facets >= FACET_DAYS:
            flags.append((False, f"{name}: {facets} of the last 30 days were cold with shallow snow. "
                                 "Weak, sugary layers may be buried. Check observations."))

    recent = [r["depth24"] for _, r in stations if r["depth24"] is not None]
    recent_snow = max(recent) if recent else None
    gains = [r["swe72"] for _, r in stations if r["swe72"] is not None]
    if not past:
        unknown.append(past_err or f"No wind station within {MAX_STATION_MILES} miles at a useful "
                                   "elevation, so recent wind loading is unknown.")
    for p in past or []:
        if p["windy_hours"] >= 3:
            loose = (recent_snow or 0) >= 2 or max(gains, default=0) >= 0.3
            note = "" if loose else (" if there was loose snow to move" if gains and recent
                                     else " (amount of loose snow unknown)")
            flags.append((loose and p["max"] >= 25,
                          f"Last {PAST_WIND_HOURS} h at {p['name']}: {p['windy_hours']} hours of strong "
                          f"{p['from']} wind, up to {p['max']:.0f} mph. Likely loaded {p['lee']} slopes{note}."))
        if p["hours"] < PAST_WIND_HOURS * 0.75:
            unknown.append(f"{p['name']}: only {p['hours']} of the last {PAST_WIND_HOURS} hours of wind were reported.")

    if wx is None:
        unknown.append(wx_err or "Weather forecast is not available.")
        return flags, unknown

    for d, label in ((1, "Next 24 h"), (2, "24-48 h"), (3, "48-72 h")):
        w = wx[d]
        missing = [n for k, n in (("snow", "snowfall"), ("water", "precipitation"),
                                  ("wind", "wind"), ("gust", "gusts"), ("tmax", "temperature"),
                                  ("snowlevel", "snow level")) if w[k] is None]
        if missing:
            unknown.append(f"{label}: forecast is missing {', '.join(missing)}.")
        if w["snow"] is not None and w["snow"] >= SNOW_WATCH:
            flags.append((w["snow"] >= SNOW_STRONG, f"{label}: {w['snow']:.0f} in of new snow forecast."))
        if w["water"] is not None and w["water"] >= SWE_STRONG:
            flags.append((True, f"{label}: {w['water']:.1f} in of water forecast (heavy load, snow or rain)."))
        if w["water"] is not None and w["water"] >= RAIN_IN and w["snowlevel"] is not None \
                and w["snowlevel"] > low:
            reach = "to the top" if w["snowlevel"] >= high else f"up to about {w['snowlevel']:.0f} ft"
            flags.append((True, f"{label}: rain possible {reach}."))
        gusty = w["gust"] is not None and w["gust"] >= GUST_MPH
        if w["wind"] is not None and (w["windy_hours"] >= 3 or gusty):
            snow_known = w["snow"] is not None and recent_snow is not None
            has_snow = (w["snow"] or 0) >= 2 or (recent_snow or 0) >= 2
            note = "" if has_snow else (" if there is loose snow to move"
                                        if snow_known else " (amount of loose snow unknown)")
            flags.append((has_snow and (w["wind"] >= 25 or gusty),
                          f"{label}: {w['from']} wind to {w['wind']:.0f} mph"
                          f"{'' if w['gust'] is None else ', gusts to ' + str(w['gust'])}. Likely loading "
                          f"{w['lee']} slopes{note}."))
        if w["tmax"] is not None and w["tmin"] is not None:
            if w["tmin"] > 32:
                flags.append((True, f"{label}: no refreeze, low of {w['tmin']:.0f} F."))
            prev = wx[d - 1]["tmax"] if d > 1 else None
            if prev is not None and w["tmax"] > 32 and w["tmax"] - prev >= WARM_RISE_F:
                flags.append((True, f"{label}: rapid warming to {w['tmax']:.0f} F."))
    return flags, unknown


# ---------------------------------------------------------------- PAGE
CSS = """
:root{--bg:#f4f6f8;--card:#fff;--ink:#17212b;--mut:#566472;--line:#d5dce3;--red:#a61b1b;--redbg:#fdeaea;
--amb:#7a4b00;--ambbg:#fff3d9;--unk:#46308a;--unkbg:#efeafc;--link:#0b5cad}
@media(prefers-color-scheme:dark){:root{--bg:#11171d;--card:#1b242d;--ink:#e8edf2;--mut:#a3b0bd;--line:#33404c;
--red:#ffb0b0;--redbg:#451c1e;--amb:#ffd58a;--ambbg:#40300f;--unk:#cfc2ff;--unkbg:#2c2450;--link:#8cc4ff}}
*{box-sizing:border-box}body{margin:0;background:var(--bg);color:var(--ink);font:16px/1.5 system-ui,sans-serif}
main{max-width:1100px;margin:auto;padding:20px 16px 60px}h1{margin:0;font-size:1.7rem}h2{margin:32px 0 10px}
h3{margin:0;font-size:1.15rem}h4{margin:14px 0 4px;font-size:.95rem}a{color:var(--link)}.mut{color:var(--mut);font-size:.9rem}
.warn,.demo{background:var(--redbg);color:var(--red);padding:12px 14px;border-radius:8px;margin:14px 0}
.demo{font-weight:700;font-size:1.1rem;text-align:center;border:3px dashed}
.grid{display:grid;grid-template-columns:repeat(auto-fill,minmax(min(100%,480px),1fr));gap:14px;align-items:start}
.card{background:var(--card);border:1px solid var(--line);border-radius:10px;padding:16px;min-width:0}
.tag{display:inline-block;padding:3px 9px;border-radius:6px;font-weight:650;font-size:.9rem;margin:8px 0}
.r{background:var(--redbg);color:var(--red)}.a{background:var(--ambbg);color:var(--amb)}
.u{background:var(--unkbg);color:var(--unk)}ul{margin:4px 0;padding-left:20px}
.off{border-left:4px solid var(--line);padding-left:10px;margin:8px 0}
.scroll{overflow-x:auto}table{border-collapse:collapse;width:100%;font-size:.88rem}
th,td{text-align:left;padding:5px 8px 5px 0;border-bottom:1px solid var(--line);vertical-align:top}
summary{cursor:pointer;margin-top:10px;font-weight:600}
"""


def show(v, unit="", nd=1, sign=False):
    if v is None:
        return "unknown"
    return f"{v:{'+' if sign else ''}.{nd}f}{unit}"


def card(spot, near, wx, off, off_err, flags, unknown, past=None, slug=""):
    e = html.escape
    strong = sum(1 for s, _ in flags if s)
    if strong:
        tag = f'<span class="tag r">{strong} strong warning sign{"s" * (strong > 1)}</span>'
    elif flags:
        tag = f'<span class="tag a">{len(flags)} sign{"s" * (len(flags) > 1)} to check</span>'
    elif wx is None and not any(row[2]["fresh"] for row in near):
        tag = '<span class="tag r">NO DATA LOADED. Nothing was checked</span>'
    else:
        tag = '<span class="tag u">No flags found. This does not mean safe</span>'
    if unknown:
        tag += ' <span class="tag u">Some data unknown</span>'

    if off_err:
        o = f"<b>Official forecast could not be loaded.</b> {e(off_err)}"
    elif off is None:
        o = "<b>No avalanche center zone covers this spot.</b>"
    else:
        link = off["link"] or ""
        a = (f' <a href="{e(link, quote=True)}">Read it</a>' if link.startswith("https://") else "")
        if off["status"] == "current":
            o = (f"<b>Official danger: {e(str(off['danger']).title())} ({off['level']} of 5)</b>, "
                 f"{e(off['zone'] or '')}, {e(off['center'] or '')}. "
                 f"Expires {e(str(off['end']).replace('T', ' ')[:16])}.{a}")
        elif off["status"] == "expired":
            o = f"<b>The last official forecast has expired. Current danger unknown.</b> {e(off['center'] or '')}.{a}"
        else:
            o = f"<b>No official danger rating here.</b> {e(off['center'] or '')}.{a}"

    out = [f'<article class="card" id="{slug}"><h3>{e(spot[1])}</h3><div class="mut">{spot[4]:,}-{spot[5]:,} ft</div>',
           tag, f'<div class="off">{o}</div>']
    if flags:
        out.append("<h4>Warning signs</h4><ul>" + "".join(
            f"<li>{'<b>Strong:</b> ' if s else ''}{e(t)}</li>"
            for s, t in sorted(flags, key=lambda x: not x[0])) + "</ul>")
    if unknown:
        out.append("<h4>Unknown</h4><ul>" + "".join(f"<li>{e(t)}</li>" for t in unknown) + "</ul>")
    out.append(f'<p><a href="https://caltopo.com/map.html#ll={spot[2]},{spot[3]}&amp;z=14&amp;b=mbt&amp;a=sma">'
               'Slope map (CalTopo)</a> | <a href="https://forecast.weather.gov/MapClick.php?'
               f'lat={spot[2]}&amp;lon={spot[3]}">Weather Service forecast</a></p>')
    out.append("<details><summary>Numbers</summary>")
    if near:
        out.append('<div class="scroll"><table><tr><th>Station</th><th>SWE</th><th>Depth</th>'
                   '<th>SWE 24 / 48 / 72 h</th><th>Temp</th></tr>')
        for st, dist, r in near:
            when = r["last"].strftime("%b %d %H:%M PST") if r["last"] else "no data"
            out.append(
                f"<tr><td>{e(st['name'])}<br><span class=mut>{st['elevation']:,.0f} ft, {dist:.0f} mi<br>"
                f"{when}</span></td><td>{show(r['swe'], ' in')}</td><td>{show(r['depth'], ' in', 0)}</td>"
                f"<td>{show(r['swe24'], sign=True)} / {show(r['swe48'], sign=True)} / "
                f"{show(r['swe72'], sign=True)} in</td><td>{show(r['temp'], ' F', 0)}</td></tr>")
        out.append("</table></div>")
    if past:
        out.append(f'<div class="scroll"><table><tr><th>Measured wind, last {PAST_WIND_HOURS} h</th><th>From</th>'
                   f'<th>Top hour</th><th>Top gust</th><th>Hours over {WIND_MPH} mph</th></tr>')
        for p in past:
            out.append(f"<tr><td>{e(p['name'])}<br><span class=mut>{p['elev']:,.0f} ft, {p['dist']:.0f} mi</span></td>"
                       f"<td>{p['from']}</td><td>{p['max']:.0f} mph</td><td>{show(p['gust'], ' mph', 0)}</td>"
                       f"<td>{p['windy_hours']} of {p['hours']} reported</td></tr>")
        out.append("</table></div><p class=mut>Stations can be sheltered. Low numbers do not mean ridges were calm.</p>")
    if wx:
        out.append('<div class="scroll"><table><tr><th>Forecast</th><th>Snow</th><th>Water</th><th>Low / high</th>'
                   '<th>Wind</th><th>Highest snow level</th></tr>')
        for d, label in ((1, "0-24 h"), (2, "24-48 h"), (3, "48-72 h")):
            w = wx[d]
            wind = "unknown" if w["wind"] is None else f"{w['from']} to {w['wind']:.0f} mph"
            if w["gust"] is not None:
                wind += f", gusts {w['gust']}"
            out.append(f"<tr><td>{label}</td><td>{show(w['snow'], ' in')}</td><td>{show(w['water'], ' in', 2)}</td>"
                       f"<td>{show(w['tmin'], '', 0)} / {show(w['tmax'], ' F', 0)}</td><td>{wind}</td>"
                       f"<td>{show(w['snowlevel'], ' ft', 0)}</td></tr>")
        out.append(f"</table></div><p class=mut>Forecast is for a grid square averaging {show(wx['elev'], ' ft', 0)}. "
                   "Ridges are often colder and windier.</p>")
    out.append("</details></article>")
    return "".join(out)


def pacific(t):
    try:
        from zoneinfo import ZoneInfo
        return t.astimezone(ZoneInfo("America/Los_Angeles"))
    except Exception:                   # no time zone database on this computer
        return t.astimezone(PST)


AGE_JS = """
(function(){var el=document.getElementById('age'),made=new Date(el.dataset.made);
function tick(){var h=(Date.now()-made)/36e5;
if(h>=3){el.className='demo';el.textContent='OLD PAGE: made '+Math.floor(h)+' hours ago. Update it before using it.';}
else{el.className='mut';el.textContent='Page age: '+Math.max(0,Math.round(h*60))+' minutes.';}}
tick();setInterval(tick,60000);document.addEventListener('visibilitychange',tick);})();
"""


def page(cards, now, demo, overview=()):
    e = html.escape
    body = []
    for area in dict.fromkeys(a for a, _ in cards):
        body.append(f'<h2>{e(area)}</h2><div class="grid">' + "".join(c for a, c in cards if a == area) + "</div>")
    sports = "".join(f'<div class="card"><h3>{e(k)}</h3><p>{e(v)}</p></div>' for k, v in SPORTS.items())
    links = " | ".join(f'<a href="{e(u, quote=True)}">{e(n)}</a>' for n, u in OBS_LINKS)
    banner = '<div class="demo">DEMO: MADE-UP DATA. DO NOT USE FOR ANY DECISION.</div>' if demo else ""
    rows = "".join(f'<tr><td><a href="#{i}">{e(n)}</a></td><td>{e(o)}</td><td>{st}</td><td>{ck}</td>'
                   f"<td>{unk}</td></tr>" for i, n, o, st, ck, unk in overview)
    summary = ('<h2>At a glance</h2><div class="card scroll"><table><tr><th>Place</th><th>Official danger</th>'
               "<th>Strong signs</th><th>To check</th><th>Unknown</th></tr>" + rows + "</table>"
               "<p class=mut>Do not use these counts to rank places by safety. A place with less data can "
               "show fewer signs and still be more dangerous.</p></div>")
    return f"""<!DOCTYPE html><html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1"><title>Snow Check</title><style>{CSS}</style></head>
<body><main>{banner}<h1>Snow Check</h1><p class="mut">Made {pacific(now).strftime('%a %b %d %Y, %I:%M %p')} Pacific.
Each copy is a snapshot. Check its age and get a fresh one before you go.</p>
<p id="age" class="mut" data-made="{now.isoformat(timespec='seconds')}"></p>
<div class="warn"><b>This is not an avalanche forecast.</b> It flags warning signs in public data. It cannot see weak
layers or your slope. No flags does not mean safe.</div><p>{links}</p>{summary}{''.join(body)}
<h2>By sport</h2><p>The warning signs above apply to every sport.</p><div class="grid">{sports}</div>
<h2>How flags work</h2><p class="mut">24 h: {SWE_WATCH}+ in water or {SNOW_WATCH}+ in snow is a sign to check;
{SWE_STRONG}+ in water or {SNOW_STRONG}+ in snow is strong. Also flagged: {SWE_72H}+ in water in 72 h, wind of
{WIND_MPH}+ mph for 3 or more hours, gusts of {GUST_MPH}+ mph,
measured wind in the last {PAST_WIND_HOURS} h, rain on snow, rapid warming, no overnight refreeze, Weather Service alerts,
and {FACET_DAYS}+ cold days with shallow snow in the last 30. These are rules of thumb.
Avalanches also happen below them. Sources: USDA NRCS SNOTEL (provisional), National Weather Service, Avalanche.org.</p>
</main><script>{AGE_JS}</script></body></html>"""


# ---------------------------------------------------------------- DEMO DATA
def demo_sources(now):
    stations = [
        {"stationTriplet": "1000:OR:SNTL", "name": "Annie Springs", "latitude": 42.87007,
         "longitude": -122.16518, "elevation": 6020.0},
        {"stationTriplet": "483:OR:SNTL", "name": "Fourmile Lake", "latitude": 42.43933,
         "longitude": -122.2288, "elevation": 5970.0},
        {"stationTriplet": "479:OR:SNTL", "name": "Fish Lk.", "latitude": 42.3801,
         "longitude": -122.34943, "elevation": 4660.0}]
    top = now.replace(minute=0, second=0, microsecond=0).astimezone(PST)
    hrs = [top - timedelta(hours=h) for h in range(96, -1, -1)]
    storm = lambda i: max(0, i - 72) / 24
    snotel = {
        "1000:OR:SNTL": {"WTEQ": [(t, 5.7 + 1.4 * storm(i)) for i, t in enumerate(hrs)],
                         "SNWD": [(t, 28 + 13 * storm(i)) for i, t in enumerate(hrs)],
                         "TOBS": [(t, 25.0) for t in hrs],
                         "PREC": [(t, 12.1 + 1.4 * storm(i)) for i, t in enumerate(hrs)]},
        "483:OR:SNTL": {"WTEQ": [(t, 6.0) for t in hrs], "SNWD": [(t, 25.0) for t in hrs],
                        "TOBS": [(t, 20.0 if i < 72 else 38.0) for i, t in enumerate(hrs)],
                        "PREC": [(t, 11 + 0.8 * storm(i)) for i, t in enumerate(hrs)]},
        "479:OR:SNTL": {"WTEQ": [(t, 2.0) for t in hrs[:-20]]}}
    s = now.astimezone(timezone.utc).replace(minute=0, second=0, microsecond=0)

    def series(values, step=6):
        return {"values": [{"validTime": f"{(s + timedelta(hours=step * i)).isoformat()}/PT{step}H", "value": v}
                           for i, v in enumerate(values)]}
    grid = {"elevation": {"value": 2200},
            "snowfallAmount": series([90, 90, 60, 60] + [10] * 9),
            "quantitativePrecipitation": series([8, 8, 6, 5] + [1] * 9),
            "temperature": series([-6, -5, -7, -6, -5, -2, -4, -3, 1, 4, 3, 2, 2]),
            "windSpeed": series([40, 48, 45, 30] + [10] * 9),
            "windDirection": series([230] * 13), "windGust": series([70, 80, 75, 50] + [20] * 9),
            "snowLevel": series([1200] * 8 + [2300] * 5)}
    box = lambda a, b, c, d: {"type": "Polygon", "coordinates": [[[a, c], [b, c], [b, d], [a, d], [a, c]]]}
    layer = {"features": [
        {"geometry": box(-122.6, -121.9, 41.2, 41.6), "properties": {
            "name": "Demo Shasta zone", "center": "Demo center", "danger": "considerable", "danger_level": 3,
            "link": "https://avalanche.org/", "end_date": (now + timedelta(hours=9)).isoformat()}},
        {"geometry": box(-122.8, -121.5, 42.0, 43.4), "properties": {
            "name": "Demo Oregon zone", "center": "Demo info exchange", "danger": "no rating", "danger_level": -1,
            "link": "https://avalanche.org/", "end_date": None}}]}
    return stations, snotel, grid, layer


# ---------------------------------------------------------------- MAIN
def main():
    ap = argparse.ArgumentParser(description="Snow and avalanche warning signs. Not a forecast.")
    ap.add_argument("--demo", action="store_true", help="use made-up data")
    ap.add_argument("--out", default="snow_check.html")
    ap.add_argument("--no-open", action="store_true")
    args = ap.parse_args()
    now = datetime.now(timezone.utc)
    stations, snotel, layer, facets = [], {}, None, {}
    snotel_err = layer_err = None
    weather = {}

    if args.demo:
        stations, snotel, grid, layer = demo_sources(now)
        past = [{"name": "Demo ridge (DEMO1)", "dist": 6, "elev": 7000, "hours": 47, "max": 31, "gust": 48,
                 **wind_summary([(28, 225)] * 9 + [(6, 200)] * 38)}]
        weather = {s[1]: {"wx": analyze_weather(grid, now), "past": past,
                          "alerts": [("Winter Storm Warning", "Demo Winter Storm Warning")]} for s in SPOTS}
        facets = {"1000:OR:SNTL": 3, "483:OR:SNTL": 11}
    else:
        print("Finding SNOTEL stations...")
        try:
            stations = load_stations()
        except Exception as ex:
            snotel_err = f"SNOTEL could not be loaded ({ex})."

    near = {}
    for s in SPOTS:
        ranked = sorted(((miles(s[2], s[3], st["latitude"], st["longitude"]), st) for st in stations),
                        key=lambda x: x[0])
        near[s[1]] = [(d, st) for d, st in ranked if d <= MAX_STATION_MILES][:STATIONS_PER_SPOT]

    if not args.demo:
        ids = sorted({st["stationTriplet"] for v in near.values() for _, st in v})
        if ids:
            print("Loading snow data...")
            try:
                snotel = load_snotel(ids, now)
            except Exception as ex:
                snotel_err = f"SNOTEL could not be loaded ({ex})."
            try:
                facets = load_weak_layer_days(ids, now)
            except Exception as ex:
                print("Problem: 30-day history:", ex, file=sys.stderr)
        print("Loading official avalanche forecasts...")
        try:
            layer = get_json(AVY)
        except Exception as ex:
            layer_err = str(ex)

        def wx_job(s):
            out, info = {}, None
            try:
                grid, info = load_weather(s[2], s[3])
                out["wx"] = analyze_weather(grid, now)
            except Exception as ex:
                out["wx_err"] = f"Weather forecast could not be loaded ({ex})."
            try:
                if info is None:
                    raise RuntimeError("no weather grid")
                out["past"] = load_past_wind(s, info["observationStations"], now)
            except Exception as ex:
                out["past_err"] = f"Recent measured wind could not be loaded ({ex})."
            try:
                out["alerts"] = load_alerts(s[2], s[3])
            except Exception as ex:
                out["alerts_err"] = f"Weather Service alerts could not be loaded ({ex})."
            return s[1], out
        print("Loading weather forecasts...")
        with ThreadPoolExecutor(4) as pool:
            weather = dict(pool.map(wx_job, SPOTS))

    cards, overview = [], []
    for i, s in enumerate(SPOTS):
        rows = [(st, d, analyze_station(snotel.get(st["stationTriplet"], {}), now)) for d, st in near[s[1]]]
        for st, _, r in rows:
            r["facet_days"] = facets.get(st["stationTriplet"])
        w = weather[s[1]]
        flags, unknown = find_flags(s, [(st["name"], r) for st, _, r in rows], w.get("wx"), w.get("wx_err"),
                                    snotel_err, w.get("past"), w.get("past_err"), w.get("alerts"), w.get("alerts_err"))
        off = official(layer, s[2], s[3], now) if layer else None
        cards.append((s[0], card(s, rows, w.get("wx"), off, layer_err, flags, unknown, w.get("past"), f"p{i}")))
        rating = ("could not load" if layer_err else "none" if not off or off["status"] == "none"
                  else "expired" if off["status"] == "expired" else f"{str(off['danger']).title()} ({off['level']})")
        strong = sum(1 for x, _ in flags if x)
        overview.append((f"p{i}", s[1], rating, strong, len(flags) - strong, len(unknown)))

    out = Path(args.out).resolve()
    out.write_text(page(cards, now, args.demo, overview), encoding="utf-8")
    print(f"Done: {out}")
    for problem in (snotel_err, layer_err, *{w.get(k) for w in weather.values() for k in ("wx_err", "past_err", "alerts_err")}):
        if problem:
            print("Problem:", problem, file=sys.stderr)
            if "CERTIFICATE" in problem:
                print("On a Mac, run 'Install Certificates.command' in your Python folder.", file=sys.stderr)
    if not args.no_open:
        webbrowser.open(out.as_uri())


if __name__ == "__main__":
    main()

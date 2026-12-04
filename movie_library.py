#!/usr/bin/env python3
"""
Letterboxd v9  -  a gallery for the movies on your PC.

 * Only needs Python (no extra installs). Run:  py movie_library.py
 * Opens your movies in mpv when you click Play.
 * Posters, descriptions, cast, runtime ... come from TMDB (free key).
 * Add several folders, remove movies from the library (files are NEVER deleted),
   fix wrong matches by hand.
 * v6: quality badges + file info, duplicate finder, movie night picker, PIN-locked private movies,
   automatic new-movie detection, series, stats, your ratings + notes + backup, app-style window,
   start with Windows, phone remote, manual "resume later" marks.
 * v6.1: quit when the window closes, automatic continue-watching, your own collections,
   cleanup report, subtitle picker.
 * v6.2: hero trailer autoplay, poster-colour glow on Home / details / cards, fullscreen TV mode
   (arrow keys + Enter, game controller, trailers behind the selection), parallax hero, thin scrollbars.
 * v8: Extras menu (poster wall, roulette, double feature, six degrees of cast, taste map, colour moods,
   guess the frame, ticket drawer), film-strip diary, backdrop spotlight, optional sound effects.
 * v10.1: speed pass (fast list loading, big libraries load in pieces), one Toggles page, Film of the day,
   Year-in-film image card, gift-wrapped list images, built-in speed check (also: py movie_library.py --bench 2000).
 * v10.2: trailer plays directly in the Home banner (banner if no trailer), icon-only Play / Details / My List
   buttons under the film name.
 * v10.4: movies open in mpv instead of VLC (position for Continue watching is read over mpv's control pipe).
 * v10: swipe picker, trivia duel, scratch-off, trailer wall, theatre curtains, mini player, drag to rate/list,
   right-click menu, tilt, themes, seasonal skins, popcorn meter, confetti/trophies, keyboard shortcuts, UI polish.
"""
import os, sys, re, json, time, threading, subprocess, hashlib, difflib, base64, secrets, hmac, zipfile, unicodedata, tempfile
import socket, shutil, mimetypes, webbrowser, csv, io
import urllib.request, urllib.parse, urllib.error
from http.server import ThreadingHTTPServer, BaseHTTPRequestHandler

VERSION = "10.4"
APP_DIR = os.path.dirname(os.path.abspath(sys.executable if getattr(sys, "frozen", False) else __file__))
CONFIG_FILE = os.path.join(APP_DIR, "config.json")
CACHE_DIR = os.path.join(APP_DIR, "poster_cache")
META_FILE = os.path.join(CACHE_DIR, "meta_v4.json")
CUSTOM_DIR = os.path.join(APP_DIR, "custom_posters")   # your own posters (never wiped by downloads)
UA = "MovieLibrary/4.0"
BASE_PORT = 8765

VIDEO_EXT = {".mkv", ".mp4", ".avi", ".mov", ".wmv", ".m4v", ".mpg", ".mpeg",
             ".flv", ".webm", ".m2ts", ".divx", ".vob"}

QUALITY = re.compile(
    r"\b(480p|576p|720p|1080p|1080i|2160p|4k|uhd|bluray|blu-ray|brrip|bdrip|dvdrip|dvdscr|"
    r"webrip|web-dl|webdl|web|hdrip|hdtv|hdcam|camrip|x264|x265|h264|h265|hevc|xvid|divx|"
    r"aac|ac3|dts|remux|extended|unrated|imax|repack|proper|yify|yts|rarbg|10bit|hdr|"
    r"dual audio|multi)\b", re.I)

SUB_EXT = {".srt", ".sub", ".ass", ".ssa", ".vtt", ".idx", ".sup"}
SUB_DIRS = ("subs", "subtitles", "sub", "subtitle")
LANGS = {
    "en": "EN", "eng": "EN", "english": "EN", "fr": "FR", "fre": "FR", "fra": "FR", "french": "FR",
    "es": "ES", "spa": "ES", "spanish": "ES", "de": "DE", "ger": "DE", "deu": "DE", "german": "DE",
    "it": "IT", "ita": "IT", "italian": "IT", "pt": "PT", "por": "PT", "portuguese": "PT",
    "ru": "RU", "rus": "RU", "russian": "RU", "ar": "AR", "ara": "AR", "arabic": "AR",
    "hi": "HI", "hin": "HI", "hindi": "HI", "bn": "BN", "ben": "BN", "bengali": "BN", "bangla": "BN",
    "ja": "JA", "jpn": "JA", "japanese": "JA", "ko": "KO", "kor": "KO", "korean": "KO",
    "zh": "ZH", "chi": "ZH", "zho": "ZH", "chinese": "ZH", "tr": "TR", "tur": "TR", "turkish": "TR",
    "nl": "NL", "dut": "NL", "dutch": "NL", "pl": "PL", "pol": "PL", "polish": "PL",
    "sv": "SV", "swe": "SV", "swedish": "SV", "ur": "UR", "urd": "UR", "urdu": "UR",
    "ta": "TA", "tam": "TA", "tamil": "TA", "id": "ID", "ind": "ID", "indonesian": "ID",
}
MULTIPART = re.compile(r"(?<![a-z0-9])(?:cd|disc|disk|part|pt)[ ._\-]?\d(?![a-z0-9])", re.I)
NEW_DAYS = 7                 # how long a movie keeps its "New" badge
AUTO_SCAN_SECS = 60          # background look for new files
IDLE_LOCK_SECS = 20 * 60     # private movies hide again after this much inactivity
REMOTE_BASE_PORT = 8790      # phone remote (only when you turn it on)
KNOWN_FILE = os.path.join(CACHE_DIR, "known.json")


def _has(s, pat, after=r"(?![a-z0-9])"):
    return re.search(r"(?<![a-z0-9])(?:%s)%s" % (pat, after), s) is not None


def parse_quality(*names):
    """Resolution, HDR, codec, audio and source, read from file / folder names."""
    s = " ".join(names).lower()
    res = ""
    wh = re.search(r"(?<![0-9])(\d{3,4})x(\d{3,4})(?![0-9])", s)
    if _has(s, r"2160p|4k|uhd"):
        res = "4K"
    elif _has(s, r"1080p|1080i|fhd"):
        res = "1080p"
    elif _has(s, r"720p"):
        res = "720p"
    elif _has(s, r"480p|576p|dvdrip|dvdscr|xvid|divx"):
        res = "SD"
    elif wh:
        w = int(wh.group(1))
        res = "4K" if w >= 3000 else "1080p" if w >= 1800 else "720p" if w >= 1200 else "SD"
    hdr = ""
    if _has(s, r"dv|dovi|dolby[ ._\-]?vision"):
        hdr = "Dolby Vision"
    elif _has(s, r"hdr10\+|hdr10plus|hdr10|hdr"):
        hdr = "HDR"
    codec = ""
    if _has(s, r"x265|h[ ._\-]?265|hevc"):
        codec = "HEVC"
    elif _has(s, r"x264|h[ ._\-]?264|avc"):
        codec = "H.264"
    elif _has(s, r"av1"):
        codec = "AV1"
    a = r"(?![a-z])"
    audio = []
    if _has(s, r"atmos", a):
        audio.append("Atmos")
    if _has(s, r"truehd", a):
        audio.append("TrueHD")
    elif _has(s, r"dts[ ._\-]?hd(?:[ ._\-]?ma)?", a):
        audio.append("DTS-HD")
    elif _has(s, r"dts", a):
        audio.append("DTS")
    if _has(s, r"ddp|dd\+|eac3|e[ ._\-]?ac[ ._\-]?3", a):
        audio.append("DD+")
    elif _has(s, r"ac3|dd", a):
        audio.append("AC3")
    if _has(s, r"aac", a):
        audio.append("AAC")
    for ch in ("7.1", "5.1"):
        if re.search(r"(?<![0-9])%s(?![0-9])" % re.escape(ch), s):
            audio.append(ch)
            break
    if _has(s, r"dual[ ._\-]?audio|multi"):
        audio.append("Dual audio")
    src = ""
    for label, pat in (("Remux", r"remux"), ("Blu-ray", r"blu[ ._\-]?ray|bdrip|brrip"),
                       ("WEB", r"web[ ._\-]?dl|webdl|webrip|web"), ("HDTV", r"hdtv"),
                       ("DVD", r"dvdrip|dvdscr|dvd"), ("CAM", r"camrip|hdcam")):
        if _has(s, pat):
            src = label
            break
    return {"res": res, "hdr": hdr, "codec": codec, "audio": audio[:3], "src": src}


def sub_langs(stem, files, strict):
    sl = stem.lower()
    out = []
    for f in files:
        base = os.path.splitext(f)[0].lower()
        rest = base[len(sl):] if base.startswith(sl) else base
        code = ""
        for tok in re.split(r"[^a-z]+", rest):
            if tok in LANGS and not (strict and len(tok) <= 2):
                code = LANGS[tok]
                break
        label = code or "SUB"
        if label not in out:
            out.append(label)
    if len(out) > 1 and "SUB" in out:
        out.remove("SUB")
    return out[:8]


def find_subs(dp, stem, subfiles, subdirs, single):
    """Subtitle files next to the movie (same name), or in a Subs folder when it's the only movie there."""
    sl = stem.lower()
    pref = [f for f in subfiles if f.lower().startswith(sl)]
    if pref:
        return sub_langs(stem, pref, False)
    if not single:
        return []
    files = list(subfiles)
    for d in subdirs[:3]:
        try:
            for f in os.listdir(os.path.join(dp, d))[:200]:
                if os.path.splitext(f)[1].lower() in SUB_EXT:
                    files.append(f)
        except OSError:
            pass
    return sub_langs(stem, files, True) if files else []


def parse_time(s):
    """'1:24:00' = h:mm:ss, '84:10' = mm:ss, '84' = minutes. Returns seconds (0 if empty) or None if invalid."""
    s = str(s or "").strip()
    if not s:
        return 0
    if not re.match(r"^\d+(:\d{1,2}){0,2}$", s):
        return None
    p = [int(x) for x in s.split(":")]
    if len(p) == 1:
        return p[0] * 60
    if len(p) == 2:
        return p[0] * 60 + p[1]
    return p[0] * 3600 + p[1] * 60 + p[2]


def fmt_time(sec):
    h, r = divmod(int(sec), 3600)
    m, s = divmod(r, 60)
    return "%d:%02d:%02d" % (h, m, s) if h else "%d:%02d" % (m, s)


# --------------------------------------------------------------------------- state
class AuthError(Exception):
    pass


class NetError(Exception):
    pass


class State:
    def __init__(self):
        self.lock = threading.RLock()
        self.cfg = {}
        self.meta = {}
        self.all = {}          # id -> movie dict (including hidden ones)
        self.version = 1
        self.last_error = ""
        self.bad_key = None
        self.tries = {}
        self.wake = threading.Event()
        self.dialog_lock = threading.Lock()
        self.server = None
        self.trending = {"ts": 0, "ids": []}
        self.trend_pos = {}
        self.unlocked = False        # v6: private movies visible?
        self.unlock_ts = 0
        self.pin_fails = 0
        self.pin_block = 0
        self.known = set()           # every movie id ever seen (to spot new ones)
        self.known_exists = False
        self.settle = {}
        self.sig = None
        self.scan_n = 0
        self.last_scan = 0
        self.scan_changed = False
        self.pcache = (None, set())
        self.dcache = (None, {}, {})
        self.remote = None           # phone remote server (when on)
        self.remote_port = 0
        self.remote_tokens = {}
        self.remote_fails = {}
        self.main_port = 0
        self.last_poll = 0           # v6.1: last time the page asked for state
        self.closing_at = 0          # v6.1: page said it is closing
        self.sessions = {}           # v6.1: mpv windows we follow for continue-watching

    def bump(self):
        with self.lock:
            self.version += 1


S = State()


def log(*a):
    try:
        print(*a, flush=True)
    except Exception:
        pass


# --------------------------------------------------------------------------- config / meta
def atomic_write(path, text):
    tmp = path + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        f.write(text)
    os.replace(tmp, path)


def load_config():
    cfg = {"folders": [], "tmdb_key": "", "mpv_path": "", "hidden": {}, "watched": [], "mylist": []}
    try:
        with open(CONFIG_FILE, "r", encoding="utf-8") as f:
            old = json.load(f)
        if isinstance(old, dict):
            cfg.update(old)
    except Exception:
        pass
    # carry over the old single "folder" setting from earlier versions
    old_folder = cfg.pop("folder", "")
    if old_folder and old_folder not in cfg["folders"]:
        cfg["folders"].append(old_folder)
    cfg["folders"] = [os.path.normpath(p) for p in cfg["folders"] if p]
    if not isinstance(cfg.get("hidden"), dict):
        cfg["hidden"] = {}
    if not isinstance(cfg.get("watched"), list):
        cfg["watched"] = []
    if not isinstance(cfg.get("mylist"), list):
        cfg["mylist"] = []
    if not isinstance(cfg.get("lb"), dict):
        cfg["lb"] = {}
    if not isinstance(cfg.get("studios"), dict):
        cfg["studios"] = {}
    for k in ("liked", "rlists", "adult", "notadult"):
        if not isinstance(cfg.get(k), list):
            cfg[k] = []
    for k in ("private", "private_folders"):
        if not isinstance(cfg.get(k), list):
            cfg[k] = []
    for k in ("pin", "ratings", "notes", "resume", "new", "collections", "subpick", "diary"):
        if not isinstance(cfg.get(k), dict):
            cfg[k] = {}
    cfg["private_folders"] = [os.path.normpath(p) for p in cfg["private_folders"] if p]
    if not isinstance(cfg.get("smart"), list):
        cfg["smart"] = []
    if not isinstance(cfg.get("goal"), dict):
        cfg["goal"] = {}
    S.cfg = cfg
    save_config()


def save_config():
    with S.lock:
        atomic_write(CONFIG_FILE, json.dumps(S.cfg, indent=2, ensure_ascii=False))


def load_meta():
    os.makedirs(CACHE_DIR, exist_ok=True)
    try:
        with open(META_FILE, "r", encoding="utf-8") as f:
            S.meta = json.load(f)
    except Exception:
        S.meta = {}
    load_known()
    load_trending()


def load_known():
    try:
        with open(KNOWN_FILE, "r", encoding="utf-8") as f:
            S.known = set(json.load(f))
        S.known_exists = True
    except Exception:
        S.known, S.known_exists = set(), False


def save_known():
    try:
        os.makedirs(CACHE_DIR, exist_ok=True)
        atomic_write(KNOWN_FILE, json.dumps(sorted(S.known)))
        S.known_exists = True
    except Exception as e:
        log("Could not save the known-movies list:", e)


def save_meta():
    with S.lock:
        atomic_write(META_FILE, json.dumps(S.meta, ensure_ascii=False))


def set_meta(mid, data, replace=False):
    with S.lock:
        if replace or mid not in S.meta:
            S.meta[mid] = {}
        S.meta[mid].update(data)
        save_meta()
        S.bump()


# --------------------------------------------------------------------------- scanning
def parse_name(stem):
    s = stem.replace("_", " ")
    s = re.sub(r"(?<=\w)\.(?=\w)", " ", s)
    year = None
    title = s
    cur = time.localtime().tm_year + 1
    paren = [m for m in re.finditer(r"[\(\[]\s*((?:19|20)\d\d)\s*[\)\]]", s) if int(m.group(1)) <= cur]
    if paren:
        m = paren[-1]
        year = int(m.group(1))
        title = s[:m.start()] if m.start() > 0 else s[m.end():]
    else:
        bare = [m for m in re.finditer(r"(?<![\d])((?:19|20)\d\d)(?![\d])", s)
                if m.start() > 0 and int(m.group(1)) <= cur]
        if bare:
            m = bare[-1]
            year = int(m.group(1))
            title = s[:m.start()]
    q = QUALITY.search(title)
    if q and q.start() > 0:
        title = title[:q.start()]
    title = re.sub(r"[\[\(\{][^\]\)\}]*[\]\)\}]", " ", title)
    title = re.sub(r"\s+", " ", title).strip(" -._")
    if not title:
        title = stem
    return title, year


def find_local_poster(dp, stem, single):
    exts = (".jpg", ".jpeg", ".png", ".webp")
    for e in exts:
        p = os.path.join(dp, stem + e)
        if os.path.isfile(p):
            return p
    if single:
        for n in ("poster", "folder", "cover", "movie"):
            for e in exts:
                p = os.path.join(dp, n + e)
                if os.path.isfile(p):
                    return p
    return ""


POSTER_EXTS = (".jpg", ".png", ".webp")


def custom_poster(mid):
    for e in POSTER_EXTS:
        p = os.path.join(CUSTOM_DIR, mid + e)
        if os.path.isfile(p):
            return p
    return ""


def clear_custom(mid):
    for e in POSTER_EXTS:
        try:
            os.remove(os.path.join(CUSTOM_DIR, mid + e))
        except OSError:
            pass


def bump_poster(mid):
    with S.lock:
        S.cfg.setdefault("pv", {})[mid] = int(time.time())
        save_config()
        S.bump()


def image_ext(data):
    if data[:3] == b"\xff\xd8\xff":
        return ".jpg"
    if data[:8] == b"\x89PNG\r\n\x1a\n":
        return ".png"
    if data[:4] == b"RIFF" and data[8:12] == b"WEBP":
        return ".webp"
    return ""


def save_custom(mid, data):
    ext = image_ext(data or b"")
    if not ext or len(data) > 15 * 1024 * 1024:
        return "That is not a usable image (use JPG, PNG or WEBP, under 15 MB)."
    os.makedirs(CUSTOM_DIR, exist_ok=True)
    clear_custom(mid)
    dest = os.path.join(CUSTOM_DIR, mid + ext)
    with open(dest + ".part", "wb") as f:
        f.write(data)
    os.replace(dest + ".part", dest)
    bump_poster(mid)
    return ""


def fetch_url_image(url):
    if not re.match(r"^https?://", url, re.I):
        return None, "Paste a link that starts with http:// or https://"
    try:
        req = urllib.request.Request(url, headers={"User-Agent": UA})
        with urllib.request.urlopen(req, timeout=30) as r:
            return r.read(15 * 1024 * 1024 + 1), ""
    except Exception:
        return None, "Could not download that link."


def make_id(path):
    return hashlib.md5(os.path.normcase(os.path.abspath(path)).encode("utf-8", "ignore")).hexdigest()[:12]


def scan_all(baseline=False, settle=False, force=True):
    """Walk the folders. baseline=True: don't mark what's found as New (used when you add a folder).
    settle=True: (background scans) wait until a brand-new file stops growing, so half-copied files are skipped."""
    movies = {}
    now = time.time()
    first_run = not S.known_exists
    for root in S.cfg["folders"]:
        if not os.path.isdir(root):
            continue
        for dp, dns, fns in os.walk(root):
            dns[:] = [d for d in dns if not d.startswith("$") and not d.startswith(".")]
            vids = [f for f in fns if os.path.splitext(f)[1].lower() in VIDEO_EXT]
            subfiles = [f for f in fns if os.path.splitext(f)[1].lower() in SUB_EXT]
            subdirs = [d for d in dns if d.lower() in SUB_DIRS]
            for f in vids:
                p = os.path.join(dp, f)
                try:
                    st = os.stat(p)
                except OSError:
                    continue
                low = f.lower()
                if ("sample" in low or "trailer" in low) and st.st_size < 150 * 1024 * 1024:
                    continue
                stem = os.path.splitext(f)[0]
                title, year = parse_name(stem)
                if year is None and os.path.normpath(dp) != os.path.normpath(root):
                    t2, y2 = parse_name(os.path.basename(dp))
                    if y2:
                        title, year = t2, y2
                mid = make_id(p)
                if settle and mid not in S.known and mid not in S.all:
                    if S.settle.get(mid) != st.st_size:      # still changing: look again next time
                        S.settle[mid] = st.st_size
                        continue
                q = parse_quality(stem)
                if os.path.normpath(dp) != os.path.normpath(root):
                    q2 = parse_quality(os.path.basename(dp))
                    for k in q:
                        if not q[k]:
                            q[k] = q2[k]
                movies[mid] = {
                    "id": mid, "path": p, "file": f, "folder": dp, "root": root,
                    "title": title, "year": year, "added": st.st_mtime,
                    "local_poster": find_local_poster(dp, stem, len(vids) == 1),
                    "size": st.st_size, "q": q,
                    "subs": find_subs(dp, stem, subfiles, subdirs, len(vids) == 1),
                }
    new_ids = [mid for mid in movies if mid not in S.known]
    with S.lock:
        if new_ids or first_run:
            S.known.update(new_ids)
            if new_ids and not (baseline or first_run):
                for mid in new_ids:
                    S.cfg["new"][mid] = now
                save_config()
            save_known()
        for mid in new_ids:
            S.settle.pop(mid, None)
        old = [k for k, t in S.cfg["new"].items() if now - t > NEW_DAYS * 86400]
        if old:
            for k in old:
                del S.cfg["new"][k]
            save_config()
        sig = sorted((k, v["size"], v["local_poster"]) for k, v in movies.items())
        S.scan_changed = sig != S.sig
        S.sig = sig
        S.all = movies
        S.scan_n += 1
        S.last_scan = now
        if force or S.scan_changed:
            S.bump()
    return movies


# --------------------------------------------------------------------------- TMDB
def tmdb_get(path, params=None):
    key = S.cfg.get("tmdb_key", "").strip()
    q = dict(params or {})
    headers = {"User-Agent": UA, "Accept": "application/json"}
    if len(key) > 40:
        headers["Authorization"] = "Bearer " + key
    else:
        q["api_key"] = key
    url = "https://api.themoviedb.org/3" + path + "?" + urllib.parse.urlencode(q)
    for attempt in range(4):
        try:
            req = urllib.request.Request(url, headers=headers)
            with urllib.request.urlopen(req, timeout=20) as r:
                return json.loads(r.read().decode("utf-8"))
        except urllib.error.HTTPError as e:
            if e.code == 429:
                try:
                    wait = int(e.headers.get("Retry-After", "2"))
                except Exception:
                    wait = 2
                time.sleep(wait + 1)
                continue
            if e.code in (401, 403):
                raise AuthError()
            if e.code == 404:
                return None
            if e.code >= 500:
                time.sleep(2 * (attempt + 1))
                continue
            raise
        except (urllib.error.URLError, socket.timeout, ConnectionError, OSError):
            time.sleep(2 * (attempt + 1))
    raise NetError()


def norm(s):
    return re.sub(r"[^a-z0-9]+", " ", (s or "").lower()).strip()


def ratio(a, b):
    return difflib.SequenceMatcher(None, a, b).ratio() if a and b else 0


def pick_result(results, title, year):
    best, best_score = None, -1
    nt = norm(title)
    for r in (results or [])[:10]:
        sim = max(ratio(nt, norm(r.get("title"))), ratio(nt, norm(r.get("original_title"))))
        if sim < 0.55:
            continue
        try:
            ry = int((r.get("release_date") or "0000")[:4])
        except ValueError:
            ry = 0
        bonus = 0
        if year and ry == year:
            bonus = 1
        elif year and abs(ry - year) == 1:
            bonus = 0.5
        score = sim * 2 + bonus + min(r.get("popularity", 0) or 0, 50) / 500.0
        if score > best_score:
            best, best_score = r, score
    return best


def search_best(title, year):
    tries, seen = [], set()
    simple = re.split(r"\s[-:]\s|:", title)[0].strip()
    for t, y in ((title, year), (title, None), (simple, year), (simple, None)):
        if t and (t, y) not in seen:
            seen.add((t, y))
            tries.append((t, y))
    for t, y in tries:
        params = {"query": t, "include_adult": "true", "language": "en-US"}
        if y:
            params["year"] = y
        data = tmdb_get("/search/movie", params)
        r = pick_result((data or {}).get("results"), title, year)
        if r:
            return r["id"]
    return None


def tv_as_movie(r):
    """Shape a TMDB TV search result like a movie result so pick_result can score it."""
    return {"id": r.get("id"), "title": r.get("name") or "", "original_title": r.get("original_name") or "",
            "release_date": r.get("first_air_date") or "", "popularity": r.get("popularity", 0)}


def search_best_tv(title, year):
    """Second chance for titles TMDB only lists as TV: miniseries, specials, finales."""
    tries, seen = [], set()
    simple = re.split(r"\s[-:]\s|:", title)[0].strip()
    for t, y in ((title, year), (title, None), (simple, year), (simple, None)):
        if t and (t, y) not in seen:
            seen.add((t, y))
            tries.append((t, y))
    for t, y in tries:
        params = {"query": t, "language": "en-US"}
        if y:
            params["first_air_date_year"] = y
        data = tmdb_get("/search/tv", params)
        res = [tv_as_movie(r) for r in (data or {}).get("results", [])]
        r = pick_result(res, title, year)
        if r:
            return r["id"]
    return None


def pick_trailer(d):
    vids = [v for v in (d.get("videos") or {}).get("results", []) if v.get("site") == "YouTube" and v.get("key")]
    order = {"Trailer": 0, "Teaser": 1}
    vids.sort(key=lambda v: (order.get(v.get("type"), 2), 0 if v.get("official") else 1,
                             0 if v.get("iso_639_1") == "en" else 1))
    return vids[0]["key"] if vids else ""


def build_meta(d):
    ov = (d.get("overview") or "").strip()
    if not ov:
        trs = (d.get("translations") or {}).get("translations", [])
        for want_en in (True, False):
            for t in trs:
                o = ((t.get("data") or {}).get("overview") or "").strip()
                if o and (not want_en or t.get("iso_639_1") == "en"):
                    ov = o
                    break
            if ov:
                break
    credits = d.get("credits") or {}
    directors = [c["name"] for c in credits.get("crew", []) if c.get("job") == "Director"][:2]
    cast = [c["name"] for c in credits.get("cast", [])[:8]]
    ry = (d.get("release_date") or "")[:4]
    codes = [c.get("iso_3166_1") for c in d.get("production_countries", []) if c.get("iso_3166_1")]
    return {
        "media": "movie",
        "rd": (d.get("release_date") or "")[:10],
        "countries": codes[:4],
        "lang": d.get("original_language") or "",
        "tmdb_id": d.get("id"),
        "title": d.get("title") or "",
        "year": int(ry) if ry.isdigit() else None,
        "overview": ov,
        "tagline": d.get("tagline") or "",
        "runtime": d.get("runtime") or 0,
        "rating": round(d.get("vote_average") or 0, 1),
        "votes": d.get("vote_count") or 0,
        "genres": [g["name"] for g in d.get("genres", [])],
        "director": ", ".join(directors),
        "cast": cast,
        "poster_path": d.get("poster_path") or "",
        "backdrop_path": d.get("backdrop_path") or "",
        "popularity": round(d.get("popularity") or 0, 1),
        "trailer": pick_trailer(d),
        "collection": (d.get("belongs_to_collection") or {}).get("name") or "",
        "collection_id": (d.get("belongs_to_collection") or {}).get("id") or 0,
    }


def img_file(mid, kind):
    return os.path.join(CACHE_DIR, "%s_%s.jpg" % (mid, kind))


UPG = set()


def upgrade_backdrop(mid):
    """Replace an old low-resolution cached backdrop with the full-size TMDB original (once, in the background)."""
    mark = os.path.join(CACHE_DIR, mid + "_b.hd")
    if mid in UPG or os.path.isfile(mark):
        return
    UPG.add(mid)

    def run():
        try:
            rel = (S.meta.get(mid) or {}).get("backdrop_path")
            dest = img_file(mid, "b")
            if not rel:
                open(mark, "w").close()
                return
            tmp = dest + ".hd"
            if download(rel, "original", tmp):
                os.replace(tmp, dest)
                open(mark, "w").close()
                with S.lock:
                    S.bump()
        except Exception:
            pass
        finally:
            UPG.discard(mid)
    threading.Thread(target=run, daemon=True).start()


def download(rel, size, dest):
    if not rel:
        return False
    url = "https://image.tmdb.org/t/p/%s%s" % (size, rel)
    for i in range(3):
        try:
            req = urllib.request.Request(url, headers={"User-Agent": UA})
            with urllib.request.urlopen(req, timeout=30) as r:
                data = r.read()
            if len(data) < 500:
                return False
            tmp = dest + ".part"
            with open(tmp, "wb") as f:
                f.write(data)
            os.replace(tmp, dest)
            return True
        except urllib.error.HTTPError as e:
            if e.code == 404:
                return False
            time.sleep(1 + i)
        except Exception:
            time.sleep(1 + i)
    return False


def build_meta_tv(d):
    """TV title (miniseries, special, show) shaped like movie metadata. Runtime is the whole run for a
    limited series and a single episode for an ongoing show, so hours watched stay believable."""
    ov = (d.get("overview") or "").strip()
    credits = d.get("credits") or {}
    creators = [c.get("name") for c in d.get("created_by", []) if c.get("name")][:2]
    cast = [c["name"] for c in credits.get("cast", [])[:8]]
    ry = (d.get("first_air_date") or "")[:4]
    ep_rt = [x for x in (d.get("episode_run_time") or []) if x]
    ep = ep_rt[0] if ep_rt else ((d.get("last_episode_to_air") or {}).get("runtime") or 0)
    n_ep, n_se = d.get("number_of_episodes") or 0, d.get("number_of_seasons") or 0
    limited = (d.get("type") or "") == "Miniseries" or (n_se <= 1 and 0 < n_ep <= 10)
    runtime = int(ep * n_ep) if (limited and ep and n_ep) else int(ep or 0)
    return {
        "media": "tv", "seasons": n_se, "episodes": n_ep,
        "rd": (d.get("first_air_date") or "")[:10],
        "countries": [c for c in (d.get("origin_country") or [])][:4],
        "lang": d.get("original_language") or "",
        "tmdb_id": d.get("id"),
        "title": d.get("name") or "",
        "year": int(ry) if ry.isdigit() else None,
        "overview": ov,
        "tagline": d.get("tagline") or "",
        "runtime": runtime,
        "rating": round(d.get("vote_average") or 0, 1),
        "votes": d.get("vote_count") or 0,
        "genres": [g["name"] for g in d.get("genres", [])],
        "director": ", ".join(creators),
        "cast": cast,
        "poster_path": d.get("poster_path") or "",
        "backdrop_path": d.get("backdrop_path") or "",
        "popularity": round(d.get("popularity") or 0, 1),
        "trailer": pick_trailer(d),
        "collection": "",
        "collection_id": 0,
    }


def grab_images(mid, md):
    ok_p = os.path.exists(img_file(mid, "p")) or download(md.get("poster_path"), "w500", img_file(mid, "p"))
    ok_b = os.path.exists(img_file(mid, "b")) or download(md.get("backdrop_path"), "original", img_file(mid, "b"))
    return ok_p, ok_b


def fetch_movie(m, tmdb_id=None, media=None):
    mid = m["id"]
    if tmdb_id is None:
        tmdb_id = search_best(m["title"], m["year"])
        media = "movie"
        if not tmdb_id:
            tmdb_id = search_best_tv(m["title"], m["year"])
            media = "tv"
        if not tmdb_id:
            set_meta(mid, {"status": "notfound", "tv_tried": True}, replace=True)
            return
    media = media or "movie"
    if media == "tv":
        d = tmdb_get("/tv/%s" % tmdb_id, {"append_to_response": "credits,videos", "language": "en-US",
                                          "include_video_language": "en,null"})
    else:
        d = tmdb_get("/movie/%s" % tmdb_id, {"append_to_response": "credits,translations,videos", "language": "en-US",
                                             "include_video_language": "en,null"})
    if not d:
        set_meta(mid, {"status": "notfound", "tv_tried": True}, replace=True)
        return
    md = build_meta_tv(d) if media == "tv" else build_meta(d)
    old = S.meta.get(mid) or {}
    if old.get("tmdb_id") != md["tmdb_id"] or old.get("media", "movie") != media:   # a different title: drop old images
        for k in ("p", "b"):
            try:
                os.remove(img_file(mid, k))
            except OSError:
                pass
    ok_p, ok_b = grab_images(mid, md)
    md.update({"schema": 4, "status": "ok", "poster": ok_p, "backdrop": ok_b, "overview_tried": True,
               "v": int(time.time())})
    set_meta(mid, md, replace=True)


def backfill_rd(mid, md):
    """One small TMDB call that only adds the release date (for "On this day"); never touches posters or other details."""
    tv = md.get("media") == "tv"
    d = tmdb_get("/%s/%s" % ("tv" if tv else "movie", md["tmdb_id"]), {"language": "en-US"}) or {}
    set_meta(mid, {"rd": (d.get("first_air_date" if tv else "release_date") or "")[:10]})


def needs_work(m):
    mid = m["id"]
    md = S.meta.get(mid)
    if S.tries.get(mid, 0) >= 3:
        return False
    if md is None:
        return True
    st = md.get("status")
    if st == "error":
        return True
    if st == "notfound" and not md.get("tv_tried"):   # tried before TV titles were supported: look once more
        return True
    if st == "ok":
        if md.get("schema", 1) < 4:   # older cache: re-read once to get trailers, popularity, countries + languages
            return True
        if not md.get("overview") and not md.get("overview_tried"):
            return True
        if md.get("tmdb_id") and "rd" not in md:
            return True
        if (md.get("poster_path") and not md.get("poster")) or (md.get("backdrop_path") and not md.get("backdrop")):
            return True
    return False


def visible_movies():
    hidden = S.cfg["hidden"]
    return [m for mid, m in S.all.items() if mid not in hidden]


def process():
    key = S.cfg.get("tmdb_key", "").strip()
    if not key:
        if S.last_error != "No TMDB key set. Open Settings > TMDB key.":
            S.last_error = "No TMDB key set. Open Settings > TMDB key."
            S.bump()
        return
    if S.bad_key == key:
        return
    if S.last_error:
        S.last_error = ""
        S.bump()
    todo = [m for m in visible_movies() if needs_work(m)]
    for m in todo:
        mid = m["id"]
        md = S.meta.get(mid)
        try:
            if md and md.get("status") == "ok" and md.get("tmdb_id"):
                # only images (or description) were missing
                if (not md.get("overview") and not md.get("overview_tried")) or md.get("schema", 1) < 4:
                    fetch_movie(m, md["tmdb_id"], md.get("media") or "movie")
                elif "rd" not in md:
                    backfill_rd(mid, md)
                else:
                    ok_p, ok_b = grab_images(mid, md)
                    S.tries[mid] = S.tries.get(mid, 0) + 1
                    set_meta(mid, {"poster": ok_p, "backdrop": ok_b, "v": int(time.time())})
            else:
                fetch_movie(m)
        except AuthError:
            S.bad_key = key
            S.last_error = "TMDB rejected your key. Check it in Settings > TMDB key."
            S.bump()
            return
        except NetError:
            S.last_error = "Can't reach TMDB (offline?). Will retry automatically."
            S.bump()
            return
        except Exception as e:
            S.tries[mid] = S.tries.get(mid, 0) + 1
            if not (md and md.get("status") == "ok"):
                set_meta(mid, {"status": "error", "err": str(e)[:200]})
            log("Details failed for", m["file"], "-", e)


TREND_FILE = os.path.join(CACHE_DIR, "trending.json")


def set_trending(ts, ids):
    S.trending = {"ts": ts, "ids": ids}
    S.trend_pos = {tid: i + 1 for i, tid in enumerate(ids)}


def load_trending():
    try:
        with open(TREND_FILE, "r", encoding="utf-8") as f:
            t = json.load(f)
        set_trending(t.get("ts", 0), [int(x) for x in t.get("ids", [])])
    except Exception:
        set_trending(0, [])


def refresh_trending():
    """TMDB's 'trending this week' list (up to ~200 movies). We match it against your library."""
    key = S.cfg.get("tmdb_key", "").strip()
    if not key or S.bad_key == key:
        return
    if time.time() - S.trending.get("ts", 0) < 6 * 3600:
        return
    ids, seen = [], set()
    for page in range(1, 11):
        data = tmdb_get("/trending/movie/week", {"page": page, "language": "en-US"})
        res = (data or {}).get("results") or []
        for r in res:
            if r.get("id") not in seen:
                seen.add(r["id"])
                ids.append(r["id"])
        if not res or page >= (data or {}).get("total_pages", 1):
            break
    if ids:
        set_trending(time.time(), ids)
        atomic_write(TREND_FILE, json.dumps(S.trending))
        S.bump()


def worker_loop():
    while True:
        S.wake.wait(20)
        S.wake.clear()
        try:
            process()
        except Exception as e:
            log("Worker error:", e)
        try:
            refresh_trending()
        except (AuthError, NetError):
            pass
        except Exception as e:
            log("Trending error:", e)
        try:
            if S.cfg.get("auto_scan", True) and time.time() - S.last_scan >= AUTO_SCAN_SECS:
                scan_all(settle=True, force=False)
                if S.scan_changed:
                    S.wake.set()
        except Exception as e:
            log("Auto-scan error:", e)
        try:
            if auto_backup_due():
                write_backup("auto")
        except Exception as e:
            log("Auto-backup error:", e)


# --------------------------------------------------------------------------- mpv / dialogs
def find_mpv():
    p = S.cfg.get("mpv_path", "").strip().strip('"')
    if p and os.path.isfile(p):
        return p
    cands = [os.path.join(APP_DIR, "mpv.exe"), os.path.join(APP_DIR, "mpv", "mpv.exe"), r"C:\mpv\mpv.exe"]
    for var, sub in (("ProgramFiles", r"mpv\mpv.exe"), ("ProgramFiles(x86)", r"mpv\mpv.exe"),
                     ("LocalAppData", r"Programs\mpv\mpv.exe"), ("LocalAppData", r"mpv\mpv.exe"),
                     ("UserProfile", r"scoop\apps\mpv\current\mpv.exe")):
        base = os.environ.get(var)
        if base:
            cands.append(os.path.join(base, sub))
    for var, sub in (("LocalAppData", r"Microsoft\WinGet\Links\mpv.exe"), ("UserProfile", r"scoop\shims\mpv.exe"),
                     ("ProgramData", r"chocolatey\bin\mpv.exe")):
        base = os.environ.get(var)
        if base:
            cands.append(os.path.join(base, sub))
    for var in ("ProgramFiles", "ProgramFiles(x86)", "LocalAppData", "UserProfile"):
        base = os.environ.get(var)
        if base and os.path.isdir(base):
            try:
                for d in os.listdir(base):
                    if d.lower().startswith("mpv"):
                        cands.append(os.path.join(base, d, "mpv.exe"))
            except OSError:
                pass
    cands += ["/Applications/mpv.app/Contents/MacOS/mpv", "/opt/homebrew/bin/mpv", "/usr/local/bin/mpv"]
    for c in cands:
        if os.path.isfile(c):
            return c
    return shutil.which("mpv") or ""


def play_file(path, start=0, sub="", fullscreen=False):
    """Returns (error, session). The session lets us read mpv's position (continue watching)."""
    mpv = find_mpv()
    if mpv:
        cmd = [mpv, "--terminal=no"]
        sess = None
        if S.cfg.get("auto_resume", True):
            if os.name == "nt":
                ep = "\\\\.\\pipe\\movielib-" + secrets.token_hex(6)
            else:
                ep = os.path.join(tempfile.gettempdir(), "movielib-%s.sock" % secrets.token_hex(6))
            sess = {"ipc": ep}
            cmd.append("--input-ipc-server=" + ep)
        if fullscreen:
            cmd.append("--fullscreen")
        if start and start > 0:
            cmd.append("--start=%d" % int(start))
        if sub == "__off__":
            cmd.append("--sid=no")
        elif sub:
            cmd.append("--sub-file=" + sub)
        cmd.append(path)
        try:
            proc = subprocess.Popen(cmd)
        except OSError as e:
            return "Could not start mpv: %s" % e, None
        if sess:
            sess["proc"] = proc
            sess["thr"] = threading.Thread(target=mpv_watch, args=(sess,), daemon=True)
            sess["thr"].start()
        return None, sess
    return "mpv was not found, so nothing was opened. Open Settings > TMDB key & tools and click Browse next to mpv to pick mpv.exe.", None


def browse_folder():
    with S.dialog_lock:
        try:
            import tkinter as tk
            from tkinter import filedialog
            r = tk.Tk()
            r.withdraw()
            r.attributes("-topmost", True)
            p = filedialog.askdirectory(parent=r, title="Choose a movies folder")
            r.destroy()
            return p or ""
        except Exception as e:
            log("Folder dialog failed:", e)
            return ""


def browse_mpv():
    with S.dialog_lock:
        try:
            import tkinter as tk
            from tkinter import filedialog
            r = tk.Tk()
            r.withdraw()
            r.attributes("-topmost", True)
            p = filedialog.askopenfilename(parent=r, title="Choose mpv.exe",
                                           filetypes=[("mpv", "mpv.exe mpv.com mpv"), ("All files", "*.*")])
            r.destroy()
            return p or ""
        except Exception as e:
            log("File dialog failed:", e)
            return ""


WM_EXT = {".mp3": "audio/mpeg", ".m4a": "audio/mp4", ".aac": "audio/aac", ".wav": "audio/wav",
          ".ogg": "audio/ogg", ".opus": "audio/ogg", ".flac": "audio/flac"}


def browse_audio():
    with S.dialog_lock:
        try:
            import tkinter as tk
            from tkinter import filedialog
            r = tk.Tk()
            r.withdraw()
            r.attributes("-topmost", True)
            p = filedialog.askopenfilename(parent=r, title="Choose a song for your Wrapped",
                                           filetypes=[("Music", "*.mp3 *.m4a *.aac *.wav *.ogg *.opus *.flac"), ("All files", "*.*")])
            r.destroy()
            return p or ""
        except Exception as e:
            log("File dialog failed:", e)
            return ""


def wrapped_music():
    """The song picked for Wrapped as (path, mime, shown name, version), or None."""
    for ext, mime in WM_EXT.items():
        p = os.path.join(APP_DIR, "wrapped_music" + ext)
        if os.path.isfile(p):
            return p, mime, S.cfg.get("wmusic_name") or ("wrapped_music" + ext), int(os.path.getmtime(p))
    return None


def clear_wrapped_music():
    for ext in WM_EXT:
        try:
            os.remove(os.path.join(APP_DIR, "wrapped_music" + ext))
        except OSError:
            pass
    S.cfg.pop("wmusic_name", None)


def set_wrapped_music(src):
    """Copy a music file next to the app. Returns an error text, or '' when it worked."""
    ext = os.path.splitext(src)[1].lower()
    if ext not in WM_EXT:
        return "Pick an mp3, m4a, wav, ogg or flac file."
    try:
        size = os.path.getsize(src)
    except OSError:
        return "Could not read that file."
    if size > 60 * 1024 * 1024:
        return "That file is over 60 MB. Pick a shorter song."
    clear_wrapped_music()
    try:
        shutil.copyfile(src, os.path.join(APP_DIR, "wrapped_music" + ext))
    except OSError as e:
        return "Could not copy the file: %s" % e
    S.cfg["wmusic_name"] = os.path.basename(src)[:120]
    save_config()
    return ""


# --------------------------------------------------------------------------- v6 helpers
# PIN lock, private movies, duplicates, backup, launch options, phone remote
def pin_is_set():
    return False


def hash_pin(pin, salt):
    return hashlib.pbkdf2_hmac("sha256", pin.encode("utf-8"), bytes.fromhex(salt), 120000).hex()


def check_pin(pin):
    p = S.cfg.get("pin") or {}
    if not p.get("hash"):
        return False
    return hmac.compare_digest(hash_pin(str(pin or ""), p["salt"]), p["hash"])


def try_pin(pin):
    """Returns "" when the PIN is right, otherwise a message. Slows down guessing."""
    now = time.time()
    if now < S.pin_block:
        return "Too many wrong PINs. Try again in %d seconds." % int(S.pin_block - now + 1)
    if check_pin(pin):
        S.pin_fails = 0
        return ""
    S.pin_fails += 1
    if S.pin_fails >= 5:
        S.pin_block = now + min(30 * 2 ** (S.pin_fails - 5), 900)
    return "Wrong PIN."


def set_pin(pin):
    salt = secrets.token_hex(16)
    with S.lock:
        S.cfg["pin"] = {"salt": salt, "hash": hash_pin(pin, salt)}
        S.unlocked, S.unlock_ts = True, time.time()
        save_config()
        S.bump()


def locked():
    """True while private movies must stay hidden."""
    if not pin_is_set():
        return False
    if S.unlocked and time.time() - S.unlock_ts < IDLE_LOCK_SECS:
        return False
    S.unlocked = False
    return True


def private_set():
    key = (S.scan_n, tuple(S.cfg["private"]), tuple(S.cfg["private_folders"]))
    if S.pcache[0] == key:
        return S.pcache[1]
    ids = set(S.cfg["private"])
    pf = [os.path.normcase(os.path.normpath(p)) for p in S.cfg["private_folders"]]
    if pf:
        for mid, m in S.all.items():
            np_ = os.path.normcase(os.path.normpath(m["path"]))
            if any(np_.startswith(f + os.sep) for f in pf):
                ids.add(mid)
    S.pcache = (key, ids)
    return ids


def shown_movies():
    """Movies that may be shown right now (not removed, and not private while locked)."""
    vis = visible_movies()
    if not locked():
        return vis
    ps = private_set()
    return [m for m in vis if m["id"] not in ps]


def quality_score(m):
    q = m.get("q") or {}
    rank = {"4K": 4, "1080p": 3, "720p": 2, "SD": 1}.get(q.get("res"), 2)
    return rank * 10 + (2 if q.get("hdr") else 0) + min(m.get("size", 0) / 1e9, 60) / 10.0


def dup_groups():
    """Movies that exist more than once on the PC (same TMDB movie, or same name + year)."""
    key = (S.version, locked())
    if S.dcache[0] == key:
        return S.dcache[1]
    groups = {}
    for m in shown_movies():
        if MULTIPART.search(m["file"]):
            continue
        md = S.meta.get(m["id"]) or {}
        if md.get("status") == "ok" and md.get("tmdb_id"):
            k = "t%s" % md["tmdb_id"]
        else:
            k = "n%s|%s" % (norm(m["title"]), m["year"] or "")
        groups.setdefault(k, []).append(m)
    out = {k: v for k, v in groups.items() if len(v) > 1}
    by_id = {m["id"]: len(v) for v in out.values() for m in v}
    S.dcache = (key, out, by_id)
    return out


def dup_list():
    out = []
    for ms in dup_groups().values():
        files = []
        for m in ms:
            q = m.get("q") or {}
            files.append({"id": m["id"], "file": m["file"], "folder": m["folder"], "size": m.get("size", 0),
                          "res": q.get("res", ""), "hdr": q.get("hdr", ""), "codec": q.get("codec", ""),
                          "score": quality_score(m)})
        files.sort(key=lambda f: -f["score"])
        for i, f in enumerate(files):
            f["best"] = (i == 0)
        md = S.meta.get(ms[0]["id"]) or {}
        out.append({"title": md.get("title") or ms[0]["title"], "year": md.get("year") or ms[0]["year"],
                    "files": files})
    out.sort(key=lambda g: g["title"].lower())
    return out


def do_play(mid, fresh=False, remote=False, fullscreen=False, start_at=None):
    m = S.all.get(mid)
    if not m or ((remote or locked()) and mid in private_set()):
        return {"error": "Movie not found. Try Rescan."}
    if not os.path.isfile(m["path"]):
        return {"error": "File not found. Is the drive plugged in?"}
    start = 0
    r = S.cfg["resume"].get(mid)
    if r and not fresh:
        start = r.get("secs", 0) or 0
    if start_at is not None:
        try:
            start = max(0, int(start_at))
        except (TypeError, ValueError):
            pass
    sub = S.cfg["subpick"].get(mid, "")
    subarg = ""
    if sub == "__off__":
        subarg = "__off__"
    elif sub:
        cand = os.path.join(m["folder"], *sub.split("/"))
        if os.path.isfile(cand):
            subarg = cand
    err, sess = play_file(m["path"], start, subarg, fullscreen)
    if err:
        return {"error": err}
    if sess:
        sess.update({"t0": time.time(), "t": 0, "len": 0, "saved": -100})
        S.sessions[mid] = sess
    with S.lock:
        changed = False
        if mid not in S.cfg["watched"]:
            S.cfg["watched"].append(mid)
            changed = True
        if mid in S.cfg["new"]:
            del S.cfg["new"][mid]
            changed = True
        if changed:
            save_config()
            S.bump()
    return {"ok": True, "start": fmt_time(start) if start else ""}


def effective_goal():
    """The goal as the UI should see it: a goal set for next year takes over once that year begins."""
    g = dict(S.cfg.get("goal") or {})
    nx = g.get("next")
    if isinstance(nx, dict) and nx.get("n"):
        cy = time.localtime().tm_year
        if nx.get("y") == cy:
            g["year"] = nx["n"]
        elif isinstance(nx.get("y"), int) and nx["y"] < cy:
            g.pop("next", None)
    return g


def export_backup(everything=False):
    """Everything personal: watched, My List, ratings, notes, resume marks, the diary, likes, collections,
    Letterboxd imports, custom lists and the yearly goal. `everything` also includes private films (local copies only)."""
    cfg = S.cfg
    ids = (set(cfg["watched"]) | set(cfg["mylist"]) | set(cfg["ratings"]) | set(cfg["notes"]) | set(cfg["resume"])
           | set(k for k, v in cfg["diary"].items() if v) | set(cfg["liked"]))
    lk, ps = (locked() and not everything), private_set()
    out = {}
    for mid in ids:
        if lk and mid in ps:
            continue
        m = S.all.get(mid) or {}
        h = cfg["hidden"].get(mid) or {}
        md = S.meta.get(mid) or {}
        e = {"file": m.get("file") or h.get("file") or "", "title": md.get("title") or m.get("title") or ""}
        if mid in cfg["watched"]:
            e["watched"] = True
        if mid in cfg["mylist"]:
            e["mylist"] = True
        if mid in cfg["liked"]:
            e["liked"] = True
        if mid in cfg["ratings"]:
            e["rating"] = cfg["ratings"][mid]
        if cfg["notes"].get(mid):
            e["note"] = cfg["notes"][mid]
        if mid in cfg["resume"]:
            e["resume"] = cfg["resume"][mid]
        if cfg["diary"].get(mid):
            e["diary"] = cfg["diary"][mid]
        out[mid] = e
    colls = {}
    for cn, cids in cfg["collections"].items():
        colls[cn] = [f for f in ((S.all.get(i) or {}).get("file") or (cfg["hidden"].get(i) or {}).get("file") or ""
                                 for i in cids if not (lk and i in ps)) if f]
    return {"app": "movie-library", "backup": 2, "exported": time.strftime("%Y-%m-%d %H:%M:%S"), "movies": out,
            "collections": colls, "lb": cfg.get("lb") or {}, "smart": cfg.get("smart") or [],
            "rlists": cfg.get("rlists") or [], "goal": cfg.get("goal") or {}}


def import_backup(data):
    if not isinstance(data, dict) or data.get("app") != "movie-library" or not isinstance(data.get("movies"), dict):
        return None, "That file is not a Letterboxd backup."
    with S.lock:
        by_file = {}
        for m in S.all.values():
            by_file.setdefault(m["file"].lower(), m["id"])
        matched = skipped = 0
        diary_added = [0]
        for oid, e in data["movies"].items():
            if not isinstance(e, dict):
                continue
            mid = oid if oid in S.all else by_file.get(str(e.get("file") or "").lower())
            if not mid:
                skipped += 1
                continue
            matched += 1
            if e.get("watched") and mid not in S.cfg["watched"]:
                S.cfg["watched"].append(mid)
            if e.get("mylist") and mid not in S.cfg["mylist"]:
                S.cfg["mylist"].append(mid)
            try:
                r = round(max(0.0, min(5.0, float(e.get("rating") or 0))) * 2) / 2   # keep half stars
                r = int(r) if r == int(r) else r
            except (TypeError, ValueError):
                r = 0
            if r:
                S.cfg["ratings"][mid] = r
            if e.get("liked") and mid not in S.cfg["liked"]:
                S.cfg["liked"].append(mid)
            if isinstance(e.get("diary"), list):
                have = S.cfg["diary"].setdefault(mid, [])
                seen = {(x.get("d"), bool(x.get("rw"))) for x in have if isinstance(x, dict)}
                for x in e["diary"]:
                    if not isinstance(x, dict) or not re.match(r"^\d{4}-\d{2}-\d{2}$", str(x.get("d") or "")):
                        continue
                    key = (x["d"], bool(x.get("rw")))
                    if key in seen:
                        continue
                    seen.add(key)
                    have.append({k: v for k, v in x.items() if k in ("d", "rw", "lb", "est", "rv", "sp", "tg", "note")
                                 and isinstance(v, (str, int, float, bool))})
                    diary_added[0] += 1
            if e.get("note"):
                S.cfg["notes"][mid] = str(e["note"])[:2000]
            rs = e.get("resume")
            if isinstance(rs, dict):
                try:
                    S.cfg["resume"][mid] = {"secs": int(rs.get("secs") or 0), "at": str(rs.get("at") or "")}
                except (TypeError, ValueError):
                    pass
        cs = data.get("collections")
        if isinstance(cs, dict):
            for cn, files in cs.items():
                cn = str(cn).strip()[:60]
                if not cn or not isinstance(files, list):
                    continue
                lst = S.cfg["collections"].setdefault(cn, [])
                for fn in files:
                    mid = by_file.get(str(fn or "").lower())
                    if mid and mid not in lst:
                        lst.append(mid)
        lb_added = 0
        if isinstance(data.get("lb"), dict):
            for k, rec in data["lb"].items():
                if isinstance(rec, dict) and k not in S.cfg["lb"]:
                    S.cfg["lb"][k] = rec
                    lb_added += 1
        for key in ("smart", "rlists"):
            if isinstance(data.get(key), list):
                have = [json.dumps(x, sort_keys=True) for x in S.cfg.get(key, [])]
                for x in data[key]:
                    if json.dumps(x, sort_keys=True) not in have:
                        S.cfg.setdefault(key, []).append(x)
        g = data.get("goal")
        if isinstance(g, dict) and not S.cfg.get("goal"):
            S.cfg["goal"] = {k: int(v) for k, v in g.items() if k in ("year", "month") and str(v).isdigit()}
            nx = g.get("next")
            if isinstance(nx, dict) and str(nx.get("y")).isdigit() and str(nx.get("n")).isdigit():
                S.cfg["goal"]["next"] = {"y": int(nx["y"]), "n": int(nx["n"])}
        save_config()
        S.bump()
    return {"matched": matched, "skipped": skipped, "diary": diary_added[0], "lb": lb_added}, ""

# ---- automatic + one-click backups, kept in a folder next to the app
BACKUP_DIR = os.path.join(APP_DIR, "backups")
BK_NAME = re.compile(r"^letterboxd-(auto|manual)-\d{8}-\d{6}\.json$")


def list_backups():
    try:
        names = [n for n in os.listdir(BACKUP_DIR) if BK_NAME.match(n)]
    except OSError:
        return []
    out = []
    for n in names:
        try:
            st = os.stat(os.path.join(BACKUP_DIR, n))
            out.append({"name": n, "size": st.st_size, "time": time.strftime("%Y-%m-%d %H:%M", time.localtime(st.st_mtime)),
                        "auto": "-auto-" in n, "t": st.st_mtime})
        except OSError:
            pass
    out.sort(key=lambda x: -x["t"])
    return out


def write_backup(tag="manual"):
    os.makedirs(BACKUP_DIR, exist_ok=True)
    with S.lock:
        data = export_backup(everything=True)
    name = "letterboxd-%s-%s.json" % (tag, time.strftime("%Y%m%d-%H%M%S"))
    atomic_write(os.path.join(BACKUP_DIR, name), json.dumps(data, ensure_ascii=False))
    for old in [b for b in list_backups() if b["auto"]][14:]:      # keep the newest 14 automatic copies
        try:
            os.remove(os.path.join(BACKUP_DIR, old["name"]))
        except OSError:
            pass
    return name


def auto_backup_due():
    has_data = any(S.cfg.get(k) for k in ("diary", "ratings", "watched", "liked", "mylist", "lb"))
    if not has_data:
        return False
    autos = [b for b in list_backups() if b["auto"]]
    return not autos or time.time() - autos[0]["t"] > 20 * 3600


# ---- launch options (own window, start with Windows)
def autostart_path():
    if os.name != "nt" or not os.environ.get("APPDATA"):
        return ""
    return os.path.join(os.environ["APPDATA"], "Microsoft", "Windows", "Start Menu", "Programs", "Startup",
                        "MovieLibrary.vbs")


def autostart_on():
    p = autostart_path()
    return bool(p) and os.path.isfile(p)


def set_autostart(on):
    p = autostart_path()
    if not p:
        return "Start with Windows only works on Windows."
    try:
        if not on:
            if os.path.isfile(p):
                os.remove(p)
            return ""
        if getattr(sys, "frozen", False):
            cmd = '"%s"' % sys.executable
        else:
            pyw = os.path.join(os.path.dirname(sys.executable), "pythonw.exe")
            if not os.path.isfile(pyw):
                pyw = sys.executable
            cmd = '"%s" "%s"' % (pyw, os.path.abspath(__file__))
        vbs = ('Set s = CreateObject("WScript.Shell")\r\ns.CurrentDirectory = "%s"\r\ns.Run "%s", 0, False\r\n'
               % (APP_DIR.replace('"', '""'), cmd.replace('"', '""')))
        with open(p, "w", encoding="utf-8") as f:
            f.write(vbs)
        return ""
    except Exception as e:
        return "Could not change the startup setting: %s" % e


def find_app_browser():
    names = (("Microsoft", "Edge", "Application", "msedge.exe"), ("Google", "Chrome", "Application", "chrome.exe"))
    for var in ("ProgramFiles(x86)", "ProgramFiles", "LocalAppData"):
        base = os.environ.get(var)
        if base:
            for n in names:
                c = os.path.join(base, *n)
                if os.path.isfile(c):
                    return c
    for n in ("msedge", "chrome", "google-chrome", "chromium", "chromium-browser"):
        p = shutil.which(n)
        if p:
            return p
    return ""


def open_app_window(url):
    """Open the app in its own window (no address bar) using Edge/Chrome, or the normal browser."""
    if S.cfg.get("app_window", True):
        exe = find_app_browser()
        if exe:
            try:
                subprocess.Popen([exe, "--app=" + url, "--window-size=1400,900"])
                return
            except Exception as e:
                log("App window failed:", e)
    webbrowser.open(url)


def free_port():
    with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as s:
        s.bind(("127.0.0.1", 0))
        return s.getsockname()[1]


def mpv_watch(sess):
    """Reads mpv's play position over its control pipe (own thread; ends when mpv closes)."""
    ep, f, sock = sess["ipc"], None, None
    end = time.time() + 30
    while f is None and time.time() < end:
        proc = sess.get("proc")
        if proc is not None and proc.poll() not in (None, 0):
            return                                   # mpv failed to start
        try:
            if os.name == "nt":
                f = open(ep, "r+b", 0)
            else:
                sock = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
                sock.connect(ep)
                f = sock.makefile("rwb", 0)
        except OSError:
            if sock:
                sock.close()
                sock = None
            time.sleep(0.25)
    if f is None:
        return
    try:
        for i, name in ((1, "time-pos"), (2, "duration")):
            f.write((json.dumps({"command": ["observe_property", i, name]}) + "\n").encode("ascii"))
        while True:
            line = f.readline()
            if not line:
                break
            try:
                ev = json.loads(line.decode("utf-8", "replace"))
            except ValueError:
                continue
            if ev.get("event") != "property-change" or ev.get("data") is None:
                continue
            if ev.get("name") == "time-pos":
                sess["t"] = int(ev["data"])
            elif ev.get("name") == "duration":
                sess["len"] = int(ev["data"])
            sess["ok"] = True
    except (OSError, ValueError, TypeError):
        pass
    finally:
        try:
            f.close()
            if sock:
                sock.close()
        except Exception:
            pass


def save_resume(mid, t, ln):
    with S.lock:
        pct = int(t * 100 / ln) if ln else 0
        S.cfg["resume"][mid] = {"secs": int(t), "at": fmt_time(t), "pct": pct, "auto": True}
        save_config()
        S.bump()


def track_one(mid, sess):
    proc, thr = sess.get("proc"), sess.get("thr")
    alive = proc is None or proc.poll() is None or (thr is not None and thr.is_alive())
    if alive:
        t, ln = sess.get("t", 0), sess.get("len", 0)
        if sess.get("ok") and ln > 0 and t >= 60 and t / ln < 0.92 and t - sess["saved"] >= 60:
            sess["saved"] = t
            save_resume(mid, t, ln)
        if sess.get("ok") or time.time() - sess["t0"] < 90:
            return                              # playing, or mpv still starting up
    # mpv closed (or never answered): store the last place we saw
    S.sessions.pop(mid, None)
    t, ln = sess.get("t", 0), sess.get("len", 0)
    if not sess.get("ok") or not ln:
        return
    if t / ln >= 0.92:                      # finished the movie
        with S.lock:
            if mid in S.cfg["resume"]:
                del S.cfg["resume"][mid]
            if mid not in S.cfg["watched"]:
                S.cfg["watched"].append(mid)
            save_config()
            S.bump()
    elif t >= 60:
        save_resume(mid, t, ln)


def track_loop():
    while True:
        time.sleep(5)
        for mid, sess in list(S.sessions.items()):
            try:
                track_one(mid, sess)
            except Exception as e:
                log("Tracker error:", e)


def close_watch():
    """Quit when the app window was closed (and nothing else needs the app)."""
    while True:
        time.sleep(1)
        ca = S.closing_at
        if not ca or time.time() - ca < 8 or S.last_poll > ca:
            continue
        if not S.cfg.get("quit_on_close", True) or S.remote or S.sessions:
            continue
        os._exit(0)


def sub_choices(m):
    """Subtitle files that can be picked for this movie (paths relative to its folder, with / )."""
    dp = m["folder"]
    out = []

    def add(d, pre):
        try:
            names = sorted(os.listdir(d))[:300]
        except OSError:
            return
        for f in names:
            if os.path.splitext(f)[1].lower() in SUB_EXT and os.path.isfile(os.path.join(d, f)):
                out.append(pre + f)

    add(dp, "")
    try:
        for d in sorted(os.listdir(dp)):
            if d.lower() in SUB_DIRS and os.path.isdir(os.path.join(dp, d)):
                add(os.path.join(dp, d), d + "/")
    except OSError:
        pass
    stem = os.path.splitext(m["file"])[0].lower()
    out.sort(key=lambda r: (not r.lower().startswith(stem), r.lower()))
    return out[:80]


def cleanup_report():
    messy, tiny, nomatch = [], [], []
    for m in shown_movies():
        md = S.meta.get(m["id"]) or {}
        ok = md.get("status") == "ok"
        stem, ext = os.path.splitext(m["file"])
        title = (md.get("title") if ok else "") or m["title"]
        year = (md.get("year") if ok else "") or m["year"]
        tidy = re.sub(r'[<>:"/\\|?*]', "", str(title)).strip() or stem
        if year:
            tidy += " (%s)" % year
        res = (m.get("q") or {}).get("res")
        if res:
            tidy += " [%s]" % res
        tidy += ext
        junk = (QUALITY.search(stem) or stem.count(".") >= 2 or "_" in stem
                or re.search(r"(www\.|\.com|\.net|\.org|\[[^\]]*\])", stem, re.I))
        if junk and tidy != m["file"] and len(messy) < 300:
            messy.append({"id": m["id"], "file": m["file"], "folder": m["folder"], "tidy": tidy})
        if m.get("size", 0) < 100 * 1024 * 1024 and len(tiny) < 200:
            tiny.append({"id": m["id"], "file": m["file"], "folder": m["folder"], "size": m.get("size", 0)})
        if md.get("status") in ("notfound", "error") and len(nomatch) < 200:
            nomatch.append({"id": m["id"], "file": m["file"], "folder": m["folder"]})
    messy.sort(key=lambda x: x["file"].lower())
    return {"messy": messy, "tiny": tiny, "nomatch": nomatch}


# --------------------------------------------------------------------------- API views
def view_ctx():
    """Lookup tables built once per /api/movies call (list scans per film were O(n^2))."""
    dup_groups()
    colls = {}
    for n, ids in S.cfg["collections"].items():
        for i in ids:
            colls.setdefault(i, []).append(n)
    return {"w": set(S.cfg["watched"]), "l": set(S.cfg["mylist"]), "pr": set(S.cfg["private"]),
            "ps": private_set(), "dup": S.dcache[2], "colls": colls, "now": time.time()}


def movie_view(m, c=None):
    if c is None:
        c = view_ctx()
    md = S.meta.get(m["id"], {})
    has_local = bool(m["local_poster"]) and os.path.isfile(m["local_poster"])
    has_custom = bool(custom_poster(m["id"]))
    return {
        "id": m["id"], "file": m["file"], "folder": m["folder"],
        "title": md.get("title") or m["title"],
        "year": md.get("year") or m["year"],
        "added": m["added"],
        "status": md.get("status", "pending"),
        "runtime": md.get("runtime", 0), "rating": md.get("rating", 0),
        "genres": md.get("genres", []), "overview": md.get("overview", ""),
        "media": md.get("media", "movie"), "rd": md.get("rd", ""), "countries": md.get("countries", []), "lang": md.get("lang", ""),
        "seasons": md.get("seasons", 0), "episodes": md.get("episodes", 0),
        "tagline": md.get("tagline", ""), "director": md.get("director", ""),
        "cast": md.get("cast", []),
        "poster": has_custom or has_local or bool(md.get("poster")), "custom": has_custom,
        "backdrop": bool(md.get("backdrop")),
        "v": (md.get("v", 0) or int(m["added"])) + int(S.cfg.get("pv", {}).get(m["id"], 0)),
        "watched": m["id"] in c["w"],
        "mylist": m["id"] in c["l"],
        "trailer": md.get("trailer", ""), "popularity": md.get("popularity", 0),
        "trend": S.trend_pos.get(md.get("tmdb_id"), 0) if md.get("tmdb_id") else 0,
        "size": m.get("size", 0), "res": (m.get("q") or {}).get("res", ""), "hdr": (m.get("q") or {}).get("hdr", ""),
        "codec": (m.get("q") or {}).get("codec", ""), "audio": (m.get("q") or {}).get("audio", []),
        "src": (m.get("q") or {}).get("src", ""), "subs": m.get("subs", []),
        "private": m["id"] in c["pr"], "pfolder": m["id"] in c["ps"] and m["id"] not in c["pr"],
        "my_rating": S.cfg["ratings"].get(m["id"], 0), "note": S.cfg["notes"].get(m["id"], ""),
        "resume_on": m["id"] in S.cfg["resume"], "resume_at": (S.cfg["resume"].get(m["id"]) or {}).get("at", ""),
        "new": S.cfg["new"].get(m["id"], 0) > c["now"] - NEW_DAYS * 86400,
        "collection": md.get("collection", ""), "cid": md.get("collection_id", 0),
        "colls": c["colls"].get(m["id"], []),
        "resume_pct": (S.cfg["resume"].get(m["id"]) or {}).get("pct", 0),
        "subpick": S.cfg["subpick"].get(m["id"], ""),
        "dup": c["dup"].get(m["id"], 0),
        "diary": S.cfg["diary"].get(m["id"], []), "tmdb": md.get("tmdb_id") or 0, "liked": m["id"] in S.cfg["liked"],
        "adult": (m["id"] in S.cfg["adult"]) or (bool((S.cfg["studios"].get(m["id"]) or {}).get("ad")) and m["id"] not in S.cfg["notadult"]),
    }


def state_view():
    with S.lock:
        counts = {}
        for m in S.all.values():
            if m["id"] not in S.cfg["hidden"]:
                counts[m["root"]] = counts.get(m["root"], 0) + 1
        lk = locked()
        ps = private_set()
        pf = [os.path.normcase(os.path.normpath(p)) for p in S.cfg["private_folders"]]
        folders = [{"path": p, "exists": os.path.isdir(p), "count": counts.get(p, 0),
                    "private": os.path.normcase(os.path.normpath(p)) in pf}
                   for p in S.cfg["folders"] if not (lk and os.path.normcase(os.path.normpath(p)) in pf)]
        hidden = [{"id": k, "file": v.get("file", k), "path": v.get("path", "")} for k, v in S.cfg["hidden"].items()
                  if not (lk and k in ps)]
        vis = visible_movies()
        pending = 0
        if S.cfg.get("tmdb_key") and S.bad_key != S.cfg.get("tmdb_key", "").strip():
            pending = sum(1 for m in vis if needs_work(m))
        return {
            "app": "movie-library", "ver": VERSION, "version": S.version, "goal": effective_goal(),
            "pending": pending, "last_error": S.last_error,
            "has_key": bool(S.cfg.get("tmdb_key")), "key": S.cfg.get("tmdb_key", ""),
            "folders": folders, "hidden": hidden, "mpv": find_mpv(), "total": len(vis) if not lk else len(shown_movies()),
            "trend_ts": S.trending.get("ts", 0), "trend_n": len(S.trending.get("ids", [])),
            "pin_set": False, "locked": False, "smart": S.cfg["smart"], "rlists": S.cfg["rlists"],
            "colls": sorted(S.cfg["collections"].keys(), key=lambda s: s.lower()),
            "quit_on_close": bool(S.cfg.get("quit_on_close", True)), "auto_resume": bool(S.cfg.get("auto_resume", True)),
            "new_count": sum(1 for m in shown_movies() if S.cfg["new"].get(m["id"], 0) > time.time() - NEW_DAYS * 86400),
            "playing": [{"id": k, "t": v.get("t", 0), "len": v.get("len", 0)} for k, v in list(S.sessions.items()) if v.get("ok")],
            "dupes": len(dup_groups()),
            "app_window": bool(S.cfg.get("app_window", True)), "auto_scan": bool(S.cfg.get("auto_scan", True)),
            "autostart": autostart_on(), "can_autostart": bool(autostart_path()),
        }



# --------------------------------------------------------------------------- v7: diary, export, people
PEOPLE = {}


def letterboxd_csv():
    out = io.StringIO()
    w = csv.writer(out)
    w.writerow(["Title", "Year", "tmdbID", "Rating", "WatchedDate", "Rewatch", "Tags", "Review"])
    with S.lock:
        for m in visible_movies():
            mid = m["id"]
            md = S.meta.get(mid, {})
            title = md.get("title") or m["title"]
            year = md.get("year") or m["year"] or ""
            rate = S.cfg["ratings"].get(mid, 0)
            ents = S.cfg["diary"].get(mid, [])
            if not ents and mid not in S.cfg["watched"] and not rate:
                continue
            rr = ("%g" % rate) if rate else ""
            tid = md.get("tmdb_id") or ""
            if ents:
                for e in sorted(ents, key=lambda e: e.get("d", "")):
                    w.writerow([title, year, tid, rr, e.get("d", ""), "true" if e.get("rw") else "", ", ".join(e.get("tg") or []), e.get("rv", "")])
            else:
                w.writerow([title, year, tid, rr, "", ""])
    return out.getvalue().encode("utf-8")


def person_info(name):
    key = name.strip().lower()
    if key in PEOPLE:
        return PEOPLE[key]
    res = (tmdb_get("/search/person", {"query": name, "language": "en-US"}) or {}).get("results", [])
    if not res:
        return {"error": "No TMDB profile found for " + name + "."}
    mine = {v.get("tmdb_id") for v in S.meta.values() if v.get("tmdb_id")}

    def score(r):
        return (sum(1 for k in r.get("known_for", []) if k.get("id") in mine), r.get("popularity", 0))
    pick = max(res[:6], key=score)
    d = tmdb_get("/person/%d" % pick["id"], {"language": "en-US", "append_to_response": "movie_credits"}) or {}
    mc = d.get("movie_credits") or {}
    films = {}
    for c in mc.get("cast", []):
        films[c["id"]] = dict(c, role="Actor")
    for c in mc.get("crew", []):
        if c.get("job") == "Director":
            films[c["id"]] = dict(c, role="Director")
    lst = sorted(films.values(), key=lambda c: -(c.get("popularity") or 0))[:40]
    out = {
        "name": d.get("name") or name, "bio": (d.get("biography") or "").strip(),
        "photo": ("https://image.tmdb.org/t/p/w342" + d["profile_path"]) if d.get("profile_path") else "",
        "birthday": d.get("birthday") or "", "deathday": d.get("deathday") or "",
        "place": d.get("place_of_birth") or "", "dept": d.get("known_for_department") or "",
        "films": [{"id": c["id"], "title": c.get("title") or "", "year": (c.get("release_date") or "")[:4],
                   "poster": c.get("poster_path") or "", "role": c["role"]} for c in lst],
    }
    PEOPLE[key] = out
    return out



PAGEINFO = {}
CERT_MAP = {"G": "All ages", "PG": "PG", "PG-13": "13+", "R": "17+", "NC-17": "18+", "TV-MA": "18+", "TV-14": "14+",
            "TV-PG": "PG", "TV-G": "All ages", "TV-Y": "All ages", "TV-Y7": "7+", "12A": "12+", "U": "U"}


def cert_label(c):
    c = (c or "").strip()
    if c.isdigit():
        return c + "+"
    return CERT_MAP.get(c.upper(), c)


def page_info(mid):
    """Age rating, language, extra stills and where-to-watch for the poster page (cached for 30 days)."""
    md = S.meta.get(mid) or {}
    tid = md.get("tmdb_id")
    if not tid:
        return {"error": "This movie has no TMDB match yet."}
    tv = md.get("media") == "tv"
    key = ("tv%s" % tid) if tv else tid          # a TV id can equal a movie id, so keep them apart
    if key in PAGEINFO:
        return PAGEINFO[key]
    fp = os.path.join(CACHE_DIR, "page_%s.json" % key)
    try:
        if os.path.isfile(fp) and time.time() - os.path.getmtime(fp) < 30 * 86400:
            with open(fp, "r", encoding="utf-8") as f:
                PAGEINFO[key] = json.load(f)
            return PAGEINFO[key]
    except Exception:
        pass
    if tv:
        d = tmdb_get("/tv/%d" % tid, {"language": "en-US", "append_to_response": "content_ratings,images,watch/providers",
                                      "include_image_language": "en,null"})
    else:
        d = tmdb_get("/movie/%d" % tid, {"language": "en-US", "append_to_response": "release_dates,images,watch/providers",
                                         "include_image_language": "en,null"})
    if not d:
        return {"error": "TMDB has no page data for this movie."}
    region = (S.cfg.get("region") or "").upper()
    rd = (d.get("release_dates") or {}).get("results", [])

    def cert_in(rg):
        for r in rd:
            if r.get("iso_3166_1") == rg:
                cs = [x for x in r.get("release_dates", []) if (x.get("certification") or "").strip()]
                cs.sort(key=lambda x: 0 if x.get("type") == 3 else 1)
                if cs:
                    return cs[0]["certification"].strip()
        return ""
    cert = ""
    for rg in [r for r in (region, "US", "GB") if r] + [r.get("iso_3166_1") for r in rd]:
        cert = cert_in(rg)
        if cert:
            break
    if tv:
        crs = (d.get("content_ratings") or {}).get("results", [])
        cert = next((x.get("rating") for rg in [r for r in (region, "US", "GB") if r] for x in crs
                     if x.get("iso_3166_1") == rg and x.get("rating")), "") or next((x.get("rating") for x in crs if x.get("rating")), "")
    code = d.get("original_language") or ""
    lang = next((l.get("english_name") for l in d.get("spoken_languages", []) if l.get("iso_639_1") == code), "") or code.upper()
    bd = [b for b in (d.get("images") or {}).get("backdrops", []) if b.get("file_path") and b["file_path"] != md.get("backdrop_path")]
    bd.sort(key=lambda b: (0 if not b.get("iso_639_1") else 1, -(b.get("vote_average") or 0)))
    wp = (d.get("watch/providers") or {}).get("results", {}) or {}
    reg = next((r for r in [x for x in (region, "US", "GB", "CA", "AU") if x] + list(wp)
                if r in wp and any(wp[r].get(k) for k in ("flatrate", "rent", "buy"))), "")
    prov, link = [], ""
    if reg:
        seen = set()
        for k in ("flatrate", "rent", "buy"):
            for p in wp[reg].get(k, []):
                if p.get("provider_id") not in seen and p.get("logo_path"):
                    seen.add(p.get("provider_id"))
                    prov.append({"name": p.get("provider_name", ""), "logo": p["logo_path"]})
        link = wp[reg].get("link", "")
    orig = (d.get("original_title") or d.get("original_name") or "").strip()
    out = {"cert": cert_label(cert), "lang": lang, "stills": [b["file_path"] for b in bd[:13]],
           "orig": orig if orig and norm(orig) != norm(d.get("title") or d.get("name") or "") else "",
           "providers": prov[:8], "region": reg, "link": link}
    PAGEINFO[key] = out
    try:
        atomic_write(fp, json.dumps(out))
    except Exception:
        pass
    return out


# --------------------------------------------------------------------------- Letterboxd import
def lb_norm(t):
    t = unicodedata.normalize("NFKD", (t or "").lower().replace("&", "and"))
    t = "".join(c for c in t if not unicodedata.combining(c))
    return re.sub(r"[^a-z0-9]+", "", t)


def lb_rows(name, text):
    nm = name.lower().replace("\\", "/")
    if "likes/" in nm or "reviews" in nm or "comments" in nm or "lists/" in nm:
        return []
    rd = csv.DictReader(io.StringIO(text))
    hdr = [(h or "").strip().lower() for h in (rd.fieldnames or [])]
    if "watchlist" in nm:
        kind = "watchlist"
    elif "watched date" in hdr or "watcheddate" in hdr:
        kind = "diary"
    elif "rating" in hdr or "rating10" in hdr:
        kind = "ratings"
    else:
        kind = "watched"
    out = []
    for row in rd:
        r = {(k or "").strip().lower(): (v or "").strip() for k, v in row.items() if k}
        t = r.get("name") or r.get("title")
        if not t:
            continue
        try:
            y = int(float(r.get("year") or 0))
        except ValueError:
            y = 0
        try:
            rate = float(r.get("rating") or 0)
            if not rate and r.get("rating10"):
                rate = float(r["rating10"]) / 2
        except ValueError:
            rate = 0
        d = (r.get("watched date") or r.get("watcheddate") or "")[:10]
        if d and not re.match(r"^\d{4}-\d{2}-\d{2}$", d):
            d = ""
        rw = r.get("rewatch", "").lower() in ("yes", "true", "1")
        ld = (r.get("date") or "")[:10]
        if ld and not re.match(r"^\d{4}-\d{2}-\d{2}$", ld):
            ld = ""
        out.append((kind, t, y, r.get("letterboxd uri") or r.get("letterboxduri") or "", rate, d, rw, ld))
    return out


def lb_import(files):
    n = 0
    with S.lock:
        store = S.cfg["lb"]
        for name, data in files:
            blobs = []
            if name.lower().endswith(".zip"):
                try:
                    with zipfile.ZipFile(io.BytesIO(data)) as z:
                        for zn in z.namelist():
                            if zn.lower().endswith(".csv"):
                                blobs.append((zn, z.read(zn)))
                except Exception:
                    continue
            else:
                blobs.append((name, data))
            for bn, bd in blobs:
                for kind, t, y, uri, rate, d, rw, ld in lb_rows(bn, bd.decode("utf-8-sig", "replace")):
                    key = lb_norm(t) + "|" + str(y)
                    rec = store.setdefault(key, {"t": t, "y": y, "u": "", "w": False, "r": 0, "wl": False, "d": []})
                    n += 1
                    if uri:
                        rec["u"] = uri
                    if kind == "watched":
                        rec["w"] = True
                    elif kind == "ratings":
                        rec["w"] = True
                        rec["r"] = rate or rec["r"]
                    elif kind == "diary":
                        rec["w"] = True
                        if rate:
                            rec["r"] = rate
                        if d and not any(e["d"] == d for e in rec["d"]):
                            rec["d"] = [e for e in rec["d"] if not e.get("est")]
                            rec["d"].append({"d": d, "rw": rw, "lb": 1})
                        elif d:
                            for e in rec["d"]:
                                if e["d"] == d:
                                    e["lb"] = 1
                    elif kind == "watchlist":
                        rec["wl"] = True
                    if ld and kind != "watchlist" and (not rec.get("fd") or ld < rec["fd"]):
                        rec["fd"] = ld
        # films with no watched date: use the day you logged them on Letterboxd, unless it looks like a bulk import day
        bulk = {}
        for rec in store.values():
            if rec.get("fd") and not any(not e.get("est") for e in rec["d"]):
                bulk[rec["fd"]] = bulk.get(rec["fd"], 0) + 1
        for rec in store.values():
            if rec.get("w") and rec.get("fd") and not rec["d"] and bulk.get(rec["fd"], 0) <= 25:
                rec["d"].append({"d": rec["fd"], "rw": False, "lb": 1, "est": 1})
        save_config()
    return n


def lb_index():
    idx = {}
    for m in visible_movies():
        md = S.meta.get(m["id"], {})
        try:
            y = int(md.get("year") or m["year"] or 0)
        except (TypeError, ValueError):
            y = 0
        idx.setdefault(lb_norm(md.get("title") or m["title"]), []).append((m["id"], y))
    return idx


def lb_match(rec, idx):
    best = None
    for mid, y in idx.get(lb_norm(rec["t"]), []):
        if rec["y"] and y and rec["y"] == y:
            return mid
        if not rec["y"] or not y or abs(rec["y"] - y) <= 1:
            best = best or mid
    return best


def lb_apply():
    """Copy ratings, watched flags, diary dates and watchlist from Letterboxd onto films that are on this PC."""
    with S.lock:
        idx = lb_index()
        c = S.cfg
        for rec in c["lb"].values():
            mid = lb_match(rec, idx)
            if not mid:
                continue
            if rec["r"] and mid not in c["ratings"]:
                c["ratings"][mid] = max(0.5, min(5, round(rec["r"] * 2) / 2))
            if rec["w"] and mid not in c["watched"]:
                c["watched"].append(mid)
            elif rec["wl"] and not rec["w"] and mid not in c["mylist"]:
                c["mylist"].append(mid)
            if rec["d"]:
                ents = c["diary"].setdefault(mid, [])
                for e in rec["d"]:
                    if not any(x.get("d") == e["d"] for x in ents):
                        ne = {"d": e["d"], "rw": bool(e["rw"]), "lb": 1}
                        if e.get("est"):
                            ne["est"] = 1
                        ents.append(ne)
        save_config()
        S.bump()


def lb_off():
    with S.lock:
        idx = lb_index()
        return [dict(r, k=k) for k, r in S.cfg["lb"].items() if not lb_match(r, idx)]


LB_BUSY = [False]
LB_ERR = [""]


def lb_resolve():
    if LB_BUSY[0]:
        return
    if not S.cfg.get("tmdb_key"):
        LB_ERR[0] = "Add your TMDB key in Settings to download posters and details."
        return
    LB_BUSY[0] = True
    LB_ERR[0] = ""

    def run():
        from concurrent.futures import ThreadPoolExecutor
        st = {"errs": 0, "done": 0}
        try:
            with S.lock:
                todo = [(k, dict(r)) for k, r in S.cfg["lb"].items()
                        if (not r.get("tid") and not r.get("nf")) or (r.get("tid") and "dr" not in r and r.get("d"))]

            def work(item):
                k, r = item
                if st["errs"] >= 8:
                    return
                tid, p, v, nf, rt, g, dr_, ca_ = r.get("tid"), r.get("p", ""), r.get("v", 0), False, None, None, None, None
                try:
                    if not tid:
                        pr = {"query": r["t"], "language": "en-US"}
                        if r.get("y"):
                            pr["year"] = r["y"]
                        res = (tmdb_get("/search/movie", pr) or {}).get("results", [])
                        if not res and r.get("y"):
                            res = (tmdb_get("/search/movie", {"query": r["t"], "language": "en-US"}) or {}).get("results", [])
                        if res:
                            tid, p, v = res[0]["id"], res[0].get("poster_path") or "", res[0].get("vote_average") or 0
                        else:
                            nf = True
                    if tid and "dr" not in r and r.get("d"):
                        d = tmdb_get("/movie/%s" % tid, {"language": "en-US", "append_to_response": "credits"}) or {}
                        rt = d.get("runtime") or 0
                        g = [x.get("name") for x in d.get("genres", [])]
                        cr = d.get("credits") or {}
                        dr_ = ", ".join(c.get("name") for c in cr.get("crew", []) if c.get("job") == "Director")[:200]
                        ca_ = [c.get("name") for c in cr.get("cast", [])[:6]]
                except AuthError:
                    LB_ERR[0] = "TMDB rejected your key. Check it in Settings."
                    st["errs"] = 99
                    return
                except Exception:
                    st["errs"] += 1
                    if st["errs"] >= 8:
                        LB_ERR[0] = "Can't reach TMDB right now. It will retry when you reopen this tab."
                    return
                with S.lock:
                    rec = S.cfg["lb"].get(k)
                    if rec is not None:
                        if nf:
                            rec["nf"] = True
                        elif tid:
                            rec["tid"], rec["p"], rec["v"] = tid, p, v
                        if rt is not None:
                            rec["rt"], rec["g"], rec["dr"], rec["ca"] = rt, g, dr_ or "", ca_ or []
                    st["done"] += 1
                    if st["done"] % 25 == 0:
                        save_config()
            with ThreadPoolExecutor(6) as ex:
                list(ex.map(work, todo))
        finally:
            with S.lock:
                save_config()
                S.bump()
            LB_BUSY[0] = False
    threading.Thread(target=run, daemon=True).start()


INFO = {}


def tmdb_info(tid):
    if tid in INFO:
        return INFO[tid]
    d = tmdb_get("/movie/%s" % tid, {"language": "en-US", "append_to_response": "credits"}) or {}
    cr = d.get("credits") or {}
    out = {"overview": d.get("overview") or "", "tagline": d.get("tagline") or "", "runtime": d.get("runtime") or 0,
           "genres": [g.get("name") for g in d.get("genres", [])],
           "director": ", ".join(c.get("name") for c in cr.get("crew", []) if c.get("job") == "Director")[:200],
           "cast": [c.get("name") for c in cr.get("cast", [])[:10]],
           "castx": [{"n": c.get("name"), "c": c.get("character") or "", "p": c.get("profile_path") or ""} for c in cr.get("cast", [])[:10]]}
    INFO[tid] = out
    return out


def tmdb_search(q):
    res = (tmdb_get("/search/movie", {"query": q, "language": "en-US"}) or {}).get("results", [])[:8]
    return [{"id": r["id"], "t": r.get("title") or "", "y": (r.get("release_date") or "")[:4], "p": r.get("poster_path") or ""} for r in res]


HUB_BUSY = [False]
HUB_ERR = [""]
COLP = {}


def hubs_fill():
    if HUB_BUSY[0]:
        return
    if not S.cfg.get("tmdb_key"):
        HUB_ERR[0] = "Add your TMDB key in Settings to read studios and series."
        return
    with S.lock:
        todo = [mid for mid in list(S.all) if (mid not in S.cfg["studios"] or "ad" not in S.cfg["studios"][mid]) and (S.meta.get(mid) or {}).get("tmdb_id")]
    if not todo:
        return
    HUB_BUSY[0] = True
    HUB_ERR[0] = ""

    def run():
        from concurrent.futures import ThreadPoolExecutor
        st = {"e": 0, "n": 0}

        def work(mid):
            if st["e"] >= 8:
                return
            try:
                if S.meta[mid].get("media") == "tv":
                    return
                d = tmdb_get("/movie/%s" % S.meta[mid]["tmdb_id"], {"language": "en-US"}) or {}
            except AuthError:
                HUB_ERR[0] = "TMDB rejected your key. Check it in Settings."
                st["e"] = 99
                return
            except Exception:
                st["e"] += 1
                if st["e"] >= 8:
                    HUB_ERR[0] = "Can't reach TMDB right now."
                return
            rec = {"c": [{"i": c["id"], "n": c.get("name", ""), "l": c.get("logo_path") or ""} for c in d.get("production_companies", [])][:6], "col": None, "ad": bool(d.get("adult"))}
            bc = d.get("belongs_to_collection")
            if bc:
                rec["col"] = {"i": bc["id"], "n": bc.get("name", "")}
            with S.lock:
                S.cfg["studios"][mid] = rec
                st["n"] += 1
                if st["n"] % 25 == 0:
                    save_config()
        try:
            with ThreadPoolExecutor(5) as ex:
                list(ex.map(work, todo))
        finally:
            with S.lock:
                save_config()
            HUB_BUSY[0] = False
    threading.Thread(target=run, daemon=True).start()


def tmdb_collection(cid):
    if cid in COLP:
        return COLP[cid]
    d = tmdb_get("/collection/%s" % cid, {"language": "en-US"}) or {}
    out = [{"id": p["id"], "t": p.get("title") or "", "y": (p.get("release_date") or "")[:4], "p": p.get("poster_path") or ""} for p in d.get("parts", [])]
    out.sort(key=lambda x: x["y"] or "9999")
    COLP[cid] = out
    return out


PROV = {}


def providers(tid, cc, media="movie"):
    key = (("tv" if media == "tv" else "") + str(tid), cc)
    if key in PROV:
        return PROV[key]
    d = tmdb_get("/%s/%s/watch/providers" % ("tv" if media == "tv" else "movie", tid)) or {}
    r = (d.get("results") or {}).get(cc) or {}
    out = {"link": r.get("link") or "", "cc": cc}
    for k in ("flatrate", "rent", "buy", "free", "ads"):
        out[k] = [{"n": p.get("provider_name"), "l": p.get("logo_path") or ""} for p in (r.get(k) or [])][:8]
    PROV[key] = out
    return out


# --------------------------------------------------------------------------- HTTP
class Handler(BaseHTTPRequestHandler):
    server_version = "MovieLibrary"

    def log_message(self, *a):
        pass

    def _local_only(self):
        host = (self.headers.get("Host") or "").split(":")[0]
        if host not in ("127.0.0.1", "localhost"):
            return False
        origin = self.headers.get("Origin")
        if origin:
            oh = urllib.parse.urlparse(origin).hostname
            if oh not in ("127.0.0.1", "localhost"):
                return False
        return True

    def _send(self, code, body, ctype, extra=None):
        self.send_response(code)
        self.send_header("Content-Type", ctype)
        self.send_header("Content-Length", str(len(body)))
        for k, v in (extra or {}).items():
            self.send_header(k, v)
        self.end_headers()
        self.wfile.write(body)

    def _json(self, obj, code=200):
        self._send(code, json.dumps(obj, ensure_ascii=False).encode("utf-8"),
                   "application/json; charset=utf-8", {"Cache-Control": "no-store"})

    def do_GET(self):
        try:
            if not self._local_only():
                return self._json({"error": "forbidden"}, 403)
            u = urllib.parse.urlparse(self.path)
            path = u.path
            qs = urllib.parse.parse_qs(u.query)
            if path == "/":
                return self._send(200, PAGE.replace("__VERSION__", VERSION).encode("utf-8"),
                                  "text/html; charset=utf-8", {"Cache-Control": "no-store"})
            if path == "/api/ping":
                return self._json({"app": "movie-library", "ver": VERSION})
            if path == "/api/state":
                S.last_poll = time.time()
                return self._json(state_view())
            if path == "/api/movies":
                hubs_fill()
                with S.lock:
                    ctx = view_ctx()
                    data = json.dumps([movie_view(m, ctx) for m in visible_movies()], ensure_ascii=False).encode("utf-8")
                hd = {"Cache-Control": "no-store"}
                if "gzip" in (self.headers.get("Accept-Encoding") or "") and len(data) > 2048:
                    import gzip
                    data = gzip.compress(data, 3)
                    hd["Content-Encoding"] = "gzip"
                return self._send(200, data, "application/json; charset=utf-8", hd)
            if path == "/api/search":
                q = (qs.get("q") or [""])[0].strip()
                if not q:
                    return self._json([])
                try:
                    data = tmdb_get("/search/movie", {"query": q, "include_adult": "true", "language": "en-US"})
                    tvd = tmdb_get("/search/tv", {"query": q, "language": "en-US"})
                except AuthError:
                    return self._json({"error": "TMDB rejected your key."}, 400)
                except NetError:
                    return self._json({"error": "Can't reach TMDB."}, 400)
                out = []
                for r in (data or {}).get("results", [])[:10]:
                    out.append({"id": r["id"], "title": r.get("title"), "media": "movie",
                                "year": (r.get("release_date") or "")[:4],
                                "poster": r.get("poster_path") or "",
                                "overview": (r.get("overview") or "")[:160]})
                for r in (tvd or {}).get("results", [])[:6]:
                    out.append({"id": r["id"], "title": r.get("name"), "media": "tv",
                                "year": (r.get("first_air_date") or "")[:4],
                                "poster": r.get("poster_path") or "",
                                "overview": (r.get("overview") or "")[:160]})
                return self._json(out)
            if path == "/api/cleanup":
                with S.lock:
                    return self._json(cleanup_report())
            if path == "/api/subs":
                mid = (qs.get("id") or [""])[0]
                mv = S.all.get(mid)
                if not mv or (locked() and mid in private_set()):
                    return self._json({"files": [], "pick": ""})
                return self._json({"files": sub_choices(mv), "pick": S.cfg["subpick"].get(mid, "")})
            if path == "/api/page":
                mid = (qs.get("id") or [""])[0]
                if mid not in S.all or (locked() and mid in private_set()):
                    return self._json({"error": "Movie not found."})
                if not S.cfg.get("tmdb_key"):
                    return self._json({"error": "Add your TMDB key in Settings to load the gallery."})
                try:
                    return self._json(page_info(mid))
                except AuthError:
                    return self._json({"error": "TMDB rejected your key."})
                except Exception:
                    return self._json({"error": "Can't reach TMDB right now."})
            if path == "/api/person":
                nm = (qs.get("name") or [""])[0].strip()
                if not nm:
                    return self._json({"error": "No name given."})
                if not S.cfg.get("tmdb_key"):
                    return self._json({"error": "Add your TMDB key in Settings to see profiles."})
                try:
                    return self._json(person_info(nm))
                except AuthError:
                    return self._json({"error": "TMDB rejected your key."})
                except Exception:
                    return self._json({"error": "Can't reach TMDB right now."})
            if path == "/api/export/letterboxd":
                return self._send(200, letterboxd_csv(), "text/csv; charset=utf-8",
                                  {"Content-Disposition": 'attachment; filename="letterboxd-import.csv"',
                                   "Cache-Control": "no-store"})
            if path in ("/api/tmdbinfo", "/api/tmdbsearch"):
                if not S.cfg.get("tmdb_key"):
                    return self._json({"error": "Add your TMDB key in Settings."})
                try:
                    if path == "/api/tmdbinfo":
                        tid = (qs.get("tid") or [""])[0]
                        return self._json(tmdb_info(tid) if tid.isdigit() else {"error": "bad id"})
                    q = (qs.get("q") or [""])[0].strip()
                    return self._json({"results": tmdb_search(q) if q else []})
                except AuthError:
                    return self._json({"error": "TMDB rejected your key."})
                except Exception:
                    return self._json({"error": "Can't reach TMDB right now."})
            if path == "/api/hubs":
                hubs_fill()
                with S.lock:
                    data = {k: v for k, v in S.cfg["studios"].items() if k in S.all}
                    pend = sum(1 for mid in S.all if (mid not in S.cfg["studios"] or "ad" not in S.cfg["studios"][mid]) and (S.meta.get(mid) or {}).get("tmdb_id"))
                return self._json({"data": data, "pending": pend, "err": HUB_ERR[0]})
            if path == "/api/tmdbcollection":
                cid = (qs.get("id") or [""])[0]
                if not cid.isdigit() or not S.cfg.get("tmdb_key"):
                    return self._json({"error": "unavailable"})
                try:
                    return self._json({"parts": tmdb_collection(cid)})
                except Exception:
                    return self._json({"error": "Can't reach TMDB right now."})
            if path == "/api/providers":
                tid = (qs.get("tid") or [""])[0]
                cc = ((qs.get("cc") or ["US"])[0] or "US").upper()[:2]
                if not tid.isdigit():
                    return self._json({"error": "No TMDB match yet."})
                if not S.cfg.get("tmdb_key"):
                    return self._json({"error": "Add your TMDB key in Settings."})
                try:
                    return self._json(providers(tid, cc, "tv" if (qs.get("media") or [""])[0] == "tv" else "movie"))
                except AuthError:
                    return self._json({"error": "TMDB rejected your key."})
                except Exception:
                    return self._json({"error": "Can't reach TMDB right now."})
            if path == "/api/lb":
                off = lb_off()
                lb_resolve()
                return self._json({"off": off, "total": len(S.cfg["lb"]),
                                   "pending": sum(1 for r in off if not r.get("tid") and not r.get("nf")),
                                   "err": LB_ERR[0]})
            if path == "/api/duplicates":
                with S.lock:
                    return self._json(dup_list())
            if path == "/api/wrapped/music/info":
                wm = wrapped_music()
                return self._json({"has": bool(wm), "name": wm[2] if wm else "", "v": wm[3] if wm else 0})
            if path == "/api/wrapped/music":
                wm = wrapped_music()
                if not wm:
                    return self._json({"error": "No song chosen."}, 404)
                with open(wm[0], "rb") as f:
                    data = f.read()
                return self._send(200, data, wm[1], {"Cache-Control": "no-store"})
            if path == "/api/backup/list":
                return self._json({"dir": BACKUP_DIR, "files": [{k: v for k, v in b.items() if k != "t"} for b in list_backups()]})
            if path == "/api/export":
                body = json.dumps(export_backup(), indent=2, ensure_ascii=False).encode("utf-8")
                return self._send(200, body, "application/json; charset=utf-8",
                                  {"Content-Disposition": 'attachment; filename="movie-library-backup.json"',
                                   "Cache-Control": "no-store"})
            m = re.match(r"^/img/l/([0-9a-f]{12})$", path)
            if m:
                mid = m.group(1)
                f = os.path.join(CACHE_DIR, mid + "_logo.png")
                none = f + ".none"
                if not os.path.isfile(f) and not os.path.isfile(none):
                    tid = (S.meta.get(mid) or {}).get("tmdb_id")
                    ok = False
                    if tid and S.cfg.get("tmdb_key"):
                        try:
                            ims = tmdb_get("/%s/%s/images" % ("tv" if (S.meta.get(mid) or {}).get("media") == "tv" else "movie", tid),
                                           {"include_image_language": "en,null"}) or {}
                            logos = [l for l in ims.get("logos", []) if l.get("file_path") and not l["file_path"].lower().endswith(".svg")]
                            logos.sort(key=lambda l: (l.get("iso_639_1") != "en", -(l.get("vote_average") or 0)))
                            if logos:
                                ok = download(logos[0]["file_path"], "w500", f)
                        except Exception:
                            return self._send(404, b"", "text/plain")
                    if not ok:
                        try:
                            open(none, "w").close()
                        except Exception:
                            pass
                if os.path.isfile(f):
                    with open(f, "rb") as fh:
                        body = fh.read()
                    return self._send(200, body, "image/png", {"Cache-Control": "public, max-age=86400"})
                return self._send(404, b"", "text/plain")
            m = re.match(r"^/img/p/tm(\d+)$", path)
            if m:
                tid = int(m.group(1))
                f = os.path.join(CACHE_DIR, "tm%d_p.jpg" % tid)
                if not os.path.isfile(f):
                    rel = ""
                    with S.lock:
                        for r in S.cfg["lb"].values():
                            if r.get("tid") == tid and r.get("p"):
                                rel = r["p"]
                                break
                    if not rel or not download(rel, "w342", f):
                        return self._send(404, b"", "text/plain")
                with open(f, "rb") as fh:
                    body = fh.read()
                return self._send(200, body, "image/jpeg", {"Cache-Control": "public, max-age=86400"})
            m = re.match(r"^/img/([pb])/([0-9a-f]{12})$", path)
            if m:
                kind, mid = m.groups()
                f = ""
                mv = S.all.get(mid)
                if mv and locked() and mid in private_set():
                    return self._send(404, b"", "text/plain")
                if kind == "p" and custom_poster(mid):
                    f = custom_poster(mid)
                elif kind == "p" and mv and mv["local_poster"] and os.path.isfile(mv["local_poster"]):
                    f = mv["local_poster"]
                elif os.path.isfile(img_file(mid, kind)):
                    f = img_file(mid, kind)
                if not f:
                    return self._send(404, b"", "text/plain")
                if kind == "b":
                    upgrade_backdrop(mid)
                with open(f, "rb") as fh:
                    body = fh.read()
                ctype = mimetypes.guess_type(f)[0] or "image/jpeg"
                return self._send(200, body, ctype, {"Cache-Control": "no-cache" if kind == "b" else "public, max-age=86400"})
            self._send(404, b"not found", "text/plain")
        except (BrokenPipeError, ConnectionResetError, ConnectionAbortedError):
            pass
        except Exception as e:
            log("GET error:", e)

    def do_POST(self):
        try:
            if not self._local_only():
                return self._json({"error": "forbidden"}, 403)
            n = int(self.headers.get("Content-Length") or 0)
            try:
                body = json.loads(self.rfile.read(n).decode("utf-8")) if n else {}
            except Exception:
                body = {}
            self._json(self.route(self.path, body))
        except (BrokenPipeError, ConnectionResetError, ConnectionAbortedError):
            pass
        except Exception as e:
            log("POST error:", e)
            try:
                self._json({"error": str(e)}, 500)
            except Exception:
                pass

    def route(self, path, b):
        if path == "/api/play":
            return do_play(b.get("id"), bool(b.get("fresh")), fullscreen=bool(b.get("fs")), start_at=b.get("start"))
        if path == "/api/mylist":
            with S.lock:
                l = S.cfg["mylist"]
                mid = b.get("id")
                if b.get("value") and mid not in l:
                    l.append(mid)
                elif not b.get("value") and mid in l:
                    l.remove(mid)
                save_config()
                S.bump()
            return {"ok": True}
        if path == "/api/trending/refresh":
            S.trending["ts"] = 0
            S.bad_key = None
            S.wake.set()
            return {"ok": True}
        if path == "/api/watched":
            with S.lock:
                w = S.cfg["watched"]
                mid = b.get("id")
                if b.get("value") and mid not in w:
                    w.append(mid)
                    if not S.cfg["diary"].get(mid):
                        S.cfg["diary"][mid] = [{"d": time.strftime("%Y-%m-%d"), "rw": False}]
                elif not b.get("value") and mid in w:
                    w.remove(mid)
                save_config()
                S.bump()
            return {"ok": True}
        if path in ("/api/hide", "/api/restore"):
            ids = b.get("ids") or []
            with S.lock:
                for mid in ids:
                    if path == "/api/hide":
                        m = S.all.get(mid)
                        if m:
                            S.cfg["hidden"][mid] = {"path": m["path"], "file": m["file"]}
                    else:
                        S.cfg["hidden"].pop(mid, None)
                save_config()
                S.bump()
            S.wake.set()
            return {"ok": True}
        if path == "/api/mpv/set":
            p = (b.get("path") or "").strip().strip('"')
            if p and not os.path.isfile(p):
                return {"error": "That file does not exist."}
            S.cfg["mpv_path"] = os.path.normpath(p) if p else ""
            save_config()
            S.bump()
            return {"ok": True, "mpv": find_mpv()}
        if path == "/api/mpv/browse":
            return {"path": browse_mpv()}
        if path == "/api/folder/browse":
            p = browse_folder()
            return {"path": p}
        if path == "/api/folder/add":
            p = os.path.normpath((b.get("path") or "").strip().strip('"'))
            if not p or p == "." or not os.path.isdir(p):
                return {"error": "That folder doesn't exist."}
            if p not in S.cfg["folders"]:
                S.cfg["folders"].append(p)
                save_config()
            scan_all(baseline=True)
            S.wake.set()
            return {"ok": True}
        if path == "/api/folder/remove":
            p = os.path.normpath(b.get("path") or "")
            if p in S.cfg["folders"]:
                S.cfg["folders"].remove(p)
                if p in S.cfg["private_folders"]:
                    S.cfg["private_folders"].remove(p)
                save_config()
            scan_all()
            return {"ok": True}
        if path == "/api/rescan":
            scan_all()
            S.wake.set()
            return {"ok": True}
        if path == "/api/retry":
            with S.lock:
                for k in [k for k, v in S.meta.items() if v.get("status") in ("notfound", "error")]:
                    del S.meta[k]
                S.tries.clear()
                S.bad_key = None
                save_meta()
                S.bump()
            S.wake.set()
            return {"ok": True}
        if path == "/api/refresh":
            with S.lock:
                S.meta = {}
                S.tries.clear()
                S.bad_key = None
                save_meta()
                for f in os.listdir(CACHE_DIR):
                    if f.endswith((".jpg", ".part")):
                        try:
                            os.remove(os.path.join(CACHE_DIR, f))
                        except OSError:
                            pass
                S.bump()
            S.wake.set()
            return {"ok": True}
        if path == "/api/key":
            S.cfg["tmdb_key"] = (b.get("key") or "").strip()
            save_config()
            S.bad_key = None
            S.last_error = ""
            S.tries.clear()
            S.bump()
            S.wake.set()
            return {"ok": True}
        if path == "/api/match":
            m = S.all.get(b.get("id"))
            if not m:
                return {"error": "Movie not found."}
            try:
                fetch_movie(m, int(b.get("tmdb_id")), "tv" if b.get("media") == "tv" else "movie")
            except AuthError:
                return {"error": "TMDB rejected your key."}
            except NetError:
                return {"error": "Can't reach TMDB."}
            return {"ok": True}
        if path.startswith("/api/poster/"):
            mid = b.get("id")
            if mid not in S.all:
                return {"error": "Movie not found."}
            act = path.rsplit("/", 1)[1]
            if act == "reset":
                clear_custom(mid)
                bump_poster(mid)
                return {"ok": True}
            if act == "upload":
                try:
                    data = base64.b64decode((b.get("data") or "").split(",", 1)[-1])
                except Exception:
                    return {"error": "Could not read that image."}
            elif act == "url":
                data, err = fetch_url_image((b.get("url") or "").strip())
                if err:
                    return {"error": err}
            elif act == "options":
                tid = S.meta.get(mid, {}).get("tmdb_id")
                if not tid:
                    return {"error": "This movie has no TMDB match yet. Use Fix match first, or upload your own image."}
                try:
                    d = tmdb_get("/%s/%s/images" % ("tv" if S.meta.get(mid, {}).get("media") == "tv" else "movie", tid),
                                 {"include_image_language": "en,null"})
                except AuthError:
                    return {"error": "TMDB rejected your key."}
                except NetError:
                    return {"error": "Can't reach TMDB."}
                return {"posters": [{"path": p["file_path"]} for p in (d or {}).get("posters", [])[:30]]}
            elif act == "pick":
                rel = b.get("path") or ""
                if not re.match(r"^/[A-Za-z0-9_.\-]+\.(jpg|png)$", rel):
                    return {"error": "Bad poster."}
                data, err = fetch_url_image("https://image.tmdb.org/t/p/w500" + rel)
                if err:
                    return {"error": err}
            else:
                return {"error": "unknown action"}
            err = save_custom(mid, data)
            return {"error": err} if err else {"ok": True}
        if path == "/api/rating":
            mid = b.get("id")
            if mid not in S.all:
                return {"error": "Movie not found."}
            try:
                v = round(float(b.get("value") or 0) * 2) / 2
                v = max(0, min(5, v))
            except (TypeError, ValueError):
                v = 0
            added = False
            with S.lock:
                if v:
                    S.cfg["ratings"][mid] = v
                    # rating a film = you watched it: mark it watched and put it in the diary (like Letterboxd)
                    if mid not in S.cfg["watched"]:
                        S.cfg["watched"].append(mid)
                    if not S.cfg["diary"].get(mid):
                        S.cfg["diary"][mid] = [{"d": time.strftime("%Y-%m-%d"), "rw": False}]
                        added = True
                else:
                    S.cfg["ratings"].pop(mid, None)
                save_config()
                S.bump()
            return {"ok": True, "diary": added}
        if path == "/api/note":
            mid = b.get("id")
            if mid not in S.all:
                return {"error": "Movie not found."}
            txt = str(b.get("text") or "")[:2000]
            with S.lock:
                if txt.strip():
                    S.cfg["notes"][mid] = txt
                else:
                    S.cfg["notes"].pop(mid, None)
                save_config()
                S.bump()
            return {"ok": True}
        if path == "/api/resume":
            mid = b.get("id")
            if mid not in S.all:
                return {"error": "Movie not found."}
            with S.lock:
                if b.get("clear"):
                    S.cfg["resume"].pop(mid, None)
                else:
                    secs = parse_time(b.get("time"))
                    if secs is None:
                        return {"error": "Type the time like 1:24:00, or just minutes like 84."}
                    S.cfg["resume"][mid] = {"secs": secs, "at": fmt_time(secs) if secs else ""}
                save_config()
                S.bump()
            return {"ok": True}
        if path == "/api/new/clear":
            with S.lock:
                if b.get("id"):
                    S.cfg["new"].pop(b.get("id"), None)
                else:
                    S.cfg["new"].clear()
                save_config()
                S.bump()
            return {"ok": True}
        if path == "/api/private":
            mid = b.get("id")
            if mid not in S.all:
                return {"error": "Movie not found."}
            if not pin_is_set():
                return {"error": "Set a PIN first (Settings > Privacy & phone).", "need_pin": True}
            with S.lock:
                if b.get("value"):
                    if mid not in S.cfg["private"]:
                        S.cfg["private"].append(mid)
                else:
                    if locked():
                        return {"error": "Unlock first."}
                    if mid not in S.cfg["private"] and mid in private_set():
                        return {"error": "This movie is private because its folder is private."}
                    if mid in S.cfg["private"]:
                        S.cfg["private"].remove(mid)
                save_config()
                S.bump()
            return {"ok": True}
        if path == "/api/folder/private":
            p = os.path.normpath(b.get("path") or "")
            if p not in S.cfg["folders"]:
                return {"error": "Folder not found."}
            if not pin_is_set():
                return {"error": "Set a PIN first (Settings > Privacy & phone).", "need_pin": True}
            with S.lock:
                if b.get("value"):
                    if p not in S.cfg["private_folders"]:
                        S.cfg["private_folders"].append(p)
                else:
                    if locked():
                        return {"error": "Unlock first."}
                    if p in S.cfg["private_folders"]:
                        S.cfg["private_folders"].remove(p)
                save_config()
                S.bump()
            return {"ok": True}
        if path == "/api/diary/add":
            mid = b.get("id")
            d = str(b.get("date") or "")[:10]
            if not re.match(r"^\d{4}-\d{2}-\d{2}$", d):
                d = time.strftime("%Y-%m-%d")
            with S.lock:
                if mid not in S.all:
                    return {"error": "Movie not found."}
                ents = S.cfg["diary"].setdefault(mid, [])
                ent = {"d": d, "rw": bool(b.get("rewatch")) or bool(ents)}
                rv = str(b.get("review") or "").strip()[:5000]
                if rv:
                    ent["rv"] = rv
                    ent["sp"] = bool(b.get("spoiler"))
                tg = [t.strip().lstrip("#")[:40] for t in str(b.get("tags") or "").split(",") if t.strip()][:20]
                if tg:
                    ent["tg"] = tg
                ents.append(ent)
                try:
                    rt_ = round(float(b.get("rating") or 0) * 2) / 2
                except (TypeError, ValueError):
                    rt_ = 0
                if rt_ > 0:
                    S.cfg["ratings"][mid] = min(5, rt_)
                if "liked" in b:
                    if b.get("liked") and mid not in S.cfg["liked"]:
                        S.cfg["liked"].append(mid)
                    elif not b.get("liked") and mid in S.cfg["liked"]:
                        S.cfg["liked"].remove(mid)
                if mid not in S.cfg["watched"]:
                    S.cfg["watched"].append(mid)
                save_config()
                S.bump()
            return {"ok": True}
        if path == "/api/diary/del":
            mid = b.get("id")
            with S.lock:
                ents = S.cfg["diary"].get(mid, [])
                i = int(b.get("index", -1))
                if 0 <= i < len(ents):
                    ents.pop(i)
                if not ents:
                    S.cfg["diary"].pop(mid, None)
                save_config()
                S.bump()
            return {"ok": True}
        if path == "/api/smart/save":
            name = str(b.get("name") or "").strip()[:80]
            f = b.get("f") if isinstance(b.get("f"), dict) else {}
            if not name:
                return {"error": "Give it a name."}
            f = {k: str(f.get(k) or "") for k in ("state", "genre", "dec", "rt", "q")}
            with S.lock:
                S.cfg["smart"] = [s for s in S.cfg["smart"] if s.get("name") != name] + [{"name": name, "f": f}]
                save_config()
                S.bump()
            return {"ok": True}
        if path == "/api/smart/del":
            with S.lock:
                S.cfg["smart"] = [s for s in S.cfg["smart"] if s.get("name") != b.get("name")]
                save_config()
                S.bump()
            return {"ok": True}
        if path == "/api/adult":
            mid = b.get("id")
            with S.lock:
                if mid not in S.all:
                    return {"error": "Movie not found."}
                for k in ("adult", "notadult"):
                    if mid in S.cfg[k]:
                        S.cfg[k].remove(mid)
                S.cfg["adult" if b.get("value") else "notadult"].append(mid)
                save_config()
                S.bump()
            return {"ok": True}
        if path == "/api/liked":
            mid = b.get("id")
            with S.lock:
                if mid not in S.all:
                    return {"error": "Movie not found."}
                if b.get("value") and mid not in S.cfg["liked"]:
                    S.cfg["liked"].append(mid)
                elif not b.get("value") and mid in S.cfg["liked"]:
                    S.cfg["liked"].remove(mid)
                save_config()
                S.bump()
            return {"ok": True}
        if path == "/api/rlist/save":
            name = str(b.get("name") or "").strip()[:100]
            if not name:
                return {"error": "Give the list a name."}
            ids = [i for i in (b.get("ids") or []) if i in S.all][:500]
            rid = str(b.get("id") or "") or ("%x" % int(time.time() * 1000))
            rec = {"id": rid, "name": name, "desc": str(b.get("desc") or "")[:1000], "ranked": bool(b.get("ranked")), "ids": ids}
            with S.lock:
                for i, r in enumerate(S.cfg["rlists"]):
                    if r.get("id") == rid:
                        S.cfg["rlists"][i] = rec
                        break
                else:
                    S.cfg["rlists"].append(rec)
                save_config()
                S.bump()
            return {"ok": True, "id": rid}
        if path == "/api/rlist/del":
            with S.lock:
                S.cfg["rlists"] = [r for r in S.cfg["rlists"] if r.get("id") != b.get("id")]
                save_config()
                S.bump()
            return {"ok": True}
        if path == "/api/lb/import":
            files = []
            for f in b.get("files") or []:
                try:
                    files.append((str(f.get("name") or "file.csv"), base64.b64decode(f.get("b64") or "")))
                except Exception:
                    pass
            if not files:
                return {"error": "No files received."}
            n = lb_import(files)
            if not n:
                return {"error": "No films found. Choose the Letterboxd export zip, or its diary.csv, ratings.csv, watched.csv or watchlist.csv."}
            lb_apply()
            lb_resolve()
            off = lb_off()
            return {"ok": True, "films": len(S.cfg["lb"]), "off": len(off)}
        if path == "/api/lb/sync":
            lb_apply()
            return {"ok": True, "off": len(lb_off())}
        if path == "/api/lb/clear":
            with S.lock:
                keys = [r["k"] for r in lb_off()]
                for k in keys:
                    S.cfg["lb"].pop(k, None)
                save_config()
                S.bump()
            return {"ok": True, "removed": len(keys)}
        if path == "/api/lb/del":
            with S.lock:
                S.cfg["lb"].pop(b.get("key"), None)
                save_config()
            return {"ok": True}
        if path == "/api/wrapped/music/choose":
            p = browse_audio()
            if not p:
                return {"cancelled": True}
            err = set_wrapped_music(p)
            return {"error": err} if err else {"ok": True, "name": S.cfg.get("wmusic_name", "")}
        if path == "/api/wrapped/music/clear":
            clear_wrapped_music()
            save_config()
            return {"ok": True}
        if path == "/api/backup/now":
            try:
                return {"ok": True, "name": write_backup("manual"), "dir": BACKUP_DIR}
            except OSError as e:
                return {"error": "Could not write the backup: %s" % e}
        if path == "/api/backup/restore":
            name = str(b.get("name") or "")
            if not BK_NAME.match(name):
                return {"error": "Unknown backup."}
            try:
                with open(os.path.join(BACKUP_DIR, name), "r", encoding="utf-8") as f:
                    data = json.load(f)
            except (OSError, ValueError):
                return {"error": "That backup file could not be read."}
            res, err = import_backup(data)
            return {"error": err} if err else res
        if path == "/api/goal":
            g = S.cfg.setdefault("goal", {})
            for k in ("year", "month"):
                if k in b:
                    try:
                        v = int(b[k])
                    except (TypeError, ValueError):
                        continue
                    if v > 0:
                        g[k] = min(v, 9999)
                    else:
                        g.pop(k, None)
            if "next_n" in b:                      # a goal for a coming year: {"next_y": 2027, "next_n": 70}
                try:
                    ny, nn = int(b.get("next_y") or 0), int(b["next_n"])
                except (TypeError, ValueError):
                    ny = nn = 0
                if nn > 0 and ny >= time.localtime().tm_year:
                    g["next"] = {"y": ny, "n": min(nn, 9999)}
                else:
                    g.pop("next", None)
            elif "year" in b and isinstance(g.get("next"), dict) and g["next"].get("y") == time.localtime().tm_year:
                g.pop("next", None)                # setting this year's goal by hand replaces the planned one
            save_config()
            S.bump()
            return {"ok": True, "goal": effective_goal()}
        if path == "/api/import":
            res, err = import_backup(b.get("data"))
            if err:
                return {"error": err}
            return res
        if path == "/api/launch/set":
            if "app_window" in b:
                S.cfg["app_window"] = bool(b["app_window"])
            if "auto_scan" in b:
                S.cfg["auto_scan"] = bool(b["auto_scan"])
            if "quit_on_close" in b:
                S.cfg["quit_on_close"] = bool(b["quit_on_close"])
            if "auto_resume" in b:
                S.cfg["auto_resume"] = bool(b["auto_resume"])
            if "autostart" in b:
                err = set_autostart(bool(b["autostart"]))
                if err:
                    return {"error": err}
            save_config()
            S.bump()
            return {"ok": True}
        if path == "/api/clientlog":
            try:
                line = "%s  view=%s  %s\n%s\n\n" % (time.strftime("%Y-%m-%d %H:%M:%S"), str(b.get("view"))[:40],
                                                    str(b.get("msg"))[:500], str(b.get("stack"))[:2500])
                lp = os.path.join(APP_DIR, "errors.log")
                old = ""
                if os.path.isfile(lp) and os.path.getsize(lp) < 200000:
                    with open(lp, "r", encoding="utf-8", errors="replace") as f:
                        old = f.read()
                with open(lp, "w", encoding="utf-8") as f:
                    f.write(old + line)
            except Exception:
                pass
            return {"ok": True}
        if path == "/api/closing":
            S.closing_at = time.time()
            return {"ok": True}
        if path == "/api/coll":
            op = b.get("op")
            name = str(b.get("name") or "").strip()[:60]
            if not name:
                return {"error": "Type a name for the collection."}
            C = S.cfg["collections"]
            mid = b.get("id")
            with S.lock:
                if op == "create":
                    C.setdefault(name, [])
                    if mid in S.all and mid not in C[name]:
                        C[name].append(mid)
                elif op == "delete":
                    C.pop(name, None)
                elif op == "rename":
                    new = str(b.get("new") or "").strip()[:60]
                    if not new:
                        return {"error": "Type a name for the collection."}
                    if new in C and new != name:
                        return {"error": "A collection with that name already exists."}
                    if name in C:
                        C[new] = C.pop(name)
                elif op in ("add", "remove"):
                    if name not in C:
                        return {"error": "Collection not found."}
                    if op == "add":
                        if mid in S.all and mid not in C[name]:
                            C[name].append(mid)
                    elif mid in C[name]:
                        C[name].remove(mid)
                else:
                    return {"error": "unknown action"}
                save_config()
                S.bump()
            return {"ok": True}
        if path == "/api/subpick":
            mid = b.get("id")
            mv = S.all.get(mid)
            if not mv:
                return {"error": "Movie not found."}
            f = str(b.get("file") or "")
            if f and f != "__off__" and f not in sub_choices(mv):
                return {"error": "Subtitle file not found."}
            with S.lock:
                if f:
                    S.cfg["subpick"][mid] = f
                else:
                    S.cfg["subpick"].pop(mid, None)
                save_config()
                S.bump()
            return {"ok": True}
        if path == "/api/shutdown":
            def stop():
                time.sleep(0.3)
                os._exit(0)
            threading.Thread(target=stop, daemon=True).start()
            return {"ok": True, "app": "movie-library"}
        return {"error": "unknown action"}


class Server(ThreadingHTTPServer):
    allow_reuse_address = False   # important on Windows: never share a port with an old copy
    daemon_threads = True


def port_in_use(p):
    with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as s:
        s.settimeout(0.5)
        return s.connect_ex(("127.0.0.1", p)) == 0


def stop_old_copy(p):
    try:
        req = urllib.request.Request("http://127.0.0.1:%d/api/shutdown" % p, data=b"{}", method="POST",
                                     headers={"Content-Type": "application/json"})
        with urllib.request.urlopen(req, timeout=3) as r:
            return json.loads(r.read().decode()).get("app") == "movie-library"
    except Exception:
        return False


def choose_port():
    for p in range(BASE_PORT, BASE_PORT + 20):
        if not port_in_use(p):
            return p
        if stop_old_copy(p):
            log("Closed an older Letterboxd that was still running.")
            for _ in range(10):
                time.sleep(0.3)
                if not port_in_use(p):
                    return p
        else:
            log("Port %d is used by something else (maybe an OLD version of this app). Trying the next port." % p)
    raise SystemExit("No free port found.")


def run_bench(n):
    """py movie_library.py --bench 2000  : times the server side with n made-up films (touches nothing on disk)."""
    import random
    S.cfg = {"folders": ["/x"], "tmdb_key": "k", "mpv_path": "", "hidden": {}, "watched": [], "mylist": [], "private": [],
             "private_folders": [], "pin": {}, "ratings": {}, "notes": {}, "resume": {}, "new": {}, "collections": {},
             "subpick": {}, "diary": {}, "smart": []}
    ids = []
    for i in range(n):
        mid = "%012x" % i
        ids.append(mid)
        S.all[mid] = {"id": mid, "file": "Movie %d.mkv" % i, "folder": "/x", "root": "/x", "path": "/x/Movie %d.mkv" % i,
                      "title": "Movie %d" % i, "year": 1950 + i % 70, "added": time.time(), "local_poster": "",
                      "size": 2e9, "q": {"res": "1080p"}, "subs": []}
        S.meta[mid] = {"status": "ok", "title": "Movie %d" % i, "year": 1950 + i % 70, "runtime": 100, "rating": 7,
                       "genres": ["Drama", "Comedy"], "overview": "x" * 400, "tagline": "t", "director": "D",
                       "cast": ["Actor %d" % j for j in range(10)], "poster": "p", "backdrop": "b", "tmdb_id": i + 1}
    S.cfg["watched"] = ids[: n // 2]
    S.cfg["mylist"] = ids[n // 2: n // 2 + 200]
    S.cfg["collections"] = {"C%d" % c: ids[c * 50:(c + 1) * 50] for c in range(min(10, n // 50))}
    S.version = 2

    def t(label, f):
        best = 1e9
        for _ in range(3):
            a = time.perf_counter()
            r = f()
            best = min(best, time.perf_counter() - a)
        print("  %-34s %8.1f ms" % (label, best * 1000))
        return r
    print("Speed check with %d films" % n)
    def build():
        ctx = view_ctx()
        return [movie_view(m, ctx) for m in visible_movies()]
    rows = t("build the film list", build)
    raw = t("turn it into JSON", lambda: json.dumps(rows, ensure_ascii=False).encode("utf-8"))
    import gzip
    z = t("compress it (gzip)", lambda: gzip.compress(raw, 3))
    t("status check (every 2 seconds)", state_view)
    print("  list size: %.1f MB, sent compressed: %.2f MB" % (len(raw) / 1048576.0, len(z) / 1048576.0))


def main():
    if "--bench" in sys.argv:
        i = sys.argv.index("--bench")
        return run_bench(int(sys.argv[i + 1]) if len(sys.argv) > i + 1 and sys.argv[i + 1].isdigit() else 2000)
    os.chdir(APP_DIR)
    load_config()
    load_meta()
    scan_all()
    port = choose_port()
    srv = Server(("127.0.0.1", port), Handler)
    S.server = srv
    S.main_port = port
    threading.Thread(target=worker_loop, daemon=True).start()
    threading.Thread(target=track_loop, daemon=True).start()
    threading.Thread(target=close_watch, daemon=True).start()
    S.wake.set()
    url = "http://127.0.0.1:%d/" % port
    log("=" * 50)
    log(" Letterboxd v%s is running" % VERSION)
    log(" Address: " + url)
    log(" Folders: %d   Movies found: %d" % (len(S.cfg["folders"]), len(visible_movies())))
    log(" Keep this window open while you use the app.")
    log("=" * 50)
    threading.Timer(0.6, lambda: open_app_window(url)).start()
    try:
        srv.serve_forever()
    except KeyboardInterrupt:
        pass


# --------------------------------------------------------------------------- web page
PAGE = r"""<!DOCTYPE html>
<html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>Letterboxd</title>
<link rel="icon" href="data:image/svg+xml,%3Csvg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 46 22'%3E%3Cg style='mix-blend-mode:screen'%3E%3Ccircle cx='10' cy='11' r='10' fill='%23ff8000'/%3E%3Ccircle cx='23' cy='11' r='10' fill='%2300e054'/%3E%3Ccircle cx='36' cy='11' r='10' fill='%2340bcf4'/%3E%3C/g%3E%3C/svg%3E">
<style>
:root{--bg:#06060d;--s1:#11111e;--s2:#1b1b2f;--ink:#f4f4fb;--mute:#9a9ab8;--line:#2a2a44;--ac:#8a5cff;--grad:linear-gradient(135deg,#4a2bff,#b03cff);--cw:190px}
*{box-sizing:border-box}
html{scroll-behavior:smooth}
body{margin:0;color:var(--ink);font-family:"Segoe UI",Helvetica,Arial,sans-serif;overflow-x:hidden;background-attachment:fixed;
 background:radial-gradient(900px 520px at 85% -8%,#3a1f9a55,transparent 70%),radial-gradient(700px 500px at -5% 25%,#0b2a8a40,transparent 70%),var(--bg)}
body.lock{overflow:hidden}
button{font-family:inherit}
.rv{opacity:0;transform:translateY(28px);transition:opacity .6s,transform .6s}
.rv.vis{opacity:1;transform:none}
#splash{position:fixed;inset:0;z-index:999;background:#000;display:flex;align-items:center;justify-content:center;animation:out .6s 1.6s forwards}
#splash b{font-size:clamp(28px,6vw,64px);font-weight:900;background:var(--grad);-webkit-background-clip:text;background-clip:text;color:transparent;animation:logo 1.6s cubic-bezier(.2,.8,.2,1) both}
@keyframes logo{from{opacity:0;letter-spacing:24px;filter:blur(10px)}to{opacity:1;letter-spacing:4px;filter:none}}
@keyframes out{to{opacity:0;visibility:hidden}}
nav{position:fixed;top:0;left:0;right:0;z-index:50;height:70px;display:flex;align-items:center;gap:26px;padding:0 4%;background:linear-gradient(180deg,#000c,#0000);transition:background .35s}
nav.solid{background:#06060de8;backdrop-filter:blur(14px);box-shadow:0 1px 0 #ffffff14}
.logo{font-weight:900;font-size:24px;letter-spacing:3px;cursor:pointer;white-space:nowrap;background:var(--grad);-webkit-background-clip:text;background-clip:text;color:transparent}
.tab{position:relative;color:var(--mute);cursor:pointer;font-size:15px;padding:6px 0;transition:color .2s}
.tab::after{content:"";position:absolute;left:0;bottom:0;height:2px;width:100%;background:var(--grad);transform:scaleX(0);transform-origin:left;transition:transform .3s}
.tab:hover,.tab.on{color:#fff}.tab:hover::after,.tab.on::after{transform:scaleX(1)}
.sp{flex:1}
.search{background:#ffffff14;border:1px solid #ffffff22;color:#fff;border-radius:999px;padding:9px 16px;width:190px;font-size:14px;outline:none;transition:width .35s,background .2s,border-color .2s}
.search:focus{width:300px;background:#000a;border-color:var(--ac)}
.sur{background:var(--s2);border:1px solid #ffffff22;color:#fff;border-radius:999px;padding:8px 16px;font-size:14px;cursor:pointer;transition:.2s}
.sur:hover{background:var(--grad);border-color:transparent;transform:translateY(-1px)}
.icon{background:none;border:0;color:#fff;font-size:22px;cursor:pointer;padding:6px 9px;border-radius:50%;transition:background .2s,transform .4s}
.icon:hover{background:#ffffff22;transform:rotate(60deg)}
.hero{position:relative;height:88vh;min-height:520px;overflow:hidden}
.slide{position:absolute;inset:0;opacity:0;transition:opacity 1s;display:flex;align-items:flex-end;pointer-events:none}
.slide.on{opacity:1;pointer-events:auto}
.bg{position:absolute;inset:0;background-size:cover;background-position:center 20%}
.slide.on .bg{animation:kb 16s ease-out forwards}
@keyframes kb{from{transform:scale(1)}to{transform:scale(1.1)}}
.slide::after{content:"";position:absolute;inset:0;z-index:1;background:linear-gradient(90deg,#06060df2 0%,#06060d99 38%,#0000 75%),linear-gradient(0deg,var(--bg) 1%,#0000 45%)}
.slide .in{position:relative;z-index:2;padding:0 4% 13vh;max-width:660px}
.slide.on .in>*{animation:up .8s cubic-bezier(.2,.8,.2,1) both}
.slide.on .in>:nth-child(2){animation-delay:.1s}.slide.on .in>:nth-child(3){animation-delay:.2s}.slide.on .in>:nth-child(4){animation-delay:.3s}
@keyframes up{from{opacity:0;transform:translateY(26px)}to{opacity:1;transform:none}}
.slide h1{font-size:clamp(32px,4.8vw,64px);margin:0 0 12px;font-weight:800;line-height:1.04;text-shadow:0 3px 18px #000a}
.hmeta{font-size:15px;color:#d6d6ee;margin-bottom:12px}.hmeta b{color:#ffd166}
.slide p{font-size:clamp(14px,1.3vw,18px);line-height:1.5;color:#ececf8;display:-webkit-box;-webkit-line-clamp:4;-webkit-box-orient:vertical;overflow:hidden;margin:0 0 22px}
.dots{position:absolute;z-index:6;right:4%;bottom:12vh;display:flex;gap:8px}
.dot{width:36px;height:4px;border-radius:4px;background:#ffffff40;cursor:pointer;overflow:hidden;position:relative}
.dot i{position:absolute;inset:0;background:#fff;transform:scaleX(0);transform-origin:left}
.dot.on i{animation:fill 9s linear forwards}
@keyframes fill{to{transform:scaleX(1)}}
.btn{display:inline-flex;align-items:center;gap:8px;border:0;border-radius:999px;padding:11px 28px;font-size:16px;font-weight:700;cursor:pointer;margin-right:10px;background:#fff;color:#000;transition:transform .2s,background .2s,box-shadow .2s}
.btn:hover{transform:translateY(-2px) scale(1.03);box-shadow:0 8px 24px #b03cff55}
.btn.g{background:#ffffff26;color:#fff;backdrop-filter:blur(8px)}.btn.g:hover{background:#ffffff40}
.btn.r{background:var(--grad);color:#fff}
.btn.s{padding:7px 16px;font-size:14px}
.row{padding:0 4%;margin:0 0 28px;position:relative}
.row h2{font-size:21px;font-weight:700;margin:0 0 4px;display:flex;align-items:baseline;gap:10px}
.row h2 small{font-size:13px;color:var(--mute);font-weight:400}
.scroller{display:flex;gap:12px;overflow-x:auto;scroll-behavior:smooth;padding:34px 0;margin:-28px 0;scrollbar-width:none}
.scroller.t10{gap:40px;padding-left:16px}
.scroller::-webkit-scrollbar{display:none}
.arrow{position:absolute;top:calc(50% - 14px);width:46px;height:46px;border-radius:50%;border:1px solid #ffffff33;background:#000b;color:#fff;font-size:26px;cursor:pointer;opacity:0;transition:.25s;z-index:10;display:flex;align-items:center;justify-content:center;padding:0 0 3px}
.row:hover .arrow{opacity:1}.arrow.l{left:1%}.arrow.r{right:1%}.arrow:hover{background:var(--grad);transform:scale(1.1)}
.card{flex:0 0 var(--cw);cursor:pointer;position:relative;min-width:0;transition:transform .3s cubic-bezier(.2,.8,.2,1)}
.card:hover{transform:translateY(-6px) scale(1.06);z-index:5}
.poster{position:relative;aspect-ratio:2/3;border-radius:10px;overflow:hidden;background:var(--s1);box-shadow:0 8px 20px #0009;transition:box-shadow .3s,transform .15s;will-change:transform}
.card:hover .poster,.card.flash .poster{box-shadow:0 18px 40px #000c,0 0 0 2px #ffffff66}
.card.flash .poster{box-shadow:0 0 0 3px #b03cff,0 0 34px #b03cff}
.poster img{position:absolute;inset:0;width:100%;height:100%;object-fit:cover;display:block;opacity:0;transition:opacity .5s}
.poster img.ld{opacity:1}
.fb{position:absolute;inset:0;display:flex;align-items:center;justify-content:center;text-align:center;padding:12px;font-weight:700;font-size:15px;background:linear-gradient(135deg,hsl(var(--h) 45% 28%),hsl(calc(var(--h) + 40) 45% 12%))}
.shine{position:absolute;inset:0;z-index:2;pointer-events:none;opacity:0;transition:opacity .25s;background:radial-gradient(circle at var(--mx,50%) var(--my,50%),#ffffff38,transparent 55%)}
.poster:hover .shine{opacity:1}
.ov{position:absolute;inset:0;z-index:3;background:linear-gradient(0deg,#000f 0%,#000b 38%,#0000 70%);opacity:0;transition:opacity .25s;display:flex;align-items:flex-end;padding:10px}
.card:hover .ov{opacity:1}
.oi{transform:translateY(12px);transition:transform .3s}.card:hover .oi{transform:none}
.ot{font-weight:700;font-size:14px;line-height:1.2;margin-bottom:3px}.om{font-size:12px;color:#d0d0e8;margin-bottom:8px}
.oa{display:flex;gap:6px}
.rb{width:34px;height:34px;border-radius:50%;border:1.5px solid #fff9;background:#0007;color:#fff;font-size:14px;cursor:pointer;display:flex;align-items:center;justify-content:center;padding:0;transition:.2s}
.rb:hover{background:#fff;color:#000;transform:scale(1.14)}
.rb.play{background:#fff;color:#000;padding-left:2px}.rb.play:hover{background:var(--grad);color:#fff}
.rb.on{background:#46d369;border-color:#46d369;color:#000}
.badge{position:absolute;top:7px;left:7px;z-index:2;background:#000b;border-radius:6px;padding:2px 7px;font-size:12px;font-weight:700;color:#ffd166}
.seen{position:absolute;top:7px;right:7px;z-index:2;background:#46d369;color:#000;border-radius:50%;width:21px;height:21px;font-size:12px;font-weight:900;display:flex;align-items:center;justify-content:center}
.rank{position:absolute;left:-18px;bottom:34px;z-index:6;font-size:96px;font-weight:900;line-height:1;color:#06060d;-webkit-text-stroke:3px #fff;pointer-events:none;text-shadow:0 4px 18px #000a}
.ct{font-size:13px;margin-top:8px;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
.cm{font-size:12px;color:var(--mute)}
.pad{padding-top:96px}
.bar{display:flex;gap:12px;align-items:center;flex-wrap:wrap;padding:100px 4% 0}
.bar h2{margin:0;font-size:26px;flex:1}
select,input.in2{background:var(--s2);color:#fff;border:1px solid var(--line);border-radius:999px;padding:8px 14px;font-size:14px;outline:none}
select:focus,input.in2:focus{border-color:var(--ac)}
.grid{display:grid;grid-template-columns:repeat(auto-fill,minmax(var(--cw),1fr));gap:28px 14px;padding:26px 4% 60px}
.empty{padding:180px 4% 0;text-align:center;color:var(--mute)}.empty h2{color:#fff;font-size:30px}
.mback{position:fixed;inset:0;background:#000000bd;backdrop-filter:blur(6px);z-index:100;overflow-y:auto;display:flex;justify-content:center;padding:4vh 14px;animation:fade .25s}
.modal{background:var(--s1);width:min(920px,100%);border-radius:16px;position:relative;align-self:flex-start;overflow:hidden;box-shadow:0 20px 80px #000,0 0 0 1px #ffffff14;animation:pop .35s cubic-bezier(.2,.8,.2,1)}
@keyframes fade{from{opacity:0}}@keyframes pop{from{opacity:0;transform:translateY(30px) scale(.96)}}
.x{position:absolute;top:14px;right:14px;z-index:5;background:#000a;border:0;color:#fff;width:38px;height:38px;border-radius:50%;font-size:18px;cursor:pointer;transition:.25s}
.x:hover{background:var(--grad);transform:rotate(90deg)}
.mhead{height:390px;background-size:cover;background-position:center top;position:relative;display:flex;align-items:flex-end}
.mhead::after{content:"";position:absolute;inset:0;background:linear-gradient(0deg,var(--s1) 2%,#0000 65%)}
.mhead .in{position:relative;z-index:2;padding:0 40px 20px}
.mhead h1{margin:0 0 14px;font-size:clamp(26px,4vw,46px);text-shadow:0 3px 14px #000}
.mbody{padding:10px 40px 36px;display:grid;grid-template-columns:2fr 1fr;gap:26px}
@media(max-width:700px){.mbody{grid-template-columns:1fr;padding:10px 20px 28px}.mhead .in{padding:0 20px 16px}}
.mbody p{line-height:1.6;color:#dcdcf0;margin:0 0 14px}
.tag{font-style:italic;color:var(--mute)}
.side{font-size:14px;line-height:1.7;color:#aaa}.side b{color:#7a7a99;font-weight:400}.side span{color:#e2e2f4}
.fn{font-size:12px;color:#77779a;word-break:break-all;margin-top:12px}
.note{background:var(--s2);border-left:4px solid var(--ac);padding:10px 14px;border-radius:6px;margin-bottom:14px;color:#ddd;font-size:14px}
.acts{display:flex;gap:8px;flex-wrap:wrap}
.mres{display:flex;flex-direction:column;gap:8px;margin-top:12px;max-height:340px;overflow:auto}
.mr{display:flex;gap:12px;background:var(--s2);padding:8px;border-radius:10px;align-items:center}
.mr img,.mr .ph{width:46px;height:69px;object-fit:cover;border-radius:6px;background:#333;flex:none}
.mr .t{flex:1;font-size:14px}.mr .t small{display:block;color:#999;margin-top:3px}
.setm{padding:30px 34px}.setm h2{margin:0 0 14px}
.tabs{display:flex;gap:6px;border-bottom:1px solid var(--line);margin-bottom:18px;flex-wrap:wrap}
.tabs div{padding:8px 14px;cursor:pointer;color:var(--mute);border-bottom:3px solid transparent;transition:.2s}.tabs div:hover{color:#fff}.tabs div.on{color:#fff;border-color:var(--ac)}
.li{display:flex;gap:10px;align-items:center;background:var(--s2);border-radius:10px;padding:9px 12px;margin-bottom:6px;font-size:14px}
.li .n{flex:1;min-width:0;word-break:break-all}.li small{display:block;color:#888}.li.bad{color:#f66}
.frow{display:flex;gap:8px;margin:12px 0;flex-wrap:wrap}.frow input{flex:1;min-width:200px}
.lst{max-height:46vh;overflow:auto;margin-top:8px}
.hint{color:var(--mute);font-size:13px;line-height:1.5;margin:6px 0 12px}
#pill{position:fixed;left:16px;bottom:16px;z-index:60;background:var(--s2);border:1px solid var(--line);border-radius:20px;padding:7px 14px;font-size:13px;display:none;box-shadow:0 4px 16px #000;animation:up .4s}
#pill.err{border-color:#e55;color:#f99}
#toast{position:fixed;left:50%;bottom:30px;transform:translateX(-50%);background:#fff;color:#000;padding:10px 22px;border-radius:999px;z-index:200;display:none;font-weight:600;box-shadow:0 8px 30px #000a;animation:tin .3s}
@keyframes tin{from{opacity:0;transform:translate(-50%,16px)}}
.pe{display:grid;grid-template-columns:200px 1fr;gap:26px}
@media(max-width:700px){.pe{grid-template-columns:1fr}}
.pecur img{width:100%;aspect-ratio:2/3;object-fit:cover;border-radius:10px;background:var(--s2);box-shadow:0 10px 30px #000a}
.pecol .hint{margin:16px 0 6px;color:#ddd}.pecol .hint:first-child{margin-top:0}
.drop{display:flex;align-items:center;justify-content:center;text-align:center;height:92px;border:2px dashed #ffffff44;border-radius:12px;color:var(--mute);cursor:pointer;transition:.2s;padding:10px}
.drop:hover,.drop.over{border-color:var(--ac);color:#fff;background:#8a5cff22}
.pgrid{display:grid;grid-template-columns:repeat(auto-fill,minmax(86px,1fr));gap:8px;margin-top:10px;max-height:300px;overflow:auto;padding:4px}
.pp{width:100%;aspect-ratio:2/3;object-fit:cover;border-radius:6px;cursor:pointer;background:var(--s2);transition:transform .2s,box-shadow .2s}
.pp:hover{transform:scale(1.07);box-shadow:0 0 0 2px var(--ac)}
.pth{width:40px;height:60px;object-fit:cover;border-radius:5px;background:#333;flex:none}
@media(max-width:760px){nav{gap:12px}.sur{display:none}.search{width:120px}.search:focus{width:170px}}
@media(prefers-reduced-motion:reduce){*,*::before,*::after{animation-duration:.01ms!important;transition-duration:.01ms!important}}
.hot{position:absolute;top:31px;left:7px;z-index:2;background:#e5484dd9;border-radius:6px;padding:2px 7px;font-size:11px;font-weight:700}
#pv{position:fixed;z-index:80;background:var(--s1);border-radius:14px;overflow:hidden;box-shadow:0 24px 70px #000,0 0 0 1px #ffffff22;animation:pop .25s cubic-bezier(.2,.8,.2,1);cursor:pointer}
.pvv{position:relative;aspect-ratio:16/9;background:#000;overflow:hidden}
.pvv>img{position:absolute;inset:0;width:100%;height:100%;object-fit:cover}
.pvv iframe{position:absolute;inset:0;width:100%;height:100%;border:0;pointer-events:none}
.pvm{position:absolute;right:8px;bottom:8px;z-index:3}
.pvi{padding:12px 14px 14px}.pvi .oa{margin-bottom:10px}.pvi .ot{font-size:15px}
.pvg{font-size:12px;color:var(--mute);margin-top:6px}
.mhead.playing{height:auto;aspect-ratio:16/9;background:#000}.mhead.playing::after{display:none}
.tv{position:absolute;inset:0;z-index:3}.tv iframe{width:100%;height:100%;border:0}
.tvb{position:absolute;left:12px;top:12px;z-index:4;display:flex;gap:8px}
.more{padding:0 40px 34px}.more h3{margin:0 0 10px;font-size:18px}
@media(max-width:700px){.more{padding:0 20px 28px}}
.minis{display:flex;gap:10px;overflow-x:auto;padding-bottom:8px}
.mini{flex:0 0 112px;cursor:pointer;transition:transform .2s}.mini:hover{transform:translateY(-4px)}
.mp{position:relative;aspect-ratio:2/3;border-radius:8px;overflow:hidden;background:var(--s2)}
.mp img{position:absolute;inset:0;width:100%;height:100%;object-fit:cover}
.mini span{display:block;font-size:12px;margin-top:5px;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
a.btn{text-decoration:none}
/* ---------- v6 ---------- */
.cm{white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
.qb{position:absolute;left:7px;bottom:7px;z-index:2;display:flex;gap:4px;pointer-events:none}
.qb i{font-style:normal;background:#000c;border:1px solid #ffffff44;border-radius:5px;padding:1px 5px;font-size:10.5px;font-weight:800;letter-spacing:.3px}
.qb i.k4{color:#ffd166;border-color:#ffd16699}.qb i.hd{color:#7fe3ff;border-color:#7fe3ff99}.qb i.dv{color:#ff9ad5;border-color:#ff9ad599}
.qr{display:flex;gap:4px;margin-top:4px;overflow:hidden;white-space:nowrap}
.qr i{font-style:normal;background:#ffffff14;border-radius:4px;padding:1px 5px;font-size:10.5px;color:#c4c4dc;flex:none}
.newb{position:absolute;right:7px;bottom:7px;z-index:2;background:var(--grad);border-radius:6px;padding:2px 7px;font-size:11px;font-weight:800;letter-spacing:.5px;pointer-events:none}
.prv{position:absolute;top:31px;right:7px;z-index:2;font-size:13px;pointer-events:none}
.pl{cursor:pointer;color:#e2e2f4;border-bottom:1px dotted #8a5cff}.pl:hover{color:#b79bff}
.mine{background:var(--s2);border-radius:12px;padding:10px 14px;margin:0 0 14px}
.mrow{display:flex;align-items:center;gap:10px;flex-wrap:wrap;margin:6px 0;font-size:14px}.mrow>b{min-width:96px;color:#cfcfe6;font-weight:600}
.stars{display:inline-flex}.stars span{font-size:25px;line-height:1;cursor:pointer;color:#4a4a66;transition:color .15s,transform .15s;padding:0 1px}
.stars span.on,.stars span:hover{color:#ffd166}.stars span:hover{transform:scale(1.18)}
textarea.in2{border-radius:12px;width:100%;resize:vertical;font-family:inherit;line-height:1.5}
#lockbtn:hover{transform:none}.icon.on{color:#ffd166}
.dg{margin-bottom:16px}.dt{font-weight:700;margin:0 0 6px}
.stats{padding:100px 4% 60px}.stats h2{margin:0 0 18px;font-size:26px}.stats h3{margin:26px 0 8px;font-size:18px}
.sc{display:grid;grid-template-columns:repeat(auto-fill,minmax(170px,1fr));gap:14px}
.sb{background:var(--s1);border:1px solid var(--line);border-radius:14px;padding:16px 18px}.sb b{display:block;font-size:28px}.sb span{color:var(--mute);font-size:13px}
.sg{display:grid;grid-template-columns:repeat(auto-fit,minmax(300px,1fr));gap:30px}
.br{display:flex;align-items:center;gap:10px;margin:8px 0;font-size:14px}.br .l{width:140px;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
.br .t{flex:1;height:10px;background:var(--s2);border-radius:6px;overflow:hidden}.br .t i{display:block;height:100%;background:var(--grad)}.br .c{width:34px;text-align:right;color:var(--mute)}
.pkres{display:flex;gap:18px;margin-top:18px;align-items:flex-start}.pkres img{width:130px;aspect-ratio:2/3;object-fit:cover;border-radius:10px;background:var(--s2);box-shadow:0 10px 30px #000a}
.pkres h3{margin:0 0 6px;font-size:22px}
@media(max-width:1180px){nav{gap:16px}.tab{font-size:14px}}
.chip{display:inline-block;margin:0 6px 6px 0;padding:4px 12px;border-radius:999px;background:#ffffff14;border:1px solid #ffffff22;cursor:pointer;font-size:13px;user-select:none}
.chip:hover{border-color:var(--ac)}.chip.on{background:var(--grad);border-color:transparent}
/* ---------- v6.2: cinema mode ---------- */
@property --amb{syntax:'<color>';inherits:true;initial-value:rgba(58,31,154,.30)}
@property --amb2{syntax:'<color>';inherits:true;initial-value:rgba(11,42,138,.22)}
@property --tc{syntax:'<color>';inherits:true;initial-value:rgba(58,31,154,.45)}
@property --tc2{syntax:'<color>';inherits:true;initial-value:rgba(11,42,138,.30)}
*{scrollbar-width:thin;scrollbar-color:#3d3d68 transparent}
button:focus-visible,.card:focus-visible,a:focus-visible{outline:2px solid var(--ac);outline-offset:3px}
/* page-wide ambient glow that follows the poster color */
#amb{position:fixed;inset:0;z-index:-1;pointer-events:none;transition:--amb 1.4s ease,--amb2 1.4s ease;
 background:radial-gradient(1200px 700px at 78% -6%,var(--amb),transparent 70%),radial-gradient(1000px 650px at -6% 42%,var(--amb2),transparent 70%),radial-gradient(900px 600px at 60% 110%,var(--amb2),transparent 70%)}
/* hero: fades and slides a little while you scroll */
.hero{opacity:calc(1 - var(--hf,0))}
.slide .bg{background-position:center calc(20% + var(--py,0) * .06px)}
.hv{position:absolute;inset:0;opacity:0;transition:opacity 1.4s ease;overflow:hidden;background:#000}
.hv.on{opacity:1}
.hv iframe{position:absolute;left:50%;top:50%;width:max(118%,calc(88vh * 2.1));aspect-ratio:16/9;height:auto;border:0;pointer-events:none;
 transform:translate(-50%,-50%) translateY(calc(var(--py,0) * .16px))}
.slide .in::before{content:"";position:absolute;left:-12%;bottom:-25%;width:150%;height:150%;z-index:-1;pointer-events:none;
 background:radial-gradient(closest-side,var(--sc,transparent),transparent);opacity:.32;filter:blur(34px)}
.slide .btn:not(.g){box-shadow:0 8px 30px -8px var(--sc,#b03cff88)}
@keyframes pfade{to{opacity:0;transform:translateY(8px)}}
.slide.vid .in p{animation:pfade .9s 0s forwards!important}
.hero.hasvid .dot.on i{animation:none;transform:scaleX(1)}
.hmute{position:absolute;right:4%;bottom:calc(12vh + 26px);z-index:7;width:44px;height:44px;font-size:18px;animation:fade .5s}
/* cards glow in their own poster color */
.card:hover .poster{box-shadow:0 18px 44px #000c,0 0 0 2px var(--pc,#ffffff66),0 0 38px -4px var(--pc,#8a5cff55)}
/* details page tinted by the poster */
.mback.tinted{background:radial-gradient(circle at 30% 25%,var(--a1),transparent 42%),radial-gradient(circle at 75% 70%,var(--a2),transparent 46%),#000000c8;
 background-size:190% 190%,190% 190%,100% 100%;animation:fade .25s,drift 18s ease-in-out infinite alternate}
@keyframes drift{from{background-position:0% 0%,100% 100%,0 0}to{background-position:100% 100%,0% 0%,0 0}}
.modal.tinted{box-shadow:0 20px 80px #000,0 0 0 1px var(--glow),0 0 100px -12px var(--glow)}
.modal.tinted .mhead h1{text-shadow:0 3px 14px #000,0 0 40px var(--glow)}
.modal.tinted .btn:not(.g){box-shadow:0 6px 26px -8px var(--glow)}
.modal.tinted.fx .mbody>*,.modal.tinted.fx .more{animation:up .7s .12s cubic-bezier(.2,.8,.2,1) both}
.modal.tinted.fx .mbody>.side{animation-delay:.24s}
/* ---------- v7: Letterboxd skin ---------- */
:root{--acb:#e0a800;--bg:#14181c;--s1:#1c2228;--s2:#2c3440;--ink:#fff;--mute:#9ab;--line:#456;--ac:#f5c518;--grad:#e0a800;--cw:150px;--g:#f5c518;--o:#ff8000;--b:#40bcf4}
body{background:var(--bg);font-family:"Graphik","Helvetica Neue",Helvetica,Arial,sans-serif;color:#def;font-size:14px}
#amb{display:none}
#splash{background:var(--bg)}
.spi{display:flex;align-items:center}
.sdots{width:clamp(90px,14vw,170px);height:auto;isolation:isolate}
.sdots circle{mix-blend-mode:screen;transform-box:fill-box;transform-origin:center;animation:dotin .8s cubic-bezier(.2,.8,.2,1) both}
.sdots circle:nth-child(2){animation-delay:.12s}.sdots circle:nth-child(3){animation-delay:.24s}
@keyframes dotin{from{opacity:0;transform:scale(.2)}to{opacity:1;transform:none}}
.swm{font-size:clamp(30px,5.4vw,60px);font-weight:700;letter-spacing:-1.5px;color:#fff;margin-left:20px;animation:fade .9s .55s both}
nav{height:60px;background:var(--bg)!important;box-shadow:0 1px 0 #00000080,0 2px 0 #ffffff10;gap:22px;white-space:nowrap}
.logo{background:none!important;-webkit-background-clip:border-box;background-clip:border-box;color:#fff;display:flex;align-items:center;gap:10px;font-size:22px;font-weight:700;letter-spacing:-.6px}
.lbd{width:42px;height:16px;isolation:isolate}.lbd circle{mix-blend-mode:screen}
.tab{font-size:12.5px;letter-spacing:1.1px;text-transform:uppercase;color:var(--mute);font-weight:600}
.tab::after{display:none}.tab:hover,.tab.on{color:#fff}
.search{background:var(--s2);border:0;border-radius:16px;color:#def;width:210px;padding:7px 14px;font-size:13px}
.search:focus{width:290px;background:#fff;color:var(--bg);border:0}
.sur{background:transparent;border:0;color:var(--mute);border-radius:3px;font-size:12.5px;letter-spacing:1px;text-transform:uppercase;font-weight:600}
.sur:hover{background:transparent;color:#fff;transform:none}
.icon{color:var(--mute)}.icon:hover{background:transparent;color:#fff;transform:none}
.btn{border-radius:3px;background:#556677;color:#fff;font-size:12.5px;font-weight:700;letter-spacing:.8px;text-transform:uppercase;padding:9px 18px;box-shadow:none}
.btn:hover{background:#667788;transform:none;box-shadow:none}
.btn.g{background:var(--line);color:#def;backdrop-filter:none}.btn.g:hover{background:#567}
.btn.r{background:var(--acb);color:#fff}.btn.r:hover{background:#00c030}
.btn.s{padding:6px 12px;font-size:11.5px}
.lgb{margin:0!important}
select,input.in2,textarea.in2{background:var(--s2);color:#def;border:1px solid transparent;border-radius:3px;padding:7px 10px;font-size:13px}
select:focus,input.in2:focus{border-color:#40bcf4}
.hero{height:62vh;min-height:400px;margin-top:60px}
.slide{align-items:center;justify-content:center;text-align:center}
.slide::after{background:linear-gradient(0deg,var(--bg) 1%,color-mix(in srgb,var(--bg) 0%,transparent) 48%),linear-gradient(90deg,var(--bg) 0%,color-mix(in srgb,var(--bg) 0%,transparent) 24%,color-mix(in srgb,var(--bg) 0%,transparent) 76%,var(--bg) 100%),color-mix(in srgb,var(--bg) 35%,transparent)}
.slide .in{max-width:780px;margin:0 auto;padding:30px 4% 4vh}
.slide .in::before{display:none}
.slide h1{font-family:Georgia,"Times New Roman",serif;font-weight:600;font-size:clamp(28px,3.7vw,48px);line-height:1.15;margin:0 0 14px}
.hsub{color:#def;font-size:17px;margin:0 0 24px;text-shadow:0 2px 10px #000}
.cap{position:absolute;left:4%;bottom:11vh;z-index:3;font-size:12.5px;color:var(--mute);text-shadow:0 1px 6px #000;text-align:left}.cap b{color:#fff;font-weight:600}
.dots{bottom:11vh}.dot{height:3px;width:28px;border-radius:0}
.row{margin:0 0 26px}
.row h2{font-size:12.5px;font-weight:600;letter-spacing:1.1px;text-transform:uppercase;color:var(--mute);border-bottom:1px solid var(--line);padding-bottom:6px;margin:0 0 12px;display:flex;align-items:center;gap:10px}
.row h2 small{margin-left:auto;order:5;color:#678}
.scroller{gap:10px;padding:4px 0;margin:0}
.arrow{border-radius:3px;background:color-mix(in srgb,var(--bg) 80%,transparent)}.arrow:hover{background:var(--acb);transform:none}
.card:hover{transform:none}
.poster{border-radius:4px;box-shadow:none;background:var(--s2)}
.poster::after{content:"";position:absolute;inset:0;border:1px solid #ffffff26;border-radius:4px;z-index:6;pointer-events:none}
.card:hover .poster,.card.flash .poster{box-shadow:none}
.card:hover .poster::after{border:3px solid #40bcf4}
.card.flash .poster::after{border:3px solid var(--ac)}
.shine{display:none}
.ov{background:linear-gradient(0deg,color-mix(in srgb,var(--bg) 94%,transparent) 0%,color-mix(in srgb,var(--bg) 0%,transparent) 46%);padding:6px;align-items:flex-end;justify-content:center}
.ot,.om{display:none}.oi{transform:none}.oa{gap:4px}
.rb{width:28px;height:28px;font-size:12px;border:0;background:color-mix(in srgb,var(--s2) 90%,transparent);color:var(--mute);border-radius:3px}
.rb:hover{background:var(--ac);color:var(--bg);transform:none}.rb.play{background:color-mix(in srgb,var(--s2) 90%,transparent);color:var(--mute)}.rb.play:hover{background:var(--ac);color:var(--bg)}
.rb.on{background:var(--ac);color:var(--bg)}
.badge,.hot{display:none}
.seen{background:var(--ac);color:var(--bg);border-radius:3px;width:18px;height:18px;font-size:11px;top:5px;right:5px}
.newb{background:#ff8000;color:var(--bg);border-radius:2px;right:5px;bottom:5px}
.ct{font-size:13px;color:#def;margin-top:6px}.cm{font-size:11.5px;color:#678}
.lbs{color:var(--ac);font-size:12px;letter-spacing:-1px;margin-top:1px}
.bar{padding:84px 0 8px;margin:0 4%;border-bottom:1px solid var(--line)}
.bar h2{font-size:12.5px;letter-spacing:1.1px;text-transform:uppercase;color:var(--mute);font-weight:600}
.grid{grid-template-columns:repeat(auto-fill,minmax(var(--cw),1fr));gap:18px 10px;padding:20px 4% 60px}
.stats{padding-top:84px}.stats h2,.stats h3{font-size:12.5px;letter-spacing:1.1px;text-transform:uppercase;color:var(--mute);font-weight:600;border-bottom:1px solid var(--line);padding-bottom:6px}
.sb{background:var(--s1);border:1px solid var(--s2);border-radius:3px}.sb b{color:var(--ac)}
.br .t{border-radius:2px;background:var(--s2)}.br .t i{background:var(--ac)}
.empty{padding-top:150px}
.mback,.mback.tinted{background:color-mix(in srgb,var(--bg) 94%,transparent)!important;backdrop-filter:none;animation:fade .2s}
.modal,.modal.tinted{background:var(--s1);border-radius:6px;box-shadow:0 20px 80px #000,0 0 0 1px var(--s2)}
.x:hover{background:var(--acb);transform:none}
.mhead::after{background:linear-gradient(0deg,var(--s1) 2%,#0000 65%)}
.note{border-left-color:var(--ac);background:var(--s2);border-radius:3px}
.mine{background:var(--s2);border-radius:4px}
.stars span.on,.stars span:hover{color:var(--ac)}
.pl{border-bottom:1px dotted var(--ac);color:#def}.pl:hover{color:var(--ac)}
.chip{border-radius:3px}.chip.on{background:var(--acb)}
.tabs div.on{border-color:var(--ac)}
#toast{background:var(--ac);color:var(--bg);border-radius:3px}
.li,.mr{border-radius:3px;background:var(--s2)}
.hmeta b,.side b{color:var(--mute)}
/* diary */
.diary,.rc{padding:0 4% 60px}
.dtab{width:100%;border-collapse:collapse;margin-top:6px}
.dtab th{font-size:11px;letter-spacing:1px;text-transform:uppercase;color:#678;text-align:left;font-weight:600;padding:8px 8px;border-bottom:1px solid var(--line)}
.dtab td{padding:8px;border-bottom:1px solid var(--s2);vertical-align:middle;color:#def}
.dtab .dmh td{background:var(--s2);color:var(--mute);font-size:12px;letter-spacing:1.1px;font-weight:600;padding:6px 8px}
.dtab .dday{font-size:26px;color:#fff;width:60px;text-align:center}
.dtab img,.dtab .dph{width:42px;height:63px;border-radius:3px;object-fit:cover;background:var(--s2);display:block;cursor:pointer}
.dtab .dti{font-size:17px;color:#fff;cursor:pointer}.dtab .dti:hover{color:var(--ac)}
.dtab .dgr{color:var(--ac);white-space:nowrap}.dtab .drw{color:#678;font-size:18px}
.dtab .ddel{color:#678;cursor:pointer;font-size:12px;opacity:0}.dtab tr:hover .ddel{opacity:1}.dtab .ddel:hover{color:#f66}
.dl{display:flex;justify-content:space-between;gap:10px;margin:0 0 6px;font-size:13px}.dl i{font-style:normal;color:#40bcf4}
/* recap */
.rtop{padding:84px 0 8px;margin:0 4%}
.rbig{display:grid;grid-template-columns:repeat(auto-fit,minmax(170px,1fr));gap:12px;margin:18px 0}
.rbox{background:var(--s1);border:1px solid var(--s2);border-radius:4px;padding:16px 18px}
.rbox b{display:block;font-size:34px;color:var(--ac);line-height:1.1}.rbox span{font-size:12px;letter-spacing:.8px;text-transform:uppercase;color:var(--mute)}
.rbox em{display:block;font-style:normal;color:#fff;font-size:17px;margin-top:2px}
.rsec{font-size:12.5px;font-weight:600;letter-spacing:1.1px;text-transform:uppercase;color:var(--mute);border-bottom:1px solid var(--line);padding-bottom:6px;margin:28px 0 12px}
.mbars{display:flex;gap:8px;height:190px;align-items:flex-end}
.mb{flex:1;height:100%;display:flex;flex-direction:column;justify-content:flex-end;align-items:center;gap:4px}
.mb i{display:block;width:100%;background:var(--ac);border-radius:2px 2px 0 0;min-height:2px}
.mb i.pk{background:#ff8000}
.mb b{font-size:12px;color:#def;height:14px}.mb span{font-size:11px;color:#678;letter-spacing:1px}
.rlong{display:flex;gap:16px;align-items:center;background:var(--s1);border:1px solid var(--s2);border-radius:4px;padding:14px;cursor:pointer}
.rlong img{width:70px;border-radius:3px}
.pgrid2{display:grid;grid-template-columns:repeat(auto-fill,minmax(96px,1fr));gap:8px}
.pgrid2 img{width:100%;aspect-ratio:2/3;object-fit:cover;border-radius:3px;cursor:pointer;background:var(--s2)}
.pgrid2 img:hover{outline:3px solid #40bcf4;outline-offset:-3px}
/* poster-less placeholder tiles: .fb is absolutely positioned (made for the .poster box), so wherever it sits in a
   plain container it must be a normal in-flow box, otherwise one film without a poster stretches over the whole page */
.pgrid2 .fb,.tlp .fb,.hlc .fb,.tnp .fb,.act9 .fb,.mixr .fb,.mixk .fb,.lbpost .fb,.pzposter .fb{position:relative;inset:auto;overflow:hidden}
.pgrid2 .fb{width:100%}
/* did you know */
.fact{margin:0 4% 28px;background:var(--s2);border-radius:4px;padding:14px 18px;display:flex;gap:14px;align-items:center;flex-wrap:wrap}
.fact .fl{font-size:11px;letter-spacing:1.2px;font-weight:700;color:var(--ac);white-space:nowrap}
.fact .ft{flex:1;min-width:240px;color:#def;font-size:14px;line-height:1.45}
/* quiz */
.qz{max-width:720px;margin:0 auto;padding:110px 4% 60px;text-align:center}
.qz h1{font-family:Georgia,serif;font-weight:600;font-size:34px;margin:0 0 10px;color:#fff}
.qz h2{font-size:22px;color:#fff;margin:12px 0 18px;font-weight:600}
.qz .qp{font-size:12px;letter-spacing:1.1px;text-transform:uppercase;color:var(--mute)}
.qo{display:block;width:100%;text-align:left;margin:8px 0;padding:12px 16px;background:var(--s2);color:#def;border:1px solid transparent;border-radius:4px;font-size:15px;cursor:pointer;transition:background .15s}
.qo:hover:not([disabled]){background:var(--line)}
.qo.ok{background:var(--acb);color:#fff}.qo.no{background:#b03a2e;color:#fff}.qo[disabled]{cursor:default}
.qimgw{width:150px;aspect-ratio:2/3;margin:0 auto 14px;border-radius:4px;overflow:hidden;background:var(--s2)}
.qimgw img{width:100%;height:100%;object-fit:cover;filter:blur(16px) saturate(.8);transform:scale(1.2);transition:filter .5s,transform .5s}
.qimgw.rev img{filter:none;transform:none}
.qfact{background:var(--s2);border-left:4px solid var(--ac);border-radius:3px;padding:10px 14px;margin:14px 0;text-align:left;font-size:14px}
.qscore{font-size:64px;color:var(--ac);font-weight:700;margin:10px 0}
/* person */
.pg{display:flex;gap:30px;padding:90px 4% 60px;align-items:flex-start}
.pgl{flex:0 0 220px}.pgr{flex:1;min-width:0}
.pph{width:220px;aspect-ratio:2/3;object-fit:cover;border-radius:4px;background:var(--s2);display:block}
div.pph{display:flex;align-items:center;justify-content:center;text-align:center;font-weight:700;padding:10px}
.pmeta{margin-top:12px;font-size:13px;color:var(--mute);line-height:1.7}.pmeta b{color:#def;font-weight:600}
.pgh{display:flex;align-items:center;gap:14px;margin-bottom:10px}.pgh h1{margin:0;font-family:Georgia,serif;font-weight:600;font-size:34px;color:#fff;flex:1}
.bio{color:#def;line-height:1.65;font-size:14px;display:-webkit-box;-webkit-line-clamp:6;-webkit-box-orient:vertical;overflow:hidden;white-space:pre-line}
.bio.open{display:block}
.sh{font-size:12.5px;font-weight:600;letter-spacing:1.1px;text-transform:uppercase;color:var(--mute);border-bottom:1px solid var(--line);padding-bottom:6px;margin:26px 0 4px}.sh small{color:#678;margin-left:8px}
.pgrid{padding:12px 0 0!important}
.pfg{display:grid;grid-template-columns:repeat(auto-fill,minmax(96px,1fr));gap:8px;margin-top:12px}
.pfg>div{position:relative;font-size:11px;color:var(--mute)}.pfg img,.pfg .pf0{width:100%;aspect-ratio:2/3;object-fit:cover;border-radius:3px;background:var(--s2);display:block}
.pfg .own{cursor:pointer}.pfg .own img{outline:2px solid var(--ac);outline-offset:-2px}.pfg .own:hover img{outline-color:#40bcf4}
.pfg span{display:block;margin-top:3px;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
@media(max-width:900px){.pg{flex-direction:column}.tab{font-size:11.5px}nav{gap:12px}}

/* v7.1: pop-up hover + Letterboxd-colour glow */
.card:hover{transform:translateY(-6px) scale(1.06);z-index:5}
.card:hover .poster{box-shadow:0 0 16px 1px #ff800077,0 0 26px 3px #00e05066,0 0 38px 5px #40bcf455}
.card:hover .poster::after,.card.flash .poster::after{border:0;padding:3px;background:linear-gradient(135deg,#ff8000,var(--ac) 50%,#40bcf4);
 -webkit-mask:linear-gradient(#000 0 0) content-box,linear-gradient(#000 0 0);-webkit-mask-composite:xor;mask:linear-gradient(#000 0 0) content-box exclude,linear-gradient(#000 0 0)}
.ov .ot,.ov .om{display:none}
#pv{background:var(--s1);border-radius:8px;box-shadow:0 24px 70px #000,0 0 0 1px var(--s2),0 0 18px 1px #ff800066,0 0 30px 3px #00e05055,0 0 44px 5px #40bcf444;animation:pop .25s cubic-bezier(.2,.8,.2,1)}
#pv,#pv .pvi{background-color:#14181c;background-image:linear-gradient(var(--s1),var(--s1))}
#pv .ot{display:block;font-size:15px;font-weight:700;color:#fff;margin-bottom:3px}
#pv .om{display:block;font-size:12.5px;color:var(--mute);margin-bottom:4px}
#pv .om b{color:var(--ac)!important}
/* ---------- v10.2: icon buttons under the film name (Letterboxd logo colours) ---------- */
.cap .hbs{display:flex;gap:10px;justify-content:flex-end;margin:14px 46px 0 0}
.hb{width:40px;height:40px;border-radius:50%;border:1px solid #ffffff59;color:#fff;font-size:15px;font-weight:700;font-family:inherit;cursor:pointer;display:flex;align-items:center;justify-content:center;transition:transform .18s,filter .18s,box-shadow .18s;padding:0;position:relative;isolation:isolate;text-shadow:0 1px 2px #00000073;box-shadow:0 5px 12px #00000059,0 1px 2px #00000080,inset 0 1px 0 #ffffffb3,inset 0 -6px 10px #00000026}
.hb::before{content:"";position:absolute;left:3px;right:3px;top:2px;height:52%;border-radius:20px 20px 50% 50%/20px 20px 11px 11px;background:linear-gradient(180deg,#ffffffc7 0%,#ffffff26 100%);z-index:-1;pointer-events:none}
.hb:nth-child(1){background:linear-gradient(180deg,#ffb15c 0%,#ff8000 55%,#e06a00 100%);padding-left:3px}
.hb:nth-child(2){background:linear-gradient(180deg,#5cf59a 0%,var(--ac) 55%,#00b845 100%)}
.hb:nth-child(3){background:linear-gradient(180deg,#8bdcff 0%,#40bcf4 55%,#2a9fd8 100%);font-size:20px;padding-bottom:1px}
.hb:hover{transform:translateY(-1px) scale(1.08);filter:brightness(1.1)}
.hb:active{transform:scale(.95);filter:brightness(.95)}
.hb.on{box-shadow:0 0 0 2px #fff,0 5px 12px #00000059,inset 0 1px 0 #ffffffb3,inset 0 -6px 10px #00000026}
/* glass top bar: the trailer runs behind the menu */
body:has(#hero) nav{background:rgba(20,24,28,.34)!important;backdrop-filter:blur(16px) saturate(1.4);-webkit-backdrop-filter:blur(16px) saturate(1.4);box-shadow:none!important}
body:has(#hero) nav.solid{background:rgba(20,24,28,.72)!important;box-shadow:none!important}
.hero{margin-top:0!important;padding-top:60px!important;box-sizing:content-box!important}
.slide{padding-top:60px}

/* ---------- poster page ---------- */
#pzp{--pz-s:45%;position:fixed;inset:0;z-index:400;background:hsl(var(--pz-h) var(--pz-s) 17%);color:#fff;animation:fade .3s;font-family:"Montserrat","Segoe UI",system-ui,sans-serif;transition:background .5s}
.pzs{position:absolute;inset:0;overflow-y:auto;overflow-x:hidden}
.pzld{display:flex;height:100%;align-items:center;justify-content:center;opacity:.7;letter-spacing:.3em;font-size:13px}
.pzx{position:fixed;top:16px;right:20px;z-index:6;width:40px;height:40px;border-radius:50%;border:0;background:#0008;color:#fff;font-size:18px;cursor:pointer;backdrop-filter:blur(6px)}
.pzx:hover{background:#000c}
.pzh{position:relative;min-height:min(92vh,840px);display:flex;flex-direction:column;justify-content:flex-end;background-size:cover;background-position:center 20%}
.pzh::before{content:"";position:absolute;inset:0;background:linear-gradient(180deg,hsl(var(--pz-h) var(--pz-s) 24% / .5) 0%,hsl(var(--pz-h) var(--pz-s) 18% / .1) 34%,hsl(var(--pz-h) var(--pz-s) 17% / .88) 80%,hsl(var(--pz-h) var(--pz-s) 17%) 100%)}
.pzw{position:relative;z-index:2;width:min(1180px,100% - 56px);margin:0 auto}
.pzti{margin-bottom:30px}
.pzti h1{margin:0;font-weight:300;font-size:clamp(38px,7.2vw,92px);letter-spacing:.05em;text-transform:uppercase;line-height:1.02;text-shadow:0 4px 30px #0009;font-family:"Cinzel","Trajan Pro","Optima","Segoe UI",sans-serif}
.pzlogo{display:block;max-width:min(560px,82%);max-height:170px;object-fit:contain;object-position:left bottom;filter:drop-shadow(0 4px 24px #000a)}
.pzmeta{margin-top:14px;font-size:14px;letter-spacing:.04em;text-shadow:0 2px 10px #000}
.pzmeta i{font-style:normal;margin:0 10px;opacity:.7}
.pzpr{position:absolute;top:26px;right:76px;z-index:3;font-size:13px;font-weight:600;text-shadow:0 2px 10px #000}.pzpr b{color:#f5c518}
.pzin{display:grid;grid-template-columns:150px 1fr 290px;gap:28px;align-items:end;padding-bottom:44px}
.pzposter img,.pzposter .fb{width:150px;aspect-ratio:2/3;object-fit:cover;border-radius:12px;box-shadow:0 14px 40px #000b;display:flex;align-items:center;justify-content:center;text-align:center}
.pztx{max-width:660px;font-size:15px;line-height:1.55;text-shadow:0 1px 8px #0008}.pztx>b{display:block;font-size:16px;margin-bottom:3px}.pztx p{margin:10px 0 0}
.pzch{display:flex;gap:10px;flex-wrap:wrap;margin-top:16px;align-items:center}
.pzch span{border:1.5px solid #fffe;border-radius:999px;padding:7px 22px;font-size:14px}
.pzch a.pzplay{text-shadow:none;margin-left:6px;background:#fff;color:#111;border-radius:999px;padding:8px 22px;font-size:14px;font-weight:700;cursor:pointer}
.pzring{position:relative;width:128px;height:128px;margin-bottom:26px}
.pzring svg{width:100%;height:100%;transform:rotate(-90deg)}
.pzring circle{fill:none;stroke-width:9}.pzring .tr{stroke:#ffffff2e}.pzring .fg{stroke:#f5c518;stroke-linecap:round}
.pzring b{position:absolute;inset:0;display:flex;align-items:center;justify-content:center;font-size:34px}
.pzring span{position:absolute;left:0;right:0;bottom:-26px;text-align:center;font-size:11px;letter-spacing:.3em;opacity:.8}
.pzcap{text-align:center;font-size:12px;letter-spacing:.3em;margin:6px 0 22px}
.pzgrid{display:grid;grid-template-columns:repeat(3,1fr);gap:10px;width:min(1180px,100% - 40px);margin:0 auto}
.pzgrid img{width:100%;aspect-ratio:16/9;object-fit:cover;cursor:zoom-in;opacity:0;transition:opacity .5s,transform .3s;background:#0003}
.pzgrid img.ld{opacity:1}.pzgrid img:hover{transform:scale(1.02)}
.pzq{text-align:center;padding:64px 24px;font-size:17px;max-width:900px;margin:0 auto;line-height:1.6}
.pzft{background:hsl(var(--pz-h) 36% 88%);color:hsl(var(--pz-h) 45% 16%)}
.pzfh{display:flex;justify-content:space-between;align-items:center;padding:18px max(28px,calc(50% - 590px));font-size:16px;font-weight:600}.pzfh small{opacity:.7;font-weight:500}
.pzfb{display:grid;grid-template-columns:1fr 340px}.pzfb.solo{grid-template-columns:1fr}
.pzstrip{display:grid;grid-template-columns:repeat(auto-fit,minmax(150px,1fr))}.pzstrip img{width:100%;height:100%;min-height:230px;object-fit:cover;cursor:zoom-in;display:block}
.pzcol{padding:22px 28px;font-size:15px;line-height:1.55}.pzcol h4{margin:0 0 6px;font-size:15px}
.pzcol a{display:block;color:inherit;cursor:pointer}.pzcol a:hover{text-decoration:underline}
.pzwh{margin-top:24px}.pzwh div{display:flex;gap:10px;flex-wrap:wrap}.pzwh div a{display:block}.pzwh img{width:42px;height:42px;border-radius:10px}.pzwh small{display:block;margin-top:8px;opacity:.65;font-size:11px}
#pzlb{position:fixed;inset:0;z-index:500;background:#000e;display:flex;align-items:center;justify-content:center;animation:fade .2s}
#pzlb img{max-width:92vw;max-height:90vh;border-radius:6px}
.pza{position:absolute;top:50%;transform:translateY(-50%);font-size:64px;cursor:pointer;padding:0 22px;user-select:none;color:#fffc}.pza.l{left:8px}.pza.r{right:8px}
@media(max-width:760px){.pzin{grid-template-columns:96px 1fr}.pzposter img,.pzposter .fb{width:96px}.pzring{grid-column:1/-1;justify-self:end}.pzgrid{grid-template-columns:repeat(2,1fr)}.pzfb{grid-template-columns:1fr}.pzpr{right:70px}}

/* ---------- poster look (whole app) ---------- */
@property --th{syntax:'<number>';inherits:true;initial-value:262}
@property --ts{syntax:'<number>';inherits:true;initial-value:45}
body.pzskin{--th:262;--ts:45;--pa:#f5c518;--ac:#f5c518;--g:#f5c518;--o:#ff9f43;--b:#7fd6ff;--grad:linear-gradient(135deg,#f5c518,#ff9f43);
 --bg:hsl(var(--th) calc(var(--ts)*.7%) 8%);--s1:hsl(var(--th) calc(var(--ts)*.6%) 13%);--s2:hsl(var(--th) calc(var(--ts)*.55%) 19%);--line:hsl(var(--th) calc(var(--ts)*.5%) 27%);--mute:hsl(var(--th) 18% 68%);
 font-family:"Montserrat","Segoe UI Variable Display","Segoe UI",system-ui,sans-serif;font-size:14px;color:#fff;
 background:hsl(var(--th) calc(var(--ts)*.7%) 9%)}
body.pzskin::before{content:"";position:fixed;inset:0;pointer-events:none;z-index:1;opacity:.06;background-image:url("data:image/svg+xml;utf8,<svg xmlns='http://www.w3.org/2000/svg' width='180' height='180'><filter id='n'><feTurbulence type='fractalNoise' baseFrequency='.9' numOctaves='2'/></filter><rect width='100%' height='100%' filter='url(%23n)'/></svg>")}
body.pzskin ::-webkit-scrollbar{width:10px;height:10px}body.pzskin ::-webkit-scrollbar-thumb{background:hsl(var(--th) 30% 32%);border-radius:9px}body.pzskin ::-webkit-scrollbar-track{background:transparent}
body.pzskin nav{height:68px;gap:30px;background:linear-gradient(180deg,hsl(var(--th) 40% 7% / .92),transparent)!important;box-shadow:none}
body.pzskin .logo{font-weight:300;font-size:14px;letter-spacing:.34em;text-transform:uppercase;gap:12px}
body.pzskin .pzmark{width:46px;height:22px;flex:none;isolation:isolate}.pzmark circle,.wlogo circle{mix-blend-mode:screen}
body.pzskin .tab{font-size:11.5px;letter-spacing:.22em;font-weight:500;text-transform:uppercase;color:var(--mute);padding:8px 0}
body.pzskin .tab::after{display:block;height:2px;background:var(--pa);border-radius:2px;width:100%}
body.pzskin .tab:hover,body.pzskin .tab.on{color:#fff}
body.pzskin .btn{font-family:inherit;font-size:13px;letter-spacing:.06em;font-weight:700}
body.pzskin .btn.r{background:#fff;color:#111}body.pzskin .btn.r:hover{box-shadow:0 8px 26px #ffffff40}
body.pzskin .btn.g{background:transparent;border:1.5px solid #fffa;color:#fff;backdrop-filter:none}body.pzskin .btn.g:hover{background:#ffffff22}
body.pzskin .hero{height:92vh;min-height:560px;margin-top:0}
body.pzskin .slide{align-items:flex-end;justify-content:flex-start;text-align:left}
body.pzskin .slide::after{background:linear-gradient(180deg,hsl(var(--th) 45% 22% / .5) 0%,hsl(var(--th) 40% 14% / .1) 34%,hsl(var(--th) 35% 9% / .6) 82%,transparent 100%)}
body.pzskin .hero{-webkit-mask-image:linear-gradient(180deg,#000 74%,transparent 100%);mask-image:linear-gradient(180deg,#000 74%,transparent 100%)}
body.pzskin .slide .in{display:none}
body.pzskin .hero::before,body.pzskin .mq9{display:none!important}
body.pzskin .cap{left:5%;right:auto;bottom:16vh;max-width:min(780px,62vw);text-align:left;font-size:14px;color:#fff;text-shadow:none}
body.pzskin .cap .ctag{font-size:11px;letter-spacing:.3em;text-transform:uppercase;font-style:normal;opacity:.85;margin-bottom:14px;color:#fff}
body.pzskin .cap .tt{display:block;font-size:clamp(36px,6.2vw,90px);font-weight:300;letter-spacing:.05em;text-transform:uppercase;line-height:1.02;color:#fff!important;text-shadow:0 4px 30px #0009!important;-webkit-text-stroke:0;filter:none;margin-bottom:12px}
body.pzskin .cap .tlogo{max-width:min(520px,70vw);max-height:150px;object-fit:contain;object-position:left bottom;filter:drop-shadow(0 4px 24px #000a)}
body.pzskin .cap span{font-size:13px;letter-spacing:.08em;color:#fff;opacity:.92}
body.pzskin .hbs{display:flex;gap:12px;margin-top:22px}
body.pzskin .hb{width:auto;height:44px;border-radius:999px;padding:0 22px;background:#ffffff1f;color:#fff;border:1.5px solid #fff9;font-size:13px;display:inline-flex;align-items:center;gap:8px;backdrop-filter:blur(6px);box-shadow:none}
body.pzskin .hb::after{font-size:11px;letter-spacing:.2em;font-weight:700}
body.pzskin .hb.pl{background:#fff;color:#111;border-color:#fff}body.pzskin .hb.pl::after{content:"PLAY"}
body.pzskin .hb[data-info]::after{content:"DETAILS"}body.pzskin .hb[data-ml]::after{content:"LIST"}
body.pzskin .hb:hover{transform:translateY(-2px);background:#ffffff38}body.pzskin .hb.pl:hover{background:#fff}
body.pzskin .hring{position:absolute;right:6%;bottom:16vh;z-index:3;transform:scale(.9);transform-origin:bottom right}
body.pzskin .dots{left:5%;right:auto;bottom:9vh}body.pzskin .dot{width:34px;height:3px;border-radius:3px}
body.pzskin .row h2,body.pzskin .bar h2{font-size:12px;letter-spacing:.3em;font-weight:600;text-transform:uppercase;color:#fff;border-bottom:0;padding:0;margin:0 0 16px;display:flex;align-items:center;gap:12px}
body.pzskin .row h2::before{content:"";width:22px;height:2px;background:var(--pa);border-radius:2px;flex:none}
body.pzskin .row h2 small{color:var(--mute);letter-spacing:.1em;font-weight:500}
body.pzskin .bar{border-bottom:0;padding-top:96px}
body.pzskin .poster{border-radius:12px;box-shadow:0 12px 30px #0008;background:var(--s2)}
body.pzskin .card:hover{transform:translateY(-8px) scale(1.05);z-index:5}
body.pzskin .card:hover .poster{box-shadow:0 14px 30px #000b,0 0 0 1.5px hsl(var(--ch,var(--th)) 80% 72% / .55),0 0 30px -4px hsl(var(--ch,var(--th)) 90% 60% / .55)}
body.pzskin .card:hover .poster::after,body.pzskin .card.flash .poster::after{border:0}
body.pzskin .ct{font-size:12.5px;font-weight:500;letter-spacing:.02em;color:#fff;margin-top:10px}
body.pzskin .cm{font-size:10.5px;letter-spacing:.1em;text-transform:uppercase;color:var(--mute)}
body.pzskin .seen,body.pzskin .seen svg{color:#f5c518!important;fill:#f5c518!important}
body.pzskin .badge{background:#000a;backdrop-filter:blur(6px);border:1.5px solid #f5c518;color:#f5c518;border-radius:999px;font-weight:700;padding:2px 9px}
body.pzskin .modal{border-radius:22px;background:hsl(var(--th) 30% 12% / .97);box-shadow:0 30px 90px #000,0 0 0 1px hsl(var(--th) 30% 28% / .7),0 0 120px -30px hsl(var(--th) 80% 55% / .5)}
body.pzskin .mback{background:hsl(var(--th) 40% 6% / .86)!important}
body.pzskin input.in2,body.pzskin select,body.pzskin textarea{border-radius:999px;background:#ffffff14;border:1px solid #ffffff2a;color:#fff}
body.pzskin textarea.in2{border-radius:14px}
body.pzskin .cap{left:5%!important;right:auto!important;bottom:16vh!important;text-align:left!important;max-width:min(780px,62vw)!important}
body.pzskin .cap .tlogo{display:block;margin:0 0 12px 0!important;max-width:min(520px,70vw)!important}
body.pzskin .cap .hbs{justify-content:flex-start!important;margin:22px 0 0 0!important}
body.pzskin .cap span,body.pzskin .cap .ctag{text-shadow:0 2px 12px #000a!important}
body.pzskin .hb{background:#ffffff1f!important;color:#fff!important;text-shadow:none!important;border:1.5px solid #fff9!important;box-shadow:none!important}
body.pzskin .hb.pl{background:#fff!important;color:#111!important;border-color:#fff!important}
body.pzskin .hb.on{border-color:var(--pa)!important;color:var(--pa)!important}
body.pzskin .hb:hover{background:#ffffff40!important}body.pzskin .hb.pl:hover{background:#fff!important}
.hring .pzring,.pzrings .pzring{width:104px;height:104px;margin:0}
.hring .pzring b,.pzrings .pzring b{font-size:28px}
.hring .pzring span,.pzrings .pzring span{bottom:-22px;font-size:10px}

.pzch .pzb2{background:transparent;color:#fff;border:1.5px solid #fffc;padding:7px 18px;font-size:13px;font-weight:600;cursor:pointer;border-radius:999px}
.pzch .pzb2:hover{background:#ffffff26}.pzch .pzb2.on{background:#ffffff26;border-color:var(--pa);color:var(--pa)}
.pzrate{width:290px;margin-bottom:18px;--sc:0}
.pzrings{display:flex;gap:30px;justify-content:center;margin-bottom:34px}
.pzring.you .fg{stroke:hsl(var(--sc) 88% 58%);transition:stroke-dasharray .25s,stroke .25s}
.pzring.you b{transition:color .25s;color:#fff}
.pzsl{-webkit-appearance:none;appearance:none;width:100%;height:8px;border-radius:99px;margin:6px 0 8px;background:linear-gradient(90deg,hsl(var(--sc) 88% 58%) var(--p,0%),#ffffff30 var(--p,0%));outline:none;cursor:pointer}
.pzsl::-webkit-slider-thumb{-webkit-appearance:none;width:26px;height:26px;border-radius:50%;background:#fff;box-shadow:0 0 0 5px hsl(var(--sc) 88% 58% / .35),0 4px 14px #0009;transition:transform .15s}
.pzsl:active::-webkit-slider-thumb{transform:scale(1.2)}
.pzsl::-moz-range-thumb{width:26px;height:26px;border:0;border-radius:50%;background:#fff;box-shadow:0 0 0 5px hsl(var(--sc) 88% 58% / .35)}
.pzslh{display:flex;justify-content:space-between;font-size:10px;letter-spacing:.28em;opacity:.85}.pzslh em{font-style:normal;letter-spacing:.12em;font-weight:700;color:hsl(var(--sc) 88% 66%)}
.pzlog{display:inline-flex;align-items:center;gap:8px;margin-top:16px;background:#fff;color:#111;border-radius:999px;padding:11px 26px;font-weight:700;font-size:14px;cursor:pointer;animation:pzpop .35s cubic-bezier(.2,1.4,.4,1)}
.pzlog:hover{box-shadow:0 8px 28px #ffffff40}.pzlog.done{background:hsl(var(--sc) 75% 58%)}
@keyframes pzpop{from{transform:scale(.6);opacity:0}to{transform:none;opacity:1}}
@media(max-width:900px){.pzin{grid-template-columns:96px 1fr}.pzrate{grid-column:1/-1;justify-self:center}}

body.pzskin{--pz-h:var(--th)}
body.pzskin .hero{height:100vh;min-height:720px}
body.pzskin .cap{max-width:min(860px,64vw)!important;bottom:13vh!important}
body.pzskin .cap .tt{font-size:clamp(34px,5.4vw,78px)}
.hsep{font-style:normal;margin:0 10px;opacity:.7}
.hinfo{display:flex;gap:22px;align-items:flex-end;margin-top:26px}
.hposter{width:118px;aspect-ratio:2/3;object-fit:cover;border-radius:12px;box-shadow:0 14px 40px #000b;flex:none}
.htx{font-size:14px;line-height:1.55;text-shadow:0 1px 10px #000a;max-width:560px}.htx b{display:block;font-size:15px;margin-bottom:2px}
.htx p{margin:8px 0 12px;display:-webkit-box;-webkit-line-clamp:3;-webkit-box-orient:vertical;overflow:hidden}
.hpills span{display:inline-block;border:1.5px solid #fffe;border-radius:999px;padding:5px 16px;font-size:12px;margin:0 8px 0 0}
body.pzskin .hbs{margin-top:20px!important}
.pzbody{position:relative;z-index:3;margin-top:-4vh}
.pzbody .pzcap{margin:70px 0 26px}
.hgal .gt{position:relative;overflow:hidden;cursor:pointer;aspect-ratio:16/9;background:#0003}
.hgal .gt img{position:absolute;inset:0;width:100%;height:100%;aspect-ratio:auto;transition:opacity .5s,transform .5s}
.hgal .gt:hover img{transform:scale(1.05)}
.hgal .gt span{position:absolute;left:0;right:0;bottom:0;padding:34px 14px 11px;background:linear-gradient(transparent,#000d);font-size:12px;letter-spacing:.04em;opacity:0;transition:opacity .3s}
.hgal .gt:hover span{opacity:1}
.pzq small{display:block;margin-top:16px;font-size:11px;letter-spacing:.28em;text-transform:uppercase;opacity:.65}
.pzfoot{margin-top:70px}.pzfoot .pzcol a small{opacity:.6}
.pzgp{display:inline-block;border:1.5px solid currentColor;border-radius:999px;padding:3px 13px;font-size:12px;margin:0 6px 6px 0;opacity:.85}
body.pzskin .pzbody .row,body.pzskin .pzbody .fact{margin-left:0}
body.pzskin .bar{padding:122px 5% 10px!important;margin:0!important;background:linear-gradient(180deg,hsl(var(--th) 45% 22% / .55),transparent)}
body.pzskin .bar h2{font-size:clamp(32px,4.6vw,60px)!important;font-weight:300!important;letter-spacing:.1em!important;line-height:1.05;margin:0 0 6px!important}
body.pzskin .bar h2::before{display:none}
body.pzskin .grid{padding:26px 5% 70px}
body.pzskin .row{padding:0 5%}

#spot,#dust,#seasonfx,#seasonvg,#tod{display:none!important}
body.pzskin .cap .htx b,.htx b{font-family:inherit!important;text-transform:none!important;color:#fff!important;text-shadow:none!important;font-size:15px!important;letter-spacing:0!important;font-weight:700!important;filter:none!important}
.htx p{font-size:14px!important;font-style:normal!important}
body.pzskin .cap{bottom:17vh!important}body.pzskin .hring{bottom:17vh}
.pzbody>div:not(.row):not(.pzcap):not(.pzgrid):not(.pzq){margin-left:5%!important;margin-right:5%!important;border-radius:18px}
body.pzskin .fact,body.pzskin .fotd{background:hsl(var(--th) 30% 15% / .72)!important;backdrop-filter:blur(10px);border:1px solid hsl(var(--th) 25% 28% / .6);border-radius:18px!important;margin-left:5%!important;margin-right:5%!important}
body.pzskin .fl{color:var(--pa)}
.pzbody .row:last-child{margin-bottom:0}
body.pzskin #app{display:flex;flex-direction:column;min-height:100vh}body.pzskin #app>*{flex:none;max-width:100%}body.pzskin #app>.empty{flex:1}
.pzfoot{margin-top:0!important}
#pzbg{position:fixed;inset:0;z-index:-1;pointer-events:none;contain:strict}
#pzbg .l{position:absolute;inset:0;opacity:0;transition:opacity .9s ease;will-change:opacity}#pzbg .l.on{opacity:1}
body.pzskin *{backdrop-filter:none!important;-webkit-backdrop-filter:none!important}
body.pzskin .badge{background:#000b}

/* ---------- new layout (cards, chapters, tonight band, stills) ---------- */
body.pzskin{--cw:168px}
body.pzskin .card .fb{font-size:13px}
body.pzskin .poster{border-radius:14px;box-shadow:0 10px 26px #0008,inset 0 0 0 1px #ffffff14}
body.pzskin .poster::after{border-radius:14px}
body.pzskin .ct{font-size:13px;font-weight:600;margin-top:11px;white-space:nowrap;overflow:hidden;text-overflow:ellipsis;letter-spacing:.01em}
body.pzskin .cm{font-size:10.5px;letter-spacing:.1em;text-transform:uppercase;color:var(--mute);margin-top:3px;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
body.pzskin .card .qr,body.pzskin .card .lbs{display:none}
body.pzskin .ov .qr,body.pzskin .ov .lbs{display:flex;margin:6px 0 0}
body.pzskin .ov{background:linear-gradient(0deg,hsl(var(--th) 40% 5% / .96) 0%,hsl(var(--th) 40% 5% / .78) 42%,transparent 78%)!important;align-items:flex-end!important;justify-content:flex-start!important;padding:14px!important}
body.pzskin .oi{width:100%}body.pzskin .ot{font-size:13px;font-weight:700;line-height:1.25}body.pzskin .om{font-size:10.5px;letter-spacing:.08em;opacity:.8;margin-top:3px}
body.pzskin .oa{display:flex;gap:7px;margin-top:10px}
body.pzskin .rb{width:32px!important;height:32px!important;border-radius:50%!important;background:#ffffff26!important;border:1.5px solid #fffa!important;color:#fff!important;font-size:12px;padding:0!important;box-shadow:none!important}
body.pzskin .rb.play{background:#fff!important;color:#111!important;border-color:#fff!important}
body.pzskin .rb.on{border-color:var(--pa)!important;color:var(--pa)!important}
body.pzskin .rb:hover{transform:scale(1.12)}
.mr{position:absolute;top:9px;left:9px;z-index:2;width:36px;height:36px;border-radius:50%;background:conic-gradient(#f5c518 var(--p),#ffffff33 0);display:grid;place-items:center;pointer-events:none;box-shadow:0 2px 10px #0008}
.mr::before{content:"";position:absolute;inset:3.5px;border-radius:50%;background:hsl(var(--th) 35% 8% / .92)}
.mr b{position:relative;font-size:10.5px;font-weight:700;color:#fff}
.sn{position:absolute;top:10px;right:10px;z-index:2;width:22px;height:22px;border-radius:50%;background:#f5c518;color:#111;font-size:12px;font-weight:900;display:grid;place-items:center;pointer-events:none;box-shadow:0 2px 8px #0008}
.lk{position:absolute;top:38px;right:12px;z-index:2;color:#ff6b81;font-size:15px;pointer-events:none;text-shadow:0 1px 6px #000}
.ht{position:absolute;top:50px;left:9px;z-index:2;background:#000b;border-radius:99px;padding:2px 8px;font-size:10px;font-weight:700;pointer-events:none}
.nb{position:absolute;right:9px;bottom:10px;z-index:2;background:var(--grad);color:#111;border-radius:6px;padding:2px 8px;font-size:10px;font-weight:800;letter-spacing:.08em;pointer-events:none}
.pbar{position:absolute;left:0;right:0;bottom:0;height:4px;background:#ffffff33;z-index:2;display:block}.pbar u{display:block;height:100%;background:var(--pa);border-radius:0 3px 3px 0;box-shadow:0 0 10px var(--pa)}
body.pzskin .poster .qb{left:9px;bottom:12px}
body.pzskin .seen,body.pzskin .badge,body.pzskin .hot,body.pzskin .lkd,body.pzskin .newb{display:none}
/* chapters: a numbered title column on the left, the shelf on the right */
body.pzskin .pzbody{display:grid;grid-template-columns:repeat(12,minmax(0,1fr));column-gap:28px;counter-reset:ch}
body.pzskin .pzbody>*{grid-column:1/-1}
body.pzskin .pzbody>.row{order:40;counter-increment:ch;display:grid;grid-template-columns:210px minmax(0,1fr);column-gap:30px;padding:0 5%;margin:0 0 54px;--cw:172px}
body.pzskin .pzbody>.row.wide{--cw:330px}
body.pzskin .row h2{grid-column:1;grid-row:1;flex-direction:column;align-items:flex-start;gap:6px;align-self:start;margin:0;font-size:12.5px;letter-spacing:.3em}
body.pzskin .row h2::before{content:var(--n,counter(ch,decimal-leading-zero));display:block;width:auto;height:auto;background:none;font-size:70px;font-weight:200;line-height:1;letter-spacing:0;color:transparent;-webkit-text-stroke:1px hsl(var(--th) 55% 78% / .6);margin-bottom:8px}
body.pzskin .row h2::after{content:"";display:block;width:34px;height:2px;background:var(--pa);margin-top:8px}
body.pzskin .row h2 small{order:0;margin:0;font-size:10.5px;letter-spacing:.22em;color:var(--mute)}body.pzskin .row h2 small::after{content:" FILMS"}
body.pzskin .row h2 .btn{margin:12px 0 0}
body.pzskin .row .scroller{grid-column:2;grid-row:1;padding:14px 8px 24px!important;margin:-14px -8px -24px!important}
body.pzskin .row .arrow.l{left:calc(5% + 224px)}body.pzskin .row .arrow.r{right:calc(5% - 22px)}
body.pzskin .row.wide .poster{aspect-ratio:16/9}
body.pzskin .row.wide .ct{font-size:14px}
body.pzskin .row.wide .cm{color:var(--pa)}
/* tonight band: ticker, film of the day, mix + spotlight */
body.pzskin .pzbody>.row[data-t="Continue watching"]{order:10}body.pzskin .pzbody>.row[data-t="New on your PC"]{order:11}
body.pzskin .pzbody>.fact{order:20;margin:10px 5% 34px!important;background:none!important;border:0!important;border-top:1px solid hsl(var(--th) 25% 32% / .7)!important;border-bottom:1px solid hsl(var(--th) 25% 32% / .7)!important;border-radius:0!important;padding:16px 4px}
body.pzskin .pzbody>.fotd{order:21;grid-column:1/8;margin:0 0 54px 5vw!important}
body.pzskin .pzbody>.hx9{order:22;grid-column:8/13;margin:0 5vw 54px 0!important;display:flex;flex-direction:column;gap:18px}
body.pzskin .pzbody>.hx9>*{margin:0!important;flex:1}
body.pzskin .pzbody>.pzcap{order:30}body.pzskin .pzbody>.pzgrid{order:31;grid-column:1/-1;justify-self:center}body.pzskin .pzbody>.pzq{order:32}
body.pzskin .fotd,body.pzskin .hxc{background:hsl(var(--th) 28% 14% / .72)!important;border:1px solid hsl(var(--th) 25% 28% / .6)!important;border-radius:20px!important;padding:22px!important}
/* library: stills mode */
body.pzskin #app.stills .grid{grid-template-columns:repeat(auto-fill,minmax(310px,1fr));gap:26px 18px}
body.pzskin #app.stills .grid .poster{aspect-ratio:16/9}
body.pzskin .grid{--cw:172px;gap:30px 16px}
@media(max-width:1100px){body.pzskin .pzbody>.fotd,body.pzskin .pzbody>.hx9{grid-column:1/-1;margin:0 5% 30px!important}body.pzskin .pzbody>.row{grid-template-columns:1fr}body.pzskin .row h2,body.pzskin .row .scroller{grid-column:1}body.pzskin .row h2{grid-row:1;margin-bottom:14px}body.pzskin .row .scroller{grid-row:2}body.pzskin .row .arrow.l{left:5%}}
body.pzskin .bar{flex-wrap:wrap;gap:6px 12px;align-items:center}body.pzskin .bar h2{flex:1 0 100%!important;white-space:nowrap}
body.pzskin #pv{border-radius:18px!important;background:hsl(var(--th) 30% 11%)!important;box-shadow:0 24px 70px #000,0 0 0 1px hsl(var(--th) 30% 30% / .6)!important}

/* ---------- tile design: no numbers, header above the shelf, glass tiles ---------- */
body.pzskin .row h2::before{content:"";display:block;width:22px;height:2px;background:var(--pa);border-radius:2px;font-size:0;-webkit-text-stroke:0;margin:0;flex:none}
body.pzskin .row h2::after{content:"";display:block;flex:1;height:1px;margin:0 0 0 6px;background:linear-gradient(90deg,hsl(var(--th) 30% 45% / .55),transparent)}
body.pzskin .row h2{flex-direction:row!important;align-items:center!important;gap:14px!important;margin:0 0 4px!important;grid-column:auto!important}
body.pzskin .row h2 small::after{content:" FILMS"}
body.pzskin .row h2 .btn{margin:0}
body.pzskin .pzbody>.row{display:block;margin:0 0 44px;--cw:178px}
body.pzskin .pzbody>.row.wide{--cw:340px}
body.pzskin .row .scroller{grid-column:auto!important;padding:16px 8px 28px!important;margin:4px -8px -28px!important}
body.pzskin .row .arrow.l{left:calc(5% - 22px)}body.pzskin .row .arrow.r{right:calc(5% - 22px)}
body.pzskin .card{background:hsl(var(--th) 28% 14% / .62);border:1px solid hsl(var(--th) 25% 27% / .7);border-radius:18px;padding:8px 8px 12px;transition:transform .3s cubic-bezier(.2,.8,.2,1),border-color .25s,background .25s}
body.pzskin .card:hover{background:hsl(var(--th) 30% 18% / .85);border-color:hsl(var(--ch,var(--th)) 70% 62% / .75)}
body.pzskin .card .poster{border-radius:12px;box-shadow:0 6px 18px #0009}
body.pzskin .card:hover .poster{box-shadow:0 6px 18px #0009}
body.pzskin .card .poster::after{border-radius:12px}
body.pzskin .cap2{padding:10px 4px 0}
body.pzskin .cap2 .ct{margin:0;font-size:13px}
body.pzskin .cap2 .cm{display:flex;justify-content:space-between;align-items:center;gap:8px;margin-top:5px}
body.pzskin .cap2 .cm span{overflow:hidden;text-overflow:ellipsis}
body.pzskin .cr{flex:none;color:#f5c518;font-size:11px;letter-spacing:.04em;font-weight:700}
body.pzskin .row.wide .cm{color:var(--mute)}body.pzskin .row.wide .cm span{color:var(--pa)}
body.pzskin .ov .qb{position:static;margin:8px 0 0}
body.pzskin .ht{top:10px;left:10px}
body.pzskin .card .qb{display:none}body.pzskin .ov .qb{display:flex}
body.pzskin .grid{gap:22px 14px}
body.pzskin #app.stills .grid .poster{aspect-ratio:16/9}

/* ---------- recap banner + bolder Wrapped ---------- */
.wrh{position:relative;margin:6px 5vw 34px;border-radius:30px;overflow:hidden;display:flex;justify-content:space-between;align-items:center;gap:20px;padding:44px 56px;min-height:320px;
 background:linear-gradient(120deg,hsl(var(--hh) 92% 52%),hsl(calc(var(--hh) + 70) 90% 46%),hsl(calc(var(--hh) + 150) 85% 40%));background-size:220% 220%;animation:wrhg 12s ease infinite;box-shadow:0 30px 80px -20px hsl(var(--hh) 90% 40% / .7)}
@keyframes wrhg{0%,100%{background-position:0 50%}50%{background-position:100% 50%}}
.wrh::before{content:"";position:absolute;width:520px;height:520px;border-radius:50%;right:-120px;top:-200px;background:#ffffff22;filter:blur(2px)}
.wrh::after{content:"";position:absolute;width:300px;height:300px;border-radius:50%;left:30%;bottom:-170px;background:#00000026}
.wrh-t{position:relative;z-index:2;max-width:560px}
.wrh-k{display:inline-block;background:#00000040;padding:7px 16px;border-radius:99px;font-size:11px;font-weight:700;letter-spacing:.24em}
.wrh h2{margin:18px 0 10px;font-size:clamp(44px,6.4vw,84px);font-weight:900;letter-spacing:-.04em;line-height:.92;text-shadow:5px 5px 0 #0003}
.wrh p{margin:0 0 22px;font-size:15px;font-weight:600;opacity:.95}
.wrh-b{display:flex;gap:10px;flex-wrap:wrap;align-items:center}
.wrh-play{background:#fff;color:#111;border-radius:99px;padding:13px 28px;font-weight:800;font-size:14px;cursor:pointer;transition:transform .2s}.wrh-play:hover{transform:scale(1.06)}
.wrh-y{border:1.5px solid #fffc;border-radius:99px;padding:8px 16px;font-size:12px;font-weight:700;letter-spacing:.1em;cursor:pointer}.wrh-y.on,.wrh-y:hover{background:#00000040}
.wrh-p{position:relative;z-index:2;display:flex;padding-right:30px;flex:none}
.wrh-p img{width:150px;aspect-ratio:2/3;object-fit:cover;border-radius:14px;box-shadow:0 18px 40px #0007;margin-left:-62px;transform:rotate(calc((var(--i) - 1.5) * 7deg)) translateY(calc(var(--i) * -6px));transition:transform .3s}
.wrh-p img:hover{transform:rotate(0) translateY(-14px) scale(1.06);z-index:5}
@media(max-width:900px){.wrh{flex-direction:column;align-items:flex-start;padding:32px}.wrh-p{display:none}}
#wrap .wk{display:inline-block;background:#00000040;padding:7px 16px;border-radius:99px;font-weight:700;letter-spacing:.22em;font-size:12px;opacity:1}
#wrap .wb{font-weight:900;letter-spacing:-.045em;line-height:.88;text-shadow:6px 6px 0 #0003}
#wrap .wm{font-weight:900;letter-spacing:-.025em}
#wrap .wrank{display:flex;flex-direction:column;gap:12px;width:min(560px,90vw);margin:24px auto 0;text-align:left}
#wrap .wrk{display:flex;align-items:center;gap:18px;padding:12px 20px;border-radius:20px;background:#00000033;animation:wrkin .6s cubic-bezier(.2,.9,.2,1) both}
#wrap .wrk>b{font-size:46px;font-weight:900;min-width:50px;color:#fff;opacity:.5;line-height:1}
#wrap .wrk span{display:block;font-size:21px;font-weight:800;line-height:1.15}#wrap .wrk small{display:block;opacity:.8;font-size:13px;margin-top:3px}
#wrap .wrk img{height:72px;border-radius:7px;box-shadow:0 8px 20px #0007}
#wrap .wrk:first-child{background:#fff;color:#111;transform-origin:left}#wrap .wrk:first-child>b{color:#111;opacity:1}#wrap .wrk:first-child span{font-size:27px}
@keyframes wrkin{from{opacity:0;transform:translateX(-70px)}to{opacity:1;transform:none}}
#wrap .wcard{position:relative;display:grid;grid-template-columns:1fr 150px;gap:22px;width:min(640px,92vw);margin:0 auto;padding:30px;border-radius:30px;text-align:left;background:linear-gradient(145deg,#ffffff38,#00000040);box-shadow:0 30px 80px #0009,inset 0 0 0 1px #ffffff40}
#wrap .wcs{font-size:11px;font-weight:800;letter-spacing:.26em;margin-bottom:16px}
#wrap .wcc{display:grid;grid-template-columns:1fr 1fr;gap:16px}#wrap .wcc h4{margin:0 0 8px;font-size:10.5px;letter-spacing:.22em;opacity:.8}
#wrap .wcc ol{margin:0;padding:0;list-style:none;counter-reset:n;font-size:14px;font-weight:700;line-height:1.55}#wrap .wcc li{counter-increment:n}#wrap .wcc li::before{content:counter(n);display:inline-block;width:20px;opacity:.55;font-weight:900}#wrap .wcc li{white-space:nowrap;overflow:hidden;text-overflow:ellipsis;max-width:190px}
#wrap .wcn{display:flex;gap:26px;margin-top:20px}#wrap .wcn b{display:block;font-size:34px;font-weight:900;line-height:1}#wrap .wcn span{font-size:10.5px;letter-spacing:.2em;text-transform:uppercase;opacity:.8}
#wrap .wcp{margin-top:18px;display:inline-block;background:#fff;color:#111;border-radius:99px;padding:8px 18px;font-weight:800;font-size:14px}
#wrap .wcr{position:relative;min-height:230px}#wrap .wcr img{position:absolute;width:120px;border-radius:10px;box-shadow:0 14px 34px #000a;left:calc(var(--i) * 12px);top:calc(var(--i) * 56px);transform:rotate(calc((var(--i) - 1) * 6deg))}
@media(max-width:620px){#wrap .wcard{grid-template-columns:1fr}#wrap .wcr{display:none}}
</style>
<link rel="stylesheet" href="https://fonts.googleapis.com/css2?family=Montserrat:wght@300;400;500;600;700&family=Cinzel:wght@400;500&display=swap"></head><body class="pzskin">
<nav id="nav">
 <div class="logo" id="logo"><svg class="pzmark" viewBox="0 0 46 22" aria-hidden="true"><circle cx="10" cy="11" r="10" fill="#ff8000"/><circle cx="23" cy="11" r="10" fill="#00e054"/><circle cx="36" cy="11" r="10" fill="#40bcf4"/></svg><span>Letterboxd</span></div>
 <div class="tab on" data-view="home">Home</div>
 <div class="tab" data-view="all">Library</div>
 <div class="tab" data-view="diary">Diary</div>
 <div class="tab" data-view="recap">Recap</div>
 <div class="tab" data-view="list">Watchlist</div>
 <div class="tab" data-view="offdev">Not on PC</div>
 <div class="tab" data-view="adult">Adult</div>
 <div class="tab" data-view="colls">Lists</div>
 <div class="tab" data-view="series">Series</div>
 <div class="tab" data-view="stats">Stats</div>
 <div class="tab" data-view="profile">Profile</div>
 <div class="tab" data-view="quiz">Quiz</div>
 <div class="tab" data-view="trend">Popular</div>
 <div class="sp"></div>
 <button class="sur" id="sur">Random</button>
 <input class="search" id="q" placeholder="Search films, people, genres" autocomplete="off">
 <button class="btn r s lgb" data-act="logopen">+ LOG</button>
 <button class="icon" id="bell" data-x="bell" title="New films on your PC">&#128276;</button>
 <button class="icon" id="helpbtn" data-x="help" title="Help and tour" style="font-weight:700">?</button>
 <button class="icon" id="gear" title="Settings">&#9881;</button>
</nav>
<div id="splash"><div class="spi"><svg class="sdots" viewBox="0 0 46 22" aria-hidden="true"><circle cx="10" cy="11" r="10" fill="#ff8000"/><circle cx="23" cy="11" r="10" fill="#00e054"/><circle cx="36" cy="11" r="10" fill="#40bcf4"/></svg><span class="swm">Letterboxd</span></div></div>
<div id="amb"></div>
<main id="app"></main>
<div id="mroot"></div>
<div id="pill"></div>
<div id="toast"></div>
<script>
const $=s=>document.querySelector(s);
const esc=s=>String(s==null?'':s).replace(/[&<>"']/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
let S={movies:[],st:{},view:'home',q:'',sort:'az',genre:'',state:'',ver:-1,heroIds:[],hi:0,anim:true};
let ST={tab:'toggles',sel:new Set(),filter:''};
let modalOpen=false;

async function api(path,body){
  const r=await fetch(path,body===undefined?{}:{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify(body)});
  return r.json();
}
function toast(t){const e=$('#toast');e.textContent=t;e.style.display='block';clearTimeout(toast.t);toast.t=setTimeout(()=>e.style.display='none',3200)}
function hue(t){let h=0;for(const c of String(t))h=(h*31+c.charCodeAt(0))%360;return h}
function rt(m){return m.runtime?(Math.floor(m.runtime/60)?Math.floor(m.runtime/60)+'h ':'')+(m.runtime%60)+'m':''}

function card(m,rank){
  const img=m.poster?`<img loading="lazy" src="/img/p/${m.id}?v=${m.v}" onload="this.classList.add('ld')" onerror="this.remove()">`:'';
  return `<div class="card" data-id="${m.id}"><div class="poster"><div class="fb" style="--h:${hue(m.title)}">${esc(m.title)}<i class="fy">${m.year||''}</i><span class="fa" data-pe="${m.id}">+ Add poster</span></div>${img}<span class="shine"></span>${m.media==='tv'?'<span class="tvb">TV</span>':''}
  <div class="ov"><div class="oi"><div class="ot">${esc(m.title)}</div><div class="om">${[m.year,rt(m)].filter(Boolean).join(' &bull; ')}</div>
   <div class="oa"><button class="rb play" data-play="${m.id}" title="Play in mpv">&#9654;</button><button class="rb${m.watched?' on':''}" data-w="${m.id}" title="Mark watched">&#10003;</button><button class="rb${m.mylist?' on':''}" data-ml="${m.id}" title="${m.mylist?'Remove from My List':'Add to My List'}">${m.mylist?'&#9829;':'+'}</button><button class="rb" data-info="${m.id}" title="More info">i</button></div></div></div>
  ${m.rating?`<span class="badge">&#9733; ${m.rating.toFixed(1)}</span>`:''}${m.watched?'<span class="seen">&#10003;</span>':''}${m.liked?'<span class="lkd">&#9829;</span>':''}${m.trend?`<span class="hot">&#128293; #${m.trend}</span>`:''}${qbHtml(m)}${m.new?'<span class="newb">NEW</span>':''}</div>
  <div class="ct">${esc(m.title)}</div>${m.my_rating?`<div class="lbs">${hs(m.my_rating)}</div>`:''}<div class="cm">${[m.year,rt(m),fmtSize(m.size)].filter(Boolean).join(' &bull; ')}</div>${qrHtml(m)}</div>`;
}
function rowHtml(t,list,rank,extra){
  return `<section class="row" data-t="${esc(t)}"><h2>${esc(t)}<small>${list.length}</small>${extra||''}</h2><button class="arrow l" data-sc="-1">&#8249;</button>
  <div class="scroller">${list.map(m=>card(m)).join('')}</div><button class="arrow r" data-sc="1">&#8250;</button></section>`;
}
function homeView(list){
  let heroes=S.heroIds.map(id=>list.find(m=>m.id===id&&m.backdrop)).filter(Boolean);
  S.heroIds=heroes.map(m=>m.id);
  const pool=list.filter(m=>m.backdrop&&m.overview&&!S.heroIds.includes(m.id)).sort(()=>Math.random()-.5);
  if(heroDirect())pool.sort((a,b)=>(a.trailer?1:0)-(b.trailer?1:0));
  while(heroes.length<5&&pool.length){const m=pool.pop();heroes.push(m);S.heroIds.push(m.id)}
  if(S.hi>=heroes.length)S.hi=0;
  let h='';
  if(heroes.length){
    h+=`<div class="hero" id="hero">${heroes.map((m,i)=>`<div class="slide${i===S.hi?' on':''}"><div class="bg" style="background-image:url(/img/b/${m.id}?v=${m.v})"></div><div class="in">
     <h1>Lights down.<br>Your movie night starts here.</h1><div class="hsub">Your library, your diary, your year in film.</div>
     </div>
     <div class="cap">${m.tagline?`<div class="ctag">${esc(m.tagline)}</div>`:''}<img class="tlogo" src="/img/l/${m.id}" alt="" onload="this.nextElementSibling.style.display='none'" onerror="this.remove()"><b class="tt">${esc(m.title)}</b> <span>${[m.year,rt(m)].filter(Boolean).join('<i class="hsep">|</i>')}</span>${heroInfo(m)}<div class="hbs"><button class="hb pl" data-play="${m.id}" title="Play in mpv">&#9654;</button><button class="hb" data-info="${m.id}" title="Details">i</button><button class="hb${m.mylist?' on':''}" data-ml="${m.id}" title="${m.mylist?'In My List':'Add to My List'}">${m.mylist?'&#9829;':'+'}</button></div></div>${heroRing(m)}</div>`).join('')}
     ${heroes.length>1?`<div class="dots">${heroes.map((m,i)=>`<span class="dot${i===S.hi?' on':''}" data-hero="${i}"><i></i></span>`).join('')}</div>`:''}</div>`;
  } else h+='<div class="pad"></div>';
  const rows=[];v6Rows(list,rows);
  const mine=list.filter(m=>m.mylist);if(mine.length)rows.push(['My List',mine]);
  const tr=list.filter(m=>m.trend>0).sort((a,b)=>a.trend-b.trend);
  if(tr.length)rows.push(['Popular this week',tr.slice(0,14)]);
  const pp=list.filter(m=>m.popularity>0).sort((a,b)=>b.popularity-a.popularity);
  if(pp.length>=5)rows.push(['Most popular on TMDB',pp.slice(0,20)]);
  rows.push(['Recently added',[...list].sort((a,b)=>b.added-a.added).slice(0,20)]);
  const top=list.filter(m=>m.rating>0).sort((a,b)=>b.rating-a.rating);
  if(top.length>=5)rows.push(['Highest rated',top.slice(0,14)]);
  const unseen=list.filter(m=>!m.watched);
  if(unseen.length&&unseen.length<list.length)rows.push(['Not watched yet',unseen.slice(0,30)]);
  const gc={};list.forEach(m=>m.genres.forEach(g=>(gc[g]=gc[g]||[]).push(m)));
  Object.entries(gc).filter(e=>e[1].length>=3).sort((a,b)=>b[1].length-a[1].length).slice(0,12)
    .forEach(([g,l])=>rows.push([g,l.sort((a,b)=>b.rating-a.rating).slice(0,30)]));
  const wait=list.filter(m=>m.status!=='ok');
  if(wait.length)rows.push(['Waiting for details',wait.slice(0,30)]);
  return h+(heroes.length?'<div class="pzbody">':'')+pzGallery(list)+pzQuote(list)+factHtml()+rows.map(r=>rowHtml(r[0],r[1],r[2],r[3])).join('')+(heroes.length?'</div>':'');
}
function match(m,q){
  return (m.title+' '+m.file+' '+m.genres.join(' ')+' '+m.director+' '+m.cast.join(' ')+' '+(m.year||'')+' '+(m.res||'')+' '+(m.hdr||'')+' '+(m.note||'')).toLowerCase().includes(q);
}
function gridView(list,title,tools){
  let h=`<div class="bar"><h2>${title}</h2>`;
  if(tools){
    const gs=[...new Set(S.movies.flatMap(m=>m.genres))].sort();
    h+=`<select id="fstate">${[['','All movies'],['list','My List'],['unw','Not watched'],['seen','Watched'],['trend','Trending now'],['new','New'],['dup','Duplicates'],['resume','Continue watching']].map(o=>`<option value="${o[0]}" ${o[0]===S.state?'selected':''}>${o[1]}</option>`).join('')}</select><select id="fgenre"><option value="">All genres</option>${gs.map(g=>`<option ${g===S.genre?'selected':''}>${esc(g)}</option>`).join('')}</select>
    ${smartSelects()}<select id="fsort">${[['az','A - Z'],['new','Newest year'],['old','Oldest year'],['rate','Top rated'],['long','Longest'],['added','Recently added'],['trend','Trending first'],['pop','Most popular'],['mine','My rating']]
     .map(o=>`<option value="${o[0]}" ${o[0]===S.sort?'selected':''}>${o[1]}</option>`).join('')}</select>`;
  }
  h+=`${tools?saveBtn():''}<span style="color:#9ab;font-size:14px">${list.length} films</span></div><div class="grid">${list.map(m=>card(m)).join('')}</div>`;
  return h;
}
function render(){
  const keepY=window.scrollY,keepL={};
  document.querySelectorAll('.row').forEach(r=>{const s=r.querySelector('.scroller');if(s)keepL[r.dataset.t]=s.scrollLeft});
  const app=$('#app'),list=S.movies,q=S.q.trim().toLowerCase();
  if(!list.length){
    app.innerHTML=`<div class="empty"><h2>Welcome to your library</h2><p>Three quick steps and your movies show up with posters.</p>
    <ol class="gs"><li><b>Add your movie folder.</b> Subfolders are included, and nothing is ever deleted.</li><li><b>Add a free TMDB key</b> so posters and details can download.</li><li><b>Wait a minute.</b> Posters appear as they arrive.</li></ol>
    <button class="btn r" data-act="open-folders">+ Add a folder</button> <button class="btn g" data-x="z2:tmdb">Add TMDB key</button></div>`;return;
  }
  if(q){const r=list.filter(m=>match(m,q)).sort((a,b)=>a.title.localeCompare(b.title));
    app.innerHTML=r.length?gridView(r,'Results for "'+esc(S.q.trim())+'"',false):`<div class="empty"><h2>No results</h2><p>Nothing matches "${esc(S.q)}".</p></div>`;}
  else if(S.person)app.innerHTML=personView(list);
  else if(S.view==='all'){
    let r=list.filter(m=>smartPass(m,curF()));
    const s=S.sort,cmp={az:(a,b)=>a.title.localeCompare(b.title),new:(a,b)=>(b.year||0)-(a.year||0),old:(a,b)=>(a.year||9999)-(b.year||9999),
      rate:(a,b)=>b.rating-a.rating,long:(a,b)=>b.runtime-a.runtime,added:(a,b)=>b.added-a.added,trend:(a,b)=>(a.trend||1e9)-(b.trend||1e9),pop:(a,b)=>b.popularity-a.popularity,mine:(a,b)=>(b.my_rating||0)-(a.my_rating||0)||a.title.localeCompare(b.title)};
    r.sort(cmp[s]);app.innerHTML=gridView(r,'All Movies',true);
  } else if(S.view==='diary')app.innerHTML=diaryView(list);
  else if(S.view==='recap')app.innerHTML=recapView(list);
  else if(S.view==='quiz')app.innerHTML=quizView(list);
  else if(S.view==='series')app.innerHTML=seriesView(list);
  else if(S.view==='stats')app.innerHTML=statsView(list);
  else if(S.view==='colls')app.innerHTML=collsView(list);
  else if(S.view==='trend')app.innerHTML=trendView(list);
  else if(S.view==='list'){const l=list.filter(m=>m.mylist).sort((a,b)=>a.title.localeCompare(b.title));
    app.innerHTML=l.length?gridView(l,'My List',false):`<div class="empty"><h2>Your list is empty</h2><p>Hover a poster and click the + button to save movies here.</p></div>`}
  else app.innerHTML=homeView(list);
  window.scrollTo(0,keepY);
  document.querySelectorAll('.row').forEach(r=>{const sc=r.querySelector('.scroller');if(sc&&keepL[r.dataset.t]){sc.style.scrollBehavior='auto';sc.scrollLeft=keepL[r.dataset.t];sc.style.scrollBehavior=''}});
}
/* v10.1: background updates (details arriving from TMDB) patch only the changed cards instead of redrawing the whole page */
const SOFT_USER=['watched','mylist','my_rating','note','resume_on','resume_at','resume_pct','new','private','pfolder','colls','dup','diary','subpick'];
function softApply(old,nm){
  if(!old||!old.length||old.length!==nm.length)return false;
  const om=new Map(old.map(m=>[m.id,m])),ch=[];
  for(const m of nm){
    const o=om.get(m.id);if(!o)return false;
    if(JSON.stringify(o)===JSON.stringify(m))continue;
    for(const k of SOFT_USER)if(JSON.stringify(o[k])!==JSON.stringify(m[k]))return false;
    ch.push(m);
  }
  S.movies=nm;
  if(!ch.length)return true;
  const T=document.createElement('template');
  ch.forEach(m=>document.querySelectorAll('.card[data-id="'+m.id+'"]').forEach(el=>{T.innerHTML=card(m);const n=T.content.firstElementChild;if(n)el.replaceWith(n)}));
  try{paintCards()}catch(e){}
  clearTimeout(softApply.t);
  softApply.t=setTimeout(()=>{if(!modalOpen&&['home','all','list'].includes(S.view)&&!(S.q||'').trim())render()},8000);
  return true;
}
async function loadMovies(bg){
  const nm=splitAdult(await api('/api/movies'));
  if(bg===true&&softApply(S.movies,nm))return;
  S.movies=nm;render();
}
async function poll(){
  const pill=$('#pill');
  try{
    const st=await api('/api/state');S.st=st;
    if(st.version!==S.ver){S.ver=st.version;await loadMovies(true)}
    let t='',err=false;
    if(st.last_error){t=st.last_error;err=true}
    else if(st.pending>0)t='Downloading movie details... '+st.pending+' left';
    pill.style.display=t?'block':'none';pill.textContent=t;pill.className=err?'err':'';
  }catch(e){pill.style.display='block';pill.className='err';pill.textContent='The app window was closed. Start it again from the .bat file.'}
}
async function play(id){const r=await api('/api/play',{id});if(r.error)toast(r.error);else toast(r.start?'Opening in mpv at '+r.start+'...':'Opening in mpv...')}

/* ---------- modals ---------- */
function showModal(html){pvHide();modalOpen=true;document.body.classList.add('lock');$('#mroot').innerHTML=`<div class="mback" id="mb"><div class="modal">${html}</div></div>`}
function closeModal(){modalOpen=false;document.body.classList.remove('lock');$('#mroot').innerHTML=''}
function openDetails(id,matchOpen,trailer){
  v6Seen(id);
  const m=S.movies.find(x=>x.id===id);if(!m)return;
  const bg=m.backdrop?`background-image:url(/img/b/${m.id}?v=${m.v})`:`background:linear-gradient(135deg,hsl(${hue(m.title)} 45% 28%),#181818)`;
  let note='';
  if(m.status==='pending')note='Details are being downloaded from TMDB... they appear here automatically.';
  else if(m.status==='notfound')note='No match found on TMDB for "'+esc(m.file)+'". Click "Fix match" and search for the right movie.';
  else if(m.status==='error')note='Could not download details (it will retry). You can also use "Fix match".';
  else if(!m.overview)note='TMDB has no description for this movie.';
  if(!S.st.has_key&&m.status!=='ok')note='No TMDB key yet. Open Settings (gear icon) > TMDB key.';
  const dirs=m.director?m.director.split(', '):[],st5=m.rating?Math.round(m.rating/2*10)/10:0,chip=n=>`<a class="lbc" data-person="${esc(n)}">${esc(n)}</a>`;
  const ico={eye:'<svg viewBox="0 0 24 24" width="34" height="34"><path fill="currentColor" d="M12 5C6.5 5 2.7 9.2 1 12c1.7 2.8 5.5 7 11 7s9.3-4.2 11-7c-1.7-2.8-5.500-7-11-7zm0 11a4 4 0 1 1 0-8 4 4 0 0 1 0 8zm0-6a2 2 0 1 0 0 4 2 2 0 0 0 0-4z"/></svg>',
   play:'<svg viewBox="0 0 24 24" width="34" height="34"><circle cx="12" cy="12" r="10" fill="none" stroke="currentColor" stroke-width="2"/><path fill="currentColor" d="M10 8v8l6-4z"/></svg>',
   clock:'<svg viewBox="0 0 24 24" width="34" height="34"><circle cx="12" cy="12" r="9" fill="none" stroke="currentColor" stroke-width="2"/><path d="M12 7v5l3 2" fill="none" stroke="currentColor" stroke-width="2"/><circle cx="19" cy="19" r="4" fill="#456"/><path d="M19 17v4M17 19h4" stroke="currentColor" stroke-width="1.6"/></svg>'};
  showModal(`<button class="x" data-act="close">&#10005;</button>
  <div class="mhead lbh" style="${bg}"></div>
  <div class="lbp">
   <div class="lbl">
    <div class="lbpost">${m.poster?`<img src="/img/p/${m.id}?v=${m.v}" alt="">`:`<div class="fb" style="--h:${hue(m.title)}">${esc(m.title)}<i class="fy">${m.year||''}</i><span class="fa" data-pe="${m.id}">+ Add poster</span></div>`}</div>
    <div class="lbst">${m.rating?`<span class="g">&#9733; ${m.rating.toFixed(1)}</span>`:''}${m.media==='tv'?`<span class="tvb">TV</span><span>${m.seasons?m.seasons+' season'+(m.seasons>1?'s':''):'Series'}</span>`:''}${m.year?`<span>${m.year}</span>`:''}${rt(m)?`<span>${rt(m)}</span>`:''}</div>
    <div class="lbbox"><div class="lbbh"><span>IN YOUR LIBRARY</span>${m.trailer?`<a data-act="trailer" data-id="${m.id}">&#9654; Trailer</a>`:`<a target="_blank" rel="noopener" href="https://www.youtube.com/results?search_query=${encodeURIComponent(m.title+' '+(m.year||'')+' official trailer')}">Find trailer</a>`}</div>
     <a class="lbplay" data-play="${m.id}">&#9654; Play in mpv${m.resume_on&&m.resume_at?' (from '+esc(m.resume_at)+')':''}</a>
     <div class="lbfi">${fileInfo(m)}</div></div>
   </div>
   <div class="lbm">
    <h1 class="lbt">${esc(m.title)}${m.year?` <small>${m.year}</small>`:''}${dirs.length?` <span class="lbd">Directed by ${dirs.map(personLink).join(', ')}</span>`:''}</h1>
    ${note?`<div class="note">${note}</div>`:''}
    ${m.tagline?`<div class="lbtag">${esc(m.tagline)}</div>`:''}
    <p class="lbov">${esc(m.overview)}</p>
    <div class="lbtabs"><a class="on" data-act="lbtab" data-k="cast">Cast</a><a data-act="lbtab" data-k="crew">Crew</a><a data-act="lbtab" data-k="details">Details</a><a data-act="lbtab" data-k="genres">Genres</a><a data-act="lbtab" data-k="releases">Releases</a></div>
    <div class="lbpane" data-p="cast">${m.cast.length?m.cast.map(chip).join(''):'<span class="lbn">No cast listed.</span>'}</div>
    <div class="lbpane" data-p="crew" style="display:none">${dirs.length?`<div class="lbn">Director</div>${dirs.map(chip).join('')}`:'<span class="lbn">No crew listed.</span>'}</div>
    <div class="lbpane" data-p="details" style="display:none"><div class="lbkv"><b>Runtime</b><span>${rt(m)||'-'}</span></div><div class="lbkv"><b>Year</b><span>${m.year||'-'}</span></div>${m.collection?`<div class="lbkv"><b>Series</b><span>${esc(m.collection)}</span></div>`:''}<div class="lbkv"><b>File</b><span>${esc(m.file)}</span></div><div class="lbkv"><b>Folder</b><span>${esc(m.folder)}</span></div></div>
    <div class="lbpane" data-p="genres" style="display:none">${m.genres.length?m.genres.map(g=>`<span class="lbc">${esc(g)}</span>`).join(''):'<span class="lbn">No genres listed.</span>'}</div>
    <div class="lbpane" data-p="releases" style="display:none"><div class="lbkv"><b>Released</b><span>${m.year||'-'}</span></div>${m.trend?`<div class="lbkv"><b>Trending</b><span>#${m.trend} on TMDB this week</span></div>`:''}</div>
    <div class="lbmine" id="lbmine" style="display:none">${v6Mine(m)}</div>
    <div id="matchbox"></div>
    <div class="fn">"Remove" only hides it in this app. Your file is never deleted.</div>
   </div>
   <div class="lbr">
    <div class="lbact">
     <div class="lbi3"><a data-act="watch" data-id="${m.id}" class="${m.watched?'on':''}">${ico.eye}<span>${m.watched?'Watched':'Watch'}</span></a><a data-play="${m.id}" class="pl3">${ico.play}<span>Play</span></a><a data-act="mylist" data-id="${m.id}" class="${m.mylist?'on':''}">${ico.clock}<span>Watchlist</span></a></div>
     <div class="lbrate"><small>${m.my_rating?'Rated':'Rate'}</small><div class="stars lbs5">${[1,2,3,4,5].map(n=>`<span data-star="${n}" data-id="${m.id}" class="${n<=m.my_rating?'on':(n-.5===m.my_rating?'half':'')}">&#9733;</span>`).join('')}</div></div>
     <a class="lbrow" data-x="pzopen" data-id="${m.id}">&#127916; Poster page</a>
     <a class="lbrow" data-act="lbmine">Diary, notes and lists...</a>
     <a class="lbrow" data-x="xropen" data-id="${m.id}">X-Ray: cast and trivia</a>
     <a class="lbrow" data-x="adulttog" data-id="${m.id}">${m.adult?'Remove from Adult':'Move to Adult'}</a>
     <a class="lbrow" data-act="fix" data-id="${m.id}">Fix match</a>
     <a class="lbrow" data-act="pe" data-id="${m.id}" data-from="details">Change poster</a>
     <a class="lbrow" data-act="hide1" data-id="${m.id}">Remove from library</a>
    </div>
    ${m.rating?`<div class="lbrt"><div class="lbrh"><span>RATINGS</span><span>TMDB</span></div><div class="lbbar"><i style="width:${m.rating*10}%"></i></div><div class="lbbig">${st5.toFixed(1)}<small> / 5</small></div></div>`:''}
   </div>
  </div>${moreHtml(m)}`);
  loadSubs(id);
  if(matchOpen)openMatch(id);
  if(trailer)startTrailer(id);
}
function openMatch(id){
  const m=S.movies.find(x=>x.id===id);
  $('#matchbox').innerHTML=`<div style="margin-top:16px"><div class="hint">Type the real name of the movie or series, then click the correct result.</div>
  <div class="frow"><input class="in2" id="mq" value="${esc(m.title)}"><button class="btn s r" data-act="msearch" data-id="${id}">Search</button></div><div class="mres" id="mres"></div></div>`;
  $('#mq').focus();
}
async function doSearch(id){
  const q=$('#mq').value.trim();if(!q)return;
  $('#mres').innerHTML='<div class="hint">Searching...</div>';
  const r=await api('/api/search?q='+encodeURIComponent(q));
  if(r.error){$('#mres').innerHTML='<div class="note">'+esc(r.error)+'</div>';return}
  $('#mres').innerHTML=r.length?r.map(x=>`<div class="mr">${x.poster?`<img src="https://image.tmdb.org/t/p/w92${x.poster}">`:'<div class="ph"></div>'}
   <div class="t"><b>${esc(x.title)}</b> (${esc(x.year||'?')})${x.media==='tv'?' <span class="tvb">TV</span>':''}<small>${esc(x.overview)}</small></div>
   <button class="btn s r" data-act="use" data-id="${id}" data-tmdb="${x.id}" data-media="${x.media||'movie'}">Use this</button></div>`).join(''):'<div class="hint">No results. Try a shorter name.</div>';
}

async function openSettings(tab){
  if(tab)ST.tab=tab;
  S.st=await api('/api/state');
  const st=S.st,tabs=[['toggles','Toggles'],['speed','Speed check'],['folders','Folders'],['library','Remove movies'],['posters','Posters'],['removed','Removed ('+st.hidden.length+')'],['dupes','Duplicates ('+(st.dupes||0)+')'],['cleanup','Cleanup'],['backup','Backup'],['tmdb','TMDB key &amp; tools']];
  let body='';
  if(ST.tab==='toggles'){
    body=togglesBody(st);
  } else if(ST.tab==='speed'){
    body=speedBody();
  } else if(ST.tab==='folders'){
    body=`<div class="hint">Movies from all these folders show up together. Subfolders are included.</div>
    ${st.folders.map(f=>`<div class="li ${f.exists?'':'bad'}"><div class="n">${esc(f.path)}<small>${f.exists?f.count+' movies':'not found (drive unplugged?)'}</small></div>
     <button class="btn g s" data-act="rmfolder" data-path="${esc(f.path)}">Remove</button></div>`).join('')||'<div class="hint">No folders yet.</div>'}
    <div class="frow"><input class="in2" id="fpath" placeholder="Paste a path like D:\\Movies"><button class="btn s r" data-act="addfolder">Add</button>
    <button class="btn s" data-act="browse">Browse...</button></div>
    <div class="hint">"Remove" only takes the folder out of this app. Nothing is deleted from your PC.</div>`;
  } else if(ST.tab==='library'){
    body=`<div class="hint">Tick movies and click "Remove selected" to hide them from the library. Files stay on your PC, and you can bring them back in the "Removed" tab.</div>
    <div class="frow"><input class="in2" id="lf" placeholder="Filter..." value="${esc(ST.filter)}"><button class="btn s r" data-act="hidesel">Remove selected (<span id="selc">${ST.sel.size}</span>)</button></div>
    <div class="lst" id="liblist"></div>`;
  } else if(ST.tab==='posters'){
    body=`<div class="hint">Pick a movie, then upload your own image, paste a link, or choose another poster from TMDB. Your custom posters are saved in the "custom_posters" folder and downloads never overwrite them.</div>
    <div class="frow"><input class="in2" id="pf" placeholder="Filter..." value="${esc(ST.pf||'')}"></div><div class="lst" id="plist"></div>`;
  } else if(ST.tab==='removed'){
    body=`<div class="hint">These movies are hidden. Restoring brings them back.</div><div class="lst">${st.hidden.map(h=>`<div class="li"><div class="n">${esc(h.file)}<small>${esc(h.path)}</small></div>
     <button class="btn s" data-act="restore" data-id="${h.id}">Restore</button></div>`).join('')||'<div class="hint">Nothing removed.</div>'}</div>
     ${st.hidden.length?'<button class="btn g s" data-act="restoreall">Restore all</button>':''}`;
  } else if(ST.tab==='dupes'){
    body=`<div class="hint">The same movie found more than once on your PC. The best copy (resolution, HDR, size) is marked. Hide the copy you do not want.</div><div id="dupes"><div class="hint">Looking...</div></div>`;
  } else if(ST.tab==='cleanup'){
    body=`<div class="hint">Tools to spot messy or broken files. Nothing here renames or deletes your files.</div><div id="cleanup"><div class="hint">Looking...</div></div>`;
  } else if(ST.tab==='privacy'){
    body=privBody(st);
  } else if(ST.tab==='backup'){
    body=backupBody();
  } else {
    body=`<div class="hint">Free key from themoviedb.org &gt; Settings &gt; API. Paste the short "API Key" here.</div>
    <div class="frow"><input class="in2" id="kk" value="${esc(st.key)}" placeholder="TMDB API key"><button class="btn s r" data-act="savekey">Save key</button></div>
    ${st.last_error?`<div class="note">${esc(st.last_error)}</div>`:''}
    <div class="hint">mpv: ${st.mpv?'<b style="color:#46d369">found</b> - '+esc(st.mpv):'<b style="color:#f66">NOT FOUND</b> - movies cannot open until you pick mpv.exe below (install it from mpv.io if needed)'}<br>App version ${esc(st.ver)}</div>
    <div class="frow"><input class="in2" id="mpvp" value="${esc(st.mpv||'')}" placeholder="C:\\mpv\\mpv.exe"><button class="btn s" data-act="mpvbrowse">Browse...</button><button class="btn s r" data-act="mpvsave">Save</button></div>
    <div class="hint" style="margin-top:14px">All switches (looks, sounds, trailers, launch) now live in the <a class="pl" data-act="tab" data-tab="toggles">Toggles</a> tab.</div>
    <div class="hint">TMDB trending list: ${st.trend_ts?'updated '+new Date(st.trend_ts*1000).toLocaleString()+' ('+st.trend_n+' movies checked)':'not downloaded yet'}</div>
    <div class="acts"><button class="btn g s" data-act="rescan">Rescan folders</button><button class="btn g s" data-act="trendrefresh">Refresh trending</button>
    <button class="btn g s" data-act="retry">Retry movies with no match</button>
    <button class="btn g s" data-act="refresh">Re-download everything</button>
    <button class="btn g s" data-act="quit">Stop app</button></div>`;
  }
  showModal(`<button class="x" data-act="close">&#10005;</button><div class="setm"><h2>Settings</h2>
   ${(()=>{const G=[['Appearance','toggles','posters'],['Library','folders','library','removed','dupes','cleanup'],['Tools','speed','backup','tmdb']],
     cur=G.find(g=>g.indexOf(ST.tab)>0)||G[0],name=t=>(tabs.find(x=>x[0]===t)||[t,t])[1];
     return `<div class="tabs gtabs">${G.map(g=>`<div class="${g===cur?'on':''}" data-act="tab" data-tab="${g[1]}">${g[0]}</div>`).join('')}</div>
      <div class="tabs">${cur.slice(1).map(t=>`<div class="${t===ST.tab?'on':''}" data-act="tab" data-tab="${t}">${name(t)}</div>`).join('')}</div>`})()}${body}</div>`);
  if(ST.tab==='library')libList();
  if(ST.tab==='posters')pList();
  if(ST.tab==='dupes')loadDupes();
  if(ST.tab==='cleanup')loadCleanup();
}
function libList(){
  const f=ST.filter.toLowerCase();
  const l=[...S.movies].sort((a,b)=>a.file.localeCompare(b.file)).filter(m=>!f||(m.file+' '+m.title).toLowerCase().includes(f));
  $('#liblist').innerHTML=l.map(m=>`<label class="li"><input type="checkbox" data-sel="${m.id}" ${ST.sel.has(m.id)?'checked':''}>
   <div class="n">${esc(m.title)}${m.year?' ('+m.year+')':''}<small>${esc(m.file)}</small></div></label>`).join('')||'<div class="hint">No movies.</div>';
}

/* ---------- events ---------- */
document.addEventListener('click',async e=>{
  const t=e.target;
  if(t.id==='mb'){closeModal();return}
  const pm=t.closest('[data-pvmute]');if(pm){PV.muted=!PV.muted;const f=$('#pv iframe');
    if(f)f.contentWindow.postMessage(JSON.stringify({event:'command',func:PV.muted?'mute':'unMute',args:''}),'*');pm.innerHTML=PV.muted?'&#128263;':'&#128266;';return}
  const ml=t.closest('[data-ml]');if(ml){e.stopPropagation();const m=S.movies.find(x=>x.id===ml.dataset.ml);
    if(m){await api('/api/mylist',{id:m.id,value:!m.mylist});await loadMovies();toast(m.mylist?'Removed from My List':'Added to My List')}return}
  const trl=t.closest('[data-trailer]');if(trl){openDetails(trl.dataset.trailer,false,true);return}
  if(t.closest('#pv')&&!t.closest('button')){const pid=PV.id;pvHide();if(pid)openDetails(pid);return}
  const pl=t.closest('[data-play]');if(pl){e.stopPropagation();play(pl.dataset.play);if(!modalOpen)setTimeout(poll,600);return}
  const inf=t.closest('[data-info]');if(inf){openDetails(inf.dataset.info);return}
  const sc=t.closest('[data-sc]');if(sc){const s=sc.parentElement.querySelector('.scroller');s.scrollBy({left:parseInt(sc.dataset.sc)*s.clientWidth*.85});return}
  const hd=t.closest('[data-hero]');if(hd){heroGo(+hd.dataset.hero);return}
  const wt=t.closest('[data-w]');if(wt){e.stopPropagation();const m=S.movies.find(x=>x.id===wt.dataset.w);
    if(m){await api('/api/watched',{id:m.id,value:!m.watched});await loadMovies();toast(m.watched?'Marked as not watched':'Marked as watched')}return}
  if(t.closest('#sur')){openPicker();return}
  const a=t.closest('[data-act]');
  if(a){
    const d=a.dataset,act=d.act;
    if(act==='close')closeModal();
    else if(act==='open-folders')openSettings('folders');
    else if(act==='tab'){ST.tab=d.tab;openSettings()}
    else if(act==='watch'){const m=S.movies.find(x=>x.id===d.id);await api('/api/watched',{id:d.id,value:!m.watched});await loadMovies();openDetails(d.id)}
    else if(act==='trailer')startTrailer(d.id);
    else if(act==='untrailer')openDetails(d.id);
    else if(act==='mylist'){const m=S.movies.find(x=>x.id===d.id);await api('/api/mylist',{id:d.id,value:!m.mylist});await loadMovies();openDetails(d.id)}
    else if(act==='trendrefresh'){await api('/api/trending/refresh',{});toast('Updating the trending list...');setTimeout(()=>openSettings(),2500)}
    else if(act==='fix')openMatch(d.id);
    else if(act==='pe')openPE(d.id,d.from||'settings');
    else if(act==='peurl')peSend('/api/poster/url',{url:$('#purl').value});
    else if(act==='petmdb')peTmdb();
    else if(act==='pepick')peSend('/api/poster/pick',{path:d.path});
    else if(act==='pereset')peSend('/api/poster/reset',{});
    else if(act==='peback')peBack();
    else if(act==='prreset'){await api('/api/poster/reset',{id:d.id});await loadMovies();openSettings('posters');toast('Back to the default poster')}
    else if(act==='msearch')doSearch(d.id);
    else if(act==='use'){a.disabled=true;a.textContent='Saving...';const r=await api('/api/match',{id:d.id,tmdb_id:d.tmdb,media:d.media});
      if(r.error){toast(r.error);a.disabled=false;a.textContent='Use this'}else{await loadMovies();openDetails(d.id);toast('Updated')}}
    else if(act==='hide1'){await api('/api/hide',{ids:[d.id]});closeModal();await loadMovies();toast('Removed from library (file not deleted)')}
    else if(act==='browse'){const r=await api('/api/folder/browse',{});if(r.path){const x=await api('/api/folder/add',{path:r.path});if(x.error)toast(x.error);await loadMovies();openSettings()}}
    else if(act==='addfolder'){const x=await api('/api/folder/add',{path:$('#fpath').value});if(x.error)toast(x.error);else{await loadMovies();openSettings()}}
    else if(act==='rmfolder'){await api('/api/folder/remove',{path:d.path});await loadMovies();openSettings()}
    else if(act==='hidesel'){if(!ST.sel.size)return;await api('/api/hide',{ids:[...ST.sel]});toast(ST.sel.size+' removed');ST.sel.clear();await loadMovies();openSettings()}
    else if(act==='restore'){await api('/api/restore',{ids:[d.id]});await loadMovies();openSettings()}
    else if(act==='restoreall'){await api('/api/restore',{ids:S.st.hidden.map(h=>h.id)});await loadMovies();openSettings()}
    else if(act==='mpvbrowse'){const r=await api('/api/mpv/browse',{});if(r.path)$('#mpvp').value=r.path}
    else if(act==='mpvsave'){const r=await api('/api/mpv/set',{path:$('#mpvp').value});if(r.error)toast(r.error);else{toast(r.mpv?'mpv saved':'mpv not found');openSettings()}}
    else if(act==='savekey'){await api('/api/key',{key:$('#kk').value});toast('Key saved. Downloading details...');openSettings()}
    else if(act==='rescan'){await api('/api/rescan',{});await loadMovies();toast('Rescanned')}
    else if(act==='retry'){await api('/api/retry',{});toast('Retrying...')}
    else if(act==='refresh'){if(confirm('Delete the downloaded posters/details and fetch everything again?')){await api('/api/refresh',{});toast('Starting over...')}}
    else if(act==='quit'){if(confirm('Stop the app? You must start it again with the .bat file.')){api('/api/shutdown',{});document.body.innerHTML='<div class="empty"><h2>App stopped</h2><p>You can close this tab.</p></div>'}}
    return;
  }
  const c=t.closest('.card');if(c&&!modalOpen)openDetails(c.dataset.id);
});
document.addEventListener('change',e=>{
  const t=e.target;
  if(t.id==='fgenre'){S.genre=t.value;render()}
  else if(t.id==='fsort'){S.sort=t.value;render()}
  else if(t.id==='fstate'){S.state=t.value;render()}
  else if(t.id==='fdec'){S.dec=t.value;render()}
  else if(t.id==='frt'){S.rt=t.value;render()}
  else if(t.id==='fq'){S.qual=t.value;render()}
  else if(t.id==='dyear'){S.dy=t.value;render()}
  else if(t.id==='ryear'){S.ry=t.value;render()}
  else if(t.dataset&&t.dataset.sel){t.checked?ST.sel.add(t.dataset.sel):ST.sel.delete(t.dataset.sel);const c=$('#selc');if(c)c.textContent=ST.sel.size}
});
document.addEventListener('input',e=>{if(e.target.id==='lf'){ST.filter=e.target.value;libList()}});
document.addEventListener('keydown',e=>{
  if(e.key==='Escape'&&modalOpen)closeModal();
  else if(e.key==='/'&&!['INPUT','TEXTAREA','SELECT'].includes(document.activeElement.tagName)){e.preventDefault();$('#q').focus()}
  else if(e.key==='Enter'&&document.activeElement.id==='mq'){const b=document.querySelector('[data-act=msearch]');if(b)b.click()}
});
$('#q').addEventListener('input',e=>{S.q=e.target.value;render()});
document.querySelectorAll('.tab').forEach(t=>t.addEventListener('click',()=>{
  S.view=t.dataset.view;S.q='';S.person='';S.anim=true;$('#q').value='';
  document.querySelectorAll('.tab').forEach(x=>x.classList.toggle('on',x===t));render();window.scrollTo(0,0)}));
$('#logo').addEventListener('click',()=>document.querySelector('.tab[data-view=home]').click());
$('#gear').addEventListener('click',()=>openSettings('toggles'));
window.addEventListener('scroll',()=>$('#nav').classList.toggle('solid',window.scrollY>40));
/* ---------- v5: animations + interactive extras ---------- */
let io=null,heroT=null;
function afterRender(){
  if(S.anim){
    io=io||new IntersectionObserver(es=>es.forEach(e=>{if(e.isIntersecting){const x=e.target;io.unobserve(x);x.classList.add('vis');
      setTimeout(()=>{x.classList.remove('rv','vis');x.style.transitionDelay=''},1300)}}),{threshold:.06});
    document.querySelectorAll('.row,.bar,.grid .card').forEach((x,i)=>{x.classList.add('rv');x.style.transitionDelay=(i%10)*45+'ms';io.observe(x)});
    S.anim=false;
  }
  clearInterval(heroT);
  if(document.querySelectorAll('.slide').length>1)heroT=setInterval(()=>{if(!modalOpen&&!document.hidden&&!(HT.playing&&!HT.paused)&&!TVM.on)heroGo(S.hi+1)},9000);
}
const _render=render;render=function(){_render();afterRender()};
function heroGo(i){
  const sl=document.querySelectorAll('.slide');if(!sl.length)return;
  S.hi=(i+sl.length)%sl.length;
  sl.forEach((s,k)=>s.classList.toggle('on',k===S.hi));
  document.querySelectorAll('.dot').forEach((d,k)=>{d.classList.remove('on');if(k===S.hi){void d.offsetWidth;d.classList.add('on')}});
  clearInterval(heroT);heroT=setInterval(()=>{if(!modalOpen&&!document.hidden&&!(HT.playing&&!HT.paused)&&!TVM.on)heroGo(S.hi+1)},9000);
}
function surprise(){
  const pool=S.movies.filter(m=>!m.watched),l=pool.length?pool:S.movies;if(!l.length)return;
  const pick=l[Math.floor(Math.random()*l.length)],cards=[...document.querySelectorAll('.card')];let n=0;
  const t=setInterval(()=>{cards.forEach(c=>c.classList.remove('flash'));
    if(cards.length)cards[Math.floor(Math.random()*cards.length)].classList.add('flash');
    if(++n>14){clearInterval(t);cards.forEach(c=>c.classList.remove('flash'));openDetails(pick.id)}},90);
}
document.addEventListener('mousemove',e=>{
  const p=e.target.closest&&e.target.closest('.poster');if(!p)return;
  const r=p.getBoundingClientRect(),x=(e.clientX-r.left)/r.width,y=(e.clientY-r.top)/r.height;
  p.style.setProperty('--mx',x*100+'%');p.style.setProperty('--my',y*100+'%');
  p.style.transform='perspective(700px) rotateY('+((x-.5)*10)+'deg) rotateX('+((.5-y)*10)+'deg)';
});
document.addEventListener('mouseout',e=>{const p=e.target.closest&&e.target.closest('.poster');if(p&&!p.contains(e.relatedTarget))p.style.transform=''});
document.addEventListener('keydown',e=>{
  if(modalOpen||['INPUT','TEXTAREA','SELECT'].includes(document.activeElement.tagName))return;
  if(e.key==='ArrowRight')heroGo(S.hi+1);else if(e.key==='ArrowLeft')heroGo(S.hi-1);
});
if(sessionStorage.getItem('ml5'))$('#splash').remove();else{sessionStorage.setItem('ml5','1');setTimeout(()=>{const s=$('#splash');if(s)s.remove()},2400)}
/* ---------- v5.1: poster customizer ---------- */
let PE={id:'',from:'settings'};
function pList(){
  const f=(ST.pf||'').toLowerCase();
  const l=[...S.movies].sort((a,b)=>a.title.localeCompare(b.title)).filter(m=>!f||(m.title+' '+m.file).toLowerCase().includes(f));
  $('#plist').innerHTML=l.map(m=>`<div class="li"><img class="pth" loading="lazy" src="/img/p/${m.id}?v=${m.v}" onerror="this.style.visibility='hidden'">
   <div class="n">${esc(m.title)}${m.year?' ('+m.year+')':''}<small>${m.custom?'Custom poster':esc(m.file)}</small></div>
   ${m.custom?`<button class="btn g s" data-act="prreset" data-id="${m.id}">Reset</button>`:''}<button class="btn s r" data-act="pe" data-id="${m.id}" data-from="settings">Change</button></div>`).join('')||'<div class="hint">No movies.</div>';
}
function openPE(id,from){
  PE={id,from};const m=S.movies.find(x=>x.id===id);if(!m)return;
  showModal(`<button class="x" data-act="close">&#10005;</button><div class="setm"><h2>Change poster</h2><div class="pe">
   <div class="pecur"><img src="/img/p/${m.id}?v=${m.v}" alt="" onerror="this.style.visibility='hidden'"><div class="hint">${esc(m.title)}${m.custom?' (custom poster)':''}</div></div>
   <div class="pecol">
    <div class="hint"><b>1. From your PC</b></div>
    <label class="drop" id="pdrop"><input type="file" id="pfile" accept="image/*" hidden>Click to choose an image, or drop one here</label>
    <div class="hint"><b>2. From a web link</b></div>
    <div class="frow" style="margin:0"><input class="in2" id="purl" placeholder="https://example.com/poster.jpg"><button class="btn s r" data-act="peurl">Use link</button></div>
    <div class="hint"><b>3. Other posters from TMDB</b></div>
    <button class="btn g s" data-act="petmdb">Show TMDB posters</button><div class="pgrid" id="pgrid"></div>
    <div class="acts" style="margin-top:18px">${m.custom?'<button class="btn g s" data-act="pereset">Back to default poster</button>':''}<button class="btn g s" data-act="peback">Back</button></div>
   </div></div></div>`);
}
async function peSend(url,extra){
  const r=await api(url,Object.assign({id:PE.id},extra));
  if(r.error){toast(r.error);return}
  await loadMovies();toast('Poster updated');openPE(PE.id,PE.from);
}
async function peTmdb(){
  const g=$('#pgrid');g.innerHTML='<div class="hint">Loading...</div>';
  const r=await api('/api/poster/options',{id:PE.id});
  if(r.error){g.innerHTML='<div class="note">'+esc(r.error)+'</div>';return}
  g.innerHTML=r.posters.length?r.posters.map(p=>`<img class="pp" src="https://image.tmdb.org/t/p/w185${esc(p.path)}" data-act="pepick" data-path="${esc(p.path)}" title="Use this poster" loading="lazy">`).join(''):'<div class="hint">TMDB has no other posters for this movie.</div>';
}
function peBack(){if(PE.from==='details')openDetails(PE.id);else openSettings('posters')}
function peFile(file){
  if(!file||!file.type.startsWith('image/')){toast('Choose an image file');return}
  const img=new Image(),url=URL.createObjectURL(file);
  img.onload=()=>{
    const sc=Math.min(1,1200/img.naturalHeight),c=document.createElement('canvas');
    c.width=Math.round(img.naturalWidth*sc);c.height=Math.round(img.naturalHeight*sc);
    const x=c.getContext('2d');x.fillStyle='#000';x.fillRect(0,0,c.width,c.height);x.drawImage(img,0,0,c.width,c.height);
    URL.revokeObjectURL(url);peSend('/api/poster/upload',{data:c.toDataURL('image/jpeg',.92)});
  };
  img.onerror=()=>toast('Could not read that image');
  img.src=url;
}
document.addEventListener('change',e=>{if(e.target.id==='pfile')peFile(e.target.files[0])});
document.addEventListener('input',e=>{if(e.target.id==='pf'){ST.pf=e.target.value;pList()}});
document.addEventListener('dragover',e=>{if(e.target.closest&&e.target.closest('#pdrop')){e.preventDefault();$('#pdrop').classList.add('over')}});
document.addEventListener('dragleave',()=>{const d=$('#pdrop');if(d)d.classList.remove('over')});
document.addEventListener('drop',e=>{if(e.target.closest&&e.target.closest('#pdrop')){e.preventDefault();peFile(e.dataTransfer.files[0])}});
document.addEventListener('keydown',e=>{if(e.key==='Enter'&&document.activeElement.id==='purl')peSend('/api/poster/url',{url:$('#purl').value})});
/* ---------- v5.2: trending, trailers, hover previews, more like this ---------- */
const _cw=localStorage.getItem('ml_cw');if(_cw)document.documentElement.style.setProperty('--cw',_cw+'px');
document.addEventListener('change',e=>{if(e.target.id==='pvset'){localStorage.setItem('ml_pv',e.target.checked?'1':'0');pvHide()}});
document.addEventListener('input',e=>{if(e.target.id==='cwset'){document.documentElement.style.setProperty('--cw',e.target.value+'px');localStorage.setItem('ml_cw',e.target.value)}});
function trendView(list){
  const t=list.filter(m=>m.trend>0).sort((a,b)=>a.trend-b.trend);
  const pop=list.filter(m=>m.popularity>0).sort((a,b)=>b.popularity-a.popularity).slice(0,30);
  let h=`<div class="bar"><h2>Trending this week on TMDB</h2><span style="color:#888;font-size:14px">${t.length} of your movies</span></div>`;
  if(t.length)h+=`<div class="grid">${t.map(m=>card(m)).join('')}</div>`;
  else h+=`<div class="note" style="margin:24px 4% 10px">${S.st.trend_n?'None of your movies are in TMDB\'s trending list this week ('+S.st.trend_n+' trending movies checked).':'The trending list has not been downloaded yet. It needs a TMDB key and an internet connection.'}</div>`;
  if(pop.length)h+=`<div class="bar" style="padding-top:${t.length?10:30}px"><h2 style="font-size:21px">Most popular on TMDB</h2></div><div class="grid">${pop.map(m=>card(m)).join('')}</div>`;
  return h;
}
function ytUrl(k,mute,loop,ctl){return 'https://www.youtube-nocookie.com/embed/'+k+'?autoplay=1&rel=0&modestbranding=1&playsinline=1&enablejsapi=1&iv_load_policy=3'+(mute?'&mute=1':'')+(loop?'&loop=1&playlist='+k:'')+(ctl?'':'&controls=0&disablekb=1')+'&origin='+encodeURIComponent(location.origin)}
function ytFrame(k,mute,loop,ctl){return `<iframe src="${ytUrl(k,mute,loop,ctl)}" allow="autoplay; encrypted-media; picture-in-picture; fullscreen" allowfullscreen referrerpolicy="strict-origin-when-cross-origin" frameborder="0"></iframe>`}
function startTrailer(id){
  const m=S.movies.find(x=>x.id===id),h=document.querySelector('.mhead');if(!m||!m.trailer||!h)return;
  h.classList.add('playing');
  h.innerHTML=`<div class="tv">${ytFrame(m.trailer,false,false,true)}<div class="tvb"><button class="btn g s" data-act="untrailer" data-id="${id}">&#10005; Close trailer</button>
   <a class="btn g s" target="_blank" rel="noopener" href="https://www.youtube.com/watch?v=${esc(m.trailer)}">Open on YouTube</a></div></div>`;
  h.scrollIntoView({block:'nearest'});
}
function similar(m){
  return S.movies.filter(x=>x.id!==m.id).map(x=>{let s=0;
    x.genres.forEach(g=>{if(m.genres.includes(g))s+=2});
    if(m.director&&x.director&&x.director.split(', ').some(d=>m.director.includes(d)))s+=4;
    x.cast.forEach(c=>{if(m.cast.includes(c))s+=3});
    if(m.year&&x.year&&Math.abs(m.year-x.year)<=5)s+=1;
    return [s,x]}).filter(a=>a[0]>=3).sort((a,b)=>b[0]-a[0]).slice(0,12).map(a=>a[1]);
}
function mini(m){return `<div class="mini" data-info="${m.id}"><div class="mp"><div class="fb" style="--h:${hue(m.title)}">${esc(m.title)}</div>${m.poster?`<img loading="lazy" src="/img/p/${m.id}?v=${m.v}" onerror="this.remove()">`:''}</div><span>${esc(m.title)}</span></div>`}
function moreHtml(m){const l=similar(m);return l.length?`<div class="more"><h3>More like this</h3><div class="minis">${l.map(mini).join('')}</div></div>`:''}
/* hover preview (like a streaming site) */
let PV={t:null,off:null,vt:null,id:null,muted:true};
function pvOn(){return matchMedia('(hover:hover)').matches&&localStorage.getItem('ml_pv')!=='0'}
function pvHide(){clearTimeout(PV.t);clearTimeout(PV.off);clearTimeout(PV.vt);PV.id=null;const p=document.getElementById('pv');if(p)p.remove()}
function pvShow(c){
  const m=S.movies.find(x=>x.id===c.dataset.id);if(!m||modalOpen||!document.body.contains(c))return;
  const r=c.querySelector('.poster').getBoundingClientRect();
  const W=Math.max(300,Math.min(360,r.width*1.7)),H=W*.5625+150;
  let L=r.left+r.width/2-W/2;L=Math.max(10,Math.min(innerWidth-W-10,L));
  let T=r.top+r.height/2-H/2;T=Math.max(76,Math.min(innerHeight-H-10,T));
  PV.id=m.id;PV.muted=true;
  const old=document.getElementById('pv');if(old)old.remove();
  const el=document.createElement('div');el.id='pv';el.style.cssText='left:'+L+'px;top:'+T+'px;width:'+W+'px';
  el.innerHTML=`<div class="pvv"><div class="fb" style="--h:${hue(m.title)}">${esc(m.title)}</div>${m.backdrop?`<img src="/img/b/${m.id}?v=${m.v}">`:''}
   ${m.trailer?'<button class="rb pvm" data-pvmute title="Sound on/off">&#128263;</button>':''}</div>
   <div class="pvi"><div class="oa"><button class="rb play" data-play="${m.id}" title="Play in mpv">&#9654;</button>
   <button class="rb${m.mylist?' on':''}" data-ml="${m.id}" title="My List">${m.mylist?'&#9829;':'+'}</button>
   <button class="rb${m.watched?' on':''}" data-w="${m.id}" title="Mark watched">&#10003;</button>
   <button class="rb" data-info="${m.id}" title="More info">i</button></div>
   <div class="ot">${esc(m.title)}</div>
   <div class="om">${m.rating?'<b style="color:#ffd166">&#9733; '+m.rating.toFixed(1)+'</b> &nbsp;':''}${[m.year,rt(m)].filter(Boolean).join(' &bull; ')}${m.trend?' &nbsp;&#128293; #'+m.trend:''}</div>
   ${m.genres.length?`<div class="pvg">${esc(m.genres.slice(0,3).join('  \u2022  '))}</div>`:''}</div>`;
  document.body.appendChild(el);
  if(m.trailer)PV.vt=setTimeout(()=>{const v=document.querySelector('#pv .pvv');if(v&&PV.id===m.id)v.insertAdjacentHTML('beforeend',ytFrame(m.trailer,true,true,false))},700);
}
document.addEventListener('mouseover',e=>{
  if(!pvOn()||modalOpen)return;
  const tg=e.target.closest?e.target:null;if(!tg)return;
  if(tg.closest('#pv')){clearTimeout(PV.off);return}
  const c=tg.closest('.card');
  if(c){clearTimeout(PV.off);if(PV.id!==c.dataset.id){clearTimeout(PV.t);PV.t=setTimeout(()=>pvShow(c),650)}}
  else{clearTimeout(PV.t);if(document.getElementById('pv')){clearTimeout(PV.off);PV.off=setTimeout(pvHide,300)}}
});
window.addEventListener('scroll',()=>{if(document.getElementById('pv'))pvHide()},{passive:true});
document.addEventListener('keydown',e=>{if(e.key==='Escape')pvHide()});
/* ---------- v6: file info, duplicates, picker, PIN lock, series, stats, ratings/notes, backup ---------- */
S.person='';
function fmtSize(b){if(!b)return '';return b>=1073741824?(b/1073741824).toFixed(b>=10737418240?0:1)+' GB':Math.max(1,Math.round(b/1048576))+' MB'}
function qbHtml(m){
  const c=[];
  if(m.res)c.push(`<i class="${m.res==='4K'?'k4':''}">${esc(m.res)}</i>`);
  if(m.hdr)c.push(m.hdr==='Dolby Vision'?'<i class="dv">DV</i>':'<i class="hd">HDR</i>');
  return c.length?`<span class="qb">${c.join('')}</span>`:'';
}
function qrHtml(m){
  const c=[];
  if(m.audio&&m.audio.length)c.push(`<i title="Audio: ${esc(m.audio.join(', '))}">${esc(m.audio.slice(0,2).join(' '))}</i>`);
  if(m.subs&&m.subs.length)c.push(`<i title="Subtitles: ${esc(m.subs.join(', '))}">CC ${esc(m.subs.slice(0,2).join(' '))}</i>`);
  if(m.resume_on)c.push(`<i style="color:#7fe3ff">&#9208; ${esc(m.resume_at||'later')}${m.resume_pct?' ('+m.resume_pct+'%)':''}</i>`);
  if(m.my_rating)c.push(`<i style="color:#ffd166">&#9733; ${m.my_rating}</i>`);
  if(m.dup>1)c.push(`<i style="color:#ff9a5c">${m.dup} copies</i>`);
  return c.length?`<div class="qr">${c.join('')}</div>`:'';
}
function fileInfo(m){
  const q=[m.res,m.hdr,m.codec,m.src].filter(Boolean).map(esc).join(' &bull; ');
  return `<div style="margin-top:10px"><b>Quality:</b> <span>${q||'not shown in the file name'}</span></div>
   <div><b>Audio:</b> <span>${m.audio&&m.audio.length?esc(m.audio.join(', ')):'not shown in the file name'}</span></div>
   <div><b>Subtitles:</b> <span>${m.subs&&m.subs.length?esc(m.subs.join(', ')):'none found next to the file'}</span></div>
   <div><b>File size:</b> <span>${fmtSize(m.size)||'-'}</span></div>`;
}
function personLink(n){return `<a class="pl" data-person="${esc(n)}">${esc(n)}</a>`}
/* ================= v7: Letterboxd features ================= */
const MN=['JAN','FEB','MAR','APR','MAY','JUN','JUL','AUG','SEP','OCT','NOV','DEC'];
const MFULL=['JANUARY','FEBRUARY','MARCH','APRIL','MAY','JUNE','JULY','AUGUST','SEPTEMBER','OCTOBER','NOVEMBER','DECEMBER'];
const stars=n=>'\u2605'.repeat(n||0);
function td(){const d=new Date();return d.getFullYear()+'-'+String(d.getMonth()+1).padStart(2,'0')+'-'+String(d.getDate()).padStart(2,'0')}
const shuf=a=>[...a].sort(()=>Math.random()-.5);
const thumb=m=>m.poster?`<img loading="lazy" src="/img/p/${m.id}?v=${m.v}" data-info="${m.id}" onerror="this.outerHTML='<div class=dph></div>'">`:'<div class="dph"></div>';

/* ----- smart filters ----- */
function curF(){return {state:S.state||'',genre:S.genre||'',dec:S.dec||'',rt:S.rt||'',q:S.qual||''}}
function smartPass(m,f){
  if(f.genre&&!m.genres.includes(f.genre))return false;
  if(f.dec&&!(m.year&&Math.floor(m.year/10)*10===+f.dec))return false;
  if(f.rt){const r=m.runtime||0;if(!r)return false;
    if(f.rt==='s'&&r>=90)return false;if(f.rt==='m'&&(r<90||r>120))return false;if(f.rt==='l'&&(r<=120||r>150))return false;if(f.rt==='x'&&r<=150)return false}
  if(f.q&&(m.res||'Unknown')!==f.q)return false;
  const s=f.state;
  if(s&&!(s==='list'?m.mylist:s==='unw'?!m.watched:s==='seen'?m.watched:s==='new'?m.new:s==='dup'?m.dup>1:s==='resume'?m.resume_on:m.trend>0))return false;
  return true;
}
function smartSelects(){
  const decs=[...new Set(S.movies.filter(m=>m.year).map(m=>Math.floor(m.year/10)*10))].sort((a,b)=>b-a);
  const qs=[...new Set(S.movies.map(m=>m.res||'Unknown'))].sort();
  const o=(v,t,cur)=>`<option value="${v}" ${String(v)===String(cur)?'selected':''}>${t}</option>`;
  return `<select id="fdec">${o('','All decades',S.dec)}${decs.map(d=>o(d,d+'s',S.dec)).join('')}</select>
  <select id="frt">${o('','Any runtime',S.rt)}${o('s','Under 90 min',S.rt)}${o('m','90 - 120 min',S.rt)}${o('l','120 - 150 min',S.rt)}${o('x','Over 150 min',S.rt)}</select>
  <select id="fq">${o('','Any quality',S.qual)}${qs.map(q=>o(q,q,S.qual)).join('')}</select>
  <button class="btn ${document.body.classList.contains('case9')?'r':'g'} s" data-x="casetog" title="Posters swing open sideways on hover">&#8635; Sideways tilt: ${document.body.classList.contains('case9')?'On':'Off'}</button>`;
}
function anyF(f){return !!(f.state||f.genre||f.dec||f.rt||f.q)}
function saveBtn(){return anyF(curF())?'<button class="btn r s" data-act="smartsave">Save as smart collection</button><button class="btn g s" data-act="smartreset">Reset</button>':''}
function describeF(f){
  const w=[];
  if(f.rt)w.push({s:'Short',m:'Medium-length',l:'Long',x:'Epic'}[f.rt]);
  if(f.dec)w.push(String(f.dec).slice(2)+'s');
  if(f.genre)w.push(f.genre);
  if(f.q)w.push(f.q);
  let n=(w.join(' ')||'Films')+(w.length?' films':'');
  if(f.state==='unw')n+=" I haven't seen";else if(f.state==='seen')n+=" I've watched";else if(f.state==='list')n+=' on my watchlist';
  return n.replace(/ films films/,' films');
}
function smartHtml(list){
  const sm=(S.st&&S.st.smart)||[];
  let h=`<div class="bar" style="padding-top:34px"><h2>Smart collections</h2><span style="color:#9ab;font-size:13px">update themselves as your library changes. Build one in Films, then save it.</span></div>`;
  if(!sm.length)return h+'<div class="note" style="margin:20px 4%">None yet. Open Films, combine decade, runtime, quality, genre and watched state, then click "Save as smart collection".</div>';
  return h+'<div style="margin-top:16px">'+sm.map(s=>{
    const l=list.filter(m=>smartPass(m,s.f)).sort((a,b)=>a.title.localeCompare(b.title));
    const ex=`<button class="btn g s" data-act="smartopen" data-name="${esc(s.name)}" style="margin:0">Open in Films</button><button class="btn g s" data-act="smartdel" data-name="${esc(s.name)}" style="margin:0">Delete</button>`;
    return rowHtml(s.name,l,false,ex);
  }).join('')+'</div>';
}
{const _cv=collsView;collsView=function(list){return _cv(list)+smartHtml(list)}}

/* ----- diary ----- */
function diaryEntries(list){const o=[];list.forEach(m=>(m.diary||[]).forEach((e,i)=>o.push({m,d:e.d,rw:e.rw,i,lb:e.lb,est:e.est})));return o.sort((a,b)=>b.d.localeCompare(a.d)||a.m.title.localeCompare(b.m.title))}
function diaryBox(m){
  const es=m.diary||[];
  return `<div class="mrow" style="align-items:flex-start"><b>Diary</b><div style="flex:1;min-width:220px">
   ${es.map((e,i)=>`<div class="dl"><span>${esc(e.d)}${e.rw?' &middot; <i>&#8635; rewatch</i>':''}${e.rv?`<div class="lgrev">${e.sp?'<i>Spoilers</i> ':''}${esc(e.rv)}</div>`:''}${e.tg&&e.tg.length?`<div class="lgtags">${e.tg.map(t=>'#'+esc(t)).join(' ')}</div>`:''}</span><a class="pl" data-act="ddel" data-id="${m.id}" data-i="${i}">remove</a></div>`).join('')||'<div class="hint" style="margin:0 0 6px">Not logged yet.</div>'}
   <div style="display:flex;gap:8px;flex-wrap:wrap;align-items:center"><input class="in2" type="date" id="dd" value="${td()}"><label class="hint" style="margin:0;display:flex;gap:5px;align-items:center"><input type="checkbox" id="drw" ${es.length?'checked':''}> Rewatch</label><button class="btn g s" data-act="dlog" data-id="${m.id}">Log watch</button></div></div></div>`;
}
function diaryView(list){
  const E=diaryEntries(list),yrs=[...new Set(E.map(e=>e.d.slice(0,4)))].sort().reverse();
  const y=yrs.includes(S.dy)?S.dy:'',F=y?E.filter(e=>e.d.startsWith(y)):E;
  const undated=list.filter(m=>m.watched&&!(m.diary||[]).length).length;
  let h=`<div class="bar"><h2>Diary</h2>${yrs.length?`<select id="dyear"><option value="">All years</option>${yrs.map(v=>`<option ${v===y?'selected':''}>${v}</option>`).join('')}</select>`:''}
   <button class="btn r s" data-act="logopen">+ Log a film</button><a class="btn g s" href="/api/export/letterboxd" download="letterboxd-import.csv">Export to Letterboxd</a><span style="color:#9ab;font-size:13px">${F.length} entries</span></div><div class="diary">`;
  if(!F.length)return h+`<div class="note" style="margin-top:24px">Your diary is empty. Click "+ Log a film", or open any film and log the day you watched it. Marking a film as watched also adds today to your diary.</div></div>`;
  h+=`<table class="dtab"><tr><th></th><th></th><th>Film</th><th>Released</th><th>Rating</th><th>Rewatch</th><th></th></tr>`;
  let cur='';
  F.forEach(e=>{
    const k=e.d.slice(0,7);
    if(k!==cur){cur=k;h+=`<tr class="dmh"><td colspan="7">${MFULL[+k.slice(5,7)-1]} ${k.slice(0,4)}</td></tr>`}
    h+=`<tr><td class="dday">${+e.d.slice(8,10)}</td><td>${thumb(e.m)}</td><td><span class="dti" data-info="${e.m.id}">${esc(e.m.title)}</span>${(e.lb||e.m.offk)?`<span class="lbt9" title="${e.est?'The day you logged it on Letterboxd':'From your Letterboxd diary'}">LB${e.est?'~':''}</span>`:''}</td><td>${e.m.year||''}</td><td class="dgr">${hs(e.m.my_rating)}</td><td class="drw">${e.rw?'&#8635;':''}</td><td><span class="ddel" data-act="ddel" data-id="${e.m.id}" data-i="${e.i}">remove</span></td></tr>`;
  });
  h+='</table>';
  if(undated)h+=`<div class="hint" style="margin-top:14px">${undated} watched film${undated===1?'':'s'} ${undated===1?'has':'have'} no diary date yet. Open one and use "Log watch" to add when you saw it.</div>`;
  return h+'</div>';
}
function openLog(){
  showModal(`<button class="x" data-act="close">&#10005;</button><div class="setm"><h2>Log a film</h2>
   <div class="frow"><input class="in2" id="lgq" placeholder="Search your library..." autocomplete="off"><input class="in2" type="date" id="lgd" value="${td()}" style="flex:0 0 auto;min-width:0"></div>
   <label class="hint" style="display:flex;gap:6px;align-items:center"><input type="checkbox" id="lgr"> This is a rewatch (also set automatically if the film is already in your diary)</label>
   <div class="lst" id="lgres"></div></div>`);
  $('#lgq').focus();
}
document.addEventListener('input',e=>{
  if(e.target.id!=='lgq')return;
  const q=e.target.value.trim().toLowerCase(),box=$('#lgres');if(!box)return;
  if(!q){box.innerHTML='';return}
  const r=S.movies.filter(m=>m.title.toLowerCase().includes(q)).sort((a,b)=>a.title.localeCompare(b.title)).slice(0,8);
  box.innerHTML=r.map(m=>`<div class="li">${m.poster?`<img class="pth" src="/img/p/${m.id}?v=${m.v}">`:'<div class="pth"></div>'}<div class="n">${esc(m.title)}${m.year?' ('+m.year+')':''}<small>${(m.diary||[]).length?'logged '+m.diary.length+'x':'not logged yet'}</small></div><button class="btn r s" data-act="lgdo" data-id="${m.id}">Log</button></div>`).join('')||'<div class="hint">No match.</div>';
});

/* ----- yearly recap ----- */
function recapView(list){
  const E=diaryEntries(list),yrs=[...new Set(E.map(e=>e.d.slice(0,4)))].sort().reverse();
  let h=`<div class="rtop bar" style="margin-bottom:0"><h2>Year in Film</h2>${yrs.length?`<select id="ryear">${yrs.map(v=>`<option ${v===(S.ry||yrs[0])?'selected':''}>${v}</option>`).join('')}</select>`:''}<a class="btn g s" href="/api/export/letterboxd" download="letterboxd-import.csv">Export to Letterboxd</a></div>`;
  h=h.replace('class="rtop bar"','class="bar"');
  if(!yrs.length)return h+`<div class="note" style="margin:24px 4%">Nothing to recap yet. Log the films you watch in the Diary and your yearly recap builds itself.</div>`;
  const y=yrs.includes(S.ry)?S.ry:yrs[0],F=E.filter(e=>e.d.startsWith(y));
  const mins=F.reduce((a,e)=>a+(e.m.runtime||0),0),ids=new Set(F.map(e=>e.m.id)),rew=F.filter(e=>e.rw).length;
  const mo=Array(12).fill(0);F.forEach(e=>mo[+e.d.slice(5,7)-1]++);
  const mx=Math.max(1,...mo),pk=mo.indexOf(Math.max(...mo));
  const gc={};F.forEach(e=>e.m.genres.forEach(g=>gc[g]=(gc[g]||0)+1));
  const gs=Object.entries(gc).sort((a,b)=>b[1]-a[1]);
  const withRt=F.filter(e=>e.m.runtime>0),lf=[...withRt].sort((a,b)=>b.m.runtime-a.m.runtime)[0],sf=[...withRt].sort((a,b)=>a.m.runtime-b.m.runtime)[0];
  const rated=[...ids].map(id=>list.find(m=>m.id===id)).filter(m=>m&&m.my_rating),avg=rated.length?rated.reduce((a,m)=>a+m.my_rating,0)/rated.length:0;
  const dc={};F.forEach(e=>e.m.director&&e.m.director.split(', ').forEach(d=>dc[d]=(dc[d]||0)+1));
  const dr=Object.entries(dc).sort((a,b)=>b[1]-a[1])[0];
  const box=(b,s,x)=>`<div class="rbox"><b>${b}</b><span>${s}</span>${x?`<em>${x}</em>`:''}</div>`;
  h+=`<div class="rc"><div class="rbig">
   ${box(F.length,'films logged in '+y)}${box((mins/60).toFixed(mins>=6000?0:1),'hours watched',Math.round(mins/1440*10)/10+' days')}
   ${box(gs.length?esc(gs[0][0]):'-','favorite genre',gs.length?gs[0][1]+' watches':'')}${box(rew,'rewatches')}
   ${box(mx>0&&F.length?MN[pk]:'-','busiest month',mo[pk]+' films')}${box(rated.length?'\u2605 '+avg.toFixed(1):'-','average rating',rated.length+' rated')}
   ${dr&&dr[1]>1?box(esc(dr[0]),'most watched director',dr[1]+' films'):''}</div>
   <div class="rsec">Films per month</div><div class="mbars">${mo.map((c,i)=>`<div class="mb"><b>${c||''}</b><i class="${i===pk&&c?'pk':''}" style="height:calc((100% - 36px) * ${c/mx})"></i><span>${MN[i]}</span></div>`).join('')}</div>
   ${lf?`<div class="rsec">Longest film</div><div class="rlong" data-info="${lf.m.id}">${lf.m.poster?`<img src="/img/p/${lf.m.id}?v=${lf.m.v}">`:''}<div><div style="font-size:20px;color:#fff">${esc(lf.m.title)}</div><div style="color:#9ab">${lf.m.year||''} &bull; ${rt(lf.m)} &bull; logged ${esc(lf.d)}</div>${sf&&sf.m.id!==lf.m.id?`<div style="color:#678;margin-top:8px;font-size:13px">Shortest: ${esc(sf.m.title)} (${rt(sf.m)})</div>`:''}</div></div>`:''}
   ${gs.length>1?`<div class="rsec">Genres</div>${gs.slice(0,6).map(g=>`<div class="br"><span class="l">${esc(g[0])}</span><span class="t"><i style="width:${g[1]*100/gs[0][1]}%"></i></span><span class="c">${g[1]}</span></div>`).join('')}`:''}
   <div class="rsec">Everything you watched in ${y}</div><div class="pgrid2">${[...ids].map(id=>list.find(m=>m.id===id)).filter(Boolean).map(m=>m.poster?`<img loading="lazy" src="/img/p/${m.id}?v=${m.v}" data-info="${m.id}" title="${esc(m.title)}">`:`<div class="fb" style="--h:${hue(m.title)};aspect-ratio:2/3;font-size:11px;border-radius:3px;cursor:pointer" data-info="${m.id}">${esc(m.title)}</div>`).join('')}</div></div>`;
  return h;
}

/* ----- fun facts (no plot details, only film data) ----- */
function facts(){
  const L=S.movies.filter(m=>m.status==='ok'),o=[];
  if(L.length<3)return o;
  const rts=L.filter(m=>m.runtime>0);
  if(rts.length>2){
    const a=[...rts].sort((x,y)=>y.runtime-x.runtime),tot=rts.reduce((s,m)=>s+m.runtime,0);
    o.push(`The longest film in your library is ${a[0].title} at ${rt(a[0])}. The shortest is ${a[a.length-1].title} at ${rt(a[a.length-1])}.`);
    o.push(`Watching everything you own back to back would take about ${(tot/1440).toFixed(1)} days.`);
    o.push(`The average film in your library runs ${Math.round(tot/rts.length)} minutes.`);
  }
  const ys=L.filter(m=>m.year).sort((a,b)=>a.year-b.year);
  if(ys.length>2){
    o.push(`Your oldest film, ${ys[0].title}, came out in ${ys[0].year}. Your newest, ${ys[ys.length-1].title}, came out in ${ys[ys.length-1].year}.`);
    const dc={};ys.forEach(m=>{const d=Math.floor(m.year/10)*10;dc[d]=(dc[d]||0)+1});
    const bd=Object.entries(dc).sort((a,b)=>b[1]-a[1])[0];o.push(`The ${bd[0]}s are your biggest decade, with ${bd[1]} films.`);
  }
  const dir={};L.forEach(m=>m.director&&m.director.split(', ').forEach(d=>(dir[d]=dir[d]||[]).push(m)));
  Object.entries(dir).filter(e=>e[1].length>=2).sort((a,b)=>b[1].length-a[1].length).slice(0,6).forEach(([d,l])=>o.push(`You own ${l.length} films directed by ${d}, including ${l[0].title}.`));
  const ac={};L.forEach(m=>m.cast.slice(0,5).forEach(a=>(ac[a]=ac[a]||[]).push(m)));
  Object.entries(ac).filter(e=>e[1].length>=3).sort((a,b)=>b[1].length-a[1].length).slice(0,6).forEach(([a,l])=>o.push(`${a} appears in ${l.length} of your films, including ${l[0].title} and ${l[1].title}.`));
  const top=L.filter(m=>m.rating>0).sort((a,b)=>b.rating-a.rating)[0];
  if(top)o.push(`${top.title} has the highest TMDB score in your library: ${top.rating.toFixed(1)} out of 10.`);
  const gc={};L.forEach(m=>m.genres.forEach(g=>gc[g]=(gc[g]||0)+1));
  const tg=Object.entries(gc).sort((a,b)=>b[1]-a[1])[0];if(tg)o.push(`${tg[0]} is the most common genre in your library (${tg[1]} films).`);
  return o;
}
function factHtml(){
  const f=facts();if(!f.length)return '';
  if(S.fi==null)S.fi=Math.floor(Math.random()*997);
  return `<div class="fact"><span class="fl">DID YOU KNOW</span><span class="ft">${esc(f[S.fi%f.length])}</span><button class="btn g s" data-act="nextfact" style="margin:0">Another</button><button class="btn r s" data-act="quizgo" style="margin:0">Play the quiz</button></div>`;
}

/* ----- quiz (spoiler free: only titles, years, directors, cast, genres, runtimes) ----- */
var QZ={qs:[],i:0,score:0,ans:null};
function mkQuiz(){
  const L=S.movies.filter(m=>m.status==='ok'&&m.year),pick=(a,n)=>shuf(a).slice(0,n),cy=new Date().getFullYear();
  const dirs=[...new Set(L.flatMap(m=>m.director?m.director.split(', '):[]))],acts=[...new Set(L.flatMap(m=>m.cast))],gens=[...new Set(L.flatMap(m=>m.genres))];
  const pool=[];
  const add=(q,right,wrong,fact,extra)=>{wrong=[...new Set(wrong)].filter(w=>w!==right);if(wrong.length<3)return;const o=shuf([right,...wrong.slice(0,3)]);pool.push(Object.assign({q,o,a:o.indexOf(right),f:fact||''},extra||{}))};
  shuf(L).forEach(m=>{
    const d=m.director?m.director.split(', ')[0]:'';
    const same=d?L.filter(x=>x.id!==m.id&&x.director&&x.director.split(', ').includes(d)):[];
    if(d)add(`Who directed ${m.title}?`,d,pick(dirs.filter(x=>!m.director.includes(x)),3),same.length?`${d} also directed ${same[0].title} in your library.`:`${m.title} came out in ${m.year}.`);
    add(`In which year was ${m.title} released?`,String(m.year),pick([-7,-5,-4,-3,-2,-1,1,2,3,4,5,7].map(x=>m.year+x).filter(y=>y>1890&&y<=cy+1).map(String),3),`That makes it ${cy-m.year} years old.`);
    if(m.cast.length)add(`Which of these actors appears in ${m.title}?`,pick(m.cast.slice(0,4),1)[0],pick(acts.filter(a=>!m.cast.includes(a)),3),m.runtime?`${m.title} runs ${rt(m)}.`:'');
    if(m.genres.length)add(`Which genre is ${m.title} listed under?`,pick(m.genres,1)[0],pick(gens.filter(g=>!m.genres.includes(g)),3),`TMDB lists it as: ${m.genres.join(', ')}.`);
    if(d&&L.length>6)add(`Which of these films did ${d} direct?`,m.title,pick(L.filter(x=>!(x.director||'').includes(d)).map(x=>x.title),3),`${d} directed ${same.length+1} film${same.length?'s':''} in your library.`);
    if(m.poster)add('Which film is this poster from?',m.title,pick(L.filter(x=>x.id!==m.id).map(x=>x.title),3),`${m.title} (${m.year})${m.director?', directed by '+m.director.split(', ')[0]:''}.`,{img:`/img/p/${m.id}?v=${m.v}`});
  });
  for(let k=0;k<6;k++){
    const g=pick(L.filter(m=>m.runtime>0),4);
    if(g.length===4&&new Set(g.map(m=>m.runtime)).size===4){const w=[...g].sort((a,b)=>b.runtime-a.runtime)[0];add('Which of these films has the longest runtime?',w.title,g.map(m=>m.title),`${w.title} runs ${rt(w)}.`)}
    const h=pick(L,4);
    if(h.length===4&&new Set(h.map(m=>m.year)).size===4){const w=[...h].sort((a,b)=>a.year-b.year)[0];add('Which of these films came out first?',w.title,h.map(m=>m.title),`${w.title} was released in ${w.year}.`)}
  }
  const seen=new Set(),out=[];
  shuf(pool).forEach(x=>{const k=x.q;if(!seen.has(k)&&out.length<10){seen.add(k);out.push(x)}});
  return out;
}
function quizView(list){
  if(!QZ.qs.length||QZ.over){
    if(QZ.over){const n=QZ.qs.length,p=QZ.score/n;
      return `<div class="qz"><div class="qp">Quiz finished</div><div class="qscore">${QZ.score} / ${n}</div><h2>${p===1?'Perfect. You know your library.':p>=.7?'Great run.':p>=.4?'Not bad. A rewatch might help.':'Time for a movie marathon.'}</h2><button class="btn r" data-act="qstart">Play again</button></div>`}
    const ok=list.filter(m=>m.status==='ok'&&m.year).length>=8;
    return `<div class="qz"><h1>Library Quiz</h1><p style="color:#9ab;line-height:1.6">Ten questions built from your own films: directors, cast, years, genres, runtimes and blurred posters. No plot details, so nothing gets spoiled.</p>
     ${ok?'<button class="btn r" data-act="qstart">Start quiz</button>':'<div class="note">Add more films and let their details finish downloading, then come back.</div>'}</div>`;
  }
  const q=QZ.qs[QZ.i],a=QZ.ans;
  return `<div class="qz"><div class="qp">Question ${QZ.i+1} of ${QZ.qs.length} &nbsp;&bull;&nbsp; Score ${QZ.score}</div><h2>${esc(q.q)}</h2>
   ${q.img?`<div class="qimgw${a!==null?' rev':''}"><img src="${q.img}"></div>`:''}
   ${q.o.map((t,i)=>`<button class="qo${a!==null?(i===q.a?' ok':i===a?' no':''):''}" data-act="qans" data-i="${i}" ${a!==null?'disabled':''}>${esc(t)}</button>`).join('')}
   ${a!==null?`${q.f?`<div class="qfact"><b style="color:#f5c518">FUN FACT</b> &nbsp;${esc(q.f)}</div>`:''}<button class="btn r" data-act="qnext">${QZ.i+1>=QZ.qs.length?'See score':'Next'}</button>`:''}</div>`;
}

/* ----- people pages (TMDB photo + bio + your films) ----- */
const PC={};
function personView(list){
  const n=S.person;
  const l=list.filter(m=>(m.director&&m.director.split(', ').includes(n))||m.cast.includes(n)).sort((a,b)=>(a.year||0)-(b.year||0));
  setTimeout(()=>loadPerson(n),0);
  return `<div class="pg"><div class="pgl" id="pinfo"><div class="pph fb" style="--h:${hue(n)}">${esc(n)}</div></div>
   <div class="pgr"><div class="pgh"><h1>${esc(n)}</h1><button class="btn g s" data-act="clearperson">&#10005; Close</button></div><div id="pbio"><div class="hint">Loading profile...</div></div>
   <div class="sh">In your library<small>${l.length}</small></div>${l.length?`<div class="grid pgrid">${l.map(m=>card(m)).join('')}</div>`:'<div class="hint" style="margin-top:10px">None of your films list this person in the top credits.</div>'}
   <div id="pfilmo"></div></div></div>`;
}
async function loadPerson(n){
  let d=PC[n];
  if(!d){try{d=await api('/api/person?name='+encodeURIComponent(n))}catch(e){d={error:'Could not load the profile.'}}if(d&&!d.error)PC[n]=d}
  if(S.person!==n)return;
  const info=$('#pinfo'),bio=$('#pbio'),fl=$('#pfilmo');if(!info||!bio)return;
  if(!d||d.error){bio.innerHTML=`<div class="hint">${esc((d&&d.error)||'No profile found.')}</div>`;return}
  info.innerHTML=(d.photo?`<img class="pph" src="${d.photo}" alt="">`:`<div class="pph fb" style="--h:${hue(n)}">${esc(n)}</div>`)
   +`<div class="pmeta">${d.dept?`<div><b>${esc(d.dept)}</b></div>`:''}${d.birthday?`<div>Born ${esc(d.birthday)}</div>`:''}${d.deathday?`<div>Died ${esc(d.deathday)}</div>`:''}${d.place?`<div>${esc(d.place)}</div>`:''}</div>`;
  bio.innerHTML=d.bio?`<div class="bio" id="bt">${esc(d.bio)}</div>${d.bio.length>480?'<a class="pl" data-act="biotoggle" style="display:inline-block;margin-top:8px">Read more</a>':''}`:'<div class="hint">No biography on TMDB.</div>';
  const own={};S.movies.forEach(m=>{if(m.tmdb)own[m.tmdb]=m});
  if(fl&&d.films.length)fl.innerHTML=`<div class="sh">Filmography<small>green outline = in your library</small></div><div class="pfg">${d.films.map(f=>{const m=own[f.id];
    return `<div class="${m?'own':''}" ${m?`data-info="${m.id}"`:''} title="${esc(f.title)}">${f.poster?`<img loading="lazy" src="https://image.tmdb.org/t/p/w185${f.poster}">`:'<div class="pf0"></div>'}<span>${esc(f.title)}${f.year?' ('+f.year+')':''}</span></div>`}).join('')}</div>`;
}

/* ----- v7 click actions ----- */
document.addEventListener('click',async e=>{
  const a=e.target.closest('[data-act]');if(!a)return;
  const d=a.dataset,act=d.act;
  if(act==='logopen')openLog();
  else if(act==='lgdo'){
    const m=S.movies.find(x=>x.id===d.id),r=await api('/api/diary/add',{id:d.id,date:($('#lgd')||{}).value||td(),rewatch:!!($('#lgr')||{}).checked||!!(m&&(m.diary||[]).length)});
    if(r.error){toast(r.error);return}
    closeModal();await loadMovies();toast('Logged '+(m?m.title:''));
  }
  else if(act==='dlog'){const r=await api('/api/diary/add',{id:d.id,date:($('#dd')||{}).value||td(),rewatch:!!($('#drw')||{}).checked});
    if(r.error){toast(r.error);return}await loadMovies();openDetails(d.id);toast('Logged in your diary')}
  else if(act==='ddel'){await api('/api/diary/del',{id:d.id,index:+d.i});await loadMovies();if(modalOpen)openDetails(d.id);toast('Removed from diary')}
  else if(act==='smartsave'){
    const f=curF(),n=(prompt('Name for this smart collection:',describeF(f))||'').trim();if(!n)return;
    const r=await api('/api/smart/save',{name:n,f});if(r.error){toast(r.error);return}
    S.st=await api('/api/state');toast('Saved. It updates itself as your library changes (see Lists).');render();
  }
  else if(act==='smartreset'){S.state='';S.genre='';S.dec='';S.rt='';S.qual='';render()}
  else if(act==='smartopen'){
    const s=((S.st&&S.st.smart)||[]).find(x=>x.name===d.name);if(!s)return;
    S.state=s.f.state;S.genre=s.f.genre;S.dec=s.f.dec;S.rt=s.f.rt;S.qual=s.f.q;
    document.querySelector('.tab[data-view=all]').click();
  }
  else if(act==='smartdel'){if(!confirm('Delete this smart collection? Your films are not touched.'))return;
    await api('/api/smart/del',{name:d.name});S.st=await api('/api/state');render()}
  else if(act==='nextfact'){S.fi=(S.fi||0)+1;render()}
  else if(act==='quizgo')document.querySelector('.tab[data-view=quiz]').click();
  else if(act==='qstart'){QZ={qs:mkQuiz(),i:0,score:0,ans:null,over:false};if(!QZ.qs.length){toast('Not enough film details yet for a quiz.');return}render()}
  else if(act==='qans'){if(QZ.ans!==null)return;QZ.ans=+d.i;if(QZ.ans===QZ.qs[QZ.i].a)QZ.score++;render()}
  else if(act==='qnext'){QZ.ans=null;QZ.i++;if(QZ.i>=QZ.qs.length){QZ.over=true;QZ.i=QZ.qs.length-1}render();window.scrollTo(0,0)}
  else if(act==='biotoggle'){const b=$('#bt');if(b){b.classList.toggle('open');a.textContent=b.classList.contains('open')?'Show less':'Read more'}}
});

/* ----- series ----- */
function seriesMap(list){
  const g={};list.forEach(m=>{if(m.cid)(g[m.cid]=g[m.cid]||[]).push(m)});
  Object.values(g).forEach(a=>a.sort((x,y)=>(x.year||0)-(y.year||0)||x.title.localeCompare(y.title)));
  return g;
}
function nextInSeries(m,g){
  const a=g[m.cid]||[],i=a.findIndex(x=>x.id===m.id);
  return i>=0?a.slice(i+1).find(x=>!x.watched)||null:null;
}
function nextRow(list,g){
  const out=[];
  Object.values(g).forEach(a=>{
    if(a.length<2)return;
    let last=-1;a.forEach((m,i)=>{if(m.watched)last=i});
    if(last<0)return;
    const n=a.slice(last+1).find(m=>!m.watched);if(n)out.push(n);
  });
  return out;
}
function seriesView(list){
  const g=seriesMap(list),ks=Object.keys(g).filter(k=>g[k].length>=2).sort((a,b)=>g[a][0].collection.localeCompare(g[b][0].collection));
  let h=`<div class="bar"><h2>Series &amp; franchises</h2><span style="color:#888;font-size:14px">${ks.length} series</span></div>`;
  if(!ks.length)return h+`<div class="note" style="margin:24px 4%">No series found yet. Series come from TMDB's collection data (for example all the movies of one franchise). They appear once the movie details are downloaded and you own at least two movies of a series.</div>`;
  const nx=nextRow(list,g);
  return h+'<div style="margin-top:14px">'+(nx.length?rowHtml('Next in the series',nx):'')+ks.map(k=>rowHtml(g[k][0].collection,g[k])).join('')+'</div>';
}
function v6Rows(list,rows){
  const nw=list.filter(m=>m.new).sort((a,b)=>b.added-a.added);
  if(nw.length)rows.push(['New on your PC',nw,false,'<button class="btn g s" data-act="clearnew" style="margin:0 0 0 6px">Mark all as seen</button>']);
  const rs=list.filter(m=>m.resume_on);if(rs.length)rows.push(['Continue watching',rs]);
  const nx=nextRow(list,seriesMap(list));if(nx.length)rows.push(['Next in the series',nx]);
}
/* ----- stats ----- */
function statsView(list){
  const n=list.length,mins=list.reduce((a,m)=>a+(m.runtime||0),0),w=list.filter(m=>m.watched);
  const wmins=w.reduce((a,m)=>a+(m.runtime||0),0),size=list.reduce((a,m)=>a+(m.size||0),0);
  const rated=list.filter(m=>m.my_rating),avg=rated.length?rated.reduce((a,m)=>a+m.my_rating,0)/rated.length:0;
  const box=(b,s)=>`<div class="sb"><b>${b}</b><span>${s}</span></div>`;
  const wt=m=>(m.watched?1:0)+(m.my_rating>=4?2:0)-(m.my_rating&&m.my_rating<=2?1:0);
  const rank=keys=>{
    const sc={},ct={};
    list.forEach(m=>keys(m).forEach(k=>{if(!k)return;ct[k]=(ct[k]||0)+1;sc[k]=(sc[k]||0)+wt(m)}));
    let e=Object.keys(sc).filter(k=>sc[k]>0).map(k=>[k,sc[k],ct[k]]),fb=false;
    if(!e.length){e=Object.keys(ct).map(k=>[k,ct[k],ct[k]]);fb=true}
    e.sort((a,b)=>b[1]-a[1]||b[2]-a[2]);
    return {rows:e.slice(0,8),fb};
  };
  const bars=r=>{const mx=r.rows.length?r.rows[0][1]:1;
    return (r.rows.map(x=>`<div class="br"><span class="l" title="${esc(x[0])}">${esc(x[0])}</span><span class="t"><i style="width:${Math.max(4,x[1]*100/mx)}%"></i></span><span class="c">${x[2]}</span></div>`).join('')||'<div class="hint">Nothing yet.</div>')
     +`<div class="hint">${r.fb?'Based on what is in your library (watch movies or rate them to see your favorites).':'Bars: what you watch and rate highly. Number: movies in your library.'}</div>`};
  const qc={};list.forEach(m=>{const k=m.res||'Unknown';qc[k]=(qc[k]||0)+1});
  const gn=rank(m=>m.genres),dr=rank(m=>m.director?m.director.split(', '):[]);
  return `<div class="stats"><h2>Your library in numbers</h2><div class="sc">
   ${box(n,'movies')}${box(Math.round(mins/60)+' h','of movies owned')}${box(n?Math.round(w.length*100/n)+'%':'0%','watched ('+w.length+' movies)')}
   ${box(Math.round(wmins/60)+' h','of movies watched')}${box(fmtSize(size)||'-','on disk')}${box(rated.length?'&#9733; '+avg.toFixed(1):'-','your average rating ('+rated.length+' rated)')}</div>
   <div class="sg"><div><h3>Favorite genres</h3>${bars(gn)}</div><div><h3>Favorite directors</h3>${bars(dr)}</div></div>
   <h3>Quality</h3><div class="sc">${['4K','1080p','720p','SD','Unknown'].filter(k=>qc[k]).map(k=>box(qc[k],esc(k))).join('')}</div></div>`;
}
/* ----- details extras: duplicates, series, rating, resume, private, notes ----- */
function v6Seen(id){const m=S.movies.find(x=>x.id===id);if(m&&m.new){m.new=false;api('/api/new/clear',{id})}}
function v6Mine(m){
  const g=seriesMap(S.movies),sc=m.cid?(g[m.cid]||[]).length:0,nx=m.cid?nextInSeries(m,g):null;
  let h='';
  if(m.dup>1)h+=`<div class="note">You have ${m.dup} copies of this movie. <a class="pl" data-act="opendupes">Open the duplicate finder</a> to compare them.</div>`;
  if(m.collection)h+=`<div class="note">Part of <b>${esc(m.collection)}</b>${sc>1?' ('+sc+' in your library)':''}.${nx?` Next in the series: <a class="pl" data-info="${nx.id}">${esc(nx.title)}${nx.year?' ('+nx.year+')':''}</a>`:''}</div>`;
  h+=`<div class="mine"><div class="mrow"><b>Your rating</b><span class="stars">${[1,2,3,4,5].map(n=>`<span data-star="${n}" data-id="${m.id}" class="${n<=m.my_rating?'on':(n-.5===m.my_rating?'half':'')}">&#9733;</span>`).join('')}</span>${m.my_rating?'<span class="hint" style="margin:0">click the same star to clear</span>':''}</div>`;
  h+=diaryBox(m);
  h+=m.resume_on
    ?`<div class="mrow"><b>Resume later</b><span>&#9208; ${esc(m.resume_at||'marked')}</span><button class="btn g s" data-act="playfresh" data-id="${m.id}">Play from start</button><button class="btn g s" data-act="resclear" data-id="${m.id}">Clear mark</button></div>`
    :`<div class="mrow"><b>Resume later</b><input class="in2" id="resin" placeholder="time, like 1:24:00 (optional)" style="width:215px"><button class="btn g s" data-act="resset" data-id="${m.id}">&#9208; Mark</button></div>`;
  const cn=(S.st&&S.st.colls)||[];
  h+=`<div class="mrow" style="align-items:flex-start"><b>Collections</b><div style="flex:1;min-width:220px">${cn.map(n=>{const on=(m.colls||[]).includes(n);return `<span class="chip ${on?'on':''}" data-act="colltoggle" data-id="${m.id}" data-name="${esc(n)}">${on?'&#10003; ':'+ '}${esc(n)}</span>`}).join('')}
   <div style="margin-top:4px;display:flex;gap:6px;flex-wrap:wrap"><input class="in2" id="collnew" placeholder="New collection name" style="width:190px"><button class="btn g s" data-act="collmake" data-id="${m.id}">Create + add</button></div></div></div>`;
  h+=`<div class="mrow"><b>Subtitles</b><select id="subsel" data-id="${m.id}" style="max-width:300px"><option value="">Auto (mpv decides)</option></select><span class="hint" style="margin:0">used the next time you press Play</span></div>`;
  h+=`<div class="mrow" style="align-items:flex-start"><b>My notes</b><div style="flex:1;min-width:220px"><textarea class="in2" id="note" rows="3" placeholder="Your notes about this movie...">${esc(m.note)}</textarea>
   <div class="acts" style="margin-top:6px"><button class="btn g s" data-act="notesave" data-id="${m.id}">Save note</button></div></div></div></div>`;
  return h;
}
/* ----- movie night picker ----- */
let PK=Object.assign({time:0,rate:0,genre:'',unw:true,list:false},JSON.parse(localStorage.getItem('ml_pk')||'{}'));
function pkPool(){
  return S.movies.filter(m=>(!PK.time||(m.runtime>0&&m.runtime<=PK.time))&&(!PK.rate||m.rating>=PK.rate)&&(!PK.genre||m.genres.includes(PK.genre))&&(!PK.unw||!m.watched)&&(!PK.list||m.mylist));
}
function pkCount(){const e=$('#pkcount');if(e){const n=pkPool().length;e.textContent=n+' movie'+(n===1?'':'s')+' match'+(n===1?'es':'')}}
function openPicker(){
  const gs=[...new Set(S.movies.flatMap(m=>m.genres))].sort();
  const sel=(k,opts)=>`<select data-pk="${k}">${opts.map(o=>`<option value="${esc(o[0])}" ${String(PK[k])===String(o[0])?'selected':''}>${esc(o[1])}</option>`).join('')}</select>`;
  const chk=(k,t)=>`<label class="hint" style="display:flex;gap:8px;align-items:center;margin:0"><input type="checkbox" data-pk="${k}" ${PK[k]?'checked':''}> ${t}</label>`;
  showModal(`<button class="x" data-act="close">&#10005;</button><div class="setm"><h2>Movie night picker</h2>
   <div class="hint">Choose what you feel like, then let the app pick. Every filter is optional.</div>
   <div class="frow" style="align-items:center">${sel('time',[[0,'Any length'],[90,'Under 90 min'],[120,'Under 2 hours'],[150,'Under 2.5 hours']])}
    ${sel('rate',[[0,'Any rating'],[6,'Rating 6+'],[7,'Rating 7+'],[8,'Rating 8+']])}
    ${sel('genre',[['','Any genre']].concat(gs.map(g=>[g,g])))}</div>
   <div class="frow" style="align-items:center;gap:20px">${chk('unw','Not watched yet')}${chk('list','Only from My List')}</div>
   <div class="hint" id="pkcount"></div>
   <div class="acts"><button class="btn r" data-act="pkgo">&#127922; Pick a movie</button></div><div id="pkres"></div></div>`);
  pkCount();
}
function pkShow(m,box){
  PK.last=m.id;
  box.innerHTML=`<div class="pkres"><img src="/img/p/${m.id}?v=${m.v}" alt="" onerror="this.style.visibility='hidden'"><div><h3>${esc(m.title)}</h3>
   <div class="hint" style="margin:0 0 8px">${m.rating?'&#9733; '+m.rating.toFixed(1)+' &bull; ':''}${[m.year,rt(m),m.genres.slice(0,3).join(' / ')].filter(Boolean).join(' &bull; ')}</div>
   <div class="qr" style="margin:0 0 10px">${[m.res,m.hdr,fmtSize(m.size)].filter(Boolean).map(x=>`<i>${esc(x)}</i>`).join('')}</div>
   <div class="acts"><button class="btn s r" data-play="${m.id}">&#9654; Play in mpv</button><button class="btn s g" data-act="pkinfo" data-id="${m.id}">Details</button><button class="btn s g" data-act="pkgo">Pick again</button></div></div></div>`;
}
function pkGo(){
  const l=pkPool(),box=$('#pkres');if(!box)return;
  if(!l.length){box.innerHTML='<div class="note" style="margin-top:14px">Nothing matches those filters. Loosen one and try again.</div>';return}
  let n=0;const t=setInterval(()=>{
    box.innerHTML=`<div class="hint" style="margin-top:16px">${esc(l[Math.floor(Math.random()*l.length)].title)}...</div>`;
    if(++n>8){clearInterval(t);let p=l[Math.floor(Math.random()*l.length)];
      if(l.length>1)for(let i=0;i<6&&p.id===PK.last;i++)p=l[Math.floor(Math.random()*l.length)];
      pkShow(p,box)}
  },80);
}
/* ----- duplicates ----- */
async function loadDupes(){
  const box=$('#dupes');if(!box)return;
  const g=await api('/api/duplicates');S.dupes=g;
  if(!g.length){box.innerHTML='<div class="hint">No duplicates found. If the same movie is on your PC twice, both files show up here with their sizes.</div>';return}
  box.innerHTML=`<div class="acts" style="margin-bottom:12px"><button class="btn s r" data-act="dupauto">Hide the lower-quality copy of all ${g.length} movies</button></div>`
   +g.map(x=>`<div class="dg"><div class="dt">${esc(x.title)}${x.year?' ('+x.year+')':''}</div>${x.files.map(f=>`<div class="li"><div class="n">${esc(f.file)}<small>${esc(f.folder)}</small>
    <small>${[f.res,f.hdr,f.codec].filter(Boolean).map(esc).join(' &bull; ')||'quality not in the name'}</small></div>
    <div style="text-align:right;flex:none"><b>${fmtSize(f.size)}</b>${f.best?'<div style="color:#46d369;font-size:12px">Best copy</div>':''}</div>
    <button class="btn g s" data-act="duphide" data-id="${f.id}">Hide this copy</button></div>`).join('')}</div>`).join('')
   +'<div class="hint">"Hide" only removes a copy from this app (you can restore it in the Removed tab). Your files are never deleted.</div>';
}
/* ----- settings: privacy, backup, launch ----- */
function privBody(st){
  const priv=S.movies.filter(m=>m.private),pf=st.folders.filter(f=>f.private);
  let h='';
  if(!st.pin_set){
    h+=`<div class="hint">Set a PIN to keep some movies or whole folders private. Private movies stay hidden from Home, search and the picker until you enter the PIN. Handy on a shared PC.</div>
    <div class="frow"><input class="in2" id="pin1" type="password" placeholder="New PIN (4+ characters)" autocomplete="new-password"><input class="in2" id="pin2" type="password" placeholder="Repeat PIN" autocomplete="new-password"><button class="btn s r" data-act="pinset">Set PIN</button></div>
    <div class="hint">After that: open a movie and click "Make private", or use "Make private" next to a folder in the Folders tab. To hide just one subfolder, add it as its own folder first.</div>`;
  } else if(st.locked){
    h+=`<div class="note">Private movies are hidden right now. Enter your PIN to show them and to change privacy settings.</div>
    <div class="frow"><input class="in2" id="pinu" type="password" placeholder="PIN" autocomplete="off"><button class="btn s r" data-act="pinunlock">Unlock</button></div>`;
  } else {
    h+=`<div class="note">Private movies are visible right now. They hide again after 20 minutes without activity, or when you click Lock.</div>
    <div class="acts" style="margin-bottom:14px"><button class="btn s r" data-act="locknow">&#128274; Lock now</button></div>
    <div class="hint"><b>Private now:</b> ${priv.length} movie${priv.length===1?'':'s'}${pf.length?' and '+pf.length+' folder'+(pf.length===1?'':'s'):''}</div>
    ${pf.map(f=>`<div class="li"><div class="n">${esc(f.path)}<small>private folder</small></div><button class="btn g s" data-act="pfolder" data-path="${esc(f.path)}" data-v="0">Make public</button></div>`).join('')}
    ${priv.map(m=>`<div class="li"><div class="n">${esc(m.title)}${m.year?' ('+m.year+')':''}<small>${esc(m.file)}</small></div><button class="btn g s" data-act="priv" data-id="${m.id}" data-v="0" data-from="settings">Make public</button></div>`).join('')}
    <div class="hint" style="margin-top:16px"><b>Change PIN</b></div>
    <div class="frow"><input class="in2" id="pinold" type="password" placeholder="Current PIN" autocomplete="off"><input class="in2" id="pin1" type="password" placeholder="New PIN" autocomplete="new-password"><input class="in2" id="pin2" type="password" placeholder="Repeat new PIN" autocomplete="new-password"><button class="btn s r" data-act="pinset">Change</button></div>
    <div class="hint"><b>Remove PIN</b> (private movies become normal again, and the phone remote turns off)</div>
    <div class="frow"><input class="in2" id="pinrm" type="password" placeholder="Current PIN" autocomplete="off"><button class="btn s g" data-act="pinremove">Remove PIN</button></div>`;
  }
  h+=`<div class="hint" style="margin-top:22px"><b>Phone as a remote</b></div>`;
  if(!st.pin_set)h+=`<div class="hint">Set a PIN first. The phone remote asks for it, so nobody else on your Wi-Fi can use it.</div>`;
  else{
    const r=st.remote||{};
    h+=`<div class="hint">Open the address below on your phone (same Wi-Fi), enter your PIN, then browse your library and tap Play to start the movie in mpv on this PC. Private movies never show on the phone. Use it on your home Wi-Fi only. Windows may ask to allow network access the first time: allow it for private networks.</div>`;
    h+=r.on&&r.running?`<div class="note">Phone remote is on. Address: <b>${esc(r.url)}</b></div><div class="acts"><button class="btn s g" data-act="remoteoff">Turn off</button></div>`
      :`<div class="acts"><button class="btn s r" data-act="remoteon">Turn on phone remote</button></div>${r.on?'<div class="note" style="margin-top:10px">It is switched on but could not start (no free network port).</div>':''}`;
  }
  return h;
}
function backupBody(){
  return `<div class="hint">Save your watched list, My List, ratings, notes and "resume later" marks to a file. Restore it any time, or on another PC (movies are matched by their file name).</div>
   <div class="acts" style="margin-bottom:16px"><a class="btn s r" href="/api/export" download="movie-library-backup.json">Download backup</a> <a class="btn s g" href="/api/export/letterboxd" download="letterboxd-import.csv">Export to Letterboxd (CSV)</a> <button class="btn s g" data-x="lbclear">Remove all films not on this PC</button></div>
   <label class="drop"><input type="file" id="bkfile" accept=".json,application/json" hidden>Click to choose a backup file to restore (it is added to what you have now)</label>`;
}
function launchOpts(st){
  const row=(id,on,t,dis)=>`<label class="hint" style="display:flex;gap:8px;align-items:center"><input type="checkbox" id="${id}" ${on?'checked':''} ${dis?'disabled':''}> ${t}</label>`;
  return `<div class="hint" style="margin-top:18px"><b>Scanning &amp; launch</b></div>
   ${row('o_scan',st.auto_scan,'Look for new movies in the background (about once a minute) and mark them New')}
   ${row('o_app',st.app_window,'Open in its own window, without the browser address bar (next start)')}
   ${row('o_resume',st.auto_resume,'Remember where I stop watching in mpv (Continue watching)')}
   ${row('o_quit',st.quit_on_close,'Quit the app when I close its window (it stays on while a movie is running)')}
   ${row('o_start',st.autostart,'Start with Windows'+(st.can_autostart?'':' (Windows only)'),!st.can_autostart)}`;
}
/* ----- lock helpers ----- */
function openPin(){
  showModal(`<button class="x" data-act="close">&#10005;</button><div class="setm"><h2>Private movies</h2><div class="hint">Enter your PIN to show your private movies.</div>
   <div class="frow"><input class="in2" id="pinq" type="password" placeholder="PIN" autocomplete="off"><button class="btn s r" data-act="pinunlock2">Unlock</button></div></div>`);
  $('#pinq').focus();
}
async function doUnlock(v){
  const r=await api('/api/unlock',{pin:v});
  if(r.error){toast(r.error);return false}
  S.st=await api('/api/state');await loadMovies();v6Chrome(S.st);toast('Unlocked');return true;
}
let _lk=null,_nn=null,_touch=0;
function v6Chrome(st){
  const b=$('#lockbtn');
  if(b){b.innerHTML=st.locked?'&#128274;':'&#128275;';
    b.title=!st.pin_set?'Private movies: set a PIN':(st.locked?'Unlock private movies':'Lock private movies now');
    b.classList.toggle('on',!!st.pin_set&&!st.locked)}
  if(_lk!==null&&_lk!==st.locked){if(st.locked&&modalOpen)closeModal();loadMovies()}
  _lk=st.locked;
  if(_nn!==null&&st.new_count>_nn){const d=st.new_count-_nn;toast(d+' new movie'+(d===1?'':'s')+' found on your PC')}
  _nn=st.new_count;
}
const _poll=poll;
poll=async function(){await _poll();if(S.st&&S.st.locked!==undefined)v6Chrome(S.st)};
['mousemove','keydown','click','scroll'].forEach(ev=>addEventListener(ev,()=>{
  const n=Date.now();if(n-_touch>30000&&S.st&&S.st.pin_set&&!S.st.locked){_touch=n;api('/api/touch',{})}},{passive:true}));

/* ----- events ----- */
document.addEventListener('click',async e=>{
  const t=e.target;
  const pp=t.closest('[data-person]');
  if(pp){closeModal();S.person=pp.dataset.person;S.q='';$('#q').value='';S.anim=true;render();window.scrollTo(0,0);return}
  const sr=t.closest('[data-star]');
  if(sr){const id=sr.dataset.id,m=S.movies.find(x=>x.id===id),n=+sr.dataset.star;
    const rr=await api('/api/rating',{id,value:m&&m.my_rating===n?0:n});await loadMovies();openDetails(id);if(rr&&rr.diary)toast('Added to your diary');return}
  const a=t.closest('[data-act]');if(!a)return;
  const d=a.dataset,act=d.act;
  if(act==='clearperson'){S.person='';S.anim=true;render()}
  else if(act==='clearnew'){await api('/api/new/clear',{});await loadMovies();toast('Marked as seen')}
  else if(act==='opendupes')openSettings('dupes');
  else if(act==='duphide'){await api('/api/hide',{ids:[d.id]});await loadMovies();toast('Hidden (the file is still on your PC)');openSettings(d.back||'dupes')}
  else if(act==='dupauto'){const ids=(S.dupes||[]).flatMap(g=>g.files.filter(f=>!f.best).map(f=>f.id));
    if(ids.length&&confirm('Hide '+ids.length+' lower-quality copies? Your files stay on the PC and you can restore them in the Removed tab.')){
      await api('/api/hide',{ids});await loadMovies();toast(ids.length+' copies hidden');openSettings('dupes')}}
  else if(act==='resset'){const r=await api('/api/resume',{id:d.id,time:($('#resin')||{}).value||''});
    if(r.error)toast(r.error);else{await loadMovies();openDetails(d.id);toast('Marked to resume later')}}
  else if(act==='resclear'){await api('/api/resume',{id:d.id,clear:true});await loadMovies();openDetails(d.id)}
  else if(act==='playfresh'){const r=await api('/api/play',{id:d.id,fresh:true});toast(r.error||'Opening in mpv from the start...')}
  else if(act==='notesave'){await api('/api/note',{id:d.id,text:$('#note').value});await loadMovies();toast('Note saved')}
  else if(act==='priv'){
    if(!S.st.pin_set){toast('Set a PIN first.');openSettings('privacy');return}
    const r=await api('/api/private',{id:d.id,value:d.v==='1'});
    if(r.error){toast(r.error);return}
    await loadMovies();S.st=await api('/api/state');
    if(d.from==='settings')openSettings('privacy');
    else if(S.st.locked){closeModal();toast('Private. Hidden until you unlock.')}
    else{openDetails(d.id);toast(d.v==='1'?'Private. It hides when you lock.':'No longer private')}}
  else if(act==='pfolder'){
    if(!S.st.pin_set){toast('Set a PIN first.');openSettings('privacy');return}
    const r=await api('/api/folder/private',{path:d.path,value:d.v==='1'});
    if(r.error){toast(r.error);return}
    await loadMovies();openSettings(ST.tab);toast(d.v==='1'?'Folder is private. It hides when you lock.':'Folder is no longer private')}
  else if(act==='pinset'){
    const p1=($('#pin1')||{}).value||'',p2=($('#pin2')||{}).value||'';
    if(p1!==p2){toast('The two PINs are different.');return}
    const r=await api('/api/pin/set',{pin:p1,old:($('#pinold')||{}).value||''});
    if(r.error){toast(r.error);return}
    toast('PIN saved');await loadMovies();openSettings('privacy')}
  else if(act==='pinremove'){
    if(!confirm('Remove the PIN? Private movies become normal again and the phone remote turns off.'))return;
    const r=await api('/api/pin/remove',{pin:($('#pinrm')||{}).value||''});
    if(r.error){toast(r.error);return}
    toast('PIN removed');await loadMovies();openSettings('privacy')}
  else if(act==='pinunlock'){if(await doUnlock(($('#pinu')||{}).value||''))openSettings('privacy')}
  else if(act==='pinunlock2'){if(await doUnlock(($('#pinq')||{}).value||''))closeModal()}
  else if(act==='locknow'){await api('/api/lock',{});closeModal();S.st=await api('/api/state');await loadMovies();v6Chrome(S.st);toast('Locked')}
  else if(act==='remoteon'){const r=await api('/api/remote/set',{value:true});if(r.error)toast(r.error);openSettings('privacy')}
  else if(act==='remoteoff'){await api('/api/remote/set',{value:false});openSettings('privacy')}
  else if(act==='pkgo')pkGo();
  else if(act==='pkinfo')openDetails(d.id);
});
document.addEventListener('change',async e=>{
  const t=e.target;
  if(t.dataset&&t.dataset.pk){
    const k=t.dataset.pk;PK[k]=t.type==='checkbox'?t.checked:(k==='genre'?t.value:+t.value);
    localStorage.setItem('ml_pk',JSON.stringify(PK));pkCount();
  } else if(t.id==='subsel'){
    const r=await api('/api/subpick',{id:t.dataset.id,file:t.value});toast(r.error||'Subtitle choice saved for this movie');
  } else if(t.id==='o_scan'||t.id==='o_app'||t.id==='o_start'||t.id==='o_quit'||t.id==='o_resume'){
    const k={o_scan:'auto_scan',o_app:'app_window',o_start:'autostart',o_quit:'quit_on_close',o_resume:'auto_resume'}[t.id],r=await api('/api/launch/set',{[k]:t.checked});
    if(r.error){toast(r.error);t.checked=!t.checked}else toast('Saved');
  } else if(t.id==='bkfile'){
    const f=t.files[0];if(!f)return;
    let data;try{data=JSON.parse(await f.text())}catch(x){toast('That file is not a backup.');return}
    const r=await api('/api/import',{data});
    if(r.error)toast(r.error);else{await loadMovies();toast('Restored '+r.matched+' movie'+(r.matched===1?'':'s')+(r.diary?', '+r.diary+' diary entries':'')+(r.skipped?' ('+r.skipped+' not found on this PC)':''))}
  }
});
document.addEventListener('keydown',e=>{
  if(e.key!=='Enter')return;
  if(e.target.id==='pinq')doUnlock(e.target.value).then(ok=>{if(ok)closeModal()});
  else if(e.target.id==='pinu'){const b=document.querySelector('[data-act=pinunlock]');if(b)b.click()}
  else if(e.target.id==='resin'){const b=document.querySelector('[data-act=resset]');if(b)b.click()}
});
/* ---------- v6.1: collections, subtitle picker, cleanup, quit on close ---------- */
function collsView(list){
  const names=(S.st&&S.st.colls)||[];
  let h=`<div class="bar"><h2>My collections</h2><button class="btn s r" data-act="newcoll">+ New collection</button></div>`;
  if(!names.length)return h+`<div class="note" style="margin:24px 4%">No collections yet. Click "+ New collection", or open a movie and add it to one. Use them for things like "Horror night" or "With friends".</div>`;
  return h+'<div style="margin-top:14px">'+names.map(n=>{
    const l=list.filter(m=>(m.colls||[]).includes(n)).sort((a,b)=>a.title.localeCompare(b.title));
    const ex=`<button class="btn g s" data-act="renamecoll" data-name="${esc(n)}" style="margin:0 0 0 6px">Rename</button><button class="btn g s" data-act="delcoll" data-name="${esc(n)}" style="margin:0 0 0 6px">Delete</button>`;
    return l.length?rowHtml(n,l,false,ex):`<div class="bar" style="margin-top:20px"><h2>${esc(n)}</h2>${ex}<span style="color:#888;font-size:14px">empty - add movies from their details</span></div>`;
  }).join('')+'</div>';
}
async function collRefresh(){S.st=await api('/api/state');await loadMovies()}
async function loadSubs(id){
  const s=$('#subsel');if(!s)return;
  const r=await api('/api/subs?id='+id);
  if(!r||!r.files||!$('#subsel'))return;
  s.innerHTML='<option value="">Auto (mpv decides)</option><option value="__off__">No subtitles</option>'+r.files.map(f=>`<option value="${esc(f)}">${esc(f)}</option>`).join('');
  s.value=r.pick||'';
  if(s.value!==(r.pick||''))s.value='';
}
async function loadCleanup(){
  const box=$('#cleanup');if(!box)return;
  const r=await api('/api/cleanup');
  S.cu=r;
  const sec=(t,hint,items,fn,extra)=>`<div class="hint" style="margin-top:18px"><b>${t} (${items.length})</b></div><div class="hint">${hint}</div>${extra||''}`
    +(items.length?items.map(fn).join(''):'<div class="hint">Nothing to fix here.</div>');
  box.innerHTML=
   sec('Messy file names','Names full of dots, tags or site names. The suggested name is only a suggestion: nothing is renamed by this app. Copy it and rename the file yourself in Windows if you like.',r.messy,
     x=>`<div class="li"><div class="n">${esc(x.file)}<small>${esc(x.folder)}</small><small style="color:#46d369">Suggested: ${esc(x.tidy)}</small></div><button class="btn g s" data-act="cucopy" data-tidy="${esc(x.tidy)}">Copy name</button></div>`)
  +sec('Very small files','Under 100 MB. Often samples, broken downloads or extras. Hiding only removes them from this app. Files are never deleted.',r.tiny,
     x=>`<div class="li"><div class="n">${esc(x.file)}<small>${esc(x.folder)}</small></div><div style="flex:none;color:#aaa">${fmtSize(x.size)||'0 MB'}</div><button class="btn g s" data-act="duphide" data-id="${x.id}" data-back="cleanup">Hide</button></div>`,
     r.tiny.length?'<div class="acts" style="margin-bottom:8px"><button class="btn s r" data-act="tinyhide">Hide all '+r.tiny.length+' small files</button></div>':'')
  +sec('Not matched on TMDB','No poster or details were found. Open the movie and use Fix match.',r.nomatch,
     x=>`<div class="li"><div class="n">${esc(x.file)}<small>${esc(x.folder)}</small></div><button class="btn g s" data-act="cufix" data-id="${x.id}">Fix match</button></div>`);
}
window.addEventListener('pagehide',()=>{try{navigator.sendBeacon('/api/closing',new Blob(['{}'],{type:'application/json'}))}catch(e){}});
document.addEventListener('click',async e=>{
  const a=e.target.closest('[data-act]');if(!a)return;
  const d=a.dataset,act=d.act;
  if(act==='newcoll'){const n=(prompt('Name for the new collection:')||'').trim();if(!n)return;
    const r=await api('/api/coll',{op:'create',name:n});if(r.error)toast(r.error);else{await collRefresh();toast('Collection created')}}
  else if(act==='delcoll'){if(confirm('Delete the collection "'+d.name+'"? Your movies stay in the library.')){await api('/api/coll',{op:'delete',name:d.name});await collRefresh()}}
  else if(act==='renamecoll'){const n=(prompt('New name:',d.name)||'').trim();if(!n||n===d.name)return;
    const r=await api('/api/coll',{op:'rename',name:d.name,new:n});if(r.error)toast(r.error);else await collRefresh()}
  else if(act==='colltoggle'){const on=a.classList.contains('on');
    const r=await api('/api/coll',{op:on?'remove':'add',name:d.name,id:d.id});if(r.error){toast(r.error);return}
    await collRefresh();openDetails(d.id)}
  else if(act==='collmake'){const n=(($('#collnew')||{}).value||'').trim();if(!n){toast('Type a name first.');return}
    const r=await api('/api/coll',{op:'create',name:n,id:d.id});if(r.error){toast(r.error);return}
    await collRefresh();openDetails(d.id);toast('Added to "'+n+'"')}
  else if(act==='cucopy'){try{await navigator.clipboard.writeText(d.tidy);toast('Name copied')}catch(x){toast(d.tidy)}}
  else if(act==='cufix'){openDetails(d.id,true)}
  else if(act==='tinyhide'){const ids=((S.cu||{}).tiny||[]).map(x=>x.id);
    if(ids.length&&confirm('Hide '+ids.length+' small files from the library? Your files stay on the PC and you can restore them in the Removed tab.')){
      await api('/api/hide',{ids});await loadMovies();toast(ids.length+' hidden');openSettings('cleanup')}}
});
/* ---------- v6.2: cinema mode - hero trailers, poster colors, ambient glow, TV mode ---------- */
var V7={base:null,hov:null,ht:null,detail:null};
var HT={id:null,t:null,fb:null,playing:false,paused:false,since:0,startAt:0,sound:false,bad:{}};
var TVM={on:false,rows:[],r:0,c:0,cur:null,fs:false,flip:false,muted:true,bad:{},padOn:false};
function lsOn(k,d){try{const v=localStorage.getItem(k);return v===null?d:v!=='0'}catch(e){return d}}
const heroDirect=()=>lsOn('ml_herodirect',true),heroDelay=()=>heroDirect()?0:2000,heroOn=()=>heroDirect()||lsOn('ml_hero',false),glowOn=()=>lsOn('ml_glow',true),tvTrOn=()=>lsOn('ml_tvtr',false);
function clamp(x,a,b){return Math.max(a,Math.min(b,x))}

/* ----- talking to YouTube iframes (state events + mute/pause commands) ----- */
var YW=[];
function ytWatch(f,cb){YW=YW.filter(w=>document.contains(w.f));YW.push({f:f,cb:cb})}
function ytTalk(f,o){try{f.contentWindow.postMessage(JSON.stringify(o),'*')}catch(e){}}
function ytCmd(f,fn){ytTalk(f,{event:'command',func:fn,args:''})}
function ytListen(f,id){f.addEventListener('load',()=>[300,1200,2600,4500].forEach(d=>setTimeout(()=>ytTalk(f,{event:'listening',id:id,channel:'widget'}),d)))}
window.addEventListener('message',e=>{
  if(!/youtube(-nocookie)?\.com$/.test(String(e.origin).replace(/^https?:\/\//,'')))return;
  let d=e.data;if(typeof d==='string'){try{d=JSON.parse(d)}catch(x){return}}
  if(!d||typeof d!=='object')return;
  const w=YW.find(w=>w.f.contentWindow===e.source);if(!w)return;
  let st=null;
  if(d.event==='onStateChange')st=d.info;
  else if(d.event==='infoDelivery'&&d.info&&typeof d.info.playerState==='number')st=d.info.playerState;
  else if(d.event==='onError')st=-2;
  if(st!==null)w.cb(st);
});
function ytIframe(key,start){
  const f=document.createElement('iframe');
  f.src=ytUrl(key,true,false,false)+'&fs=0&cc_load_policy=0'+(start>1?'&start='+Math.floor(start):'');
  f.allow='autoplay; encrypted-media; picture-in-picture';f.setAttribute('referrerpolicy','strict-origin-when-cross-origin');
  f.setAttribute('tabindex','-1');f.title='Trailer';return f;
}

/* ----- colors taken from the poster ----- */
var COL={map:{},pend:{},q:[],qv:-1,run:false};
function rgb2hsl(r,g,b){r/=255;g/=255;b/=255;const mx=Math.max(r,g,b),mn=Math.min(r,g,b),l=(mx+mn)/2,d=mx-mn;let h=0,s=0;
  if(d){s=l>.5?d/(2-mx-mn):d/(mx+mn);h=mx===r?((g-b)/d+(g<b?6:0)):mx===g?(b-r)/d+2:(r-g)/d+4;h*=60}
  return [h,s,l]}
function hs(h,s,l,a){h=isFinite(h)?h:0;s=isFinite(s)?s:.3;l=isFinite(l)?l:.2;h=((Math.round(h)%360)+360)%360;const b=h+' '+Math.round(s*100)+'% '+Math.round(l*100)+'%';return a==null?'hsl('+b+')':'hsl('+b+' / '+a+')'}
function mkc(h,s,l){
  const sat=s<.12?.14:clamp(s,.5,.9),L=clamp(l,.52,.66),h2=h+34;
  return {h:h,accent:hs(h,sat,L),accent2:hs(h2,sat,clamp(L-.06,.4,.6)),deep:hs(h,clamp(sat*.55,.1,.5),.1),mid:hs(h,clamp(sat*.5,.1,.42),.16),
    line:hs(h,clamp(sat*.4,.08,.35),.26),a40:hs(h,sat,L,.4),a25:hs(h,sat,L,.25),a60:hs(h,sat,L,.6),glow:hs(h,sat,L,.55),
    amb:hs(h,sat,.5,.42),amb2:hs(h2,sat,.42,.28)};
}
function extract(img){
  const W=36,H=54,cv=document.createElement('canvas');cv.width=W;cv.height=H;
  const x=cv.getContext('2d',{willReadFrequently:true});x.drawImage(img,0,0,W,H);
  const d=x.getImageData(0,0,W,H).data,bins=[];for(let i=0;i<12;i++)bins.push({w:0,r:0,g:0,b:0});
  let tr=0,tg=0,tb=0,n=0;
  for(let i=0;i<d.length;i+=4){
    if(d[i+3]<200)continue;
    const r=d[i],g=d[i+1],b=d[i+2];tr+=r;tg+=g;tb+=b;n++;
    const mx=Math.max(r,g,b),mn=Math.min(r,g,b),dd=mx-mn,v=mx/255,s=mx?dd/mx:0;
    if(v<.2||s<.22)continue;
    let h=mx===r?((g-b)/dd+6)%6:mx===g?(b-r)/dd+2:(r-g)/dd+4;h*=60;
    const w=s*s*(.35+v)*(v>.92&&s<.4?.3:1),o=bins[Math.floor(h/30)%12];
    o.w+=w;o.r+=r*w;o.g+=g*w;o.b+=b*w;
  }
  let best=-1,bs=0;
  for(let k=0;k<12;k++){const sc=bins[k].w+.5*(bins[(k+11)%12].w+bins[(k+1)%12].w);if(sc>bs){bs=sc;best=k}}
  if(best<0||bs<12){/* grey / very dark poster: stay neutral (cool steel), keep a faint tint if there is one */
    const a=n?rgb2hsl(tr/n,tg/n,tb/n):[230,0,.4];return [a[1]>.08?a[0]:230,Math.min(a[1],.11),a[2]]}
  const o=bins[best];return rgb2hsl(o.r/o.w,o.g/o.w,o.b/o.w);
}
function ckey(m){return m.id+'_'+m.v}
function colorNow(m){
  const k=ckey(m);if(COL.map[k])return COL.map[k];
  try{const v=localStorage.getItem('ml_c_'+k);if(v){const p=v.split(',').map(Number);if(p.length===3&&p.every(isFinite))return COL.map[k]=mkc(p[0],p[1],p[2])}}catch(e){}
  return null;
}
function colorStore(m,h,s,l){
  try{localStorage.setItem('ml_c_'+ckey(m),[Math.round(h),s.toFixed(2),l.toFixed(2)].join(','))}catch(e){}
  return COL.map[ckey(m)]=mkc(h,s,l);
}
function colorOf(m){
  const c=colorNow(m);if(c)return Promise.resolve(c);
  const k=ckey(m);if(COL.pend[k])return COL.pend[k];
  const src=m.poster?'/img/p/'+m.id+'?v='+m.v:(m.backdrop?'/img/b/'+m.id+'?v='+m.v:'');
  const fb=()=>mkc(hue(m.title),.55,.5);
  return COL.pend[k]=new Promise(res=>{
    if(!src){delete COL.pend[k];res(fb());return}
    const im=new Image();
    im.onload=()=>{let r;try{const t=extract(im);r=colorStore(m,t[0],t[1],t[2])}catch(e){r=fb()}delete COL.pend[k];paintOne(m);res(r)};
    im.onerror=()=>{delete COL.pend[k];res(fb())};
    im.src=src;
  });
}
function paintOne(m){const c=COL.map[ckey(m)];if(!c)return;document.querySelectorAll('.card[data-id="'+m.id+'"]').forEach(el=>el.style.setProperty('--pc',c.glow))}
function paintCards(){
  const mm={};S.movies.forEach(m=>mm[m.id]=m);
  document.querySelectorAll('.card[data-id]').forEach(el=>{const m=mm[el.dataset.id];if(!m)return;const c=colorNow(m);if(c)el.style.setProperty('--pc',c.glow)});
}
/* learns every poster's color quietly in the background (saved, so it happens once) */
function crawl(){
  if(COL.run)return;COL.run=true;
  const tick=()=>{
    if(document.hidden||modalOpen||TVM.on){setTimeout(tick,1500);return}
    if(COL.qv!==S.ver){COL.qv=S.ver;COL.q=S.movies.filter(m=>(m.poster||m.backdrop)&&!colorNow(m))}
    const m=COL.q.shift();
    if(!m){COL.run=false;return}
    colorOf(m).then(()=>setTimeout(tick,90));
  };
  setTimeout(tick,1500);
}
function setAmb(c){
  const a=$('#amb');if(!a)return;
  if(!c||!glowOn()){a.style.removeProperty('--amb');a.style.removeProperty('--amb2');return}
  a.style.setProperty('--amb',c.amb);a.style.setProperty('--amb2',c.amb2);
}

/* ----- hero trailer: starts muted 2 seconds after a banner shows ----- */
function heroEl(){return $('#hero')}
function heroMovie(){const id=S.heroIds[S.hi];return S.movies.find(m=>m.id===id)}
function heroPos(){return HT.playing?HT.startAt+(Date.now()-HT.since)/1000:0}
function heroStop(){
  clearTimeout(HT.t);clearTimeout(HT.fb);HT.t=HT.fb=null;
  document.querySelectorAll('.hv,.hmute').forEach(x=>x.remove());
  document.querySelectorAll('.slide.vid').forEach(s=>s.classList.remove('vid'));
  const h=heroEl();if(h)h.classList.remove('hasvid');
  HT.playing=false;HT.paused=false;HT.id=null;
}
function heroSchedule(delay,start){
  clearTimeout(HT.t);
  if(!heroOn()||modalOpen||TVM.on||!heroEl())return;
  const m=heroMovie();if(!m||!m.trailer||HT.bad[m.id])return;
  HT.t=setTimeout(()=>heroPlay(m,start||0),delay);
}
function heroPlay(m,start){
  const h=heroEl(),cur=heroMovie();
  if(!h||!cur||cur.id!==m.id||modalOpen||TVM.on||document.hidden)return;
  if(scrollY>h.offsetHeight*.6){HT.t=setTimeout(()=>heroPlay(m,start),1500);return}
  const sl=h.querySelectorAll('.slide')[S.hi];if(!sl)return;
  document.querySelectorAll('.hv').forEach(x=>x.remove());
  const hv=document.createElement('div');hv.className='hv';
  const f=ytIframe(m.trailer,start);hv.appendChild(f);sl.querySelector('.bg').after(hv);
  HT.id=m.id;HT.playing=false;HT.startAt=start||0;
  ytListen(f,1);ytWatch(f,st=>heroState(f,m,st));
  clearTimeout(HT.fb);HT.fb=setTimeout(()=>{if(!HT.playing&&HT.id===m.id){HT.bad[m.id]=1;heroStop()}},9000);
}
function heroState(f,m,st){
  if(HT.id!==m.id)return;
  if(st===1){
    if(HT.playing)return;
    const h=heroEl();if(!h)return;
    HT.playing=true;HT.paused=false;HT.since=Date.now();clearTimeout(HT.fb);
    const hv=h.querySelector('.hv');if(hv)hv.classList.add('on');
    const sl=h.querySelectorAll('.slide')[S.hi];if(sl)sl.classList.add('vid');
    h.classList.add('hasvid');if(HT.sound)ytCmd(f,'unMute');heroBtn();
  } else if(st===0){heroStop();heroGo(S.hi+1)}
  else if(st===-2){HT.bad[m.id]=1;heroStop()}
}
function heroBtn(){
  const h=heroEl();if(!h)return;let b=h.querySelector('.hmute');
  if(!HT.playing){if(b)b.remove();return}
  if(!b){b=document.createElement('button');b.className='rb hmute';b.setAttribute('data-hmute','1');h.appendChild(b)}
  b.innerHTML=HT.sound?'&#128266;':'&#128263;';b.title=HT.sound?'Mute trailer':'Sound on';
}
var _rq=0;
function v7Scroll(){
  _rq=0;const h=heroEl();if(!h)return;
  const y=scrollY,hh=h.offsetHeight||1;
  h.style.setProperty('--py',Math.round(Math.min(y,hh)));
  h.style.setProperty('--hf',(clamp((y-hh*.25)/(hh*.75),0,1)*.85).toFixed(3));
  const away=y>hh*.7,f=h.querySelector('.hv iframe');
  if(HT.playing&&f){
    if(away&&!HT.paused){HT.paused=true;ytCmd(f,'pauseVideo')}
    else if(!away&&HT.paused){HT.paused=false;ytCmd(f,'playVideo')}
  }
}
addEventListener('scroll',()=>{if(!_rq)_rq=requestAnimationFrame(v7Scroll)},{passive:true});
function v7HeroChanged(){
  const m=heroMovie();if(!m||!heroEl())return;
  colorOf(m).then(c=>{V7.base=c;if(!V7.hov)setAmb(c)});
}
/* wrap the existing functions so the new features hook in */
const _hg=heroGo;heroGo=function(i){heroStop();_hg(i);heroSchedule(heroDelay());v7HeroChanged()};
const _sm=showModal;showModal=function(h){heroStop();_sm(h)};
const _cm=closeModal;closeModal=function(){_cm();setTimeout(()=>{if(!modalOpen)heroSchedule(heroDirect()?100:1500)},50)};
const _r7=render;render=function(){_r7();v7After()};
function v7After(){
  v7Scroll();paintCards();crawl();
  const h=heroEl();
  if(!h){heroStop();V7.base=null;if(!V7.hov)setAmb(null);return}
  const wiped=HT.playing&&HT.id&&!document.querySelector('.hv'),m=heroMovie();
  S.heroIds.forEach((id,i)=>{
    const mv=S.movies.find(x=>x.id===id);
    if(mv)colorOf(mv).then(c=>{const sl=document.querySelectorAll('.slide')[i];if(sl)sl.style.setProperty('--sc',c.a60)});
  });
  v7HeroChanged();
  if(wiped&&m&&m.id===HT.id){const pos=heroPos();HT.playing=false;heroSchedule(0,pos)}   /* page was redrawn: carry on where the trailer was */
  else{heroStop();heroSchedule(heroDelay())}
}
document.addEventListener('visibilitychange',()=>{if(document.hidden)heroStop();else heroSchedule(heroDirect()?100:1500)});

/* ----- details page + hover preview take the poster color ----- */
const _od=openDetails;
openDetails=function(id,mo,tr){
  _od(id,mo,tr);V7.detail=id;
  const m=S.movies.find(x=>x.id===id);if(!m||!glowOn())return;
  const c=colorNow(m);
  if(c)tintModal(c,true);
  else colorOf(m).then(c=>{if(V7.detail===id&&modalOpen&&document.querySelector('.mhead'))tintModal(c,false)});
};
function tintModal(c,sync){
  const md=document.querySelector('.modal'),mb=$('#mb');if(!md||!mb||md.dataset.t)return;
  md.dataset.t='1';const set=(k,v)=>md.style.setProperty(k,v);
  set('--ac',c.accent);set('--grad','linear-gradient(135deg,'+c.accent2+','+c.accent+')');set('--s1',c.deep);set('--s2',c.mid);set('--line',c.line);set('--glow',c.glow);
  md.classList.add('tinted');if(sync)md.classList.add('fx');
  mb.style.setProperty('--a1',c.a40);mb.style.setProperty('--a2',c.amb2);mb.classList.add('tinted');
}
const _pvShow=pvShow;
pvShow=function(el){
  _pvShow(el);
  const m=S.movies.find(x=>x.id===el.dataset.id);if(!m||!glowOn())return;
  colorOf(m).then(c=>{const p=$('#pv');if(p&&PV.id===m.id){if(c.deep&&CSS.supports('color',c.deep))p.style.setProperty('--s1',c.deep);if(c.accent&&CSS.supports('color',c.accent))p.style.setProperty('--ac',c.accent);p.style.boxShadow='0 24px 70px #000,0 0 0 1px '+c.a40+',0 0 60px -10px '+c.glow}});
};
/* page glow follows the poster you point at */
document.addEventListener('mouseover',e=>{
  if(!glowOn()||modalOpen||TVM.on)return;
  const c=e.target.closest&&e.target.closest('.card');if(!c)return;
  const id=c.dataset.id;clearTimeout(V7.ht);
  if(V7.hov===id)return;
  V7.ht=setTimeout(()=>{const m=S.movies.find(x=>x.id===id);if(m)colorOf(m).then(col=>{V7.hov=id;setAmb(col)})},180);
});
document.addEventListener('mouseout',e=>{
  const src=e.target.closest&&e.target.closest('.card,#pv');if(!src)return;
  const to=e.relatedTarget&&e.relatedTarget.closest?e.relatedTarget.closest('.card,#pv'):null;
  if(to)return;
  clearTimeout(V7.ht);V7.ht=setTimeout(()=>{V7.hov=null;setAmb(V7.base)},450);
});
document.addEventListener('click',e=>{
  if(!e.target.closest)return;
  if(e.target.closest('[data-hmute]')){
    HT.sound=!HT.sound;const f=document.querySelector('.hv iframe');if(f)ytCmd(f,HT.sound?'unMute':'mute');heroBtn();
  }
});
/* ----- settings switches ----- */
function v7Opts(){
  const row=(id,on,t)=>`<label class="hint" style="display:flex;gap:8px;align-items:center"><input type="checkbox" id="${id}" ${on?'checked':''}> ${t}</label>`;
  return row('v7direct',heroDirect(),'Home banner plays the trailer directly, muted (movies without a trailer show the normal banner; needs internet)')
   +row('v7hero',lsOn('ml_hero',false),'Banner plays a muted trailer after 2 seconds (only used when the switch above is off)')
   +row('v7glow',glowOn(),'Page and details glow in the colors of the poster')
   +row('v7tvtr',tvTrOn(),'TV mode plays a muted trailer behind the movie you rest on');
}
document.addEventListener('change',e=>{
  const id=e.target.id;if(id!=='v7hero'&&id!=='v7direct'&&id!=='v7glow'&&id!=='v7tvtr')return;
  const k={v7hero:'ml_hero',v7direct:'ml_herodirect',v7glow:'ml_glow',v7tvtr:'ml_tvtr'}[id];
  try{localStorage.setItem(k,e.target.checked?'1':'0')}catch(x){}
  if(id==='v7hero'||id==='v7direct'){if(heroOn())heroSchedule(heroDelay());else heroStop()}
  if(id==='v7glow')setAmb(V7.base);
  toast('Saved');
});

/* ===================== v8: immersive + playful extras ===================== */
(function(){
const mv=id=>S.movies.find(x=>x.id===id);
const ls=(k,d)=>{try{const v=localStorage.getItem(k);return v===null?d:v==='1'}catch(e){return d}};
const lset=(k,v)=>{try{localStorage.setItem(k,v?'1':'0')}catch(e){}};
const hash=s=>{let h=0;for(const c of String(s))h=(h*31+c.charCodeAt(0))>>>0;return h};
const MON=['JAN','FEB','MAR','APR','MAY','JUN','JUL','AUG','SEP','OCT','NOV','DEC'];
const pimg=m=>m.poster?`<img loading="lazy" src="/img/p/${m.id}?v=${m.v}" alt="" onerror="this.remove()">`:`<span class="nop">${esc(m.title)}</span>`;
function hsl3(m){try{const v=localStorage.getItem('ml_c_'+ckey(m));if(v){const p=v.split(',').map(Number);if(p.length===3&&p.every(isFinite))return p}}catch(e){}return null}
let SPOT=ls('ml_spot',true),IDLE=ls('ml_idle',true);

const CSS=`
.xg{display:grid;grid-template-columns:repeat(auto-fill,minmax(190px,1fr));gap:10px}
.xb{text-align:left;background:var(--s2);border:1px solid var(--line);border-radius:8px;color:#def;padding:14px;cursor:pointer;display:flex;flex-direction:column;gap:3px;transition:transform .2s,border-color .2s;font:inherit}
.xb:hover{transform:translateY(-3px);border-color:var(--ac)}.xb span{font-size:22px}.xb b{font-size:15px;color:#fff}.xb small{color:var(--mute);font-size:12px}
.xt{margin-top:18px;display:flex;gap:20px;flex-wrap:wrap;color:var(--mute);font-size:13px}.xt label{display:flex;gap:6px;align-items:center;cursor:pointer}
#spot{position:fixed;inset:0;z-index:-1;pointer-events:none}
#spot i{position:absolute;inset:0;background-size:cover;background-position:center 20%;opacity:0;transition:opacity 1.4s ease;filter:brightness(.4) saturate(.9)}
#spot i.on{opacity:1}
#spot b{position:absolute;inset:0;background:linear-gradient(180deg,color-mix(in srgb,var(--bg) 80%,transparent),color-mix(in srgb,var(--bg) 60%,transparent) 40%,color-mix(in srgb,var(--bg) 93%,transparent))}
#wall{position:fixed;inset:0;z-index:90;background:#0a0d10;display:none;overflow:hidden}
#wall.on{display:block;animation:fade .4s}
.wcols{position:absolute;inset:-14% -6%;display:flex;gap:10px;align-items:flex-start;transform:rotate(-5deg) scale(1.1)}
.wc{flex:1;display:flex;flex-direction:column;gap:10px;animation:wdrift linear infinite;will-change:transform}
.wc:hover{animation-play-state:paused}
@keyframes wdrift{to{transform:translateY(-50%)}}
.wt{flex:none;aspect-ratio:2/3;border-radius:4px;overflow:hidden;cursor:pointer;background:var(--s1);transition:transform .3s,filter .3s,box-shadow .3s}
.wt img{width:100%;height:100%;object-fit:cover;display:block}
#wall:hover .wt{filter:brightness(.5)}
.wt:hover{transform:scale(1.22);filter:none!important;position:relative;z-index:9;box-shadow:0 14px 50px #000,0 0 0 2px var(--ac)}
.wx{position:absolute;top:18px;right:22px;z-index:20;background:#000a;color:#fff;border:1px solid #567;border-radius:3px;padding:8px 16px;cursor:pointer;font-weight:700;letter-spacing:.8px}
.wh{position:absolute;bottom:14px;left:0;right:0;text-align:center;z-index:20;color:var(--mute);font-size:12px;pointer-events:none;text-shadow:0 0 6px #000}
.nop{font-size:11px;color:var(--mute);padding:6px;text-align:center;line-height:1.3}
.fsw{padding:0 4% 40px}
.fsm{font:700 12px/1 monospace;letter-spacing:3px;color:#ff9a3c;margin:28px 0 8px}
.fs{display:flex;gap:8px;overflow-x:auto;padding:28px 18px;background-color:#0b0b0c;border-radius:4px;scrollbar-width:thin;
 background-image:repeating-linear-gradient(90deg,transparent 0 10px,#d9d2bd 10px 22px,transparent 22px 32px),repeating-linear-gradient(90deg,transparent 0 10px,#d9d2bd 10px 22px,transparent 22px 32px);
 background-size:32px 10px,32px 10px;background-position:0 8px,0 calc(100% - 8px);background-repeat:repeat-x,repeat-x;background-attachment:local,local}
.ff{flex:none;width:150px;position:relative;transition:transform .2s}.ff:hover{transform:translateY(-4px)}
.fp{aspect-ratio:2/3;background:var(--s1);border:3px solid #1a1a1a;box-shadow:0 0 0 1px #333;overflow:hidden;cursor:pointer;display:flex;align-items:center;justify-content:center}
.fp img{width:100%;height:100%;object-fit:cover;display:block}
.fd{font:700 13px/1 "Courier New",monospace;color:#ff8a1f;text-shadow:0 0 6px #ff6a0080;text-align:center;margin-top:8px;letter-spacing:1px;cursor:pointer}
.fst{color:var(--ac);font-size:11px;text-align:center;min-height:14px;margin-top:3px}
.ffx{position:absolute;top:6px;right:6px;background:#000c;color:#fff;border-radius:50%;width:20px;height:20px;font-size:10px;display:none;align-items:center;justify-content:center;cursor:pointer}
.ff:hover .ffx{display:flex}
.msw{display:inline-block;width:12px;height:12px;border-radius:50%;margin-left:10px;vertical-align:middle}
.tw{margin:12px 4%;background:var(--s1);border-radius:8px;padding:10px}
.tsv{width:100%;height:auto;display:block}.td{cursor:pointer;transition:r .15s}.td:hover{stroke:#fff;stroke-width:2}
#ttip{position:fixed;z-index:400;pointer-events:none;background:#000d;color:#fff;font-size:12px;padding:5px 9px;border-radius:4px;display:none}
.tchs{display:flex;gap:10px;flex-wrap:wrap;margin:6px 4% 30px}.tch{background:var(--s2);border-radius:6px;padding:9px 14px;font-size:13px;color:#def}.tch b{color:var(--ac)}
.fqw{position:relative;width:100%;aspect-ratio:16/9;overflow:hidden;border-radius:8px;background:#000;margin:12px 0}
.fqimg{position:absolute;inset:-6%;background-repeat:no-repeat;transition:filter 1.2s linear,background-size 1.2s linear}
.fqp{position:absolute;right:10px;top:10px;background:#000b;color:var(--ac);font:700 14px monospace;padding:4px 10px;border-radius:4px}
.rlw{position:relative;overflow:hidden;height:196px;background:#0d1114;border-radius:8px;margin:12px 0;box-shadow:inset 0 0 40px #000}
.rlw::before,.rlw::after{content:"";position:absolute;top:0;bottom:0;width:90px;z-index:2;pointer-events:none}
.rlw::before{left:0;background:linear-gradient(90deg,#0d1114,transparent)}.rlw::after{right:0;background:linear-gradient(-90deg,#0d1114,transparent)}
.rlt{display:flex;gap:8px;position:absolute;left:0;top:10px;will-change:transform}
.rlc{flex:none;width:118px;height:177px;border-radius:4px;overflow:hidden;background:var(--s2);display:flex;align-items:center;justify-content:center;text-align:center;font-size:12px;padding:0}
.rlc img{width:100%;height:100%;object-fit:cover}
.rlm{position:absolute;left:50%;top:0;bottom:0;width:3px;margin-left:-1.5px;background:#ff8000;z-index:3;box-shadow:0 0 12px #ff8000}
.dfp{display:flex;align-items:center;gap:14px;justify-content:center;margin:10px 0;flex-wrap:wrap}
.dfm{width:170px;cursor:pointer;text-align:center}.dfm img{width:100%;aspect-ratio:2/3;object-fit:cover;border-radius:4px;box-shadow:0 8px 24px #000a}
.dfm b{display:block;margin-top:8px;color:#fff;font-size:14px}.dfm small{color:var(--mute)}
.dfx{font-size:34px;color:var(--ac);font-weight:900}.dfl{text-align:center;font-size:17px;color:#fff;margin:12px 0 4px}.dfl b{color:#ff8000}
.sxc{display:flex;flex-wrap:wrap;align-items:center;gap:8px;margin-top:16px}
.sxf{width:104px;text-align:center;font-size:12px;color:#def;cursor:pointer}.sxf img{width:100%;aspect-ratio:2/3;object-fit:cover;border-radius:4px;display:block;margin-bottom:5px}
.sxv{background:var(--s2);border-radius:14px;padding:5px 11px;font-size:12px;color:var(--mute)}.sxv b{color:var(--ac)}
.tkdr{margin:10px 4% 40px;padding:26px;border-radius:12px;background:linear-gradient(180deg,#1a120c,#2a1c12);box-shadow:inset 0 10px 40px #000c,inset 0 0 0 3px #3b2a1a;display:grid;grid-template-columns:repeat(auto-fill,minmax(320px,1fr));gap:20px 16px;justify-items:center}
.tk{display:flex;position:relative;width:340px;max-width:100%;background:#f1e6c8;color:#2a1d10;border-radius:6px;cursor:pointer;box-shadow:0 6px 18px #0009;transition:transform .2s;--dbg:#1a120c}
.tk:hover{transform:translateY(-4px) rotate(-1deg)!important}
.tkm{flex:1;padding:12px 14px;border-right:2px dashed #2a1d1070;border-left:9px solid var(--tc);min-width:0}
.tkm small{font:700 9px/1 monospace;letter-spacing:2px;color:#8a6a3a}
.tkm b{display:block;font:900 16px/1.15 Georgia,serif;text-transform:uppercase;margin:6px 0 4px;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}
.tkm span,.tkm i{display:block;font:600 11px/1.5 monospace;font-style:normal}
.tks{width:64px;display:flex;flex-direction:column;align-items:center;justify-content:center;font:700 10px monospace;gap:2px;padding:6px;transform-origin:top center}.tks b{font-size:18px}
.tk::before,.tk::after{content:"";position:absolute;right:57px;width:14px;height:14px;border-radius:50%;background:var(--dbg)}
.tk::before{top:-7px}.tk::after{bottom:-7px}
.stubpop{position:fixed;right:24px;bottom:24px;z-index:300;--dbg:#14181c;animation:stin .55s cubic-bezier(.2,.9,.3,1.2) both}
.stubpop.tear .tks{animation:tear .7s ease-in forwards}
.stubpop.out{animation:stout .8s ease-in forwards}
@keyframes stin{from{transform:translateX(120%) rotate(8deg);opacity:0}to{transform:none;opacity:1}}
@keyframes tear{to{transform:translateY(60px) rotate(24deg);opacity:0}}
@keyframes stout{to{transform:translate(60px,160px) scale(.5) rotate(10deg);opacity:0}}
`;
const stEl=document.createElement('style');stEl.textContent=CSS;document.head.appendChild(stEl);
document.body.insertAdjacentHTML('beforeend','<div id="wall"></div><div id="ttip"></div>');
document.body.insertAdjacentHTML('afterbegin','<div id="spot"><i></i><i></i><b></b></div>');

/* ---------- sound (synthesised, off by default) ---------- */
const SND={on:ls('ml_snd',false),ctx:null};
function ac(){if(!SND.ctx){try{SND.ctx=new (window.AudioContext||window.webkitAudioContext)()}catch(e){}}if(SND.ctx&&SND.ctx.state==='suspended')SND.ctx.resume();return SND.ctx}
function noise(dur,fq,q,gain,type,sweep){const c=ac();if(!c)return;const n=Math.floor(c.sampleRate*dur),b=c.createBuffer(1,n,c.sampleRate),d=b.getChannelData(0);
  for(let i=0;i<n;i++)d[i]=(Math.random()*2-1)*(1-i/n);
  const s=c.createBufferSource();s.buffer=b;const f=c.createBiquadFilter();f.type=type||'bandpass';f.frequency.value=fq;f.Q.value=q||1;
  if(sweep)f.frequency.exponentialRampToValueAtTime(sweep,c.currentTime+dur);
  const g=c.createGain();g.gain.value=gain;s.connect(f);f.connect(g);g.connect(c.destination);s.start()}
function thump(fq,dur,gain){const c=ac();if(!c)return;const o=c.createOscillator(),g=c.createGain();o.frequency.setValueAtTime(fq,c.currentTime);o.frequency.exponentialRampToValueAtTime(40,c.currentTime+dur);
  g.gain.setValueAtTime(gain,c.currentTime);g.gain.exponentialRampToValueAtTime(.001,c.currentTime+dur);o.connect(g);g.connect(c.destination);o.start();o.stop(c.currentTime+dur)}
const sfx={click(){noise(.05,2500,.8,.25);thump(130,.09,.2)},page(){noise(.3,1800,.6,.12,'bandpass',500)},tick(){noise(.025,3500,2,.18)},tear(){noise(.4,3000,.5,.22,'highpass')},
  win(){[523,659,784].forEach((f,i)=>setTimeout(()=>{const c=ac();if(!c)return;const o=c.createOscillator(),g=c.createGain();o.type='triangle';o.frequency.value=f;g.gain.setValueAtTime(.12,c.currentTime);g.gain.exponentialRampToValueAtTime(.001,c.currentTime+.35);o.connect(g);g.connect(c.destination);o.start();o.stop(c.currentTime+.36)},i*90))}};
function snd(n){if(SND.on&&sfx[n])try{sfx[n]()}catch(e){}}
document.querySelectorAll('.tab').forEach(t=>t.addEventListener('click',()=>snd('page')));
const _sm8=showModal;showModal=function(h){_sm8(h);snd('click')};

/* ---------- nav buttons ---------- */
$('#gear').insertAdjacentHTML('beforebegin','<button class="icon" id="sbtn" title="Sound effects">'+(SND.on?'&#128266;':'&#128263;')+'</button><button class="icon" id="xbtn" title="Extras: wall, roulette, double feature...">&#10022;</button>');
$('#xbtn').addEventListener('click',()=>openExtras());
$('#sbtn').addEventListener('click',()=>{SND.on=!SND.on;lset('ml_snd',SND.on);$('#sbtn').innerHTML=SND.on?'&#128266;':'&#128263;';snd('click');toast(SND.on?'Sound effects on':'Sound effects off')});

function goView(v){closeModal();S.view=v;S.q='';S.person='';$('#q').value='';document.querySelectorAll('.tab').forEach(x=>x.classList.remove('on'));render();scrollTo(0,0)}
function openExtras(){
  const n=diaryAll().length,b=(x,i,t,s)=>`<button class="xb" data-x="${x}"><span>${i}</span><b>${t}</b><small>${s}</small></button>`;
  showModal(`<button class="x" data-act="close">&#10005;</button><div class="setm"><h2>Extras</h2><div class="xg">
   ${b('wall','&#9638;','Poster wall','A drifting mosaic of every poster')}
   ${b('roulette','&#127920;','Roulette','Spin a reel and land on tonight\'s film')}
   ${b('double','&#127902;','Double feature','Two films that pair well, with timing')}
   ${b('degrees','&#128279;','Six degrees of cast','Link two films through actors')}
   ${b('v:taste','&#10024;','Taste map','Your films by year and rating')}
   ${b('v:mood','&#127912;','Colour moods','Browse by poster colour')}
   ${b('v:frame','&#127916;','Guess the frame','Blurred backdrop quiz')}
   ${b('v:tickets','&#127903;','Ticket drawer',n+' stub'+(n===1?'':'s'))}
   ${window.__v10btns?window.__v10btns(b):''}
   </div><div class="xt"><label><input type="checkbox" id="xs_sound" ${SND.on?'checked':''}> Sound effects</label><label><input type="checkbox" id="xs_spot" ${SPOT?'checked':''}> Backdrop spotlight</label><label><input type="checkbox" id="xs_idle" ${IDLE?'checked':''}> Poster wall after 5 min idle</label></div>${window.__v10look?window.__v10look():''}</div>`);
}

/* ---------- poster wall ---------- */
const WALL={on:false};
function wallOpen(){
  const ms=shuf(S.movies.filter(m=>m.poster));if(!ms.length){toast('No posters yet');return}
  const cols=Math.max(4,Math.round(innerWidth/150));let h='';
  for(let k=0;k<cols;k++){
    let l=ms.filter((_,i)=>i%cols===k);if(!l.length)l=ms;while(l.length<10)l=l.concat(l);
    const tiles=l.concat(l).map(m=>`<div class="wt" data-info="${m.id}" title="${esc(m.title)}"><img loading="lazy" src="/img/p/${m.id}?v=${m.v}" alt=""></div>`).join('');
    h+=`<div class="wc" style="animation-duration:${110+(k*37)%70}s;animation-delay:-${(k*29)%90}s;${k%2?'animation-direction:reverse':''}">${tiles}</div>`;
  }
  const w=$('#wall');w.innerHTML=`<div class="wcols">${h}</div><button class="wx" data-x="wallx">&#10005; Close</button><div class="wh">Hover a poster to bring it forward &middot; click to open &middot; Esc to close</div>`;
  w.classList.add('on');document.body.classList.add('lock');WALL.on=true;spOff();
}
function wallClose(){const w=$('#wall');w.classList.remove('on');w.innerHTML='';WALL.on=false;if(!modalOpen)document.body.classList.remove('lock')}
document.addEventListener('keydown',e=>{if(e.key==='Escape'&&WALL.on&&!modalOpen)wallClose()});
let idleT=Date.now();['mousemove','keydown','mousedown','wheel','touchstart'].forEach(ev=>addEventListener(ev,()=>{idleT=Date.now()},{passive:true}));
setInterval(()=>{if(IDLE&&!WALL.on&&!modalOpen&&!TVM.on&&!document.hidden&&S.movies.length&&Date.now()-idleT>300000)wallOpen()},10000);

/* ---------- backdrop spotlight ---------- */
let spI=0,spT=0,spId=null;
function spOff(){clearTimeout(spT);document.querySelectorAll('#spot i').forEach(i=>i.classList.remove('on'));spId=null}
document.addEventListener('mouseover',e=>{
  if(!SPOT||modalOpen||WALL.on||TVM.on)return;
  const c=e.target.closest&&e.target.closest('.card');if(!c)return;
  const id=c.dataset.id;if(id===spId)return;clearTimeout(spT);
  spT=setTimeout(()=>{const m=mv(id);if(!m||!m.backdrop)return;const els=document.querySelectorAll('#spot i');spI^=1;
    const u=`/img/b/${m.id}?v=${m.v}`,im=new Image();im.onload=()=>{els[spI].style.backgroundImage=`url(${u})`;els[spI].classList.add('on');els[spI^1].classList.remove('on');spId=id};im.src=u},320);
});
document.addEventListener('mouseout',e=>{
  const c=e.target.closest&&e.target.closest('.card');if(!c)return;
  if(e.relatedTarget&&e.relatedTarget.closest&&e.relatedTarget.closest('.card'))return;
  clearTimeout(spT);spT=setTimeout(spOff,1200);
});

/* ---------- diary as film strip ---------- */
const _dv=diaryView;
diaryView=function(list){
  if(S.dmode==='table')return _dv(list);
  const E=diaryEntries(list),yrs=[...new Set(E.map(e=>e.d.slice(0,4)))].sort().reverse(),y=yrs.includes(S.dy)?S.dy:'',F=y?E.filter(e=>e.d.startsWith(y)):E;
  const undated=list.filter(m=>m.watched&&!(m.diary||[]).length).length;
  let h=`<div class="bar"><h2>Diary</h2>${yrs.length?`<select id="dyear"><option value="">All years</option>${yrs.map(v=>`<option ${v===y?'selected':''}>${v}</option>`).join('')}</select>`:''}
   <button class="btn r s" data-act="logopen">+ Log a film</button><button class="btn g s" data-x="dmode">Show as table</button><a class="btn g s" href="/api/export/letterboxd" download="letterboxd-import.csv">Export to Letterboxd</a><span style="color:#9ab;font-size:13px">${F.length} entries</span></div><div class="fsw">`;
  if(!F.length)return h+`<div class="note" style="margin-top:24px">Your diary is empty. Click "+ Log a film", or open any film and log the day you watched it.</div></div>`;
  let cur='',buf=[];
  const flush=()=>{if(buf.length){h+=`<div class="fsm">${MFULL[+cur.slice(5,7)-1]} ${cur.slice(0,4)}</div><div class="fs">${buf.join('')}</div>`;buf=[]}};
  F.forEach(e=>{const k=e.d.slice(0,7);if(k!==cur){flush();cur=k}
    buf.push(`<div class="ff"><div class="fp" data-info="${e.m.id}" title="${esc(e.m.title)}">${pimg(e.m)}</div><div class="fd" data-info="${e.m.id}">${+e.d.slice(8,10)} ${MON[+e.d.slice(5,7)-1]} '${e.d.slice(2,4)}${e.rw?' &#8635;':''}</div><div class="fst">${hs(e.m.my_rating)||'&nbsp;'}</div><span class="ffx" data-act="ddel" data-id="${e.m.id}" data-i="${e.i}" title="Remove">&#10005;</span></div>`)});
  flush();
  if(undated)h+=`<div class="hint" style="margin-top:14px">${undated} watched film${undated===1?'':'s'} ${undated===1?'has':'have'} no diary date yet. Open one and use "Log watch" to add when you saw it.</div>`;
  return h+'</div>';
};

/* ---------- colour moods ---------- */
const MOODS=[
 ['Red','#e5383b',(h,s,l)=>s>=.3&&(h<14||h>=346)],
 ['Orange & gold','#ff8000',(h,s,l)=>s>=.3&&h>=14&&h<62],
 ['Green','#00e054',(h,s,l)=>s>=.25&&h>=62&&h<170],
 ['Blue & moody','#2d6fb5',(h,s,l)=>s>=.12&&h>=170&&h<260&&(l<.45||s<.5)],
 ['Bright blue','#40bcf4',(h,s,l)=>s>=.5&&h>=170&&h<260&&l>=.45],
 ['Purple & pink','#b05cff',(h,s,l)=>s>=.3&&h>=260&&h<346],
 ['Steel & monochrome','#8899aa',(h,s,l)=>s<.2],
 ['Muted tones','#a89f8c',()=>true]];
function moodView(list){
  const bk=MOODS.map(()=>[]);let have=0;
  list.forEach(m=>{const p=hsl3(m);if(!p)return;have++;bk[MOODS.findIndex(d=>d[2](p[0],p[1],p[2]))].push(m)});
  const need=list.filter(m=>m.poster||m.backdrop).length;
  let h=`<div class="bar"><h2>Colour moods</h2><span style="color:#9ab;font-size:14px">${have} of ${need} posters read</span></div>`;
  if(have<need)h+=`<div class="note" style="margin:16px 4% 0">Reading poster colours in the background. This happens once and fills in as it goes.</div>`;
  bk.forEach((l,i)=>{if(l.length)h+=rowHtml(MOODS[i][0],l.sort((a,b)=>b.rating-a.rating).slice(0,40),0,`<i class="msw" style="background:${MOODS[i][1]}"></i>`)});
  return h;
}
let ML=false;
function moodLearn(){
  if(ML)return;const miss=S.movies.filter(m=>(m.poster||m.backdrop)&&!hsl3(m));if(!miss.length)return;ML=true;let k=0,n=0;
  const step=()=>{
    if(S.view!=='mood'||document.hidden){ML=false;return}
    const b=miss.slice(k,k+12);k+=12;
    if(!b.length){ML=false;render();return}
    Promise.all(b.map(colorOf)).then(()=>{if(++n%4===0&&S.view==='mood')render();setTimeout(step,60)});
  };step();
}

/* ---------- taste map ---------- */
const TS={mode:'tmdb',watched:false};
function tasteView(list){
  const mine=TS.mode==='mine';let L=list.filter(m=>m.year&&(mine?m.my_rating>0:m.rating>0));if(TS.watched)L=L.filter(m=>m.watched);
  const head=`<div class="bar"><h2>Taste map</h2><button class="btn g s" data-x="tmode">Rating: ${mine?'My stars':'TMDB'}</button><button class="btn g s" data-x="twatch">${TS.watched?'Watched only':'All films'}</button><span style="color:#9ab;font-size:13px">${L.length} films &middot; dot colour = poster colour &middot; white ring = watched &middot; click a dot to open</span></div>`;
  if(L.length<3)return head+`<div class="note" style="margin:24px 4%">${mine?'Rate a few films with stars (open a film) and they appear here.':'Not enough films with a year and rating yet.'}</div>`;
  const ys=L.map(m=>m.year),y0=Math.floor(Math.min(...ys)/5)*5,y1=Math.max(Math.ceil(Math.max(...ys)/5)*5,y0+5);
  const rv=m=>mine?m.my_rating:m.rating,rmax=mine?5.4:10,rmin=mine?.4:Math.max(0,Math.floor(Math.min(...L.map(rv)))-1);
  const W=1000,H=520,ml=48,mr=20,mt=20,mb=40,X=y=>ml+(y-y0)/(y1-y0)*(W-ml-mr),Y=r=>mt+(1-(r-rmin)/(rmax-rmin))*(H-mt-mb);
  let g='';
  for(let y=Math.ceil(y0/10)*10;y<=y1;y+=10)g+=`<line x1="${X(y)}" x2="${X(y)}" y1="${mt}" y2="${H-mb}" stroke="#2c3440"/><text x="${X(y)}" y="${H-14}" fill="#789" font-size="12" text-anchor="middle">${y}</text>`;
  for(let r=Math.ceil(rmin);r<=Math.floor(rmax);r++)g+=`<line x1="${ml}" x2="${W-mr}" y1="${Y(r)}" y2="${Y(r)}" stroke="#2c3440"/><text x="${ml-8}" y="${Y(r)+4}" fill="#789" font-size="12" text-anchor="end">${mine?'\u2605'.repeat(r):r}</text>`;
  const D=L.map(m=>{const p=hsl3(m),hh=p?p[0]:hue(m.title),s=p?Math.max(35,Math.min(90,p[1]*100)):55,hv=hash(m.id);
    return{m,x:X(m.year+((hv%61)/60-.5)*.7),y:Y(rv(m)+(mine?((hash(m.id+'y')%61)/60-.5)*.5:0)),c:`hsl(${Math.round(hh)} ${Math.round(s)}% 60%)`}});
  const svg=`<svg class="tsv" viewBox="0 0 ${W} ${H}"><defs><filter id="tbl"><feGaussianBlur stdDeviation="14"/></filter></defs>${g}
   <g filter="url(#tbl)">${D.map(d=>`<circle cx="${d.x.toFixed(1)}" cy="${d.y.toFixed(1)}" r="24" fill="${d.c}" opacity=".3"/>`).join('')}</g>
   <g>${D.map(d=>`<circle class="td" data-id="${d.m.id}" data-t="${esc(d.m.title)} (${d.m.year}) ${mine?'\u2605'.repeat(d.m.my_rating):'\u2605 '+d.m.rating.toFixed(1)}" cx="${d.x.toFixed(1)}" cy="${d.y.toFixed(1)}" r="${d.m.watched?6:4.2}" fill="${d.c}" fill-opacity=".85" stroke="${d.m.watched?'#fff':'none'}" stroke-width="1.2"/>`).join('')}</g></svg>`;
  const dc={};L.forEach(m=>{const d=Math.floor(m.year/10)*10;dc[d]=(dc[d]||0)+1});const td=Object.entries(dc).sort((a,b)=>b[1]-a[1])[0];
  const gc={};L.forEach(m=>m.genres.forEach(x=>gc[x]=(gc[x]||0)+1));const tg=Object.entries(gc).sort((a,b)=>b[1]-a[1])[0];
  const avg=L.reduce((a,m)=>a+rv(m),0)/L.length;
  return head+`<div class="tw">${svg}</div><div class="tchs"><div class="tch">Busiest decade: <b>${td[0]}s</b> (${td[1]} films)</div>${tg?`<div class="tch">Most common genre: <b>${esc(tg[0])}</b></div>`:''}<div class="tch">Average ${mine?'of your stars':'rating'}: <b>${avg.toFixed(1)}</b></div></div>`;
}
const tip=$('#ttip');
document.addEventListener('mouseover',e=>{const d=e.target.closest&&e.target.closest('.td');if(d){tip.textContent=d.dataset.t;tip.style.display='block'}});
document.addEventListener('mousemove',e=>{if(tip.style.display==='block'){tip.style.left=(e.clientX+14)+'px';tip.style.top=(e.clientY+14)+'px'}});
document.addEventListener('mouseout',e=>{if(e.target.closest&&e.target.closest('.td'))tip.style.display='none'});

/* ---------- guess the frame ---------- */
const FQ={qs:[],i:0,score:0,step:0,ans:false,res:null,over:false,wrong:[],t:null};
const fqPts=()=>Math.max(10,100-FQ.step*10-FQ.wrong.length*20);
function fqStyle(q){const z=Math.max(100,620-FQ.step*(520/9)),bl=Math.max(0,30-FQ.step*(30/9));
  return `background-image:url(/img/b/${q.m.id}?v=${q.m.v});background-size:${z.toFixed(0)}%;background-position:${q.fx.toFixed(0)}% ${q.fy.toFixed(0)}%;filter:blur(${bl.toFixed(1)}px)`}
function fqRound(){FQ.step=0;FQ.ans=false;FQ.res=null;FQ.wrong=[]}
function fqNew(){
  const L=S.movies.filter(m=>m.backdrop&&m.status==='ok');if(L.length<6){toast('Need at least 6 films with backdrops');return}
  FQ.qs=shuf(L).slice(0,5).map(m=>({m,o:shuf([m,...shuf(L.filter(x=>x.id!==m.id)).slice(0,3)]),fx:20+Math.random()*60,fy:20+Math.random()*60}));
  FQ.i=0;FQ.score=0;FQ.over=false;fqRound();render();
}
function fqAnswer(i){
  const q=FQ.qs[FQ.i];if(!q||FQ.ans)return;
  if(q.o[i].id===q.m.id){FQ.res=fqPts();FQ.score+=FQ.res;FQ.ans=true;FQ.step=9;snd('win')}
  else{FQ.wrong.push(i);snd('tick');if(FQ.wrong.length>=3){FQ.ans=true;FQ.res=0;FQ.step=9}}
  render();
}
function fqNext(){FQ.i++;if(FQ.i>=FQ.qs.length)FQ.over=true;else fqRound();render()}
function frameView(list){
  let h=`<div class="bar"><h2>Guess the frame</h2></div>`;
  if(!FQ.qs.length||FQ.over){
    if(FQ.over)return h+`<div class="qz"><div class="qp">Finished</div><div class="qscore">${FQ.score} / ${FQ.qs.length*100}</div><h2>${FQ.score>=400?'You really know your frames.':FQ.score>=250?'Sharp eyes.':'Keep squinting.'}</h2><button class="btn r" data-x="fqstart">Play again</button></div>`;
    const ok=list.filter(m=>m.backdrop&&m.status==='ok').length>=6;
    return h+`<div class="qz"><p style="color:#9ab;line-height:1.6">A zoomed, blurred crop of a film's backdrop slowly sharpens. Guess early for up to 100 points. Each wrong guess costs 20.</p>${ok?'<button class="btn r" data-x="fqstart">Start</button>':'<div class="note">You need at least 6 films with backdrops. Let details finish downloading first.</div>'}</div>`;
  }
  const q=FQ.qs[FQ.i];
  return h+`<div class="qz"><div class="qp">Round ${FQ.i+1} of ${FQ.qs.length} &nbsp;&bull;&nbsp; Score ${FQ.score}</div>
   <div class="fqw"><div class="fqimg" id="fqimg" style="${fqStyle(q)}"></div><div class="fqp" id="fqpts">${FQ.ans?(FQ.res?'+'+FQ.res:'Missed'):fqPts()+' pts'}</div></div>
   ${q.o.map((m,i)=>`<button class="qo${FQ.ans?(m.id===q.m.id?' ok':FQ.wrong.includes(i)?' no':''):FQ.wrong.includes(i)?' no':''}" data-x="fqans" data-i="${i}" ${FQ.ans||FQ.wrong.includes(i)?'disabled':''}>${esc(m.title)}${m.year?' ('+m.year+')':''}</button>`).join('')}
   ${FQ.ans?`<button class="btn r" data-x="fqnext">${FQ.i+1>=FQ.qs.length?'See score':'Next'}</button>`:''}</div>`;
}
function fqStart(){
  clearInterval(FQ.t);if(!FQ.qs.length||FQ.over)return;
  FQ.t=setInterval(()=>{const el=$('#fqimg');if(!el||S.view!=='frame'){clearInterval(FQ.t);return}
    if(FQ.ans||modalOpen||FQ.step>=9)return;FQ.step++;el.setAttribute('style',fqStyle(FQ.qs[FQ.i]));const p=$('#fqpts');if(p)p.textContent=fqPts()+' pts'},1300);
}

/* ---------- ticket stubs ---------- */
function diaryAll(){const o=[];S.movies.forEach(m=>(m.diary||[]).forEach(e=>o.push({m,d:e.d,rw:e.rw})));return o.sort((a,b)=>b.d.localeCompare(a.d)||a.m.title.localeCompare(b.m.title))}
const seat=(m,d)=>{const h=hash(m.id+d);return 'ROW '+String.fromCharCode(65+h%12)+' &middot; SEAT '+(1+(h>>4)%24)};
function tkHtml(m,d,rw,i,attr,rot){
  const p=hsl3(m),c=p?`hsl(${Math.round(p[0])} 65% 48%)`:`hsl(${hue(m.title)} 60% 48%)`,dd=d.split('-');
  return `<div class="tk" ${attr||'data-info="'+m.id+'"'} style="--tc:${c};${rot?'transform:rotate('+rot+'deg)':''}"><div class="tkm"><small>ADMIT ONE &middot; CINEMA</small><b>${esc(m.title)}</b><span>${dd[2]} ${MON[+dd[1]-1]} ${dd[0]}${rw?' &middot; REWATCH':''}</span><i>${seat(m,d)}</i></div><div class="tks"><span>No.</span><b>${String(i).padStart(4,'0')}</b></div></div>`;
}
function ticketView(list){
  const E=diaryAll(),n=E.length;
  let h=`<div class="bar"><h2>Ticket drawer</h2><span style="color:#9ab;font-size:14px">${n} stub${n===1?'':'s'}</span></div>`;
  if(!n)return h+`<div class="note" style="margin:24px 4%">Log a film and a ticket stub lands here.</div>`;
  return h+`<div class="tkdr">${E.map((e,i)=>tkHtml(e.m,e.d,e.rw,n-i,'',((hash(e.m.id+e.d)%40)/10-2).toFixed(1))).join('')}</div>`;
}
function showStub(mid,date,rw){
  const m=mv(mid);if(!m)return;const now=Date.now();if(showStub.l===mid&&now-showStub.t<2500)return;showStub.l=mid;showStub.t=now;
  document.querySelectorAll('.stubpop').forEach(x=>x.remove());
  const e=document.createElement('div');e.className='stubpop';e.innerHTML=tkHtml(m,date||td(),rw,diaryAll().length+1,'data-x="v:tickets" title="Open ticket drawer"');
  document.body.appendChild(e);snd('click');
  setTimeout(()=>{e.classList.add('tear');snd('tear')},2600);setTimeout(()=>e.classList.add('out'),3500);setTimeout(()=>e.remove(),4400);
}
const _api=api;
api=async function(p,b){
  const r=await _api(p,b);
  try{if(r&&!r.error){
    if(p==='/api/diary/add'&&b)setTimeout(()=>showStub(b.id,b.date,b.rewatch),350);
    else if(p==='/api/watched'&&b&&b.value)setTimeout(()=>showStub(b.id,td(),false),350);
  }}catch(e){}
  return r;
};

/* ---------- roulette ---------- */
const RL={spinning:false};
function pkControls(){
  const gs=[...new Set(S.movies.flatMap(m=>m.genres))].sort();
  const sel=(k,opts)=>`<select data-pk="${k}">${opts.map(o=>`<option value="${esc(o[0])}" ${String(PK[k])===String(o[0])?'selected':''}>${esc(o[1])}</option>`).join('')}</select>`;
  const chk=(k,t)=>`<label class="hint" style="display:flex;gap:8px;align-items:center;margin:0"><input type="checkbox" data-pk="${k}" ${PK[k]?'checked':''}> ${t}</label>`;
  return `<div class="frow" style="align-items:center">${sel('time',[[0,'Any length'],[90,'Under 90 min'],[120,'Under 2 hours'],[150,'Under 2.5 hours']])}${sel('rate',[[0,'Any rating'],[6,'Rating 6+'],[7,'Rating 7+'],[8,'Rating 8+']])}${sel('genre',[['','Any genre']].concat(gs.map(g=>[g,g])))}</div>
   <div class="frow" style="align-items:center;gap:20px">${chk('unw','Not watched yet')}${chk('list','Only from My List')}</div><div class="hint" id="pkcount"></div>`;
}
function openRoulette(){
  showModal(`<button class="x" data-act="close">&#10005;</button><div class="setm"><h2>Roulette</h2>${pkControls()}
   <div class="rlw"><div class="rlm"></div><div class="rlt" id="rlt"></div></div><div class="acts"><button class="btn r" data-x="rspin">&#127920; Spin</button></div><div id="rlres"></div></div>`);
  pkCount();
}
function rouletteSpin(){
  if(RL.spinning)return;const all=pkPool(),res=$('#rlres');
  if(!all.length){res.innerHTML='<div class="note" style="margin-top:14px">Nothing matches those filters. Loosen one and spin again.</div>';return}
  const win=all[Math.floor(Math.random()*all.length)],src=all.filter(m=>m.poster).length?all.filter(m=>m.poster):all,N=46,WI=40,tl=[];
  for(let i=0;i<N;i++)tl.push(i===WI?win:src[Math.floor(Math.random()*src.length)]);
  const t=$('#rlt'),w=t.parentElement;
  t.style.transition='none';t.style.transform='translateX(0)';
  t.innerHTML=tl.map(m=>`<div class="rlc">${pimg(m)}</div>`).join('');res.innerHTML='';void t.offsetWidth;
  const x=WI*126+59-w.clientWidth/2+(Math.random()*40-20),dur=5200;RL.spinning=true;
  t.style.transition=`transform ${dur}ms cubic-bezier(.12,.72,.14,1)`;t.style.transform=`translateX(${-x}px)`;
  const nt=WI-3;for(let k=1;k<=nt;k++)setTimeout(()=>{if(RL.spinning)snd('tick')},dur*(1-Math.pow(1-k/nt,1/3))*.97);
  setTimeout(()=>{RL.spinning=false;const r=$('#rlres');if(!r)return;snd('win');
    r.innerHTML=`<div class="pkres"><img src="/img/p/${win.id}?v=${win.v}" alt="" onerror="this.style.visibility='hidden'"><div><h3>${esc(win.title)}</h3>
     <div class="hint" style="margin:0 0 8px">${win.rating?'&#9733; '+win.rating.toFixed(1)+' &bull; ':''}${[win.year,rt(win),win.genres.slice(0,3).join(' / ')].filter(Boolean).join(' &bull; ')}</div>
     <div class="acts"><button class="btn s r" data-play="${win.id}">&#9654; Play in mpv</button><button class="btn s g" data-info="${win.id}">Details</button><button class="btn s g" data-x="rspin">Spin again</button></div></div></div>`},dur+150);
}

/* ---------- double feature ---------- */
const DF={end:'00:00',pair:null,unw:true};
function pickPair(){
  let pool=S.movies.filter(m=>m.status==='ok'&&m.runtime>0&&m.runtime<=190);const un=pool.filter(m=>!m.watched);if(DF.unw&&un.length>=6)pool=un;
  if(pool.length<2)return null;
  const dec=m=>m.year?Math.floor(m.year/10):-1,dirs=m=>(m.director||'').split(', ').filter(Boolean),C=[];
  for(let n=0;n<600;n++){
    const a=pool[Math.floor(Math.random()*pool.length)],b=pool[Math.floor(Math.random()*pool.length)];if(a.id===b.id)continue;
    const sg=a.genres.filter(g=>b.genres.includes(g)),sd=dec(a)>=0&&dec(a)===dec(b),dr=dirs(a).filter(d=>dirs(b).includes(d)),cast=a.cast.filter(c=>b.cast.includes(c));
    C.push({a,b,sg,sd,dr,cast,sc:sg.length*3+(sd?2:0)+(dr.length?5:0)+(cast.length?3:0)-Math.abs(a.runtime-b.runtime)/60});
  }
  if(!C.length)return null;C.sort((x,y)=>y.sc-x.sc);return C[Math.floor(Math.random()*Math.min(8,C.length))];
}
const f12=min=>{min=((min%1440)+1440)%1440;const h=Math.floor(min/60),m=min%60;return (h%12||12)+':'+String(m).padStart(2,'0')+' '+(h<12?'am':'pm')};
function dfLine(p){
  const tot=p.a.runtime+p.b.runtime+15,en=DF.end.split(':').map(Number);let e=en[0]*60+en[1];if(e===0)e=1440;
  const start=e-tot,now=new Date(),nm=now.getHours()*60+now.getMinutes(),th=Math.floor(tot/60)+'h '+(tot%60)+'m';
  let s=start<0?`Total <b>${th}</b> (with a 15 min break). That is too long to finish by ${e===1440?'midnight':f12(e)}.`:`Start by <b>${f12(start)}</b> to finish by ${e===1440?'midnight':f12(e)}. <span style="color:#9ab;font-size:13px">(${th} with a 15 min break)</span>`;
  if(start>=0&&start<nm)s+=`<br><span style="color:#9ab;font-size:13px">Starting now you would finish around ${f12(nm+tot)}.</span>`;
  return s;
}
function dfDraw(){
  const b=$('#dfbody');if(!b)return;const p=DF.pair;
  if(!p){b.innerHTML='<div class="note">Not enough films with runtimes yet.</div>';return}
  const why=[];if(p.sg.length)why.push('both '+p.sg.slice(0,3).join(' / '));if(p.sd)why.push('same decade ('+Math.floor(p.a.year/10)*10+'s)');if(p.dr.length)why.push('both directed by '+esc(p.dr[0]));if(p.cast.length)why.push('share '+esc(p.cast[0]));
  b.innerHTML=`<div class="dfp">${[p.a,p.b].map((m,i)=>`<div class="dfm" data-info="${m.id}">${m.poster?`<img src="/img/p/${m.id}?v=${m.v}" alt="">`:''}<b>${esc(m.title)}</b><small>${[m.year,rt(m)].filter(Boolean).join(' &bull; ')}</small></div>${i?'':'<div class="dfx">+</div>'}`).join('')}</div>
   <div class="dfl">${dfLine(p)}</div><div class="hint" style="text-align:center">${why.length?'Why: '+why.join(' &middot; '):'A contrast pair: different genres and eras.'}</div>
   <div class="acts" style="justify-content:center"><button class="btn r s" data-play="${p.a.id}">&#9654; Play first film</button><button class="btn g s" data-x="dfnew">Another pair</button></div>`;
}
function openDouble(){
  DF.pair=pickPair();
  showModal(`<button class="x" data-act="close">&#10005;</button><div class="setm"><h2>Double feature</h2>
   <div class="frow" style="align-items:center;gap:20px"><label class="hint" style="margin:0;display:flex;gap:8px;align-items:center">Finish by <input class="in2" type="time" id="dfend" value="${DF.end}" style="flex:0 0 auto;min-width:0"></label>
   <label class="hint" style="margin:0;display:flex;gap:8px;align-items:center"><input type="checkbox" id="dfunw" ${DF.unw?'checked':''}> Prefer unwatched</label></div><div id="dfbody"></div></div>`);
  dfDraw();
}

/* ---------- six degrees of cast ---------- */
const SIX={map:new Map()};
const people=m=>[...m.cast,...(m.director?m.director.split(', '):[])].filter(Boolean);
function sixPath(a,b){
  const by=new Map();S.movies.forEach(m=>people(m).forEach(p=>{if(!by.has(p))by.set(p,[]);by.get(p).push(m.id)}));
  const prev=new Map([[a,null]]),q=[a];
  while(q.length){const id=q.shift();if(id===b)break;const m=mv(id);if(!m)continue;
    for(const p of people(m))for(const n of by.get(p)){if(!prev.has(n)){prev.set(n,{from:id,p});q.push(n)}}}
  if(!prev.has(b))return null;
  const path=[];let c=b;while(c!==a){const r=prev.get(c);path.unshift({id:c,via:r.p});c=r.from}path.unshift({id:a});return path;
}
const lab=m=>m.title+(m.year?' ('+m.year+')':'');
function openDegrees(){
  const ms=S.movies.filter(m=>m.status==='ok'&&people(m).length).sort((a,b)=>a.title.localeCompare(b.title));SIX.map=new Map(ms.map(m=>[lab(m),m.id]));
  showModal(`<button class="x" data-act="close">&#10005;</button><div class="setm"><h2>Six degrees of cast</h2><div class="hint">Pick two films. The app finds the shortest chain of shared actors and directors between them.</div>
   <datalist id="sixdl">${ms.map(m=>`<option value="${esc(lab(m))}">`).join('')}</datalist>
   <div class="frow"><input class="in2" id="six1" list="sixdl" placeholder="First film..."><input class="in2" id="six2" list="sixdl" placeholder="Second film..."></div>
   <div class="acts"><button class="btn r" data-x="sixgo">Find the link</button><button class="btn g" data-x="sixrand">Random pair</button></div><div id="sixres"></div></div>`);
}
function sixShow(a,b){
  const r=$('#sixres');if(!r)return;if(a===b){r.innerHTML='<div class="note" style="margin-top:14px">That is the same film. Pick two different ones.</div>';return}
  const p=sixPath(a,b);if(!p){r.innerHTML='<div class="note" style="margin-top:14px">No connection through cast or directors in your library.</div>';return}
  r.innerHTML=`<div class="hint" style="margin-top:16px"><b style="color:#f5c518">${p.length-1} degree${p.length===2?'':'s'}</b> of separation</div><div class="sxc">${p.map((s,i)=>{const m=mv(s.id);
    return (i?`<div class="sxv">via <b>${esc(s.via)}</b></div>`:'')+`<div class="sxf" data-info="${m.id}">${m.poster?`<img src="/img/p/${m.id}?v=${m.v}" alt="">`:''}${esc(m.title)}</div>`}).join('')}</div>`;
}
function sixGo(){const a=SIX.map.get(($('#six1')||{}).value),b=SIX.map.get(($('#six2')||{}).value);if(!a||!b){toast('Pick both films from the list');return}sixShow(a,b)}
function sixRand(){
  const ids=[...SIX.map.values()];if(ids.length<2)return;let best=null;
  for(let i=0;i<40;i++){const a=ids[Math.floor(Math.random()*ids.length)],b=ids[Math.floor(Math.random()*ids.length)];if(a===b)continue;const p=sixPath(a,b);
    if(p&&(!best||p.length>best.p.length))best={a,b,p};if(p&&p.length>=4)break}
  if(!best){toast('No linked pair found, try again');return}
  const fix=id=>[...SIX.map.entries()].find(e=>e[1]===id)[0];$('#six1').value=fix(best.a);$('#six2').value=fix(best.b);sixShow(best.a,best.b);
}

/* ---------- v9: atmosphere, games, shelf, timeline, party ---------- */
let MQ9=ls('ml_mq',true),LBX9=ls('ml_lbx',false),FLIP9=ls('ml_flip',false),DUST9=ls('ml_dust',true),TOD9=ls('ml_tod',true),ATM9=ls('ml_atm',true);
const CSS9=`
.mq9{position:absolute;left:-9px;top:-9px;width:calc(100% + 18px);box-sizing:border-box;border:5px dotted #ffcf5a;border-radius:12px;opacity:0;pointer-events:none;z-index:7}
.mqon .card:hover .mq9{opacity:1;animation:bulb9 .7s steps(1) infinite}
@keyframes bulb9{0%{border-color:#ffcf5a}50%{border-color:#6b4a10}100%{border-color:#ffcf5a}}
.mqon .card:hover .ct{font-family:Impact,"Arial Black",sans-serif;letter-spacing:1.5px;text-transform:uppercase;color:#ffe9a8;text-shadow:0 0 6px #ffb347,0 0 14px #ff8000}
.mqon .hero::before{content:"";position:absolute;inset:12px 12px 34px;border:6px dotted #ffcf5a;border-radius:8px;z-index:6;pointer-events:none;animation:bulb9 .8s steps(1) infinite}
.mqon .cap b{font-family:Impact,"Arial Black",sans-serif;font-size:22px;letter-spacing:2px;text-transform:uppercase;color:#ffe9a8;text-shadow:0 0 6px #ffb347,0 0 16px #ff8000}
#lbx{display:none;position:fixed;inset:0;z-index:997;pointer-events:none;overflow:hidden}
body.lbx #lbx{display:block}
#lbx i{position:absolute;left:0;right:0;background:#000}#lbx i:first-child{top:60px;height:5vh}#lbx i:nth-child(2){bottom:0;height:8vh}
#lbx b{position:absolute;inset:-50%;opacity:.1;background-image:url("data:image/svg+xml;utf8,<svg xmlns='http://www.w3.org/2000/svg' width='200' height='200'><filter id='n'><feTurbulence type='fractalNoise' baseFrequency='.8' numOctaves='2' stitchTiles='stitch'/><feColorMatrix values='0 0 0 0 1 0 0 0 0 1 0 0 0 0 1 0 0 0 .9 0'/></filter><rect width='100%' height='100%' filter='url(%23n)'/></svg>");animation:grain9 .5s steps(4) infinite}
@keyframes grain9{0%{transform:translate(0,0)}25%{transform:translate(-4%,3%)}50%{transform:translate(3%,-5%)}75%{transform:translate(-2%,4%)}100%{transform:translate(0,0)}}
#tod{position:fixed;inset:0;z-index:996;pointer-events:none;transition:background 2s}
#dimv{position:fixed;inset:0;z-index:995;pointer-events:none;opacity:0;transition:opacity 1.2s;background:radial-gradient(circle 280px at var(--mx,50%) var(--my,50%),rgba(0,0,0,0) 0,rgba(0,0,0,.35) 40%,rgba(0,0,0,.9) 100%)}
#dimv.on{opacity:1}
#dust{position:fixed;inset:0;z-index:1;pointer-events:none;display:none}
.fback{position:absolute;inset:0;z-index:5;background:linear-gradient(160deg,#2c3440,#14181c);padding:10px;font-size:11px;color:#def;display:flex;flex-direction:column;gap:5px;overflow:hidden;text-align:left;border:2px solid #456;box-sizing:border-box}
.fback b{font-size:13px;color:#fff}.fback em{color:#9ab}.fback .fr{color:#f5c518}.fback u{text-decoration:none;color:#678}
.fback .fq{display:flex;gap:4px;flex-wrap:wrap}.fback .fq i{font-style:normal;background:#456;border-radius:2px;padding:1px 5px}
.fback .fa{margin-top:auto;display:flex;gap:6px}
.mback.atm-h::after{content:"";position:fixed;inset:0;pointer-events:none;z-index:5;background:radial-gradient(ellipse at center,rgba(0,0,0,0) 40%,rgba(130,0,10,.55) 100%);animation:flk9 3.2s infinite}
@keyframes flk9{0%,100%{opacity:1}7%{opacity:.5}9%{opacity:1}42%{opacity:.8}44%{opacity:.35}46%{opacity:1}}
.mback.atm-s::after{content:"";position:fixed;inset:0;pointer-events:none;z-index:5;background:repeating-linear-gradient(0deg,rgba(80,200,255,.07) 0 1px,transparent 1px 3px),linear-gradient(180deg,transparent 40%,rgba(64,188,244,.14) 50%,transparent 60%);background-size:auto,100% 200%;animation:shn9 5s linear infinite}
@keyframes shn9{from{background-position:0 0,0 -100%}to{background-position:0 0,0 100%}}
.mback.atm-w .modal{filter:sepia(.6) saturate(.9) contrast(1.05)}
.mback.atm-w::after{content:"";position:fixed;inset:0;pointer-events:none;z-index:5;background:radial-gradient(ellipse at center,rgba(0,0,0,0) 45%,rgba(90,50,10,.5) 100%)}
.shelf{padding:30px 4% 60px}.srow{display:flex;align-items:flex-end;gap:3px;padding:0 8px}
.plank{height:16px;background:linear-gradient(#9a6431,#5a3512);box-shadow:0 10px 16px #000a;margin:0 0 30px;border-radius:2px}
.spine{position:relative;flex:none;border-radius:2px 2px 0 0;cursor:pointer;overflow:hidden;background-color:hsl(var(--h) 45% 32%);background-size:auto 100%;background-position:center;transition:transform .25s;box-shadow:inset 0 0 0 1px #0006}
.spine:hover{transform:translateY(-16px)}
.spine::after{content:"";position:absolute;inset:0;background:linear-gradient(90deg,#0005,#0000 30%,#0000 70%,#0006)}
.spine span{position:absolute;left:0;right:0;top:8px;bottom:22px;z-index:2;writing-mode:vertical-rl;text-align:center;font-size:12px;font-weight:700;color:#fff;text-shadow:0 1px 3px #000,0 0 6px #000;overflow:hidden;white-space:nowrap;text-overflow:ellipsis}
.spine small{position:absolute;bottom:4px;left:0;right:0;text-align:center;z-index:2;font-size:9px;color:#fff;text-shadow:0 1px 2px #000}
.tl{display:flex;overflow-x:auto;padding:24px 4% 50px;gap:0;scrollbar-width:thin}
.tld{flex:none;padding:22px 26px;border-right:1px solid #0008;position:relative}
.tld h3{margin:0;font-size:46px;line-height:1;color:#fff}.tlc{font-size:12px;letter-spacing:1px;text-transform:uppercase;opacity:.7;margin:4px 0 14px}
.tlg{display:grid;grid-auto-flow:column;grid-template-rows:repeat(3,auto);gap:10px;justify-content:start}
.tlp{width:100px;cursor:pointer;transition:transform .2s}.tlp:hover{transform:translateY(-4px) scale(1.05);z-index:3}
.tlp img,.tlp .fb{width:100px;aspect-ratio:2/3;object-fit:cover;border-radius:3px;display:block;font-size:11px}
.tlp span{display:block;font-size:11px;text-align:center;opacity:.8;margin-top:2px}
.era-bw{background:linear-gradient(#1b1b1b,#2b2b2b);color:#ddd}.era-bw h3{font-family:Georgia,serif;font-style:italic}.era-bw img{filter:grayscale(1) contrast(1.1)}
.era-e50{background:repeating-conic-gradient(#1f3a3a 0 25%,#264646 0 50%) 0 0/36px 36px;color:#ffd6dc}.era-e50 h3{font-family:"Brush Script MT",cursive;color:#ff9aa2}
.era-e60{background:radial-gradient(circle at 20% 20%,#ff8c1a55,#0000 45%),radial-gradient(circle at 80% 70%,#8e4bd855,#0000 50%),#2a1740;color:#ffe9c8}.era-e60 h3{color:#ffb347;text-shadow:3px 3px 0 #8e4bd8}
.era-e70{background:linear-gradient(#3b2410,#6b3a12);color:#f3d9a8}.era-e70 h3{font-family:"Cooper Black",Georgia,serif;color:#e8a33d}.era-e70 img{filter:sepia(.35) saturate(1.2)}
.era-e80{background:linear-gradient(#0b0420,#1a0838),repeating-linear-gradient(0deg,#ff2bd633 0 1px,#0000 1px 28px),repeating-linear-gradient(90deg,#27e8ff22 0 1px,#0000 1px 28px);background-blend-mode:normal;color:#cfe}.era-e80 h3{color:#fff;text-shadow:0 0 8px #ff2bd6,0 0 22px #27e8ff;font-style:italic}.era-e80 img{outline:1px solid #ff2bd6}
.era-e90{background:linear-gradient(135deg,#0d3b3b,#3a1d5c);color:#e8f}.era-e90 h3{color:#4fffe0;text-shadow:3px 3px 0 #ff4fd8}
.era-e00{background:linear-gradient(#2a2f36,#58606b);color:#eef}.era-e00 h3{background:linear-gradient(#fff,#8a94a3);-webkit-background-clip:text;background-clip:text;color:transparent}
.era-e10{background:#1c2228;color:#def}.era-e10 h3{color:#ff8000}
.era-e20{background:#14181c;color:#def}.era-e20 h3{background:linear-gradient(90deg,#ff8000,#f5c518,#40bcf4);-webkit-background-clip:text;background-clip:text;color:transparent}
.bgrid{display:grid;grid-template-columns:repeat(5,1fr);gap:8px;max-width:760px;margin:16px auto 0}
.bgc{min-height:92px;background:#1c2228;border:1px solid #2c3440;border-radius:4px;display:flex;align-items:center;justify-content:center;text-align:center;padding:8px;font-size:12.5px;color:#9ab;position:relative}
.bgc.on{background:#3a3010;border-color:#f5c518;color:#fff}.bgc.on::after{content:"✓";position:absolute;top:4px;right:7px;color:#f5c518;font-weight:700}
.bgc.fr{background:#ff800022;border-color:#ff8000;color:#ff8000;font-weight:700}.bgc.ln{box-shadow:0 0 14px #f5c518aa;border-color:#40bcf4}
.hlw{display:flex;gap:30px;justify-content:center;align-items:flex-start;flex-wrap:wrap;margin:16px 0}
.hlc{width:190px}.hlc img,.hlc .fb{width:190px;aspect-ratio:2/3;object-fit:cover;border-radius:6px;display:block}
.hlc b{display:block;color:#fff;margin-top:8px}.hlv{font-size:26px;color:#f5c518;margin-top:4px;min-height:34px}
.emj{font-size:56px;letter-spacing:6px;margin:10px 0 18px}
.bdg{display:grid;grid-template-columns:repeat(auto-fill,minmax(230px,1fr));gap:12px;padding:18px 4% 0}
.bd{background:#1c2228;border:1px solid #2c3440;border-radius:6px;padding:14px;text-align:center;opacity:.55}.bd.on{opacity:1;border-color:#ffcf5a;box-shadow:0 0 16px #ffcf5a44;cursor:pointer}
.bd i{display:block;font-style:normal;font-size:34px}.bd b{color:#fff;display:block;margin:4px 0}.bd small{color:#9ab;font-size:12px}
.bd .pbar{height:5px;background:#2c3440;border-radius:3px;margin-top:8px;overflow:hidden}.bd .pbar u{display:block;height:100%;background:#f5c518}
.flame{display:flex;gap:14px;padding:22px 4% 0;flex-wrap:wrap}.flame div{background:#1c2228;border:1px solid #2c3440;border-radius:6px;padding:14px 20px}.flame b{display:block;font-size:34px;color:#ff8000}.flame span{font-size:12px;letter-spacing:1px;text-transform:uppercase;color:#9ab}
.trophy{position:fixed;left:50%;top:90px;z-index:400;background:#1c2228;border:2px solid #ffcf5a;border-radius:10px;padding:14px 26px;text-align:center;box-shadow:0 0 34px #ffcf5a88;animation:trp9 3.2s both}
.trophy i{display:block;font-style:normal;font-size:40px;animation:spin9 1s ease-out}.trophy b{color:#ffe9a8;display:block}.trophy small{color:#9ab}
@keyframes trp9{0%{transform:translate(-50%,-160%) scale(.6);opacity:0}12%{transform:translate(-50%,0) scale(1.1);opacity:1}18%{transform:translate(-50%,0) scale(1)}85%{transform:translate(-50%,0);opacity:1}100%{transform:translate(-50%,-30%);opacity:0}}
@keyframes spin9{from{transform:rotateY(0) scale(.4)}to{transform:rotateY(720deg) scale(1)}}
.pqs{display:flex;gap:10px;justify-content:center;flex-wrap:wrap;margin:8px 0 22px}
.tnw{display:flex;align-items:center;justify-content:center;gap:22px;flex-wrap:wrap;margin:16px 0}
.tnp{width:200px;cursor:grab;transition:transform .2s}.tnp:hover{transform:scale(1.05)}.tnp img,.tnp .fb{width:100%;aspect-ratio:2/3;object-fit:cover;border-radius:6px;display:block}.tnp b{display:block;color:#fff;margin-top:6px}
.tnz{width:150px;height:150px;border:3px dashed #456;border-radius:50%;display:flex;align-items:center;justify-content:center;color:#9ab;font-size:13px;padding:14px}.tnz.ov9{border-color:#f5c518;color:#f5c518}
.rk{max-width:520px;margin:16px auto;text-align:left}.rk div{display:flex;gap:12px;padding:6px 10px;border-bottom:1px solid #2c3440;color:#def}.rk b{color:#f5c518;width:28px}
.sh9{font-size:12.5px;font-weight:600;letter-spacing:1.1px;text-transform:uppercase;color:#9ab;border-bottom:1px solid #456;padding-bottom:6px;margin:22px 0 4px}
#party{position:fixed;inset:0;z-index:990;background:#1c2228;display:flex;align-items:center;justify-content:center;transition:opacity 1.2s}
#party .pd{position:absolute;inset:0;background:#000;opacity:var(--d,0)}
#party .pc{position:relative;display:flex;gap:40px;align-items:center;padding:30px}
#party img{width:min(24vw,260px);border-radius:6px;box-shadow:0 0 50px #ffcf5a44}
#party .pt{font-size:26px;color:#fff;font-weight:700}#party .pn{font-size:min(15vw,150px);font-weight:700;color:#f5c518;line-height:1.1;font-variant-numeric:tabular-nums;text-shadow:0 0 30px #00e05066}
#party .ps{color:#9ab;letter-spacing:2px;text-transform:uppercase;margin:6px 0 18px}
`;
const st9=document.createElement('style');st9.textContent=CSS9;document.head.appendChild(st9);
document.body.insertAdjacentHTML('beforeend','<div id="lbx"><i></i><i></i><b></b></div><div id="tod"></div><canvas id="dust"></canvas><div id="dimv"></div>');
document.body.classList.toggle('mqon',MQ9);document.body.classList.toggle('lbx',LBX9);
const bar9=(t,x)=>`<div class="bar"><h2>${t}</h2>${x||''}</div>`;
const note9=t=>`<div class="note" style="margin:24px 4%">${t}</div>`;

/* time of day + lights down */
const DIM9={on:false};
function todApply(){
  const el=$('#tod');if(!el)return;const h=new Date().getHours();let bg='';
  if(TOD9){if(h>=18&&h<22)bg='linear-gradient(180deg,rgba(255,140,40,.07),rgba(255,90,0,.11))';else if(h>=22||h<5)bg='linear-gradient(180deg,rgba(8,24,100,.2),rgba(4,10,60,.28))';else if(h<8)bg='rgba(255,170,90,.04)'}
  el.style.background=bg;
}
setInterval(todApply,60000);todApply();
function dimToggle(on){DIM9.on=on===undefined?!DIM9.on:on;$('#dimv').classList.toggle('on',DIM9.on);if(DIM9.on){closeModal();toast('Lights down. Press Esc for lights up.')}}
document.addEventListener('mousemove',e=>{if(DIM9.on){const v=$('#dimv');v.style.setProperty('--mx',e.clientX+'px');v.style.setProperty('--my',e.clientY+'px')}});
document.addEventListener('keydown',e=>{if(e.key==='Escape'){if(DIM9.on)dimToggle(false);const p=$('#party');if(p){clearInterval(PT9.t);p.remove()}}});

/* dust in the projector beam (Home only) */
const DU9={ps:[],w:0,h:0,on:false};
function duSpawn(init){const D=Math.hypot(DU9.w,DU9.h)*.85,a=.14+Math.random()*.84,r=(init?Math.random():Math.random()*.2)*D;return {x:Math.cos(a)*r,y:Math.sin(a)*r,vx:(Math.random()-.3)*.12,vy:(Math.random()-.5)*.1-.02,s:.6+Math.random()*1.6,p:Math.random()*6.28}}
function duInit(){const c=$('#dust');DU9.w=c.width=innerWidth;DU9.h=c.height=innerHeight;DU9.ps=[];for(let i=0;i<90;i++)DU9.ps.push(duSpawn(true))}
function duLoop(){
  requestAnimationFrame(duLoop);const c=$('#dust');if(!c)return;
  const show=DUST9&&S.view==='home'&&!modalOpen&&!(S.q||'').trim()&&!S.person&&!DIM9.on&&!document.hidden;
  if(!show){if(DU9.on){c.style.display='none';DU9.on=false}return}
  if(!DU9.on){c.style.display='block';DU9.on=true;duInit()}
  const x=c.getContext('2d'),W=DU9.w,H=DU9.h,D=Math.hypot(W,H)*.9;x.clearRect(0,0,W,H);
  const hh=heroHole();if(hh){x.save();x.beginPath();x.rect(0,0,W,H);x.rect(hh.left,hh.top,hh.width,hh.height);x.clip('evenodd')}
  const g=x.createRadialGradient(0,0,0,0,0,D);g.addColorStop(0,'rgba(255,244,214,.16)');g.addColorStop(.6,'rgba(255,244,214,.04)');g.addColorStop(1,'rgba(255,244,214,0)');
  x.fillStyle=g;x.beginPath();x.moveTo(0,0);x.lineTo(Math.cos(.14)*D,Math.sin(.14)*D);x.lineTo(Math.cos(.98)*D,Math.sin(.98)*D);x.closePath();x.fill();
  DU9.ps.forEach((p,i)=>{p.x+=p.vx;p.y+=p.vy;p.p+=.02;const an=Math.atan2(p.y,p.x),r=Math.hypot(p.x,p.y);
    if(an<.14||an>.98||r>D||p.x<0){DU9.ps[i]=duSpawn(false);return}
    const al=(.25+.35*Math.sin(p.p))*Math.max(0,1-r/D);x.fillStyle='rgba(255,246,222,'+Math.max(0,al)+')';x.beginPath();x.arc(p.x,p.y,p.s,0,6.283);x.fill()});
  if(hh)x.restore();
}
addEventListener('resize',()=>{if(DU9.on)duInit()});
requestAnimationFrame(duLoop);

/* marquee bulbs on hover */
document.addEventListener('mouseover',e=>{
  if(!MQ9||!e.target.closest)return;const c=e.target.closest('.card');if(!c||c.querySelector('.mq9'))return;
  const p=c.querySelector('.poster');if(!p)return;const r=document.createElement('i');r.className='mq9';r.style.height=(p.offsetHeight+18)+'px';c.appendChild(r);
});

/* poster flip */
function backHtml(m){
  return `<div class="fback"><b>${esc(m.title)}</b>${m.tagline?`<em>${esc(m.tagline)}</em>`:''}<div class="fr">${[m.year,rt(m)].filter(Boolean).join(' &bull; ')}</div>${m.director?`<div><u>Dir.</u> ${esc(m.director.split(', ')[0])}</div>`:''}${m.cast.length?`<div><u>Cast</u> ${esc(m.cast.slice(0,4).join(', '))}</div>`:''}<div>${qrHtml(m)}</div><div class="fa"><button class="rb play" data-play="${m.id}">&#9654;</button><button class="rb" data-info="${m.id}">i</button></div></div>`;
}
function flipCard(c){
  const p=c.querySelector('.poster'),m=S.movies.find(x=>x.id===c.dataset.id);if(!p||!m||p._fl)return;p._fl=1;
  const half=(a,b,cb)=>{const an=p.animate([{transform:'perspective(700px) rotateY('+a+'deg)'},{transform:'perspective(700px) rotateY('+b+'deg)'}],{duration:210,easing:'ease-in'});an.onfinish=cb};
  half(0,90,()=>{const bk=p.querySelector('.fback');if(bk)bk.remove();else p.insertAdjacentHTML('beforeend',backHtml(m));half(-90,0,()=>{p._fl=0})});
}
document.addEventListener('click',e=>{
  if(!FLIP9||modalOpen)return;const t=e.target;if(!t.closest||t.closest('button,a,.rb'))return;
  const p=t.closest('.card .poster');if(!p)return;e.stopPropagation();e.preventDefault();flipCard(p.parentNode);
},true);

/* genre atmospheres in the details modal */
const _od9=openDetails;
openDetails=function(id,a,b){_od9(id,a,b);try{const mb=$('#mb');if(!mb||!ATM9)return;const m=S.movies.find(x=>x.id===id);if(!m)return;const g=(m.genres||[]).join('|');
  if(/Horror/.test(g))mb.classList.add('atm-h');else if(/Science Fiction|Sci-Fi/.test(g))mb.classList.add('atm-s');else if(/Western/.test(g))mb.classList.add('atm-w')}catch(e){}};

/* shelf */
const spineW=m=>Math.max(30,Math.min(52,Math.round((m.runtime||100)/3.2)));
function shelfHue(m){const p=hsl3(m);return p?(p[1]<.18?400+p[2]*100:p[0]):hue(m.title)}
function shelfV9(list){
  const srt=S.shelfSort||'title';
  const L=[...list].sort(srt==='color'?(a,b)=>shelfHue(a)-shelfHue(b):(a,b)=>a.title.localeCompare(b.title));
  const W=innerWidth*.88,rows=[];let row=[],w=0;
  L.forEach(m=>{const sw=spineW(m);if(w+sw>W&&row.length){rows.push(row);row=[];w=0}row.push(m);w+=sw+3});if(row.length)rows.push(row);
  if(srt==='color')setTimeout(shelfLearn,0);
  return bar9('Shelf',`<button class="btn g s" data-x="shelfsort">Sort: ${srt==='color'?'colour':'title'}</button><span style="color:#9ab;font-size:13px">${L.length} films</span>`)
   +`<div class="shelf">${rows.map(r=>`<div class="srow">${r.map(m=>{const p=hsl3(m),h=p?p[0]:hue(m.title);return `<div class="spine" data-info="${m.id}" title="${esc(m.title)}${m.year?' ('+m.year+')':''}" style="width:${spineW(m)}px;height:${150+(hue(m.id)%40)}px;--h:${Math.round(h)};${m.poster?`background-image:url(/img/p/${m.id}?v=${m.v})`:''}"><span>${esc(m.title)}</span><small>${m.year||''}</small></div>`}).join('')}</div><div class="plank"></div>`).join('')}</div>`;
}
let SL9=false;
function shelfLearn(){
  if(SL9)return;const miss=S.movies.filter(m=>(m.poster||m.backdrop)&&!hsl3(m));if(!miss.length)return;SL9=true;let k=0;
  const step=()=>{if(S.view!=='shelf'||document.hidden){SL9=false;return}const b=miss.slice(k,k+12);k+=12;if(!b.length){SL9=false;render();return}Promise.all(b.map(colorOf)).then(()=>setTimeout(step,60))};step();
}

/* decade timeline */
const eraCls=d=>d<1950?'era-bw':d>=2020?'era-e20':'era-e'+String(d).slice(2);
function tlV9(list){
  const ys=list.filter(m=>m.year);if(!ys.length)return bar9('Timeline')+note9('Films need release years first.');
  const dec={};ys.forEach(m=>{const d=Math.floor(m.year/10)*10;(dec[d]=dec[d]||[]).push(m)});
  const ds=Object.keys(dec).map(Number).sort((a,b)=>a-b);
  return bar9('Timeline',`<span style="color:#9ab;font-size:13px">${ds[0]}s to ${ds[ds.length-1]}s. Scroll sideways.</span>`)
   +`<div class="tl" id="tl">${ds.map(d=>{const l=dec[d].sort((a,b)=>a.year-b.year);return `<section class="tld ${eraCls(d)}" style="min-width:${Math.max(300,Math.ceil(l.length/3)*110+60)}px"><h3>${d}s</h3><div class="tlc">${l.length} film${l.length===1?'':'s'}</div><div class="tlg">${l.map(m=>`<div class="tlp" data-info="${m.id}" title="${esc(m.title)} (${m.year})">${m.poster?`<img loading="lazy" src="/img/p/${m.id}?v=${m.v}">`:`<div class="fb" style="--h:${hue(m.title)}">${esc(m.title)}</div>`}<span>${m.year}</span></div>`).join('')}</div></section>`}).join('')}</div>`;
}
document.addEventListener('wheel',e=>{const t=e.target.closest&&e.target.closest('#tl');if(t&&Math.abs(e.deltaY)>Math.abs(e.deltaX)){t.scrollLeft+=e.deltaY;e.preventDefault()}},{passive:false});

/* bingo */
const BG9=[
 ['A film from before 1970',W=>W.some(m=>m.year&&m.year<1970)],['A film from the 1980s',W=>W.some(m=>m.year>=1980&&m.year<1990)],['A film from the 1990s',W=>W.some(m=>m.year>=1990&&m.year<2000)],['A film from the 2000s',W=>W.some(m=>m.year>=2000&&m.year<2010)],['A film from the 2010s',W=>W.some(m=>m.year>=2010&&m.year<2020)],['A film from the 2020s',W=>W.some(m=>m.year>=2020)],
 ['A 3-star film (your rating)',W=>W.some(m=>m.my_rating===3)],['A 5-star film',W=>W.some(m=>m.my_rating===5)],
 ['A director you have seen twice',W=>{const c={};W.forEach(m=>m.director&&m.director.split(', ').forEach(d=>c[d]=(c[d]||0)+1));return Object.values(c).some(n=>n>=2)}],
 ['An actor in 3 of your films',W=>{const c={};W.forEach(m=>(m.cast||[]).forEach(a=>c[a]=(c[a]||0)+1));return Object.values(c).some(n=>n>=3)}],
 ['A film over 2.5 hours',W=>W.some(m=>m.runtime>=150)],['A film under 90 minutes',W=>W.some(m=>m.runtime>0&&m.runtime<90)],
 ['A horror film',W=>W.some(m=>m.genres.includes('Horror'))],['A comedy',W=>W.some(m=>m.genres.includes('Comedy'))],['An animated film',W=>W.some(m=>m.genres.includes('Animation'))],['A sci-fi film',W=>W.some(m=>m.genres.includes('Science Fiction'))],['A documentary',W=>W.some(m=>m.genres.includes('Documentary'))],['A thriller',W=>W.some(m=>m.genres.includes('Thriller'))],['A romance',W=>W.some(m=>m.genres.includes('Romance'))],['A crime film',W=>W.some(m=>m.genres.includes('Crime'))],['A fantasy film',W=>W.some(m=>m.genres.includes('Fantasy'))],['A war film',W=>W.some(m=>m.genres.includes('War'))],['A mystery',W=>W.some(m=>m.genres.includes('Mystery'))],['A western',W=>W.some(m=>m.genres.includes('Western'))],
 ['A rewatch',(W,E)=>E.some(e=>e.rw)],
 ['3 films within one week',(W,E)=>{const t=E.map(e=>Date.parse(e.d+'T12:00:00')).sort((a,b)=>a-b);for(let i=2;i<t.length;i++)if(t[i]-t[i-2]<=6*864e5)return true;return false}],
 ['5 films this month',(W,E)=>E.filter(e=>e.d.slice(0,7)===td().slice(0,7)).length>=5],
 ['A film logged on a weekend',(W,E)=>E.some(e=>{const d=new Date(e.d+'T12:00:00').getDay();return d===0||d===6})],
 ['Two films in one day',(W,E)=>{const c={};E.forEach(e=>c[e.d]=(c[e.d]||0)+1);return Object.values(c).some(n=>n>=2)}],
 ['A film rated 8+ on TMDB',W=>W.some(m=>m.rating>=8)],['A film rated under 6 on TMDB',W=>W.some(m=>m.rating>0&&m.rating<6)],
 ['A one-word title',W=>W.some(m=>m.title.trim().split(/\s+/).length===1)],['A title starting with "The"',W=>W.some(m=>/^the\s/i.test(m.title))],['A film in 4K',W=>W.some(m=>m.res==='4K')]
];
function bingoV9(list){
  let ids;try{ids=JSON.parse(localStorage.getItem('ml_bingo'))}catch(e){}
  if(!Array.isArray(ids)||ids.length!==24||ids.some(i=>!BG9[i])){ids=shuf(BG9.map((_,i)=>i)).slice(0,24);try{localStorage.setItem('ml_bingo',JSON.stringify(ids))}catch(e){}}
  const E=diaryAll(),W=list.filter(m=>m.watched||(m.diary&&m.diary.length)),cells=ids.slice(0,12).concat([-1],ids.slice(12));
  const dn=cells.map(i=>i<0?true:!!BG9[i][1](W,E));
  const lines=[];for(let r=0;r<5;r++)lines.push([0,1,2,3,4].map(c=>r*5+c));for(let c=0;c<5;c++)lines.push([0,1,2,3,4].map(r=>r*5+c));lines.push([0,6,12,18,24],[4,8,12,16,20]);
  const win=lines.filter(l=>l.every(i=>dn[i])),inL=new Set(win.flat());
  return bar9('Movie bingo',`<button class="btn g s" data-x="bnew">New card</button><span style="color:#9ab;font-size:13px">${dn.filter(Boolean).length-1} of 24 done${win.length?' &bull; '+win.length+' bingo'+(win.length>1?'s':'')+'!':''}</span>`)
   +`<div style="padding:0 4%"><div class="bgrid">${cells.map((i,k)=>i<0?'<div class="bgc fr">FREE</div>':`<div class="bgc${dn[k]?' on':''}${inL.has(k)?' ln':''}">${esc(BG9[i][0])}</div>`).join('')}</div><div class="hint" style="text-align:center">Squares tick themselves off from your diary and watched films.</div></div>`;
}

/* higher or lower */
const HK9={rating:{t:'TMDB rating',f:m=>m.rating,fmt:v=>v.toFixed(1)+' / 10'},runtime:{t:'runtime',f:m=>m.runtime,fmt:v=>Math.floor(v/60)+'h '+(v%60)+'m'},year:{t:'release year',f:m=>m.year,fmt:v=>String(v)}};
const HL9={a:null,b:null,k:'rating',streak:0,best:+(localStorage.getItem('ml_hlbest')||0),rev:false,over:false};
function hlNew(keep){
  const ks=Object.keys(HK9);HL9.k=ks[Math.floor(Math.random()*3)];const f=HK9[HL9.k].f,pool=S.movies.filter(m=>m.poster&&f(m)>0);if(pool.length<2)return false;
  HL9.a=keep&&f(keep)>0?keep:pool[Math.floor(Math.random()*pool.length)];let b=null;
  for(let i=0;i<40;i++){b=pool[Math.floor(Math.random()*pool.length)];if(b.id!==HL9.a.id&&f(b)!==f(HL9.a))break}
  HL9.b=b;HL9.rev=false;return true;
}
function hlAns(hi){
  const f=HK9[HL9.k].f,fa=f(HL9.a),fb=f(HL9.b),ok=hi?fb>fa:fb<fa;HL9.rev=true;
  if(ok){HL9.streak++;if(HL9.streak>HL9.best){HL9.best=HL9.streak;try{localStorage.setItem('ml_hlbest',HL9.best)}catch(e){}}snd('win')}else HL9.over=true;
  render();
}
function hlV9(list){
  const pic=(m,v)=>`<div class="hlc">${m.poster?`<img src="/img/p/${m.id}?v=${m.v}">`:`<div class="fb" style="--h:${hue(m.title)}">${esc(m.title)}</div>`}<b>${esc(m.title)}</b><div class="hlv">${v}</div></div>`;
  if(!HL9.a)return `<div class="qz"><h1>Higher or lower</h1><p style="color:#9ab;line-height:1.6">Two films. Is the second one higher or lower on rating, runtime or release year? Keep the streak going. Best: ${HL9.best}</p><button class="btn r" data-x="hlstart">Start</button></div>`;
  const K=HK9[HL9.k],fb=K.f(HL9.b),fa=K.f(HL9.a);
  return `<div class="qz" style="max-width:760px"><div class="qp">Streak ${HL9.streak} &nbsp;&bull;&nbsp; Best ${HL9.best}</div><h2>Compare the ${K.t}</h2>
   <div class="hlw">${pic(HL9.a,K.fmt(fa))}${pic(HL9.b,HL9.rev?K.fmt(fb):'?')}</div>
   ${!HL9.rev?`<button class="btn r" data-x="hlhi">Higher</button><button class="btn g" data-x="hllo">Lower</button>`:HL9.over?`<div class="qfact">Not this time. ${esc(HL9.b.title)}: ${K.fmt(fb)}.</div><button class="btn r" data-x="hlstart">Play again</button>`:`<button class="btn r" data-x="hlnext">Next</button>`}</div>`;
}

/* emoji guess */
const EG9={Action:'💥',Adventure:'🧭',Animation:'🎨',Comedy:'😂',Crime:'🕵️',Documentary:'🎥',Drama:'🎭',Family:'👪',Fantasy:'🧙',History:'🏛️',Horror:'👻',Music:'🎵',Mystery:'🔍',Romance:'❤️','Science Fiction':'🚀','TV Movie':'📺',Thriller:'😰',War:'⚔️',Western:'🤠'};
const EK9=[[/love|heart|kiss/,'💘'],[/death|dead|die|kill|murder/,'💀'],[/night|dark|shadow/,'🌙'],[/fear|scare|terror|nightmare/,'😱'],[/space|star|galaxy|universe|planet/,'🌌'],[/time|forever|future|past/,'⏳'],[/world|earth/,'🌍'],[/city|street/,'🌆'],[/road|journey/,'🛣️'],[/fire|burn/,'🔥'],[/sea|ocean|water|river/,'🌊'],[/money|gold|rich|steal/,'💰'],[/king|queen|crown/,'👑'],[/family|home|father|mother/,'🏠'],[/friend|together/,'🤝'],[/war|battle|fight/,'🛡️'],[/dream|magic/,'✨'],[/secret|truth/,'🗝️'],[/ghost|haunt|evil/,'👁️'],[/funny|laugh/,'🤣']];
function emojiOf(m){
  const o=[];(m.genres||[]).slice(0,2).forEach(g=>EG9[g]&&o.push(EG9[g]));const tx=(m.tagline||'').toLowerCase();
  for(const [re,e] of EK9){if(o.length>=4)break;if(re.test(tx)&&!o.includes(e))o.push(e)}
  if(o.length<3){const d=Math.floor((m.year||0)/10)*10,de={1950:'🎷',1960:'☮️',1970:'🕺',1980:'📼',1990:'💾',2000:'📀',2010:'📱',2020:'✨'}[d];if(de)o.push(de)}
  if(o.length<3&&m.runtime>=150)o.push('⏳');if(o.length<3&&m.runtime>0&&m.runtime<95)o.push('⚡');if(o.length<3)o.push('🎞️');
  return o.slice(0,4).join(' ');
}
const EM9={qs:[],i:0,sc:0,a:null,over:false};
function emNew(){
  const L=S.movies.filter(m=>m.status==='ok'&&(m.genres||[]).length);if(L.length<6)return false;
  EM9.qs=shuf(L).slice(0,8).map(m=>{const o=shuf([m.title,...shuf(L.filter(x=>x.id!==m.id)).slice(0,3).map(x=>x.title)]);return {m,e:emojiOf(m),o,a:o.indexOf(m.title)}});
  EM9.i=0;EM9.sc=0;EM9.a=null;EM9.over=false;return true;
}
function emojiV9(){
  if(!EM9.qs.length)return `<div class="qz"><h1>Emoji guess</h1><p style="color:#9ab;line-height:1.6">Each film is turned into a few emojis from its genres and tagline. Guess the title. Eight rounds, no plot spoilers.</p><button class="btn r" data-x="emstart">Start</button></div>`;
  if(EM9.over)return `<div class="qz"><div class="qp">Finished</div><div class="qscore">${EM9.sc} / ${EM9.qs.length}</div><button class="btn r" data-x="emstart">Play again</button></div>`;
  const q=EM9.qs[EM9.i],a=EM9.a;
  return `<div class="qz"><div class="qp">Round ${EM9.i+1} of ${EM9.qs.length} &nbsp;&bull;&nbsp; Score ${EM9.sc}</div><div class="emj">${q.e}</div>
   ${q.o.map((t,i)=>`<button class="qo${a!==null?(i===q.a?' ok':i===a?' no':''):''}" data-x="emans" data-i="${i}" ${a!==null?'disabled':''}>${esc(t)}</button>`).join('')}
   ${a!==null?`<div class="qfact">${esc(q.m.title)}${q.m.year?' ('+q.m.year+')':''}${q.m.tagline?' - '+esc(q.m.tagline):''}</div><button class="btn r" data-x="emnext">${EM9.i+1>=EM9.qs.length?'See score':'Next'}</button>`:''}</div>`;
}

/* streaks and badges */
function streaks(E){
  const days=[...new Set(E.map(e=>e.d))].sort(),T=d=>Date.parse(d+'T12:00:00');let best=0,run=0,prev=null;
  days.forEach(d=>{const t=T(d);run=prev!==null&&Math.round((t-prev)/864e5)===1?run+1:1;prev=t;best=Math.max(best,run)});
  let cur=0;if(days.length&&Math.round((T(td())-T(days[days.length-1]))/864e5)<=1){cur=1;for(let i=days.length-2;i>=0;i--){if(Math.round((T(days[i+1])-T(days[i]))/864e5)===1)cur++;else break}}
  return {cur,best,days:days.length};
}
function bctx(){
  const E=diaryAll(),W=S.movies.filter(m=>m.watched||(m.diary&&m.diary.length)),mo={},dd={},dr={};
  E.forEach(e=>{mo[e.d.slice(0,7)]=(mo[e.d.slice(0,7)]||0)+1;dd[e.d]=(dd[e.d]||0)+1});
  W.forEach(m=>m.director&&m.director.split(', ').forEach(d=>dr[d]=(dr[d]||0)+1));
  return {n:E.length,mo:Math.max(0,...Object.values(mo)),day:Math.max(0,...Object.values(dd)),wk:E.filter(e=>{const d=new Date(e.d+'T12:00:00').getDay();return d===5||d===6}).length,st:streaks(E),rew:E.filter(e=>e.rw).length,
   rated:S.movies.filter(m=>m.my_rating>0).length,decs:new Set(W.filter(m=>m.year).map(m=>Math.floor(m.year/10))).size,gen:new Set(W.flatMap(m=>m.genres||[])).size,epic:W.some(m=>m.runtime>=180)?1:0,dev:Math.max(0,...Object.values(dr))};
}
const BD9=[['first','First Reel','\u{1F3AC}','Log your first film',c=>[c.n,1]],['ten','Ten Club','\u{1F39F}\uFE0F','Log 10 films',c=>[c.n,10]],['hund','Centurion','\u{1F4AF}','Log 100 films',c=>[c.n,100]],
 ['mon','Binge Month','\u{1F4C5}','10 films in one month',c=>[c.mo,10]],['owl','Night Owl','\u{1F989}','Log 5 films on Friday or Saturday',c=>[c.wk,5]],['mar','Marathoner','\u{1F3C3}','3 films in one day',c=>[c.day,3]],
 ['s3','On a Roll','\u{1F525}','3 days in a row',c=>[c.st.best,3]],['s7','Week of Flames','\u{1F525}','7 days in a row',c=>[c.st.best,7]],['s30','Eternal Flame','\u{1F31F}','30 days in a row',c=>[c.st.best,30]],
 ['rew','Rewatcher','\u{1F501}','5 rewatches',c=>[c.rew,5]],['crit','Critic','\u2B50','Rate 25 films',c=>[c.rated,25]],['tt','Time Traveller','\u231B','Films from 5 different decades',c=>[c.decs,5]],
 ['gen','Genre Hopper','\u{1F308}','Watch 8 different genres',c=>[c.gen,8]],['epic','Epic Viewer','\u{1F3D4}\uFE0F','Watch a film of 3+ hours',c=>[c.epic,1]],['dev','Auteur Fan','\u{1F3A9}','3 films by one director',c=>[c.dev,3]]];
function badgesV9(list){
  const c=bctx();
  return bar9('Streaks &amp; badges',`<span style="color:#9ab;font-size:13px">Click an unlocked badge to replay its trophy.</span>`)
   +`<div class="flame"><div><b>${c.st.cur?'\u{1F525} ':''}${c.st.cur}</b><span>Current streak (days)</span></div><div><b>${c.st.best}</b><span>Longest streak</span></div><div><b>${c.st.days}</b><span>Days with a film</span></div><div><b>${c.n}</b><span>Films logged</span></div></div>`
   +`<div class="bdg">${BD9.map(b=>{const p=b[4](c),on=p[0]>=p[1];return `<div class="bd${on?' on':''}" ${on?`data-x="trophy" data-b="${b[0]}"`:''}><i>${b[2]}</i><b>${b[1]}</b><small>${b[3]}</small><div class="pbar"><u style="width:${Math.min(100,p[0]*100/p[1])}%"></u></div><small>${Math.min(p[0],p[1])} / ${p[1]}</small></div>`}).join('')}</div>`;
}
function trophy(b){
  if(!b)return;const e=document.createElement('div');e.className='trophy';e.innerHTML=`<i>\u{1F3C6}</i><b>${b[1]}</b><small>${b[3]}</small>`;document.body.appendChild(e);snd('win');setTimeout(()=>e.remove(),3300);
}
function badgeCheck(){
  if(!S.movies.length)return;
  const c=bctx(),un=BD9.filter(b=>{const p=b[4](c);return p[0]>=p[1]}).map(b=>b[0]);let seen=null;
  try{seen=JSON.parse(localStorage.getItem('ml_badges')||'null')}catch(e){}
  try{localStorage.setItem('ml_badges',JSON.stringify(un))}catch(e){}
  if(!seen)return;
  un.filter(i=>!seen.includes(i)).slice(0,3).forEach((i,k)=>setTimeout(()=>trophy(BD9.find(b=>b[0]===i)),k*3400));
}

/* mood picker */
const PG9={cozy:['Comedy','Family','Romance','Animation','Music'],tense:['Thriller','Horror','Crime','Mystery'],wild:['Action','Adventure','Science Fiction','Fantasy'],think:['Drama','Mystery','Science Fiction','History','Documentary','War'],off:['Comedy','Action','Adventure','Animation','Family','Fantasy']};
const PK9={a:'',b:'',c:''};
function pickV9(list){
  const opt=(q,v,t)=>`<button class="btn ${PK9[q]===v?'r':'g'}" data-x="pk" data-q="${q}" data-v="${v}">${t}</button>`;
  let h=bar9('Mood picker')+`<div class="qz" style="padding-top:30px"><h2>Cozy, tense or wild?</h2><div class="pqs">${opt('a','cozy','Cozy')}${opt('a','tense','Tense')}${opt('a','wild','Wild')}</div>
   <h2>Short or epic?</h2><div class="pqs">${opt('b','short','Short')}${opt('b','mid','In between')}${opt('b','epic','Epic')}</div>
   <h2>Think or switch off?</h2><div class="pqs">${opt('c','think','Think')}${opt('c','off','Switch off')}</div></div>`;
  if(!(PK9.a&&PK9.b&&PK9.c))return h;
  const sc=m=>{let s=0;const g=m.genres||[];if(g.some(x=>PG9[PK9.a].includes(x)))s+=2;if(g.some(x=>PG9[PK9.c].includes(x)))s+=2;const r=m.runtime||0;
    if(PK9.b==='short'&&r>0&&r<100)s+=2;else if(PK9.b==='epic'&&r>=135)s+=2;else if(PK9.b==='mid'&&r>=100&&r<135)s+=2;return s};
  let pool=list.filter(m=>m.status==='ok'&&!m.watched);if(pool.length<6)pool=list.filter(m=>m.status==='ok');
  const r=pool.map(m=>[m,sc(m)+Math.random()*.9+(m.rating||0)/20]).sort((a,b)=>b[1]-a[1]).slice(0,8).map(x=>x[0]);
  return h+`<div class="sh9" style="margin:0 4%">Tonight's picks</div><div class="grid" style="padding-top:12px">${r.map(m=>card(m)).join('')}</div>`;
}

/* ranking tournament */
const TN9={st:0,cur:[],nxt:[],i:0,elim:[],rd:1,champ:null};
function tnStart(){
  const src=($('#tn_src')||{}).value||'all',n=+(($('#tn_n')||{}).value||8);let L=S.movies.filter(m=>m.poster);
  if(src==='list')L=L.filter(m=>m.mylist);else if(src==='unw')L=L.filter(m=>!m.watched);else if(src==='top')L=L.filter(m=>m.rating>0).sort((a,b)=>b.rating-a.rating).slice(0,n*2);
  if(L.length<2){toast('Not enough films in that set.');return}
  let sz=2;while(sz*2<=Math.min(n,L.length))sz*=2;
  TN9.cur=shuf(L).slice(0,sz);TN9.nxt=[];TN9.i=0;TN9.elim=[];TN9.rd=1;TN9.champ=null;TN9.st=1;render();
}
function tnPick(k){
  const a=TN9.cur[TN9.i*2],b=TN9.cur[TN9.i*2+1];if(!a||!b)return;
  TN9.nxt.push(k?b:a);TN9.elim.push(k?a:b);TN9.i++;snd('click');
  if(TN9.i*2>=TN9.cur.length){if(TN9.nxt.length===1){TN9.champ=TN9.nxt[0];TN9.st=2;snd('win')}else{TN9.cur=TN9.nxt;TN9.nxt=[];TN9.i=0;TN9.rd++}}
  render();
}
function tnV9(){
  if(TN9.st===0)return bar9('Ranking tournament')+`<div class="qz" style="padding-top:30px"><p style="color:#9ab;line-height:1.6">Films go head to head. Click the one you prefer, or drag it onto the circle. The last one standing is your favourite.</p>
   <div class="frow" style="justify-content:center"><select id="tn_src"><option value="all">Any film</option><option value="top">Top rated</option><option value="list">My watchlist</option><option value="unw">Unwatched</option></select><select id="tn_n"><option value="8">8 films</option><option value="16">16 films</option></select><button class="btn r s" data-x="tnstart">Start</button></div></div>`;
  if(TN9.st===2){const rank=[TN9.champ,...TN9.elim.slice().reverse()];
    return bar9('Ranking tournament')+`<div class="qz" style="padding-top:30px"><div class="qp">Your champion</div><h1>${esc(TN9.champ.title)}</h1>${TN9.champ.poster?`<img src="/img/p/${TN9.champ.id}?v=${TN9.champ.v}" style="width:180px;border-radius:6px;box-shadow:0 0 30px #ffcf5a66" data-info="${TN9.champ.id}">`:''}
     <div class="rk">${rank.map((m,i)=>`<div><b>${i+1}</b>${esc(m.title)}${m.year?' ('+m.year+')':''}</div>`).join('')}</div><button class="btn r" data-x="tnagain">New tournament</button></div>`}
  const a=TN9.cur[TN9.i*2],b=TN9.cur[TN9.i*2+1],n=TN9.cur.length,nm=n===2?'Final':n===4?'Semifinal':n===8?'Quarterfinal':'Round of '+n;
  const p=(m,k)=>`<div class="tnp" draggable="true" data-k="${k}" data-x="tnpick">${m.poster?`<img src="/img/p/${m.id}?v=${m.v}" draggable="false">`:`<div class="fb" style="--h:${hue(m.title)}">${esc(m.title)}</div>`}<b>${esc(m.title)}</b><small style="color:#9ab">${[m.year,rt(m)].filter(Boolean).join(' &bull; ')}</small></div>`;
  return bar9('Ranking tournament',`<span style="color:#9ab;font-size:13px">${nm} &bull; match ${TN9.i+1} of ${n/2}</span>`)+`<div class="tnw">${p(a,0)}<div class="tnz" id="tnz">Drop your pick here</div>${p(b,1)}</div>`;
}
document.addEventListener('dragstart',e=>{const t=e.target.closest&&e.target.closest('.tnp');if(t){e.dataTransfer.setData('text/plain',t.dataset.k);e.dataTransfer.effectAllowed='move'}});
document.addEventListener('dragover',e=>{const z=e.target.closest&&e.target.closest('#tnz');if(z){e.preventDefault();z.classList.add('ov9')}});
document.addEventListener('dragleave',e=>{const z=e.target.closest&&e.target.closest('#tnz');if(z)z.classList.remove('ov9')});
document.addEventListener('drop',e=>{const z=e.target.closest&&e.target.closest('#tnz');if(z){e.preventDefault();const k=e.dataTransfer.getData('text/plain');if(k==='0'||k==='1')tnPick(+k)}});

/* cast reunion */
const RU9={sel:'',co:''};
function ruV9(list){
  const cnt={};list.forEach(m=>(m.cast||[]).forEach(a=>cnt[a]=(cnt[a]||0)+1));
  const names=Object.keys(cnt).filter(a=>cnt[a]>=2).sort((a,b)=>cnt[b]-cnt[a]||a.localeCompare(b));
  if(!names.length)return bar9('Cast reunion')+note9('Needs actors who appear in at least two of your films.');
  const sel=names.includes(RU9.sel)?RU9.sel:names[0],fl=list.filter(m=>(m.cast||[]).includes(sel)),co={};
  fl.forEach(m=>m.cast.forEach(a=>{if(a!==sel)(co[a]=co[a]||[]).push(m)}));
  const top=Object.entries(co).sort((a,b)=>b[1].length-a[1].length||a[0].localeCompare(b[0])).slice(0,12);
  const W=900,H=520,cx=W/2,cy=H/2,R=200,nodes=top.map(([n,l],i)=>{const a=i/top.length*6.2832-1.5708;return {n,l,x:cx+Math.cos(a)*R*1.3,y:cy+Math.sin(a)*R}});
  let g=nodes.map(o=>`<line x1="${cx}" y1="${cy}" x2="${o.x}" y2="${o.y}" stroke="#40bcf4" stroke-opacity=".5" stroke-width="${1+o.l.length*2}"/>`).join('');
  g+=nodes.map(o=>`<g data-x="rcnode" data-n="${esc(o.n)}" style="cursor:pointer"><circle cx="${o.x}" cy="${o.y}" r="${14+o.l.length*3}" fill="${RU9.co===o.n?'#f5c518':'#2c3440'}" stroke="#f5c518" stroke-width="2"/><text x="${o.x}" y="${o.y+4}" text-anchor="middle" fill="#fff" font-size="12" font-weight="700">${o.l.length}</text><text x="${o.x}" y="${o.y+32+o.l.length*3}" text-anchor="middle" fill="#def" font-size="12">${esc(o.n)}</text></g>`).join('');
  g+=`<circle cx="${cx}" cy="${cy}" r="48" fill="#ff8000"/><text x="${cx}" y="${cy+4}" text-anchor="middle" fill="#14181c" font-size="13" font-weight="700">${esc(sel.length>16?sel.slice(0,15)+'...':sel)}</text>`;
  const pk=RU9.co&&co[RU9.co]?co[RU9.co]:null;
  return bar9('Cast reunion',`<input class="in2" id="rcsel" list="rcdl" value="${esc(sel)}" placeholder="Actor"><datalist id="rcdl">${names.map(n=>`<option value="${esc(n)}">`).join('')}</datalist>`)
   +`<div style="padding:16px 4%"><svg viewBox="0 0 ${W} ${H}" style="width:100%;height:auto;background:#1c2228;border-radius:4px">${g}</svg><div class="hint">Orange: ${esc(sel)} (${fl.length} films in your library). Each circle is a co-star and the number is how many of your films they share. Click one to see them.</div>
   ${pk?`<div class="sh9">${esc(sel)} + ${esc(RU9.co)}</div><div class="grid" style="padding:10px 0">${pk.map(m=>card(m)).join('')}</div>`:''}</div>`;
}

/* watch party */
const PT9={t:null,id:null,end:0,_l:0};
function openParty(){
  const n=new Date(Date.now()+10*60000),v=String(n.getHours()).padStart(2,'0')+':'+String(n.getMinutes()).padStart(2,'0');
  showModal(`<button class="x" data-act="close">&#10005;</button><div class="setm"><h2>Watch party</h2><div class="hint">Pick a film and a start time. A full-screen countdown dims the lights, then opens the film in mpv.</div>
   <div class="frow"><input class="in2" id="pt_m" list="pt_dl" placeholder="Film title"><input class="in2" type="time" id="pt_t" value="${v}" style="flex:0 0 auto"><button class="btn r s" data-x="pstart">Start countdown</button></div>
   <datalist id="pt_dl">${S.movies.map(m=>`<option value="${esc(m.title)}${m.year?' ('+m.year+')':''}">`).join('')}</datalist></div>`);
}
function partyStart(){
  const val=(($('#pt_m')||{}).value||'').trim().toLowerCase(),m=S.movies.find(x=>(x.title+(x.year?' ('+x.year+')':'')).toLowerCase()===val)||S.movies.find(x=>x.title.toLowerCase()===val);
  if(!m){toast('Pick a film from the suggestions.');return}
  const hm=(($('#pt_t')||{}).value||'20:00').split(':').map(Number),d=new Date();d.setHours(hm[0],hm[1],0,0);if(d.getTime()<=Date.now()+1000)d.setDate(d.getDate()+1);
  closeModal();PT9.id=m.id;PT9.end=d.getTime();PT9._l=0;const old=$('#party');if(old)old.remove();
  document.body.insertAdjacentHTML('beforeend',`<div id="party"><div class="pd"></div><div class="pc">${m.poster?`<img src="/img/p/${m.id}?v=${m.v}">`:''}<div><div class="pt">${esc(m.title)}</div><div class="pn" id="pn">--:--</div><div class="ps" id="ps"></div><button class="btn g s" data-x="pcancel">Cancel</button></div></div></div>`);
  clearInterval(PT9.t);PT9.t=setInterval(partyTick,250);partyTick();
}
function partyTick(){
  const p=$('#party');if(!p){clearInterval(PT9.t);return}
  const left=Math.max(0,PT9.end-Date.now()),s=Math.ceil(left/1000),h=Math.floor(s/3600),mi=Math.floor(s%3600/60),se=s%60,f=x=>String(x).padStart(2,'0');
  $('#pn').textContent=(h?h+':':'')+f(mi)+':'+f(se);p.style.setProperty('--d',Math.max(0,Math.min(.92,1-left/90000)));
  $('#ps').textContent=left>90000?'Starts at '+new Date(PT9.end).toTimeString().slice(0,5):left>10000?'Lights dimming...':'Get comfy...';
  if(s<=10&&s>0&&PT9._l!==s){PT9._l=s;snd('tick')}
  if(left<=0){clearInterval(PT9.t);$('#ps').textContent='SHOWTIME';snd('win');play(PT9.id);setTimeout(()=>{const e=$('#party');if(e){e.style.opacity=0;setTimeout(()=>e.remove(),1200)}},3500)}
}

/* extras menu additions */
const X9=[['v:shelf','\u{1F4DA}','Shelf view','Posters as spines on a wooden shelf'],['v:timeline','\u{1F570}\uFE0F','Decade timeline','Oldest to newest, era-styled'],['v:bingo','\u{1F3AF}','Movie bingo','Ticks off from your diary'],['v:hol','\u2696\uFE0F','Higher or lower','Rating, runtime or year'],['v:emoji','\u{1F60E}','Emoji guess','Guess the film from emojis'],['v:badges','\u{1F525}','Streaks and badges','Trophies for your habits'],['v:pick','\u{1F9ED}','Mood picker','Three questions, tonight\'s films'],['v:tourney','\u{1F3C6}','Ranking tournament','Crown your favourite'],['v:reunion','\u{1F578}\uFE0F','Cast reunion','Who shares the screen with whom'],['party','\u23F0','Watch party','Countdown, dim the lights, play'],['dim','\u{1F505}','Lights down','Dim everything but the cursor']];
const _oe9=openExtras;
openExtras=function(){
  _oe9();const g=document.querySelector('.xg'),t=document.querySelector('.xt');
  if(g)g.insertAdjacentHTML('beforeend',X9.map(x=>`<button class="xb" data-x="${x[0]}"><span>${x[1]}</span><b>${x[2]}</b><small>${x[3]}</small></button>`).join(''));
  if(t)t.insertAdjacentHTML('beforeend',[['mq','Marquee lights',MQ9],['lbx','Letterbox bars and film grain',LBX9],['flip','Click a poster to flip it',FLIP9],['dust','Projector dust on Home',DUST9],['tod','Time-of-day colours',TOD9],['atm','Genre atmospheres in details',ATM9],['glow','Ambient glow on film pages',GLOW9],['case','Sideways poster tilt on hover',CASE9]].map(x=>`<label><input type="checkbox" id="x9_${x[0]}" ${x[2]?'checked':''}> ${x[1]}</label>`).join(''));
};

/* ---------- wiring ---------- */
const CV={mood:moodView,taste:tasteView,frame:frameView,tickets:ticketView};
const _r8=render;
render=function(){
  const v=S.view;
  if(CV[v]&&!(S.q||'').trim()&&!S.person&&S.movies.length){
    const y=scrollY;$('#app').innerHTML=CV[v](S.movies);scrollTo(0,y);v7After();
    if(v==='frame')fqStart();if(v==='mood')moodLearn();return;
  }
  _r8();
};
document.addEventListener('click',e=>{
  const t=e.target,x=t.closest&&t.closest('[data-x]');
  if(x){const a=x.dataset.x;
    if(a==='wall'){closeModal();wallOpen()}else if(a==='wallx')wallClose();
    else if(a==='roulette')openRoulette();else if(a==='double')openDouble();else if(a==='degrees')openDegrees();
    else if(a.startsWith('v:'))goView(a.slice(2));
    else if(a==='dmode'){S.dmode=S.dmode==='table'?'strip':'table';render()}
    else if(a==='rspin')rouletteSpin();
    else if(a==='dfnew'){DF.pair=pickPair();dfDraw()}
    else if(a==='sixgo')sixGo();else if(a==='sixrand')sixRand();
    else if(a==='tmode'){TS.mode=TS.mode==='mine'?'tmdb':'mine';render()}
    else if(a==='twatch'){TS.watched=!TS.watched;render()}
    else if(a==='fqstart')fqNew();else if(a==='fqnext')fqNext();else if(a==='fqans')fqAnswer(+x.dataset.i);
    return;
  }
  const td_=t.closest&&t.closest('.td');if(td_)openDetails(td_.dataset.id);
});
document.addEventListener('change',e=>{
  const id=e.target.id;
  if(id==='xs_sound'){SND.on=e.target.checked;lset('ml_snd',SND.on);$('#sbtn').innerHTML=SND.on?'&#128266;':'&#128263;';snd('click')}
  else if(id==='xs_spot'){SPOT=e.target.checked;lset('ml_spot',SPOT);if(!SPOT)spOff()}
  else if(id==='xs_idle'){IDLE=e.target.checked;lset('ml_idle',IDLE)}
  else if(id==='dfend'){DF.end=e.target.value||'00:00';dfDraw()}
  else if(id==='dfunw'){DF.unw=e.target.checked;DF.pair=pickPair();dfDraw()}
});
/* ---------- v9.1: minimal hero + fresh banners when returning to Home ---------- */
{const st=document.createElement('style');st.textContent=`
.hero{height:56vh;min-height:360px}
.slide .in{max-width:none;padding:30px 4% 6vh}
.slide h1{font-family:"Helvetica Neue",Helvetica,Arial,sans-serif;font-weight:300;font-size:clamp(20px,2.3vw,32px);line-height:1.35;letter-spacing:.4px;margin:0 0 12px;text-shadow:0 2px 14px #000b}
.slide h1 br{display:block;content:"";margin:0}
.slide .hsub{font-size:11.5px;letter-spacing:2.2px;text-transform:uppercase;color:var(--mute);margin:0 0 22px;font-weight:400}
.slide .in .btn{padding:7px 16px;font-size:11px;letter-spacing:1px;background:transparent;border:1px solid #ffffff55;color:#fff;margin:0 5px}
.slide .in .btn:hover{background:#ffffff1f}
.slide .in .btn.r{background:var(--acb);border-color:var(--acb)}.slide .in .btn.r:hover{background:#00c030}
`;document.head.appendChild(st)}
document.querySelectorAll('.tab').forEach(t=>t.addEventListener('click',()=>{if(t.dataset.view==='home'&&S.view!=='home'){S.heroIds=[];S.hi=0}},true));
const _gv9=goView;goView=function(v){if(v==='home'&&S.view!=='home'){S.heroIds=[];S.hi=0}_gv9(v)};
/* ---------- v9.2: cinematic top-left hero text, new font every launch ---------- */
{
const FN=[
 ["Cinzel","'Cinzel','Trajan Pro','Palatino Linotype',serif",600,'uppercase','.14em','clamp(24px,2.8vw,42px)','normal'],
 ["Bebas+Neue","'Bebas Neue',Impact,'Arial Narrow',sans-serif",400,'uppercase','.07em','clamp(34px,4.2vw,64px)','normal'],
 ["Oswald:wght@500","'Oswald','Franklin Gothic Medium','Arial Narrow',sans-serif",500,'uppercase','.09em','clamp(28px,3.3vw,50px)','normal'],
 ["Playfair+Display:ital,wght@1,700","'Playfair Display',Georgia,serif",700,'none','.01em','clamp(30px,3.6vw,54px)','italic'],
 ["Cormorant+Garamond:ital,wght@1,500","'Cormorant Garamond',Garamond,Georgia,serif",500,'none','.01em','clamp(34px,4.2vw,62px)','italic'],
 ["Anton","'Anton',Impact,sans-serif",400,'uppercase','.05em','clamp(30px,3.6vw,56px)','normal'],
 ["Syncopate:wght@700","'Syncopate','Century Gothic',sans-serif",700,'uppercase','.2em','clamp(18px,2vw,30px)','normal'],
 ["Limelight","'Limelight','Bodoni MT',Georgia,serif",400,'none','.03em','clamp(30px,3.6vw,54px)','normal'],
 ["Special+Elite","'Special Elite','Courier New',monospace",400,'none','.02em','clamp(22px,2.6vw,38px)','normal'],
 ["Michroma","'Michroma','Bahnschrift',sans-serif",400,'uppercase','.12em','clamp(18px,2.1vw,32px)','normal'],
 ["Abril+Fatface","'Abril Fatface','Bodoni MT',Georgia,serif",400,'none','.01em','clamp(30px,3.6vw,56px)','normal'],
 ["Josefin+Sans:wght@300","'Josefin Sans','Century Gothic','Trebuchet MS',sans-serif",300,'uppercase','.22em','clamp(22px,2.6vw,40px)','normal']
];
let last=-1;try{last=+localStorage.getItem('ml_hfont')}catch(e){}
let k;do{k=Math.floor(Math.random()*FN.length)}while(k===last&&FN.length>1);
try{localStorage.setItem('ml_hfont',k)}catch(e){}
const f=FN[k];
const lk=document.createElement('link');lk.rel='stylesheet';lk.href='https://fonts.googleapis.com/css2?family='+f[0]+'&display=swap';document.head.appendChild(lk);
const st=document.createElement('style');st.textContent=`
.hero{height:80vh;min-height:540px}
.cap{left:auto!important;right:4%;bottom:14vh!important;text-align:right!important;max-width:44%}
.cap .tlogo{display:block;margin:0 0 10px auto;max-width:min(440px,100%);max-height:160px;object-fit:contain;filter:drop-shadow(0 4px 18px #000d)}
.cap b.tt{display:block;font-size:clamp(26px,3vw,46px);line-height:1.1;margin-bottom:6px}
.cap span{font-size:12.5px;color:#cfd8e0}
.cap .ctag{font-size:clamp(13px,1.25vw,17px);font-style:italic;letter-spacing:.4px;color:#e6edf3;margin:0 0 12px auto;max-width:100%;text-shadow:0 1px 8px #000}
.slide{align-items:flex-start;justify-content:flex-start;text-align:left}
.slide .in{max-width:760px;margin:0;padding:64px 4% 0}
.slide h1{font-family:${f[1]};font-weight:${f[2]};text-transform:${f[3]};letter-spacing:${f[4]};font-size:${f[5]};font-style:${f[6]};line-height:1.2;margin:0 0 14px;text-shadow:0 2px 18px #000c,0 0 2px #0008}
.slide h1::before{content:"";display:block;width:64px;height:3px;background:linear-gradient(90deg,#ff8000,var(--ac),#40bcf4);margin-bottom:18px}
.slide .hsub{font-size:11.5px;letter-spacing:2.6px;text-transform:uppercase;color:#cfd8e0;margin:0 0 22px;text-shadow:0 1px 8px #000}
.slide .in .btn{margin:0 10px 0 0}
`;document.head.appendChild(st);
}
/* ---------- Letterboxd import + films not on this PC ---------- */
{const st=document.createElement('style');st.textContent=`
.hb::before{display:none!important}
.hb{border:0!important;box-shadow:none!important;filter:none!important}
.hb:nth-child(1){background:#ff8000!important}
.hb:nth-child(2){background:var(--ac)!important;color:var(--bg)!important}
.hb:nth-child(3){background:#40bcf4!important;color:var(--bg)!important}
.hb:hover{transform:scale(1.1)!important;filter:brightness(1.1)!important}
.hb.on{box-shadow:0 0 0 2px #fff!important}
.oc9 .poster{position:relative}
.offn{margin:20px 4%;background:var(--s2);border-left:4px solid var(--ac);border-radius:3px;padding:14px 16px;color:#bcd;line-height:1.6;font-size:14px}
`;document.head.appendChild(st)}
let OFF={loaded:false,off:[],total:0,pending:0,f:'all',sort:'title',busy:false};
function ensureOff(){if(!OFF.loaded&&!OFF.busy&&!OFF.sch){OFF.sch=1;setTimeout(()=>{OFF.sch=0;loadOff()},0)}}
async function loadOff(){
  OFF.busy=true;const first=!OFF.loaded,prevN=(OFF.off||[]).length,prevP=OFF.pending;
  try{const d=await api('/api/lb');OFF.off=d.off||[];OFF.total=d.total||0;OFF.pending=d.pending||0;OFF.err=d.err||''}catch(e){}
  OFF.loaded=true;OFF.busy=false;
  const changed=first||OFF.off.length!==prevN;
  if(S.view==='offdev'){if(changed||OFF.pending!==prevP)render()}
  else if(changed&&['profile','diary','recap','stats','home'].includes(S.view))render();
  if(OFF.pending>0&&!OFF.err)setTimeout(()=>{if(S.view==='offdev'&&!OFF.busy)loadOff()},4000);
}
const offStars=r=>'\u2605'.repeat(Math.floor(r))+(r-Math.floor(r)>=.5?'\u00BD':'');
const offLast=r=>(r.d||[]).map(e=>e.d).sort().pop()||'';
function offList(){
  let L=OFF.off.slice();
  if(OFF.f==='watched')L=L.filter(r=>r.w);else if(OFF.f==='watchlist')L=L.filter(r=>r.wl&&!r.w);else if(OFF.f==='rated')L=L.filter(r=>r.r>0);
  const s=OFF.sort;
  L.sort(s==='year'?(a,b)=>(b.y||0)-(a.y||0)||a.t.localeCompare(b.t):s==='rating'?(a,b)=>(b.r||0)-(a.r||0)||a.t.localeCompare(b.t):s==='recent'?(a,b)=>offLast(b).localeCompare(offLast(a))||a.t.localeCompare(b.t):(a,b)=>a.t.localeCompare(b.t));
  return L;
}
const offCard=r=>`<div class="card oc9" data-off="${esc(r.k)}"><div class="poster"><div class="fb" style="--h:${hue(r.t)}">${esc(r.t)}</div>${r.p?`<img loading="lazy" src="https://image.tmdb.org/t/p/w342${r.p}" onload="this.classList.add('ld')" onerror="this.remove()">`:''}${r.w?'<span class="seen">&#10003;</span>':''}</div><div class="ct">${esc(r.t)}</div><div class="cm">${r.y||''}${r.wl&&!r.w?' &bull; watchlist':''}</div>${r.r?`<div class="lbs">${offStars(r.r)}</div>`:''}</div>`;
function offView(){
  ensureOff();
  const L=offList(),o=(v,t,c)=>`<option value="${v}" ${c===v?'selected':''}>${t}</option>`;
  let h=`<div class="bar"><h2>Films not on this PC</h2>
   <select id="off_f">${o('all','All',OFF.f)}${o('watched','Watched',OFF.f)}${o('watchlist','Watchlist',OFF.f)}${o('rated','Rated',OFF.f)}</select>
   <select id="off_s">${o('title','A - Z',OFF.sort)}${o('year','Newest',OFF.sort)}${o('rating','My rating',OFF.sort)}${o('recent','Recently watched',OFF.sort)}</select>
   <label class="btn r s" for="lbfile" style="margin:0;cursor:pointer">Import Letterboxd zip or CSV</label><input type="file" id="lbfile" multiple accept=".csv,.zip" style="display:none">
   <button class="btn g s" data-x="lbsync">Re-sync with library</button><button class="btn g s" data-x="lbclear">Remove all</button>
   <span style="color:#9ab;font-size:13px">${OFF.loaded?L.length+' films':''}</span></div>`;
  if(!OFF.loaded)return h+'<div class="offn">Loading...</div>';
  if(!OFF.total)return h+`<div class="offn"><b>Bring your Letterboxd history here.</b><br>On Letterboxd open Settings, then Import &amp; Export, then Export your data. Pick the downloaded zip (or its diary.csv, ratings.csv, watched.csv and watchlist.csv files) with the green button above. Films you have on this PC get their ratings, watched dates and watchlist filled in automatically. Every other film lands here.</div>`;
  if(OFF.err)h+=`<div class="offn" style="margin-bottom:0;border-left-color:#ff8000">${esc(OFF.err)}</div>`;else if(OFF.pending>0)h+=`<div class="offn" style="margin-bottom:0">Fetching posters from TMDB... ${OFF.pending} left.</div>`;
  const N=OFF.n||120;if(L.length>N)setTimeout(offObs,0);
  return h+(L.length?`<div class="grid">${L.slice(0,N).map(offCard).join('')}</div>${L.length>N?'<div id="offmore" style="height:60px"></div>':''}`:'<div class="offn">Nothing in this filter.</div>');
}
function openOff(k){
  const r=OFF.off.find(x=>x.k===k)||(OFF.tmp||{})[k];if(!r)return;
  const ds=(r.d||[]).slice().sort().reverse();
  showModal(`<button class="x" data-act="close">&#10005;</button>
  <div class="lbp" style="margin-top:0;padding-top:44px;grid-template-columns:210px 1fr">
   <div class="lbl"><div class="lbpost">${r.p?`<img src="https://image.tmdb.org/t/p/w342${r.p}" alt="">`:`<div class="fb" style="--h:${hue(r.t)}">${esc(r.t)}</div>`}</div></div>
   <div class="lbm"><h1 class="lbt">${esc(r.t)}${r.y?` <small>${r.y}</small>`:''}</h1>
    <div class="lbtag">Not on this PC</div>
    <div class="lbkv"><b>Status</b><span>${r.w?'Watched':r.wl?'On your Letterboxd watchlist':'Logged'}</span></div>
    ${r.r?`<div class="lbkv"><b>Your rating</b><span class="lbs" style="font-size:20px;letter-spacing:0">${offStars(r.r)}</span></div>`:''}
    ${r.v?`<div class="lbkv"><b>TMDB</b><span>${Number(r.v).toFixed(1)} / 10</span></div>`:''}
    ${ds.length?`<div class="lbkv"><b>Diary</b><span>${ds.map(e=>esc(e.d)+(e.rw?' (rewatch)':'')).join('<br>')}</span></div>`:''}
    <div class="acts" style="margin-top:22px">${r.u?`<a class="btn r s" target="_blank" rel="noopener" href="${esc(r.u)}">Open on Letterboxd</a>`:''}
     ${r.tid?`<a class="btn g s" target="_blank" rel="noopener" href="https://www.themoviedb.org/movie/${r.tid}">TMDB page</a>`:''}
     <a class="btn g s" target="_blank" rel="noopener" href="https://www.youtube.com/results?search_query=${encodeURIComponent(r.t+' '+(r.y||'')+' official trailer')}">Find trailer</a>
     <button class="btn g s" data-x="lbdel" data-k="${esc(r.k)}">Remove from this list</button></div>
   </div></div>`);
}
document.addEventListener('click',e=>{
  const c=e.target.closest&&e.target.closest('[data-off]');
  if(c&&!e.target.closest('[data-x="favdel"]')){e.stopPropagation();e.preventDefault();openOff(c.dataset.off)}
},true);
document.addEventListener('click',async e=>{
  const x=e.target.closest&&e.target.closest('[data-x]');if(!x)return;const a=x.dataset.x;
  if(a==='lbsync'){const r=await api('/api/lb/sync',{});await loadMovies();await loadOff();toast('Synced. '+(r.off||0)+' films are not on this PC.')}
  else if(a==='lbclear'){if(!OFF.off.length){toast('Nothing to remove.');return}if(!confirm('Remove all '+OFF.off.length+' films not on this PC from the app? Your files and Letterboxd account are not touched. You can import the zip again any time.'))return;const r=await api('/api/lb/clear',{});await loadOff();toast('Removed '+(r.removed||0)+' films.')}
  else if(a==='lbdel'){await api('/api/lb/del',{key:x.dataset.k});closeModal();await loadOff()}
});
document.addEventListener('change',async e=>{
  const t=e.target;
  if(t.id==='off_f'){OFF.f=t.value;OFF.n=120;render()}
  else if(t.id==='off_s'){OFF.sort=t.value;OFF.n=120;render()}
  else if(t.id==='lbfile'&&t.files&&t.files.length){
    const files=[...t.files];t.value='';toast('Importing...');const out=[];
    for(const f of files){const b64=await new Promise(res=>{const r=new FileReader();r.onload=()=>res(String(r.result).split(',')[1]||'');r.readAsDataURL(f)});out.push({name:f.name,b64})}
    const r=await api('/api/lb/import',{files:out});
    if(r.error){toast(r.error);return}
    toast('Imported '+r.films+' films. '+r.off+' are not on this PC.');await loadMovies();OFF.loaded=false;await loadOff();
  }
});
Object.assign(CV,{offdev:offView});
/* ---------- Letterboxd extras: half stars, log form, profile, histogram, calendar, ranked lists, where to watch, activity ---------- */
{const st=document.createElement('style');st.textContent=`
.stars span.half,.lbs5 span.half,.lgs span.half{background:linear-gradient(90deg,var(--ac) 50%,var(--s2) 50%);-webkit-background-clip:text;background-clip:text;color:transparent!important}
.lgs span{font-size:30px;cursor:pointer;color:var(--s2)}.lgs span.on{color:var(--ac)}
.lgf .lgrow{display:flex;align-items:center;gap:12px;margin:12px 0;flex-wrap:wrap}.lgf .lgrow>label:first-child{width:56px;color:var(--mute);font-size:12px;letter-spacing:1px;text-transform:uppercase}
.lgck{color:var(--mute);font-size:13px;display:flex;gap:6px;align-items:center}
.lgf textarea,.lgf input.in2{width:100%;box-sizing:border-box;margin-top:4px}.lgf .lgrow input.in2{width:auto}
.lgheart{font-size:32px;color:var(--line);cursor:pointer;margin-left:6px}.lgheart.on{color:#ff8000}
.lgfilm{display:flex;gap:12px;align-items:center;margin:8px 0}.lgfilm img{width:56px;border-radius:3px}.lgfilm b{display:block;color:#fff}.lgfilm span{color:var(--mute);font-size:13px}
.lgrev{font-size:12.5px;color:#bcd;margin-top:3px;white-space:pre-line}.lgrev i{color:#ff8000;font-style:normal;font-size:11px;letter-spacing:1px;text-transform:uppercase}.lgtags{font-size:12px;color:#40bcf4}
.pro{padding:84px 4% 60px}.prh{display:flex;align-items:center;gap:22px;flex-wrap:wrap;border-bottom:1px solid var(--line);padding-bottom:20px}
.pav{width:84px;height:84px;border-radius:50%;background:linear-gradient(135deg,#ff8000,var(--ac),#40bcf4);color:var(--bg);font-size:40px;font-weight:700;display:flex;align-items:center;justify-content:center}
.prn{font-size:30px;color:#fff;font-weight:700}.prn a{font-size:12px;font-weight:400;margin-left:10px;color:var(--mute);cursor:pointer;border-bottom:1px dotted #678}
.prs{display:flex;gap:26px;margin-left:auto;flex-wrap:wrap}.prs div{text-align:center}.prs b{display:block;font-size:26px;color:#fff;font-weight:400}.prs span{font-size:11px;letter-spacing:1px;text-transform:uppercase;color:#678}
.prsec{font-size:12.5px;font-weight:600;letter-spacing:1.1px;text-transform:uppercase;color:var(--mute);border-bottom:1px solid var(--line);padding-bottom:6px;margin:28px 0 12px}
.fav4{display:grid;grid-template-columns:repeat(4,minmax(0,170px));gap:14px}
.fvs{position:relative;aspect-ratio:2/3;border-radius:4px;background:var(--s1);border:1px dashed var(--line);display:flex;align-items:center;justify-content:center;color:#678;font-size:30px;cursor:pointer;overflow:hidden}
.fvs img{position:absolute;inset:0;width:100%;height:100%;object-fit:cover}.fvs .fvx{position:absolute;top:4px;right:4px;z-index:3;background:color-mix(in srgb,var(--bg) 80%,transparent);color:var(--mute);font-size:12px;width:22px;height:22px;border-radius:50%;display:none;align-items:center;justify-content:center}.fvs:hover .fvx{display:flex}
.fvs.has{border:1px solid #ffffff26}
.pra{display:flex;flex-direction:column}.pra .it{display:flex;gap:12px;align-items:center;padding:8px 0;border-bottom:1px solid var(--s2);cursor:pointer}.pra img{width:42px;border-radius:3px}.pra .it:hover b{color:var(--ac)}
.pra b{color:#fff;font-weight:600}.pra .g{color:var(--ac);margin-left:8px}.pra .hrt{color:#ff8000;margin-left:6px}.pra small{margin-left:auto;color:#678}
.hist{max-width:560px}.hbars{display:flex;gap:4px;align-items:flex-end;height:110px;background:var(--s1);padding:8px 8px 0;border-radius:4px}
.hb9{flex:1;height:100%;display:flex;align-items:flex-end}.hb9 i{display:block;width:100%;background:var(--line);border-radius:2px 2px 0 0}.hb9:hover i{background:var(--ac)}
.hax{display:flex;justify-content:space-between;align-items:center;margin-top:6px;font-size:12px}.hax .g{color:var(--ac)}.hav{font-size:28px;color:var(--mute)}.hav small{font-size:12px}
.calh{display:flex;align-items:center;gap:12px}.calg{display:grid;grid-template-columns:repeat(7,1fr);gap:6px;padding:14px 4% 50px}
.calw{font-size:11px;letter-spacing:1px;text-transform:uppercase;color:#678;text-align:center;padding:4px 0}
.cald{min-height:116px;background:var(--s1);border:1px solid var(--s2);border-radius:4px;padding:6px;position:relative}.cald.e{background:transparent;border:0}
.cald .dn{font-size:12px;color:#678}.cald .ps{display:flex;gap:4px;margin-top:4px}.cald img{width:44px;aspect-ratio:2/3;object-fit:cover;border-radius:3px;cursor:pointer}.cald img:hover{outline:2px solid #40bcf4}
.cald .pl2{position:absolute;right:6px;bottom:6px;font-size:11px;color:var(--mute)}.cald.t{border-color:var(--ac)}
.rlg{display:grid;grid-template-columns:repeat(auto-fill,minmax(260px,1fr));gap:14px;padding:18px 4% 40px}
.rlt{background:var(--s1);border:1px solid var(--s2);border-radius:4px;padding:14px;cursor:pointer;transition:transform .2s}.rlt:hover{transform:translateY(-3px);border-color:var(--line)}
.rls{position:relative;height:120px;margin-bottom:10px}.rls img{position:absolute;top:0;height:120px;border-radius:3px;box-shadow:4px 0 10px #000a;border:1px solid #ffffff22}
.rlt b{display:block;color:#fff}.rlt small{color:#678;display:block;margin:2px 0 6px}.rlt span{color:var(--mute);font-size:12.5px}
.rldesc{margin:14px 4% 0;color:#bcd;line-height:1.6;max-width:760px}.rlc{position:relative}.rln{position:absolute;top:6px;left:6px;z-index:8;background:var(--bg);color:var(--mute);font-size:11px;padding:1px 6px;border-radius:2px}
.rle{display:flex;gap:10px;align-items:center;padding:6px 0;border-bottom:1px solid var(--s2);color:#def;font-size:13px}.rle .n{width:24px;color:#678}.rle .t{flex:1}.rle a{cursor:pointer;color:var(--mute);padding:0 5px}.rle a:hover{color:var(--ac)}
.actw{display:flex;gap:10px;overflow-x:auto;padding:4px 0 8px}.act9{flex:none;width:92px;cursor:pointer}.act9 img,.act9 .fb{width:92px;aspect-ratio:2/3;object-fit:cover;border-radius:4px;display:block;font-size:10px}.act9:hover img{outline:3px solid #40bcf4;outline-offset:-3px}
.actb{font-size:11px;margin-top:3px;white-space:nowrap}.actb .g{color:var(--ac)}.actb .hrt{color:#ff8000;margin-left:3px}.actb .rw9{color:#678;margin-left:3px}
.wtwr{display:flex;align-items:center;gap:8px;padding:5px 12px}.wtwr img{width:26px;height:26px;border-radius:5px}.wtwr span{flex:1;color:#def;font-size:12.5px}.wtwr em{font-style:normal;font-size:10px;letter-spacing:.8px;color:#678;text-transform:uppercase}
.lbbh select{background:var(--bg);color:var(--mute);border:0;font-size:11px;padding:2px 4px;border-radius:3px;max-width:110px}
`;document.head.appendChild(st)}
/* half-star click, log form intercepts */
let LG={id:'',rating:0,liked:false};
const lgStars=()=>[1,2,3,4,5].map(n=>`<span data-lgs="${n}" class="${n<=LG.rating?'on':(n-.5===LG.rating?'half':'')}">&#9733;</span>`).join('');
openLog=function(id){
  const m=id?S.movies.find(x=>x.id===id):null;
  LG={id:m?m.id:'',rating:m?(m.my_rating||0):0,liked:m?!!m.liked:false};
  showModal(`<button class="x" data-act="close">&#10005;</button><div class="setm lgf"><h2>${m?'I watched...':'Log a film'}</h2>
   ${m?`<div class="lgfilm">${m.poster?`<img src="/img/p/${m.id}?v=${m.v}">`:''}<div><b>${esc(m.title)}</b><span>${m.year||''}</span></div></div>`:`<input class="in2" id="lgq" placeholder="Search your library..." autocomplete="off"><div class="lst" id="lgres"></div><div id="lgpick"></div>`}
   <div class="lgrow"><label>Date</label><input class="in2" type="date" id="lgd" value="${td()}"><label class="lgck"><input type="checkbox" id="lgr" ${m&&(m.diary||[]).length?'checked':''}> I've watched this before</label></div>
   <div class="lgrow"><label>Rating</label><span class="stars lgs" id="lgst">${lgStars()}</span><span class="lgheart${LG.liked?' on':''}" id="lgh" data-x="lglike" title="Like">&#9829;</span></div>
   <textarea class="in2" id="lgrv" rows="4" placeholder="Add a review..."></textarea>
   <div class="lgrow"><label class="lgck"><input type="checkbox" id="lgsp"> Contains spoilers</label></div>
   <input class="in2" id="lgtg" placeholder="Tags (comma separated)">
   <div class="acts" style="margin-top:14px"><button class="btn r" data-x="lgsave">Save</button></div></div>`);
  if(!m&&$('#lgq'))$('#lgq').focus();
};
document.addEventListener('click',async e=>{
  const t=e.target;if(!t.closest)return;
  const lg=t.closest('[data-lgs]');
  if(lg){e.stopPropagation();const r=lg.getBoundingClientRect(),n=+lg.dataset.lgs,v=n-(e.clientX-r.left<r.width/2?.5:0);LG.rating=LG.rating===v?0:v;$('#lgst').innerHTML=lgStars();return}
  const sr=t.closest('[data-star]');
  if(sr){e.stopPropagation();e.preventDefault();const id=sr.dataset.id,m=S.movies.find(x=>x.id===id),r=sr.getBoundingClientRect(),n=+sr.dataset.star,v=n-(e.clientX-r.left<r.width/2?.5:0);
    const rr=await api('/api/rating',{id,value:m&&m.my_rating===v?0:v});await loadMovies();openDetails(id);if(rr&&rr.diary)toast('Rated and added to your diary');return}
  const ld=t.closest('[data-act="lgdo"]');
  if(ld){e.stopPropagation();e.preventDefault();const m=S.movies.find(x=>x.id===ld.dataset.id);
    if(m){LG.id=m.id;LG.rating=m.my_rating||0;LG.liked=!!m.liked;$('#lgst').innerHTML=lgStars();$('#lgh').classList.toggle('on',LG.liked);$('#lgr').checked=(m.diary||[]).length>0;$('#lgres').innerHTML='';
      $('#lgpick').innerHTML=`<div class="lgfilm">${m.poster?`<img src="/img/p/${m.id}?v=${m.v}">`:''}<div><b>${esc(m.title)}</b><span>${m.year||''}</span></div></div>`}return}
  const dl=t.closest('[data-act="dlog"]');
  if(dl){e.stopPropagation();e.preventDefault();openLog(dl.dataset.id)}
},true);

/* ratings histogram */
function histHtml(list,extra){
  const c=Array(10).fill(0);let n=0,sum=0;list.forEach(m=>{const r=m.my_rating;if(r>0){c[Math.round(r*2)-1]++;n++;sum+=r}});(extra||[]).forEach(r=>{if(r>0){c[Math.round(r*2)-1]++;n++;sum+=r}});
  if(!n)return '<div class="hint">Rate some films to see your ratings chart.</div>';
  const mx=Math.max(...c);
  return `<div class="hist"><div class="hbars">${c.map((v,i)=>`<div class="hb9" title="${v} film${v===1?'':'s'} rated ${(i+1)/2}"><i style="height:${Math.max(2,v*100/mx)}%"></i></div>`).join('')}</div><div class="hax"><span class="g">&#9733;</span><span class="hav">${(sum/n).toFixed(1)}<small> average &bull; ${n} rated</small></span><span class="g">&#9733;&#9733;&#9733;&#9733;&#9733;</span></div></div>`;
}
{const _sv=statsView;statsView=function(l){return _sv(l)+`<div style="padding:0 4% 50px"><div class="prsec">Ratings</div>${histHtml(l)}</div>`}}

/* profile */
const favIds=()=>{try{return JSON.parse(localStorage.getItem('ml_fav4')||'[]')}catch(e){return []}};
function profV(list){
  const name=localStorage.getItem('ml_name')||'You',E=diaryAll(),yr=String(new Date().getFullYear());
  const w=list.filter(m=>m.watched||(m.diary&&m.diary.length)),hrs=Math.round(w.reduce((a,m)=>a+(m.runtime||0),0)/60);
  const lists=((S.st&&S.st.colls)||[]).length+((S.st&&S.st.rlists)||[]).length;
  const fav=favIds().map(id=>list.find(m=>m.id===id)||null);while(fav.length<4)fav.push(null);
  return `<div class="pro"><div class="prh"><div class="pav">${esc((name[0]||'?').toUpperCase())}</div><div class="prn">${esc(name)}<a data-x="pname">edit name</a><a data-x="wrapped" style="margin-left:14px;color:#f5c518;border-color:#f5c518">Wrapped</a></div>
   <div class="prs"><div><b>${w.length}</b><span>Films</span></div><div><b>${E.filter(e=>e.d.startsWith(yr)).length}</b><span>This year</span></div><div><b>${hrs}</b><span>Hours</span></div><div><b>${list.filter(m=>m.liked).length}</b><span>Liked</span></div><div><b>${lists}</b><span>Lists</span></div></div></div>
   <div class="prsec">Diary</div>${heatHtml()}
   <div class="prsec">Favorite films</div><div class="fav4">${fav.slice(0,4).map((m,i)=>m?`<div class="fvs has" data-info="${m.id}" title="${esc(m.title)}"><img src="/img/p/${m.id}?v=${m.v}"><span class="fvx" data-x="favdel" data-i="${i}">&#10005;</span></div>`:`<div class="fvs" data-x="favpick" data-i="${i}">+</div>`).join('')}</div>
   <div class="prsec">Recent activity</div><div class="pra">${E.slice(0,8).map(e=>`<div class="it" data-info="${e.m.id}">${e.m.poster?`<img src="/img/p/${e.m.id}?v=${e.m.v}">`:''}<b>${esc(e.m.title)}</b><span>${e.m.year||''}</span><span class="g">${hst(e.m.my_rating)}</span>${e.m.liked?'<span class="hrt">&#9829;</span>':''}<small>${esc(e.d)}${e.rw?' &#8635;':''}</small></div>`).join('')||'<div class="hint">Nothing logged yet.</div>'}</div>
   <div class="prsec">Ratings</div>${histHtml(list)}</div>`;
}
function favPick(i){
  showModal(`<button class="x" data-act="close">&#10005;</button><div class="setm"><h2>Pick a favorite</h2><input class="in2" id="fvq" placeholder="Search your library..." autocomplete="off" style="width:100%"><div class="lst" id="fvres" data-i="${i}"></div></div>`);$('#fvq').focus();
}
document.addEventListener('input',e=>{
  const id=e.target.id;
  if(id==='fvq'){const q=e.target.value.trim().toLowerCase(),box=$('#fvres');if(!q){box.innerHTML='';return}
    box.innerHTML=S.movies.filter(m=>m.title.toLowerCase().includes(q)).sort((a,b)=>a.title.localeCompare(b.title)).slice(0,8).map(m=>`<div class="li">${m.poster?`<img class="pth" src="/img/p/${m.id}?v=${m.v}">`:'<div class="pth"></div>'}<div class="n">${esc(m.title)}${m.year?' ('+m.year+')':''}</div><button class="btn r s" data-x="favset" data-id="${m.id}" data-i="${box.dataset.i}">Pick</button></div>`).join('')||'<div class="hint">No match.</div>'}
  else if(id==='rlq'){const q=e.target.value.trim().toLowerCase(),box=$('#rlres');if(!q){box.innerHTML='';return}
    box.innerHTML=S.movies.filter(m=>m.title.toLowerCase().includes(q)&&!RLE.ids.includes(m.id)).sort((a,b)=>a.title.localeCompare(b.title)).slice(0,8).map(m=>`<div class="li">${m.poster?`<img class="pth" src="/img/p/${m.id}?v=${m.v}">`:'<div class="pth"></div>'}<div class="n">${esc(m.title)}${m.year?' ('+m.year+')':''}</div><button class="btn r s" data-x="rladd" data-id="${m.id}">Add</button></div>`).join('')||'<div class="hint">No match.</div>'}
});

/* diary calendar */
function calV(list){
  const E=diaryAll();let cm=S.cm;if(!cm||!/^\d{4}-\d{2}$/.test(cm))cm=(E[0]?E[0].d:td()).slice(0,7);S.cm=cm;
  const Y=+cm.slice(0,4),M=+cm.slice(5,7),days=new Date(Y,M,0).getDate(),off=(new Date(Y,M-1,1).getDay()+6)%7,by={};
  E.filter(e=>e.d.startsWith(cm)).forEach(e=>{const d=+e.d.slice(8,10);(by[d]=by[d]||[]).push(e)});
  let cells='';for(let i=0;i<off;i++)cells+='<div class="cald e"></div>';
  for(let d=1;d<=days;d++){const a=by[d]||[],iso=cm+'-'+String(d).padStart(2,'0');
    cells+=`<div class="cald${iso===td()?' t':''}"><span class="dn">${d}</span><div class="ps">${a.slice(0,2).map(e=>e.m.poster?`<img src="/img/p/${e.m.id}?v=${e.m.v}" data-info="${e.m.id}" title="${esc(e.m.title)}">`:'').join('')}</div>${a.length>2?`<span class="pl2">+${a.length-2}</span>`:''}</div>`}
  return `<div class="bar"><h2>Diary</h2><div class="calh"><button class="btn g s" data-x="calprev">&larr;</button><b style="color:#fff;min-width:150px;text-align:center">${MFULL[M-1]} ${Y}</b><button class="btn g s" data-x="calnext">&rarr;</button></div>
   <button class="btn g s" data-x="dtable">Table view</button><button class="btn r s" data-act="logopen">+ Log a film</button><span style="color:#9ab;font-size:13px">${E.filter(e=>e.d.startsWith(cm)).length} entries</span></div>
   <div class="calg">${['Mon','Tue','Wed','Thu','Fri','Sat','Sun'].map(d=>`<div class="calw">${d}</div>`).join('')}${cells}</div>`;
}
{const _dv=diaryView;diaryView=function(list){
  if(S.dmode==='cal')return calV(list);
  return _dv(list).replace('<button class="btn r s" data-act="logopen">','<button class="btn g s" data-x="dcal">Calendar</button><button class="btn r s" data-act="logopen">');
}}

/* ranked lists */
const rlists=()=>(S.st&&S.st.rlists)||[];
function rlHtml(list){
  const L=rlists();let h=`<div class="bar" style="padding-top:34px"><h2>Ranked lists</h2><button class="btn r s" data-x="rlnew">+ New list</button></div>`;
  if(!L.length)return h+'<div class="note" style="margin:20px 4%">No lists yet. Make a numbered top 10 or any themed list.</div>';
  return h+`<div class="rlg">${L.map(r=>{const ms=r.ids.map(id=>list.find(m=>m.id===id)).filter(Boolean);
    return `<div class="rlt" data-x="rlopen" data-id="${esc(r.id)}"><div class="rls">${ms.slice(0,5).map((m,i)=>m.poster?`<img src="/img/p/${m.id}?v=${m.v}" style="left:${i*26}px;z-index:${9-i}">`:'').join('')}</div><b>${esc(r.name)}</b><small>${r.ids.length} film${r.ids.length===1?'':'s'}${r.ranked?' &bull; ranked':''}</small>${r.desc?`<span>${esc(r.desc.slice(0,90))}</span>`:''}</div>`}).join('')}</div>`;
}
{const _cv=collsView;collsView=function(l){return _cv(l)+rlHtml(l)}}
function rlV(list){
  const r=rlists().find(x=>x.id===S.rl);
  if(!r)return '<div class="bar"><h2>List</h2><button class="btn g s" data-x="rlback">&larr; Lists</button></div><div class="note" style="margin:24px 4%">List not found.</div>';
  const ms=r.ids.map(id=>list.find(m=>m.id===id)).filter(Boolean);
  return `<div class="bar"><h2>${esc(r.name)}</h2><button class="btn g s" data-x="rlback">&larr; Lists</button><button class="btn r s" data-x="rledit" data-id="${esc(r.id)}">Edit</button><button class="btn g s" data-x="rldel" data-id="${esc(r.id)}">Delete</button><span style="color:#9ab;font-size:13px">${ms.length} films${r.ranked?' &bull; ranked':''}</span></div>
   ${r.desc?`<div class="rldesc">${esc(r.desc)}</div>`:''}<div class="grid">${ms.map((m,i)=>`<div class="rlc">${r.ranked?`<div class="rln">${i+1}</div>`:''}${card(m)}</div>`).join('')}</div>`;
}
let RLE=null;
function rlEdit(id){
  const r=rlists().find(x=>x.id===id);
  RLE=r?{id:r.id,name:r.name,desc:r.desc||'',ranked:!!r.ranked,ids:[...r.ids]}:{id:'',name:'',desc:'',ranked:true,ids:[]};
  showModal(`<button class="x" data-act="close">&#10005;</button><div class="setm"><h2>${r?'Edit list':'New list'}</h2>
   <input class="in2" id="rl_n" placeholder="List name" value="${esc(RLE.name)}" style="width:100%;box-sizing:border-box;margin-bottom:8px">
   <textarea class="in2" id="rl_d" rows="3" placeholder="Description (optional)" style="width:100%;box-sizing:border-box">${esc(RLE.desc)}</textarea>
   <label class="hint" style="display:flex;gap:6px;align-items:center"><input type="checkbox" id="rl_r" ${RLE.ranked?'checked':''}> Ranked (numbered)</label>
   <input class="in2" id="rlq" placeholder="Add films... type a title" autocomplete="off" style="width:100%;box-sizing:border-box"><div class="lst" id="rlres"></div>
   <div id="rled"></div><div class="acts" style="margin-top:12px"><button class="btn r" data-x="rlsave">Save list</button></div></div>`);
  rlDraw();
}
function rlDraw(){
  const b=$('#rled');if(!b)return;
  b.innerHTML=RLE.ids.map((id,i)=>{const m=S.movies.find(x=>x.id===id);return m?`<div class="rle"><span class="n">${i+1}</span><span class="t">${esc(m.title)}${m.year?' ('+m.year+')':''}</span><a data-x="rlup" data-i="${i}">&uarr;</a><a data-x="rldn" data-i="${i}">&darr;</a><a data-x="rlrm" data-i="${i}">&#10005;</a></div>`:''}).join('')||'<div class="hint">No films yet.</div>';
}

/* where to watch */
const CCS=[['US','United States'],['GB','United Kingdom'],['CA','Canada'],['AU','Australia'],['IN','India'],['BD','Bangladesh'],['DE','Germany'],['FR','France'],['ES','Spain'],['IT','Italy'],['BR','Brazil'],['MX','Mexico'],['JP','Japan'],['KR','South Korea'],['NL','Netherlands'],['SE','Sweden'],['AE','UAE'],['SG','Singapore'],['PK','Pakistan'],['TR','Turkey']];
const ccNow=()=>localStorage.getItem('ml_cc')||((navigator.language||'en-US').split('-')[1]||'US').toUpperCase();
let WTW={tid:0};
const wtwBox=()=>`<div class="lbbox" id="lbwtw" style="margin-top:16px"><div class="lbbh"><span>WHERE TO WATCH</span><select id="ccsel">${CCS.map(c=>`<option value="${c[0]}" ${c[0]===ccNow()?'selected':''}>${c[0]}</option>`).join('')}</select></div><div id="lbwb"><div class="lbfi" style="padding-top:10px">Loading...</div></div><div class="lbfi" style="font-size:10px;padding-bottom:8px">Data by JustWatch</div></div>`;
async function wtwFill(tid,media){
  WTW.tid=tid;WTW.media=media||'movie';const el=document.getElementById('lbwb');if(!el)return;
  if(!tid){el.innerHTML='<div class="lbfi" style="padding-top:10px">No TMDB match yet.</div>';return}
  let d;try{d=await api('/api/providers?tid='+tid+'&cc='+ccNow()+(media==='tv'?'&media=tv':''))}catch(e){d={error:'Could not load.'}}
  const el2=document.getElementById('lbwb');if(!el2||WTW.tid!==tid)return;
  if(!d||d.error){el2.innerHTML=`<div class="lbfi" style="padding-top:10px">${esc((d&&d.error)||'Could not load.')}</div>`;return}
  const g=[['flatrate','Stream'],['free','Free'],['ads','Free with ads'],['rent','Rent'],['buy','Buy']];let h='';
  g.forEach(([k,t])=>(d[k]||[]).forEach(p=>{h+=`<a class="wtwr" ${d.link?`href="${esc(d.link)}" target="_blank" rel="noopener"`:''} style="text-decoration:none">${p.l?`<img src="https://image.tmdb.org/t/p/w92${p.l}">`:''}<span>${esc(p.n)}</span><em>${t}</em></a>`}));
  el2.innerHTML=h||'<div class="lbfi" style="padding-top:10px">Not on any service in this country.</div>';
}
document.addEventListener('change',e=>{if(e.target.id==='ccsel'){try{localStorage.setItem('ml_cc',e.target.value)}catch(er){}const b=document.getElementById('lbwb');if(b)b.innerHTML='<div class="lbfi" style="padding-top:10px">Loading...</div>';wtwFill(WTW.tid)}});
{const _od=openDetails;openDetails=function(id,a,b){_od(id,a,b);try{const m=S.movies.find(x=>x.id===id),l=document.querySelector('.lbl');if(m&&l){l.insertAdjacentHTML('beforeend',wtwBox());wtwFill(m.tmdb,m.media)}}catch(e){}}}
{const _oo=openOff;openOff=function(k){_oo(k);try{const r=OFF.off.find(x=>x.k===k)||(OFF.tmp||{})[k],l=document.querySelector('.lbl');if(r&&l){l.insertAdjacentHTML('beforeend',wtwBox());wtwFill(r.tid)}}catch(e){}}}

/* recent activity on Home */
function actStrip(){
  const E=diaryAll().slice(0,12);if(!E.length)return '';
  return `<section class="row"><h2>Recent activity<small>${E.length}</small></h2><div class="actw">${E.map(e=>`<div class="act9" data-info="${e.m.id}" title="${esc(e.m.title)} - ${esc(e.d)}">${e.m.poster?`<img src="/img/p/${e.m.id}?v=${e.m.v}">`:`<div class="fb" style="--h:${hue(e.m.title)}">${esc(e.m.title)}</div>`}<div class="actb"><span class="g">${hst(e.m.my_rating)}</span>${e.m.liked?'<span class="hrt">&#9829;</span>':''}${e.rw?'<span class="rw9">&#8635;</span>':''}</div></div>`).join('')}</div></section>`;
}
{const _fh=factHtml;factHtml=function(){return _fh()+actStrip()}}

/* actions */
document.addEventListener('click',async e=>{
  const x=e.target.closest&&e.target.closest('[data-x]');if(!x)return;const a=x.dataset.x,d=x.dataset;
  if(a==='lglike'){LG.liked=!LG.liked;$('#lgh').classList.toggle('on',LG.liked)}
  else if(a==='lgsave'){
    if(!LG.id){toast('Pick a film first.');return}
    const body={id:LG.id,date:$('#lgd').value||td(),rewatch:$('#lgr').checked,review:$('#lgrv').value.trim(),spoiler:$('#lgsp').checked,tags:$('#lgtg').value,liked:LG.liked};
    if(LG.rating>0)body.rating=LG.rating;
    const r=await api('/api/diary/add',body);if(r.error){toast(r.error);return}
    closeModal();await loadMovies();toast('Logged');if(typeof showTicket==='function')showTicket(S.movies.find(m=>m.id===body.id),body.date);
  }
  else if(a==='pname'){const n=prompt('Your name:',localStorage.getItem('ml_name')||'');if(n!==null){try{localStorage.setItem('ml_name',n.trim().slice(0,40))}catch(er){}render()}}
  else if(a==='favpick')favPick(+d.i);
  else if(a==='favset'){const f=favIds();while(f.length<4)f.push('');f[+d.i]=d.id;try{localStorage.setItem('ml_fav4',JSON.stringify(f))}catch(er){}closeModal();render()}
  else if(a==='favdel'){e.stopPropagation();const f=favIds();f[+d.i]='';try{localStorage.setItem('ml_fav4',JSON.stringify(f))}catch(er){}render()}
  else if(a==='dcal'){S.dmode='cal';render()}
  else if(a==='dtable'){S.dmode='';render()}
  else if(a==='calprev'||a==='calnext'){const Y=+S.cm.slice(0,4),M=+S.cm.slice(5,7)-1+(a==='calnext'?1:-1),dt=new Date(Y,M,1);S.cm=dt.getFullYear()+'-'+String(dt.getMonth()+1).padStart(2,'0');render()}
  else if(a==='rlnew')rlEdit('');
  else if(a==='rledit'){closeModal();rlEdit(d.id)}
  else if(a==='rlopen'){S.rl=d.id;goView('rlist');window.scrollTo(0,0)}
  else if(a==='rlback')document.querySelector('.tab[data-view=colls]').click();
  else if(a==='rldel'){if(!confirm('Delete this list? Your films are not touched.'))return;await api('/api/rlist/del',{id:d.id});S.st=await api('/api/state');document.querySelector('.tab[data-view=colls]').click()}
  else if(a==='rladd'){RLE.ids.push(d.id);$('#rlq').value='';$('#rlres').innerHTML='';rlDraw()}
  else if(a==='rlup'||a==='rldn'){const i=+d.i,j=a==='rlup'?i-1:i+1;if(j>=0&&j<RLE.ids.length){[RLE.ids[i],RLE.ids[j]]=[RLE.ids[j],RLE.ids[i]];rlDraw()}}
  else if(a==='rlrm'){RLE.ids.splice(+d.i,1);rlDraw()}
  else if(a==='rlsave'){
    const r=await api('/api/rlist/save',{id:RLE.id,name:($('#rl_n').value||'').trim(),desc:$('#rl_d').value,ranked:$('#rl_r').checked,ids:RLE.ids});
    if(r.error){toast(r.error);return}
    S.st=await api('/api/state');closeModal();toast('List saved');render();
  }
});
Object.assign(CV,{profile:profV,rlist:rlV});

/* ---------- fixes: eye badge, profile favourites from TMDB, off-device details ---------- */
{const st=document.createElement('style');st.textContent=`
body .seen{width:34px!important;height:22px!important;padding:0!important;border-radius:0!important;background:url("data:image/svg+xml;utf8,<svg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 36 24'><path fill='%2300e054' d='M18 1C9.5 1 3.4 7 1 12c2.4 5 8.5 11 17 11s14.6-6 17-11C32.6 7 26.5 1 18 1z'/><circle cx='18' cy='12' r='7.5' fill='%2314181c'/><circle cx='18' cy='12' r='4.2' fill='%2300e054'/></svg>") center/contain no-repeat!important;font-size:0!important;color:transparent!important;top:7px!important;right:7px!important;filter:drop-shadow(0 1px 3px #000c)}
body .seen::after{content:none!important}
.lkd{position:absolute;top:5px;right:46px;z-index:2;color:#ff8000;font-size:19px;line-height:22px;text-shadow:0 1px 3px #000}
.lbinfo{margin:10px 0 4px}.lbinfo .lbov{margin:0 0 14px!important}
.fvs.has .fb{position:absolute;inset:0;display:flex;align-items:center;justify-content:center;text-align:center;font-size:13px;padding:8px}
`;document.head.appendChild(st)}
const favRaw=()=>{let f=[];try{f=JSON.parse(localStorage.getItem('ml_fav4')||'[]')}catch(e){}if(!Array.isArray(f))f=[];while(f.length<4)f.push('');return f.slice(0,4)};
const favSave=f=>{try{localStorage.setItem('ml_fav4',JSON.stringify(f))}catch(e){}};
function favSlot(v,i,list){
  if(v&&typeof v==='object'){
    OFF.tmp=OFF.tmp||{};const k='tm'+v.tid;OFF.tmp[k]={k,t:v.t,y:+v.y||0,p:v.p,tid:v.tid,u:'',w:false,r:0,wl:false,d:[]};
    return `<div class="fvs has" data-off="${k}" title="${esc(v.t)}">${v.p?`<img src="https://image.tmdb.org/t/p/w342${v.p}">`:`<div class="fb" style="--h:${hue(v.t)}">${esc(v.t)}</div>`}<span class="fvx" data-x="favdel" data-i="${i}">&#10005;</span></div>`;
  }
  const m=typeof v==='string'&&v?list.find(x=>x.id===v):null;
  if(m)return `<div class="fvs has" data-info="${m.id}" title="${esc(m.title)}"><img src="/img/p/${m.id}?v=${m.v}"><span class="fvx" data-x="favdel" data-i="${i}">&#10005;</span></div>`;
  return `<div class="fvs" data-x="favpick" data-i="${i}">+</div>`;
}
function praHtml(E){
  const it=[];
  E.forEach(e=>it.push({d:e.d,rw:e.rw,t:e.m.title,y:e.m.year,img:e.m.poster?`/img/p/${e.m.id}?v=${e.m.v}`:'',r:e.m.my_rating,lk:e.m.liked,a:`data-info="${e.m.id}"`}));
  it.sort((a,b)=>b.d.localeCompare(a.d));
  return it.slice(0,10).map(x=>`<div class="it" ${x.a}>${x.img?`<img src="${x.img}">`:''}<b>${esc(x.t)}</b><span>${x.y||''}</span><span class="g">${hst(x.r)}</span>${x.lk?'<span class="hrt">&#9829;</span>':''}<small>${esc(x.d)}${x.rw?' &#8635;':''}</small></div>`).join('')||'<div class="hint">Nothing logged yet.</div>';
}
function profV2(list){
  ensureOff();
  const name=localStorage.getItem('ml_name')||'You',E=diaryAll(),yr=String(new Date().getFullYear()),off=OFF.off||[];
  const w=list.filter(m=>m.watched||(m.diary&&m.diary.length)),hrs=Math.round(w.reduce((a,m)=>a+(m.runtime||0),0)/60);
  const lists=((S.st&&S.st.colls)||[]).length+((S.st&&S.st.rlists)||[]).length;
  const thisY=E.filter(e=>e.d.startsWith(yr)).length;
  const offR=off.filter(r=>r.r>0).map(r=>r.r);
  return `<div class="pro"><div class="prh"><div class="pav">${esc((name[0]||'?').toUpperCase())}</div><div class="prn">${esc(name)}<a data-x="pname">edit name</a><a data-x="wrapped" style="margin-left:14px;color:#f5c518;border-color:#f5c518">Wrapped</a></div>
   <div class="prs"><div><b>${w.length+off.filter(r=>r.w).length}</b><span>Films</span></div><div><b>${thisY}</b><span>This year</span></div><div><b>${hrs}</b><span>Hours</span></div><div><b>${list.filter(m=>m.liked).length}</b><span>Liked</span></div><div><b>${lists}</b><span>Lists</span></div></div></div>
   <div class="prsec">Diary</div>${heatHtml()}
   <div class="prsec">Favorite films</div><div class="fav4">${favRaw().map((v,i)=>favSlot(v,i,list)).join('')}</div>
   ${showcaseHtml()}
   <div class="prsec">Recent activity</div><div class="pra">${praHtml(E)}</div>
   <div class="prsec">Ratings</div>${histHtml(list,offR)}</div>`;
}
CV.profile=profV2;
function favPick2(i){
  showModal(`<button class="x" data-act="close">&#10005;</button><div class="setm"><h2>Pick a favorite</h2><div class="hint">Search your library, or any film on TMDB.</div><input class="in2" id="fvq2" placeholder="Search..." autocomplete="off" style="width:100%;box-sizing:border-box"><div class="lst" id="fvres2" data-i="${i}"></div></div>`);
  $('#fvq2').focus();
}
let FVT=0;
document.addEventListener('input',e=>{
  if(e.target.id!=='fvq2')return;
  const q=e.target.value.trim(),ql=q.toLowerCase(),box=$('#fvres2'),i=box.dataset.i;
  if(!q){box.innerHTML='';return}
  const loc=S.movies.filter(m=>m.title.toLowerCase().includes(ql)).sort((a,b)=>a.title.localeCompare(b.title)).slice(0,5);
  const lh=loc.map(m=>`<div class="li">${m.poster?`<img class="pth" src="/img/p/${m.id}?v=${m.v}">`:'<div class="pth"></div>'}<div class="n">${esc(m.title)}${m.year?' ('+m.year+')':''}<small>on this PC</small></div><button class="btn r s" data-x="favset" data-id="${m.id}" data-i="${i}">Pick</button></div>`).join('');
  box.innerHTML=lh+'<div class="hint" id="fvtm">Searching TMDB...</div>';
  clearTimeout(FVT);FVT=setTimeout(async()=>{
    let r;try{r=await api('/api/tmdbsearch?q='+encodeURIComponent(q))}catch(er){r={error:'Could not reach TMDB.'}}
    const t=document.getElementById('fvtm');if(!t||$('#fvq2').value.trim()!==q)return;
    if(r.error){t.textContent=r.error;return}
    t.outerHTML=(r.results||[]).map(f=>`<div class="li">${f.p?`<img class="pth" src="https://image.tmdb.org/t/p/w92${f.p}">`:'<div class="pth"></div>'}<div class="n">${esc(f.t)}${f.y?' ('+f.y+')':''}<small>TMDB</small></div><button class="btn g s" data-x="favtm" data-tid="${f.id}" data-t="${esc(f.t)}" data-y="${esc(f.y)}" data-p="${esc(f.p)}" data-i="${i}">Pick</button></div>`).join('')||'<div class="hint">No TMDB results.</div>';
  },350);
});
document.addEventListener('click',e=>{
  const x=e.target.closest&&e.target.closest('[data-x]');if(!x)return;const a=x.dataset.x,d=x.dataset;
  if(a==='favpick'){e.stopPropagation();e.preventDefault();favPick2(+d.i)}
  else if(a==='favset'){e.stopPropagation();e.preventDefault();const f=favRaw();f[+d.i]=d.id;favSave(f);closeModal();render()}
  else if(a==='favtm'){e.stopPropagation();e.preventDefault();const f=favRaw();f[+d.i]={tid:+d.tid,t:d.t,y:d.y,p:d.p};favSave(f);closeModal();render()}
  else if(a==='favdel'){e.stopPropagation();e.preventDefault();const f=favRaw();f[+d.i]='';favSave(f);render()}
},true);
/* off-device film details from TMDB */
{const _oo=openOff;openOff=function(k){_oo(k);try{
  const r=(OFF.off.find(x=>x.k===k))||(OFF.tmp||{})[k],tg=document.querySelector('.lbtag');if(!r||!r.tid||!tg)return;
  tg.insertAdjacentHTML('afterend','<div class="lbinfo" id="lbinfo"></div>');
  api('/api/tmdbinfo?tid='+r.tid).then(d=>{const el=document.getElementById('lbinfo');if(!el||!d||d.error)return;
    el.innerHTML=`${d.tagline?`<div class="lbtag" style="margin-top:0">${esc(d.tagline)}</div>`:''}${d.overview?`<p class="lbov">${esc(d.overview)}</p>`:''}
    ${d.director?`<div class="lbkv"><b>Director</b><span>${esc(d.director)}</span></div>`:''}${d.runtime?`<div class="lbkv"><b>Runtime</b><span>${Math.floor(d.runtime/60)}h ${d.runtime%60}m</span></div>`:''}
    ${(d.genres||[]).length?`<div class="lbkv"><b>Genres</b><span>${esc(d.genres.join(', '))}</span></div>`:''}${(d.cast||[]).length?`<div class="lbkv"><b>Cast</b><span>${esc(d.cast.join(', '))}</span></div>`:''}`}).catch(()=>{});
}catch(e){}}}

/* ---------- Letterboxd history inside Diary, Recap, Stats; month jump; lazy Not-on-PC grid ---------- */
{const st=document.createElement('style');st.textContent=`
.jmp{display:flex;flex-wrap:wrap;gap:6px;align-items:center;padding:14px 4% 0}
.jy{font-size:12px;font-weight:700;color:#fff;margin:0 4px 0 12px;letter-spacing:1px}.jy:first-child{margin-left:0}
.jc{font-size:11.5px;letter-spacing:.6px;background:var(--s2);color:var(--mute);border-radius:3px;padding:4px 9px;cursor:pointer}.jc small{color:#678;margin-left:3px}.jc:hover{background:var(--acb);color:#fff}.jc:hover small{color:#dfd}
.dtab .dmh{scroll-margin-top:76px}
.lbt9{display:inline-block;margin-left:8px;font-size:10px;font-weight:700;letter-spacing:.8px;background:#40bcf433;color:#40bcf4;border-radius:3px;padding:1px 5px;vertical-align:middle}
.jc.on{background:#e0a800;color:#fff}
`;document.head.appendChild(st)}
let OFFPM={};
function PS(){
  ensureOff();
  const o=[];OFFPM={};
  (OFF.off||[]).forEach((r,i)=>{if(!(r.d&&r.d.length))return;
    const id=r.tid?'tm'+r.tid:'tk'+i;OFFPM[id]=r.k;
    o.push({id,title:r.t,year:r.y,runtime:r.rt||0,genres:r.g||[],director:r.dr||'',cast:r.ca||[],my_rating:r.r||0,diary:r.d,watched:!!r.w,liked:false,poster:!!(r.tid&&r.p),v:0,status:'ok',rating:r.v||0,tmdb:r.tid||0,offk:r.k,mylist:false,new:false,trend:0,size:0,res:'',genres_:1});
  });
  return o;
}
diaryAll=function(){const o=[],sr=window.__dsrc;S.movies.concat(PS()).forEach(m=>(m.diary||[]).forEach(e=>{if(sr==='app'&&(e.lb||m.offk))return;if(sr==='lb'&&!(e.lb||m.offk))return;o.push({m,d:e.d,rw:e.rw,lb:e.lb,est:e.est})}));return o.sort((a,b)=>b.d.localeCompare(a.d)||a.m.title.localeCompare(b.m.title))};
document.addEventListener('click',e=>{
  const x=e.target.closest&&e.target.closest('[data-info]');if(!x)return;
  const id=x.dataset.info;if(!/^t[mk]/.test(id))return;
  const k=OFFPM[id];if(k){e.stopPropagation();e.preventDefault();openOff(k)}
},true);
{const _d=diaryView;diaryView=function(l){
  const L0=l.concat(PS());window.__dsrc=S.dsrc||'';const L=S.dsrc==='app'?L0.map(m=>({...m,diary:(m.diary||[]).filter(e=>!e.lb&&!m.offk)})):S.dsrc==='lb'?L0.map(m=>({...m,diary:(m.diary||[]).filter(e=>e.lb||m.offk)})):L0;let h;try{h=_d(L)}finally{window.__dsrc=''}const E=diaryEntries(L);
  if(!E.length)return h;
  const by={};E.forEach(e=>{const k=e.d.slice(0,7);by[k]=(by[k]||0)+1});
  const yrs={};Object.keys(by).forEach(k=>(yrs[k.slice(0,4)]=yrs[k.slice(0,4)]||[]).push(k));
  const srcc=`<div class="jmp" style="padding-bottom:0"><span class="jy">Source</span>${[['','All'],['app','This app'],['lb','Letterboxd']].map(x=>`<span class="jc${(S.dsrc||'')===x[0]?' on':''}" data-x="dsrc" data-k="${x[0]}">${x[1]}</span>`).join('')}</div>`;
  const chips=srcc+'<div class="jmp">'+Object.keys(yrs).sort().reverse().map(y=>`<span class="jy">${y}</span>`+yrs[y].sort().reverse().map(k=>`<span class="jc" data-x="djump" data-m="${k}">${MN[+k.slice(5,7)-1]} <small>${by[k]}</small></span>`).join('')).join('')+'</div>';
  let out=h.replace(/<tr class="dmh"><td colspan="7">([A-Z]+) (\d{4})<\/td><\/tr>/g,(m0,mn,yy)=>`<tr class="dmh" id="dm-${yy}-${String(MFULL.indexOf(mn)+1).padStart(2,'0')}"><td colspan="7">${mn} ${yy}</td></tr>`);
  for(const mk of ['<div class="calg">','<div class="strip">','<div class="diary">']){if(out.includes(mk)){out=out.replace(mk,chips+mk);break}}
  return out;
}}
document.addEventListener('click',e=>{
  const x=e.target.closest&&e.target.closest('[data-x="djump"]');if(!x)return;const m=x.dataset.m;
  if(S.dmode==='cal'){S.cm=m;render();return}
  if(S.dmode==='strip'){S.dmode='';render()}
  setTimeout(()=>{const el=document.getElementById('dm-'+m);if(el)el.scrollIntoView({behavior:'smooth',block:'start'})},40);
});
{const _rv=recapView;recapView=function(l){const L=l.concat(PS());window.__recL=L;return _rv(L)}}
function offStats(){
  const off=OFF.off||[];if(!off.length)return '';
  const w=off.filter(r=>r.w).length,rt=off.filter(r=>r.r>0),avg=rt.length?rt.reduce((a,r)=>a+r.r,0)/rt.length:0,yc={};
  off.forEach(r=>(r.d||[]).forEach(e=>{const y=e.d.slice(0,4);yc[y]=(yc[y]||0)+1}));
  const ys=Object.keys(yc).sort().reverse(),mx=Math.max(1,...Object.values(yc)),box=(b,s)=>`<div class="rbox"><b>${b}</b><span>${s}</span></div>`;
  return `<div style="padding:0 4% 50px"><div class="prsec">Letterboxd history (not on this PC)</div><div class="rbig">${box(off.length,'films')}${box(w,'watched')}${box(rt.length,'rated')}${box(rt.length?'\u2605 '+avg.toFixed(1):'-','average rating')}</div>
   ${ys.map(y=>`<div class="br"><span class="l">${y}</span><span class="t"><i style="width:${yc[y]*100/mx}%"></i></span><span class="c">${yc[y]}</span></div>`).join('')}</div>`;
}
{const _s=statsView;statsView=function(l){ensureOff();return _s(l)+offStats()}}
function offObs(){
  const s=document.getElementById('offmore');if(!s||s._o)return;s._o=1;
  const io=new IntersectionObserver(es=>{
    if(!es[0].isIntersecting)return;
    const L=offList(),a=OFF.n||120,b=a+120;OFF.n=b;
    const g=document.querySelector('.grid');if(g)g.insertAdjacentHTML('beforeend',L.slice(a,b).map(offCard).join(''));
    if(b>=L.length){io.disconnect();s.remove()}
  },{rootMargin:'700px'});
  io.observe(s);
}

/* ---------- TV guide, studio hubs, X-Ray, bell, glare ---------- */
{const st=document.createElement('style');st.textContent=`
#bell{position:relative}
.bdg9{position:absolute;top:-4px;right:-6px;min-width:17px;height:17px;border-radius:9px;background:#ff8000;color:var(--bg);font-size:10px;font-weight:700;font-style:normal;display:none;align-items:center;justify-content:center;padding:0 4px;font-family:Arial,sans-serif}
.glr{position:absolute;inset:0;z-index:6;pointer-events:none;opacity:0;transition:opacity .25s;background:radial-gradient(circle at var(--gx,50%) var(--gy,50%),rgba(255,255,255,.4),rgba(255,255,255,.1) 28%,transparent 55%);mix-blend-mode:overlay}
.card:hover .glr{opacity:1}
.slide.on .bg{animation:kb2 26s ease-in-out infinite alternate!important}
@keyframes kb2{from{transform:scale(1.02) translate3d(-1%,0,0)}to{transform:scale(1.11) translate3d(1.5%,-1%,0)}}
.tvp{display:flex;gap:20px;align-items:center;margin:18px 4%;background:var(--s1);border:1px solid var(--s2);border-radius:6px;padding:16px;flex-wrap:wrap}
.tvp img{width:96px;border-radius:4px}.tvp h2{margin:2px 0 4px;color:#fff;font-size:24px}.tvl{font-size:11px;letter-spacing:1.4px;color:var(--ac);font-weight:700}
.tvbar{height:4px;background:var(--s2);border-radius:2px;margin:10px 0 12px;max-width:420px;overflow:hidden}.tvbar i{display:block;height:100%;background:linear-gradient(90deg,#ff8000,var(--ac),#40bcf4)}
.tvw{margin:0 4% 50px;overflow-x:auto;border:1px solid var(--s2);border-radius:6px}
.tvg{position:relative;min-width:1450px}
.tvh,.tvr{display:flex}.tvc0{flex:0 0 150px}
.tvt{display:flex;font-size:11px;letter-spacing:1px;color:#678}.tvt span{box-sizing:border-box;padding:8px 6px;border-left:1px solid var(--s2)}
.tvr{border-top:1px solid var(--s2);height:56px}.tvr.on{background:var(--s1)}
.tvc{flex:0 0 150px;display:flex;align-items:center;padding:0 12px;font-size:12.5px;font-weight:700;letter-spacing:.5px;color:var(--mute);cursor:pointer;background:var(--bg);position:sticky;left:0;z-index:3;border-right:1px solid var(--s2)}
.tvr.on .tvc{color:var(--ac);box-shadow:inset 3px 0 0 var(--ac)}.tvc:hover{color:#fff}
.tvb{position:relative;flex:0 0 auto}
.tvk{position:absolute;top:4px;bottom:4px;box-sizing:border-box;background:var(--s2);border-radius:3px;padding:6px 9px;overflow:hidden;cursor:pointer;color:#def;font-size:12.5px;transition:background .15s}
.tvk b{display:block;white-space:nowrap;overflow:hidden;text-overflow:ellipsis;color:#fff;font-weight:600}.tvk small{color:#678;font-size:11px}
.tvk:hover{background:var(--line)}.tvk.now{background:#3a3010;box-shadow:inset 0 0 0 1px var(--ac)}
.tvnow{position:absolute;top:0;bottom:0;width:2px;background:#ff8000;z-index:4;pointer-events:none}
.hubg{display:grid;grid-template-columns:repeat(auto-fill,minmax(190px,1fr));gap:14px;padding:18px 4% 10px}
.hubt{background:var(--s1);border:1px solid var(--s2);border-radius:6px;padding:14px;cursor:pointer;transition:transform .2s,box-shadow .2s;text-align:center}
.hubt:hover{transform:translateY(-4px);box-shadow:0 0 14px #ff800055,0 0 24px 2px #00e05044,0 0 34px 4px #40bcf433;border-color:transparent}
.hubl{height:64px;background:#e8eef3;border-radius:4px;display:flex;align-items:center;justify-content:center;padding:8px;margin-bottom:10px}.hubl img{max-width:100%;max-height:48px;object-fit:contain}.hubl b{color:var(--bg);font-size:15px}
.hubt span{display:block;color:#fff;font-weight:600;font-size:14px}.hubt small{color:#678;font-size:12px}
.hubf{position:relative;height:96px;margin:0 auto 10px;width:100%}.hubf img{position:absolute;top:0;height:96px;border-radius:3px;box-shadow:3px 0 8px #000a;border:1px solid #ffffff22}
#xrbtn{position:fixed;right:0;top:44%;z-index:210;writing-mode:vertical-rl;background:var(--acb);color:#fff;border:0;padding:14px 7px;border-radius:6px 0 0 6px;font-size:11px;letter-spacing:2.5px;font-weight:700;cursor:pointer}
#xray{position:fixed;right:0;top:60px;bottom:0;width:340px;z-index:205;background:color-mix(in srgb,var(--bg) 96%,transparent);border-left:1px solid var(--s2);backdrop-filter:blur(8px);overflow-y:auto;padding:16px 16px 40px;transform:translateX(105%);transition:transform .35s cubic-bezier(.2,.8,.2,1)}
#xray.on{transform:none}
#xray h3{margin:0 0 4px;color:#fff;font-size:18px}.xrl{font-size:10.5px;letter-spacing:1.4px;color:var(--ac);font-weight:700}
.xrs{font-size:11.5px;font-weight:600;letter-spacing:1.1px;text-transform:uppercase;color:var(--mute);border-bottom:1px solid var(--line);padding-bottom:5px;margin:20px 0 8px}
.xrc{display:flex;gap:10px;align-items:center;padding:6px 0;cursor:pointer}.xrc img,.xrc .xr0{width:40px;height:40px;border-radius:50%;object-fit:cover;background:var(--s2);flex:none}
.xrc b{display:block;color:#fff;font-weight:600;font-size:13px}.xrc small{color:#678;font-size:12px}.xrc:hover b{color:var(--ac)}
.xrb{font-size:12.5px;color:#bcd;line-height:1.55;background:var(--s1);border-radius:4px;padding:8px 10px;margin:0 0 6px 50px}
.xrt{font-size:13px;color:#def;line-height:1.5;padding:7px 0;border-bottom:1px solid var(--s2)}
.xrx{position:absolute;top:10px;right:12px;color:var(--mute);cursor:pointer;font-size:16px}
`;document.head.appendChild(st)}
/* glare that follows the cursor (Apple TV style) */
document.addEventListener('mousemove',e=>{
  const p=e.target.closest&&e.target.closest('.card .poster');if(!p)return;
  let g=p.querySelector('.glr');if(!g){g=document.createElement('i');g.className='glr';p.appendChild(g)}
  const r=p.getBoundingClientRect();g.style.setProperty('--gx',((e.clientX-r.left)/r.width*100)+'%');g.style.setProperty('--gy',((e.clientY-r.top)/r.height*100)+'%');
},{passive:true});

/* ----- TV guide ----- */
const GD={tune:'all'};
function gRng(seed){let h=1779033703^seed.length;for(let i=0;i<seed.length;i++){h=Math.imul(h^seed.charCodeAt(i),3432918353);h=h<<13|h>>>19}let a=h>>>0;return ()=>{a|=0;a=a+0x6D2B79F5|0;let t=Math.imul(a^a>>>15,1|a);t=t+Math.imul(t^t>>>7,61|t)^t;return((t^t>>>14)>>>0)/4294967296}}
function channels(){
  const L=S.movies.filter(m=>m.status==='ok');if(L.length<4)return [];
  const ch=[{id:'all',n:'Library',l:L}],gc={},dc={};
  L.forEach(m=>{(m.genres||[]).forEach(g=>(gc[g]=gc[g]||[]).push(m));if(m.year){const d=Math.floor(m.year/10)*10;(dc[d]=dc[d]||[]).push(m)}});
  Object.entries(gc).filter(e=>e[1].length>=6).sort((a,b)=>b[1].length-a[1].length).slice(0,6).forEach(([g,l])=>ch.push({id:'g:'+g,n:g,l}));
  Object.entries(dc).filter(e=>e[1].length>=6).sort((a,b)=>b[0]-a[0]).slice(0,4).forEach(([d,l])=>ch.push({id:'d:'+d,n:'The '+String(d).slice(2)+'s',l}));
  const add=(id,n,l,min)=>{if(l.length>=min)ch.push({id,n,l})};
  add('short','Short Films',L.filter(m=>m.runtime>0&&m.runtime<95),6);add('epic','Epics',L.filter(m=>m.runtime>=135),5);
  add('unw','Unwatched',L.filter(m=>!m.watched),6);add('top','Top Rated',L.filter(m=>m.rating>=7.5),6);add('wl','My Watchlist',L.filter(m=>m.mylist),3);
  return ch.slice(0,16);
}
function chSched(ch,day){
  const r=gRng(ch.id+day),a=[...ch.l];for(let i=a.length-1;i>0;i--){const j=Math.floor(r()*(i+1));[a[i],a[j]]=[a[j],a[i]]}
  let t=0;const cum=a.map(m=>{const s=t;t+=(m.runtime||100)+5;return s});return {a,cum,len:t};
}
function chAt(ch,abs,day){
  const s=chSched(ch,day),pos=((abs%s.len)+s.len)%s.len;let i=s.cum.length-1;while(i>0&&s.cum[i]>pos)i--;
  return {m:s.a[i],start:abs-(pos-s.cum[i]),idx:i,s};
}
function chBlocks(ch,from,to,day){
  const out=[],c=chAt(ch,from,day),s=c.s;let i=c.idx,st=c.start;
  while(st<to){const m=s.a[i],d=(m.runtime||100)+5;out.push({m,st,en:st+d});st+=d;i=(i+1)%s.a.length}
  return out;
}
const tvf=x=>{x=((Math.round(x)%1440)+1440)%1440;return String(Math.floor(x/60)).padStart(2,'0')+':'+String(x%60).padStart(2,'0')};
function guideV(){
  const ch=channels();if(!ch.length)return bar9('TV guide')+note9('Needs a few films with details first.');
  const d=new Date(),day=td(),nowM=d.getHours()*60+d.getMinutes()+d.getSeconds()/60,t0=Math.floor((nowM-30)/30)*30,span=270,PPM=5;
  if(!ch.find(c=>c.id===GD.tune))GD.tune=ch[0].id;
  const cur=ch.find(c=>c.id===GD.tune),nw=chAt(cur,nowM,day),rtm=nw.m.runtime||100,el=Math.min(Math.max(0,nowM-nw.start),rtm-1),left=Math.max(0,nw.start+rtm-nowM),nx=chAt(cur,nw.start+rtm+5,day).m;
  let h=bar9('TV guide',`<span style="color:#9ab;font-size:13px">Use the up and down arrow keys to change channel</span>`);
  h+=`<div class="tvp">${nw.m.poster?`<img src="/img/p/${nw.m.id}?v=${nw.m.v}">`:''}<div style="flex:1;min-width:260px"><div class="tvl">NOW PLAYING &bull; ${esc(cur.n.toUpperCase())} CHANNEL</div><h2>${esc(nw.m.title)}</h2>
   <div class="hint" style="margin:0">${[nw.m.year,rt(nw.m)].filter(Boolean).join(' &bull; ')} &bull; started ${Math.round(nowM-nw.start)} min ago &bull; ${Math.round(left)} min left &bull; ends ${tvf(nw.start+rtm)}</div>
   <div class="tvbar"><i style="width:${Math.min(100,el*100/rtm)}%"></i></div>
   <div class="acts" style="margin:0"><button class="btn r s" data-x="tvjoin" data-id="${nw.m.id}" data-s="${Math.round(el*60)}">&#9654; Watch in progress</button><button class="btn g s" data-x="tvjoin" data-id="${nw.m.id}" data-s="0">From the start</button><button class="btn g s" data-info="${nw.m.id}">Details</button><button class="btn g s" data-x="tvstep" data-d="-1">&#9650;</button><button class="btn g s" data-x="tvstep" data-d="1">&#9660;</button></div>
   <div class="hint" style="margin-top:8px">Up next on ${esc(cur.n)}: ${esc(nx.title)}</div></div></div>`;
  h+=`<div class="tvw"><div class="tvg"><div class="tvh"><div class="tvc0"></div><div class="tvt" style="width:${span*PPM}px">${Array.from({length:span/30},(_,i)=>`<span style="width:${30*PPM}px">${tvf(t0+i*30)}</span>`).join('')}</div></div>`;
  h+=ch.map(c=>`<div class="tvr${c.id===GD.tune?' on':''}"><div class="tvc" data-x="tvtune" data-c="${esc(c.id)}">${esc(c.n)}</div><div class="tvb" style="width:${span*PPM}px">${chBlocks(c,t0,t0+span,day).map(b=>{
    const a=Math.max(b.st,t0),z=Math.min(b.en,t0+span),isNow=b.st<=nowM&&nowM<b.en;
    return `<div class="tvk${isNow?' now':''}" data-x="tvblock" data-c="${esc(c.id)}" data-id="${b.m.id}" data-now="${isNow?1:0}" title="${esc(b.m.title)} (${tvf(b.st)} - ${tvf(b.en-5)})" style="left:${(a-t0)*PPM}px;width:${(z-a)*PPM-3}px"><b>${esc(b.m.title)}</b><small>${tvf(b.st)} - ${tvf(b.en-5)}</small></div>`}).join('')}</div></div>`).join('');
  h+=`<div class="tvnow" style="left:${150+(nowM-t0)*PPM}px"></div></div></div>`;
  return h;
}
document.addEventListener('keydown',e=>{
  if(S.view!=='guide'||modalOpen||!['ArrowUp','ArrowDown'].includes(e.key))return;
  if(['INPUT','TEXTAREA','SELECT'].includes((document.activeElement||{}).tagName))return;
  const ch=channels(),i=ch.findIndex(c=>c.id===GD.tune);if(!ch.length)return;
  GD.tune=ch[(i+(e.key==='ArrowUp'?-1:1)+ch.length)%ch.length].id;e.preventDefault();snd('page');render();
});
setInterval(()=>{if(S.view==='guide'&&!modalOpen&&!document.hidden)render()},30000);

/* ----- studio and franchise hubs ----- */
let HUB={data:{},loaded:false,busy:false,pending:0,err:'',sel:null,parts:{}};
async function loadHubs(){
  HUB.busy=true;
  try{const d=await api('/api/hubs');HUB.data=d.data||{};HUB.pending=d.pending||0;HUB.err=d.err||''}catch(e){HUB.err='Could not reach the app.'}
  HUB.loaded=true;HUB.busy=false;if(S.view==='hubs'||S.view==='hub')render();
  if(HUB.pending>0&&!HUB.err)setTimeout(()=>{if((S.view==='hubs'||S.view==='hub')&&!HUB.busy)loadHubs()},4000);
}
const BRANDS=/a24|ghibli|marvel|pixar|walt disney|lucasfilm|dc (films|entertainment|studios)|warner|universal|paramount|columbia|20th century|disney|dreamworks|legendary|blumhouse|neon|focus features|miramax|new line|mgm|amblin/i;
function hubGroups(list){
  const co={},col={};
  list.forEach(m=>{const d=HUB.data[m.id];if(!d)return;
    (d.c||[]).forEach(c=>{const o=co[c.i]=co[c.i]||{i:c.i,n:c.n,l:c.l,m:[]};o.m.push(m)});
    if(d.col){const o=col[d.col.i]=col[d.col.i]||{i:d.col.i,n:d.col.n,m:[]};o.m.push(m)}});
  return {co:Object.values(co).filter(x=>x.m.length>=2).sort((a,b)=>(BRANDS.test(b.n)-BRANDS.test(a.n))||b.m.length-a.m.length||a.n.localeCompare(b.n)),
          col:Object.values(col).filter(x=>x.m.length>=2).sort((a,b)=>b.m.length-a.m.length||a.n.localeCompare(b.n))};
}
function hubsV(list){
  if(!HUB.loaded&&!HUB.busy)setTimeout(loadHubs,0);
  let h=bar9('Studios &amp; franchises');
  if(!HUB.loaded)return h+note9('Loading...');
  if(HUB.err)h+=`<div class="offn" style="border-left-color:#ff8000">${esc(HUB.err)}</div>`;
  else if(HUB.pending>0)h+=`<div class="offn">Reading studio and series info from TMDB... ${HUB.pending} films left.</div>`;
  const g=hubGroups(list);
  if(!g.co.length&&!g.col.length)return h+note9('Nothing to group yet. Studios and series appear once TMDB details are downloaded (needs your TMDB key).');
  h+=`<div class="sh9" style="margin:22px 4% 0">Studios</div><div class="hubg">${g.co.slice(0,60).map(c=>`<div class="hubt" data-x="hubopen" data-t="co" data-i="${c.i}" data-n="${esc(c.n)}"><div class="hubl">${c.l?`<img src="https://image.tmdb.org/t/p/w185${c.l}">`:`<b>${esc(c.n)}</b>`}</div><span>${esc(c.n)}</span><small>${c.m.length} films</small></div>`).join('')}</div>`;
  h+=`<div class="sh9" style="margin:22px 4% 0">Franchises</div><div class="hubg">${g.col.map(c=>`<div class="hubt" data-x="hubopen" data-t="col" data-i="${c.i}" data-n="${esc(c.n)}"><div class="hubf">${c.m.slice(0,4).map((m,i)=>m.poster?`<img src="/img/p/${m.id}?v=${m.v}" style="left:calc(50% - 32px + ${(i-1.5)*30}px);z-index:${9-i}">`:'').join('')}</div><span>${esc(c.n)}</span><small>${c.m.length} films on your PC</small></div>`).join('')||'<div class="hint" style="padding:0 4%">No series found.</div>'}</div>`;
  return h;
}
function hubV(list){
  const s=HUB.sel;if(!s)return bar9('Hub')+note9('Nothing selected.');
  const ms=list.filter(m=>{const d=HUB.data[m.id];return d&&(s.t==='co'?(d.c||[]).some(c=>String(c.i)===String(s.i)):d.col&&String(d.col.i)===String(s.i))}).sort((a,b)=>(a.year||0)-(b.year||0));
  let h=bar9(esc(s.n),`<button class="btn g s" data-x="hubback">&larr; All hubs</button><span style="color:#9ab;font-size:13px">${ms.length} on your PC</span>`)+`<div class="grid">${ms.map(m=>card(m)).join('')}</div>`;
  if(s.t==='col'){
    const parts=HUB.parts[s.i];
    if(!parts){setTimeout(async()=>{try{const r=await api('/api/tmdbcollection?id='+s.i);HUB.parts[s.i]=r.error?[]:(r.parts||[])}catch(e){HUB.parts[s.i]=[]}if(S.view==='hub')render()},0);h+='<div class="hint" style="padding:0 4%">Checking the rest of the series...</div>'}
    else{
      const own=new Set(S.movies.map(m=>m.tmdb).filter(Boolean)),miss=parts.filter(p=>!own.has(p.id));
      OFF.tmp=OFF.tmp||{};
      if(miss.length)h+=`<div class="sh9" style="margin:10px 4% 0">Also in this series, not on your PC</div><div class="grid">${miss.map(p=>{const k='tm'+p.id;const r=OFF.tmp[k]={k,t:p.t,y:+p.y||0,p:p.p,tid:p.id,u:'',w:false,r:0,wl:false,d:[]};return offCard(r)}).join('')}</div>`;
    }
  }
  return h;
}
Object.assign(CV,{guide:guideV,hubs:hubsV,hub:hubV});
let RG=0;
{const _rg=render;render=function(){const vw=S.view;try{_rg()}catch(e){console.error('render failed',e);try{api('/api/clientlog',{view:vw,msg:String(e&&e.message||e),stack:String(e&&e.stack||'')})}catch(x){}
  if(!RG){RG=1;S.q='';S.person='';S.view='home';try{_rg()}catch(e2){}RG=0;toast('The '+vw+' page hit an error ('+String(e&&e.message||e).slice(0,90)+'), so I went back Home. Details are in errors.log.')}}}}

/* ----- X-Ray companion while a film plays ----- */
let XR={open:false,id:'',info:null,bio:{}};
function xrTrivia(m){
  const L=S.movies.filter(x=>x.status==='ok'&&x.id!==m.id),o=[],cy=new Date().getFullYear();
  const d=m.director?m.director.split(', ')[0]:'';
  if(d){const ot=L.filter(x=>x.director&&x.director.split(', ').includes(d));o.push(`Directed by ${d}${ot.length?'. Also in your library: '+ot.slice(0,3).map(x=>x.title).join(', '):''}.`)}
  const rts=L.filter(x=>x.runtime>0);if(m.runtime&&rts.length){const avg=Math.round(rts.reduce((a,x)=>a+x.runtime,0)/rts.length),df=m.runtime-avg;o.push(`At ${rt(m)} it runs ${Math.abs(df)} minutes ${df>=0?'longer':'shorter'} than the average film in your library.`)}
  if(m.rating>0)o.push(`TMDB viewers score it ${m.rating.toFixed(1)} out of 10.`);
  if(m.year)o.push(`It came out ${cy-m.year} years ago, in ${m.year}.`);
  for(const a of (m.cast||[]).slice(0,4)){const ot=L.filter(x=>(x.cast||[]).includes(a));if(ot.length){o.push(`${a} is also in ${ot[0].title} in your library.`);break}}
  if(m.tagline)o.push(`Tagline: "${m.tagline}"`);
  return o.slice(0,6);
}
function xrFill(){
  const m=S.movies.find(x=>x.id===XR.id),el=document.getElementById('xray');if(!m||!el)return;
  const cx=(XR.info&&XR.info.castx)||[];
  el.innerHTML=`<span class="xrx" data-x="xrtoggle">&#10005;</span><div class="xrl">X-RAY</div><h3>${esc(m.title)}</h3><div class="hint" id="xr_end" style="margin:0"></div><div class="tvbar"><i id="xr_bar" style="width:0"></i></div>
   <div class="xrs">Cast</div>${cx.length?cx.slice(0,10).map(c=>`<div class="xrc" data-x="xrbio" data-n="${esc(c.n)}">${c.p?`<img src="https://image.tmdb.org/t/p/w92${c.p}">`:'<div class="xr0"></div>'}<div><b>${esc(c.n)}</b><small>${esc(c.c||'')}</small></div></div><div id="xb_${esc(c.n.replace(/\W/g,''))}"></div>`).join(''):(m.cast||[]).slice(0,8).map(n=>`<div class="xrc" data-x="xrbio" data-n="${esc(n)}"><div class="xr0"></div><div><b>${esc(n)}</b></div></div><div id="xb_${esc(n.replace(/\W/g,''))}"></div>`).join('')||'<div class="hint">No cast listed.</div>'}
   <div class="xrs">Trivia</div>${xrTrivia(m).map(t=>`<div class="xrt">${esc(t)}</div>`).join('')}`;
}
function xrCur(){
  const pl=((S.st&&S.st.playing)||[])[0];if(pl)return {id:pl.id,t:pl.t,len:pl.len,live:true};
  const mn=XR.manual;if(mn){const m=S.movies.find(x=>x.id===mn.id);
    if(m){const len=(m.runtime||100)*60;if(mn.still)return {id:m.id,t:0,len,live:false,still:true};const t=mn.off+(Date.now()-mn.t0)/1000;if(t<len+900)return {id:m.id,t:Math.min(t,len),len,live:false}}
    XR.manual=null}
  return null;
}
function xrTick(){
  const pl=xrCur();let el=document.getElementById('xray'),b=document.getElementById('xrbtn');
  if(!pl){if(el)el.remove();if(b)b.remove();XR.id='';return}
  const m=S.movies.find(x=>x.id===pl.id);if(!m)return;
  if(!b)document.body.insertAdjacentHTML('beforeend','<button id="xrbtn" data-x="xrtoggle">X-RAY</button>');
  if(!el){document.body.insertAdjacentHTML('beforeend','<div id="xray"></div>');el=document.getElementById('xray')}
  if(XR.id!==pl.id){XR.id=pl.id;XR.open=true;XR.info=null;xrFill();
    if(m.tmdb)api('/api/tmdbinfo?tid='+m.tmdb).then(d=>{if(d&&!d.error&&XR.id===pl.id){XR.info=d;xrFill()}}).catch(()=>{})}
  el.classList.toggle('on',XR.open);
  const e1=document.getElementById('xr_end'),e2=document.getElementById('xr_bar');
  if(pl.still){if(e1)e1.textContent='Runtime '+rt(m);if(e2)e2.style.width='0'}
  else if(pl.len>0){const left=(pl.len-pl.t)/60,end=new Date(Date.now()+left*60000);
    if(e1)e1.textContent='Ends at '+String(end.getHours()).padStart(2,'0')+':'+String(end.getMinutes()).padStart(2,'0')+' \u2022 '+Math.round(left)+' min left'+(pl.live?'':' (estimate)');
    if(e2)e2.style.width=Math.min(100,pl.t*100/pl.len)+'%'}
  else if(e1)e1.textContent='Starting...';
}
setInterval(xrTick,2000);
play=async function(id,start){
  const body={id};if(start!==undefined){body.start=start;body.fresh=start===0}
  const r=await api('/api/play',body);if(r.error){toast(r.error);return}
  toast(r.start?'Opening in mpv at '+r.start+'...':'Opening in mpv...');
  let off=0;if(r.start){const q=String(r.start).split(':').map(Number);off=q.reduce((a,v)=>a*60+(v||0),0)}else if(start)off=start;
  XR.manual={id,t0:Date.now(),off};setTimeout(xrTick,300);
};

/* ----- bell: new films found in your folders ----- */
function bellUpdate(){
  const n=(S.st&&S.st.new_count)||0,b=document.getElementById('bell');if(!b)return;
  let k=b.querySelector('.bdg9');if(!k){k=document.createElement('i');k.className='bdg9';b.appendChild(k)}
  k.textContent=n>99?'99+':n;k.style.display=n?'flex':'none';
}
setInterval(bellUpdate,1500);
function openBell(){
  const L=S.movies.filter(m=>m.new).sort((a,b)=>a.title.localeCompare(b.title));
  showModal(`<button class="x" data-act="close">&#10005;</button><div class="setm"><h2>New on your PC</h2>${L.length?`<div class="lst">${L.slice(0,40).map(m=>`<div class="li" data-info="${m.id}" style="cursor:pointer">${m.poster?`<img class="pth" src="/img/p/${m.id}?v=${m.v}">`:'<div class="pth"></div>'}<div class="n">${esc(m.title)}${m.year?' ('+m.year+')':''}</div></div>`).join('')}</div>${L.length>40?`<div class="hint">and ${L.length-40} more</div>`:''}<div class="acts" style="margin-top:12px"><button class="btn r s" data-act="clearnew">Mark all as seen</button><button class="btn g s" data-x="newshow">Show in Films</button></div>`:'<div class="hint">Nothing new. Films you add to your folders show up here by themselves.</div>'}</div>`);
}
X9.push(['casetog','\u21BB','Sideways poster tilt','Posters swing open sideways on hover'],['v:guide','\u{1F4FA}','TV guide','Channels, schedule and channel surfing'],['v:hubs','\u{1F3AC}','Studios and franchises','A24, Ghibli, Bond and more']);
document.addEventListener('click',async e=>{
  const x=e.target.closest&&e.target.closest('[data-x]');if(!x)return;const a=x.dataset.x,d=x.dataset;
  if(a==='tvtune'){GD.tune=d.c;snd('page');render()}
  else if(a==='tvblock'){if(d.now==='1'){GD.tune=d.c;snd('page');render();window.scrollTo(0,0)}else openDetails(d.id)}
  else if(a==='tvstep'){const ch=channels(),i=ch.findIndex(c=>c.id===GD.tune);if(ch.length){GD.tune=ch[(i+(+d.d)+ch.length)%ch.length].id;snd('page');render()}}
  else if(a==='tvjoin'){play(d.id,+d.s)}
  else if(a==='xropen'){XR.manual={id:d.id,t0:Date.now(),off:0,still:true};XR.id='';XR.open=true;closeModal();xrTick()}
  else if(a==='hubopen'){HUB.sel={t:d.t,i:d.i,n:d.n};goView('hub');window.scrollTo(0,0)}
  else if(a==='hubback'){goView('hubs')}
  else if(a==='xrtoggle'){XR.open=!XR.open;const el=document.getElementById('xray');if(el)el.classList.toggle('on',XR.open)}
  else if(a==='xrbio'){
    const id='xb_'+d.n.replace(/\W/g,''),box=document.getElementById(id);if(!box)return;
    if(box.innerHTML){box.innerHTML='';return}
    box.innerHTML='<div class="xrb">Loading...</div>';
    let r=XR.bio[d.n];if(!r){try{r=await api('/api/person?name='+encodeURIComponent(d.n))}catch(er){r={error:'Could not load.'}}if(r&&!r.error)XR.bio[d.n]=r}
    box.innerHTML=r&&!r.error?`<div class="xrb">${esc((r.bio||'No biography on TMDB.').slice(0,420))}${(r.bio||'').length>420?'...':''} <a class="pl" data-person="${esc(d.n)}">Full page</a></div>`:`<div class="xrb">${esc((r&&r.error)||'No profile.')}</div>`;
  }
  else if(a==='bell')openBell();
  else if(a==='newshow'){S.state='new';closeModal();document.querySelector('.tab[data-view=all]').click()}
});

/* ---------- rankings and awards, director spotlight, Wrapped, daily mix, achievements ---------- */
{const st=document.createElement('style');st.textContent=`
.chs{display:flex;gap:8px;flex-wrap:wrap;padding:16px 4% 0}.chs a{padding:7px 14px;border-radius:3px;background:var(--s2);color:var(--mute);font-size:12px;letter-spacing:1px;text-transform:uppercase;font-weight:600;cursor:pointer}.chs a.on{background:var(--acb);color:#fff}.chs a:hover{color:#fff}
.chp{margin:16px 4% 0;max-width:760px}.chp .pb{height:8px;background:var(--s2);border-radius:4px;overflow:hidden;margin:8px 0}.chp .pb i{display:block;height:100%;background:linear-gradient(90deg,#ff8000,var(--ac),#40bcf4)}.chp b{color:#fff}.chp span{color:var(--mute);font-size:13px}
.chg{display:grid;grid-template-columns:repeat(auto-fill,minmax(250px,1fr));gap:8px;padding:14px 4% 50px}
.ci{display:flex;gap:10px;align-items:center;background:var(--s1);border:1px solid var(--s2);border-radius:4px;padding:8px;min-height:62px}.ci[data-info],.ci[data-off]{cursor:pointer}.ci[data-info]:hover,.ci[data-off]:hover{border-color:var(--line)}
.ci .n{width:26px;text-align:center;color:#678;font-size:12px;flex:none}.ci img,.ci .ph{width:38px;height:56px;border-radius:3px;object-fit:cover;background:var(--s2);flex:none}
.ci b{display:block;color:#fff;font-weight:600;font-size:13px}.ci small{color:#678;font-size:11.5px}
.ci.pc{border-left:3px solid var(--ac)}.ci.seen{border-left:3px solid #40bcf4}.ci.none{opacity:.6}.ci.pc small em,.ci.seen small em{font-style:normal;color:var(--ac)}.ci.seen small em{color:#40bcf4}
.t250{padding:14px 4% 50px;max-width:900px}.t250 .it{display:flex;gap:12px;align-items:center;padding:7px 0;border-bottom:1px solid var(--s2);cursor:pointer}.t250 .rk{width:34px;text-align:right;color:#678;font-size:13px}.t250 img{width:40px;border-radius:3px}.t250 b{color:#fff;font-weight:600}.t250 .g{color:var(--ac);margin-left:auto}.t250 .it:hover b{color:var(--ac)}
.hx9{display:grid;grid-template-columns:2fr 1fr;gap:14px;margin:0 4% 22px}@media(max-width:1000px){.hx9{grid-template-columns:1fr}}
.hxc{background:var(--s1);border:1px solid var(--s2);border-radius:6px;padding:14px 16px}.hxc .k{font-size:11px;letter-spacing:1.4px;font-weight:700;color:var(--ac)}.hxc h4{margin:4px 0 8px;color:#fff;font-size:17px}
.mixr{display:flex;gap:8px;align-items:center;overflow-x:auto;padding:2px 0 8px}.mixr img,.mixr .fb{width:70px;aspect-ratio:2/3;border-radius:4px;object-fit:cover;flex:none;cursor:pointer;font-size:9px}.mixr i{color:var(--line);font-style:normal;flex:none}
.mixp{display:flex;gap:16px;overflow-x:auto;padding:18px 4% 8px}.mixk{flex:none;width:170px;text-align:center}.mixk img,.mixk .fb{width:170px;aspect-ratio:2/3;border-radius:6px;object-fit:cover;display:block;cursor:pointer}.mixk b{display:block;color:#fff;margin-top:8px;font-size:14px}.mixk small{color:#678}.mixk .no{color:var(--ac);font-size:12px;letter-spacing:1px;margin-bottom:4px}
.spl{display:flex;gap:6px;flex-wrap:wrap;padding:12px 4% 0}.spl a{padding:4px 9px;border-radius:3px;background:var(--s2);color:var(--mute);font-size:12px;cursor:pointer}.spl a:hover,.spl a.on{background:var(--line);color:#fff}
.fes{font-size:13.5px;line-height:1.65;color:#cdd;max-width:700px;margin:4px 0 12px;font-style:italic}
.ach{display:grid;grid-template-columns:repeat(auto-fill,minmax(250px,1fr));gap:12px;padding:16px 4% 50px}
.ac{position:relative;background:var(--s1);border:1px solid var(--s2);border-radius:8px;padding:14px;opacity:.55}.ac.on{opacity:1}
.ac i{display:block;font-style:normal;font-size:30px}.ac b{display:block;color:#fff;margin:4px 0 2px}.ac small{color:var(--mute);font-size:12px;display:block}.ac .tr{position:absolute;top:10px;right:12px;font-size:10px;letter-spacing:1.2px;font-weight:700}
.ac .pb{height:5px;background:var(--s2);border-radius:3px;margin-top:10px;overflow:hidden}.ac .pb u{display:block;height:100%}
.ac.t0 .tr{color:var(--mute)}.ac.t0 .pb u{background:var(--mute)}
.ac.t1.on{border-color:#40bcf4;box-shadow:0 0 14px #40bcf433}.ac.t1 .tr{color:#40bcf4}.ac.t1 .pb u{background:#40bcf4}
.ac.t2.on{border-color:#a35cff;box-shadow:0 0 18px #a35cff44}.ac.t2 .tr{color:#a35cff}.ac.t2 .pb u{background:#a35cff}
.ac.t3.on{border-color:#ffcf5a;box-shadow:0 0 22px #ffcf5a55;background:linear-gradient(120deg,var(--s1),#2a2416 50%,var(--s1));background-size:200% 100%;animation:shim9 4s linear infinite}.ac.t3 .tr{color:#ffcf5a}.ac.t3 .pb u{background:#ffcf5a}
@keyframes shim9{from{background-position:0 0}to{background-position:-200% 0}}
.ac .pin{position:absolute;bottom:10px;right:12px;color:#678;cursor:pointer;font-size:18px}.ac .pin.on{color:#ffcf5a}
.show9{display:flex;gap:12px;flex-wrap:wrap}.show9 .ac{width:200px;opacity:1}
#wrap{position:fixed;inset:0;z-index:900;color:#fff;display:flex;align-items:center;justify-content:center;text-align:center;transition:background .6s}
#wrap .wbars{position:absolute;top:14px;left:14px;right:14px;display:flex;gap:5px;z-index:5}#wrap .wbars span{flex:1;height:3px;background:#ffffff40;border-radius:2px;overflow:hidden}#wrap .wbars span i{display:block;height:100%;width:0;background:#fff}
#wrap .wbars span.d i{width:100%}#wrap .wbars span.c i{animation:wfill 6.5s linear forwards}@keyframes wfill{to{width:100%}}
#wrap .wx{position:absolute;top:30px;right:22px;z-index:6;font-size:22px;cursor:pointer;opacity:.8}
#wrap .wnav{position:absolute;top:50px;bottom:0;width:35%;z-index:4;cursor:pointer}#wrap .wnav.l{left:0}#wrap .wnav.r{right:0;width:65%}
#wrap .wst{max-width:760px;padding:0 30px;z-index:3;animation:wpop .7s cubic-bezier(.2,.9,.2,1) both}
@keyframes wpop{from{opacity:0;transform:translateY(40px) scale(.94)}to{opacity:1;transform:none}}
#wrap .wk{font-size:13px;letter-spacing:3px;text-transform:uppercase;opacity:.85;margin-bottom:14px}
#wrap .wb{font-size:clamp(64px,13vw,150px);font-weight:800;line-height:1;margin:6px 0;font-variant-numeric:tabular-nums}
#wrap .wm{font-size:clamp(22px,3.4vw,38px);font-weight:700;margin:6px 0}#wrap .ws{font-size:17px;opacity:.85;margin-top:8px}
#wrap .wposters{display:flex;gap:10px;justify-content:center;margin:18px 0}#wrap .wposters img{width:110px;border-radius:6px;box-shadow:0 10px 30px #000a;animation:wpop .8s both}
#wrap .wbarsx{display:flex;gap:6px;align-items:flex-end;justify-content:center;height:120px;margin-top:20px}#wrap .wbarsx i{display:block;width:26px;background:#fff;border-radius:3px 3px 0 0;opacity:.9;animation:wgrow .9s both;transform-origin:bottom}
@keyframes wgrow{from{transform:scaleY(0)}to{transform:scaleY(1)}}
#wrap .wbtn{display:inline-block;margin:14px 6px 0;padding:10px 20px;border-radius:30px;background:#fff;color:var(--bg);font-weight:700;cursor:pointer;font-size:14px;position:relative;z-index:7}
`;document.head.appendChild(st)}
const jn=t=>(t||'').toLowerCase().normalize('NFKD').replace(/[\u0300-\u036f]/g,'').replace(/&/g,'and').replace(/[^a-z0-9]+/g,'');
const pl9=s=>s.split(';').map(x=>{const i=x.lastIndexOf('|');return [x.slice(0,i),+x.slice(i+1)]});
const CH9={
 afi:{n:'AFI 100 Years...100 Movies',items:pl9(`Citizen Kane|1941;The Godfather|1972;Casablanca|1942;Raging Bull|1980;Singin' in the Rain|1952;Gone with the Wind|1939;Lawrence of Arabia|1962;Schindler's List|1993;Vertigo|1958;The Wizard of Oz|1939;City Lights|1931;The Searchers|1956;Star Wars|1977;Psycho|1960;2001: A Space Odyssey|1968;Sunset Boulevard|1950;The Graduate|1967;The General|1926;On the Waterfront|1954;It's a Wonderful Life|1946;Chinatown|1974;Some Like It Hot|1959;The Grapes of Wrath|1940;E.T. the Extra-Terrestrial|1982;To Kill a Mockingbird|1962;Mr. Smith Goes to Washington|1939;High Noon|1952;All About Eve|1950;Double Indemnity|1944;Apocalypse Now|1979;The Maltese Falcon|1941;The Godfather Part II|1974;One Flew Over the Cuckoo's Nest|1975;Snow White and the Seven Dwarfs|1937;Annie Hall|1977;The Bridge on the River Kwai|1957;The Best Years of Our Lives|1946;The Treasure of the Sierra Madre|1948;Dr. Strangelove|1964;The Sound of Music|1965;King Kong|1933;Bonnie and Clyde|1967;Midnight Cowboy|1969;The Philadelphia Story|1940;Shane|1953;It Happened One Night|1934;A Streetcar Named Desire|1951;Rear Window|1954;Intolerance|1916;The Lord of the Rings: The Fellowship of the Ring|2001;West Side Story|1961;Taxi Driver|1976;The Deer Hunter|1978;M*A*S*H|1970;North by Northwest|1959;Jaws|1975;Rocky|1976;The Gold Rush|1925;Nashville|1975;Duck Soup|1933;Sullivan's Travels|1941;American Graffiti|1973;Cabaret|1972;Network|1976;The African Queen|1951;Raiders of the Lost Ark|1981;Who's Afraid of Virginia Woolf?|1966;Unforgiven|1992;Tootsie|1982;A Clockwork Orange|1971;Saving Private Ryan|1998;The Shawshank Redemption|1994;Butch Cassidy and the Sundance Kid|1969;The Silence of the Lambs|1991;In the Heat of the Night|1967;Forrest Gump|1994;All the President's Men|1976;Modern Times|1936;The Wild Bunch|1969;The Apartment|1960;Spartacus|1960;Sunrise|1927;Titanic|1997;Easy Rider|1969;A Night at the Opera|1935;Platoon|1986;12 Angry Men|1957;Bringing Up Baby|1938;The Sixth Sense|1999;Swing Time|1936;Sophie's Choice|1982;Goodfellas|1990;The French Connection|1971;Pulp Fiction|1994;The Last Picture Show|1971;Do the Right Thing|1989;Blade Runner|1982;Yankee Doodle Dandy|1942;Toy Story|1995;Ben-Hur|1959`)},
 oscar:{n:'Oscar Best Picture winners',items:pl9(`Wings|1927;The Broadway Melody|1929;All Quiet on the Western Front|1930;Cimarron|1931;Grand Hotel|1932;Cavalcade|1933;It Happened One Night|1934;Mutiny on the Bounty|1935;The Great Ziegfeld|1936;The Life of Emile Zola|1937;You Can't Take It with You|1938;Gone with the Wind|1939;Rebecca|1940;How Green Was My Valley|1941;Mrs. Miniver|1942;Casablanca|1942;Going My Way|1944;The Lost Weekend|1945;The Best Years of Our Lives|1946;Gentleman's Agreement|1947;Hamlet|1948;All the King's Men|1949;All About Eve|1950;An American in Paris|1951;The Greatest Show on Earth|1952;From Here to Eternity|1953;On the Waterfront|1954;Marty|1955;Around the World in 80 Days|1956;The Bridge on the River Kwai|1957;Gigi|1958;Ben-Hur|1959;The Apartment|1960;West Side Story|1961;Lawrence of Arabia|1962;Tom Jones|1963;My Fair Lady|1964;The Sound of Music|1965;A Man for All Seasons|1966;In the Heat of the Night|1967;Oliver!|1968;Midnight Cowboy|1969;Patton|1970;The French Connection|1971;The Godfather|1972;The Sting|1973;The Godfather Part II|1974;One Flew Over the Cuckoo's Nest|1975;Rocky|1976;Annie Hall|1977;The Deer Hunter|1978;Kramer vs. Kramer|1979;Ordinary People|1980;Chariots of Fire|1981;Gandhi|1982;Terms of Endearment|1983;Amadeus|1984;Out of Africa|1985;Platoon|1986;The Last Emperor|1987;Rain Man|1988;Driving Miss Daisy|1989;Dances with Wolves|1990;The Silence of the Lambs|1991;Unforgiven|1992;Schindler's List|1993;Forrest Gump|1994;Braveheart|1995;The English Patient|1996;Titanic|1997;Shakespeare in Love|1998;American Beauty|1999;Gladiator|2000;A Beautiful Mind|2001;Chicago|2002;The Lord of the Rings: The Return of the King|2003;Million Dollar Baby|2004;Crash|2004;The Departed|2006;No Country for Old Men|2007;Slumdog Millionaire|2008;The Hurt Locker|2008;The King's Speech|2010;The Artist|2011;Argo|2012;12 Years a Slave|2013;Birdman or (The Unexpected Virtue of Ignorance)|2014;Spotlight|2015;Moonlight|2016;The Shape of Water|2017;Green Book|2018;Parasite|2019;Nomadland|2020;CODA|2021;Everything Everywhere All at Once|2022;Oppenheimer|2023;Anora|2024`)},
 palme:{n:"Cannes Palme d'Or winners",items:pl9(`The Lost Weekend|1945;Miracle in Milan|1951;Othello|1951;The Wages of Fear|1953;Gate of Hell|1953;Marty|1955;The Silent World|1956;Friendly Persuasion|1956;The Cranes Are Flying|1957;Black Orpheus|1959;La Dolce Vita|1960;Viridiana|1961;The Leopard|1963;The Umbrellas of Cherbourg|1964;The Knack ...and How to Get It|1965;A Man and a Woman|1966;Blow-Up|1966;If....|1968;M*A*S*H|1970;The Go-Between|1971;The Mattei Affair|1972;Scarecrow|1973;The Conversation|1974;Taxi Driver|1976;Padre Padrone|1977;The Tree of Wooden Clogs|1978;Apocalypse Now|1979;The Tin Drum|1979;All That Jazz|1979;Kagemusha|1980;Man of Iron|1981;Missing|1982;Yol|1982;The Ballad of Narayama|1983;Paris, Texas|1984;When Father Was Away on Business|1985;The Mission|1986;Under the Sun of Satan|1987;Pelle the Conqueror|1987;Sex, Lies, and Videotape|1989;Wild at Heart|1990;Barton Fink|1991;The Best Intentions|1992;Farewell My Concubine|1993;The Piano|1993;Pulp Fiction|1994;Underground|1995;Secrets & Lies|1996;Taste of Cherry|1997;The Eel|1997;Eternity and a Day|1998;Rosetta|1999;Dancer in the Dark|2000;The Son's Room|2001;The Pianist|2002;Elephant|2003;Fahrenheit 9/11|2004;L'Enfant|2005;The Wind That Shakes the Barley|2006;4 Months, 3 Weeks and 2 Days|2007;The Class|2008;The White Ribbon|2009;Uncle Boonmee Who Can Recall His Past Lives|2010;The Tree of Life|2011;Amour|2012;Blue Is the Warmest Colour|2013;Winter Sleep|2014;Dheepan|2015;I, Daniel Blake|2016;The Square|2017;Shoplifters|2018;Parasite|2019;Titane|2021;Triangle of Sadness|2022;Anatomy of a Fall|2023;Anora|2024;It Was Just an Accident|2025`)}
};
function chItems(id,list){
  const idx={},oidx={};list.forEach(m=>{const k=jn(m.title);(idx[k]=idx[k]||[]).push(m)});(OFF.off||[]).forEach(r=>{const k=jn(r.t);(oidx[k]=oidx[k]||[]).push(r)});
  const near=(a,y)=>a&&a.find(x=>{const yy=x.year||x.y||0;return !y||!yy||Math.abs(yy-y)<=1});
  return CH9[id].items.map(([t,y],i)=>{const m=near(idx[jn(t)],y),r=!m&&near(oidx[jn(t)],y);
    return {i:i+1,t,y,m,r,state:m?'pc':(r&&r.w)?'seen':'none',seen:m?!!(m.watched||(m.diary&&m.diary.length)):!!(r&&r.w)}});
}
function chaseV(list){
  ensureOff();const tab=S.cl||'top';
  const tabs=[['top','My top 250'],['afi','AFI 100'],['oscar','Best Picture'],['palme',"Palme d'Or"]];
  let h=bar9('Rankings &amp; awards')+`<div class="chs">${tabs.map(t=>`<a class="${tab===t[0]?'on':''}" data-x="chtab" data-k="${t[0]}">${t[1]}</a>`).join('')}</div>`;
  if(tab==='top'){
    const it=[];list.forEach(m=>{if(m.my_rating>0)it.push({r:m.my_rating,v:m.rating||0,t:m.title,y:m.year,img:m.poster?`/img/p/${m.id}?v=${m.v}`:'',a:`data-info="${m.id}"`})});
    (OFF.off||[]).forEach(r=>{if(r.r>0)it.push({r:r.r,v:r.v||0,t:r.t,y:r.y,img:r.p?`https://image.tmdb.org/t/p/w92${r.p}`:'',a:`data-off="${esc(r.k)}"`})});
    it.sort((a,b)=>b.r-a.r||b.v-a.v||a.t.localeCompare(b.t));
    h+=`<div class="chp"><b>${Math.min(250,it.length)}</b> <span>of your top 250 filled. Ranked by your own rating, then TMDB score. ${it.length?'':'Rate some films to start.'}</span><div class="pb"><i style="width:${Math.min(100,it.length*100/250)}%"></i></div></div>`;
    h+=`<div class="t250">${it.slice(0,250).map((x,i)=>`<div class="it" ${x.a}><span class="rk">${i+1}</span>${x.img?`<img src="${x.img}">`:'<div class="ph" style="width:40px;height:60px;background:#2c3440;border-radius:3px"></div>'}<b>${esc(x.t)}</b><span style="color:#678">${x.y||''}</span><span class="g">${hst(x.r)}</span></div>`).join('')}</div>`;
    return h;
  }
  const it=chItems(tab,list),own=it.filter(x=>x.state==='pc').length,seen=it.filter(x=>x.seen).length,f=S.chf||'all';
  h+=`<div class="chp"><b>${esc(CH9[tab].n)}</b><div class="pb"><i style="width:${seen*100/it.length}%"></i></div><span>You have seen <b>${seen}</b> of ${it.length} (${Math.round(seen*100/it.length)}%). <b>${own}</b> are on this PC.</span></div>
   <div class="chs" style="padding-top:12px">${[['all','All'],['pc','On this PC'],['miss','Missing']].map(t=>`<a class="${f===t[0]?'on':''}" data-x="chf" data-k="${t[0]}">${t[1]}</a>`).join('')}</div>
   <div class="chg">${it.filter(x=>f==='all'||(f==='pc'?x.state==='pc':x.state!=='pc')).map(x=>{
    const img=x.m&&x.m.poster?`<img src="/img/p/${x.m.id}?v=${x.m.v}">`:x.r&&x.r.p?`<img src="https://image.tmdb.org/t/p/w92${x.r.p}">`:'<div class="ph"></div>';
    const lab=x.state==='pc'?'On this PC'+(x.seen?', watched':''):x.state==='seen'?'Seen on Letterboxd':'Not on this PC';
    return `<div class="ci ${x.state}" ${x.m?`data-info="${x.m.id}"`:x.r?`data-off="${esc(x.r.k)}"`:''}><span class="n">${x.i}</span>${img}<div><b>${esc(x.t)}</b><small>${x.y||''} &bull; <em>${lab}</em></small></div></div>`}).join('')}</div>`;
  return h;
}

/* ----- director spotlight ----- */
function weekNo(){const t=new Date();return t.getFullYear()*100+Math.floor((t-new Date(t.getFullYear(),0,1))/6048e5)}
function spotDirs(list){const dc={};list.forEach(m=>m.status==='ok'&&m.director&&m.director.split(', ').forEach(d=>(dc[d]=dc[d]||[]).push(m)));return Object.keys(dc).filter(d=>dc[d].length>=2).sort().map(d=>({d,l:dc[d].sort((a,b)=>(a.year||0)-(b.year||0))}))}
function spotPick(list){
  const ds=spotDirs(list);if(!ds.length)return null;
  if(S.spd){const f=ds.find(x=>x.d===S.spd);if(f)return {...f,ds}}
  const r=gRng('spot'+weekNo());return {...ds[Math.floor(r()*ds.length)],ds};
}
function spotV(list){
  const p=spotPick(list);if(!p)return bar9('Director spotlight')+note9('Needs a director with at least two films in your library.');
  const w=p.l.filter(m=>m.watched||(m.diary&&m.diary.length)).length,nxt=p.l.find(m=>!(m.watched||(m.diary&&m.diary.length)))||p.l[0];
  return bar9('Director spotlight',`<span style="color:#9ab;font-size:13px">A new director every week</span>`)
   +`<div class="chp"><b style="font-size:26px">${esc(p.d)}</b><div class="pb"><i style="width:${w*100/p.l.length}%"></i></div><span>${w} of ${p.l.length} watched. Films in order of release:</span></div>
   <div class="acts" style="padding:12px 4% 0"><button class="btn r s" data-x="spplay" data-id="${nxt.id}">&#9654; Watch in order: ${esc(nxt.title)}</button><button class="btn g s" data-person="${esc(p.d)}">Full profile</button></div>
   <div class="grid">${p.l.map((m,i)=>`<div class="rlc"><div class="rln">${i+1}</div>${card(m)}</div>`).join('')}</div>
   <div class="sh9" style="margin:6px 4% 0">Other directors in your library</div><div class="spl">${p.ds.filter(x=>x.d!==p.d).map(x=>`<a data-x="spdir" data-d="${esc(x.d)}">${esc(x.d)} <small>${x.l.length}</small></a>`).join('')}</div>`;
}

/* ----- daily mix ----- */
function dailyMix(list){
  const L=list.filter(m=>m.status==='ok'&&m.runtime>0);if(L.length<6)return null;
  const r=gRng('mix'+td()+(S.mixr||0));let pool=L.filter(m=>!m.watched);if(pool.length<8)pool=L;
  let cur=pool[Math.floor(r()*pool.length)];const out=[cur];
  const sim=(a,b)=>(a.genres||[]).filter(g=>(b.genres||[]).includes(g)).length*2+Math.max(0,3-Math.abs((a.year||0)-(b.year||0))/10)+Math.max(0,2-Math.abs(a.runtime-b.runtime)/30)+r()*1.5;
  while(out.length<5){const c=pool.filter(m=>!out.includes(m));if(!c.length)break;c.sort((a,b)=>sim(cur,b)-sim(cur,a));cur=c[0];out.push(cur)}
  return out;
}
function mixV(list){
  const m=dailyMix(list);if(!m)return bar9('Daily mix')+note9('Needs at least 6 films with details.');
  const tot=m.reduce((a,x)=>a+x.runtime,0);
  return bar9('Your evening mix',`<button class="btn g s" data-x="mixr">Remix</button><button class="btn r s" data-x="spplay" data-id="${m[0].id}">&#9654; Play the first film</button><span style="color:#9ab;font-size:13px">${m.length} films &bull; ${Math.floor(tot/60)}h ${tot%60}m &bull; ${td()}</span>`)
   +`<div class="mixp">${m.map((x,i)=>`<div class="mixk" data-info="${x.id}"><div class="no">${i+1}</div>${x.poster?`<img src="/img/p/${x.id}?v=${x.v}">`:`<div class="fb" style="--h:${hue(x.title)}">${esc(x.title)}</div>`}<b>${esc(x.title)}</b><small>${[x.year,rt(x)].filter(Boolean).join(' &bull; ')}</small></div>`).join('')}</div>
   <div class="hint" style="padding:0 4%">Films are ordered so the genre, era and length shift gently from one to the next. A new mix each day.</div>`;
}
function homeExtras(){
  const list=S.movies,m=dailyMix(list),p=spotPick(list);if(!m&&!p)return '';
  return `<div class="hx9">${m?`<div class="hxc"><div class="k">YOUR EVENING MIX</div><h4>${m.length} films, one smooth night</h4><div class="mixr">${m.map((x,i)=>(i?'<i>&rsaquo;</i>':'')+(x.poster?`<img src="/img/p/${x.id}?v=${x.v}" data-info="${x.id}" title="${esc(x.title)}">`:`<div class="fb" style="--h:${hue(x.title)}" data-info="${x.id}">${esc(x.title)}</div>`)).join('')}</div><div class="acts"><button class="btn r s" data-x="spplay" data-id="${m[0].id}">&#9654; Play first</button><button class="btn g s" data-x="mixr">Remix</button><button class="btn g s" data-x="gov" data-v="mix">Open</button></div></div>`:'<div></div>'}
   ${p?`<div class="hxc"><div class="k">DIRECTOR SPOTLIGHT</div><h4>${esc(p.d)}</h4><div class="hint" style="margin:0 0 12px">${p.l.length} films in your library, ${p.l.filter(x=>x.watched||(x.diary&&x.diary.length)).length} watched</div><div class="acts"><button class="btn r s" data-x="gov" data-v="spot">Watch in order</button></div></div>`:''}</div>`;
}
{const _f2=factHtml;factHtml=function(){return _f2()+homeExtras()}}

/* ----- achievements ----- */
function achCtx(list){
  const c=bctx(),w=list.filter(m=>m.watched||(m.diary&&m.diary.length)),gc={},fr={};
  w.forEach(m=>(m.genres||[]).forEach(g=>gc[g]=(gc[g]||0)+1));
  list.forEach(m=>{if(m.collection)(fr[m.collection]=fr[m.collection]||[]).push(m)});
  const ch=id=>chItems(id,list).filter(x=>x.seen).length;
  c.hours=Math.round(w.reduce((a,m)=>a+(m.runtime||0),0)/60);c.gmax=Math.max(0,...Object.values(gc));
  c.fr=Object.values(fr).filter(a=>a.length>=3&&a.every(m=>m.watched||(m.diary&&m.diary.length))).length;
  c.rev=diaryAll().filter(e=>e.m.diary&&e.m.diary.some(x=>x.rv)).length;c.lists=((S.st&&S.st.rlists)||[]).length;c.liked=list.filter(m=>m.liked).length;
  c.silent=w.some(m=>m.year&&m.year<1930)?1:0;c.epic3=w.filter(m=>m.runtime>=180).length;c.afi=ch('afi');c.osc=ch('oscar');c.pal=ch('palme');
  return c;
}
const ACH=[
 ['a1','First Reel','\u{1F3AC}','Log your first film',0,c=>[c.n,1]],['a2','Ten Club','\u{1F39F}\uFE0F','Log 10 films',0,c=>[c.n,10]],['a3','Critic','\u2B50','Rate 25 films',0,c=>[c.rated,25]],['a4','Rewatcher','\u{1F501}','Watch 5 films again',0,c=>[c.rew,5]],['a5','Heartbreaker','\u2665\uFE0F','Like 10 films',0,c=>[c.liked,10]],
 ['b1','On a Roll','\u{1F525}','7 days in a row',1,c=>[c.st.best,7]],['b2','Genre Hopper','\u{1F308}','Watch 8 different genres',1,c=>[c.gen,8]],['b3','Auteur Fan','\u{1F3A9}','5 films by one director',1,c=>[c.dev,5]],['b4','Reviewer','\u270D\uFE0F','Write 10 reviews',1,c=>[c.rev,10]],['b5','List Maker','\u{1F4DD}','Make 3 ranked lists',1,c=>[c.lists,3]],['b6','Binge Month','\u{1F4C5}','10 films in one month',1,c=>[c.mo,10]],['b7','Silent Era','\u{1F3A9}','Watch a film from before 1930',1,c=>[c.silent,1]],['b8','Century','\u{1F4AF}','Log 100 films',1,c=>[c.n,100]],['b9','Golden Starter','\u{1F3C6}','See 15 Best Picture winners',1,c=>[c.osc,15]],['b10','AFI Starter','\u{1F3DB}\uFE0F','See 10 of the AFI 100',1,c=>[c.afi,10]],
 ['c1','Every Decade','\u231B','Films from 9 different decades',2,c=>[c.decs,9]],['c2','Rate 100','\u{1F31F}','Rate 100 films',2,c=>[c.rated,100]],['c3','Franchise Finisher','\u{1F3C1}','Watch every film of a 3+ film series on your PC',2,c=>[c.fr,1]],['c4','Genre Master','\u{1F451}','25 films of one genre',2,c=>[c.gmax,25]],['c5','Hundred Hours','\u23F1\uFE0F','Watch 100 hours',2,c=>[c.hours,100]],['c6','Palme Hunter','\u{1F334}','See 5 Palme d\'Or winners',2,c=>[c.pal,5]],['c7','AFI Scholar','\u{1F393}','See 40 of the AFI 100',2,c=>[c.afi,40]],['c8','Marathon Man','\u{1F3C3}','3 films in one day',2,c=>[c.day,3]],['c9','Epic Viewer','\u{1F3D4}\uFE0F','3 films over 3 hours',2,c=>[c.epic3,3]],
 ['d1','Eternal Flame','\u{1F31E}','30 days in a row',3,c=>[c.st.best,30]],['d2','Thousand Hours','\u{1F30C}','Watch 1000 hours',3,c=>[c.hours,1000]],['d3','AFI Completionist','\u{1F4DC}','See 75 of the AFI 100',3,c=>[c.afi,75]],['d4','Best Picture Buff','\u{1F947}','See 60 Best Picture winners',3,c=>[c.osc,60]],['d5','Five Hundred','\u{1F3AF}','Log 500 films',3,c=>[c.n,500]]
];
const TIERN=['COMMON','RARE','EPIC','LEGENDARY'];
const achPins=()=>{try{const a=JSON.parse(localStorage.getItem('ml_ach_pin')||'[]');return Array.isArray(a)?a:[]}catch(e){return []}};
function achCard(a,c,pin){const p=a[5](c),on=p[0]>=p[1],pn=achPins().includes(a[0]);
  return `<div class="ac t${a[4]}${on?' on':''}"><span class="tr">${TIERN[a[4]]}</span><i>${a[2]}</i><b>${esc(a[1])}</b><small>${esc(a[3])}</small><div class="pb"><u style="width:${Math.min(100,p[0]*100/p[1])}%"></u></div><small>${Math.min(p[0],p[1])} / ${p[1]}</small>${pin&&on?`<span class="pin${pn?' on':''}" data-x="achpin" data-a="${a[0]}" title="Pin to profile">&#9733;</span>`:''}</div>`}
function achV(list){
  ensureOff();const c=achCtx(list),un=ACH.filter(a=>a[5](c)[0]>=a[5](c)[1]).length;
  return bar9('Achievements',`<span style="color:#9ab;font-size:13px">${un} of ${ACH.length} unlocked &bull; click the star on an unlocked one to pin it to your profile (max 3)</span>`)+`<div class="ach">${[3,2,1,0].flatMap(t=>ACH.filter(a=>a[4]===t)).map(a=>achCard(a,c,true)).join('')}</div>`;
}
function showcaseHtml(){
  const c=achCtx(S.movies),pins=achPins().map(id=>ACH.find(a=>a[0]===id)).filter(a=>a&&a[5](c)[0]>=a[5](c)[1]).slice(0,3);
  return `<div class="prsec">Showcase</div>${pins.length?`<div class="show9">${pins.map(a=>achCard(a,c,false)).join('')}</div>`:'<div class="hint">Pin up to 3 unlocked achievements from the Achievements page.</div>'}`;
}
function achCheck(){
  if(!S.movies.length)return;
  const c=achCtx(S.movies),un=ACH.filter(a=>a[5](c)[0]>=a[5](c)[1]).map(a=>a[0]);let seen=null;
  try{seen=JSON.parse(localStorage.getItem('ml_ach_seen')||'null')}catch(e){}
  try{localStorage.setItem('ml_ach_seen',JSON.stringify(un))}catch(e){}
  if(!seen)return;
  un.filter(i=>!seen.includes(i)).slice(0,2).forEach((i,k)=>setTimeout(()=>{const a=ACH.find(x=>x[0]===i);trophy([a[0],a[1]+' ('+TIERN[a[4]].toLowerCase()+')',a[2],a[3]])},k*3600+1800));
}
{const _r=render;render=function(){_r();try{achCheck()}catch(e){}}}

/* ----- Wrapped ----- */
let WR=window.WR={i:0,sl:[],t:null,y:'',yrs:[],sum:null};
const WPC={};
const WVIBE={1910:'the very first reels',1920:'silent shadows and flickering light',1930:'golden-age glamour',1940:'noir nights',1950:'technicolor dreams',1960:'new waves and bold style',1970:'gritty auteurs',1980:'neon and synths',1990:'indie spirit',2000:'big-screen spectacle',2010:'the franchise era',2020:'fresh off the press'};
function wrapPersona(s){
  const R=[
   [s.rew>.22,'The Comfort Rewatcher','You go back to the films you love, and that is a superpower.','\u{1F501}'],
   [s.mxday>=3,'The Marathoner','One film a night is not enough. You clear the whole evening.','\u{1F3C3}'],
   [s.streak>=10,'The Daily Ritualist','Film is part of your routine, like coffee.','\u2615'],
   [s.ctry>=8,'The Globetrotter','Your watchlist needs a passport.','\u{1F30D}'],
   [s.dtop>=.25&&s.n>=8,'The Completionist','Find a director you like and you watch everything they made.','\u{1F4DA}'],
   [s.avg>=4.3,'The Enthusiast','You love almost everything you watch, and it shows.','\u{1F49B}'],
   [s.avg>0&&s.avg<=2.8,'The Tough Critic','Hard to impress, so your five stars really mean something.','\u{1F9D0}'],
   [s.old>.5,'The Time Traveller','Over half your watching happened before 1980.','\u231B'],
   [s.wk>=.7&&s.n>=8,'The Weekend Warrior','Weekdays are for waiting. Weekends are for cinema.','\u{1F39F}\uFE0F'],
   [s.epic>.35,'The Epic Chaser','You like a film that takes its time.','\u{1F3D4}\uFE0F'],
   [s.short>.45,'The Short-Form Sprinter','Quick, sharp, and on to the next one.','\u26A1']
  ],hit=R.find(r=>r[0]);if(hit)return [hit[1],hit[2],hit[3]];
  const m={Horror:['The Thrill Seeker','You like your evenings with a pulse.','\u{1F47B}'],Comedy:['The Mood Lifter','Life is better with a laugh in it.','\u{1F602}'],Drama:['The Feeler','You come for the people, not the plot.','\u{1F3AD}'],'Science Fiction':['The Dreamer','You live a few decades ahead.','\u{1F680}'],Animation:['The Kid at Heart','Colour, wonder and no apologies.','\u{1F3A8}'],Documentary:['The Curious Mind','You watch to learn something.','\u{1F50D}'],Crime:['The Detective','You always spot the twist coming.','\u{1F575}\uFE0F'],Thriller:['The Edge Sitter','You do not blink during the good parts.','\u{1F630}'],Romance:['The Hopeless Romantic','Big feelings, big screens.','\u2764\uFE0F'],Action:['The Adrenaline Junkie','Louder is better.','\u{1F4A5}'],Fantasy:['The Wanderer','Maps, magic and long journeys.','\u{1F9D9}'],War:['The History Buff','You want the weight of real events.','\u2694\uFE0F']};
  return m[s.genre]||['The Explorer','Wide taste and no rules.','\u{1F9ED}'];
}
function wrapData(){
  const E=diaryAll();
  if(!E.length){toast('Log some films, or import your Letterboxd diary, first.');return null}
  const yrs=[...new Set(E.map(e=>e.d.slice(0,4)))].sort().reverse();let y=WR.y;
  if(y!=='all'&&!yrs.includes(y))y=yrs[0];WR.y=y;WR.yrs=yrs;
  const F=y==='all'?E.slice():E.filter(e=>e.d.startsWith(y)),A=[...F].sort((a,b)=>a.d.localeCompare(b.d));
  const ids=[...new Set(F.map(e=>e.m.id))],films=ids.map(id=>F.find(e=>e.m.id===id).m),n=F.length||1;
  const mins=F.reduce((a,e)=>a+(e.m.runtime||0),0),cnt=a=>{const c={};a.forEach(k=>{if(k)c[k]=(c[k]||0)+1});return Object.entries(c).sort((a,b)=>b[1]-a[1])};
  const gs=cnt(F.flatMap(e=>e.m.genres||[])),ds=cnt(F.map(e=>e.m.year?Math.floor(e.m.year/10)*10:0)),dr=cnt(F.flatMap(e=>e.m.director?e.m.director.split(', '):[])),ac=cnt(F.flatMap(e=>(e.m.cast||[]).slice(0,5)));
  const mo=Array(12).fill(0),wd=Array(7).fill(0),by={};F.forEach(e=>{mo[+e.d.slice(5,7)-1]++;wd[(new Date(e.d+'T12:00:00').getDay()+6)%7]++;by[e.d]=(by[e.d]||0)+1});
  const bm=mo.indexOf(Math.max(...mo)),bw=wd.indexOf(Math.max(...wd)),dayc=cnt(F.map(e=>e.d)),st=streaks(F);
  const rated=films.filter(m=>m.my_rating>0&&m.rating>0).map(m=>({m,df:m.my_rating*2-m.rating})),loved=[...rated].sort((a,b)=>b.df-a.df)[0],cold=[...rated].sort((a,b)=>a.df-b.df)[0];
  const best=[...films].sort((a,b)=>(b.my_rating||0)-(a.my_rating||0)||(b.rating||0)-(a.rating||0))[0],rwc=cnt(F.map(e=>e.m.id)).filter(x=>x[1]>=2)[0];
  const lrt=films.filter(m=>m.runtime>0),longest=[...lrt].sort((a,b)=>b.runtime-a.runtime)[0];
  const dna={old:films.filter(m=>m.year&&m.year<1980).length/(films.length||1),epic:lrt.filter(m=>m.runtime>=150).length/(lrt.length||1),short:lrt.filter(m=>m.runtime<95).length/(lrt.length||1),rew:F.filter(e=>e.rw).length/n,wk:(wd[5]+wd[6])/n};
  let pe;
  const lbN=F.filter(e=>e.lb||e.m.offk).length;
  const yf=films.filter(m=>m.year).sort((a,b)=>a.year-b.year),old=yf[0],neu=yf[yf.length-1],shortest=[...lrt].sort((a,b)=>a.runtime-b.runtime)[0],over3=lrt.filter(m=>m.runtime>=180).length;
  const rf=films.filter(m=>m.my_rating>0),top5=[...(rf.length>=3?rf:films)].sort((a,b)=>(b.my_rating||0)-(a.my_rating||0)||(b.rating||0)-(a.rating||0)).filter(m=>m.poster).slice(0,5);
  const avgMy=rf.length?rf.reduce((a,m)=>a+m.my_rating,0)/rf.length:0,rt2=rf.filter(m=>m.rating>0),avgTm=rt2.length?rt2.reduce((a,m)=>a+m.rating/2,0)/rt2.length:0,hist=[1,2,3,4,5].map(k=>rf.filter(m=>Math.ceil(m.my_rating)===k).length);
  const SEAS9=[['Winter','\u2744\uFE0F',[11,0,1]],['Spring','\u{1F338}',[2,3,4]],['Summer','\u2600\uFE0F',[5,6,7]],['Autumn','\u{1F342}',[8,9,10]]];
  const seasons=SEAS9.map(([nm,em,ms])=>{const es=F.filter(e=>ms.includes(+e.d.slice(5,7)-1));return {nm,em,n:es.length,g:(cnt(es.flatMap(e=>e.m.genres||[]))[0]||[''])[0]}}).filter(x=>x.n>0);
  pe=wrapPersona({rew:dna.rew,old:dna.old,epic:dna.epic,short:dna.short,genre:gs[0]&&gs[0][0],n,mxday:dayc[0]?dayc[0][1]:0,streak:st.best,dtop:dr[0]?dr[0][1]/n:0,wk:dna.wk,avg:avgMy,ctry:new Set(films.flatMap(m=>m.countries||[])).size});
  return {old,neu,shortest,over3,top5,avgMy,avgTm,hist,seasons,y,yrs,F,A,films,n:F.length,mins,hrs:Math.round(mins/60),gs,ds,dr,ac,mo,wd,by,bm,bw,dayc,st,loved,cold,best,rwc,longest,dna,pe,lbN};
}
function wrapBuild(){
  const D=wrapData();if(!D)return null;const y=D.y,lab=y==='all'?'All time':y;
  const P=[['#5b1d00','#ff8000'],['#003d1a','#e0a800'],['#0a2f4d','#40bcf4'],['#3b1466','#a35cff'],['#5a1022','#ff6b81'],['#4a3500','#ffcf5a'],['#14181c','#2c3440']];
  const img=m=>m.poster?`<img src="/img/p/${m.id}?v=${m.v}">`:'';
  const posters=D.films.filter(m=>m.poster).sort((a,b)=>(b.my_rating||0)-(a.my_rating||0)||(b.rating||0)-(a.rating||0));
  WR.sum={...D,posters:posters.slice(0,9)};
  const sl=[],mn=MFULL;
  sl.push({c:P[6],wall:'hero',dur:9000,h:`<div class="wk">Letterboxd</div><svg class="wlogo" width="130" viewBox="0 0 46 22" aria-hidden="true"><circle cx="10" cy="11" r="10" fill="#ff8000"/><circle cx="23" cy="11" r="10" fill="#00e054"/><circle cx="36" cy="11" r="10" fill="#40bcf4"/></svg><div class="wm" style="font-size:clamp(40px,8vw,92px);line-height:1">Your ${esc(lab)}<br>in film</div><div class="wchips">${D.yrs.slice(0,6).map(v=>`<span class="wchip${v===y?' on':''}" data-x="wyear" data-y="${v}">${v}</span>`).join('')}<span class="wchip${y==='all'?' on':''}" data-x="wyear" data-y="all">All time</span></div><div class="ws"><span class="wchip" data-x="wend" style="padding:4px 12px;font-size:12px">Skip to the summary</span></div><div class="ws">Tap anywhere to begin${D.lbN?' &bull; '+D.lbN+' watches come from your Letterboxd diary':''}</div>`});
  const eq=D.hrs>=12?`${(D.mins/60/11.43).toFixed(1)} runs through the extended Lord of the Rings trilogy`:`one film every ${Math.max(1,Math.round((y==='all'?365*D.yrs.length:365)/D.n))} days`;
  sl.push({c:P[0],wall:'pop',h:`<div class="wk">You watched</div><div class="wb" data-cu="${D.n}">0</div><div class="wm">films</div><div class="ws">${D.hrs} hours on the couch, ${(D.mins/1440).toFixed(1)} full days.<br>That is ${eq}.</div>`});
  if(D.gs.length){const top=D.gs[0],mx=top[1];sl.push({c:P[1],rain:EG9[top[0]]||'\u{1F3AC}',h:`<div class="wk">Your genre</div><div class="wm" style="font-size:clamp(44px,9vw,100px)">${EG9[top[0]]||''} ${esc(top[0])}</div><div class="wgb">${D.gs.slice(0,5).map((g,i)=>`<div class="wgr"><span>${esc(g[0])}</span><div><i style="width:${g[1]*100/mx}%;animation-delay:${i*160}ms"></i></div><b>${g[1]}</b></div>`).join('')}</div>`})}
  const dsx=D.ds.filter(d=>d[0]>0);
  if(dsx.length){const t=dsx[0][0],all=[...dsx].sort((a,b)=>a[0]-b[0]),mx=dsx[0][1];sl.push({c:P[2],h:`<div class="wk">Your decade</div><div class="wb" style="font-size:clamp(70px,16vw,190px)">${t}s</div><div class="wm" style="font-size:clamp(18px,2.6vw,28px);font-weight:500">${esc(WVIBE[t]||'')}</div><div class="wbarsx">${all.map((d,i)=>`<i style="height:${Math.max(6,d[1]*100/mx)}%;animation-delay:${i*90}ms;${d[0]===t?'':'opacity:.45'}"></i>`).join('')}</div><div class="ws">${all[0][0]}s &rarr; ${all[all.length-1][0]}s</div>`})}
  if(D.old&&D.neu&&D.neu.year-D.old.year>=10){const span=D.neu.year-D.old.year;sl.push({c:P[5],h:`<div class="wk">Time travel</div><div class="wb" style="font-size:clamp(60px,13vw,150px)" data-cu="${span}">0</div><div class="wm">years between your oldest and newest watch</div><div class="wtl"><div><div class="ws">Oldest</div><b>${esc(D.old.title)}</b><span>${D.old.year}</span></div><i></i><div><div class="ws">Newest</div><b>${esc(D.neu.title)}</b><span>${D.neu.year}</span></div></div>`})}
  if(D.ac.length||D.dr.length){const who=(a,t)=>a.length?`<div class="wpp"><div class="wph" data-wp="${esc(a[0][0])}">${esc(a[0][0].split(' ').map(x=>x[0]).slice(0,2).join(''))}</div><div class="wm" style="font-size:clamp(20px,3vw,32px)">${esc(a[0][0])}</div><div class="ws">${t}, ${a[0][1]} films</div></div>`:'';
    sl.push({c:P[3],people:1,h:`<div class="wk">Who you kept coming back to</div><div class="wpr">${who(D.ac,'Your leading star')}${who(D.dr,'Your director')}</div>`})}
  if(y!=='all'){
    const jan1=new Date(+y,0,1),off=(jan1.getDay()+6)%7,days=Math.round((new Date(+y,11,31)-jan1)/864e5)+1,weeks=Math.ceil((days+off)/7);let cols='';
    for(let w=0;w<weeks;w++){cols+='<div class="whcol">';for(let r=0;r<7;r++){const i=w*7+r-off;if(i<0||i>=days){cols+='<i class="e"></i>';continue}const dt=new Date(+y,0,1+i),ds=y+'-'+String(dt.getMonth()+1).padStart(2,'0')+'-'+String(dt.getDate()).padStart(2,'0'),c=D.by[ds]||0;cols+=`<i class="l${Math.min(4,c)}" style="animation-delay:${w*16}ms"></i>`}cols+='</div>'}
    sl.push({c:P[4],h:`<div class="wk">Your year, day by day</div><div class="whm">${cols}</div><div class="wm">${Object.keys(D.by).length} different days</div><div class="ws">You are a <b>${['Monday','Tuesday','Wednesday','Thursday','Friday','Saturday','Sunday'][D.bw]}</b> person: ${D.wd[D.bw]} films landed on that day.</div>`});
  }
  if(D.seasons.length>=2)sl.push({c:P[2],h:`<div class="wk">Your seasons</div><div class="wseas">${D.seasons.map((x,i)=>`<div style="animation-delay:${i*140}ms"><span>${x.em}</span><b>${x.nm}</b><i>${x.n} films</i><small>${esc(x.g)}</small></div>`).join('')}</div>`});
  sl.push({c:P[5],h:`<div class="wk">${y==='all'?'Your busiest month':'Your busiest month'}</div><div class="wm" style="font-size:clamp(44px,9vw,100px)">${mn[D.bm]}</div><div class="ws">${D.mo[D.bm]} films${D.dayc[0]&&D.dayc[0][1]>1?` &bull; biggest day: ${esc(D.dayc[0][0])} with ${D.dayc[0][1]} films`:''}</div><div class="wbarsx">${D.mo.map((c,i)=>`<i style="height:${Math.max(4,c*100/Math.max(1,...D.mo))}%;animation-delay:${i*60}ms;${i===D.bm?'':'opacity:.45'}"></i>`).join('')}</div>`});
  sl.push({c:P[0],h:`<div class="wk">Longest streak</div><div class="wflame">\u{1F525}</div><div class="wb" data-cu="${D.st.best}">0</div><div class="wm">day${D.st.best===1?'':'s'} in a row</div>`});
  if(D.n>=2&&D.A[0].m.id!==D.A[D.A.length-1].m.id){const a=D.A[0],z=D.A[D.A.length-1];sl.push({c:P[2],bd:a.m,h:`<div class="wk">Bookends</div><div class="wpr"><div class="wpp">${img(a.m)?`<div class="wps">${img(a.m)}</div>`:''}<div class="ws">${y==='all'?'It began with':'The year began with'}</div><div class="wm" style="font-size:clamp(18px,2.6vw,28px)">${esc(a.m.title)}</div><div class="ws">${esc(a.d)}</div></div><div class="wpp">${img(z.m)?`<div class="wps">${img(z.m)}</div>`:''}<div class="ws">${y==='all'?'Most recently':'and ended with'}</div><div class="wm" style="font-size:clamp(18px,2.6vw,28px)">${esc(z.m.title)}</div><div class="ws">${esc(z.d)}</div></div></div>`})}
  if(D.longest&&D.shortest&&D.longest.id!==D.shortest.id)sl.push({c:P[4],bd:D.longest,h:`<div class="wk">The extremes</div><div class="wext"><div><div class="ws">Longest sit</div><b data-cu="${D.longest.runtime}">0</b><span>minutes</span><div class="wm" style="font-size:clamp(16px,2.2vw,24px)">${esc(D.longest.title)}</div></div><div><div class="ws">Quickest watch</div><b data-cu="${D.shortest.runtime}">0</b><span>minutes</span><div class="wm" style="font-size:clamp(16px,2.2vw,24px)">${esc(D.shortest.title)}</div></div></div>${D.over3?`<div class="ws">You sat through ${D.over3} film${D.over3===1?'':'s'} of 3 hours or more.</div>`:''}`});
  if(D.best)sl.push({c:P[3],bd:D.best,cin:'reveal',dur:8200,tease:y==='all'?'Your all-time favourite is\u2026':'Your favourite film of '+y+' is\u2026',h:`<div class="wk">Your favourite</div><div class="wglow">${D.best.poster?`<img src="/img/p/${D.best.id}?v=${D.best.v}">`:''}</div><div class="wm" style="margin-top:20px">${esc(D.best.title)}</div><div class="ws">${D.best.my_rating?hst(D.best.my_rating)+' &bull; ':''}${D.best.year||''}${D.best.tagline?'<br><i>'+esc(D.best.tagline)+'</i>':''}</div>`});
  if(D.top5.length>=3){const ord=[3,1,0,2,4].filter(k=>D.top5[k]);sl.push({c:P[5],bd:D.top5[0],h:`<div class="wk">Your top ${D.top5.length}</div><div class="wpod">${ord.map(k=>`<div class="r${k+1}" style="animation-delay:${(4-k)*140}ms"><img src="/img/p/${D.top5[k].id}?v=${D.top5[k].v}"><b>${k+1}</b><small>${esc(D.top5[k].title)}</small></div>`).join('')}</div>`})}
  if(D.loved&&D.loved.df>=1.5)sl.push({c:P[1],bd:D.loved.m,h:`<div class="wk">Your hot take</div><div class="wm" style="font-size:clamp(26px,4.4vw,48px)">You loved <u>${esc(D.loved.m.title)}</u> far more than the world did</div><div class="wcmp"><div><b>${hst(D.loved.m.my_rating)}</b><span>you</span></div><div><b>${(D.loved.m.rating/2).toFixed(1)} / 5</b><span>TMDB viewers</span></div></div>${D.cold&&D.cold.df<=-1.5&&D.cold.m.id!==D.loved.m.id?`<div class="ws">And you were harder on <b>${esc(D.cold.m.title)}</b> than most (${hst(D.cold.m.my_rating)} vs ${(D.cold.m.rating/2).toFixed(1)}).</div>`:''}`});
  if(D.rwc)sl.push({c:P[4],bd:S.movies.concat(PS()).find(m=>m.id===D.rwc[0]),h:`<div class="wk">Your comfort film</div><div class="wm" style="font-size:clamp(34px,6vw,70px)">${esc((S.movies.concat(PS()).find(m=>m.id===D.rwc[0])||{}).title||'')}</div><div class="ws">You came back to it ${D.rwc[1]} times. Some films are home.</div>`});
  if(D.avgMy>0){const mx=Math.max(1,...D.hist),lab=D.avgMy-D.avgTm>.4?'a generous critic':D.avgMy-D.avgTm<-.4?'a tough critic':'a fair critic';sl.push({c:P[1],h:`<div class="wk">Your taste in stars</div><div class="wb" style="font-size:clamp(60px,12vw,140px)">${D.avgMy.toFixed(1)}</div><div class="wm">average rating, ${lab}</div><div class="wcrit">${D.hist.map((c,i)=>`<div><i style="height:${Math.max(4,c*100/mx)}%;animation-delay:${i*90}ms"></i><span>${i+1}\u2605</span></div>`).join('')}</div>${D.avgTm?`<div class="ws">The world averaged ${D.avgTm.toFixed(1)} on the same films.</div>`:''}`})}
  const dn=[['Old soul',D.dna.old,'before 1980'],['Epic taste',D.dna.epic,'over 2.5 hours'],['Short and sweet',D.dna.short,'under 95 minutes'],['Rewatcher',D.dna.rew,'films seen again'],['Weekend warrior',D.dna.wk,'on Saturday or Sunday']];
  sl.push({c:P[5],h:`<div class="wk">Your film DNA</div><div class="wgb" style="margin-top:0">${dn.map((d,i)=>`<div class="wgr"><span>${d[0]}<small>${d[2]}</small></span><div><i style="width:${Math.round(d[1]*100)}%;animation-delay:${i*160}ms"></i></div><b>${Math.round(d[1]*100)}%</b></div>`).join('')}</div>`});
  sl.push({c:P[3],h:`<div class="wk">You are</div><div class="wflame" style="font-size:clamp(60px,12vw,130px)">${D.pe[2]}</div><div class="wm" style="font-size:clamp(34px,7vw,76px)">${esc(D.pe[0])}</div><div class="ws">${esc(D.pe[1])}</div>`});
  sl.push({c:P[6],wall:'hero',h:`<div class="wk">${esc(lab)} in film</div><div class="wposters">${WR.sum.posters.slice(0,6).map((m,i)=>`<img src="/img/p/${m.id}?v=${m.v}" style="animation-delay:${i*90}ms">`).join('')}</div><div class="wm" style="font-size:clamp(22px,3vw,34px)">${D.n} films &bull; ${D.hrs} hours &bull; ${esc(D.gs[0]?D.gs[0][0]:'')}</div><div class="ws">${esc(D.pe[0])} ${D.pe[2]}</div><div class="wnext"></div><div><span class="wbtn" data-x="wsave">Save as image</span><span class="wbtn" data-x="wcopy">Copy summary</span><span class="wbtn" data-x="wclose" style="background:#ffffff33;color:#fff">Close</span></div>`});
  try{wrapMore(sl,D,P)}catch(e){console.error('wrapMore',e)}
  return sl;
}
/* ---------- Wrapped extras: new slides (games, taste shift, faces, countries, months, marathon, milestones, gems, versus, goal, twin) ---------- */
const WTWINS=[
 ['Wong Kar-wai',{Drama:5,Romance:5},1998,100,'Neon, longing and rain-soaked streets.'],
 ['Quentin Tarantino',{Crime:5,Thriller:4,Action:3,Western:2},2002,140,'Sharp talk, sharper edges.'],
 ['Christopher Nolan',{'Science Fiction':4,Thriller:4,Action:3,Mystery:3,Drama:2},2012,145,'Big ideas, bigger puzzles.'],
 ['Greta Gerwig',{Comedy:4,Drama:5,Romance:3},2019,118,'Warm, funny and quietly sharp.'],
 ['Hayao Miyazaki',{Animation:5,Fantasy:5,Adventure:4,Family:4},2001,110,'Hand-drawn wonder.'],
 ['Alfred Hitchcock',{Thriller:5,Mystery:5,Crime:3,Romance:2},1958,112,'Suspense, perfectly timed.'],
 ['Stanley Kubrick',{Drama:3,'Science Fiction':3,War:3,Horror:2,Crime:2},1972,140,'Cold, precise and unforgettable.'],
 ['Martin Scorsese',{Crime:5,Drama:5,Thriller:2},1990,150,'Charm and menace in the same frame.'],
 ['Ari Aster',{Horror:5,Drama:4,Mystery:3},2021,140,'Dread that takes its time.'],
 ['Jordan Peele',{Horror:5,Thriller:4,Mystery:3,'Science Fiction':2},2020,110,'Scares with something to say.'],
 ['Bong Joon-ho',{Thriller:4,Drama:4,Comedy:3,Crime:3,'Science Fiction':2},2015,125,'Genre games with a conscience.'],
 ['Park Chan-wook',{Crime:4,Thriller:5,Drama:4,Mystery:3,Romance:2},2008,130,'Beautiful, twisted and precise.'],
 ['Denis Villeneuve',{'Science Fiction':5,Drama:3,Mystery:3,Thriller:3},2018,145,'Vast, quiet and spellbinding.'],
 ['David Fincher',{Thriller:5,Crime:5,Mystery:4,Drama:3},2007,150,'Every frame is a clue.'],
 ['Wes Anderson',{Comedy:5,Drama:3,Adventure:3},2012,100,'Symmetry, pastel and deadpan.'],
 ['Edgar Wright',{Comedy:5,Action:4,Crime:3,'Science Fiction':2},2010,110,'Rhythm, jokes and a perfect cut.'],
 ['Steven Spielberg',{Adventure:5,Drama:4,'Science Fiction':3,History:3,War:3},1995,135,'Wonder for everyone.'],
 ['Francis Ford Coppola',{Crime:4,Drama:5,War:3},1976,160,'Epic, operatic and personal.'],
 ['Akira Kurosawa',{Drama:5,Action:3,Adventure:3,History:3},1960,150,'Cinema on a grand scale.'],
 ['Ingmar Bergman',{Drama:5,Romance:2},1965,100,'Faces, silence and big questions.'],
 ['Guillermo del Toro',{Fantasy:5,Horror:4,Drama:3,'Science Fiction':3},2008,120,'Monsters with a heart.'],
 ['George Miller',{Action:5,Adventure:4,'Science Fiction':4},2005,120,'Pure kinetic momentum.'],
 ['Sofia Coppola',{Drama:5,Romance:3,Comedy:2},2008,105,'Dreamy, lonely and stylish.'],
 ['Richard Linklater',{Drama:4,Comedy:4,Romance:4},2005,110,'Conversations that feel like life.'],
 ['Joel and Ethan Coen',{Crime:5,Comedy:4,Drama:3,Thriller:3},2003,110,'Dark jokes and bad luck.'],
 ['Paul Thomas Anderson',{Drama:5,Comedy:2,Romance:2},2005,150,'Big characters, bigger feelings.'],
 ['Pedro Almodovar',{Drama:5,Comedy:3,Romance:3,Crime:2},2003,112,'Colour, passion and melodrama.'],
 ['Yorgos Lanthimos',{Drama:4,Comedy:4,Thriller:3,'Science Fiction':2},2018,115,'Strange, cruel and very funny.'],
 ['Ridley Scott',{'Science Fiction':4,Action:3,Drama:3,History:3,Thriller:3},2000,150,'Worlds built to last.'],
 ['John Carpenter',{Horror:5,'Science Fiction':4,Action:3,Thriller:3},1982,100,'Lean, mean and atmospheric.'],
 ['James Cameron',{Action:5,'Science Fiction':5,Adventure:4},1998,150,'Spectacle with a pulse.'],
 ['Kathryn Bigelow',{Action:4,Thriller:5,War:4,Crime:2},2009,130,'Tension you can feel in your hands.'],
 ['Hirokazu Kore-eda',{Drama:5,Family:3},2017,120,'Small moments, huge feeling.'],
 ['Ang Lee',{Drama:5,Romance:3,Adventure:2},2003,130,'Restraint and heartbreak.'],
 ['Sam Raimi',{Horror:5,Fantasy:3,Action:3},1995,100,'Wild, playful chaos.']
];
function wrapTwin(D){
  const gv={};D.films.forEach(m=>(m.genres||[]).forEach(g=>{gv[g]=(gv[g]||0)+1}));
  const un=Math.sqrt(Object.values(gv).reduce((a,v)=>a+v*v,0));if(!un)return null;
  const yrs=D.films.filter(m=>m.year).map(m=>m.year),rts=D.films.filter(m=>m.runtime).map(m=>m.runtime);
  const ay=yrs.length?yrs.reduce((a,b)=>a+b,0)/yrs.length:null,ar=rts.length?rts.reduce((a,b)=>a+b,0)/rts.length:null;
  return WTWINS.map(([name,vec,ey,er,note])=>{
    const dn=Math.sqrt(Object.values(vec).reduce((a,v)=>a+v*v,0));let dot=0;for(const g in vec)dot+=(gv[g]||0)*vec[g];
    const cos=dot/(un*dn),era=ay==null?.5:1-Math.min(1,Math.abs(ay-ey)/50),rt=ar==null?.5:1-Math.min(1,Math.abs(ar-er)/50);
    const topU=Object.entries(gv).sort((a,b)=>b[1]-a[1]).slice(0,3).map(x=>x[0]);
    const shared=Object.keys(vec).filter(g=>vec[g]>=3&&topU.includes(g)).slice(0,2);
    return {name,note,shared,score:Math.min(97,Math.round((.72*cos+.18*era+.1*rt)*100))};
  }).sort((a,b)=>b.score-a.score);
}
/* ---------- shared: the year as one stripe per day, coloured by the main genre of the day ---------- */
const GCOL={Horror:'#e5252a',Romance:'#ff5c9d',Comedy:'#ffd23f',Drama:'#8b5cf6',Action:'#ff8a1f',Thriller:'#14b8a6','Science Fiction':'#38bdf8',Fantasy:'#c084fc',Animation:'#4ade80',Crime:'#b45309',Mystery:'#3b82f6',Adventure:'#22c55e',Documentary:'#94a3b8',Family:'#fb7185',War:'#6b7280',History:'#ca8a04',Music:'#f472b6',Western:'#d97706','TV Movie':'#a3a3a3'};
const gcol=g=>GCOL[g]||`hsl(${hue(g||'x')} 62% 55%)`;
function dayStrip(y){
  const sr=window.__dsrc;window.__dsrc=undefined;let all;try{all=diaryAll()}finally{window.__dsrc=sr}
  const E=all.filter(e=>e.d.startsWith(y)),byD={};E.forEach(e=>(byD[e.d]=byD[e.d]||[]).push(e.m));
  const leap=(+y%4===0&&+y%100!==0)||+y%400===0,n=leap?366:365,cells=[],gc={};
  for(let i=0;i<n;i++){
    const dt=new Date(+y,0,1+i),d=y+'-'+String(dt.getMonth()+1).padStart(2,'0')+'-'+String(dt.getDate()).padStart(2,'0'),ms=byD[d]||[];let g=null;
    if(ms.length){const c={};ms.forEach(m=>{const k=(m.genres||[])[0];if(k)c[k]=(c[k]||0)+1});const t=Object.entries(c).sort((a,b)=>b[1]-a[1])[0];g=t?t[0]:null;if(g)gc[g]=(gc[g]||0)+1}
    cells.push({d,i,ms,g,col:ms.length?(g?gcol(g):'#8892a6'):null,month:dt.getMonth()});
  }
  return {cells,legend:Object.entries(gc).sort((a,b)=>b[1]-a[1]),days:n,E,byD,y};
}
window.dayStrip=dayStrip;window.gcol=gcol;
function wrapMore(sl,D,P){
  const y=D.y,F=D.F,A=D.A,mn=MFULL.map(t=>t.charAt(0)+t.slice(1).toLowerCase()),cur=String(new Date().getFullYear());
  const DAYN=['Sunday','Monday','Tuesday','Wednesday','Thursday','Friday','Saturday'];
  const fmtDay=d=>{const t=new Date(d+'T12:00:00');return DAYN[t.getDay()]+', '+t.getDate()+' '+mn[t.getMonth()]+(y==='all'?' '+t.getFullYear():'')};
  const hm=v=>{v=Math.round(v||0);return Math.floor(v/60)+'h '+(v%60)+'m'};
  const pic0=m=>m.poster?`<img src="/img/p/${m.id}?v=${m.v}" alt="">`:`<div class="wfb" style="--h:${hue(m.title)}">${esc(m.title)}</div>`;
  const pic=m=>pic0(mk(m));
  const find=k=>sl.findIndex(x=>x.h&&x.h.indexOf('<div class="wk">'+k+'</div>')>-1);
  const after=(k,s)=>{const i=find(k);sl.splice(i<0?Math.max(1,sl.length-2):i+1,0,s)};
  const before=(k,s)=>{const i=find(k);sl.splice(i<0?Math.max(1,sl.length-2):i,0,s)};
  const cnt=a=>{const c={};a.forEach(k=>{if(k)c[k]=(c[k]||0)+1});return Object.entries(c).sort((a,b)=>b[1]-a[1])};
  const shuf=a=>{a=[...a];for(let k=a.length-1;k>0;k--){const j=Math.floor(Math.random()*(k+1));[a[k],a[j]]=[a[j],a[k]]}return a};
  const emo=g=>(typeof EG9!=='undefined'&&EG9[g])||'';
  const secret=D.best?D.best.id:null,mk=m=>m&&m.id===secret?Object.assign({},m,{poster:false,title:'?'}):m,tt=m=>m&&m.id===secret?'a mystery film':(m?m.title:'');

  /* --- prediction games: pick before the reveal --- */
  if(D.gs.length>=3){
    const others=[...new Set(S.movies.flatMap(m=>m.genres||[]))].filter(g=>g!==D.gs[0][0]);
    if(others.length>=3){
      const opts=shuf([D.gs[0][0],...shuf(others).slice(0,3)]);
      before('Your genre',{c:P[1],hold:1,dur:6000,h:`<div class="wk">Guess time</div><div class="wm" style="font-size:clamp(28px,5vw,56px)">Which genre ruled ${y==='all'?'your watching':'your '+esc(y)}?</div><div class="wguess">${opts.map(g=>`<button data-wg="genre" data-v="${esc(g)}">${emo(g)} ${esc(g)}</button>`).join('')}</div><div class="ws">Lock in a guess, then see the answer.</div>`});
    }
  }
  const gpool=D.films.filter(m=>m.poster&&D.best&&m.id!==D.best.id);
  if(D.best&&D.best.poster&&gpool.length>=3){
    const opts=shuf([D.best,...shuf(gpool).slice(0,3)]);
    before('Your favourite',{c:P[3],hold:1,dur:6000,h:`<div class="wk">One more guess</div><div class="wm" style="font-size:clamp(26px,4.6vw,52px)">Which film did you rate highest?</div><div class="wguess wgp">${opts.map(m=>`<button data-wg="film" data-v="${esc(m.id)}" data-t="${esc(m.title)}">${pic(m)}<small>${esc(m.title)}</small></button>`).join('')}</div>`});
    const fi=find('Your favourite');if(fi>-1){sl[fi].gk='film';sl[fi].ans=D.best.id;sl[fi].ansT=D.best.title}
  }

  /* --- taste shift: first half versus second half --- */
  if(D.n>=8&&A.length>=8){
    const mid=Math.floor(A.length/2),H1=A.slice(0,mid),H2=A.slice(mid);
    const g1=cnt(H1.flatMap(e=>e.m.genres||[])),g2=cnt(H2.flatMap(e=>e.m.genres||[]));
    if(g1.length&&g2.length){
      const m1=Object.fromEntries(g1),m2=Object.fromEntries(g2);
      const climb=[...new Set([...Object.keys(m1),...Object.keys(m2)])].map(g=>[g,(m2[g]||0)-(m1[g]||0)]).sort((a,b)=>b[1]-a[1])[0];
      const mo=d=>mn[+d.slice(5,7)-1].slice(0,3)+(y==='all'?' '+d.slice(0,4):''),lbl=a=>mo(a[0].d)+' to '+mo(a[a.length-1].d);
      const col=(t,l,g)=>`<div class="wsh"><span>${t}</span><small>${esc(l)}</small>${g.slice(0,3).map((x,i)=>`<b style="animation-delay:${.35+i*.16}s">${emo(x[0])} ${esc(x[0])}<i>${x[1]}</i></b>`).join('')}</div>`;
      const same=g1[0][0]===g2[0][0];
      after(find('Time travel')>-1?'Time travel':'Your decade',{c:P[2],h:`<div class="wk">Taste shift</div><div class="wm" style="font-size:clamp(24px,4vw,46px)">${same?`Your taste held steady: <u>${esc(g1[0][0])}</u> all the way`:`You started in <u>${esc(g1[0][0])}</u> and ended in <u>${esc(g2[0][0])}</u>`}</div><div class="wshift">${col('Before',lbl(H1),g1)}<div class="wsa">&rarr;</div>${col('After',lbl(H2),g2)}</div><div class="ws">${climb&&climb[1]>=2?`Biggest climber: ${emo(climb[0])} ${esc(climb[0])} (+${climb[1]})`:'Your mix stayed balanced.'}</div>`});
    }
  }

  /* --- countries and languages (needs the country data TMDB gives each film) --- */
  const cc=cnt(D.films.flatMap(m=>m.countries||[])),lc=cnt(D.films.map(m=>m.lang).filter(Boolean));
  if(cc.length>=2){
    let rn=null,ln=null;try{rn=new Intl.DisplayNames(['en'],{type:'region'});ln=new Intl.DisplayNames(['en'],{type:'language'})}catch(e){}
    const nm=c=>{try{return rn?rn.of(c):c}catch(e){return c}},lnm=c=>{try{return ln?ln.of(c):c}catch(e){return c}};
    const n=cc.length,mx=cc[0][1],lmx=lc.length?lc[0][1]:1,shown=cc.slice(0,28),rest=n-shown.length;
    const base=n<=6?66:n<=10?56:n<=16?46:n<=22?40:34,span=n<=10?34:n<=16?24:16;
    const known=D.films.filter(m=>(m.countries||[]).length).length;
    const bub=shown.map((c,i)=>`<div class="wcb" style="--s:${base+Math.round(c[1]/mx*span)}px;animation-delay:${Math.min(.3+i*.06,1.3).toFixed(2)}s"><span class="wfl"><img src="https://flagcdn.com/w80/${esc(c[0].toLowerCase())}.png" alt="${esc(c[0])}" width="64" height="64" onerror="this.replaceWith(document.createTextNode('${esc(c[0])}'))"></span><b>${esc(nm(c[0]))}</b><small>${c[1]}</small></div>`).join('')+(rest>0?`<div class="wcb more"><span class="wfl">+${rest}</span><b>more</b></div>`:'');
    after('Who you kept coming back to',{c:P[3],h:`<div class="wk">Around the world</div><div class="wb" style="font-size:clamp(54px,10vw,120px)" data-cu="${n}">0</div><div class="wm" style="font-size:clamp(18px,2.8vw,30px)">countries on your screen${lc.length>1?', in '+lc.length+' languages':''}</div><div class="wcbs${n>16?' dense':''}">${bub}</div>${lc.length>1?`<div class="wgb" style="margin-top:6px">${lc.slice(0,3).map((l,i)=>`<div class="wgr"><span>${esc(lnm(l[0]))}</span><div><i style="width:${l[1]*100/lmx}%;animation-delay:${.6+i*.16}s"></i></div><b>${l[1]}</b></div>`).join('')}</div>`:''}${known<D.films.length?`<div class="wsm">Based on ${known} of ${D.films.length} films. The others have no country data yet.</div>`:''}`});
  }

  /* --- faces of your year --- */
  if(D.ac.length>=3||D.dr.length>=2){
    const face=(n,c,k)=>`<div class="wfc ${k}"><div class="wph" data-wp="${esc(n)}">${esc(n.split(' ').map(x=>x[0]).slice(0,2).join(''))}</div><b>${esc(n)}</b><small>${c} film${c===1?'':'s'}</small></div>`;
    after('Who you kept coming back to',{c:P[3],people:1,h:`<div class="wk">Faces of ${y==='all'?'your watching':'your year'}</div><div class="wfaces">${D.ac.slice(0,5).map(a=>face(a[0],a[1],'a')).join('')}</div>${D.dr.length?`<div class="ws">Directors you kept returning to</div><div class="wfaces wdr">${D.dr.slice(0,3).map(a=>face(a[0],a[1],'d')).join('')}</div>`:''}`});
  }

  /* --- your year in months --- */
  if(y!=='all'){
    const byM=Array.from({length:12},()=>[]);F.forEach(e=>byM[+e.d.slice(5,7)-1].push(e.m));
    if(byM.filter(a=>a.length).length>=4){
      let hid=false;
      const cards=byM.map((l,i)=>{
        if(!l.length)return `<div class="wmc e" style="animation-delay:${i*130}ms"><span>${mn[i].slice(0,3)}</span><i>quiet</i></div>`;
        const pool=l.filter(m=>m.id!==secret),g=(cnt(l.flatMap(m=>m.genres||[]))[0]||[''])[0];
        if(!pool.length){hid=true;return `<div class="wmc sec" style="animation-delay:${i*130}ms"><div class="wmp"><div class="wfb" style="--h:260">?</div></div><span>${mn[i].slice(0,3)}</span><b>${l.length}</b><small>secret</small></div>`}
        if(pool.length<l.length)hid=true;
        const top=[...pool].sort((a,b)=>(b.my_rating||0)-(a.my_rating||0)||(b.rating||0)-(a.rating||0))[0];
        return `<div class="wmc" style="animation-delay:${i*130}ms"><div class="wmp">${pic(top)}</div><span>${mn[i].slice(0,3)}</span><b>${l.length}</b><small>${esc(g)}</small></div>`}).join('');
      after(find('Your seasons')>-1?'Your seasons':'Your year, day by day',{c:P[5],dur:7000,h:`<div class="wk">Your year in months</div><div class="wmgrid">${cards}</div><div class="ws">One standout film from every month.${hid?' Your number one is still a secret.':''}</div>`});
    }
  }

  /* --- your year in colour: one stripe per day --- */
  if(y!=='all'){
    const ST=dayStrip(y),dayN=ST.cells.filter(c=>c.ms.length).length;
    if(dayN>=6&&ST.legend.length){
      const top=ST.legend[0][0],mdays=Array.from({length:12},(_,i)=>new Date(+y,i+1,0).getDate());
      after(find('Your year in months')>-1?'Your year in months':(find('Your seasons')>-1?'Your seasons':'Your year, day by day'),{c:P[2],strip:1,sy:y,dur:7500,h:`<div class="wk">Your year in colour</div><div class="wm" style="font-size:clamp(22px,3.6vw,40px)">${esc(y)} was mostly <u style="text-decoration-color:${gcol(top)}">${esc(top)}</u></div><div class="wstripw"><div class="wsbox"><div class="wsglow">${ST.cells.map(c=>`<i style="background:${c.col||'transparent'}"></i>`).join('')}</div><div class="wstrip">${ST.cells.map(c=>`<i style="--i:${c.i};background:${c.col||'#ffffff14'}"></i>`).join('')}</div></div><div class="wsmo">${mdays.map((d,i)=>`<span style="flex:${d}">${mn[i].slice(0,3)}</span>`).join('')}</div></div><div class="wleg">${ST.legend.slice(0,6).map(l=>`<span><i style="background:${gcol(l[0])}"></i>${esc(l[0])} <small>${l[1]}</small></span>`).join('')}</div><div class="ws">One stripe for every day, coloured by what you watched.</div>`});
    }
  }

  /* --- your ratings: how you scored what you watched --- */
  {
    const rm={};D.films.forEach(m=>{if(m.my_rating>0)rm[m.my_rating]=(rm[m.my_rating]||0)+1});
    const keys=[.5,1,1.5,2,2.5,3,3.5,4,4.5,5],cs=keys.map(k=>rm[k]||0),tot=cs.reduce((a,b)=>a+b,0),mxr=Math.max(1,...cs);
    if(tot>=5){
      const five=rm[5]||0,mode=keys[cs.indexOf(mxr)];
      const bars=keys.map((k,i)=>`<div class="whb" style="--h:${Math.round(cs[i]/mxr*100)}%;animation-delay:${.3+i*.07}s"><b>${cs[i]||''}</b><i></i><span>${Number.isInteger(k)?k:k.toFixed(1)}</span></div>`).join('');
      after(find('Your comfort film')>-1?'Your comfort film':(find('Your hot take')>-1?'Your hot take':'Your favourite'),{c:P[4],h:`<div class="wk">Your ratings</div><div class="wm" style="font-size:clamp(24px,4vw,46px)">${five?`<u>${five}</u> five-star film${five===1?'':'s'}`:`Your most common score was <u>${Number.isInteger(mode)?mode:mode.toFixed(1)}</u>`}</div><div class="whist">${bars}</div><div class="ws">${tot} films rated, averaging ${D.avgMy?D.avgMy.toFixed(1):'-'} stars. Most common score: ${Number.isInteger(mode)?mode:mode.toFixed(1)}.</div>`});
    }
  }

  /* --- marathon day --- */
  const md=D.dayc[0];
  if(md&&md[1]>=2){
    const fs=[...new Map(F.filter(e=>e.d===md[0]).map(e=>[e.m.id,e.m])).values()],tot=fs.reduce((a,m)=>a+(m.runtime||0),0),shown=fs.slice(0,6);
    after('Your busiest month',{c:P[0],bd:fs[0],h:`<div class="wk">Marathon day</div><div class="wm" style="font-size:clamp(20px,3.2vw,36px)">${esc(fmtDay(md[0]))}</div><div class="wb" style="font-size:clamp(64px,13vw,150px)" data-cu="${md[1]}">0</div><div class="wm" style="font-size:clamp(20px,3vw,32px)">films in one day</div><div class="wmar">${shown.map((m,i)=>`<div style="animation-delay:${.4+i*.14}s;--r:${((i-(shown.length-1)/2)*5).toFixed(1)}deg">${pic(m)}</div>`).join('')}</div><div class="ws">${tot?hm(tot)+' of cinema. ':''}${md[1]>=4?'That is a festival.':'A proper marathon.'}</div>`});
  }

  /* --- milestones + the longest streak --- */
  {
    const MS=[10,25,50,100,150,200,300,500,750,1000].filter(k=>k<=A.length).slice(-3);
    const days=[...new Set(A.map(e=>e.d))].sort(),T=d=>Date.parse(d+'T12:00:00');let bs=0,bl=0,s0=0;
    for(let i=0;i<days.length;i++){if(!(i>0&&Math.round((T(days[i])-T(days[i-1]))/864e5)===1))s0=i;const L=i-s0+1;if(L>bl){bl=L;bs=s0}}
    const ev=d=>(A.find(e=>e.d===d)||{}).m;
    const sa=bl>=3&&ev(days[bs])&&ev(days[bs+bl-1])?{from:days[bs],to:days[bs+bl-1],n:bl}:null;
    if(MS.length||sa){
      const rows=MS.map((k,i)=>{const e=A[k-1];return `<div class="wms" style="animation-delay:${.3+i*.18}s"><b>#${k}</b><div class="wmsp">${pic(e.m)}</div><div><span>${esc(tt(e.m))}</span><small>${esc(fmtDay(e.d))}</small></div></div>`}).join('');
      const stk=sa?`<div class="wst2"><span>\u{1F525} ${sa.n} days in a row</span><small>It began with ${esc(tt(ev(sa.from)))} and ended with ${esc(tt(ev(sa.to)))}</small></div>`:'';
      after('Longest streak',{c:P[2],h:`<div class="wk">Milestones</div><div class="wmsl">${rows}</div>${stk}`});
    }
  }

  /* --- goal, versus last year, hidden gem (inserted in reverse so they read gem, versus, goal) --- */
  const goal=(S.st&&S.st.goal)||{};
  if(goal.year&&y===cur){
    const f=D.n/goal.year,doy=Math.max(1,Math.floor((new Date()-new Date(+y,0,0))/864e5)),pace=Math.round(D.n/doy*365),C=+(2*Math.PI*70).toFixed(1);
    after('The extremes',{c:P[1],h:`<div class="wk">Your goal</div><div class="wring"><svg viewBox="0 0 160 160"><defs><linearGradient id="wrg" x1="0" y1="0" x2="1" y2="1"><stop offset="0" stop-color="#ff8000"/><stop offset=".55" stop-color="#00e054"/><stop offset="1" stop-color="#40bcf4"/></linearGradient></defs><circle cx="80" cy="80" r="70" fill="none" stroke="#ffffff26" stroke-width="12"/><circle class="wrf" cx="80" cy="80" r="70" fill="none" stroke="url(#wrg)" stroke-width="12" stroke-linecap="round" stroke-dasharray="${C}" style="--len:${C};--off:${(C*(1-Math.min(1,f))).toFixed(1)}" transform="rotate(-90 80 80)"/></svg><div><b data-cu="${Math.round(f*100)}">0</b><small>%</small></div></div><div class="wm" style="font-size:clamp(22px,3.4vw,38px)">${D.n>=goal.year?`You set out to watch ${goal.year}. You watched ${D.n}.`:`${D.n} of your ${goal.year}-film goal`}</div><div class="ws">${D.n>=goal.year?'Goal smashed.':`At this pace you will finish on about ${pace}.`}</div>`});
  }
  if(y!=='all'){
    const PY=String(+y-1),pe=diaryAll().filter(e=>e.d.startsWith(PY));
    if(pe.length>=3){
      const pmins=pe.reduce((a,e)=>a+(e.m.runtime||0),0),pg=cnt(pe.flatMap(e=>e.m.genres||[]))[0],dn=D.n-pe.length,dh=D.hrs-Math.round(pmins/60);
      const pr=pe.filter(e=>e.m.my_rating>0),pa=pr.length?pr.reduce((a,e)=>a+e.m.my_rating,0)/pr.length:0;
      const row=(l,a,b,d)=>`<div class="wvs"><span>${l}</span><div><small>${PY}</small><b>${a}</b></div><i>&rarr;</i><div><small>${esc(y)}</small><b>${b}</b></div>${d===null?'':`<em class="${d>=0?'up':'dn'}">${d>=0?'+':''}${d}</em>`}</div>`;
      after('The extremes',{c:P[0],h:`<div class="wk">Versus ${esc(PY)}</div><div class="wm" style="font-size:clamp(24px,4vw,46px)">${dn>0?`<u>${dn}</u> more films than in ${esc(PY)}`:dn<0?`<u>${-dn}</u> fewer films than in ${esc(PY)}, but better ones?`:`Exactly as many films as in ${esc(PY)}`}</div><div class="wvsl">${row('Films',pe.length,D.n,dn)}${row('Hours',Math.round(pmins/60),D.hrs,dh)}${pg&&D.gs[0]?row('Top genre',esc(pg[0]),esc(D.gs[0][0]),null):''}${pa>0&&D.avgMy>0?row('Avg rating',pa.toFixed(1),D.avgMy.toFixed(1),+(D.avgMy-pa).toFixed(1)):''}</div>`});
    }
  }
  {
    const rated=D.films.filter(m=>m.id!==secret&&m.my_rating>=4&&m.popularity>0);
    const gem=[...rated].sort((a,b)=>a.popularity-b.popularity)[0];
    let gp=D.films.filter(m=>m.id!==secret&&m.my_rating>=3.5&&m.rating>0&&m.rating<=6.4).sort((a,b)=>a.rating-b.rating)[0];if(gp&&gem&&gp.id===gem.id)gp=null;
    if(gem||gp){
      const card=(k,m,t)=>`<div class="wtw"><div class="ws">${k}</div><div class="wtwp">${pic(m)}</div><div class="wm" style="font-size:clamp(18px,2.4vw,26px)">${esc(m.title)}</div><div class="ws">${t}</div></div>`;
      after('The extremes',{c:P[4],bd:gem||gp,h:`<div class="wk">Hidden gem &amp; guilty pleasure</div><div class="wtwo">${gem?card('Hidden gem',gem,'Hardly anyone has seen it. You rated it '+hst(gem.my_rating)):''}${gp?card('Guilty pleasure',gp,'TMDB says '+gp.rating.toFixed(1)+'/10. You said '+hst(gp.my_rating)):''}</div>`});
    }
  }

  /* --- film twin --- */
  const tw=wrapTwin(D);
  if(tw&&D.films.length>=4&&tw[0].score>=35){
    const t=tw[0],seen=(D.dr.find(x=>x[0].toLowerCase().indexOf(t.name.split(' ').slice(-1)[0].toLowerCase())>-1)||[])[1];
    after('You are',{c:P[3],h:`<div class="wk">Your film twin</div><div class="wm" style="font-size:clamp(34px,7vw,78px)">${esc(t.name)}</div><div class="wtmeter"><i style="width:${t.score}%"></i><b>${t.score}% match</b></div><div class="ws">${esc(t.note)} ${t.shared.length?'You both lean into '+esc(t.shared.join(' and '))+'.':'Closest match on era and pace.'}${seen?' You watched '+seen+' of their films this '+(y==='all'?'time':'year')+'.':''}</div><div class="wruns">Also close: ${esc(tw[1].name)} (${tw[1].score}%) &middot; ${esc(tw[2].name)} (${tw[2].score}%)</div><div class="wsm">Built from a hand-picked list of directors, so treat it as a fun guess.</div>`});
  }
}
{const st=document.createElement('style');st.textContent=`
@keyframes wpop11{from{opacity:0;transform:translateY(26px) scale(.78)}to{opacity:1;transform:none}}
#wrap .wfb{aspect-ratio:2/3;display:flex;align-items:center;justify-content:center;text-align:center;padding:8px;font-size:11px;font-weight:800;text-transform:uppercase;letter-spacing:.06em;border-radius:8px;background:linear-gradient(165deg,hsl(var(--h) 40% 26%),hsl(calc(var(--h) + 45) 45% 10%));color:#fff}
#wrap .wguess{display:grid;grid-template-columns:repeat(2,minmax(0,1fr));gap:12px;max-width:560px;margin:26px auto 14px;position:relative;z-index:9}
#wrap .wguess button{font:inherit;font-weight:700;font-size:clamp(15px,2vw,20px);padding:18px 14px;border-radius:16px;border:2px solid #ffffff55;background:#00000040;color:#fff;cursor:pointer;transition:transform .2s,background .2s,border-color .2s;backdrop-filter:blur(6px)}
#wrap .wguess button:hover{transform:translateY(-3px) scale(1.03);background:#ffffff26;border-color:#fff}
#wrap .wguess button.pick{background:#fff;color:#14181c;border-color:#fff;transform:scale(1.05)}#wrap .wguess.done button:not(.pick){opacity:.35;pointer-events:none}
#wrap .wguess.wgp{grid-template-columns:repeat(4,minmax(0,1fr));max-width:720px}
#wrap .wguess.wgp button{padding:8px;display:grid;gap:8px}#wrap .wguess.wgp img,#wrap .wguess.wgp .wfb{width:100%;aspect-ratio:2/3;object-fit:cover;border-radius:8px;display:block}
#wrap .wguess.wgp small{font-size:12px;font-weight:600;line-height:1.2}
#wrap .wgbadge{display:inline-block;margin-top:16px;padding:9px 20px;border-radius:99px;font-weight:800;font-size:15px;letter-spacing:.04em;background:#fff;color:#14181c;animation:wpop11 .6s 1.2s cubic-bezier(.2,.9,.2,1) both}
#wrap .wgbadge.no{background:#ffffff26;color:#fff}
#wrap .wshift{display:flex;align-items:stretch;justify-content:center;gap:clamp(10px,3vw,34px);margin:26px 0 12px}
#wrap .wsh{display:grid;gap:8px;min-width:150px;text-align:center}#wrap .wsh span{font-weight:800;letter-spacing:.2em;font-size:12px;text-transform:uppercase;opacity:.8}#wrap .wsh small{opacity:.7;font-size:12px;margin-top:-4px}
#wrap .wsh b{display:flex;justify-content:space-between;gap:14px;padding:10px 16px;border-radius:12px;background:#ffffff1f;font-size:16px;animation:wpop11 .6s both}#wrap .wsh b i{font-style:normal;opacity:.7}
#wrap .wsa{align-self:center;font-size:34px;opacity:.8}
#wrap .wfaces{display:flex;justify-content:center;flex-wrap:wrap;gap:clamp(10px,2vw,24px);margin:22px 0 10px}
#wrap .wfc{display:grid;justify-items:center;gap:4px;width:clamp(76px,10.5vw,118px);animation:wpop11 .6s both}#wrap .wfc:nth-child(2){animation-delay:.12s}#wrap .wfc:nth-child(3){animation-delay:.24s}#wrap .wfc:nth-child(4){animation-delay:.36s}#wrap .wfc:nth-child(5){animation-delay:.48s}
#wrap .wfc .wph{width:clamp(62px,8.5vw,96px);height:clamp(62px,8.5vw,96px);font-size:26px;box-shadow:0 8px 26px #0008}#wrap .wfc b{font-size:13px;line-height:1.2;text-align:center}#wrap .wfc small{opacity:.7;font-size:12px}
#wrap .wfaces.wdr .wph{border-radius:14px}
#wrap .wcbs{display:flex;flex-wrap:wrap;justify-content:center;gap:10px 12px;margin:14px auto 8px;max-width:780px}#wrap .wcbs.dense{gap:6px 8px}#wrap .wcbs.dense .wcb b{font-size:10px;max-width:70px}#wrap .wcbs .more .wfl{font-size:15px}#wrap .wcb b{max-width:90px;text-align:center;line-height:1.15}
#wrap .wcb{display:grid;justify-items:center;gap:3px;animation:wpop11 .6s both}#wrap .wcb .wfl{width:var(--s);height:var(--s);border-radius:50%;overflow:hidden;display:grid;place-items:center;background:#ffffff26;font-weight:800;box-shadow:0 6px 20px #0007;border:2px solid #ffffff55}#wrap .wcb .wfl img{width:100%;height:100%;object-fit:cover}#wrap .wcb b{font-size:12px}#wrap .wcb small{opacity:.7;font-size:11px;margin-top:-2px}
#wrap .wmgrid{display:grid;grid-template-columns:repeat(6,minmax(0,1fr));gap:10px;max-width:760px;margin:18px auto 10px}
#wrap .wmc{display:grid;justify-items:center;gap:2px;animation:wpop11 .55s both}#wrap .wmc .wmp{width:100%;aspect-ratio:2/3;border-radius:6px;overflow:hidden;box-shadow:0 6px 18px #0008}#wrap .wmc .wmp img,#wrap .wmc .wmp .wfb{width:100%;height:100%;object-fit:cover;display:block;font-size:9px}
#wrap .wmc span{font-weight:800;letter-spacing:.14em;font-size:11px;margin-top:4px}#wrap .wmc b{font-size:15px}#wrap .wmc small{opacity:.7;font-size:10px}#wrap .wmc.sec .wfb{font-size:34px;filter:saturate(.6)}#wrap .wmc.sec small{color:#ffcf5a;opacity:1}#wrap .wmc.e{opacity:.5;align-content:center;min-height:120px;border:1px dashed #ffffff44;border-radius:8px}#wrap .wmc.e i{font-style:normal;font-size:11px;opacity:.6}
@media(max-width:700px){#wrap .wmgrid{grid-template-columns:repeat(4,minmax(0,1fr))}}
#wrap .wmar{display:flex;justify-content:center;margin:14px 0 6px}#wrap .wmar>div{width:clamp(70px,11vw,120px);margin-left:-14px;transform:rotate(var(--r));animation:wpop11 .6s both;filter:drop-shadow(0 10px 18px #000a)}#wrap .wmar img,#wrap .wmar .wfb{width:100%;aspect-ratio:2/3;object-fit:cover;border-radius:8px;display:block}
#wrap .wmsl{display:grid;gap:12px;max-width:520px;margin:18px auto 12px;text-align:left}
#wrap .wms{display:flex;align-items:center;gap:16px;padding:10px 16px;border-radius:14px;background:#00000040;animation:wpop11 .6s both}#wrap .wms>b{font-size:clamp(26px,4vw,40px);min-width:90px;color:#ffcf5a}#wrap .wmsp{width:46px;flex:none}#wrap .wmsp img,#wrap .wmsp .wfb{width:100%;aspect-ratio:2/3;object-fit:cover;border-radius:5px;display:block;font-size:7px;padding:2px}
#wrap .wms span{display:block;font-weight:700}#wrap .wms small{opacity:.7;font-size:12px}
#wrap .wstripw{max-width:760px;margin:22px auto 8px}#wrap .wsbox{position:relative;border-radius:14px;overflow:hidden;box-shadow:0 10px 40px #0009;background:#00000050}#wrap .wsglow{position:absolute;left:0;right:0;top:0;height:clamp(110px,22vh,200px);display:flex;filter:blur(9px) saturate(1.6);opacity:.95}#wrap .wsglow i{flex:1;min-width:0}#wrap .wstrip{position:relative;display:flex;height:clamp(110px,22vh,200px)}
#wrap .wstrip i{flex:1;min-width:0;transform-origin:bottom;animation:wstripin .55s cubic-bezier(.2,.9,.2,1) both;animation-delay:calc(var(--i)*3ms)}@keyframes wstripin{from{transform:scaleY(0);opacity:0}}
#wrap .wsmo{display:flex;margin-top:6px}#wrap .wsmo span{font-size:10px;letter-spacing:.12em;font-weight:700;opacity:.75;text-transform:uppercase}
#wrap .wleg{display:flex;flex-wrap:wrap;justify-content:center;gap:8px 16px;margin:12px 0 4px}#wrap .wleg span{display:inline-flex;align-items:center;gap:7px;font-size:13px;font-weight:600}#wrap .wleg i{width:12px;height:12px;border-radius:50%}#wrap .wleg small{opacity:.65;font-weight:500}
#wrap .whist{display:flex;align-items:flex-end;justify-content:center;gap:clamp(6px,1.4vw,14px);height:clamp(150px,26vh,230px);max-width:640px;margin:22px auto 8px}
#wrap .whb{flex:1;max-width:58px;height:100%;display:flex;flex-direction:column;justify-content:flex-end;align-items:center;gap:6px}#wrap .whb i{display:block;width:100%;height:var(--h);min-height:4px;border-radius:8px 8px 3px 3px;background:linear-gradient(180deg,#ffcf5a,#ff8000);transform-origin:bottom;animation:whist11 .8s cubic-bezier(.2,.9,.2,1) both;animation-delay:inherit}
#wrap .whb b{font-size:13px}#wrap .whb span{font-size:12px;opacity:.7;font-weight:600}@keyframes whist11{from{transform:scaleY(0)}}
#wrap .wnext{margin-top:14px;position:relative;z-index:9}#wrap .wnx{display:grid;gap:8px;justify-items:center;font-size:14px}#wrap .wnx>span{opacity:.9}
#wrap .wnxr{display:flex;align-items:center;gap:10px}#wrap .wnxr button{font:inherit;font-weight:800;width:34px;height:34px;border-radius:50%;border:2px solid #ffffff77;background:#00000040;color:#fff;cursor:pointer;font-size:18px;line-height:1}#wrap .wnxr button:hover{background:#ffffff30}#wrap .wnxr b{font-size:28px;min-width:54px;text-align:center}
#wrap .wnxr .wbtn{width:auto;height:auto;border-radius:99px;border:0;font-size:14px;padding:10px 18px;background:#fff;color:#14181c}
#wrap .wst2{display:grid;gap:4px;max-width:520px;margin:6px auto 0;padding:12px 18px;border-radius:14px;background:#ff80002e;text-align:left;animation:wpop11 .6s .9s both}#wrap .wst2 span{font-weight:800}#wrap .wst2 small{opacity:.8;font-size:13px}
#wrap .wtwo{display:flex;justify-content:center;gap:clamp(20px,5vw,60px);margin:16px 0}#wrap .wtw{display:grid;justify-items:center;gap:8px;max-width:230px}#wrap .wtw>.ws:first-child{font-weight:800;letter-spacing:.18em;text-transform:uppercase;font-size:12px}
#wrap .wtwp{width:clamp(110px,15vw,160px);animation:wpop11 .7s .3s both;filter:drop-shadow(0 14px 26px #000a)}#wrap .wtwp img,#wrap .wtwp .wfb{width:100%;aspect-ratio:2/3;object-fit:cover;border-radius:10px;display:block}
#wrap .wvsl{display:grid;gap:10px;max-width:560px;margin:22px auto 6px}
#wrap .wvs{display:grid;grid-template-columns:90px 1fr 26px 1fr 64px;align-items:center;gap:8px;padding:12px 16px;border-radius:14px;background:#00000040;text-align:center;animation:wpop11 .6s both}#wrap .wvs:nth-child(2){animation-delay:.15s}#wrap .wvs:nth-child(3){animation-delay:.3s}#wrap .wvs:nth-child(4){animation-delay:.45s}
#wrap .wvs>span{font-weight:800;font-size:12px;letter-spacing:.12em;text-transform:uppercase;text-align:left;opacity:.85}#wrap .wvs div{display:grid}#wrap .wvs small{opacity:.6;font-size:11px}#wrap .wvs b{font-size:20px}#wrap .wvs i{font-style:normal;opacity:.6}#wrap .wvs em{font-style:normal;font-weight:800;border-radius:99px;padding:3px 8px;font-size:13px}#wrap .wvs em.up{background:#00e0542e;color:#6dffa0}#wrap .wvs em.dn{background:#ff6b8133;color:#ffa0b0}
#wrap .wring{position:relative;width:clamp(150px,22vw,220px);margin:16px auto}#wrap .wring svg{display:block;width:100%}#wrap .wring>div{position:absolute;inset:0;display:grid;place-content:center;text-align:center}#wrap .wring b{font-size:clamp(40px,7vw,64px)}#wrap .wring small{font-size:18px;opacity:.7;margin-top:-6px}
#wrap .wrf{stroke-dashoffset:var(--len);animation:wring11 1.8s .5s cubic-bezier(.2,.9,.2,1) forwards}@keyframes wring11{to{stroke-dashoffset:var(--off)}}
#wrap .wtmeter{position:relative;max-width:420px;height:30px;margin:14px auto;border-radius:99px;background:#00000040;overflow:hidden}#wrap .wtmeter i{position:absolute;inset:0 auto 0 0;background:linear-gradient(90deg,#ff8000,#00e054,#40bcf4);border-radius:99px;transform-origin:left;animation:wbar11 1.4s .5s cubic-bezier(.2,.9,.2,1) both}#wrap .wtmeter b{position:relative;display:block;line-height:30px;font-size:14px;text-shadow:0 1px 6px #0009}
@keyframes wbar11{from{transform:scaleX(0)}}
#wrap .wruns{opacity:.85;font-size:14px;margin-top:10px}#wrap .wsm{opacity:.5;font-size:12px;margin-top:8px}
#wrap .wshot{position:absolute;top:18px;right:78px;z-index:7;width:42px;height:42px;display:grid;place-items:center;border-radius:50%;background:#00000050;color:#fff;font-size:18px;cursor:pointer;transition:background .2s,transform .2s}#wrap .wshot:hover{background:#ffffff33;transform:scale(1.08)}
#wrap.wsingle .wbars,#wrap.wsingle .wmute,#wrap.wsingle .wmusic{display:none}
#wrap.wsingle:not(.wready) .wst{visibility:hidden}
#wrap.wsingle::after{content:"Click outside the slide or press Esc to close";position:absolute;bottom:18px;left:0;right:0;text-align:center;font-size:12px;letter-spacing:.08em;opacity:.55;z-index:7;pointer-events:none}
#wrap .wmute{position:absolute;top:18px;right:130px;z-index:7;width:42px;height:42px;display:grid;place-items:center;border-radius:50%;background:#00000050;color:#fff;font-size:18px;cursor:pointer;transition:background .2s,transform .2s}#wrap .wmute:hover{background:#ffffff33;transform:scale(1.08)}
#wrap .wmusic{margin-top:14px;position:relative;z-index:9}
#wrap .wmchip{font:inherit;font-size:13px;font-weight:600;padding:8px 16px;border-radius:99px;border:1px dashed #ffffff77;background:#00000045;color:#fff;cursor:pointer;transition:background .2s,border-color .2s;max-width:90vw}
#wrap .wmchip:hover{background:#ffffff26;border-color:#fff}#wrap .wmchip.on{border-style:solid;cursor:default;background:#00000055}
#wrap .wmchip a{margin-left:10px;text-decoration:underline;cursor:pointer;opacity:.85}#wrap .wmchip a:hover{opacity:1}
@media(prefers-reduced-motion:reduce){#wrap .wrf{animation:none;stroke-dashoffset:var(--off)}}
`;document.head.appendChild(st)}
window.wrapOpen=function(){
  const sl=wrapBuild();if(!sl)return;WR.sl=sl;closeModal();const o=document.getElementById('wrap');if(o)o.remove();
  const bk='';
  document.body.insertAdjacentHTML('beforeend',`<div id="wrap"><div class="wbg"></div>${bk}<div class="wgrain"></div><div class="wrainw"></div><div class="wwipe"></div><div class="wbars"></div><div class="wreelw"></div><div class="wst"></div><span class="wx" data-x="wclose">&#10005;</span><div class="wnav l" data-x="wprev"></div><div class="wnav r" data-x="wnext"></div></div>`);
  wrapShow(0);
}
window.wrapShow=function(i){
  const el=document.getElementById('wrap');if(!el)return;i=Math.max(0,Math.min(WR.sl.length-1,i));WR.i=i;const s=WR.sl[i],last=i===WR.sl.length-1;
  el.querySelector('.wbars').innerHTML=WR.sl.map((_,k)=>`<span class="${k<i?'d':k===i&&!last?'c':k===i?'d':''}"><i${k===i&&s.dur?` style="animation-duration:${s.dur}ms"`:''}></i></span>`).join('');
  clearTimeout(WR.t);clearTimeout(WR.sw);
  const swap=()=>{
    const e2=document.getElementById('wrap');if(!e2)return;
    e2.style.setProperty('--w1',s.c[0]);e2.style.setProperty('--w2',s.c[1]);
    e2.querySelector('.wreelw').innerHTML=s.reel?`<div class="wreel">${s.reel.concat(s.reel).map(m=>`<img src="/img/p/${m.id}?v=${m.v}">`).join('')}</div>`:'';
    e2.querySelector('.wrainw').innerHTML=s.rain?Array.from({length:22},(_,k)=>`<span style="left:${(k*4.7+Math.random()*3)%100}%;animation-duration:${5+Math.random()*6}s;animation-delay:-${Math.random()*8}s;font-size:${22+Math.random()*30}px">${s.rain}</span>`).join(''):'';
    const st=e2.querySelector('.wst');st.style.animation='none';void st.offsetWidth;st.style.animation='';st.innerHTML=s.h;
    st.querySelectorAll('[data-cu]').forEach(n=>{const T=+n.dataset.cu,t0=performance.now();const f=t=>{const p=Math.min(1,(t-t0)/1300);n.textContent=Math.round(T*(1-Math.pow(1-p,3)));if(p<1&&document.body.contains(n))requestAnimationFrame(f)};requestAnimationFrame(f)});
    if(s.people)wrapPhotos();
    clearTimeout(WR.t);if(!last)WR.t=setTimeout(()=>wrapShow(i+1),s.dur||5800);
    st.onmouseenter=()=>{clearTimeout(WR.t);const c=e2.querySelector('.wbars .c');if(c)c.classList.add('p')};
    st.onmouseleave=()=>{const c=e2.querySelector('.wbars .c');if(c)c.classList.remove('p');if(!last){clearTimeout(WR.t);WR.t=setTimeout(()=>wrapShow(i+1),3500)}};
  };
  if(!WR.shown){WR.shown=1;swap()}
  else{const w=el.querySelector('.wwipe');if(w){w.classList.remove('go');void w.offsetWidth;w.classList.add('go')}WR.sw=setTimeout(swap,230)}
}
async function wrapPhotos(){
  for(const el of document.querySelectorAll('#wrap [data-wp]')){
    const n=el.dataset.wp;let r=WPC[n];
    if(!r){try{r=await api('/api/person?name='+encodeURIComponent(n))}catch(e){r=null}if(r&&!r.error)WPC[n]=r;else r=null}
    if(r&&r.photo&&document.body.contains(el)){el.style.backgroundImage='url('+r.photo+')';el.textContent=''}
  }
}
window.wrapClose=function(){clearTimeout(WR.t);clearTimeout(WR.sw);WR.shown=0;const e=document.getElementById('wrap');if(e)e.remove()}
document.addEventListener('keydown',e=>{
  if(!document.getElementById('wrap'))return;
  if(e.key==='Escape')wrapClose();else if(e.key==='ArrowRight'||e.key===' ')wrapShow(WR.i+1);else if(e.key==='ArrowLeft')wrapShow(WR.i-1);
});
function wrapText(){
  const s=WR.sum;if(!s)return '';
  return `My ${s.y==='all'?'film history':s.y+' in film'}: ${s.n} films, ${s.hrs} hours. Top genre: ${s.gs[0]?s.gs[0][0]:'-'}. ${s.dr[0]?'Top director: '+s.dr[0][0]+'. ':''}Longest streak: ${s.st.best} days. I am ${s.pe[0]} ${s.pe[2]}`;
}
async function wrapSave(){
  const s=WR.sum;if(!s)return;const W=1080,H=1920,c=document.createElement('canvas');c.width=W;c.height=H;const x=c.getContext('2d');
  const g=x.createLinearGradient(0,0,W,H);g.addColorStop(0,'#14181c');g.addColorStop(.55,'#1d2733');g.addColorStop(1,'#0a2f4d');x.fillStyle=g;x.fillRect(0,0,W,H);
  [['#ff8000',140,320],['#f5c518',900,520],['#40bcf4',220,1500]].forEach(([col,cx,cy])=>{const r=x.createRadialGradient(cx,cy,0,cx,cy,380);r.addColorStop(0,col+'55');r.addColorStop(1,col+'00');x.fillStyle=r;x.fillRect(0,0,W,H)});
  x.save();x.globalCompositeOperation='screen';[['#ff8000',470],['#00e054',540],['#40bcf4',610]].forEach(([col,cx])=>{x.fillStyle=col;x.beginPath();x.arc(cx,140,50,0,6.283);x.fill()});x.restore();
  x.fillStyle='#fff';x.textAlign='center';x.font='700 88px Georgia,serif';x.fillText(s.y==='all'?'My film history':'My '+s.y+' in film',W/2,300);
  const imgs=await Promise.all(s.posters.map(m=>new Promise(r=>{const im=new Image();im.onload=()=>r(im);im.onerror=()=>r(null);im.src='/img/p/'+m.id+'?v='+m.v})));
  imgs.forEach((im,i)=>{if(!im)return;const cx=70+(i%3)*330,cy=380+Math.floor(i/3)*400;x.save();x.shadowColor='#000b';x.shadowBlur=26;x.drawImage(im,cx,cy,300,380);x.restore()});
  x.fillStyle='#f5c518';x.font='800 170px Helvetica,Arial,sans-serif';x.fillText(String(s.n),W/2,1660);x.fillStyle='#9ab';x.font='500 38px Helvetica,Arial,sans-serif';x.fillText('FILMS  \u2022  '+s.hrs+' HOURS  \u2022  '+s.st.best+' DAY STREAK',W/2,1725);
  x.fillStyle='#fff';x.font='600 46px Helvetica,Arial,sans-serif';x.fillText((s.gs[0]?'Top genre: '+s.gs[0][0]:'')+(s.dr[0]?'   Director: '+s.dr[0][0]:''),W/2,1795);
  x.fillStyle='#ffcf5a';x.font='700 60px Georgia,serif';x.fillText(s.pe[0],W/2,1875);
  c.toBlob(b=>{const a=document.createElement('a');a.href=URL.createObjectURL(b);a.download='my-'+s.y+'-in-film.png';a.click();setTimeout(()=>URL.revokeObjectURL(a.href),4000)});
  toast('Saving your image...');
}
{const st=document.createElement('style');st.textContent=`
#wrap{background:#0b0d10;overflow:hidden}
#wrap .wbg{position:absolute;inset:0;background:linear-gradient(135deg,var(--w1,#14181c),var(--w2,#2c3440));background-size:220% 220%;animation:wgrad 14s ease infinite;transition:--w1 .6s}
@keyframes wgrad{0%{background-position:0 50%}50%{background-position:100% 50%}100%{background-position:0 50%}}
#wrap .bk{position:absolute;border-radius:50%;background:#fff;opacity:.09;animation:wfloat linear infinite;z-index:1}
@keyframes wfloat{from{transform:translateY(0) scale(1)}50%{transform:translateY(-60px) scale(1.15)}to{transform:translateY(0) scale(1)}}
#wrap .wgrain{position:absolute;inset:-50%;z-index:2;opacity:.07;pointer-events:none;background-image:url("data:image/svg+xml;utf8,<svg xmlns='http://www.w3.org/2000/svg' width='200' height='200'><filter id='n'><feTurbulence type='fractalNoise' baseFrequency='.8' numOctaves='2' stitchTiles='stitch'/><feColorMatrix values='0 0 0 0 1 0 0 0 0 1 0 0 0 0 1 0 0 0 .9 0'/></filter><rect width='100%' height='100%' filter='url(%23n)'/></svg>");animation:grain9 .5s steps(4) infinite}
#wrap .wreelw{position:absolute;left:0;right:0;top:50%;transform:translateY(-50%);z-index:2;pointer-events:none;overflow:hidden}
#wrap .wreel{display:flex;gap:14px;width:max-content;opacity:.22;animation:wslide 50s linear infinite}#wrap .wreel img{height:46vh;border-radius:6px}
@keyframes wslide{to{transform:translateX(-50%)}}
#wrap .wst>*{opacity:1;animation:wrise .8s cubic-bezier(.2,.9,.2,1) forwards}
#wrap .wst>*:nth-child(2){animation-delay:.12s}#wrap .wst>*:nth-child(3){animation-delay:.24s}#wrap .wst>*:nth-child(4){animation-delay:.36s}#wrap .wst>*:nth-child(5){animation-delay:.48s}#wrap .wst>*:nth-child(6){animation-delay:.6s}
@keyframes wrise{from{opacity:0;transform:translateY(34px) scale(.97)}to{opacity:1;transform:none}}
#wrap .wst{animation:none;position:relative;z-index:5}
#wrap .wbars span.c.p i,#wrap .wbars .c.p i{animation-play-state:paused}
#wrap .wchips{display:flex;gap:8px;justify-content:center;flex-wrap:wrap;margin:22px 0 4px;position:relative;z-index:8}
#wrap .wchip{padding:7px 16px;border-radius:30px;background:#ffffff26;font-size:14px;cursor:pointer;font-weight:600}#wrap .wchip.on{background:#fff;color:#14181c}
#wrap .wlogo{margin-bottom:14px}
#wrap .wgb{display:flex;flex-direction:column;gap:12px;margin:24px auto 0;max-width:560px;text-align:left}
#wrap .wgr{display:grid;grid-template-columns:150px 1fr 40px;gap:12px;align-items:center;font-size:17px;font-weight:600}
#wrap .wgr small{display:block;font-size:11px;opacity:.7;font-weight:400}
#wrap .wgr>div{height:14px;background:#ffffff26;border-radius:7px;overflow:hidden}#wrap .wgr>div i{display:block;height:100%;background:#fff;border-radius:7px;transform-origin:left;animation:wgrowx 1s both}
@keyframes wgrowx{from{transform:scaleX(0)}to{transform:scaleX(1)}}
#wrap .wpr{display:flex;gap:40px;justify-content:center;flex-wrap:wrap;margin-top:10px}
#wrap .wpp{width:230px}
#wrap .wph{width:150px;height:150px;border-radius:50%;margin:0 auto 14px;background:#ffffff2a center/cover no-repeat;display:flex;align-items:center;justify-content:center;font-size:44px;font-weight:700;box-shadow:0 0 50px #ffffff55}
#wrap .wps img{width:130px;border-radius:6px;box-shadow:0 12px 34px #000a;margin-bottom:12px}
#wrap .whm{display:flex;gap:4px;justify-content:center;margin:20px 0}#wrap .whcol{display:flex;flex-direction:column;gap:4px}
#wrap .whcol i{width:12px;height:12px;border-radius:3px;background:#ffffff1f;animation:wpix .6s both}#wrap .whcol i.e{background:transparent}
#wrap .whcol i.l1{background:#ffffff80}#wrap .whcol i.l2{background:#ffffffb8}#wrap .whcol i.l3,#wrap .whcol i.l4{background:#fff}
@keyframes wpix{from{opacity:0;transform:scale(.2)}to{opacity:1;transform:none}}
#wrap .wflame{font-size:clamp(60px,10vw,110px);animation:wflick 1.1s ease-in-out infinite alternate}
@keyframes wflick{from{transform:scale(1) rotate(-3deg)}to{transform:scale(1.12) rotate(3deg)}}
#wrap .wglow{position:relative;display:block;width:max-content;margin:14px auto 0;padding:6px;border-radius:12px;background:conic-gradient(from 0deg,#ff8000,#f5c518,#40bcf4,#ff8000);animation:wspin 5s linear infinite}
#wrap .wglow img{display:block;width:min(200px,40vw);border-radius:8px;background:#14181c}
@keyframes wspin{to{filter:hue-rotate(360deg)}}
#wrap .wcmp{display:flex;gap:30px;justify-content:center;margin:20px 0}#wrap .wcmp b{display:block;font-size:30px}#wrap .wcmp span{font-size:13px;opacity:.8;letter-spacing:1px;text-transform:uppercase}
#wrap .wrainw{position:absolute;inset:0;z-index:2;overflow:hidden;pointer-events:none}
#wrap .wrainw span{position:absolute;top:-60px;opacity:.28;animation:wfall linear infinite}
@keyframes wfall{from{transform:translateY(-60px) rotate(0)}to{transform:translateY(110vh) rotate(40deg)}}
#wrap .wtl{display:flex;gap:20px;align-items:center;justify-content:center;margin-top:24px;flex-wrap:wrap}#wrap .wtl>div{max-width:240px}#wrap .wtl b{display:block;font-size:19px}#wrap .wtl span{opacity:.8}#wrap .wtl i{display:block;width:90px;height:3px;background:#fff;border-radius:2px;position:relative}#wrap .wtl i::before,#wrap .wtl i::after{content:"";position:absolute;top:-4px;width:11px;height:11px;border-radius:50%;background:#fff}#wrap .wtl i::before{left:-4px}#wrap .wtl i::after{right:-4px}
#wrap .wseas{display:flex;gap:16px;justify-content:center;flex-wrap:wrap;margin-top:18px}#wrap .wseas>div{width:150px;background:#ffffff1c;border-radius:14px;padding:16px 10px;animation:wrise .7s both}
#wrap .wseas span{display:block;font-size:44px}#wrap .wseas b{display:block;margin-top:4px;font-size:18px}#wrap .wseas i{display:block;font-style:normal;opacity:.8;font-size:13px}#wrap .wseas small{display:block;margin-top:6px;font-size:14px;font-weight:700}
#wrap .wext{display:flex;gap:40px;justify-content:center;flex-wrap:wrap;margin:18px 0}#wrap .wext b{display:block;font-size:clamp(54px,10vw,110px);line-height:1}#wrap .wext span{display:block;opacity:.8;letter-spacing:2px;text-transform:uppercase;font-size:12px;margin-bottom:8px}
#wrap .wpod{display:flex;gap:14px;align-items:flex-end;justify-content:center;margin-top:20px}
#wrap .wpod>div{text-align:center;animation:wrise .8s both;width:120px}#wrap .wpod img{width:100%;border-radius:8px;box-shadow:0 14px 34px #000a;display:block}
#wrap .wpod .r1{width:170px}#wrap .wpod .r2,#wrap .wpod .r3{width:140px}
#wrap .wpod b{display:block;font-size:32px;margin-top:8px}#wrap .wpod small{display:block;opacity:.8;font-size:12px;line-height:1.3}
#wrap .wcrit{display:flex;gap:12px;align-items:flex-end;justify-content:center;height:130px;margin:20px 0}#wrap .wcrit>div{width:44px;height:100%;display:flex;flex-direction:column;justify-content:flex-end;align-items:center;gap:6px}#wrap .wcrit i{display:block;width:100%;background:#fff;border-radius:4px 4px 0 0;animation:wgrow .9s both;transform-origin:bottom}#wrap .wcrit span{font-size:12px;opacity:.8}
`;document.head.appendChild(st)}

/* ----- wiring ----- */
Object.assign(CV,{chase:chaseV,spot:spotV,mix:mixV,ach:achV});
X9.push(['v:chase','\u{1F4CA}','Top 250 and awards','Your ranking, AFI 100, Oscars, Palme d\'Or'],['v:spot','\u{1F3A5}','Director spotlight','A new director every week'],['v:mix','\u{1F3B6}','Evening mix','Films that flow into each other'],['v:ach','\u{1F3C5}','Achievements','Tiers from common to legendary'],['wrapped','\u{1F389}','Wrapped','Your year as story slides']);
document.addEventListener('click',e=>{
  const x=e.target.closest&&e.target.closest('[data-x]');if(!x)return;const a=x.dataset.x,d=x.dataset;
  if(a==='chtab'){S.cl=d.k;render()}
  else if(a==='chf'){S.chf=d.k;render()}
  else if(a==='spdir'){S.spd=d.d;render();window.scrollTo(0,0)}
  else if(a==='spplay'){play(d.id)}
  else if(a==='mixr'){S.mixr=(S.mixr||0)+1;render()}
  else if(a==='gov'){goView(d.v)}
  else if(a==='achpin'){const p=achPins(),i=p.indexOf(d.a);if(i>=0)p.splice(i,1);else{if(p.length>=3){toast('Unpin one first. Max 3.');return}p.push(d.a)}try{localStorage.setItem('ml_ach_pin',JSON.stringify(p))}catch(er){}render()}
  else if(a==='wrapped')wrapOpen();
  else if(a==='wclose')wrapClose();
  else if(a==='wnext'){wrapShow(WR.i+1)}else if(a==='wprev'){wrapShow(WR.i-1)}
  else if(a==='wsave')wrapSave();
  else if(a==='wend'){wrapShow(WR.sl.length-1)}
  else if(a==='wcopy'){try{navigator.clipboard.writeText(wrapText());toast('Summary copied')}catch(er){toast('Could not copy')}}
  else if(a==='wyear'){WR.y=d.y;const sl=wrapBuild();if(sl){WR.sl=sl;wrapShow(0)}}
  else if(a==='dsrc'){S.dsrc=d.k;render()}
});

/* ---------- ambient glow, Blu-ray case view, diary heatmap, tour and help ---------- */
let GLOW9=true,CASE9=false;
try{GLOW9=localStorage.getItem('ml_glow9')!=='0';CASE9=localStorage.getItem('ml_case9')==='1'}catch(e){}
document.body.classList.toggle('case9',CASE9);
{const st=document.createElement('style');st.textContent=`
.mback.gl9{background:radial-gradient(ellipse at 15% 0%,hsl(var(--gl)/.34),transparent 55%),radial-gradient(ellipse at 95% 100%,hsl(var(--gl)/.26),transparent 52%),color-mix(in srgb,var(--bg) 95%,transparent)!important}
.mback.gl9 .modal{box-shadow:0 0 90px hsl(var(--gl)/.3),0 20px 80px #000,0 0 0 1px var(--s2)}
.hglow9{position:absolute;inset:0;z-index:5;pointer-events:none;box-shadow:inset 0 0 170px 8px hsl(var(--hg,0 0% 0%)/.42);transition:box-shadow 1s}
body.case9 .card:hover .poster{transform:perspective(700px) rotateY(-13deg) translateX(5px)!important;transform-origin:left center}
.heat{display:flex;gap:3px;overflow-x:auto;padding:4px 0 8px}.hcol{display:flex;flex-direction:column;gap:3px}
.hc{width:13px;height:13px;border-radius:2px;background:var(--s2);flex:none}.hc.e{background:transparent}.hc.l1{background:#0e5a2c}.hc.l2{background:#00a63a}.hc.l3{background:var(--ac)}.hc.l4{background:#9dffb8}.hc[data-x]{cursor:pointer}.hc[data-x]:hover{outline:1px solid #fff}
.hml{display:flex;gap:3px;font-size:10px;color:#678;height:14px}.hml span{width:13px;flex:none;overflow:visible;white-space:nowrap}
.hmh{display:flex;align-items:center;gap:12px;margin-bottom:6px;color:var(--mute);font-size:13px}.hmh a{cursor:pointer;padding:2px 9px;background:var(--s2);border-radius:3px}.hmh a:hover{background:var(--line);color:#fff}
.hleg{display:flex;gap:4px;align-items:center;font-size:11px;color:#678;margin-top:4px}.hleg .hc{width:11px;height:11px}
#tourhl{position:fixed;z-index:950;border-radius:6px;box-shadow:0 0 0 9999px rgba(0,0,0,.74),0 0 0 3px var(--ac);pointer-events:none;transition:all .35s}
#tourbox{position:fixed;z-index:955;width:310px;background:var(--s1);border:1px solid var(--line);border-radius:8px;padding:14px 16px;color:#def;box-shadow:0 20px 60px #000;transition:all .35s}
#tourbox b{color:#fff;font-size:15px}#tourbox p{margin:6px 0 12px;line-height:1.5;font-size:13.5px}#tourbox .tf{display:flex;gap:8px;align-items:center}#tourbox small{margin-right:auto;color:#678}
.hlp{display:grid;grid-template-columns:1fr 1fr;gap:6px 18px;margin:8px 0 14px}.hlp div{font-size:13px;color:#def;padding:5px 0;border-bottom:1px solid var(--s2);cursor:pointer}.hlp div:hover b{color:var(--ac)}.hlp b{color:#fff}.hlp small{display:block;color:#678}
.hls{font-size:12px;letter-spacing:1.1px;text-transform:uppercase;color:var(--mute);font-weight:600;margin:14px 0 4px}.hlk{font-size:13px;color:#def;padding:4px 0}.hlk kbd{background:var(--s2);border-radius:3px;padding:1px 7px;font-size:12px;color:#fff;margin-right:6px}
`;document.head.appendChild(st)}
function toggleCase(on){CASE9=on===undefined?!CASE9:on;try{localStorage.setItem('ml_case9',CASE9?'1':'0')}catch(e){}document.body.classList.toggle('case9',CASE9);const c=document.getElementById('x9_case');if(c)c.checked=CASE9;toast('Sideways poster tilt '+(CASE9?'on':'off'));if(S.view==='all')render()}
/* ----- ambient glow ----- */
function glowCol(m){const p=hsl3(m);if(!p)return null;return Math.round(p[0])+' '+Math.round(Math.min(1,Math.max(.5,p[1]))*100)+'% '+Math.round(Math.min(.6,Math.max(.42,p[2]))*100)+'%'}
async function glowFor(m){if(!m)return null;let c=glowCol(m);if(!c){try{await colorOf(m)}catch(e){}c=glowCol(m)}return c}
{const _od=openDetails;openDetails=function(id,a,b){_od(id,a,b);if(!GLOW9)return;const m=S.movies.find(x=>x.id===id);glowFor(m).then(c=>{const mb=document.getElementById('mb');if(c&&mb){mb.style.setProperty('--gl',c);mb.classList.add('gl9')}}).catch(()=>{})}}
/* ----- diary heatmap ----- */
function heatHtml(){
  const y=+(S.hy||new Date().getFullYear()),E=diaryAll().filter(e=>e.d.startsWith(String(y))),by={};E.forEach(e=>by[e.d]=(by[e.d]||0)+1);
  const jan1=new Date(y,0,1),off=(jan1.getDay()+6)%7,days=Math.round((new Date(y,11,31)-jan1)/864e5)+1,weeks=Math.ceil((days+off)/7);
  let cols='',lab='',lastM=-1;
  for(let w=0;w<weeks;w++){let c='',m0=-1;
    for(let r=0;r<7;r++){const idx=w*7+r-off;
      if(idx<0||idx>=days){c+='<div class="hc e"></div>';continue}
      const dt=new Date(y,0,1+idx),ds=y+'-'+String(dt.getMonth()+1).padStart(2,'0')+'-'+String(dt.getDate()).padStart(2,'0'),n=by[ds]||0;
      if(m0<0)m0=dt.getMonth();
      c+=`<div class="hc l${n>=4?4:n}" ${n?`data-x="heatgo" data-d="${ds}"`:''} title="${ds}: ${n} film${n===1?'':'s'}"></div>`}
    lab+=`<span>${m0!==lastM&&m0>=0?MN[m0]:''}</span>`;if(m0>=0)lastM=m0;cols+=`<div class="hcol">${c}</div>`}
  return `<div class="hmh"><a data-x="heaty" data-d="-1">&larr;</a><b style="color:#fff">${y}</b><a data-x="heaty" data-d="1">&rarr;</a><span>${E.length} films logged on ${Object.keys(by).length} days</span></div><div class="hml">${lab}</div><div class="heat">${cols}</div><div class="hleg">Less <div class="hc"></div><div class="hc l1"></div><div class="hc l2"></div><div class="hc l3"></div><div class="hc l4"></div> More</div>`;
}
/* ----- tour and help ----- */
const TOUR=[
 ['nav .tab[data-view="home"]','Home','Your banner, Film of the day, evening mix, director spotlight and recent activity all live here.'],
 ['nav .tab[data-view="all"]','Films','Every film on this PC. Filter by decade, runtime, quality, genre and watched state, then save a combination as a smart collection.'],
 ['nav .tab[data-view="diary"]','Diary','Log what you watched. Switch between table, film strip and calendar, and jump to any month.'],
 ['nav .tab[data-view="offdev"]','Not on PC','Import your Letterboxd export here. Films you have not downloaded still show up with ratings and dates.'],
 ['nav .tab[data-view="profile"]','Profile','Your stats, favourite four, achievements showcase, diary heatmap and ratings chart.'],
 ['.lgb,[data-act="logopen"]','+ Log','Log a film with the date, half-star rating, a like, a review and tags.'],
 ['#q','Search','Search films, people and genres.'],
 ['#bell','New films','A badge shows films found in your folders since you last looked.'],
 ['#xbtn','Extras','The TV guide, awards and top 250, evening mix, Wrapped, achievements, quizzes, themes and toggles all live in here.'],
 ['#gear','Settings','Your TMDB key, folders, backup and the Letterboxd export are in Settings.'],
 ['#helpbtn','Help','Press the ? any time to see where everything is, and to replay this tour.']
];
let TR={i:0};
function tourStart(){closeModal();TR.i=0;tourShow(0,1)}
function tourEnd(){['tourhl','tourbox'].forEach(id=>{const e=document.getElementById(id);if(e)e.remove()})}
function tourShow(i,dir){
  let el=null;
  while(i>=0&&i<TOUR.length){el=document.querySelector(TOUR[i][0]);if(el&&el.getBoundingClientRect().width>0)break;el=null;i+=dir}
  if(i<0||i>=TOUR.length){tourEnd();return}
  TR.i=i;const r=el.getBoundingClientRect();let hl=document.getElementById('tourhl'),bx=document.getElementById('tourbox');
  if(!hl){document.body.insertAdjacentHTML('beforeend','<div id="tourhl"></div><div id="tourbox"></div>');hl=document.getElementById('tourhl');bx=document.getElementById('tourbox')}
  hl.style.cssText=`left:${r.left-6}px;top:${r.top-6}px;width:${r.width+12}px;height:${r.height+12}px`;
  bx.style.left=Math.max(12,Math.min(innerWidth-322,r.left))+'px';bx.style.top=Math.min(innerHeight-190,r.bottom+16)+'px';
  bx.innerHTML=`<b>${TOUR[i][1]}</b><p>${TOUR[i][2]}</p><div class="tf"><small>${i+1} of ${TOUR.length}</small><button class="btn g s" data-x="tourskip">Skip</button>${i>0?'<button class="btn g s" data-x="tourprev">Back</button>':''}<button class="btn r s" data-x="tournext">${i===TOUR.length-1?'Done':'Next'}</button></div>`;
}
document.addEventListener('keydown',e=>{
  if(!document.getElementById('tourbox'))return;
  if(e.key==='Escape')tourEnd();else if(e.key==='ArrowRight'||e.key==='Enter')tourShow(TR.i+1,1);else if(e.key==='ArrowLeft')tourShow(TR.i-1,-1);
});
function openHelp(){
  const ex=X9.map((x,i)=>`<div data-x="helpgo" data-k="${esc(x[0])}"><b>${x[1]} ${esc(x[2])}</b><small>${esc(x[3])}</small></div>`).join('');
  showModal(`<button class="x" data-act="close">&#10005;</button><div class="setm" style="max-width:760px"><h2>Help</h2>
   <div class="acts"><button class="btn r s" data-x="tourgo">Take the tour</button></div>
   <div class="hls">In the ✦ Extras menu (click one to open it)</div><div class="hlp">${ex}</div>
   <div class="hls">Shortcuts and tips</div>
   <div class="hlk"><kbd>Esc</kbd>closes panels, Wrapped and Lights down</div>
   <div class="hlk"><kbd>&uarr;</kbd><kbd>&darr;</kbd>change channel in the TV guide</div>
   <div class="hlk"><kbd>&larr;</kbd><kbd>&rarr;</kbd>move through Wrapped and the tour</div>
   <div class="hlk"><kbd>Click</kbd>the left half of a star for a half rating</div>
   <div class="hlk"><kbd>Hover</kbd>a poster for the preview, and for the shine</div>
   <div class="hlk"><kbd>Wheel</kbd>scrolls the decade timeline sideways</div>
   <div class="hlk"><kbd>Drag</kbd>a film onto the circle in the ranking tournament</div>
   <div class="hlk"><kbd>X-RAY</kbd>tab appears while a film plays, with cast and trivia</div></div>`);
}
const _tiv=setInterval(()=>{
  let done=false;try{done=!!localStorage.getItem('ml_tour')}catch(e){done=true}
  if(done){clearInterval(_tiv);return}
  if(S.movies.length&&!document.getElementById('splash')&&!modalOpen&&S.view==='home'){try{localStorage.setItem('ml_tour','1')}catch(e){}setTimeout(tourStart,1500)}
},3000);
document.addEventListener('click',e=>{
  const x=e.target.closest&&e.target.closest('[data-x]');if(!x)return;const a=x.dataset.x,d=x.dataset;
  if(a==='help')openHelp();
  else if(a==='tourgo')tourStart();
  else if(a==='tournext')tourShow(TR.i+1,1);else if(a==='tourprev')tourShow(TR.i-1,-1);else if(a==='tourskip')tourEnd();
  else if(a==='helpgo'){const k=d.k;closeModal();if(k.startsWith('v:'))goView(k.slice(2));else if(k==='wrapped')wrapOpen();else if(k==='party')openParty();else if(k==='dim')dimToggle(true);else if(k==='casetog')toggleCase()}
  else if(a==='casetog'){toggleCase()}
  else if(a==='heaty'){S.hy=(+(S.hy||new Date().getFullYear()))+(+d.d);render()}
  else if(a==='heatgo'){S.dmode='cal';S.cm=d.d.slice(0,7);goView('diary');window.scrollTo(0,0)}
});
document.addEventListener('change',e=>{
  const id=e.target.id,on=e.target.checked;
  if(id==='x9_glow'){GLOW9=on;try{localStorage.setItem('ml_glow9',on?'1':'0')}catch(er){}if(!on)document.querySelectorAll('.hglow9').forEach(n=>n.remove())}
  else if(id==='x9_case'){CASE9=on;try{localStorage.setItem('ml_case9',on?'1':'0')}catch(er){}document.body.classList.toggle('case9',on)}
});

/* ---------- adult category, hover gap, no hero glow ---------- */
{const st=document.createElement('style');st.textContent=`
.scroller{padding:26px 14px 30px!important;margin:-18px -14px -14px!important}
.adn{margin:18px 4%;background:var(--s2);border-left:4px solid #ff8000;border-radius:3px;padding:12px 16px;color:#bcd;line-height:1.6;font-size:13.5px}
`;document.head.appendChild(st)}
setInterval(()=>document.querySelectorAll('.hglow9').forEach(e=>e.remove()),1500);
const hideAdult9=()=>{try{return localStorage.getItem('ml_adulthide')!=='0'}catch(e){return true}};
{const _oa=openDetails;openDetails=function(id,a,b){if(!S.movies.find(x=>x.id===id)){const m=(S.adultMovies||[]).find(x=>x.id===id);if(m)S.movies.push(m)}_oa(id,a,b)}}
function adultV(){
  const L=(S.adultMovies||[]).slice().sort((a,b)=>a.title.localeCompare(b.title)),hide=hideAdult9();
  return bar9('Adult',`<button class="btn ${hide?'r':'g'} s" data-x="adulthide">Keep out of Home and Films: ${hide?'On':'Off'}</button><span style="color:#9ab;font-size:13px">${L.length} films</span>`)
   +`<div class="adn">Explicit films are collected here. A film lands here automatically when TMDB marks it as adult, and you can move any film yourself with <b>Move to Adult</b> on its page (or take one back out with <b>Remove from Adult</b>). With the switch above on, these films stay out of Home, Films, search, Stats and the other screens.</div>`
   +(L.length?`<div class="grid">${L.map(m=>card(m)).join('')}</div>`:'<div class="note" style="margin:24px 4%">Nothing here yet. Auto-detection needs your TMDB key and runs in the background after the app starts.</div>');
}
Object.assign(CV,{adult:adultV});
document.addEventListener('click',async e=>{
  const x=e.target.closest&&e.target.closest('[data-x]');if(!x)return;const a=x.dataset.x,d=x.dataset;
  if(a==='adulttog'){
    const m=S.movies.find(v=>v.id===d.id)||(S.adultMovies||[]).find(v=>v.id===d.id);if(!m)return;
    const r=await api('/api/adult',{id:d.id,value:!m.adult});if(r.error){toast(r.error);return}
    closeModal();await loadMovies();toast(m.adult?'Removed from Adult':'Moved to Adult');
  }else if(a==='adulthide'){try{localStorage.setItem('ml_adulthide',hideAdult9()?'0':'1')}catch(er){}await loadMovies();render()}
});
{const _ra=render;render=function(){if(hideAdult9()&&S.view!=='adult')S.movies=S.movies.filter(m=>!m.adult);_ra()}}

/* ---------- v9 wiring ---------- */
Object.assign(CV,{shelf:shelfV9,timeline:tlV9,bingo:bingoV9,hol:hlV9,emoji:emojiV9,badges:badgesV9,pick:pickV9,tourney:tnV9,reunion:ruV9});
document.addEventListener('click',e=>{
  const x=e.target.closest&&e.target.closest('[data-x]');if(!x)return;const a=x.dataset.x,d=x.dataset;
  if(a==='shelfsort'){S.shelfSort=S.shelfSort==='color'?'title':'color';render()}
  else if(a==='bnew'){try{localStorage.removeItem('ml_bingo')}catch(er){}render()}
  else if(a==='hlstart'){HL9.streak=0;HL9.over=false;if(!hlNew())toast('Needs a few films with posters and details.');render()}
  else if(a==='hlhi'){hlAns(true)}else if(a==='hllo'){hlAns(false)}
  else if(a==='hlnext'){hlNew(HL9.b);render()}
  else if(a==='emstart'){if(!emNew())toast('Needs at least 6 films with details.');render()}
  else if(a==='emans'){if(EM9.a!==null)return;EM9.a=+d.i;if(EM9.a===EM9.qs[EM9.i].a){EM9.sc++;snd('win')}render()}
  else if(a==='emnext'){EM9.a=null;EM9.i++;if(EM9.i>=EM9.qs.length){EM9.over=true;EM9.i=EM9.qs.length-1}render()}
  else if(a==='trophy')trophy(BD9.find(b=>b[0]===d.b));
  else if(a==='pk'){PK9[d.q]=d.v;render()}
  else if(a==='tnstart')tnStart();else if(a==='tnagain'){TN9.st=0;render()}
  else if(a==='tnpick'){if(e.detail===0&&!e.isTrusted)return;tnPick(+d.k)}
  else if(a==='rcnode'){RU9.co=RU9.co===d.n?'':d.n;render()}
  else if(a==='party')openParty();else if(a==='pstart')partyStart();
  else if(a==='pcancel'){clearInterval(PT9.t);const p=$('#party');if(p)p.remove()}
  else if(a==='dim')dimToggle(true);
});
document.addEventListener('change',e=>{
  const id=e.target.id,on=e.target.checked;
  if(id==='x9_mq'){MQ9=on;lset('ml_mq',on);document.body.classList.toggle('mqon',on)}
  else if(id==='x9_lbx'){LBX9=on;lset('ml_lbx',on);document.body.classList.toggle('lbx',on)}
  else if(id==='x9_flip'){FLIP9=on;lset('ml_flip',on)}
  else if(id==='x9_dust'){DUST9=on;lset('ml_dust',on)}
  else if(id==='x9_tod'){TOD9=on;lset('ml_tod',on);todApply()}
  else if(id==='x9_atm'){ATM9=on;lset('ml_atm',on)}
  else if(id==='rcsel'){RU9.sel=e.target.value.trim();RU9.co='';render()}
});
/* ===== v11 (Letterboxd): poster-style placeholders, TV badge, needs-attention list ===== */
{const st=document.createElement('style');st.textContent=`
select option,select optgroup{background-color:var(--s2,#1b1b2f);color:var(--ink,#f4f4fb)}
select option:checked{background-color:color-mix(in srgb,var(--ink,#fff) 18%,var(--s2,#1b1b2f));color:var(--ink,#fff)}
.fb{background:radial-gradient(130% 70% at 25% 0%,hsl(var(--h) 70% 48% / .55),transparent 62%),radial-gradient(90% 60% at 90% 100%,hsl(calc(var(--h) + 70) 70% 40% / .35),transparent 60%),linear-gradient(165deg,hsl(var(--h) 38% 22%),hsl(calc(var(--h) + 45) 45% 9%));flex-direction:column;gap:7px;font-family:Montserrat,system-ui,sans-serif;font-weight:800;text-transform:uppercase;letter-spacing:.07em;line-height:1.2;text-wrap:balance;text-shadow:0 2px 12px #0008;overflow:hidden}
.fb::before{content:"";position:absolute;inset:7px;border:1px solid #ffffff2a;border-radius:3px;pointer-events:none}
.fb::after{content:"";position:absolute;inset:0;background:repeating-linear-gradient(90deg,#0000 0 9px,#ffffff09 9px 10px);mix-blend-mode:overlay;pointer-events:none}
.fb .fy{display:block;font-style:normal;font-size:.72em;font-weight:600;letter-spacing:.22em;opacity:.7}
.fb .fa{position:absolute;left:50%;bottom:11px;translate:-50% 0;z-index:3;white-space:nowrap;font-size:10px;letter-spacing:.08em;font-weight:700;text-transform:uppercase;padding:5px 10px;border-radius:99px;background:#000a;border:1px solid #ffffff55;color:#fff;cursor:pointer;opacity:0;transition:opacity .2s,background .2s;text-shadow:none}
.fb .fa:hover{background:#ff8000;border-color:#ff8000}
.card:hover .fb .fa,.lbpost:hover .fb .fa{opacity:1}
@media(hover:none){.fb .fa{opacity:.9}}
.tvb{display:inline-block;font-size:9px;font-weight:800;letter-spacing:.12em;padding:2px 6px;border-radius:4px;background:#40bcf4;color:#04202e;vertical-align:middle}
.card .poster .tvb{position:absolute;left:8px;top:8px;z-index:4}
.otdd{font-size:12px;letter-spacing:.06em;color:#9ab;font-weight:600;margin-left:6px}
.otdb{position:absolute;left:8px;bottom:8px;z-index:4;font-size:10px;font-weight:800;letter-spacing:.05em;padding:3px 8px;border-radius:99px;background:#000c;color:#fff;pointer-events:none}.otdb.today{background:linear-gradient(90deg,#ff8000,#ffb066);color:#1a0f00}
.attnchip{display:flex;align-items:center;gap:10px;margin:14px 4% 0;padding:10px 16px;border-radius:12px;background:linear-gradient(90deg,#ff800026,#40bcf422);border:1px solid #ff800055;color:#ffd9b0;font-size:14px;cursor:pointer;width:fit-content}
.attnchip b{color:#fff;font-size:16px}.attnchip span{color:#40bcf4;font-weight:700}.attnchip:hover{border-color:#ff8000}
.at11w{padding:10px 4% 60px;display:grid;gap:10px;max-width:980px}
.at11{display:flex;align-items:center;gap:16px;padding:10px 14px;border-radius:12px;background:#ffffff0d;border:1px solid #ffffff14}
.at11 .atp{position:relative;flex:none;width:54px;aspect-ratio:2/3;border-radius:4px;overflow:hidden}
.at11 .atp img{position:absolute;inset:0;width:100%;height:100%;object-fit:cover}
.at11 .atp .fb{font-size:7px;padding:4px}.at11 .atp .fb::before{inset:3px}
.at11 .ati{flex:1;min-width:0;display:grid;gap:3px}.at11 .ati b{font-size:15px;color:#fff}.at11 .ati small{color:#8a93a6;font-size:11px;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}
.atw{width:fit-content;font-size:11px;font-weight:700;letter-spacing:.06em;padding:3px 9px;border-radius:99px;background:#ff80002e;color:#ffb066}
.atw.k-poster{background:#40bcf42e;color:#7fd3f7}.atw.k-wait{background:#ffffff1c;color:#bbb}
.ata{display:flex;gap:8px;flex:none}
`;document.head.appendChild(st)}
document.addEventListener('click',e=>{const b=e.target.closest('[data-pe]');if(b){e.preventDefault();e.stopPropagation();openPE(b.dataset.pe);return}
  const f=e.target.closest('[data-fix11]');if(f){e.preventDefault();e.stopPropagation();openDetails(f.dataset.fix11,true);return}
  const c=e.target.closest('[data-v11="attn"]');if(c)goView('attn')},true);
const attnList=()=>S.movies.map(m=>m.status==='notfound'?{m,why:'No TMDB match',k:'match'}:m.status==='error'?{m,why:'Details failed to load',k:'retry'}:m.status==='pending'?{m,why:'Still loading',k:'wait'}:!m.poster?{m,why:'No poster',k:'poster'}:null).filter(Boolean);
function attnV(){
  const L=attnList();
  const rows=L.map(({m,why,k})=>`<div class="at11" data-id="${m.id}"><div class="atp"><div class="fb" style="--h:${hue(m.title)}">${esc(m.title)}</div>${m.poster?`<img src="/img/p/${m.id}?v=${m.v}" alt="">`:''}</div>
   <div class="ati"><b>${esc(m.title)}</b><small>${esc(m.file||'')}</small><span class="atw k-${k}">${why}</span></div>
   <div class="ata">${k==='match'||k==='retry'?'<button class="btn s r" data-fix11="'+m.id+'">Fix match</button>':''}${k==='poster'?'<button class="btn s r" data-pe="'+m.id+'">Add poster</button><button class="btn s g" data-fix11="'+m.id+'">Fix match</button>':''}</div></div>`).join('');
  const retry=L.some(x=>x.k==='match'||x.k==='retry');
  return bar9('Needs attention',`<span style="color:#9ab;font-size:13px">${L.length?L.length+' title'+(L.length>1?'s':'')+' without a poster or a TMDB match. Series and miniseries are matched too.':'Everything is matched and has a poster.'}</span>${retry?'<button class="btn s g" data-act="retry" style="margin-left:12px">Retry all</button>':''}`)+`<div class="at11w">${rows||'<div class="hint" style="padding:40px 0">All good, nothing to fix.</div>'}</div>`;
}
Object.assign(CV,{attn:attnV});
X9.push(['v:attn','\u{1F6E0}\uFE0F','Needs attention','Titles with no poster or TMDB match, with one-click fixes']);
function otdDays(a,b){const A=new Date(2001,+a.slice(5,7)-1,+a.slice(8,10)),B=new Date(2001,+b.slice(5,7)-1,+b.slice(8,10));let d=Math.round((A-B)/864e5);if(d>182)d-=365;if(d<-182)d+=365;return d}
function homeOnThisDay(){
  if(S.view!=='home')return;const app=$('#app');if(!app||app.querySelector('.otd11'))return;
  const now=new Date(),y0=now.getFullYear(),md=String(now.getMonth()+1).padStart(2,'0')+'-'+String(now.getDate()).padStart(2,'0'),today=y0+'-'+md;
  const lib=S.movies.filter(m=>m.rd&&m.rd.length>=10);
  let rel=lib.filter(m=>m.rd.slice(5,10)===md).sort((a,b)=>a.rd.localeCompare(b.rd)),exact=rel.length>0;
  if(!rel.length)rel=lib.map(m=>({m,d:otdDays(m.rd.slice(0,10),today)})).filter(x=>Math.abs(x.d)<=7).sort((a,b)=>Math.abs(a.d)-Math.abs(b.d)||a.m.rd.localeCompare(b.m.rd)).slice(0,14).map(x=>x.m);
  const seen=[];S.movies.forEach(m=>(m.diary||[]).forEach(e=>{if((e.d||'').slice(5,10)===md&&+e.d.slice(0,4)<y0)seen.push({m,y:+e.d.slice(0,4)})}));
  seen.sort((a,b)=>b.y-a.y);
  const lab=now.getDate()+' '+MFULL[now.getMonth()].charAt(0)+MFULL[now.getMonth()].slice(1).toLowerCase();
  let html='';
  if(rel.length)html+=rowHtml(exact?'On this day':'Around this date in film',rel,0,`<small class="otdd">${exact?'Released on '+lab:'Released within a week of '+lab}</small>`).replace('<section class="row"','<section class="row otd11" data-otd="rel"');
  if(seen.length){const u=[...new Map(seen.map(x=>[x.m.id,x.m])).values()];html+=rowHtml('You watched on this day',u,0,`<small class="otdd">${lab}, in earlier years</small>`).replace('<section class="row"','<section class="row otd11" data-otd="seen"')}
  if(!html)return;
  const r=app.querySelector('.row');if(!r)return;r.insertAdjacentHTML('beforebegin',html);
  app.querySelectorAll('.otd11[data-otd=rel] .card').forEach(c=>{const m=S.movies.find(x=>x.id===c.dataset.id);if(!m||!m.rd)return;const yrs=y0-+m.rd.slice(0,4),same=m.rd.slice(5,10)===md,dd=otdDays(m.rd.slice(0,10),today);
    const t=same?(yrs>0?yrs+' yr'+(yrs===1?'':'s')+' ago today':'Released today'):(dd>0?'in '+dd+' day'+(dd===1?'':'s'):Math.abs(dd)+' day'+(dd===-1?'':'s')+' ago');
    const ps=c.querySelector('.poster');if(ps)ps.insertAdjacentHTML('beforeend',`<span class="otdb${same?' today':''}">${t}</span>`)});
  app.querySelectorAll('.otd11[data-otd=seen] .card').forEach(c=>{const x=seen.find(z=>z.m.id===c.dataset.id);const ps=c.querySelector('.poster');if(x&&ps){const yrs=y0-x.y;ps.insertAdjacentHTML('beforeend',`<span class="otdb">${yrs} yr${yrs===1?'':'s'} ago</span>`)}});
}
function homeChip(){
  if(S.view!=='home')return;const n=attnList().filter(x=>x.k!=='wait').length,app=$('#app');
  if(!app||!n||app.querySelector('.attnchip'))return;const r=app.querySelector('.row');
  if(r)r.insertAdjacentHTML('beforebegin',`<div class="attnchip" data-v11="attn"><b>${n}</b> title${n>1?'s':''} need${n>1?'':'s'} attention <span>Fix now &rsaquo;</span></div>`);
}
const _r11=render;render=function(){_r11();try{homeChip();homeOnThisDay()}catch(e){console.error(e)}};

/* ===== v11 (Letterboxd): goals, one-click backups, cinematic Recap, page transitions ===== */
{const st=document.createElement('style');
let rowDelays='';for(let i=1;i<=10;i++)rowDelays+=`#app.pgin>*:nth-child(${i}){animation-delay:${(i-1)*55}ms}`;
st.textContent=`
/* goals */
#pcm .gring{flex:none;overflow:visible}#pcm.g11{padding:5px 16px 5px 6px}
.gm11 .gmr{position:relative;width:150px;margin:6px auto 12px}.gm11 .gmc{position:absolute;inset:0;display:grid;place-content:center;text-align:center}
.gm11 .gmc b{font-size:34px;color:#fff;letter-spacing:-.02em}.gm11 .gmc small{color:#9ab;font-size:11px;max-width:110px}
.gm11 .gr-f{transition:stroke-dashoffset 1.2s cubic-bezier(.2,.9,.2,1)}
.gm11 .frow{display:flex;gap:12px;align-items:center;margin:10px 0}.gm11 .frow label{flex:1}.gm11 .frow .in2{width:110px;flex:none}
.bk11{display:grid;gap:6px;margin:6px 0 14px}.bk11r{display:flex;align-items:center;gap:12px;padding:8px 12px;border-radius:10px;background:#ffffff0d}
.bk11r span{flex:1;color:#dde}.bk11r i{font-style:normal;color:#9ab;font-size:12px;margin-left:6px}.bk11r small{color:#8a93a6}
/* cinematic Recap */
.wrh{isolation:isolate}
.wrh>.wrh-sc{position:absolute;inset:-8%;z-index:1;background-position:center;background-size:cover;mix-blend-mode:luminosity;opacity:0;animation:rhk11 24s linear infinite;pointer-events:none}
@keyframes rhk11{0%{opacity:0;transform:scale(1.02)}6%{opacity:.5}30%{opacity:.5}38%{opacity:0;transform:scale(1.14) translate(1.5%,-1%)}100%{opacity:0;transform:scale(1.14)}}
.wrh>.wrh-vg{position:absolute;inset:0;z-index:1;pointer-events:none;background:linear-gradient(90deg,#0009 0,#0003 55%,transparent 100%),linear-gradient(0deg,#0007 0,transparent 40%)}
.wrh h2{text-shadow:0 4px 30px #0008}
.rvx{opacity:0;transform:translateY(30px) scale(.985);transition:opacity .75s ease,transform .8s cubic-bezier(.2,.9,.2,1);transition-delay:var(--d,0ms)}
.rvx.in{opacity:1;transform:none}
.mbars.rvx .mb i{transform:scaleY(0);transform-origin:bottom;transition:transform .95s cubic-bezier(.2,.9,.2,1) calc(var(--d,0ms) + 200ms)}
.mbars.rvx.in .mb i{transform:none}.mbars.rvx .mb:nth-child(2n) i{transition-delay:calc(var(--d,0ms) + 280ms)}.mbars.rvx .mb:nth-child(3n) i{transition-delay:calc(var(--d,0ms) + 360ms)}
.br.rvx .t i{transform:scaleX(0);transform-origin:left;transition:transform .9s cubic-bezier(.2,.9,.2,1) calc(var(--d,0ms) + 150ms)}.br.rvx.in .t i{transform:none}
.rbox.rvx{transition-duration:.6s,.7s}
.pgrid2 img.rvx{transform:scale(.7);transition-duration:.5s,.6s}.pgrid2 img.rvx.in{transform:none}
@media (prefers-reduced-motion:reduce){.rvx,.rvx *{transition:none!important;opacity:1!important;transform:none!important}.wrh>.wrh-sc{animation:none;opacity:.35}}
/* page transitions + loading shimmer */
@keyframes rowin11{from{opacity:0;transform:translateY(24px)}}
#app.pgin>.row,#app.pgin>section{animation:rowin11 .6s cubic-bezier(.2,.9,.2,1) both}
${rowDelays}
#pgleak11{position:fixed;left:0;right:0;top:54px;height:3px;z-index:60;pointer-events:none;background:linear-gradient(90deg,transparent,#ff8000 25%,#00e054 55%,#40bcf4 80%,transparent);transform:scaleX(0);transform-origin:left;opacity:0}
#pgleak11.go{animation:pgleak11 .75s cubic-bezier(.4,0,.2,1)}
@keyframes pgleak11{0%{transform:scaleX(0);opacity:1;transform-origin:left}60%{transform:scaleX(1);opacity:1;transform-origin:left}61%{transform-origin:right}100%{transform:scaleX(0);opacity:0;transform-origin:right}}
.poster:has(img:not(.ld)) .fb::after{background:linear-gradient(100deg,transparent 30%,#ffffff26 50%,transparent 70%);background-size:220% 100%;animation:shm11 1.4s linear infinite;mix-blend-mode:normal}
@keyframes shm11{from{background-position:130% 0}to{background-position:-130% 0}}
@media (prefers-reduced-motion:reduce){#app.pgin>.row,#app.pgin>section{animation:none}.poster:has(img:not(.ld)) .fb::after{animation:none}}
`;document.head.appendChild(st)}

/* ---- one-click backups ---- */
backupBody=function(){
  setTimeout(bk11Load,0);
  return `<div class="hint">Letterboxd saves a copy of your diary, ratings, likes, watched list, My List, notes, lists and goals automatically every day (the newest 14 are kept), and you can save one yourself with a single click. Restoring adds to what you have now, so nothing gets duplicated.</div>
   <div class="acts" style="margin-bottom:12px"><button class="btn s r" data-b11="now">Back up now</button><a class="btn s g" href="/api/export" download="letterboxd-backup.json">Download a copy</a><a class="btn s g" href="/api/export/letterboxd" download="letterboxd-import.csv">Export to Letterboxd (CSV)</a><button class="btn s g" data-x="lbclear">Remove all films not on this PC</button></div>
   <div class="hint" id="bk11dir"></div><div class="bk11" id="bk11"><div class="hint">Loading backups...</div></div>
   <label class="drop"><input type="file" id="bkfile" accept=".json,application/json" hidden>Click to choose a backup file from your PC to restore</label>`;
};
async function bk11Load(){
  const box=$('#bk11');if(!box)return;let r;try{r=await api('/api/backup/list')}catch(e){box.innerHTML='<div class="hint">Could not load the backup list.</div>';return}
  const d=$('#bk11dir');if(d)d.textContent='Saved in: '+r.dir;
  box.innerHTML=(r.files||[]).length?r.files.slice(0,12).map(f=>`<div class="bk11r"><span><b>${esc(f.time)}</b><i>${f.auto?'automatic':'manual'}</i></span><small>${Math.max(1,Math.round(f.size/1024))} KB</small><button class="btn s g" data-b11="restore" data-name="${esc(f.name)}">Restore</button></div>`).join(''):'<div class="hint">No backups yet. Click "Back up now".</div>';
}
document.addEventListener('click',async e=>{
  const b=e.target.closest('[data-b11]');if(!b)return;
  if(b.dataset.b11==='now'){b.disabled=true;const r=await api('/api/backup/now',{});b.disabled=false;if(r.error)toast(r.error);else{toast('Backed up. '+r.name);bk11Load()}}
  else if(b.dataset.b11==='restore'){if(!confirm('Restore this backup? It is added to what you have now.'))return;
    const r=await api('/api/backup/restore',{name:b.dataset.name});if(r.error)toast(r.error);else{await loadMovies();toast('Restored '+r.matched+' film'+(r.matched===1?'':'s')+(r.diary?', '+r.diary+' diary entries':''))}}
});

/* ---- cinematic Recap: backdrop slideshow in the banner, sections reveal as you scroll ---- */
let RVO11=null;
function recapFx(){
  if(S.view!=='recap')return;const app=$('#app');if(!app)return;
  const y=String(S.ry||($('#ryear')||{}).value||new Date().getFullYear());
  recapBuild(app,y);
  const rc=app.querySelector('.rc');if(!rc)return;
  if(RVO11)RVO11.disconnect();
  const items=[];let k=0;
  [...rc.children].forEach(c=>{
    if(c.classList.contains('rbig')||c.classList.contains('pgrid2')){[...c.children].forEach((x,i)=>{x.style.setProperty('--d',Math.min(i*70,700)+'ms');items.push(x)})}
    else{c.style.setProperty('--d',(c.classList.contains('br')?(k++%8)*50:0)+'ms');items.push(c)}
  });
  items.forEach(x=>x.classList.add('rvx'));
  if(!('IntersectionObserver' in window)){items.forEach(x=>x.classList.add('in'));return}
  RVO11=new IntersectionObserver(es=>es.forEach(en=>{if(!en.isIntersecting)return;const x=en.target;x.classList.add('in');RVO11.unobserve(x);
    if(x.classList.contains('rbox')){const b=x.querySelector('b');if(b&&/^\d+$/.test(b.textContent.trim())){const to=+b.textContent,t0=performance.now();(function f(t){const p=Math.min(1,(t-t0)/900);b.textContent=Math.round(to*(1-Math.pow(1-p,3)));if(p<1)requestAnimationFrame(f)})(t0)}}
  }),{threshold:.12,rootMargin:'0px 0px -6% 0px'});
  items.forEach(x=>RVO11.observe(x));
}
/* ---- page change sweep ---- */
{const lk=document.createElement('div');lk.id='pgleak11';document.body.appendChild(lk);
 const app=$('#app');if(app)new MutationObserver(()=>{if(app.classList.contains('pgin')){lk.classList.remove('go');void lk.offsetWidth;lk.classList.add('go')}}).observe(app,{attributes:true,attributeFilter:['class']})}
const _r11b=render;render=function(){_r11b();try{const on=S.view==='recap';document.body.classList.toggle('rc11on',on);if(on){rcRail();recapFx();rcRailUpdate()}else rcStopPlay()}catch(e){console.error(e)}};

/* ===== v12 (Letterboxd): Recap you can play with ===== */
{const st=document.createElement('style');st.textContent=`
body.rc11on #app{position:relative;z-index:1}
#rcscene{position:fixed;inset:0;z-index:0;pointer-events:none;display:none;overflow:hidden}body.rc11on #rcscene{display:block}
#rcscene .rcs{position:absolute;inset:-4%;background-position:center;background-size:cover;opacity:0;filter:grayscale(.85);transition:opacity 1.5s ease;animation:rckb 46s ease-in-out infinite alternate;will-change:transform,opacity}
#rcscene .rcs.on{opacity:.24}#rcscene .rcs.pz{filter:grayscale(.6) blur(14px)}
@keyframes rckb{from{transform:scale(1.02)}to{transform:scale(1.16) translate(-1.5%,1%)}}
#rcscene .rcsv{position:absolute;inset:0;background:radial-gradient(1100px 650px at 78% -5%,color-mix(in srgb,var(--rc1,#8a5cff) 34%,transparent),transparent 70%),radial-gradient(900px 600px at 5% 105%,color-mix(in srgb,var(--rc2,#40bcf4) 22%,transparent),transparent 70%),linear-gradient(180deg,#06060dcc,#06060df2)}
body.rcl #rcscene .rcs{animation:none;filter:none}
.rc .rsec{display:flex;align-items:center;flex-wrap:wrap;gap:6px 12px}.rc .rsec small{font-size:11px;letter-spacing:.08em;color:#8a93a6;text-transform:none;font-weight:500}
.chap11{margin-left:auto;font:inherit;font-size:10.5px;letter-spacing:.1em;text-transform:uppercase;font-weight:800;padding:6px 12px;border-radius:99px;border:1px solid #ffffff3a;background:#ffffff0a;color:#cfd6e4;cursor:pointer;transition:background .2s,border-color .2s}
.chap11:hover{background:#ffffff22;border-color:#fff}.chap11+.chap11{margin-left:0}
/* clickable bits */
.mb[data-rcm],.br[data-rcg],.rch .b,.rcsr i,.rcsc i,.rcleg span{cursor:pointer}
.mb[data-rcm]:hover i{filter:brightness(1.25)}.br[data-rcg]:hover{background:#ffffff0d}
.mb.act i{outline:2px solid #fff;outline-offset:2px}.br.act{background:#ffffff14;box-shadow:inset 3px 0 0 var(--rcacc,#ff8000)}
/* scrubber */
.rcscr{padding:16px 18px 18px;border-radius:18px;background:#ffffff0b;border:1px solid #ffffff14;backdrop-filter:blur(8px)}
.rcscr-top{display:flex;align-items:center;gap:14px;flex-wrap:wrap;margin-bottom:12px}
.rcplay{font:inherit;font-weight:800;font-size:12px;letter-spacing:.08em;text-transform:uppercase;padding:9px 16px;border-radius:99px;border:0;background:#fff;color:#14181c;cursor:pointer}
.rcdate{font-size:22px;letter-spacing:-.01em;color:#fff;min-width:150px}.rccnt{color:#9ab;font-size:13px}
.rcscr-track{position:relative;height:54px;border-radius:12px;cursor:ew-resize;touch-action:none;outline:none;user-select:none}
.rcscr-track:focus-visible{box-shadow:0 0 0 2px #40bcf4}
.rcscr-strip{position:absolute;inset:0 0 18px;display:flex;border-radius:10px;overflow:hidden;background:#ffffff0a}.rcscr-strip i{flex:1;min-width:0}
.rcscr-fill{position:absolute;left:0;top:0;height:calc(100% - 18px);width:0;border-radius:10px 0 0 10px;background:linear-gradient(90deg,#ffffff00,#ffffff1c);pointer-events:none}
.rcscr-handle{position:absolute;top:-4px;height:calc(100% - 10px);width:4px;margin-left:-2px;border-radius:4px;background:#fff;box-shadow:0 0 14px #fffa;pointer-events:none}
.rcscr-handle::after{content:"";position:absolute;left:50%;top:-6px;width:14px;height:14px;margin-left:-7px;border-radius:50%;background:#fff}
.rcscr-months{position:absolute;left:0;right:0;bottom:0;display:flex;pointer-events:none}.rcscr-months span{font-size:10px;letter-spacing:.12em;color:#8a93a6;font-weight:700}
.rcscr-films{display:flex;align-items:flex-end;gap:12px;flex-wrap:wrap;min-height:128px;margin-top:14px}
.rcsl{width:100%;font-size:11px;letter-spacing:.14em;text-transform:uppercase;color:#9ab;font-weight:700}.rcsnone{color:#8a93a6;font-size:14px;padding:30px 0}
.rcsf{width:78px;cursor:pointer;animation:rcpop .5s cubic-bezier(.2,.9,.2,1) both;animation-delay:calc(var(--j)*80ms)}.rcsf img,.rcsf .fb{width:100%;aspect-ratio:2/3;object-fit:cover;border-radius:6px;display:block;position:relative;font-size:8px}
.rcsf .fb{position:relative;aspect-ratio:2/3}.rcsf span{display:block;margin-top:5px;font-size:11px;line-height:1.2;color:#cfd6e4;overflow:hidden;display:-webkit-box;-webkit-line-clamp:2;-webkit-box-orient:vertical}
@keyframes rcpop{from{opacity:0;transform:translateY(18px) scale(.85)}to{opacity:1;transform:none}}
/* strip */
.rcstrip .rcbox{position:relative;border-radius:14px;overflow:hidden;background:#ffffff0a;height:clamp(90px,16vh,150px)}
.rcstrip .rcglow{position:absolute;inset:0;display:flex;filter:blur(8px) saturate(1.6);opacity:.9}.rcstrip .rcglow i{flex:1;min-width:0}
.rcstrip .rcsr{position:absolute;inset:0;display:flex}.rcstrip .rcsr i{flex:1;min-width:0}.rcstrip .rcsr i[data-rcd]:hover{outline:2px solid #fff;outline-offset:-2px;z-index:2}.rcsr i.act{outline:2px solid #fff;outline-offset:-2px}
.rcmo{display:flex;margin-top:6px}.rcmo span{font-size:10px;letter-spacing:.12em;color:#8a93a6;font-weight:700}
.rcleg{display:flex;flex-wrap:wrap;gap:8px 14px;margin:12px 0 4px}.rcleg span{display:inline-flex;align-items:center;gap:7px;font-size:13px;color:#dde;padding:4px 10px;border-radius:99px;border:1px solid transparent}.rcleg span:hover{border-color:#ffffff44}.rcleg span.act{border-color:#fff;background:#ffffff14}.rcleg i{width:11px;height:11px;border-radius:50%}.rcleg small{color:#8a93a6}
/* stacked genres by month */
.rcsc-cols{display:flex;align-items:flex-end;gap:8px;height:240px;padding-top:8px}
.rcsc{flex:1;min-width:0;height:100%;display:flex;flex-direction:column;justify-content:flex-end;align-items:center;gap:6px}.rcsc .stk{width:100%;display:flex;flex-direction:column-reverse;border-radius:6px 6px 3px 3px;overflow:hidden;transform-origin:bottom}
.rcsc .stk i{display:block;min-height:3px;border-top:1px solid #0006;transition:filter .15s}.rcsc .stk i:hover{filter:brightness(1.35)}.rcsc i.act{outline:2px solid #fff;outline-offset:-2px}
.rcsc span{font-size:10px;letter-spacing:.1em;color:#8a93a6;font-weight:700}.rcsc.act span{color:#fff}
.rcstk.rvx .stk{transform:scaleY(0);transition:transform .9s cubic-bezier(.2,.9,.2,1) calc(var(--d,0ms) + 200ms)}.rcstk.rvx.in .stk{transform:none}
/* ratings + scatter */
.rch{display:flex;align-items:flex-end;gap:8px;height:190px;max-width:640px}
.rch .b{flex:1;height:100%;display:flex;flex-direction:column;justify-content:flex-end;align-items:center;gap:6px;border-radius:8px}
.rch .b i{display:block;width:100%;height:var(--h);min-height:4px;border-radius:8px 8px 3px 3px;background:linear-gradient(180deg,#ffcf5a,#ff8000);transform-origin:bottom;transition:transform .9s cubic-bezier(.2,.9,.2,1) calc(var(--j)*60ms)}
.rch .b em{font-style:normal;font-size:12px;color:#dde;min-height:16px}.rch .b span{font-size:11px;color:#8a93a6;font-weight:700}.rch .b.act i{outline:2px solid #fff;outline-offset:2px}.rch .b:hover i{filter:brightness(1.2)}
.rchw.rvx .b i{transform:scaleY(0)}.rchw.rvx.in .b i{transform:none}
.rcsca{width:100%;max-width:820px;height:auto;display:block}.rcsca .gl{stroke:#ffffff14}.rcsca text{fill:#8a93a6;font-size:11px;font-weight:600}
.rcsca circle.d{cursor:pointer;stroke:#0008;stroke-width:1.5;opacity:.9;transition:r .15s;animation:rcdot .6s both;animation-delay:calc(var(--j)*14ms)}.rcsca circle.d:hover{r:10;stroke:#fff}@keyframes rcdot{from{opacity:0;transform:scale(0)}}
.rcsca circle.d{transform-box:fill-box;transform-origin:center}
.rcnote{color:#9ab;font-size:13px;margin-top:6px}
/* grid + toolbar */
.rcbar{display:flex;align-items:center;gap:10px 16px;flex-wrap:wrap;margin:6px 0 14px}.rcchips{display:flex;gap:8px;flex-wrap:wrap;align-items:center;min-height:30px;flex:1}
.rcchip{font:inherit;font-size:12px;font-weight:700;padding:6px 12px;border-radius:99px;border:1px solid #ffffff55;background:#ffffff14;color:#fff;cursor:pointer}.rcchip.clr{background:transparent;border-style:dashed;color:#cfd6e4}.rcchip:hover{background:#ffffff30}
.rchint{color:#8a93a6;font-size:13px}.rcsort{display:flex;align-items:center;gap:6px;font-size:11px;letter-spacing:.1em;text-transform:uppercase;color:#8a93a6}
.rcsort button{font:inherit;font-size:11px;letter-spacing:.1em;text-transform:uppercase;font-weight:800;padding:6px 12px;border-radius:99px;border:1px solid #ffffff2a;background:transparent;color:#cfd6e4;cursor:pointer}.rcsort button.on{background:#fff;color:#14181c;border-color:#fff}
.rcsur{font:inherit;font-size:12px;font-weight:800;padding:8px 16px;border-radius:99px;border:0;background:linear-gradient(90deg,#ff8000,#ffb066);color:#1a0f00;cursor:pointer}
.rcgrid{display:grid;grid-template-columns:repeat(auto-fill,minmax(108px,1fr));gap:14px;perspective:900px}
.rcp{position:relative;aspect-ratio:2/3;border-radius:6px;cursor:pointer;transition:transform .18s ease-out,box-shadow .18s,opacity .4s;transform-style:preserve-3d;will-change:transform}
.rcp img{position:absolute;inset:0;width:100%;height:100%;object-fit:cover;border-radius:6px;display:block}.rcp .fb{border-radius:6px;font-size:11px}
.rcp:hover{box-shadow:0 18px 34px #000b;z-index:3}.rcp.pop{animation:rcpop .5s cubic-bezier(.2,.9,.2,1) both;animation-delay:calc(var(--i)*22ms)}
.rcgrid.spot .rcp:not(.pick){opacity:.28}.rcp.pick{z-index:4;transform:scale(1.14);box-shadow:0 0 0 3px #fff,0 0 40px #fffa;animation:rcpick 1s ease-in-out infinite alternate}@keyframes rcpick{to{box-shadow:0 0 0 3px #ff8000,0 0 60px #ff8000aa}}
.rcempty{grid-column:1/-1;color:#8a93a6;padding:40px 0;text-align:center}
#rcgh{scroll-margin-top:90px}
/* side rail */
#rcrail{position:fixed;right:14px;top:50%;transform:translateY(-50%);z-index:40;display:none;flex-direction:column;gap:7px;padding:10px 7px;border-radius:99px;background:#00000066;backdrop-filter:blur(8px);border:1px solid #ffffff14}
body.rc11on #rcrail{display:flex}@media(max-width:900px){body.rc11on #rcrail{display:none}}
#rcrail button{all:unset;position:relative;display:flex;align-items:center;justify-content:center;width:18px;height:18px;cursor:pointer}
#rcrail button i{width:9px;height:9px;border-radius:50%;border:2px solid #ffffff55;transition:all .25s}#rcrail button span{position:absolute;right:26px;font-size:10px;font-weight:800;letter-spacing:.08em;color:#cfd6e4;opacity:0;transition:opacity .15s;background:#000a;padding:2px 7px;border-radius:6px;white-space:nowrap}
#rcrail button:hover span{opacity:1}#rcrail button.on i{background:linear-gradient(135deg,#ff8000,#00e054,#40bcf4);border-color:transparent;transform:scale(1.15)}#rcrail button.act i{box-shadow:0 0 0 3px #fff}
/* poster wall header */
.wrh .rcw{position:absolute;inset:0;z-index:1;overflow:hidden;pointer-events:none}
.wrh .rcwi{position:absolute;inset:-35% -12%;display:flex;gap:10px;transform:perspective(1100px) rotateX(20deg) rotateZ(-10deg) scale(1.08);opacity:.55}
.wrh .rcwc{flex:1;min-width:0;will-change:transform;animation:rcwc var(--d,50s) linear infinite var(--o,normal)}.wrh .rcwc img{display:block;width:100%;aspect-ratio:2/3;object-fit:cover;border-radius:6px;margin-bottom:10px}
@keyframes rcwc{to{transform:translateY(-50%)}}
body.rcl .wrh .rcwc{animation:none}
@media (prefers-reduced-motion:reduce){#rcscene .rcs,.wrh .rcwc,.rcp.pop,.rcsf{animation:none}.rcp,.rcsc .stk,.rch .b i{transition:none}}
`;document.head.appendChild(st)}

const RC={y:'',f:{m:null,g:null,r:null,d:null},sort:'date',pos:null,raf:0,D:null,obs:null,scn:'',lite:undefined,drag:false};
window.RC=RC;window.rcApply=(a,b)=>rcApply(a,b);
const MSH=['JAN','FEB','MAR','APR','MAY','JUN','JUL','AUG','SEP','OCT','NOV','DEC'],MFN=['January','February','March','April','May','June','July','August','September','October','November','December'],DSH=['Sun','Mon','Tue','Wed','Thu','Fri','Sat'];
const rcTop=a=>[...a].sort((x,y)=>(y.my_rating||0)-(x.my_rating||0)||(y.rating||0)-(x.rating||0))[0];
const rcPic=m=>m.poster?`<img loading="lazy" src="/img/p/${m.id}?v=${m.v}" alt="">`:`<div class="fb" style="--h:${hue(m.title)}">${esc(m.title)}</div>`;
const rcDay=d=>{const t=new Date(d+'T12:00:00');return DSH[t.getDay()]+' '+t.getDate()+' '+MFN[t.getMonth()].slice(0,3)};
function rcData(y){
  const ST=dayStrip(y),E=ST.E,ents={},first={};
  E.forEach(e=>{(ents[e.m.id]=ents[e.m.id]||[]).push(e);if(!first[e.m.id]||e.d<first[e.m.id])first[e.m.id]=e.d});
  const films=[...new Map(E.map(e=>[e.m.id,e.m])).values()];
  return {y,ST,E,ents,first,films};
}

/* ---- the page scene: backdrop of whatever you are looking at, tinted with its dominant colour ---- */
function rcScene(m){
  if(!m)return;
  const src=m.backdrop?`/img/b/${m.id}?v=${m.v}`:(m.poster?`/img/p/${m.id}?v=${m.v}`:'');if(!src||RC.scn===src)return;RC.scn=src;
  let el=document.getElementById('rcscene');
  if(!el){document.body.insertAdjacentHTML('afterbegin','<div id="rcscene"><div class="rcs a"></div><div class="rcs b"></div><div class="rcsv"></div></div>');el=document.getElementById('rcscene')}
  const a=el.querySelector('.rcs.a'),b=el.querySelector('.rcs.b'),flip=el.classList.contains('flip'),back=flip?a:b,front=flip?b:a;
  back.style.backgroundImage=`url("${src}")`;back.classList.toggle('pz',!m.backdrop);back.classList.add('on');front.classList.remove('on');el.classList.toggle('flip');
  if(typeof colorOf==='function')colorOf(m).then(c=>{if(!c||RC.scn!==src)return;el.style.setProperty('--rc1',c.accent);el.style.setProperty('--rc2',c.accent2||c.accent);document.documentElement.style.setProperty('--rcacc',c.accent)}).catch(()=>{});
}
function rcLite(){
  if(RC.lite!==undefined)return;let last=0,t0=0,skip=5;const ds=[];
  const mon=t=>{if(S.view!=='recap'){return}if(!t0)t0=t;if(last){const d=t-last;if(skip>0)skip--;else if(d<500)ds.push(d)}last=t;
    if(ds.length>=24||(t-t0>2600&&ds.length>=8)){if(RC.lite!==undefined)return;ds.sort((a,b)=>a-b);RC.lite=ds[ds.length>>1]>34;document.body.classList.toggle('rcl',RC.lite);return}requestAnimationFrame(mon)};
  requestAnimationFrame(mon);
}

/* ---- filters shared by every chart ---- */
function rcFilterFilms(D){
  const f=RC.f;
  return D.films.filter(m=>{const en=D.ents[m.id]||[];
    if(f.m!==null&&!en.some(e=>+e.d.slice(5,7)-1===f.m))return false;
    if(f.d&&!en.some(e=>e.d===f.d))return false;
    if(f.g&&!(m.genres||[]).includes(f.g))return false;
    if(f.r!==null&&m.my_rating!==f.r)return false;
    return true});
}
function rcSortFilms(a,D){
  const arr=[...a],k=RC.sort;
  if(k==='rating')arr.sort((x,y)=>(y.my_rating||0)-(x.my_rating||0)||(y.rating||0)-(x.rating||0));
  else if(k==='runtime')arr.sort((x,y)=>(y.runtime||0)-(x.runtime||0));
  else arr.sort((x,y)=>(D.first[x.id]||'').localeCompare(D.first[y.id]||''));
  return arr;
}
function rcMark(){
  const f=RC.f,app=$('#app');if(!app)return;
  app.querySelectorAll('.mb[data-rcm]').forEach(e=>e.classList.toggle('act',f.m!==null&&+e.dataset.rcm===f.m));
  app.querySelectorAll('.br[data-rcg]').forEach(e=>e.classList.toggle('act',f.g===e.dataset.rcg));
  app.querySelectorAll('.rcsc').forEach(e=>e.classList.toggle('act',f.m!==null&&+e.dataset.rcm===f.m));
  app.querySelectorAll('.rcsc i[data-rcg]').forEach(e=>e.classList.toggle('act',f.g===e.dataset.rcg&&(f.m===null||+e.dataset.rcm===f.m)&&(f.g!==null)));
  app.querySelectorAll('.rcleg span[data-rcg]').forEach(e=>e.classList.toggle('act',f.g===e.dataset.rcg));
  app.querySelectorAll('.rch .b').forEach(e=>e.classList.toggle('act',f.r!==null&&+e.dataset.rcr===f.r));
  app.querySelectorAll('.rcsr i[data-rcd]').forEach(e=>e.classList.toggle('act',f.d===e.dataset.rcd));
  document.querySelectorAll('#rcrail button').forEach(b=>b.classList.toggle('act',f.m!==null&&+b.dataset.rcm===f.m));
}
function rcRenderGrid(D,pop){
  const g=document.getElementById('rcgrid');if(!g)return;const f=RC.f;
  const L=rcSortFilms(rcFilterFilms(D),D);
  g.classList.remove('spot');
  g.innerHTML=L.length?L.map((m,i)=>`<div class="rcp${pop?' pop':''}" data-info="${m.id}" title="${esc(m.title)}" style="--i:${Math.min(i,36)}">${rcPic(m)}</div>`).join(''):'<div class="rcempty">Nothing matches that. Try clearing a filter.</div>';
  const chips=[];if(f.m!==null)chips.push(['m',MFN[f.m]]);if(f.d)chips.push(['d',rcDay(f.d)]);if(f.g)chips.push(['g',f.g]);if(f.r!==null)chips.push(['r',f.r+(f.r===1?' star':' stars')]);
  const c=document.getElementById('rcchips');
  if(c)c.innerHTML=chips.length?chips.map(x=>`<button class="rcchip" data-rcx="${x[0]}">${esc(x[1])} &times;</button>`).join('')+'<button class="rcchip clr" data-rcx="all">Clear all</button>':'<span class="rchint">Click a bar, a stripe or a dot to filter the films below.</span>';
  const n=document.getElementById('rccount');if(n)n.textContent=L.length+(L.length===D.films.length?'':' of '+D.films.length)+' film'+(L.length===1?'':'s');
  document.querySelectorAll('.rcsort button').forEach(b=>b.classList.toggle('on',b.dataset.rcs===RC.sort));
}
function rcApply(pop,scroll){
  if(!RC.D)return;rcMark();rcRenderGrid(RC.D,pop);
  if(scroll){const h=document.getElementById('rcgh');if(h)h.scrollIntoView({behavior:'smooth',block:'start'})}
}

/* ---- the year scrubber ---- */
function rcStopPlay(){if(RC.raf)cancelAnimationFrame(RC.raf);RC.raf=0;const b=document.querySelector('.rcplay');if(b)b.innerHTML='&#9654; Replay'}
function rcScrub(D,box){
  const n=D.ST.days,cells=D.ST.cells,watched=cells.filter(c=>c.ms.length).map(c=>c.i);if(!watched.length)return;
  const track=box.querySelector('.rcscr-track'),handle=box.querySelector('.rcscr-handle'),fill=box.querySelector('.rcscr-fill'),dateEl=box.querySelector('.rcdate'),cntEl=box.querySelector('.rccnt'),filmsEl=box.querySelector('.rcscr-films'),btn=box.querySelector('.rcplay');
  let shown=-2;
  const setPos=v=>{
    const i=Math.max(0,Math.min(n-1,Math.round(v)));RC.pos=i;const pc=(i/(n-1)*100)+'%';handle.style.left=pc;fill.style.width=pc;
    let k=i;while(k>=0&&!cells[k].ms.length)k--;
    const seen=new Set();for(let j=0;j<=i;j++)cells[j].ms.forEach(m=>seen.add(m.id));
    dateEl.textContent=rcDay(cells[i].d);cntEl.textContent=seen.size+' film'+(seen.size===1?'':'s')+' so far';
    if(k!==shown){shown=k;
      if(k<0)filmsEl.innerHTML='<div class="rcsnone">Nothing watched yet. Drag to the right.</div>';
      else{const ms=[...new Map(cells[k].ms.map(m=>[m.id,m])).values()].slice(0,6);
        filmsEl.innerHTML='<div class="rcsl"></div>'+ms.map((m,j)=>`<div class="rcsf" data-info="${m.id}" style="--j:${j}">${rcPic(m)}<span>${esc(m.title)}</span></div>`).join('');rcScene(rcTop(ms))}}
    const lab=filmsEl.querySelector('.rcsl');if(lab&&k>=0)lab.textContent=k===i?'Watched on this day':'Last watched '+rcDay(cells[k].d);
  };
  const idxAt=ev=>{const r=track.getBoundingClientRect();return (ev.clientX-r.left)/Math.max(1,r.width)*(n-1)};
  track.addEventListener('pointerdown',ev=>{rcStopPlay();RC.drag=true;try{track.setPointerCapture(ev.pointerId)}catch(e){}setPos(idxAt(ev))});
  track.addEventListener('pointermove',ev=>{if(RC.drag)setPos(idxAt(ev))});
  const up=()=>{RC.drag=false};track.addEventListener('pointerup',up);track.addEventListener('pointercancel',up);
  track.addEventListener('keydown',ev=>{
    const k=ev.key,cur=RC.pos==null?n-1:RC.pos;let v=null;
    if(k==='ArrowRight')v=cur+(ev.shiftKey?7:1);else if(k==='ArrowLeft')v=cur-(ev.shiftKey?7:1);
    else if(k==='ArrowUp'||k==='PageUp')v=watched.find(w=>w>cur);else if(k==='ArrowDown'||k==='PageDown')v=[...watched].reverse().find(w=>w<cur);
    else if(k==='Home')v=0;else if(k==='End')v=n-1;
    if(v!=null){ev.preventDefault();rcStopPlay();setPos(v)}
  });
  RC.scrubTo=setPos;
  RC.play=()=>{
    if(RC.raf){rcStopPlay();return}
    const T=Math.min(24000,Math.max(9000,watched.length*280)),t0=performance.now();btn.innerHTML='&#10074;&#10074; Pause';
    const step=t=>{const p=Math.min(1,(t-t0)/T);setPos(p*(n-1));if(p<1&&document.body.contains(track))RC.raf=requestAnimationFrame(step);else rcStopPlay()};
    RC.raf=requestAnimationFrame(step);
  };
  setPos(RC.pos!=null?RC.pos:watched[watched.length-1]);
}

/* ---- build everything onto the Recap page ---- */
function rcWall(wrh,D){
  if(wrh.querySelector('.rcw'))return;
  const pool=D.films.filter(m=>m.poster).sort((a,b)=>(b.my_rating||0)-(a.my_rating||0)||(b.rating||0)-(a.rating||0)).slice(0,42);if(pool.length<4)return;
  const cols=7;let list=[];while(list.length<cols*6)list=list.concat(pool);
  const html=Array.from({length:cols},(_,c)=>{const items=list.filter((_,k)=>k%cols===c).slice(0,6),strip=items.concat(items);
    return `<div class="rcwc" style="--d:${44+((c*7)%5)*9}s;--o:${c%2?'reverse':'normal'};margin-top:${-(c%3)*50}px">${strip.map(m=>`<img src="/img/p/${m.id}?v=${m.v}" alt="">`).join('')}</div>`}).join('');
  wrh.insertAdjacentHTML('afterbegin',`<div class="rcw"><div class="rcwi">${html}</div></div><div class="wrh-vg"></div>`);
}
function recapBuild(app,y){
  const rc=app.querySelector('.rc');if(!rc||rc.dataset.b12)return;rc.dataset.b12='1';
  if(RC.y!==y){RC.y=y;RC.f={m:null,g:null,r:null,d:null};RC.pos=null;RC.sort='date'}
  const D=RC.D=rcData(y);if(!D.E.length)return;
  const secs=[...rc.querySelectorAll(':scope>.rsec')],find=t=>secs.find(s=>s.textContent.trim().startsWith(t));
  const chap=(h,k)=>h&&h.insertAdjacentHTML('beforeend',`<button class="chap11" data-chap="${esc(k)}">&#9654; See this as a slide</button>`);
  const films=D.films,n=D.ST.days;
  const byMonth=Array.from({length:12},()=>[]);D.E.forEach(e=>byMonth[+e.d.slice(5,7)-1].push(e));
  const mfilms=byMonth.map(a=>[...new Map(a.map(e=>[e.m.id,e.m])).values()]);
  const genreCount={};films.forEach(m=>(m.genres||[]).forEach(g=>{genreCount[g]=(genreCount[g]||0)+1}));
  const topG=Object.entries(genreCount).sort((a,b)=>b[1]-a[1]);
  /* scene targets for each section */
  const best=rcTop(films.filter(m=>m.backdrop||m.poster))||null,busy=[...mfilms.keys()].sort((a,b)=>byMonth[b].length-byMonth[a].length);
  const pickBd=a=>rcTop(a.filter(m=>m.backdrop))||rcTop(a);
  RC.scene={hero:best,scrub:()=>RC.scrubFilm||best,strip:rcTop(films.filter(m=>m!==best&&m.backdrop))||best,months:pickBd(mfilms[busy[0]]||[])||best,stack:pickBd(mfilms[busy[1]]||[])||best,
    longest:pickBd([...films].sort((a,b)=>(b.runtime||0)-(a.runtime||0)).slice(0,1))||best,genres:topG.length?pickBd(films.filter(m=>(m.genres||[]).includes(topG[0][0])))||best:best,
    ratings:pickBd(films.filter(m=>m.my_rating>=5))||best,scatter:pickBd(films.filter(m=>m.my_rating>=4&&m.runtime))||best,grid:best};
  const sec=(key,title,extra)=>`<div class="rsec rvx" data-rsc="${key}">${title}${extra||''}</div>`;

  /* scrubber */
  const scrubHtml=sec('scrub','Replay your year','<small>drag the line, or press play</small>')+`<div class="rcscr rvx"><div class="rcscr-top"><button class="rcplay" data-rc="play">&#9654; Replay</button><b class="rcdate">-</b><span class="rccnt"></span></div><div class="rcscr-track" tabindex="0" role="slider" aria-label="Scrub through your year"><div class="rcscr-strip">${D.ST.cells.map(c=>`<i style="background:${c.col||'#ffffff10'}"></i>`).join('')}</div><div class="rcscr-fill"></div><div class="rcscr-handle"></div><div class="rcscr-months">${Array.from({length:12},(_,i)=>`<span style="flex:${new Date(+y,i+1,0).getDate()}">${MSH[i]}</span>`).join('')}</div></div><div class="rcscr-films"></div></div>`;
  /* year in colour */
  const stripHtml=D.ST.legend.length?`<div class="rsec rvx" data-rsc="strip">Your year in colour<small>click a day</small><button class="chap11" data-chap="Your year in colour">&#9654; See this as a slide</button><button class="chap11" data-rc="stripsave">Save as image</button></div><div class="rcstrip rvx"><div class="rcbox"><div class="rcglow">${D.ST.cells.map(c=>`<i style="background:${c.col||'transparent'}"></i>`).join('')}</div><div class="rcsr">${D.ST.cells.map(c=>`<i${c.ms.length?` data-rcd="${c.d}" title="${esc(rcDay(c.d)+': '+[...new Set(c.ms.map(m=>m.title))].join(', '))}"`:''} style="background:${c.col||'transparent'}"></i>`).join('')}</div></div><div class="rcmo">${Array.from({length:12},(_,i)=>`<span style="flex:${new Date(+y,i+1,0).getDate()}">${MSH[i]}</span>`).join('')}</div><div class="rcleg">${D.ST.legend.slice(0,9).map(l=>`<span data-rcg="${esc(l[0])}"><i style="background:${gcol(l[0])}"></i>${esc(l[0])} <small>${l[1]} days</small></span>`).join('')}</div></div>`:'';
  const rbig=rc.querySelector('.rbig');
  if(rbig)rbig.insertAdjacentHTML('afterend',scrubHtml+stripHtml);else rc.insertAdjacentHTML('afterbegin',scrubHtml+stripHtml);

  /* existing sections: make them clickable and give them chapter buttons + scene targets */
  const hm=find('Films per month');if(hm){hm.dataset.rsc='months';chap(hm,'Your year in months');hm.insertAdjacentHTML('beforeend','<small>click a month</small>')}
  rc.querySelectorAll('.mbars .mb').forEach((e,i)=>{e.dataset.rcm=i});
  const hl=find('Longest film');if(hl){hl.dataset.rsc='longest';chap(hl,'The extremes')}
  const hg=find('Genres');if(hg){hg.dataset.rsc='genres';chap(hg,'Your top genres');hg.insertAdjacentHTML('beforeend','<small>click a genre</small>')}
  rc.querySelectorAll(':scope>.br').forEach(e=>{const l=e.querySelector('.l');if(l)e.dataset.rcg=l.textContent.trim()});

  /* genres through the year (stacked by month) */
  const topP=Object.entries(D.E.reduce((o,e)=>{const g=(e.m.genres||[])[0];if(g)o[g]=(o[g]||0)+1;return o},{})).sort((a,b)=>b[1]-a[1]).slice(0,6).map(x=>x[0]);
  const maxM=Math.max(1,...byMonth.map(a=>a.length));
  const stack=`<div class="rsec rvx" data-rsc="stack">Genres through the year<small>click a segment</small><button class="chap11" data-chap="Taste shift">&#9654; See this as a slide</button></div><div class="rcstk rvx"><div class="rcsc-cols">${byMonth.map((a,i)=>{
      if(!a.length)return `<div class="rcsc" data-rcm="${i}"><span>${MSH[i]}</span></div>`;
      const c={};a.forEach(e=>{const g=(e.m.genres||[])[0],k=topP.includes(g)?g:'Other';c[k]=(c[k]||0)+1});
      const segs=[...topP,'Other'].filter(k=>c[k]).map(k=>`<i data-rcm="${i}"${k==='Other'?'':` data-rcg="${esc(k)}"`} title="${MFN[i]}: ${esc(k)}, ${c[k]} film${c[k]===1?'':'s'}" style="flex:${c[k]};background:${k==='Other'?'#6b7280':gcol(k)}"></i>`).join('');
      return `<div class="rcsc" data-rcm="${i}" style="height:${Math.max(12,a.length/maxM*100)}%"><div class="stk" style="height:calc(100% - 20px)">${segs}</div><span>${MSH[i]}</span></div>`}).join('')}</div><div class="rcleg">${topP.map(g=>`<span data-rcg="${esc(g)}"><i style="background:${gcol(g)}"></i>${esc(g)}</span>`).join('')}</div></div>`;
  const mb=rc.querySelector('.mbars');if(mb)mb.insertAdjacentHTML('afterend',stack);else rc.insertAdjacentHTML('beforeend',stack);

  /* ratings histogram + runtime vs rating */
  const rated=films.filter(m=>m.my_rating>0),keys=[.5,1,1.5,2,2.5,3,3.5,4,4.5,5],rcnt=keys.map(k=>rated.filter(m=>m.my_rating===k).length),rmx=Math.max(1,...rcnt);
  let extra='';
  if(rated.length>=5){
    extra+=`<div class="rsec rvx" data-rsc="ratings">Your ratings<small>click a bar</small><button class="chap11" data-chap="Your ratings">&#9654; See this as a slide</button></div><div class="rchw rvx"><div class="rch">${keys.map((k,i)=>`<div class="b" data-rcr="${k}" style="--j:${i}" title="${k} star${k===1?'':'s'}: ${rcnt[i]} film${rcnt[i]===1?'':'s'}"><em>${rcnt[i]||''}</em><i style="--h:${Math.round(rcnt[i]/rmx*100)}%"></i><span>${k}</span></div>`).join('')}</div></div>`;
  }
  const pts=rated.filter(m=>m.runtime>0);
  if(pts.length>=6){
    const rts=pts.map(m=>m.runtime),lo=Math.floor(Math.min(...rts,70)/30)*30,hi=Math.ceil(Math.max(...rts,150)/30)*30,X0=46,X1=740,Y0=16,Y1=270,sx=v=>X0+(v-lo)/(hi-lo)*(X1-X0),sy=v=>Y1-(v-.5)/4.5*(Y1-Y0);
    const jit=id=>{let h=0;for(const ch of String(id))h=(h*31+ch.charCodeAt(0))|0;return ((h%1000)/1000-.5)*.22};
    const mx=rts.reduce((a,b)=>a+b,0)/pts.length,my=pts.reduce((a,m)=>a+m.my_rating,0)/pts.length;let sxy=0,sxx=0,syy=0;pts.forEach(m=>{sxy+=(m.runtime-mx)*(m.my_rating-my);sxx+=(m.runtime-mx)**2;syy+=(m.my_rating-my)**2});
    const r=sxx&&syy?sxy/Math.sqrt(sxx*syy):0;
    let grid='';for(let v=lo;v<=hi;v+=30)grid+=`<line class="gl" x1="${sx(v)}" y1="${Y0}" x2="${sx(v)}" y2="${Y1}"/><text x="${sx(v)}" y="${Y1+18}" text-anchor="middle">${Math.floor(v/60)}h${v%60?(' '+v%60+'m'):''}</text>`;
    for(let v=1;v<=5;v++)grid+=`<line class="gl" x1="${X0}" y1="${sy(v)}" x2="${X1}" y2="${sy(v)}"/><text x="${X0-8}" y="${sy(v)+4}" text-anchor="end">${v}\u2605</text>`;
    extra+=`<div class="rsec rvx" data-rsc="scatter">Runtime versus rating<small>click a dot to open the film</small></div><div class="rchw rvx"><svg class="rcsca" viewBox="0 0 760 296" role="img" aria-label="Runtime versus rating">${grid}${pts.map((m,j)=>`<circle class="d" data-info="${m.id}" style="--j:${j}" cx="${sx(Math.min(hi,m.runtime)).toFixed(1)}" cy="${sy(Math.max(.5,Math.min(5,m.my_rating+jit(m.id)))).toFixed(1)}" r="7" fill="${gcol((m.genres||[])[0])}"><title>${esc(m.title)}: ${m.runtime} min, ${m.my_rating} stars</title></circle>`).join('')}</svg><div class="rcnote">${r>.25?'Longer films tend to get higher ratings from you.':r<-.25?'Shorter films tend to get higher ratings from you.':'Length makes little difference to how you rate.'}</div></div>`;
  }
  const lastBr=[...rc.querySelectorAll(':scope>.br')].pop();
  if(extra){if(lastBr)lastBr.insertAdjacentHTML('afterend',extra);else rc.insertAdjacentHTML('beforeend',extra)}

  /* poster grid: filters, sorting, surprise me */
  const hgrid=find('Everything you watched'),old=rc.querySelector(':scope>.pgrid2');
  if(hgrid){hgrid.id='rcgh';hgrid.dataset.rsc='grid';hgrid.insertAdjacentHTML('beforeend','<small id="rccount"></small>')}
  if(old)old.outerHTML=`<div class="rcbar rvx"><div class="rcchips" id="rcchips"></div><div class="rcsort">Sort<button data-rcs="date">Date</button><button data-rcs="rating">Rating</button><button data-rcs="runtime">Runtime</button></div><button class="rcsur" data-rc="surprise">&#127922; Surprise me</button></div><div class="rcgrid rvx" id="rcgrid"></div>`;

  rcWall(app.querySelector('.wrh'),D);
  const wr=app.querySelector('.wrh');if(wr)wr.dataset.rsc='hero';
  rcScrub(D,rc.querySelector('.rcscr'));
  rcRenderGrid(D,false);rcMark();
  if(RC.obs)RC.obs.disconnect();
  if('IntersectionObserver' in window){
    RC.obs=new IntersectionObserver(es=>es.forEach(en=>{if(!en.isIntersecting)return;const v=RC.scene[en.target.dataset.rsc];const m=typeof v==='function'?v():v;if(m)rcScene(m)}),{rootMargin:'-42% 0px -52% 0px'});
    app.querySelectorAll('[data-rsc]').forEach(e=>RC.obs.observe(e));
  }
  if(RC.scene.hero)rcScene(RC.scene.hero);
  rcLite();
}
/* ---- one place for every click ---- */
document.addEventListener('click',async e=>{
  if(S.view!=='recap'&&!(e.target.closest&&e.target.closest('#rcrail')))return;
  const t=e.target,D=RC.D;if(!D)return;
  const chap=t.closest('[data-chap]');if(chap){e.preventDefault();window.wrapOpenOne(RC.y,chap.dataset.chap);return}
  const act=t.closest('[data-rc]');
  if(act){
    const k=act.dataset.rc;
    if(k==='play'){RC.play&&RC.play();return}
    if(k==='stripsave'){window.shareCanvas(window.stripCardCanvas(RC.y),'letterboxd-'+RC.y+'-in-colour.png','Save your year in colour');return}
    if(k==='surprise'){
      const g=document.getElementById('rcgrid'),items=g?[...g.querySelectorAll('.rcp')]:[];if(!items.length){toast('No films to pick from. Clear a filter first.');return}
      const el=items[Math.floor(Math.random()*items.length)];g.classList.add('spot');items.forEach(i=>i.classList.remove('pick'));el.classList.add('pick');
      el.scrollIntoView({behavior:'smooth',block:'center'});
      setTimeout(()=>{if(!document.body.contains(el))return;el.classList.remove('pick');g.classList.remove('spot');el.click()},1500);return}
  }
  const sx=t.closest('[data-rcs]');if(sx){RC.sort=sx.dataset.rcs;rcRenderGrid(D,true);return}
  const cx=t.closest('[data-rcx]');if(cx){const k=cx.dataset.rcx;if(k==='all')RC.f={m:null,g:null,r:null,d:null};else RC.f[k]=null;rcApply(true,false);return}
  const f=RC.f,sg=t.closest('.rcsc i[data-rcg]'),m=t.closest('[data-rcm]'),g=t.closest('[data-rcg]'),r=t.closest('[data-rcr]'),d=t.closest('[data-rcd]');
  if(sg){const mi=+sg.dataset.rcm,gg=sg.dataset.rcg;if(f.m===mi&&f.g===gg){f.m=null;f.g=null}else{f.m=mi;f.g=gg}rcApply(true,true);return}
  if(d){f.d=f.d===d.dataset.rcd?null:d.dataset.rcd;rcApply(true,true);return}
  if(r){const v=+r.dataset.rcr;f.r=f.r===v?null:v;rcApply(true,true);return}
  if(g&&!t.closest('.rcsc i')){const v=g.dataset.rcg;f.g=f.g===v?null:v;rcApply(true,true);return}
  if(m){const v=+m.dataset.rcm;f.m=f.m===v?null:v;rcApply(true,true);return}
});
/* ---- 3D tilt on the poster grid ---- */
{let ta=null;
 document.addEventListener('pointermove',e=>{
  const p=e.target.closest&&e.target.closest('.rcp');if(!p||document.body.classList.contains('rcl'))return;
  if(ta)return;ta=requestAnimationFrame(()=>{ta=null;const r=p.getBoundingClientRect(),x=(e.clientX-r.left)/r.width-.5,y=(e.clientY-r.top)/r.height-.5;p.style.transform=`perspective(500px) rotateX(${(-y*16).toFixed(1)}deg) rotateY(${(x*16).toFixed(1)}deg) scale(1.08)`})});
 document.addEventListener('pointerout',e=>{const p=e.target.closest&&e.target.closest('.rcp');if(p&&!p.classList.contains('pick'))p.style.transform=''},true)}
/* ---- side rail of months ---- */
function rcRail(){
  if(!document.getElementById('rcrail'))document.body.insertAdjacentHTML('beforeend','<div id="rcrail" role="navigation" aria-label="Months">'+MSH.map((m,i)=>`<button data-rcm="${i}" title="${MFN[i]}"><i></i><span>${MFN[i]}</span></button>`).join('')+'</div>');
}
function rcRailUpdate(){
  if(!document.body.classList.contains('rc11on'))return;const rc=document.querySelector('#app .rc');if(!rc)return;
  const r=rc.getBoundingClientRect(),p=Math.max(0,Math.min(1,(innerHeight*.5-r.top)/Math.max(1,r.height)));
  document.querySelectorAll('#rcrail button').forEach((b,i)=>b.classList.toggle('on',p>=(i+.5)/12));
}
window.addEventListener('scroll',rcRailUpdate,{passive:true});

const _r9=render;render=function(){_r9();try{badgeCheck()}catch(e){}};

render();
})();

/* ===================== v10: playful, interactive, immersive, UI polish ===================== */
(function(){
const mv=id=>S.movies.find(x=>x.id===id);
const Lg=(k,d)=>{try{const v=localStorage.getItem(k);return v===null?d:v==='1'}catch(e){return d}};
const Ls=(k,v)=>{try{localStorage.setItem(k,v?'1':'0')}catch(e){}};
const Lv=(k,d)=>{try{const v=localStorage.getItem(k);return v===null?d:v}catch(e){return d}};
const Lw=(k,v)=>{try{localStorage.setItem(k,String(v))}catch(e){}};
const rnd=n=>Math.floor(Math.random()*n),sh=a=>[...a].sort(()=>Math.random()-.5),pick=a=>a[rnd(a.length)];
const P={season:Lg('ml_season',true),theatre:Lg('ml_theatre',true),tilt:Lg('ml_tilt',true),pop:Lg('ml_pop',true)};
let THEME=Lv('ml_theme','default');
const THEMES={default:'Default',noir:'Noir',neon:'Neon',paper:'Paper',red:'Cinema Red',midnight:'Midnight',emerald:'Emerald',mocha:'Mocha'};
const poster=m=>m.poster?`<img src="/img/p/${m.id}?v=${m.v}" alt="" onerror="this.remove()">`:'';
const pt=m=>`<div class="pt10"><div class="fb" style="--h:${hue(m.title)}">${esc(m.title)}</div>${poster(m)}</div>`;
const lab=m=>m.title+(m.year?' ('+m.year+')':'');

const CSS=`
.pt10{position:relative;aspect-ratio:2/3;border-radius:8px;overflow:hidden;background:#222}.pt10 img{position:absolute;inset:0;width:100%;height:100%;object-fit:cover}
.cf10{position:fixed;top:-14px;width:8px;height:14px;z-index:600;pointer-events:none;animation:cff10 2.2s ease-in forwards}
@keyframes cff10{to{transform:translateY(105vh) rotate(720deg);opacity:.8}}
#trophy10{position:fixed;left:50%;top:50%;transform:translate(-50%,-50%);z-index:610;text-align:center;background:color-mix(in srgb,var(--bg) 95%,transparent);border:2px solid #ffd166;border-radius:18px;padding:24px 40px;box-shadow:0 0 60px #ffd16666;animation:tp10 .5s cubic-bezier(.2,1.4,.3,1) both;pointer-events:none}
#trophy10 i{font-style:normal;font-size:70px;display:block}#trophy10 b{color:#ffd166;font-size:20px}
@keyframes tp10{from{opacity:0;transform:translate(-50%,-50%) scale(.4)}}
#pcm{position:fixed;right:16px;bottom:16px;z-index:58;display:none;align-items:center;gap:8px;background:color-mix(in srgb,var(--s1) 93%,transparent);border:1px solid var(--line);border-radius:999px;padding:6px 14px 6px 8px;cursor:pointer;font-size:13px;color:#def;box-shadow:0 6px 20px #0008}
#pcm.on{display:flex}#pcm .pb{position:relative;width:34px;height:34px;font-size:30px;line-height:34px;text-align:center}
#pcm .pb::before{content:"\uD83C\uDF7F";position:absolute;inset:0;filter:grayscale(1) brightness(.5)}
#pcm .pb i{position:absolute;left:0;right:0;bottom:0;overflow:hidden;font-style:normal;height:var(--f,0%);transition:height .8s}
#pcm .pb i::before{content:"\uD83C\uDF7F";position:absolute;left:0;right:0;bottom:0;height:34px}
.sn{position:fixed;top:-40px;z-index:55;pointer-events:none;animation:sn10 linear infinite;opacity:.8}
@keyframes sn10{to{transform:translateY(112vh) translateX(40px) rotate(360deg)}}
/* swipe */
.swd{position:relative;height:430px;margin:10px auto;max-width:280px;touch-action:none}
.swc{position:absolute;inset:0;border-radius:14px;overflow:hidden;background:#222;box-shadow:0 14px 40px #000a;cursor:grab;user-select:none;will-change:transform}
.swc .pt10{height:100%;aspect-ratio:auto;border-radius:0}
.swi{position:absolute;left:0;right:0;bottom:0;padding:50px 14px 14px;background:linear-gradient(0deg,#000e,#0000);z-index:3}.swi b{font-size:18px;display:block}.swi span{font-size:12px;color:#bcd}
.swl{position:absolute;top:18px;z-index:4;font-size:26px;font-weight:900;border:4px solid;border-radius:8px;padding:2px 10px;opacity:0;transform:rotate(-12deg)}
.swl.y{left:14px;color:var(--ac)}.swl.n{right:14px;color:#ff4d57;transform:rotate(12deg)}
.swb{display:flex;justify-content:center;gap:18px;margin-top:8px}.swb button{width:58px;height:58px;border-radius:50%;border:0;font-size:24px;cursor:pointer;background:var(--s2);color:#fff;transition:.2s}.swb button:hover{transform:scale(1.12)}
/* duel + scratch */
.tdq{font-size:19px;margin:16px 0;color:#fff;line-height:1.35}.tdo{display:grid;grid-template-columns:1fr 1fr;gap:8px}
.tdo button.right{background:var(--acb)!important;color:#fff}.tdo button.wrong{background:#b03a2e!important;color:#fff}
.tds{display:flex;gap:14px;justify-content:center;margin:8px 0}.tds div{background:var(--s2);border-radius:10px;padding:8px 18px;text-align:center;border:2px solid transparent}.tds div.me{border-color:var(--ac)}.tds b{display:block;font-size:24px;color:#ffd166}
.scw{position:relative;width:220px;height:330px;margin:12px auto;border-radius:10px;overflow:hidden;box-shadow:0 10px 30px #000a}
.scw .pt10{height:100%;aspect-ratio:auto}.scw canvas{position:absolute;inset:0;cursor:crosshair;touch-action:none}
/* drag tray + context menu */
#tray{position:fixed;left:0;right:0;bottom:-120px;z-index:300;display:flex;gap:8px;justify-content:center;flex-wrap:wrap;padding:12px;background:#0c0f12f2;border-top:1px solid var(--line);transition:bottom .25s}
#tray.on{bottom:0}.tz{min-width:92px;padding:12px 10px;text-align:center;font-size:12px;border:2px dashed #567;border-radius:12px;color:var(--mute);transition:.15s}
.tz.ov{border-color:var(--ac);background:color-mix(in srgb,var(--ac) 15%,transparent);color:#fff;transform:scale(1.08)}.tz b{display:block;font-size:16px;color:#ffd166}
#ctx{position:fixed;z-index:620;background:var(--s1);border:1px solid var(--line);border-radius:10px;padding:6px;min-width:200px;box-shadow:0 14px 40px #000c;display:none}
#ctx div{padding:8px 12px;border-radius:6px;cursor:pointer;font-size:14px;color:#def}#ctx div:hover{background:var(--s2)}
#ctx .cst{display:flex;gap:2px;padding:6px 10px}#ctx .cst span{font-size:20px;color:var(--line);cursor:pointer}#ctx .cst span:hover,#ctx .cst span.on{color:#ffd166}
/* trailer wall */
.twg{display:grid;grid-template-columns:repeat(3,1fr);gap:8px}.twt{position:relative;aspect-ratio:16/9;background:#000;border-radius:8px;overflow:hidden;cursor:pointer}
.twt iframe{position:absolute;inset:0;width:100%;height:100%;border:0;pointer-events:none}.twt span{position:absolute;left:0;right:0;bottom:0;padding:18px 10px 6px;background:linear-gradient(0deg,#000d,#0000);font-size:13px;font-weight:700}
/* theatre */
#th{position:fixed;inset:0;z-index:700;background:#030304;display:none;align-items:center;justify-content:center;flex-direction:column;color:#fff;text-align:center;cursor:pointer}
#th.on{display:flex}#th .ths{width:150px;margin-bottom:14px;box-shadow:0 0 90px #fff5;border-radius:6px;overflow:hidden}
#th small{letter-spacing:6px;color:#ffd166;font-size:12px}#th h1{margin:6px 0 0;font-size:clamp(22px,4vw,44px)}
#th .thc{position:absolute;top:0;bottom:0;width:52%;background:repeating-linear-gradient(90deg,#7a0a14 0 26px,#580610 26px 52px);box-shadow:0 0 50px #000;transition:transform 1s cubic-bezier(.6,0,.3,1)}
#th .thc.l{left:0}#th .thc.r{right:0}#th.open .thc.l{transform:translateX(-100%)}#th.open .thc.r{transform:translateX(100%)}
#th .thx{position:relative;z-index:2;opacity:0;transition:opacity .8s .5s}#th.open .thx{opacity:1}
/* mini player */
#mini{position:fixed;left:50%;bottom:16px;transform:translateX(-50%);z-index:59;display:none;align-items:center;gap:10px;background:color-mix(in srgb,var(--s1) 95%,transparent);border:1px solid var(--line);border-radius:14px;padding:8px 12px;box-shadow:0 10px 30px #000a;max-width:92vw}
#mini.on{display:flex}#mini .pt10{width:34px;flex:none}#mini b{display:block;font-size:13px;max-width:200px;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}#mini span{font-size:11px;color:var(--mute)}
#mini .eq{display:inline-flex;gap:2px;align-items:flex-end;height:12px;margin-right:6px}#mini .eq i{width:3px;background:var(--ac);animation:eq10 .8s infinite alternate}#mini .eq i:nth-child(2){animation-delay:.2s}#mini .eq i:nth-child(3){animation-delay:.4s}
@keyframes eq10{from{height:3px}to{height:12px}}
/* themes */
html.th-noir{--bg:#000;--s1:#0b0b0b;--s2:#1a1a1a;--line:#333;--ac:#fff;--acb:#3a3a3a;--mute:#aaa;--grad:#3a3a3a}
html.th-neon{--bg:#0a0414;--s1:#150a2a;--s2:#24104a;--line:#5b2bd8;--ac:#ff2bd6;--acb:#b0189a;--mute:#b9a6ff;--grad:#b0189a}
html.th-paper{--bg:#f1e9d6;--s1:#fffaf0;--s2:#eadfc6;--line:#cdbd98;--ink:#2a2418;--mute:#6b5f48;--ac:#b5541c;--acb:#9a4416;--grad:#9a4416}
html.th-red{--bg:#120606;--s1:#1e0b0b;--s2:#341212;--line:#6a1c1c;--ac:#e5242c;--acb:#b81c24;--mute:#d6a5a5;--grad:#b81c24}
html.th-midnight{--bg:#070d1a;--s1:#0d1830;--s2:#16264a;--line:#2a4577;--ac:#6fb7ff;--acb:#2f7de0;--mute:#9fb6d8;--grad:#2f7de0}
html.th-emerald{--bg:#07130e;--s1:#0d1f17;--s2:#17342a;--line:#27604b;--ac:#e0c068;--acb:#2f8f62;--mute:#a5c7b6;--grad:#2f8f62}
html.th-mocha{--bg:#140e0a;--s1:#1f1610;--s2:#34261b;--line:#5c4330;--ac:#ffb454;--acb:#b3701f;--mute:#c9b29a;--grad:#b3701f}
html.th-paper :is(.modal,.setm,.lbp,.stats,.pro,.rc,.diary,.chp,.hxc,.t250,.ach,.qz,.bar,.tvp,.hubt,.rlt,.ci,.labt) :is(h1,h2,h3,h4,b,.lbt,.lbov,.lbtag,.lbkv span,.fes,.ft,.n,span){color:#2a2418}
html.th-paper .btn{color:#fff}html.th-paper .btn.g{color:#2a2418;background:#eadfc6}
html[class*="th-"] nav,html[class*="th-"] nav.solid{background:var(--bg)!important}
html.th-paper body{color:#2a2418}html.th-paper nav .tab,html.th-paper nav .icon{color:#4a3f2c}html.th-paper nav .tab.on{color:#000}
html.th-paper .ct,html.th-paper .cm,html.th-paper h2,html.th-paper h3{color:#2a2418}
html.th-paper .logo span{color:#2a2418!important}
html.th-neon body{background:radial-gradient(800px 500px at 90% -10%,#ff2bd633,transparent 70%),radial-gradient(700px 500px at -5% 30%,#27e1ff22,transparent 70%),var(--bg)}
@media(max-width:1800px){nav{gap:12px!important;padding:0 2%!important}nav .search{width:130px}nav .search:focus{width:210px}nav .tab{font-size:14px}nav .icon{padding:6px 7px}}
/* UI polish */
@keyframes pgin10{from{opacity:0;transform:translateY(14px)}}
#app.pgin{animation:pgin10 .4s cubic-bezier(.2,.8,.2,1)}
.sk10{padding:90px 4%}.sk10 .skh{height:44vh;border-radius:14px;margin-bottom:26px}.sk10 .skr{display:flex;gap:10px;margin-bottom:22px;overflow:hidden}
.sk10 .skc{flex:0 0 150px;aspect-ratio:2/3;border-radius:8px}
.sk10 .skh,.sk10 .skc{background:linear-gradient(90deg,var(--s1) 25%,var(--s2) 50%,var(--s1) 75%);background-size:200% 100%;animation:shm 1.3s infinite}
@keyframes shm{to{background-position:-200% 0}}
.empty .es-ic{font-size:64px;margin-bottom:6px;animation:bnc10 2.4s ease-in-out infinite}@keyframes bnc10{50%{transform:translateY(-8px)}}
.empty .btn{margin-top:10px}
#btab{display:none;position:fixed;left:0;right:0;bottom:0;z-index:80;background:color-mix(in srgb,var(--bg) 96%,transparent);border-top:1px solid var(--line);padding:6px 4px calc(6px + env(safe-area-inset-bottom));justify-content:space-around;backdrop-filter:blur(10px)}
#btab button{flex:1;background:none;border:0;color:var(--mute);font-size:11px;display:flex;flex-direction:column;align-items:center;gap:2px;padding:6px 0;cursor:pointer}#btab button span{font-size:22px}#btab button.on{color:var(--ac)}
@media(max-width:760px){#btab{display:flex}body{padding-bottom:64px}nav .tab{display:none}#pcm{bottom:74px}#mini{bottom:74px}.twg{grid-template-columns:1fr 1fr}}
@media(pointer:coarse){.rb{width:42px!important;height:42px!important}.btn.s{padding:11px 18px}}
.ks{display:grid;grid-template-columns:auto 1fr;gap:8px 18px;margin-top:12px;font-size:14px}.ks kbd{background:var(--s2);border:1px solid #567;border-bottom-width:3px;border-radius:5px;padding:2px 9px;font-family:inherit;color:#fff;justify-self:start}
`;
const stE=document.createElement('style');stE.textContent=CSS;document.head.appendChild(stE);
document.body.insertAdjacentHTML('beforeend','<div id="pcm" title="Films logged this month"></div><div id="tray"></div><div id="ctx"></div><div id="th"></div><div id="mini"></div><div id="btab"></div>');
document.querySelectorAll('.pt10').forEach(()=>0);

/* ---------- confetti + trophy ---------- */
function confetti(n){const cols=['#ff8000','#f5c518','#40bcf4','#ffd166','#ff4fa0'];for(let i=0;i<n;i++){const d=document.createElement('div');d.className='cf10';
  d.style.cssText=`left:${Math.random()*100}vw;background:${pick(cols)};animation-delay:${Math.random()*.6}s;animation-duration:${1.6+Math.random()*1.4}s`;document.body.appendChild(d);setTimeout(()=>d.remove(),3600)}}
function trophy(icon,text){const el=document.createElement('div');el.id='trophy10';el.innerHTML=`<i>${icon}</i><b>${esc(text)}</b>`;document.body.appendChild(el);confetti(60);setTimeout(()=>el.remove(),2800)}
const _toast=toast;
toast=function(t){_toast.apply(this,arguments);const s=String(t||'');
  if(/bingo/i.test(s))trophy('\uD83C\uDFB1','Bingo!');else if(/badge|unlocked!/i.test(s)&&!/private/i.test(s))trophy('\uD83C\uDFC6',s);else if(/champion/i.test(s))confetti(60)};

/* ---------- popcorn meter ---------- */
/* ---- goals: yearly ring + monthly bucket, set from the pill ---- */
const G11=()=>(S.st&&S.st.goal)||{};
function goalCounts(){const d=new Date(),y=d.getFullYear(),ym=y+'-'+String(d.getMonth()+1).padStart(2,'0');let mo=0,yr=0;
  S.movies.forEach(m=>(m.diary||[]).forEach(e=>{const t=e.d||'';if(t.startsWith(ym))mo++;if(t.startsWith(String(y)))yr++}));return{mo,yr,y,d}}
let RID11=0;
function ringSvg(f,size,sw){const id='gg'+(++RID11),r=(size-sw)/2,c=2*Math.PI*r,h=size/2;
  return `<svg class="gring" width="${size}" height="${size}" viewBox="0 0 ${size} ${size}"><defs><linearGradient id="${id}" x1="0" y1="0" x2="1" y2="1"><stop offset="0" stop-color="#ff8000"/><stop offset=".55" stop-color="#00e054"/><stop offset="1" stop-color="#40bcf4"/></linearGradient></defs><circle cx="${h}" cy="${h}" r="${r}" fill="none" stroke="#ffffff22" stroke-width="${sw}"/><circle class="gr-f" cx="${h}" cy="${h}" r="${r}" fill="none" stroke="url(#${id})" stroke-width="${sw}" stroke-linecap="round" stroke-dasharray="${c}" stroke-dashoffset="${c*(1-Math.max(0.02,Math.min(1,f)))}" transform="rotate(-90 ${h} ${h})"/></svg>`}
function popUpdate(){
  const el=$('#pcm');if(!P.pop||!S.movies.length){el.classList.remove('on');return}
  const g=G11(),c=goalCounts();
  if(g.year){
    el.classList.add('g11');el.innerHTML=`${ringSvg(c.yr/g.year,34,4)}<div><b>${c.yr}</b>/${g.year} in ${c.y}</div>`;
    const k='ml_yg_'+c.y;if(c.yr>=g.year&&!Lg(k,false)){Ls(k,true);trophy('\uD83C\uDFC6','Yearly goal reached!')}
  }else{
    el.classList.remove('g11');const goal=g.month||10,f=Math.min(100,c.mo/goal*100);
    el.innerHTML=`<div class="pb"><i style="--f:${f}%"></i></div><div><b>${c.mo}</b>/${goal} this month</div>`;
    const ym=c.y+'-'+String(c.d.getMonth()+1).padStart(2,'0'),k='ml_pc_'+ym;if(c.mo>=goal&&!Lg(k,false)){Ls(k,true);trophy('\uD83C\uDF7F','Popcorn bucket full!')}
  }
  el.classList.add('on');
}
function goalModal(){
  const g=G11(),c=goalCounts(),doy=Math.floor((c.d-new Date(c.y,0,0))/864e5),days=((c.y%4===0&&c.y%100!==0)||c.y%400===0)?366:365;
  const f=g.year?c.yr/g.year:0,pace=Math.round(c.yr/Math.max(1,doy)*days),diff=Math.round(c.yr-(g.year||0)*doy/days);
  showModal(`<button class="x" data-act="close">&#10005;</button><div class="setm gm11"><h2>Your goals</h2>
   <div class="gmr">${ringSvg(0,150,12)}<div class="gmc"><b>${g.year?Math.round(f*100)+'%':'--'}</b><small>${g.year?c.yr+' of '+g.year+' films in '+c.y:'No yearly goal yet'}</small></div></div>
   ${g.year?`<div class="hint" style="text-align:center">At this pace you will watch about <b style="color:#fff">${pace}</b> films by 31 Dec. You are ${Math.abs(diff)} film${Math.abs(diff)===1?'':'s'} ${diff>=0?'ahead of':'behind'} schedule.</div>`:'<div class="hint" style="text-align:center">Set a yearly goal to get a progress ring, a pace check and a goal slide in your Wrapped.</div>'}
   <div class="frow"><label class="hint">Films this year (0 to clear)</label><input class="in2" id="g11y" type="number" min="0" max="2000" value="${g.year||''}" placeholder="e.g. 100"></div>
   <div class="frow"><label class="hint">Films each month (popcorn bucket)</label><input class="in2" id="g11m" type="number" min="0" max="300" value="${g.month||''}" placeholder="10"></div>
   <div class="acts"><button class="btn r s" data-g11="save">Save goals</button><button class="btn g s" data-act="close">Close</button></div></div>`);
  setTimeout(()=>{const r=document.querySelector('.gm11 .gr-f');if(r){const len=+r.getAttribute('stroke-dasharray');r.style.strokeDashoffset=len*(1-Math.max(.02,Math.min(1,f)))}},60);
}
$('#pcm').addEventListener('click',e=>{e.stopImmediatePropagation();goalModal()},true);

document.addEventListener('click',async e=>{
  const g=e.target.closest('[data-g11]');if(!g)return;
  const y=+($('#g11y')||{}).value||0,m=+($('#g11m')||{}).value||0;const r=await api('/api/goal',{year:y,month:m});
  if(r&&r.ok){S.st=Object.assign(S.st||{},{goal:r.goal});popUpdate();closeModal();toast('Goals saved')}else toast('Could not save the goals');
});


/* ---------- seasonal skins ---------- */
let SEAS=[],SFX={raf:0,c:null,ps:[],mode:'',last:0};
const sfxR=(a,b)=>a+Math.random()*(b-a);
const sfxFit=()=>{if(SFX.c){SFX.c.width=innerWidth;SFX.c.height=innerHeight;SFX.ps=sfxInit(SFX.mode,SFX.c.width,SFX.c.height)}};
addEventListener('resize',sfxFit);
function seasonStop(){
  cancelAnimationFrame(SFX.raf);SFX.raf=0;if(SFX.c){SFX.c.remove();SFX.c=null}
  const v=document.getElementById('seasonvg');if(v)v.remove();
  ['xmas','autumn','halloween','valentine','newyear'].forEach(m=>document.body.classList.remove('sx-'+m));
}
function seasonMode(){
  let f='';try{f=localStorage.getItem('ml_season_force')||''}catch(e){}
  if(f)return f;
  const d=new Date(),m=d.getMonth(),t=d.getDate();
  if(m===11)return t>=29?'newyear':'xmas';
  if(m===0)return t<=3?'newyear':t<=6?'xmas':'';
  if(m===1)return t<=15?'valentine':'';
  if(m===9)return t>=15?'halloween':'autumn';
  if(m===10)return t===1?'halloween':'autumn';
  if(m===8)return 'autumn';
  return '';
}
function sfxInit(mode,W,H){
  const ps=[],R=sfxR;
  const glit=(n,cols,a)=>{for(let i=0;i<n;i++)ps.push({k:'glit',x:R(0,W),y:R(0,H),l:R(0,100),m:R(60,160),s:R(2,5),c:cols[i%cols.length],a:a||.8})};
  if(mode==='xmas'){
    for(let i=0;i<130;i++){const z=Math.random();ps.push({k:'snow',x:R(0,W),y:R(0,H),r:.5+z*2.4,vy:.2+z*.95,vx:R(-.15,.15),ph:R(0,6.28),sw:R(.2,.7),a:.3+z*.55})}
    for(let i=0;i<18;i++){const f=i/17;ps.push({k:'light',x:f*W,y:12+Math.sin(f*Math.PI*3)*18+R(-4,4),r:R(16,40),ph:R(0,6.28),sp:R(.01,.03),c:['255,214,140','255,236,190','255,190,120','255,226,170'][i%4],a:R(.08,.16),sw:1})}
    glit(14,['255,236,190','255,255,255']);
  }else if(mode==='autumn'){
    const cols=['156,74,26','197,139,42','122,38,48','107,106,43','170,98,34','140,60,30'];
    for(let i=0;i<26;i++){const z=R(.55,1.25);ps.push({k:'leaf',x:R(0,W),y:R(-H,H),s:R(7,14)*z,c:cols[i%cols.length],vy:R(.3,.8)*z,vx:R(-.2,.3),ph:R(0,6.28),sw:R(.4,1.1),rot:R(0,6.28),vr:R(-.012,.012),fl:R(0,6.28),vf:R(.015,.04),a:R(.28,.6)*Math.min(1,z)})}
    for(let i=0;i<36;i++)ps.push({k:'mote',x:R(0,W),y:R(0,H),r:R(.6,1.8),vy:-R(.08,.25),vx:R(-.05,.05),ph:R(0,6.28),a:R(.12,.3),sw:1});
  }else if(mode==='halloween'){
    for(let i=0;i<7;i++)ps.push({k:'fog',x:R(0,W),y:R(H*.35,H),r:R(220,440),vx:R(.04,.16)*(i%2?1:-1),a:R(.04,.075),c:'196,184,222'});
    for(let i=0;i<46;i++)ps.push({k:'ember',x:R(0,W),y:R(0,H),r:R(.8,2.4),vy:-R(.2,.7),vx:R(-.2,.2),ph:R(0,6.28),a:R(.3,.8),sw:1});
  }else if(mode==='valentine'){
    for(let i=0;i<26;i++)ps.push({k:'petal',x:R(0,W),y:R(-H,H),s:R(6,12),vy:R(.4,.9),vx:R(-.2,.3),ph:R(0,6.28),sw:R(.4,1),rot:R(0,6.28),vr:R(-.02,.02),a:R(.35,.65)});
    for(let i=0;i<12;i++)ps.push({k:'light',x:R(0,W),y:R(0,H),r:R(24,60),ph:R(0,6.28),sp:R(.005,.015),c:['255,170,190','255,205,214','230,160,170'][i%3],a:R(.05,.1),sw:1});
    glit(14,['255,214,222','240,180,170']);
  }else if(mode==='newyear'){
    for(let i=0;i<40;i++)ps.push({k:'bubble',x:R(0,W),y:R(0,H),r:R(2,8),vy:-R(.3,1.1),ph:R(0,6.28),a:R(.2,.45)});
    glit(40,['240,200,110','255,236,190','255,255,255'],.9);
    for(let i=0;i<10;i++)ps.push({k:'light',x:R(0,W),y:R(0,H),r:R(30,70),ph:R(0,6.28),sp:R(.005,.015),c:'240,200,110',a:R(.04,.08),sw:1});
  }
  return ps;
}
function sfxLoop(t){
  SFX.raf=requestAnimationFrame(sfxLoop);
  const c=SFX.c;if(!c||document.hidden||t-SFX.last<28)return;SFX.last=t;
  const x=c.getContext('2d'),W=c.width,H=c.height,R=sfxR;x.clearRect(0,0,W,H);
  const hh=heroHole();if(hh){x.save();x.beginPath();x.rect(0,0,W,H);x.rect(hh.left,hh.top,hh.width,hh.height);x.clip('evenodd')}
  if(SFX.mode==='xmas'){
    const L=SFX.ps.filter(p=>p.k==='light');x.strokeStyle='rgba(201,162,75,.24)';x.lineWidth=1.2;x.beginPath();
    L.forEach((p,i)=>{if(!i)x.moveTo(p.x,p.y);else{const q=L[i-1];x.quadraticCurveTo(q.x,q.y+10,(q.x+p.x)/2,(q.y+p.y)/2+6)}});x.stroke();
  }
  SFX.ps.forEach(p=>{
    p.ph+=.012*(p.sw||1);
    if(p.k==='snow'){
      p.y+=p.vy;p.x+=p.vx+Math.sin(p.ph)*p.sw*.5;if(p.y>H+4){p.y=-4;p.x=R(0,W)}
      if(p.r>1.9){const g=x.createRadialGradient(p.x,p.y,0,p.x,p.y,p.r*1.8);g.addColorStop(0,'rgba(255,255,255,'+p.a*.9+')');g.addColorStop(1,'rgba(255,255,255,0)');x.fillStyle=g;x.beginPath();x.arc(p.x,p.y,p.r*1.8,0,6.283);x.fill()}
      else{x.fillStyle='rgba(255,255,255,'+p.a+')';x.beginPath();x.arc(p.x,p.y,p.r,0,6.283);x.fill()}
    }else if(p.k==='light'){
      p.ph+=p.sp;const a=p.a*(.65+.35*Math.sin(p.ph*3)),g=x.createRadialGradient(p.x,p.y,p.r*.1,p.x,p.y,p.r);
      g.addColorStop(0,'rgba('+p.c+','+a+')');g.addColorStop(.7,'rgba('+p.c+','+a*.5+')');g.addColorStop(1,'rgba('+p.c+',0)');x.fillStyle=g;x.beginPath();x.arc(p.x,p.y,p.r,0,6.283);x.fill();
      if(SFX.mode==='xmas'){x.fillStyle='rgba(255,240,205,'+Math.min(.8,a*5)+')';x.beginPath();x.arc(p.x,p.y,2.2,0,6.283);x.fill()}
    }else if(p.k==='leaf'||p.k==='petal'){
      p.y+=p.vy;p.x+=p.vx+Math.sin(p.ph)*p.sw;p.rot+=p.vr;if(p.k==='leaf')p.fl+=p.vf;
      if(p.y>H+20){p.y=-20;p.x=R(0,W)}if(p.x>W+20)p.x=-20;if(p.x<-20)p.x=W+20;
      x.save();x.translate(p.x,p.y);x.rotate(p.rot);
      if(p.k==='leaf'){x.scale(Math.cos(p.fl),1);const s=p.s;x.fillStyle='rgba('+p.c+','+p.a+')';x.beginPath();x.moveTo(0,-s);x.bezierCurveTo(s*.9,-s*.5,s*.8,s*.5,0,s);x.bezierCurveTo(-s*.8,s*.5,-s*.9,-s*.5,0,-s);x.fill();
        x.strokeStyle='rgba(30,12,4,'+p.a*.5+')';x.lineWidth=.7;x.beginPath();x.moveTo(0,-s);x.lineTo(0,s);x.stroke()}
      else{x.fillStyle='rgba(255,170,190,'+p.a+')';x.beginPath();x.ellipse(0,0,p.s*.55,p.s,0,0,6.283);x.fill()}
      x.restore();
    }else if(p.k==='mote'){
      p.y+=p.vy;p.x+=p.vx+Math.sin(p.ph)*.15;if(p.y<-5){p.y=H+5;p.x=R(0,W)}
      x.fillStyle='rgba(255,214,140,'+p.a*(.5+.5*Math.sin(p.ph*4))+')';x.beginPath();x.arc(p.x,p.y,p.r,0,6.283);x.fill();
    }else if(p.k==='ember'){
      p.y+=p.vy;p.x+=p.vx+Math.sin(p.ph)*.3;if(p.y<-8){p.y=H+8;p.x=R(0,W)}
      const a=p.a*(.6+.4*Math.sin(p.ph*5)),g=x.createRadialGradient(p.x,p.y,0,p.x,p.y,p.r*4);g.addColorStop(0,'rgba(255,170,70,'+a+')');g.addColorStop(1,'rgba(255,110,20,0)');x.fillStyle=g;x.beginPath();x.arc(p.x,p.y,p.r*4,0,6.283);x.fill();
    }else if(p.k==='fog'){
      p.x+=p.vx;if(p.x>W+p.r)p.x=-p.r;if(p.x<-p.r)p.x=W+p.r;
      const g=x.createRadialGradient(p.x,p.y,0,p.x,p.y,p.r);g.addColorStop(0,'rgba('+p.c+','+p.a+')');g.addColorStop(1,'rgba('+p.c+',0)');x.fillStyle=g;x.beginPath();x.arc(p.x,p.y,p.r,0,6.283);x.fill();
    }else if(p.k==='bubble'){
      p.y+=p.vy;p.x+=Math.sin(p.ph*2)*.4;if(p.y<-10){p.y=H+10;p.x=R(0,W)}
      x.strokeStyle='rgba(240,205,120,'+p.a+')';x.lineWidth=1;x.beginPath();x.arc(p.x,p.y,p.r,0,6.283);x.stroke();
      x.fillStyle='rgba(255,245,215,'+p.a*.9+')';x.beginPath();x.arc(p.x-p.r*.3,p.y-p.r*.3,p.r*.22,0,6.283);x.fill();
    }else if(p.k==='glit'){
      p.l+=1;if(p.l>p.m){p.x=R(0,W);p.y=R(0,H);p.l=0;p.m=R(60,160);p.s=R(2,5)}
      const f=Math.sin(p.l/p.m*Math.PI),a=f*p.a;x.strokeStyle='rgba('+p.c+','+a+')';x.lineWidth=1;x.beginPath();
      x.moveTo(p.x-p.s*2,p.y);x.lineTo(p.x+p.s*2,p.y);x.moveTo(p.x,p.y-p.s*2);x.lineTo(p.x,p.y+p.s*2);x.stroke();
      x.fillStyle='rgba('+p.c+','+a*.8+')';x.beginPath();x.arc(p.x,p.y,p.s*.5,0,6.283);x.fill();
    }
  });
  if(hh)x.restore();
}
function seasonSync(){
  seasonStop();SEAS=[];
  if(!P.season||matchMedia('(prefers-reduced-motion:reduce)').matches)return;
  const mode=seasonMode();if(!mode)return;
  if(!document.getElementById('sfxcss')){const st=document.createElement('style');st.id='sfxcss';st.textContent=`
#seasonfx{position:fixed;inset:0;z-index:3;pointer-events:none}
#seasonvg{position:fixed;inset:0;z-index:2;pointer-events:none;opacity:0;transition:opacity 2.5s;overflow:hidden}#seasonvg.on{opacity:1}
body.sx-xmas #seasonvg{background:radial-gradient(ellipse at 50% -10%,rgba(255,214,140,.12),transparent 55%),radial-gradient(ellipse at 0% 100%,rgba(122,18,34,.2),transparent 50%),radial-gradient(ellipse at 100% 100%,rgba(16,72,50,.2),transparent 50%)}
body.sx-autumn #seasonvg{background:radial-gradient(ellipse at 100% 0%,rgba(255,160,60,.12),transparent 55%),radial-gradient(ellipse at 0% 100%,rgba(120,50,20,.15),transparent 50%)}
body.sx-autumn #seasonvg::after{content:"";position:absolute;inset:-20%;background:repeating-linear-gradient(112deg,rgba(255,190,100,.055) 0 60px,transparent 60px 210px);filter:blur(30px);animation:shaft9 18s ease-in-out infinite alternate}
@keyframes shaft9{from{transform:translateX(-4%);opacity:.55}to{transform:translateX(4%);opacity:1}}
body.sx-halloween #seasonvg{background:radial-gradient(circle at 88% 8%,rgba(255,196,120,.14),transparent 26%),radial-gradient(ellipse at 50% 120%,rgba(255,110,20,.15),transparent 55%),radial-gradient(ellipse at 0% 0%,rgba(80,30,130,.18),transparent 50%)}
body.sx-halloween #seasonvg::after{content:"";position:absolute;inset:0;background:radial-gradient(ellipse at center,transparent 45%,rgba(10,0,20,.5) 100%);animation:flk9 6s infinite}
body.sx-valentine #seasonvg{background:radial-gradient(ellipse at 100% 0%,rgba(255,150,180,.13),transparent 55%),radial-gradient(ellipse at 0% 100%,rgba(170,50,90,.18),transparent 50%)}
body.sx-newyear #seasonvg{background:radial-gradient(ellipse at 50% -10%,rgba(240,200,110,.13),transparent 55%),radial-gradient(ellipse at 50% 120%,rgba(30,40,110,.28),transparent 60%)}
body.sx-xmas nav,body.sx-newyear nav{box-shadow:0 1px 0 #c9a24b66,0 2px 0 #ffffff10!important}
body.sx-valentine nav{box-shadow:0 1px 0 #d9a0a866,0 2px 0 #ffffff10!important}
body.sx-halloween nav{box-shadow:0 1px 0 #7a4cb066,0 2px 0 #ffffff10!important}
body.sx-xmas .slide h1::before,`;document.head.appendChild(st)}
  SFX.mode=mode;document.body.classList.add('sx-'+mode);
  const vg=document.createElement('div');vg.id='seasonvg';document.body.appendChild(vg);requestAnimationFrame(()=>vg.classList.add('on'));
  const c=document.createElement('canvas');c.id='seasonfx';document.body.appendChild(c);SFX.c=c;
  c.width=innerWidth;c.height=innerHeight;SFX.ps=sfxInit(mode,c.width,c.height);SFX.raf=requestAnimationFrame(sfxLoop);
}

/* ---------- swipe picker ---------- */
const SW={deck:[],i:0,yes:0};
function openSwipe(){SW.deck=sh(S.movies.filter(m=>!m.watched&&!m.mylist&&!(m.diary||[]).length)).slice(0,30);SW.i=0;SW.yes=0;if(!SW.deck.length){toast('Nothing new to swipe on');return}swDraw()}
function swDraw(){
  const m=SW.deck[SW.i];
  if(!m){showModal(`<button class="x" data-act="close">&#10005;</button><div class="setm" style="text-align:center"><h2>All swiped</h2><div class="hint">You added ${SW.yes} film${SW.yes===1?'':'s'} to your watchlist.</div><div class="acts" style="justify-content:center"><button class="btn r" data-x="z:swipe">Swipe again</button><button class="btn g" data-x="z:films">See watchlist</button></div></div>`);if(SW.yes)confetti(40);return}
  showModal(`<button class="x" data-act="close">&#10005;</button><div class="setm" id="swroot" style="text-align:center"><h2>Swipe picker</h2><div class="hint">Right = watchlist &middot; Left = skip &middot; ${SW.i+1}/${SW.deck.length}</div>
   <div class="swd"><div class="swc" id="swc">${pt(m)}<div class="swl y">WATCH</div><div class="swl n">SKIP</div><div class="swi"><b>${esc(lab(m))}</b><span>${[rt(m),(m.genres||[]).slice(0,2).join(', '),m.rating?'\u2605 '+m.rating.toFixed(1):''].filter(Boolean).join(' \u00b7 ')}</span></div></div></div>
   <div class="swb"><button data-x="z:swno" title="Skip">&#10005;</button><button data-x="z:swinfo" title="Details">i</button><button data-x="z:swyes" title="Watchlist" style="color:#f5c518">&#9829;</button></div></div>`);
  const c=$('#swc');let sx=0,dx=0,dn=false;
  c.addEventListener('pointerdown',e=>{dn=true;sx=e.clientX;dx=0;c.setPointerCapture(e.pointerId);c.style.transition='none'});
  c.addEventListener('pointermove',e=>{if(!dn)return;dx=e.clientX-sx;c.style.transform=`translateX(${dx}px) rotate(${dx/14}deg)`;
    c.querySelector('.swl.y').style.opacity=Math.max(0,dx/110);c.querySelector('.swl.n').style.opacity=Math.max(0,-dx/110)});
  const up=()=>{if(!dn)return;dn=false;if(dx>110)swGo(true);else if(dx<-110)swGo(false);else{c.style.transition='transform .25s';c.style.transform='';c.querySelectorAll('.swl').forEach(l=>l.style.opacity=0)}};
  c.addEventListener('pointerup',up);c.addEventListener('pointercancel',up);
}
async function swGo(yes){
  const m=SW.deck[SW.i],c=$('#swc');if(!m||!c)return;c.style.transition='transform .35s,opacity .35s';c.style.transform=`translateX(${yes?600:-600}px) rotate(${yes?30:-30}deg)`;c.style.opacity=0;
  if(yes){SW.yes++;api('/api/mylist',{id:m.id,value:true})}
  setTimeout(async()=>{SW.i++;if(SW.i>=SW.deck.length||SW.i%10===0)await loadMovies();swDraw()},320);
}

/* ---------- trivia duel ---------- */
const TD={p:['Player 1','Player 2'],s:[0,0],i:0,n:10,q:null,done:false};
function qGen(){
  const L=S.movies,dir=L.filter(m=>m.director),yr=L.filter(m=>m.year),cs=L.filter(m=>(m.cast||[]).length),tg=L.filter(m=>m.tagline&&m.tagline.length>12),rtm=L.filter(m=>m.runtime>0);
  const types=[];if(dir.length>=4)types.push('d');if(yr.length>=4)types.push('y');if(cs.length>=4)types.push('c');if(tg.length>=4)types.push('t');if(rtm.length>=2)types.push('r');
  if(!types.length)return null;const k=pick(types);
  if(k==='d'){const m=pick(dir),a=m.director.split(', ')[0],o=new Set([a]);sh(dir).forEach(x=>{if(o.size<4)o.add(x.director.split(', ')[0])});return {q:`Who directed ${m.title}?`,o:sh([...o]),a}}
  if(k==='y'){const m=pick(yr),o=new Set([String(m.year)]);let t=0;while(o.size<4&&t++<60)o.add(String(m.year+rnd(31)-15));return {q:`Which year was ${m.title} released?`,o:sh([...o]),a:String(m.year)}}
  if(k==='c'){const m=pick(cs),a=m.cast[0],o=new Set([a]);sh(cs).forEach(x=>{const n=x.cast[0];if(o.size<4&&!m.cast.includes(n))o.add(n)});return {q:`Which actor stars in ${m.title}?`,o:sh([...o]),a}}
  if(k==='t'){const m=pick(tg),o=new Set([m.title]);sh(tg).forEach(x=>{if(o.size<4)o.add(x.title)});return {q:`Which film has the tagline \u201c${m.tagline}\u201d?`,o:sh([...o]),a:m.title}}
  const a=pick(rtm);let b=pick(rtm),t=0;while((b.id===a.id||b.runtime===a.runtime)&&t++<30)b=pick(rtm);const w=a.runtime>b.runtime?a:b;return {q:'Which film is longer?',o:sh([a.title,b.title]),a:w.title};
}
function openDuel(){
  showModal(`<button class="x" data-act="close">&#10005;</button><div class="setm"><h2>Trivia duel</h2><div class="hint">Two players take turns answering questions about your library.</div>
   <div class="frow"><input class="in2" id="td1" value="${esc(TD.p[0])}"><input class="in2" id="td2" value="${esc(TD.p[1])}"></div>
   <div class="frow"><select id="tdn"><option value="6">6 questions</option><option value="10" selected>10 questions</option><option value="16">16 questions</option></select></div>
   <div class="acts"><button class="btn r" data-x="z:tdgo">Start duel</button></div></div>`);
}
function tdStart(){TD.p=[($('#td1').value||'Player 1').slice(0,14),($('#td2').value||'Player 2').slice(0,14)];TD.n=+$('#tdn').value;TD.s=[0,0];TD.i=0;tdNext()}
function tdNext(){if(TD.i>=TD.n){tdEnd();return}TD.q=qGen();if(!TD.q){toast('Not enough film details yet');return}TD.done=false;tdDraw()}
function tdDraw(res){
  const who=TD.i%2,q=TD.q;
  showModal(`<button class="x" data-act="close">&#10005;</button><div class="setm"><h2>Trivia duel</h2><div class="tds">${TD.p.map((p,i)=>`<div class="${who===i?'me':''}">${esc(p)}<b>${TD.s[i]}</b></div>`).join('')}</div>
   <div class="hint" style="text-align:center">Question ${TD.i+1} of ${TD.n} &middot; <b style="color:#fff">${esc(TD.p[who])}</b>, your turn</div><div class="tdq">${esc(q.q)}</div>
   <div class="tdo">${q.o.map((o,i)=>`<button class="qo ${res?(o===q.a?'right':(res.p===i?'wrong':'')):''}" data-x="z:tdpick" data-i="${i}" ${res?'disabled':''}>${esc(o)}</button>`).join('')}</div>
   ${res?`<div class="acts" style="justify-content:center;margin-top:12px"><button class="btn r s" data-x="z:tdnext">${TD.i+1>=TD.n?'Results':'Next'}</button></div>`:''}</div>`);
}
function tdPick(i){if(TD.done)return;TD.done=true;const ok=TD.q.o[i]===TD.q.a;if(ok)TD.s[TD.i%2]++;tdDraw({p:i})}
function tdEnd(){const [a,b]=TD.s,w=a===b?null:(a>b?0:1);
  showModal(`<button class="x" data-act="close">&#10005;</button><div class="setm" style="text-align:center"><div style="font-size:70px">${w===null?'\uD83E\uDD1D':'\uD83C\uDFC6'}</div><h2>${w===null?'It\'s a tie!':esc(TD.p[w])+' wins!'}</h2>
   <div class="tds"><div>${esc(TD.p[0])}<b>${a}</b></div><div>${esc(TD.p[1])}<b>${b}</b></div></div><div class="acts" style="justify-content:center"><button class="btn r" data-x="z:duel">Rematch</button></div></div>`);confetti(60)}

/* ---------- poster scratch-off ---------- */
const SC={m:null,opts:[],streak:0,done:false};
function openScratch(keep){
  const pool=S.movies.filter(m=>m.poster);if(pool.length<4){toast('Need at least 4 posters');return}
  if(!keep)SC.streak=0;const m=pick(pool);SC.m=m;SC.done=false;const o=new Set([m.title]);sh(pool).forEach(x=>{if(o.size<4)o.add(x.title)});SC.opts=sh([...o]);scDraw();
}
function scDraw(res){
  showModal(`<button class="x" data-act="close">&#10005;</button><div class="setm" style="text-align:center"><h2>Scratch-off</h2><div class="hint">Scratch the poster with your mouse or finger, then guess. Streak <b style="color:#ffd166">${SC.streak}</b></div>
   <div class="scw">${pt(SC.m)}${res?'':'<canvas id="scc" width="220" height="330"></canvas>'}</div>
   <div class="tdo">${SC.opts.map((o,i)=>`<button class="qo ${res?(o===SC.m.title?'right':(res.p===i?'wrong':'')):''}" data-x="z:scpick" data-i="${i}" ${res?'disabled':''}>${esc(o)}</button>`).join('')}</div>
   ${res?`<div class="acts" style="justify-content:center;margin-top:12px"><button class="btn r s" data-x="z:scnext">${res.ok?'Next':'New round'}</button></div>`:''}</div>`);
  const cv=$('#scc');if(!cv)return;const cx=cv.getContext('2d');
  const g=cx.createLinearGradient(0,0,220,330);g.addColorStop(0,'#aab4be');g.addColorStop(.5,'#d9dfe5');g.addColorStop(1,'#8d98a3');cx.fillStyle=g;cx.fillRect(0,0,220,330);
  cx.fillStyle='#0003';cx.font='bold 18px sans-serif';cx.textAlign='center';for(let y=40;y<330;y+=60)cx.fillText('SCRATCH HERE',110,y);
  cx.globalCompositeOperation='destination-out';let dn=false;
  const pt_=e=>{const r=cv.getBoundingClientRect();return [(e.clientX-r.left)*220/r.width,(e.clientY-r.top)*330/r.height]};
  const dot=e=>{const [x,y]=pt_(e);cx.beginPath();cx.arc(x,y,17,0,6.283);cx.fill()};
  cv.addEventListener('pointerdown',e=>{dn=true;cv.setPointerCapture(e.pointerId);dot(e)});cv.addEventListener('pointermove',e=>{if(dn)dot(e)});cv.addEventListener('pointerup',()=>dn=false);
}
function scPick(i){if(SC.done)return;SC.done=true;const ok=SC.opts[i]===SC.m.title;if(ok){SC.streak++;confetti(24)}else SC.streak=0;scDraw({p:i,ok})}

/* ---------- trailer wall ---------- */
function openWall(){
  const l=sh(S.movies.filter(m=>m.trailer)).slice(0,6);if(!l.length){toast('No trailers found yet');return}
  showModal(`<button class="x" data-act="close">&#10005;</button><div class="setm" style="max-width:1100px"><h2>Trailer wall</h2><div class="hint">Muted trailers. Click one to open the film. Needs internet.</div>
   <div class="twg">${l.map(m=>`<div class="twt" data-info="${m.id}">${ytFrame(m.trailer,true,true,false)}<span>${esc(lab(m))}</span></div>`).join('')}</div></div>`);
  const md=document.querySelector('#mroot .modal');if(md)md.style.width='min(1100px,100%)';
}

/* ---------- theatre mode + mini player ---------- */
const TH={on:false,t:null};
const _play=play;
play=function(id){
  if(!P.theatre||TH.on||(typeof TVM!=='undefined'&&TVM.on))return go(id);
  const m=mv(id);if(!m)return go(id);TH.on=true;const el=$('#th');
  el.innerHTML=`<div class="thc l"></div><div class="thc r"></div><div class="thx"><div class="ths">${pt(m)}</div><small>NOW SHOWING</small><h1>${esc(lab(m))}</h1></div>`;
  el.className='on';setTimeout(()=>el.classList.add('open'),80);
  const end=()=>{if(!TH.on)return;TH.on=false;clearTimeout(TH.t);el.className='';el.innerHTML='';go(id)};
  TH.t=setTimeout(end,2600);el.onclick=end;
};
async function go(id){const r=await _play(id);if(r!==undefined&&r&&r.error)return r;miniStart(id);return r}
const MP={id:'',t0:0,tm:null};
function miniStart(id){const m=mv(id);if(!m)return;MP.id=id;MP.t0=Date.now();clearInterval(MP.tm);miniDraw();MP.tm=setInterval(miniTick,1000)}
function miniDraw(){const m=mv(MP.id),el=$('#mini');if(!m){el.className='';return}
  el.innerHTML=`<div class="pt10">${poster(m)}</div><div><b>${esc(m.title)}</b><span><span class="eq"><i></i><i></i><i></i></span>Playing in mpv &middot; <span id="mptm">0:00</span></span></div>
   <button class="btn g s" data-info="${m.id}">Details</button><button class="btn g s" data-x="z:mpw">&#10003; Watched</button><button class="btn g s" data-x="z:mpx">&#10005;</button>`;el.className='on'}
function miniTick(){const e=$('#mptm');if(!e)return;const s=Math.floor((Date.now()-MP.t0)/1000);e.textContent=Math.floor(s/60)+':'+String(s%60).padStart(2,'0');
  const m=mv(MP.id);if(m&&s>((m.runtime||120)+15)*60)miniStop()}
function miniStop(){clearInterval(MP.tm);MP.id='';$('#mini').className=''}

/* ---------- drag to rate / list + right-click menu ---------- */
function trayHtml(){
  const cs=[...new Set(S.movies.flatMap(m=>m.colls||[]))].sort();
  return `<div class="tz" data-z="list"><b>&#9829;</b>Watchlist</div><div class="tz" data-z="seen"><b>&#10003;</b>Watched</div>${cs.map(c=>`<div class="tz" data-z="c:${esc(c)}"><b>&#9776;</b>${esc(c)}</div>`).join('')}
   ${[1,2,3,4,5].map(n=>`<div class="tz" data-z="r:${n}"><b>${'\u2605'.repeat(n)}</b>${n} star${n>1?'s':''}</div>`).join('')}`;
}
let DG=null;
document.addEventListener('dragstart',e=>{const c=e.target.closest&&e.target.closest('.card');if(!c||modalOpen)return;DG=c.dataset.id;try{e.dataTransfer.setData('text/plain',DG);e.dataTransfer.effectAllowed='copy'}catch(x){}
  const t=$('#tray');t.innerHTML=trayHtml();t.classList.add('on');const p=$('#pv');if(p)p.remove()});
document.addEventListener('dragend',()=>{DG=null;$('#tray').classList.remove('on')});
document.addEventListener('dragover',e=>{const z=e.target.closest&&e.target.closest('.tz');if(z&&DG){e.preventDefault();z.classList.add('ov')}});
document.addEventListener('dragleave',e=>{const z=e.target.closest&&e.target.closest('.tz');if(z)z.classList.remove('ov')});
document.addEventListener('drop',async e=>{const z=e.target.closest&&e.target.closest('.tz');if(!z||!DG)return;e.preventDefault();const id=DG;DG=null;$('#tray').classList.remove('on');
  const k=z.dataset.z;let r;
  if(k==='list')r=await api('/api/mylist',{id,value:true});else if(k==='seen')r=await api('/api/watched',{id,value:true});
  else if(k.startsWith('c:'))r=await api('/api/coll',{op:'add',name:k.slice(2),id});else if(k.startsWith('r:'))r=await api('/api/rating',{id,value:+k.slice(2)});
  if(r&&r.error){toast(r.error);return}await loadMovies();toast(k==='list'?'Added to watchlist':k==='seen'?'Marked watched':k.startsWith('r:')?'Rated '+k.slice(2)+' stars':'Added to '+k.slice(2))});
function ctxClose(){$('#ctx').style.display='none'}
document.addEventListener('contextmenu',e=>{const c=e.target.closest&&e.target.closest('.card');if(!c||modalOpen)return;const m=mv(c.dataset.id);if(!m)return;e.preventDefault();
  const el=$('#ctx');el.innerHTML=`<div data-z2="play">&#9654; Play in mpv</div><div data-z2="info">&#9432; Details</div><div data-z2="list">${m.mylist?'&#9829; Remove from watchlist':'+ Add to watchlist'}</div><div data-z2="seen">${m.watched?'Mark as unwatched':'&#10003; Mark as watched'}</div>
   <div class="cst">${[1,2,3,4,5].map(n=>`<span data-z2="r${n}" class="${m.my_rating>=n?'on':''}">\u2605</span>`).join('')}</div><div data-z2="hide">Remove from library</div>`;el.dataset.id=m.id;
  el.style.display='block';el.style.left=Math.min(e.clientX,innerWidth-220)+'px';el.style.top=Math.min(e.clientY,innerHeight-260)+'px'});
document.addEventListener('click',async e=>{
  const z=e.target.closest&&e.target.closest('[data-z2]');if(!z){if(!e.target.closest('#ctx'))ctxClose();return}
  const id=$('#ctx').dataset.id,m=mv(id),k=z.dataset.z2;ctxClose();if(!m)return;
  if(k==='play')play(id);else if(k==='info')openDetails(id);
  else if(k==='list'){await api('/api/mylist',{id,value:!m.mylist});await loadMovies()}else if(k==='seen'){await api('/api/watched',{id,value:!m.watched});await loadMovies()}
  else if(k.startsWith('r')){const rr=await api('/api/rating',{id,value:m.my_rating===+k.slice(1)?0:+k.slice(1)});await loadMovies();toast(rr&&rr.diary?'Rated and added to your diary':'Rated')}
  else if(k==='hide'){await api('/api/hide',{ids:[id]});await loadMovies();toast('Removed from library (file kept)')}
},true);
addEventListener('scroll',ctxClose,{passive:true});

/* ---------- parallax tilt ---------- */
let TL=null;
document.addEventListener('mousemove',e=>{
  if(!P.tilt||DG)return;const p=e.target.closest&&e.target.closest('.card .poster');
  if(TL&&TL!==p){TL.style.transform='';TL=null}
  if(!p||p.querySelector('.bk')||p.style.animation)return;TL=p;const r=p.getBoundingClientRect(),x=(e.clientX-r.left)/r.width-.5,y=(e.clientY-r.top)/r.height-.5;
  p.style.transform=`perspective(700px) rotateY(${x*14}deg) rotateX(${-y*14}deg)`;
},{passive:true});

/* ---------- keyboard shortcuts ---------- */
let GK=0;
const GMAP={h:'home',f:'all',d:'diary',r:'recap',w:'list',l:'colls',s:'series',t:'stats',q:'quiz',p:'trend'};
function openKeys(){
  const k=(a,b)=>`<kbd>${a}</kbd><span>${b}</span>`;
  showModal(`<button class="x" data-act="close">&#10005;</button><div class="setm"><h2>Keyboard shortcuts</h2><div class="ks">
   ${k('/','Search')}${k('R','Random film')}${k('?','This cheat sheet')}${k('Esc','Close any window')}
   ${k('G then H','Go to Home')}${k('G then F','Films')}${k('G then D','Diary')}${k('G then R','Recap')}${k('G then W','Watchlist')}${k('G then L','Lists')}
   ${k('G then S','Series')}${k('G then T','Stats')}${k('G then Q','Quiz')}${k('G then P','Popular')}${k('G then X','Extras menu')}</div></div>`);
}
document.addEventListener('keydown',e=>{
  const t=e.target,tag=t&&t.tagName;if(['INPUT','TEXTAREA','SELECT'].includes(tag)||(t&&t.isContentEditable)||e.ctrlKey||e.metaKey||e.altKey)return;
  if(typeof TVM!=='undefined'&&TVM.on)return;if(TH.on){return}
  const k=e.key;
  if(GK&&Date.now()-GK<1600){GK=0;const lk=k.toLowerCase();
    if(lk==='x'){const b=$('#xbtn');if(b)b.click();e.preventDefault();return}
    const v=GMAP[lk];if(v){const tb=document.querySelector('.tab[data-view="'+v+'"]');if(tb)tb.click();e.preventDefault();return}}
  if(k==='/'){e.preventDefault();$('#q').focus()}
  else if(k==='?'){e.preventDefault();openKeys()}
  else if(k==='r'||k==='R'){const b=$('#sur');if(b){e.preventDefault();b.click()}}
  else if(k==='g'||k==='G'){GK=Date.now()}
});

/* ---------- themes ---------- */
function themeApply(){const c=document.documentElement.classList;[...c].filter(x=>x.startsWith('th-')).forEach(x=>c.remove(x));if(THEME!=='default')c.add('th-'+THEME)}

/* ---------- render hooks: skeleton, page fade, empty states, bottom tabs ---------- */
let LASTV='';
const _lm10=loadMovies;loadMovies=async function(){const r=await _lm10.apply(this,arguments);S.loaded=true;return r};
function skeleton(){return `<div class="sk10"><div class="skh"></div>${[1,2].map(()=>`<div class="skr">${'<div class="skc"></div>'.repeat(12)}</div>`).join('')}</div>`}
const _r10=render;
render=function(){
  if(!S.loaded&&!S.movies.length){$('#app').innerHTML=skeleton();return}
  const key=S.view+'|'+(S.person||'')+'|'+((S.q||'').trim()?'q':'');
  _r10();
  if(key!==LASTV){LASTV=key;const a=$('#app');a.classList.remove('pgin');void a.offsetWidth;a.classList.add('pgin');setTimeout(()=>a.classList.remove('pgin'),500)}
  try{
    document.querySelectorAll('.card:not([draggable])').forEach(c=>c.setAttribute('draggable','true'));
    document.querySelectorAll('.empty:not(.e10)').forEach(el=>{el.classList.add('e10');const tx=el.textContent;
      const ic=/library is empty/i.test(tx)?'\uD83C\uDF9E\uFE0F':/list is empty/i.test(tx)?'\uD83C\uDF7F':/no results/i.test(tx)?'\uD83D\uDD0E':'\uD83C\uDFAC';
      el.insertAdjacentHTML('afterbegin','<div class="es-ic">'+ic+'</div>');
      if(/no results/i.test(tx))el.insertAdjacentHTML('beforeend','<button class="btn r" data-x="z:clr">Clear search</button>');
      else if(/list is empty/i.test(tx))el.insertAdjacentHTML('beforeend','<button class="btn r" data-x="z:all">Browse films</button>')});
    document.querySelectorAll('#btab button').forEach(b=>b.classList.toggle('on',b.dataset.v===S.view&&!S.person));
    popUpdate();
  }catch(e){}
};
$('#btab').innerHTML=[['home','\uD83C\uDFE0','Home'],['all','\uD83C\uDFAC','Films'],['diary','\uD83D\uDCD3','Diary'],['list','\uD83C\uDF7F','Watchlist'],['x','\u2728','Extras']].map(a=>`<button data-v="${a[0]}"><span>${a[1]}</span>${a[2]}</button>`).join('');
$('#btab').addEventListener('click',e=>{const b=e.target.closest('button');if(!b)return;if(b.dataset.v==='x'){$('#xbtn').click();return}const t=document.querySelector('.tab[data-view="'+b.dataset.v+'"]');if(t)t.click()});

/* ---------- Extras menu hooks ---------- */
window.__v10btns=function(b){return [
  b('z:swipe','\uD83D\uDC49','Swipe picker','Swipe right to add, left to skip'),b('z:duel','\u2694\uFE0F','Trivia duel','Two players, one library'),
  b('z:scratch','\uD83E\uDE99','Scratch-off','Scratch the poster, guess the film'),b('z:twall','\uD83D\uDCFA','Trailer wall','Six muted trailers at once'),
  b('z:keys','\u2328\uFE0F','Keyboard shortcuts','Press ? anytime')].join('')};
window.__v10look=function(){
  const r=(id,on,t)=>`<label><input type="checkbox" id="xz_${id}" ${on?'checked':''}> ${t}</label>`;
  return `<div class="xt">${r('theatre',P.theatre,'Theatre curtains before mpv')}${r('tilt',P.tilt,'Tilt posters')}${r('season',P.season,'Seasonal skin')}${r('pop',P.pop,'Popcorn meter')}
   <label>Theme <select id="xz_theme">${Object.keys(THEMES).map(k=>`<option value="${k}" ${k===THEME?'selected':''}>${THEMES[k]}</option>`).join('')}</select></label></div>`};
document.addEventListener('change',e=>{
  const id=e.target.id||'';if(!id.startsWith('xz_'))return;const k=id.slice(3);
  if(k==='theme'){THEME=e.target.value;Lw('ml_theme',THEME);themeApply();return}
  P[k]=e.target.checked;Ls({theatre:'ml_theatre',tilt:'ml_tilt',season:'ml_season',pop:'ml_pop'}[k],P[k]);
  if(k==='season')seasonSync();if(k==='pop')popUpdate();if(k==='tilt'&&!P.tilt&&TL){TL.style.transform='';TL=null}
});
document.addEventListener('click',e=>{
  const x=e.target.closest&&e.target.closest('[data-x^="z:"]');if(!x)return;const a=x.dataset.x.slice(2),d=x.dataset;
  if(a==='swipe')openSwipe();else if(a==='swyes')swGo(true);else if(a==='swno')swGo(false);else if(a==='swinfo'){const m=SW.deck[SW.i];if(m)openDetails(m.id)}
  else if(a==='duel')openDuel();else if(a==='tdgo')tdStart();else if(a==='tdpick')tdPick(+d.i);else if(a==='tdnext'){TD.i++;tdNext()}
  else if(a==='scratch')openScratch();else if(a==='scpick')scPick(+d.i);else if(a==='scnext')openScratch(true);
  else if(a==='twall')openWall();else if(a==='keys')openKeys();
  else if(a==='mpw'){if(MP.id)api('/api/watched',{id:MP.id,value:true}).then(()=>{loadMovies();toast('Marked watched')});miniStop()}else if(a==='mpx')miniStop();
  else if(a==='clr'){S.q='';$('#q').value='';render()}else if(a==='all'){const t=document.querySelector('.tab[data-view="all"]');if(t)t.click()}
  else if(a==='films'){closeModal();const t=document.querySelector('.tab[data-view="list"]');if(t)t.click()}
});
document.addEventListener('keydown',e=>{if(!$('#swroot'))return;if(e.key==='ArrowRight')swGo(true);else if(e.key==='ArrowLeft')swGo(false)});
themeApply();seasonSync();render();
})();


/* ===================== v10.1: speed, Toggles page, Film of the day, Year card, Gift-wrapped lists ===================== */
(function(){
const FF="'Segoe UI',system-ui,Arial,sans-serif";
const Lg=(k,d)=>{try{const v=localStorage.getItem(k);return v===null?d:v==='1'}catch(e){return d}};
const Ls=(k,v)=>{try{localStorage.setItem(k,v?'1':'0')}catch(e){}};
const Lv=(k,d)=>{try{const v=localStorage.getItem(k);return v===null?d:v}catch(e){return d}};
const pad=n=>String(n).padStart(2,'0');
const todayStr=()=>{const d=new Date();return d.getFullYear()+'-'+pad(d.getMonth()+1)+'-'+pad(d.getDate())};
const MON=['Jan','Feb','Mar','Apr','May','Jun','Jul','Aug','Sep','Oct','Nov','Dec'];
const byId=id=>S.movies.find(x=>x.id===id);

document.head.insertAdjacentHTML('beforeend','<style>'
+'.tgh{margin:22px 0 6px;font-weight:700;font-size:15px;color:#fff;letter-spacing:.3px}.tgh:first-child{margin-top:4px}'
+'.tg{display:flex;gap:10px;align-items:center;padding:7px 0;color:#bcc;font-size:14px;cursor:pointer}.tg input{flex:none}'
+'.tg select,.tgr select{margin-left:auto}.tgr{display:flex;gap:10px;align-items:center;padding:7px 0;color:#bcc;font-size:14px}'
+'.gmore{text-align:center;color:#8a99a8;font-size:13px;padding:0 0 50px}'
+'.fotd{margin:18px 4% 6px;display:flex;gap:20px;align-items:center;padding:16px 20px;border-radius:14px;background:linear-gradient(120deg,rgba(255,255,255,.09),rgba(255,255,255,.02));border:1px solid rgba(255,255,255,.12)}'
+'.fotd .fp{flex:none;width:96px;aspect-ratio:2/3;border-radius:8px;object-fit:cover;background:#222;display:flex;align-items:center;justify-content:center;text-align:center;font-size:12px;padding:6px;box-sizing:border-box;overflow:hidden;color:#fff}'
+'.fotd .fk{font-size:12px;letter-spacing:2px;color:#e5a00d;font-weight:700}.fotd h3{margin:4px 0 2px;font-size:24px;color:#fff}'
+'.fotd .fm{color:var(--mute);font-size:13px}.fotd .ft{color:#bcc;font-size:14px;margin:6px 0 10px;max-width:640px}'
+'.shp img{max-width:100%;max-height:60vh;display:block;margin:0 auto;border-radius:10px;box-shadow:0 8px 30px rgba(0,0,0,.5)}'
+'.gfc{display:grid;grid-template-columns:1fr 1fr;gap:10px;margin-bottom:14px}.gfc label{display:flex;flex-direction:column;gap:4px;font-size:12px;color:var(--mute)}'
+'.sres{width:100%;border-collapse:collapse;margin-top:14px;font-size:14px}.sres td{padding:7px 6px;border-bottom:1px solid rgba(255,255,255,.08);color:#cdd}.sres td:last-child{text-align:right;font-weight:700}'
+'.sg{color:#4cd27a}.sy{color:#f0c040}.sr{color:#ff6b6b}'
+'.sn{z-index:-1!important;opacity:.6!important}'
+'.tabmore{position:relative}.tabmore .ml{cursor:pointer;color:var(--mute);font-size:inherit;padding:6px 0;user-select:none}.tabmore:hover .ml,.tabmore.on .ml,.tabmore.open .ml{color:#fff}'
+'.mmenu{display:none;position:absolute;top:100%;left:-14px;margin-top:8px;min-width:150px;background:var(--bg);border:1px solid rgba(255,255,255,.12);border-radius:10px;padding:6px;box-shadow:0 12px 30px rgba(0,0,0,.6);z-index:80;flex-direction:column;gap:2px}'
+'.tabmore.open .mmenu{display:flex}.mmenu .tab{display:block;padding:9px 12px;border-radius:6px}.mmenu .tab:hover{background:rgba(255,255,255,.08)}.mmenu .tab::after{display:none}'
+'@media(max-width:760px){.tabmore{display:none}}'
+'.gtabs{margin-bottom:6px}.gtabs div{font-weight:700}'
+'.ilb{font-size:12px;margin-left:6px;letter-spacing:.5px;font-weight:600}@media(max-width:1000px){.ilb{display:none}}'
+'.seen{width:auto!important;height:auto!important;padding:3px 8px!important;border-radius:11px!important;font-size:10.5px!important;letter-spacing:.6px}.seen::after{content:" WATCHED";font-weight:800}'
+'.gs{text-align:left;max-width:480px;margin:18px auto;color:#bcc;line-height:1.7}'
+'</style>');

/* ---------- canvas helpers ---------- */
const loadImg=u=>new Promise(r=>{const i=new Image();i.onload=()=>r(i);i.onerror=()=>r(null);i.src=u});
function rr(x,X,Y,w,h,r){x.beginPath();x.moveTo(X+r,Y);x.arcTo(X+w,Y,X+w,Y+h,r);x.arcTo(X+w,Y+h,X,Y+h,r);x.arcTo(X,Y+h,X,Y,r);x.arcTo(X,Y,X+w,Y,r);x.closePath()}
function wrapLines(x,t,mw,max){const ws=String(t).split(/\s+/),o=[];let l='';for(const w of ws){const tt=l?l+' '+w:w;if(x.measureText(tt).width>mw&&l){o.push(l);l=w}else l=tt}o.push(l);
  if(o.length>max){o.length=max;let s=o[max-1];while(s.length>1&&x.measureText(s+'\u2026').width>mw)s=s.slice(0,-1);o[max-1]=s+'\u2026'}return o}
function wrapT(x,t,X,Y,mw,lh,max){const L=wrapLines(x,t,mw,max);L.forEach((s,i)=>x.fillText(s,X,Y+i*lh));return L.length}
function drawPoster(x,m,img,X,Y,w,h,r){
  x.save();x.shadowColor='rgba(0,0,0,.55)';x.shadowBlur=24;x.shadowOffsetY=10;rr(x,X,Y,w,h,r);x.fillStyle='#222';x.fill();x.restore();
  x.save();rr(x,X,Y,w,h,r);x.clip();
  if(img){const s=Math.max(w/img.width,h/img.height),dw=img.width*s,dh=img.height*s;x.drawImage(img,X+(w-dw)/2,Y+(h-dh)/2,dw,dh)}
  else{x.fillStyle='hsl('+hue(m.title)+',45%,28%)';x.fillRect(X,Y,w,h);x.fillStyle='#fff';x.textAlign='center';x.font='700 '+Math.round(w/9)+'px '+FF;wrapT(x,m.title,X+w/2,Y+h/2,w-20,Math.round(w/8),4)}
  x.restore();
}
const SHARE={cv:null,name:'letterboxd.png'};
function saveImg(){const cv=SHARE.cv;if(!cv)return;cv.toBlob(b=>{const a=document.createElement('a');a.href=URL.createObjectURL(b);a.download=SHARE.name;document.body.appendChild(a);a.click();a.remove();setTimeout(()=>URL.revokeObjectURL(a.href),4000);toast('Saved to your Downloads folder')},'image/png')}
function copyImg(){const cv=SHARE.cv;if(!cv)return;
  if(!(navigator.clipboard&&window.ClipboardItem)){toast('Copy is not supported here. Use Save image.');return}
  cv.toBlob(b=>navigator.clipboard.write([new ClipboardItem({'image/png':b})]).then(()=>toast('Image copied')).catch(()=>toast('Could not copy. Use Save image.')),'image/png')}
function shareModal(title,cv,name){
  SHARE.cv=cv;SHARE.name=name;
  showModal(`<button class="x" data-act="close">&#10005;</button><div class="setm"><h2>${esc(title)}</h2><div class="shp"><img id="shimg" alt=""></div>
   <div class="acts" style="margin-top:16px"><button class="btn r s" data-x="z2:save">Save image</button><button class="btn g s" data-x="z2:copy">Copy image</button></div></div>`);
  $('#shimg').src=cv.toDataURL('image/png');
}

/* ---------- 1. SPEED: big libraries load in pieces ---------- */
const CH=150;
const _gv=gridView;
gridView=function(list,title,tools){
  const lim=Math.max(CH,S.gridN||0);
  let h;
  if(list.length<=lim+40){S._gl=null;h=_gv(list,title,tools)}
  else{S._gl=list;S._gc=lim;
    h=_gv(list.slice(0,lim),title,tools).replace(/>\d+ films<\/span>/,'>'+list.length+' films</span>')
     +`<div id="gmore" class="gmore">Showing ${lim} of ${list.length} films. The rest load as you scroll.</div>`}
  if(title==='My List')h=h.replace('</span></div><div class="grid">','</span><button class="btn g s" data-x="z2:gift" style="margin-left:12px">Gift-wrap this list</button></div><div class="grid">');
  return h;
};
function more(){
  const s=S._gl,g=document.querySelector('#app .grid'),m=$('#gmore');if(!s||!g||!m)return;
  let added=false;
  while(S._gc<s.length&&m.getBoundingClientRect().top<innerHeight+900){
    const part=s.slice(S._gc,S._gc+CH);g.insertAdjacentHTML('beforeend',part.map(c=>card(c)).join(''));S._gc+=part.length;S.gridN=S._gc;added=true;
    if(S._gc>=s.length){m.remove();break}m.textContent='Showing '+S._gc+' of '+s.length+' films. The rest load as you scroll.'}
  if(added){try{paintCards()}catch(e){}}
}
addEventListener('scroll',more,{passive:true});
let lv,lq,lp;const _rn=render;
render=function(){if(S.view!==lv||S.q!==lq||S.person!==lp){S.gridN=0;lv=S.view;lq=S.q;lp=S.person}_rn();more();try{moreSync()}catch(e){}};
document.addEventListener('change',e=>{if(e.target.closest&&e.target.closest('#app'))S.gridN=0},true);

/* ---------- 2. TOGGLES PAGE (all switches in one place) ---------- */
window.togglesBody=function(st){
  const cb=(id,on,t,dis)=>`<label class="tg"><input type="checkbox" id="${id}" ${on?'checked':''} ${dis?'disabled':''}><span>${t}</span></label>`;
  const th=Lv('ml_theme','default'),TH={default:'Default',noir:'Noir',neon:'Neon',paper:'Paper',red:'Cinema Red',midnight:'Midnight',emerald:'Emerald',mocha:'Mocha'};
  const cw=parseInt(getComputedStyle(document.documentElement).getPropertyValue('--cw'))||190;
  return `<div class="hint">Every on/off switch in the app lives here. Changes save as you click.</div>
  <div class="tgh">Home</div>
  ${cb('v101_fotd',Lg('ml_fotd',true),'Show "Film of the day" on Home')}
  <div class="tgh">Trailers &amp; previews</div>
  ${cb('pvset',localStorage.getItem('ml_pv')!=='0','Play a trailer preview when you hover a poster (needs internet)')}
  ${v7Opts().replace(/class="hint"/g,'class="tg"')}
  <div class="tgh">Look &amp; feel</div>
  <label class="tgr">Poster size <input type="range" id="cwset" min="130" max="280" value="${cw}"></label>
  <label class="tgr">Theme <select id="xz_theme">${Object.keys(TH).map(k=>`<option value="${k}" ${k===th?'selected':''}>${TH[k]}</option>`).join('')}</select></label>
  ${cb('xz_season',Lg('ml_season',true),'Seasonal skin')}
  ${cb('xz_tilt',Lg('ml_tilt',true),'Tilt posters when you move the mouse')}
  ${cb('xz_pop',Lg('ml_pop',true),'Popcorn meter')}
  ${cb('xz_theatre',Lg('ml_theatre',true),'Theatre curtains before mpv opens')}
  ${cb('x9_mq',Lg('ml_mq',true),'Marquee lights')}
  ${cb('x9_lbx',Lg('ml_lbx',false),'Letterbox bars and film grain')}
  ${cb('x9_flip',Lg('ml_flip',false),'Click a poster to flip it')}
  ${cb('x9_dust',Lg('ml_dust',true),'Projector dust on Home')}
  ${cb('x9_tod',Lg('ml_tod',true),'Time-of-day colours')}
  ${cb('x9_atm',Lg('ml_atm',true),'Genre atmospheres in details')}
  <div class="tgh">Sound &amp; screen</div>
  ${cb('xs_sound',Lg('ml_snd',false),'Sound effects')}
  ${cb('xs_spot',Lg('ml_spot',true),'Backdrop spotlight')}
  ${cb('xs_idle',Lg('ml_idle',true),'Poster wall after 5 minutes idle')}
  <div class="tgh">Scanning &amp; launch</div>
  ${cb('o_scan',st.auto_scan,'Look for new movies in the background (about once a minute) and mark them New')}
  ${cb('o_app',st.app_window,'Open in its own window, without the browser address bar (next start)')}
  ${cb('o_resume',st.auto_resume,'Remember where I stop watching in mpv (Continue watching)')}
  ${cb('o_quit',st.quit_on_close,'Quit the app when I close its window (it stays on while a movie is running)')}
  ${cb('o_start',st.autostart,'Start with Windows'+(st.can_autostart?'':' (Windows only)'),!st.can_autostart)}`;
};
document.addEventListener('change',e=>{
  if(e.target.id==='v101_fotd'){Ls('ml_fotd',e.target.checked);render();toast('Saved')}
  else if(/^(xz_|x9_|xs_|pvset|v7)/.test(e.target.id||'')&&e.target.id!=='xz_theme')toast('Saved');
});
/* Extras no longer repeats the switches: they are all on the Toggles page */
const _sm=showModal;
showModal=function(h){_sm(h);
  if(typeof h==='string'&&h.indexOf('<h2>Extras</h2>')>=0){
    document.querySelectorAll('#mroot .xt').forEach(n=>n.remove());
    const g=document.querySelector('#mroot .xg');
    if(g)g.insertAdjacentHTML('afterend','<div class="hint" style="margin-top:14px"><a class="pl" data-x="z2:toggles">&#9881; Sounds, themes and other switches: Settings &gt; Toggles</a></div>');
  }};
const _b=window.__v10btns;
window.__v10btns=function(b){return (_b?_b(b):'')+[
  b('z2:fotd','\uD83C\uDF9E\uFE0F','Film of the day','Today\'s pick, the same all day'),
  b('z2:gift','\uD83C\uDF81','Gift-wrapped lists','Share a list as a pretty image'),
  b('z2:recap','\uD83D\uDCC5','Year in review card','Save your year as an image')].join('')};

/* ---------- 3. SPEED CHECK ---------- */
window.speedBody=function(){return `<div class="hint">Times how fast the app copes with a big library: loading, searching, sorting and drawing posters. Nothing on your PC is touched. If your library is smaller than the size you pick, copies are made in memory just for the test.</div>
  <div class="frow"><select id="spn" class="in2" style="flex:0 0 auto"><option>1000</option><option selected>2000</option><option>5000</option></select><button class="btn s r" data-x="z2:speed">Run speed check</button></div><div id="spout"></div>
  <div class="hint">Server side only: run <b>py movie_library.py --bench 2000</b> in a console.</div>`};
async function speedRun(){
  const n=+$('#spn').value,out=$('#spout');out.innerHTML='<div class="hint">Running...</div>';await new Promise(r=>setTimeout(r,40));
  const res=[];let kb=0;
  const T=async(l,f,good,ok)=>{const a=performance.now();let r;try{r=await f()}catch(e){res.push([l,-1,'error: '+e.message]);return}res.push([l,performance.now()-a,good,ok]);return r};
  await T('Load your real list from the app ('+S.movies.length+' films)',async()=>{const r=await fetch('/api/movies',{cache:'no-store'});const j=await r.json();kb=JSON.stringify(j).length/1024},300,1000);
  let base=S.movies;
  if(!base.length)base=Array.from({length:20},(_,i)=>({id:'f'+i,title:'Test film '+i,year:1980+i,runtime:100,rating:7,genres:['Drama'],cast:[],director:'',overview:'',poster:false,backdrop:false,v:0,watched:false,mylist:false,trend:0,
    size:2e9,res:'1080p',hdr:'',codec:'',audio:[],src:'',subs:[],my_rating:0,new:false,colls:[],diary:[],dup:0,file:'f'+i+'.mkv'}));
  const big=[];for(let i=0;i<n;i++){const m=base[i%base.length];big.push(Object.assign({},m,{id:m.id+'_t'+i,title:i>=base.length?m.title+' '+i:m.title}))}
  await T('Search '+n+' films',()=>big.filter(m=>match(m,'a')),50,200);
  await T('Sort '+n+' films A to Z',()=>[...big].sort((a,b)=>a.title.localeCompare(b.title)),150,500);
  const strip=h=>h.replace(/<img [^>]*>/g,'');
  const draw=list=>{const d=document.createElement('div');d.className='grid';d.style.cssText='position:fixed;left:-99999px;top:0;width:1200px';document.body.appendChild(d);d.innerHTML=strip(list.map(m=>card(m)).join(''));const h=d.offsetHeight;d.remove();return h};
  await T('Draw all '+n+' cards at once (the old way)',()=>draw(big),400,1500);
  await T('Draw the first '+CH+' cards (how it works now)',()=>draw(big.slice(0,CH)),150,500);
  const cls=(ms,g,o)=>ms<g?'sg':ms<o?'sy':'sr',say=(ms,g,o)=>ms<g?'fast':ms<o?'okay':'slow';
  out.innerHTML=`<table class="sres">${res.map(r=>r[1]<0?`<tr><td>${esc(r[0])}</td><td class="sr">${esc(r[2])}</td></tr>`:`<tr><td>${esc(r[0])}</td><td class="${cls(r[1],r[2],r[3])}">${Math.round(r[1])} ms &middot; ${say(r[1],r[2],r[3])}</td></tr>`).join('')}</table>
   <div class="hint" style="margin-top:12px">Your real list is about ${Math.round(kb)} KB (sent compressed). Posters load only when they scroll into view.</div>`;
}

/* ---------- 4. FILM OF THE DAY ---------- */
function fotdPick(){
  const L=S.movies.filter(m=>!m.private&&!m.pfolder);if(!L.length)return null;
  const t=todayStr();let st=null;try{st=JSON.parse(localStorage.getItem('ml_fotd_pick')||'null')}catch(e){}
  if(st&&st.d===t){const m=L.find(x=>x.id===st.id);if(m)return m}
  const un=L.filter(m=>m.status==='ok'&&!m.watched),P=[...(un.length>=5?un:L)].sort((a,b)=>a.id<b.id?-1:1);
  let h=2166136261;for(const c of t){h^=c.charCodeAt(0);h=Math.imul(h,16777619)>>>0}
  let m=P[h%P.length];if(st&&m.id===st.id&&P.length>1)m=P[(h+1)%P.length];
  try{localStorage.setItem('ml_fotd_pick',JSON.stringify({d:t,id:m.id}))}catch(e){}
  return m;
}
function fotdHtml(modal){
  const m=fotdPick();if(!m)return '';
  const p=m.poster?`<img class="fp" src="/img/p/${m.id}?v=${m.v}" alt="" data-info="${m.id}">`:`<div class="fp" style="background:hsl(${hue(m.title)} 45% 28%)">${esc(m.title)}</div>`;
  return `<section class="fotd">${p}<div><div class="fk">FILM OF THE DAY</div><h3>${esc(m.title)}</h3>
   <div class="fm">${[m.year,rt(m),(m.genres||[]).slice(0,2).join(', '),m.rating?'\u2605 '+m.rating.toFixed(1):''].filter(Boolean).map(esc).join(' &bull; ')}</div>
   ${m.tagline||m.overview?`<div class="ft">${esc(m.tagline||(m.overview.length>180?m.overview.slice(0,177)+'...':m.overview))}</div>`:''}
   <div class="fes">${esc(essayFor(m))}</div>
   <div class="acts"><button class="btn s r" data-play="${m.id}">&#9654; Play in mpv</button><button class="btn s g" data-info="${m.id}">Details</button></div>
   ${modal?'<div class="hint" style="margin-top:10px">Same pick all day. A new one tomorrow.</div>':''}</div></section>`;
}
const _hv=homeView;
homeView=function(list){const h=_hv(list);if(!Lg('ml_fotd',true))return h;const f=fotdHtml(false);if(!f)return h;const i=h.indexOf('<section class="row"');return i<0?h+f:h.slice(0,i)+f+h.slice(i)};
function openFotd(){if(!fotdPick()){toast('Add some films first.');return}showModal(`<button class="x" data-act="close">&#10005;</button><div class="setm"><h2>Film of the day</h2>${fotdHtml(true)}</div>`)}

/* ---------- 5. YEAR IN REVIEW IMAGE ---------- */
const _rv=recapView;
recapView=function(list){return _rv(list).replace('<a class="btn g s" href="/api/export/letterboxd"','<button class="btn r s" data-x="z2:recapimg">Save as image</button><a class="btn g s" href="/api/export/letterboxd"')};
async function recapCard(){
  const L=S.movies,E=diaryEntries(L),yrs=[...new Set(E.map(e=>e.d.slice(0,4)))].sort().reverse();
  if(!yrs.length){toast('Log a few films in the Diary first, then your card builds itself.');return}
  const y=yrs.includes(S.ry)?S.ry:yrs[0],F=E.filter(e=>e.d.startsWith(y));
  const mins=F.reduce((a,e)=>a+(e.m.runtime||0),0),uniq=[...new Map(F.map(e=>[e.m.id,e.m])).values()];
  const rew=F.filter(e=>e.rw).length,mo=Array(12).fill(0);F.forEach(e=>mo[+e.d.slice(5,7)-1]++);
  const pk=mo.indexOf(Math.max(...mo)),gc={};F.forEach(e=>(e.m.genres||[]).forEach(g=>gc[g]=(gc[g]||0)+1));
  const g1=Object.entries(gc).sort((a,b)=>b[1]-a[1])[0];
  const rated=uniq.filter(m=>m.my_rating),avg=rated.length?rated.reduce((a,m)=>a+m.my_rating,0)/rated.length:0;
  const tops=[...uniq].sort((a,b)=>(b.my_rating||0)-(a.my_rating||0)||(b.rating||0)-(a.rating||0)).filter(m=>m.poster).slice(0,6);
  const imgs=await Promise.all(tops.map(m=>loadImg('/img/p/'+m.id+'?v='+m.v)));
  const W=1080,H=1920,cv=document.createElement('canvas');cv.width=W;cv.height=H;const x=cv.getContext('2d');
  let g=x.createLinearGradient(0,0,W,H);g.addColorStop(0,'#2a0a12');g.addColorStop(.5,'#12101c');g.addColorStop(1,'#07070c');x.fillStyle=g;x.fillRect(0,0,W,H);
  g=x.createRadialGradient(W*.8,160,20,W*.8,160,700);g.addColorStop(0,'rgba(229,9,20,.45)');g.addColorStop(1,'rgba(229,9,20,0)');x.fillStyle=g;x.fillRect(0,0,W,H);
  x.fillStyle='rgba(255,255,255,.07)';for(let i=0;i<H;i+=60){rr(x,22,i+10,26,38,6);x.fill();rr(x,W-48,i+10,26,38,6);x.fill()}
  x.textAlign='center';x.fillStyle='rgba(255,255,255,.75)';x.font='600 34px '+FF;try{x.letterSpacing='10px'}catch(e){}
  x.fillText('MY YEAR IN FILM',W/2,150);try{x.letterSpacing='0px'}catch(e){}
  g=x.createLinearGradient(0,230,0,440);g.addColorStop(0,'#ffd36b');g.addColorStop(1,'#e5091a');x.fillStyle=g;x.font='900 300px '+FF;x.fillText(y,W/2,440);
  x.fillStyle='#fff';x.font='900 190px '+FF;x.fillText(F.length,W/2,670);
  x.fillStyle='rgba(255,255,255,.7)';x.font='500 42px '+FF;x.fillText(F.length===1?'film watched':'films watched',W/2,735);
  const hrs=mins/60,tiles=[['HOURS WATCHED',(hrs>=100?Math.round(hrs):hrs.toFixed(1))+' h'],['FAVOURITE GENRE',g1?g1[0]:'-'],['BUSIEST MONTH',mo[pk]?MON[pk]+' ('+mo[pk]+')':'-'],
    rated.length?['AVERAGE RATING','\u2605 '+avg.toFixed(1)]:['REWATCHES',String(rew)]];
  tiles.forEach((t,i)=>{const X=90+(i%2)*470,Y=800+Math.floor(i/2)*150;x.fillStyle='rgba(255,255,255,.08)';rr(x,X,Y,430,130,22);x.fill();
    x.textAlign='left';x.fillStyle='rgba(255,255,255,.55)';x.font='600 24px '+FF;x.fillText(t[0],X+28,Y+42);
    x.fillStyle='#fff';x.font='800 46px '+FF;let v=t[1];while(x.measureText(v).width>380&&v.length>3)v=v.slice(0,-1);x.fillText(v,X+28,Y+98)});
  x.textAlign='center';
  if(tops.length){
    x.fillStyle='rgba(255,255,255,.6)';x.font='600 28px '+FF;try{x.letterSpacing='6px'}catch(e){}x.fillText('MY TOP FILMS',W/2,1140);try{x.letterSpacing='0px'}catch(e){}
    const pw=220,ph=330,gap=28;
    tops.forEach((m,i)=>{const row=Math.floor(i/3),inRow=Math.min(3,tops.length-row*3),X=(W-(inRow*pw+(inRow-1)*gap))/2+(i%3)*(pw+gap),Y=1175+row*(ph+gap);drawPoster(x,m,imgs[i],X,Y,pw,ph,14)});
  }
  x.fillStyle='rgba(255,255,255,.35)';x.textAlign='center';x.font='500 26px '+FF;x.fillText('Letterboxd',W/2,1895);
  shareModal('Year in review '+y,cv,'year-in-film-'+y+'.png');
}

/* ---------- 6. GIFT-WRAPPED LISTS ---------- */
const GF={src:'mylist',theme:'red',to:'',from:'',tok:0,t:null};
const GT={red:{paper:'#a81d2b',dot:'#f08a93',rb:'#f3d27a',rb2:'#c99a2e'},green:{paper:'#1c6a45',dot:'#8fdcb0',rb:'#f2f2ee',rb2:'#b9b9b0'},
  blue:{paper:'#1d2f66',dot:'#8fb0ff',rb:'#f3d27a',rb2:'#c99a2e'},gold:{paper:'#c79a3a',dot:'#fff0c0',rb:'#b3202a',rb2:'#7d1019'}};
const GTN={red:'Red and gold',green:'Green and silver',blue:'Midnight blue',gold:'Gold and red'};
function giftSources(){
  const ok=m=>!m.private&&!m.pfolder,o=[['mylist','My List',S.movies.filter(m=>m.mylist&&ok(m))]];
  ((S.st&&S.st.colls)||[]).forEach(n=>o.push(['c:'+n,n,S.movies.filter(m=>(m.colls||[]).includes(n)&&ok(m))]));
  o.push(['fav','My 4 and 5 star films',S.movies.filter(m=>m.my_rating>=4&&ok(m))]);
  o.push(['seen','Everything I have watched',S.movies.filter(m=>m.watched&&ok(m))]);
  return o.filter(s=>s[2].length);
}
async function giftDraw(){
  const srcs=giftSources(),s=srcs.find(a=>a[0]===GF.src)||srcs[0];if(!s)return null;
  const list=[...s[2]].sort((a,b)=>(b.poster?1:0)-(a.poster?1:0)||(b.my_rating||0)-(a.my_rating||0)||(b.rating||0)-(a.rating||0)),shown=list.slice(0,8);
  const imgs=await Promise.all(shown.map(m=>m.poster?loadImg('/img/p/'+m.id+'?v='+m.v):Promise.resolve(null)));
  const T=GT[GF.theme]||GT.red,W=1080,H=1400,cv=document.createElement('canvas');cv.width=W;cv.height=H;const x=cv.getContext('2d');
  x.fillStyle=T.paper;x.fillRect(0,0,W,H);
  x.fillStyle=T.dot;x.globalAlpha=.25;
  for(let r=0;r*80<H+80;r++)for(let c=0;c*80<W+80;c++){const X=c*80+(r%2?40:0),Y=r*80;x.beginPath();x.arc(X,Y,7,0,7);x.fill()}
  x.globalAlpha=1;
  let g=x.createLinearGradient(W/2-60,0,W/2+60,0);g.addColorStop(0,T.rb2);g.addColorStop(.5,T.rb);g.addColorStop(1,T.rb2);x.fillStyle=g;x.fillRect(W/2-60,0,120,H);
  g=x.createLinearGradient(0,190,0,300);g.addColorStop(0,T.rb2);g.addColorStop(.5,T.rb);g.addColorStop(1,T.rb2);x.fillStyle=g;x.fillRect(0,190,W,110);
  x.save();x.translate(W/2,245);
  x.fillStyle=T.rb;x.strokeStyle=T.rb2;x.lineWidth=8;
  [[-1,0],[1,0]].forEach(([sg])=>{x.beginPath();x.moveTo(sg*8,10);x.lineTo(sg*120,150);x.lineTo(sg*62,160);x.lineTo(sg*-4,40);x.closePath();x.fill();x.stroke()});
  [-1,1].forEach(sg=>{x.beginPath();x.ellipse(sg*115,-35,108,64,sg*-.45,0,7);x.fill();x.stroke();x.fillStyle='rgba(0,0,0,.18)';x.beginPath();x.ellipse(sg*115,-35,56,28,sg*-.45,0,7);x.fill();x.fillStyle=T.rb});
  x.beginPath();x.arc(0,0,44,0,7);x.fill();x.stroke();x.restore();
  x.save();x.shadowColor='rgba(0,0,0,.45)';x.shadowBlur=40;x.shadowOffsetY=16;x.fillStyle='#fbf6ea';rr(x,100,360,880,840,36);x.fill();x.restore();
  x.textAlign='center';x.fillStyle='#2b1a14';x.font='800 56px '+FF;
  const nl=wrapT(x,s[1],W/2,448,780,62,2);
  x.fillStyle='#7a6a5c';x.font='500 32px '+FF;const ty=448+(nl-1)*62+52;
  x.fillText(list.length>8?list.length+' films, here are 8 of them':list.length+(list.length===1?' film':' films')+', picked for you',W/2,ty);
  const pw=180,ph=270,gap=20,y0=Math.max(600,ty+36);
  shown.forEach((m,i)=>{const row=Math.floor(i/4),inRow=Math.min(4,shown.length-row*4),X=(W-(inRow*pw+(inRow-1)*gap))/2+(i%4)*(pw+gap),Y=y0+row*(ph+gap);drawPoster(x,m,imgs[i],X,Y,pw,ph,10)});
  x.save();x.translate(W/2,1305);x.rotate(-.035);x.shadowColor='rgba(0,0,0,.4)';x.shadowBlur=18;x.shadowOffsetY=8;x.fillStyle='#fbf6ea';rr(x,-300,-55,600,110,18);x.fill();x.restore();
  x.save();x.translate(W/2,1305);x.rotate(-.035);x.fillStyle=T.paper;x.beginPath();x.arc(-262,0,9,0,7);x.fill();
  x.fillStyle='#2b1a14';x.textAlign='center';x.font='800 36px '+FF;let l1=GF.to?'To: '+GF.to:'A little something',l2=GF.from?'From: '+GF.from:'Letterboxd';
  while(x.measureText(l1).width>500&&l1.length>4)l1=l1.slice(0,-1);x.fillText(l1,12,-6);
  x.fillStyle='#7a6a5c';x.font='500 28px '+FF;while(x.measureText(l2).width>500&&l2.length>4)l2=l2.slice(0,-1);x.fillText(l2,12,36);x.restore();
  return {cv,name:s[1]};
}
async function giftRender(){
  const tok=++GF.tok,r=await giftDraw();if(tok!==GF.tok||!r)return;
  SHARE.cv=r.cv;SHARE.name='gift-'+r.name.replace(/[^a-z0-9]+/gi,'-').toLowerCase()+'.png';const im=$('#gfimg');if(im)im.src=r.cv.toDataURL('image/png');
}
function openGift(){
  const srcs=giftSources();if(!srcs.length){toast('Add a few films to My List or a collection first.');return}
  if(!srcs.some(a=>a[0]===GF.src))GF.src=srcs[0][0];
  showModal(`<button class="x" data-act="close">&#10005;</button><div class="setm"><h2>Gift-wrapped list</h2>
   <div class="gfc"><label>List<select id="gf_src">${srcs.map(a=>`<option value="${esc(a[0])}" ${a[0]===GF.src?'selected':''}>${esc(a[1])} (${a[2].length})</option>`).join('')}</select></label>
   <label>Wrapping<select id="gf_theme">${Object.keys(GTN).map(k=>`<option value="${k}" ${k===GF.theme?'selected':''}>${GTN[k]}</option>`).join('')}</select></label>
   <label>To (optional)<input class="in2" id="gf_to" maxlength="30" value="${esc(GF.to)}"></label><label>From (optional)<input class="in2" id="gf_from" maxlength="30" value="${esc(GF.from)}"></label></div>
   <div class="shp"><img id="gfimg" alt=""></div>
   <div class="acts" style="margin-top:16px"><button class="btn r s" data-x="z2:save">Save image</button><button class="btn g s" data-x="z2:copy">Copy image</button></div>
   <div class="hint">Private films are never put on a gift image.</div></div>`);
  giftRender();
}
const _cv=collsView;
collsView=function(list){return _cv(list).replace('data-act="newcoll">+ New collection</button>','data-act="newcoll">+ New collection</button><button class="btn g s" data-x="z2:gift">Gift-wrap a list</button>')};
document.addEventListener('input',e=>{
  const id=e.target.id;if(id!=='gf_to'&&id!=='gf_from')return;
  GF[id.slice(3)]=e.target.value;clearTimeout(GF.t);GF.t=setTimeout(giftRender,250)});
document.addEventListener('change',e=>{
  const id=e.target.id;if(id==='gf_src'){GF.src=e.target.value;giftRender()}else if(id==='gf_theme'){GF.theme=e.target.value;giftRender()}});

/* ---------- UI polish: More menu, Extras label ---------- */
(function(){
  const nav=$('#nav'),sp=nav&&nav.querySelector('.sp');if(!nav||!sp)return;
  const box=document.createElement('div');box.className='tabmore';box.innerHTML='<div class="ml">More &#9662;</div><div class="mmenu"></div>';
  const menu=box.querySelector('.mmenu');
  ['list','offdev','adult','colls','series','stats','quiz','trend'].forEach(v=>{const t=nav.querySelector('.tab[data-view="'+v+'"]');if(t)menu.appendChild(t)});
  nav.insertBefore(box,sp);
  box.querySelector('.ml').addEventListener('click',e=>{e.stopPropagation();box.classList.toggle('open')});
  document.addEventListener('click',e=>{if(!box.contains(e.target)||e.target.closest('.tab'))box.classList.remove('open');setTimeout(moreSync)});
  window.moreSync=function(){box.classList.toggle('on',!!menu.querySelector('.tab.on'))};
  const xb=$('#xbtn');if(xb&&!xb.querySelector('.ilb'))xb.insertAdjacentHTML('beforeend','<span class="ilb">Extras</span>');
})();
/* ---------- clicks ---------- */
document.addEventListener('click',e=>{
  const x=e.target.closest&&e.target.closest('[data-x^="z2:"]');if(!x)return;const a=x.dataset.x.slice(3);
  if(a==='fotd'){closeModal();openFotd()}
  else if(a==='gift'){closeModal();openGift()}
  else if(a==='recap'||a==='recapimg'){recapCard()}
  else if(a==='toggles')openSettings('toggles');
  else if(a==='tmdb')openSettings('tmdb');
  else if(a==='save')saveImg();else if(a==='copy')copyImg();
  else if(a==='speed')speedRun();
});
render();
})();

/* ---------- Letterboxd-style film page ---------- */
{const st=document.createElement('style');st.textContent=`
.modal:has(.lbp){width:min(1060px,100%);background:var(--bg);border-radius:8px}
.mhead.lbh{height:46vh;min-height:300px;max-height:460px;background-position:center 20%}
.mhead.lbh::after{background:linear-gradient(0deg,var(--bg) 3%,color-mix(in srgb,var(--bg) 0%,transparent) 62%),linear-gradient(90deg,color-mix(in srgb,var(--bg) 60%,transparent),color-mix(in srgb,var(--bg) 0%,transparent) 18%,color-mix(in srgb,var(--bg) 0%,transparent) 82%,color-mix(in srgb,var(--bg) 60%,transparent))}
.mhead.lbh.playing{height:auto;min-height:0;max-height:none}
.lbp{display:grid;grid-template-columns:210px 1fr 290px;gap:30px;padding:0 40px 30px;margin-top:-96px;position:relative;z-index:2;align-items:start}
.lbpost img,.lbpost .fb{width:100%;aspect-ratio:2/3;object-fit:cover;border-radius:4px;border:1px solid #ffffff33;box-shadow:0 8px 30px #000a;display:block}
.lbst{display:flex;gap:12px;justify-content:center;font-size:12px;color:var(--mute);margin:10px 0 16px}.lbst .g{color:var(--ac)}
.lbbox{background:var(--s1);border:1px solid var(--s2);border-radius:4px;font-size:12.5px}
.lbbh{display:flex;justify-content:space-between;align-items:center;padding:9px 12px;font-size:11px;letter-spacing:1px;color:var(--mute);border-bottom:1px solid var(--s2);background:var(--s2)}
.lbbh a{color:#def;cursor:pointer;text-decoration:none;letter-spacing:0}.lbbh a:hover{color:var(--ac)}
.lbplay{display:block;margin:10px 12px;text-align:center;background:var(--acb);color:#fff;font-weight:700;letter-spacing:.8px;text-transform:uppercase;font-size:12px;padding:9px;border-radius:3px;cursor:pointer}.lbplay:hover{background:#00c030}
.lbfi{padding:0 12px 10px;color:var(--mute);line-height:1.55}.lbfi b{color:#678;font-weight:400}.lbfi span{color:#def}
.lbt{font-family:Georgia,"Times New Roman",serif;font-weight:700;font-size:clamp(26px,3vw,36px);color:#fff;margin:6px 0 0;line-height:1.2}
.lbt small{font-family:"Helvetica Neue",Arial,sans-serif;font-size:16px;font-weight:400;color:var(--mute);border-bottom:1px solid #678;margin-left:8px}
.lbd{font-family:"Helvetica Neue",Arial,sans-serif;font-size:15px;font-weight:400;color:var(--mute);margin-left:6px;white-space:nowrap}.lbd a{color:#fff;border-bottom:1px solid var(--mute)}
.lbtag{font-size:13px;letter-spacing:1px;text-transform:uppercase;color:#678;margin:24px 0 10px}
.lbov{font-size:15px;line-height:1.65;color:#bcd!important;margin:0 0 26px!important}
.lbtabs{display:flex;gap:18px;border-bottom:1px solid var(--line);margin-bottom:12px}
.lbtabs a{font-size:12px;letter-spacing:1px;text-transform:uppercase;color:var(--ac);padding-bottom:7px;cursor:pointer;border-bottom:2px solid transparent;margin-bottom:-1px}
.lbtabs a.on{color:#fff;border-bottom-color:#fff}
.lbc{display:inline-block;background:var(--s2);color:var(--mute);border-radius:3px;padding:4px 8px;font-size:13px;margin:0 4px 6px 0;cursor:pointer}.lbc:hover{background:var(--line);color:#fff}
.lbn{display:block;color:#678;font-size:12px;letter-spacing:1px;text-transform:uppercase;margin-bottom:6px}
.lbkv{display:flex;gap:12px;padding:6px 0;border-bottom:1px solid var(--s2);font-size:13px;color:#def}.lbkv b{width:90px;flex:none;color:#678;font-weight:400}.lbkv span{word-break:break-all}
.lbmine{margin-top:22px}
.lbact{background:var(--line);border-radius:4px;overflow:hidden}
.lbi3{display:flex}.lbi3 a{flex:1;text-align:center;padding:14px 4px 10px;color:var(--mute);font-size:12px;cursor:pointer}
.lbi3 a svg{display:block;margin:0 auto 4px}.lbi3 a:hover{color:#fff;background:#567}.lbi3 a.on{color:var(--ac)}.lbi3 a.pl3{color:#40bcf4}
.lbrate{text-align:center;padding:10px 6px 12px;border-top:1px solid var(--bg);border-bottom:1px solid var(--bg)}
.lbrate small{display:block;color:var(--mute);font-size:12px;margin-bottom:4px}
.lbs5 span{font-size:34px!important;cursor:pointer;color:var(--s2)}.lbs5 span.on,.lbs5 span:hover{color:var(--ac)}
.lbrow{display:block;text-align:center;padding:12px;border-top:1px solid var(--bg);color:#def;font-size:13px;cursor:pointer}.lbrow:first-of-type{border-top:0}
.lbrow:hover{background:#567;color:#fff}
.lbrt{margin-top:22px}.lbrh{display:flex;justify-content:space-between;font-size:11px;letter-spacing:1px;color:var(--mute);border-bottom:1px solid var(--line);padding-bottom:5px}
.lbbar{height:6px;background:var(--s2);border-radius:3px;margin:12px 0 6px;overflow:hidden}.lbbar i{display:block;height:100%;background:var(--ac)}
.lbbig{text-align:right;font-size:28px;color:var(--mute)}.lbbig small{font-size:13px}
@media(max-width:980px){.lbp{grid-template-columns:1fr}.lbpost{max-width:200px}}
`;document.head.appendChild(st)}
document.addEventListener('click',e=>{
  const a=e.target.closest&&e.target.closest('[data-act]');if(!a)return;const act=a.dataset.act;
  if(act==='lbtab'){document.querySelectorAll('.lbtabs a').forEach(x=>x.classList.toggle('on',x===a));document.querySelectorAll('.lbpane').forEach(p=>p.style.display=p.dataset.p===a.dataset.k?'block':'none')}
  else if(act==='lbmine'){const b=document.getElementById('lbmine');if(b){const show=b.style.display==='none';b.style.display=show?'block':'none';if(show)b.scrollIntoView({block:'nearest',behavior:'smooth'})}}
});
function essayFor(m){
  let x=2166136261;for(const c of m.id){x^=c.charCodeAt(0);x=Math.imul(x,16777619)>>>0}
  const pk=(a,s)=>a[(x>>>s)%a.length],g=((m.genres||[])[0]||'film').toLowerCase(),d=m.director?m.director.split(', ')[0]:'',yr=m.year||0;
  const era=!yr?'':yr<1950?"from cinema's earliest golden decades":yr<1970?'from the age of the great studio classics':yr<1990?'from the era when blockbusters and auteurs shared the screen':yr<2010?'from the last great days of the multiplex':'from the streaming age';
  const cast=(m.cast||[]).slice(0,2),o=[];
  o.push(pk([`${m.title} is a ${g} ${era}.`,`Few ${g} films ${era} feel quite like ${m.title}.`,`Put ${m.title} on and you are in a ${g} ${era}.`],0).replace(' .','.'));
  if(d)o.push(pk([`${d} brings a distinct hand to it.`,`You can feel ${d}'s fingerprints on every frame.`,`Behind the camera, ${d} keeps a firm grip on the tone.`],3));
  if(cast.length)o.push(pk([`${cast.join(' and ')} carry it with ease.`,`${cast[0]} leads a cast worth the evening on its own.`,`With ${cast.join(' and ')} on screen, the room stays quiet.`],6));
  const r=m.runtime||0;o.push(r&&r<95?`At a brisk ${rt(m)}, it never overstays its welcome.`:r>150?`It takes its time, a full ${rt(m)}, and earns most of it.`:r?`It runs ${rt(m)}, a comfortable fit for one evening.`:'');
  o.push(m.rating>=7.8?`Audiences rate it among the very best (${m.rating.toFixed(1)}).`:m.rating>=6.5?`Viewers score it a solid ${m.rating.toFixed(1)}.`:m.rating>0?`It splits opinion (${m.rating.toFixed(1)}), which is often a good sign.`:'');
  o.push(pk(['Worth putting on tonight.','Pour something, dim the lights, and let it play.','A good one to share the room with.'],9));
  return o.filter(Boolean).join(' ');
}
function splitAdult(nm){S.adultMovies=nm.filter(m=>m.adult);let hide=true;try{hide=localStorage.getItem('ml_adulthide')!=='0'}catch(e){}return hide?nm.filter(m=>!m.adult):nm}
function hst(n){n=n||0;return '\u2605'.repeat(Math.floor(n))+(n%1?'\u00BD':'')}
function hs(n){n=n||0;return '\u2605'.repeat(Math.floor(n))+(n%1?'\u00BD':'')}

/* keep seasonal / time-of-day layers off the hero while its trailer plays */
function heroHole(){const v=document.getElementById('hero');if(!v)return null;const r=v.getBoundingClientRect();return(r.bottom>0&&r.top<innerHeight&&r.width>0)?r:null}
function holeClip(r){return 'polygon(evenodd,0 0,100% 0,100% 100%,0 100%,0 0,'+r.left+'px '+r.top+'px,'+r.left+'px '+r.bottom+'px,'+r.right+'px '+r.bottom+'px,'+r.right+'px '+r.top+'px,'+r.left+'px '+r.top+'px)'}
setInterval(()=>{const r=heroHole(),c=r?holeClip(r):'';['seasonvg','tod'].forEach(id=>{const e=document.getElementById(id);if(e&&e.style.clipPath!==c)e.style.clipPath=c})},120);
/* ---------- Wrapped: cinematic scene, poster walls, curtain reveal, word reveals, confetti (silent, no music) ---------- */
{const st=document.createElement('style');st.textContent=`
#wrap .bk,#wrap .wreelw{display:none}
#wrap{--mx:0;--my:0;--sx:50vw;--sy:40vh}
#wrap .wl{display:inline-block;opacity:0;transform:translateY(.7em) scale(.96);animation:wlin .65s cubic-bezier(.2,.9,.2,1) forwards}
@keyframes wlin{to{opacity:1;transform:none}}
#wconf{position:fixed;inset:0;z-index:905;pointer-events:none}

/* living scene: film backdrops, slow push-in, tinted by the slide colour */
#wrap .wscene{position:absolute;inset:0;z-index:1;overflow:hidden;pointer-events:none;translate:calc(var(--mx)*-16px) calc(var(--my)*-10px);transition:translate .35s ease-out}
#wrap .wsc{position:absolute;inset:-7%;background-position:center;background-size:cover;background-repeat:no-repeat;opacity:0;filter:grayscale(1) contrast(1.05);will-change:transform,opacity;transition:opacity 1.3s ease;animation:wkb 18s ease-in-out infinite alternate}
#wrap .wsc.on{opacity:.42}
#wrap .wsc.film{filter:none}#wrap .wsc.film.on{opacity:.8}
#wrap .wsc.pz{filter:blur(12px) saturate(1.5)}
@keyframes wkb{from{transform:scale(1.02) translate(0,0)}to{transform:scale(1.16) translate(var(--kx,2%),var(--ky,-2%))}}
#wrap .wtint{position:absolute;inset:0;z-index:1;pointer-events:none;background:radial-gradient(ellipse at 50% 45%,transparent 0,transparent 38%,#0007 100%),linear-gradient(180deg,#0006 0,transparent 24%,transparent 58%,#0009 100%)}
#wrap .wbeam{position:absolute;z-index:1;left:-12%;top:-30%;width:62%;height:160%;pointer-events:none;background:linear-gradient(100deg,transparent 22%,#ffecc012 38%,#ffecc028 50%,#ffecc012 62%,transparent 78%);transform:rotate(9deg);transform-origin:top;will-change:opacity;animation:wbeam 7s ease-in-out infinite alternate}
@keyframes wbeam{0%{opacity:.5}30%{opacity:.9}55%{opacity:.6}100%{opacity:1}}
#wrap .wdustw{position:absolute;inset:0;z-index:2;pointer-events:none;overflow:hidden;translate:calc(var(--mx)*-34px) calc(var(--my)*-22px);transition:translate .5s ease-out}
#wrap .wd{position:absolute;bottom:-20px;border-radius:50%;background:#fff;opacity:0;animation:wdust linear infinite}
@keyframes wdust{0%{transform:translate(0,0);opacity:0}12%{opacity:var(--o,.5)}85%{opacity:var(--o,.5)}100%{transform:translate(var(--dx,30px),-108vh);opacity:0}}
#wrap .wspot{position:absolute;inset:0;z-index:2;pointer-events:none;background:radial-gradient(520px circle at var(--sx) var(--sy),#ffffff14,transparent 62%)}

/* poster walls: tilted, drifting columns of your films */
#wrap .wwallw{position:absolute;inset:0;z-index:2;overflow:hidden;pointer-events:none;translate:calc(var(--mx)*-26px) calc(var(--my)*-16px);transition:translate .4s ease-out}
#wrap .wwallw::after{content:"";position:absolute;inset:0;background:radial-gradient(ellipse 60% 54% at 50% 50%,#000e 0,#000b 42%,#0005 76%,transparent 100%)}
#wrap .wwall{position:absolute;inset:-35% -20%;display:flex;gap:16px;transform:perspective(1300px) rotateX(22deg) rotateZ(-11deg) scale(1.08);opacity:.58}
#wrap .wcol{flex:1;min-width:0;will-change:transform;animation:wcol var(--d,40s) linear infinite var(--o,normal)}
#wrap .wcol img{display:block;width:100%;aspect-ratio:2/3;object-fit:cover;border-radius:8px;margin-bottom:16px;box-shadow:0 4px 10px #0009;animation:wtile .7s cubic-bezier(.2,.9,.2,1) both;animation-delay:calc(var(--k,0)*1ms)}
@keyframes wcol{to{transform:translateY(-50%)}}
@keyframes wtile{from{opacity:0;transform:scale(.4) translateY(40px)}to{opacity:1;transform:none}}

/* stage: depth, legibility, slam-in numbers */
#wrap .wst{text-shadow:0 1px 8px #0007;translate:calc(var(--mx)*7px) calc(var(--my)*5px);transition:translate .3s ease-out}
#wrap .wst>*{animation-fill-mode:both}
#wrap .wb{animation:wslam 1s cubic-bezier(.2,.9,.2,1) both}
@keyframes wslam{0%{opacity:0;transform:scale(2.4);filter:blur(16px)}55%{opacity:1;filter:blur(0)}78%{transform:scale(.95)}100%{transform:none;filter:none}}
#wrap .wpod .r1 img{box-shadow:0 0 70px #fff9,0 14px 34px #000a}

/* light-leak transition between slides */
#wrap .wwipe{position:absolute;inset:0;z-index:6;pointer-events:none;background:radial-gradient(130% 100% at 25% 50%,#fff3d6 0,#ffb066 26%,#ff6a3d44 55%,transparent 75%);mix-blend-mode:screen;opacity:0}
#wrap .wwipe.go{animation:wleak .78s cubic-bezier(.4,0,.2,1)}
@keyframes wleak{0%{opacity:0;transform:translateX(-35%) scale(1.1)}30%{opacity:1}100%{opacity:0;transform:translateX(35%) scale(1.6)}}

/* favourite film: curtains open on a spotlight */
#wrap .wcurt{position:absolute;left:0;right:0;top:24px;bottom:0;z-index:5;pointer-events:none;overflow:hidden}
#wrap .wcurt i{position:absolute;top:0;bottom:0;width:50.5%;background:repeating-linear-gradient(90deg,#4d0a14 0,#7a1424 26px,#5c0c18 52px,#3d0710 78px),#4d0a14;box-shadow:inset 0 -90px 120px #0008,inset 0 60px 80px #0007;animation-duration:1.5s;animation-timing-function:cubic-bezier(.65,0,.2,1);animation-fill-mode:forwards;animation-delay:1.05s}
#wrap .wcurt i::after{content:"";position:absolute;top:0;bottom:0;width:6px;background:linear-gradient(180deg,#f5c518,#b8860b)}
#wrap .wcurt .cl{left:0;animation-name:wcl}#wrap .wcurt .cl::after{right:0}
#wrap .wcurt .cr{right:0;animation-name:wcr}#wrap .wcurt .cr::after{left:0}
@keyframes wcl{to{transform:translateX(-102%)}}
@keyframes wcr{to{transform:translateX(102%)}}
#wrap .wcurt b{position:absolute;left:0;right:0;top:44%;text-align:center;font-size:clamp(20px,3.2vw,38px);font-weight:800;letter-spacing:.04em;color:#ffe9b0;text-shadow:0 2px 20px #000;opacity:0;animation:wteaser 1.9s ease both}
@keyframes wteaser{0%{opacity:0;transform:translateY(14px)}22%{opacity:1;transform:none}70%{opacity:1}100%{opacity:0}}
#wrap .wrays{position:absolute;z-index:2;left:50%;top:48%;width:150vmax;height:150vmax;margin:-75vmax 0 0 -75vmax;pointer-events:none;background:repeating-conic-gradient(from 0deg,#ffffff22 0 6deg,transparent 6deg 18deg);-webkit-mask-image:radial-gradient(circle,#000 0,transparent 38%);mask-image:radial-gradient(circle,#000 0,transparent 38%);animation:wray 40s linear infinite,wrayin 2.2s ease .9s both}
@keyframes wray{to{transform:rotate(360deg)}}
@keyframes wrayin{from{opacity:0}to{opacity:1}}
#wrap{overflow:clip!important}
body:has(#wrap) .mback{z-index:950}
#wrap .wst.cinr .wgbadge{animation-delay:3s}
#wrap .wst.cinr>:nth-child(1){animation-delay:1.7s!important}#wrap .wst.cinr>:nth-child(2){animation-delay:1.8s!important}#wrap .wst.cinr>:nth-child(3){animation-delay:2.0s!important}#wrap .wst.cinr>:nth-child(4){animation-delay:2.2s!important}#wrap .wst.cinr>:nth-child(5){animation-delay:2.4s!important}
#wrap .wglow{animation:wspin 5s linear infinite,wglpop 1.2s cubic-bezier(.2,.9,.2,1) 1.2s both}
@keyframes wglpop{from{opacity:0;transform:scale(.7) translateY(30px)}to{opacity:1;transform:none}}
#wrap .wglow img{transform:perspective(900px) rotateY(calc(var(--mx)*16deg)) rotateX(calc(var(--my)*-12deg));transition:transform .25s ease-out}

#wrap.wlite .wsc,#wrap.wlite .wcol,#wrap.wlite .wrays,#wrap.wlite .wbg,#wrap.wlite .wgrain{animation:none!important}
#wrap.wlite .wspot,#wrap.wlite .wbeam,#wrap.wlite .wdustw,#wrap.wlite .wgrain{display:none!important}
#wrap.wlite .wst,#wrap.wlite .wscene,#wrap.wlite .wwallw{translate:none!important;transition:none!important}
#wrap.wlite .wst{text-shadow:none}
#wrap.wlite .wsglow{display:none}
#wrap.wlite .wsc,#wrap.wlite .wsc.pz{filter:none}#wrap.wlite .wsc.on{opacity:.3}#wrap.wlite .wsc.film.on{opacity:.7}
#wrap.wlite .wcol img{box-shadow:none}
@media (prefers-reduced-motion:reduce){#wrap .wsc,#wrap .wcol,#wrap .wd,#wrap .wbeam,#wrap .wrays{animation:none!important}#wrap .wcol img{animation:none}}
`;document.head.appendChild(st)}

/* the films with artwork for this Wrapped, best first (used for scenes and walls) */
function wrapPool(){
  const D=WR.sum;if(!D)return [];
  if(WR._pool&&WR._poolFor===D)return WR._pool;
  WR._poolFor=D;
  return WR._pool=D.films.filter(m=>m.backdrop||m.poster).sort((a,b)=>(b.my_rating||0)-(a.my_rating||0)||(b.rating||0)-(a.rating||0));
}
function wrapScene(i,s){
  const el=document.getElementById('wrap'),box=el&&el.querySelector('.wscene');if(!box)return;
  const pool=wrapPool();let m=s.bd||null;const film=!!(m&&(m.backdrop||m.poster));
  if(!film){const wb=pool.filter(x=>x.backdrop),L=wb.length?wb:pool;m=L.length?L[(i*7+2)%L.length]:null}
  if(!m)return;
  const src=m.backdrop?`/img/b/${m.id}?v=${m.v}`:m.poster?`/img/p/${m.id}?v=${m.v}`:'';if(!src)return;
  const cur=box.querySelector('.wsc.on');
  if(cur&&cur.dataset.src===src&&cur.classList.contains('film')===film)return;
  const n=document.createElement('div');n.className='wsc'+(film?' film':'')+(m.backdrop?'':' pz');n.dataset.src=src;
  n.style.backgroundImage='url("'+src+'")';
  n.style.setProperty('--kx',(Math.random()*6-3).toFixed(1)+'%');n.style.setProperty('--ky',(Math.random()*5-2.5).toFixed(1)+'%');
  box.appendChild(n);void n.offsetWidth;n.classList.add('on');
  box.querySelectorAll('.wsc').forEach(o=>{if(o!==n){o.classList.remove('on');setTimeout(()=>o.remove(),1500)}});
}
function wrapWall(el,s){
  const w=el.querySelector('.wwallw');if(!w)return;
  const films=((WR.sum&&WR.sum.films)||[]).filter(m=>m.poster);
  if(!s.wall||!films.length){w.innerHTML='';return}
  const pop=s.wall==='pop',cols=Math.max(5,Math.min(pop?13:9,Math.round(innerWidth/(pop?125:200)))),need=cols*5,base=[...films];
  for(let k=base.length-1;k>0;k--){const j=Math.floor(Math.random()*(k+1));[base[k],base[j]]=[base[j],base[k]]}
  let list=[];while(list.length<need)list=list.concat(base);list=list.slice(0,need);
  w.innerHTML='<div class="wwall">'+Array.from({length:cols},(_,c)=>{
    const items=list.filter((_,k)=>k%cols===c),strip=items.concat(items);
    return '<div class="wcol" style="--d:'+(30+((c*7)%5)*8)+'s;--o:'+(c%2?'reverse':'normal')+';margin-top:'+(-(c%3)*70)+'px">'+strip.map((m,k)=>{
      const r=k%items.length,delay=pop?Math.round((r*cols+c)*(1400/need)):c*70+r*50;
      return '<img src="/img/p/'+m.id+'?v='+m.v+'" style="--k:'+delay+'" alt="">';
    }).join('')+'</div>';
  }).join('')+'</div>';
}
function wrapReveal(el,s){
  el.querySelectorAll('.wcurt,.wrays').forEach(n=>n.remove());
  clearTimeout(WR._cu);
  const st=el.querySelector('.wst');if(st)st.classList.toggle('cinr',!!s.cin);
  if(!s.cin)return;
  el.insertAdjacentHTML('beforeend','<div class="wrays"></div><div class="wcurt"><i class="cl"></i><i class="cr"></i><b>'+esc(s.tease||'And your favourite was\u2026')+'</b></div>');
  WR._cu=setTimeout(()=>{const c=el.querySelector('.wcurt');if(c)c.remove()},3000);
}
function wrapConfetti(){
  const old=document.getElementById('wconf');if(old)old.remove();
  const c=document.createElement('canvas');c.id='wconf';c.width=innerWidth;c.height=innerHeight;document.body.appendChild(c);
  const x=c.getContext('2d'),cols=['#ff8000','#f5c518','#40bcf4','#ffcf5a','#ff6b81','#a35cff'],ps=[];
  for(let i=0;i<170;i++)ps.push({x:innerWidth/2+(Math.random()-.5)*200,y:innerHeight*.75,vx:(Math.random()-.5)*16,vy:-8-Math.random()*14,w:6+Math.random()*7,h:3+Math.random()*5,r:Math.random()*6,vr:(Math.random()-.5)*.4,c:cols[i%6]});
  const t0=performance.now();
  (function f(t){
    if(!document.body.contains(c))return;
    x.clearRect(0,0,c.width,c.height);
    ps.forEach(p=>{p.vy+=.38;p.vx*=.992;p.x+=p.vx;p.y+=p.vy;p.r+=p.vr;x.save();x.translate(p.x,p.y);x.rotate(p.r);x.fillStyle=p.c;x.globalAlpha=Math.max(0,1-(t-t0)/4500);x.fillRect(-p.w/2,-p.h/2,p.w,p.h);x.restore()});
    if(t-t0<4600)requestAnimationFrame(f);else c.remove();
  })(t0);
}
function wrapDecorate(){
  const st=document.querySelector('#wrap .wst');if(!st)return;
  const s=WR.sl&&WR.sl[WR.i],base=s&&s.cin?1700:0;let k=0;
  st.querySelectorAll('.wk,.wm,.ws').forEach(el=>{
    if(el.dataset.dec||el.dataset.cu||!el.childNodes.length||[...el.childNodes].some(n=>n.nodeType!==3))return;
    el.dataset.dec='1';
    const words=el.textContent.split(/\s+/).filter(Boolean);
    el.innerHTML=words.map(w=>'<span class="wl" style="animation-delay:'+(base+Math.min(k++*70,1100))+'ms">'+esc(w)+'</span>').join(' ');
  });
}
/* everything that has to happen whenever a new slide lands on the stage */
function wrapFx(){
  const el=document.getElementById('wrap');if(!el||!WR.sl)return;
  const i=WR.i,s=WR.sl[i];if(!s)return;
  try{wrapScene(i,s);wrapWall(el,s);wrapReveal(el,s);wrapDecorate();wrapHold(el,s);wrapBadge(el,s);if(i===0)wmChip(el.querySelector('.wst'));if(i===WR.sl.length-1){wrapNext(el);wrapConfetti()}if(WR.single){clearTimeout(WR.t);const st=el.querySelector('.wst');if(st){st.onmouseenter=()=>clearTimeout(WR.t);st.onmouseleave=()=>{}}}}catch(e){console.error(e)}
}
function wrapDur(s,k){
  const h=s.h||'';
  if(s.cin)return 8200;
  if(k===0)return 9000;
  if(/class="(wrank|wgb|wcrit|wseas|whm)"/.test(h))return 6200;
  if(h.indexOf('data-cu=')>-1)return 5000;
  return 5200;
}
/* guessing games, result badges, and a save-as-image card for any slide */
function wrapHold(el,s){
  if(!s.hold)return;
  clearTimeout(WR.t);
  const st=el.querySelector('.wst'),bar=el.querySelector('.wbars .c');if(bar)bar.classList.add('p');
  if(st){st.onmouseenter=()=>clearTimeout(WR.t);st.onmouseleave=()=>{}}
}
function wrapBadge(el,s){
  if(!s.gk)return;const st=el.querySelector('.wst'),g=(WR.g||{})[(WR.sum?WR.sum.y:'')+':'+s.gk];
  if(!st||g===undefined)return;
  const ok=String(g)===String(s.ans),guess=s.gk==='film'?((S.movies.find(m=>m.id===g)||{}).title||'another film'):g;
  st.insertAdjacentHTML('beforeend','<div class="wgbadge'+(ok?'':' no')+'">'+(ok?'\u2713 You called it!':'You guessed '+esc(guess))+'</div>');
}
document.addEventListener('click',e=>{
  const b=e.target.closest('#wrap [data-wg]');if(!b)return;
  e.preventDefault();e.stopPropagation();
  const g=b.closest('.wguess');if(!g||g.classList.contains('done'))return;
  WR.g=WR.g||{};WR.g[(WR.sum?WR.sum.y:'')+':'+b.dataset.wg]=b.dataset.v;
  g.classList.add('done');b.classList.add('pick');
  g.insertAdjacentHTML('afterend','<div class="ws" style="animation:wpop11 .5s both">Locked in. Let us see\u2026</div>');
  clearTimeout(WR.t);WR.t=setTimeout(()=>{if(document.getElementById('wrap'))wrapShow(WR.i+1)},1300);
},true);

const wImg=src=>new Promise(r=>{const im=new Image();im.onload=()=>r(im);im.onerror=()=>r(null);im.src=src});
function wCover(x,im,dx,dy,dw,dh){const s=Math.max(dw/im.width,dh/im.height),w=im.width*s,h=im.height*s;x.drawImage(im,dx+(dw-w)/2,dy+(dh-h)/2,w,h)}
function wLines(x,t,maxW){const w=String(t).split(/\s+/),out=[];let l='';w.forEach(k=>{const n=l?l+' '+k:k;if(x.measureText(n).width>maxW&&l){out.push(l);l=k}else l=n});if(l)out.push(l);return out}
async function wrapShareCard(){
  const el=document.getElementById('wrap'),st=el&&el.querySelector('.wst'),s=WR.sl&&WR.sl[WR.i];if(!st||!s)return;
  if(s.strip){window.shareCanvas(window.stripCardCanvas(s.sy),'letterboxd-'+s.sy+'-in-colour.png','Save this slide');return}
  const W=1080,H=1920,c=document.createElement('canvas');c.width=W;c.height=H;const x=c.getContext('2d'),col=s.c||['#14181c','#2c3440'];
  let g=x.createLinearGradient(0,0,W,H);g.addColorStop(0,col[0]);g.addColorStop(1,col[1]);x.fillStyle=g;x.fillRect(0,0,W,H);
  const sc=el.querySelector('.wsc.on');
  if(sc&&sc.dataset.src){const im=await wImg(sc.dataset.src);if(im){x.save();x.globalAlpha=.5;wCover(x,im,0,0,W,H);x.restore()}}
  g=x.createLinearGradient(0,0,0,H);g.addColorStop(0,'#000000b0');g.addColorStop(.4,'#00000050');g.addColorStop(.7,'#00000060');g.addColorStop(1,'#000000dd');x.fillStyle=g;x.fillRect(0,0,W,H);
  x.save();x.globalCompositeOperation='screen';[['#ff8000',470],['#00e054',540],['#40bcf4',610]].forEach(([cl,cx])=>{x.fillStyle=cl;x.beginPath();x.arc(cx,150,50,0,6.283);x.fill()});x.restore();
  x.textAlign='center';x.fillStyle='#ffffffcc';x.font='700 34px Helvetica,Arial,sans-serif';x.fillText('L E T T E R B O X D',W/2,260);
  let y=380;const kick=(st.querySelector('.wk')||{}).textContent||'';
  if(kick){x.font='800 38px Helvetica,Arial,sans-serif';const kw=x.measureText(kick.toUpperCase()).width+70;x.fillStyle='#00000066';x.beginPath();x.roundRect(W/2-kw/2,y-48,kw,70,35);x.fill();x.fillStyle='#fff';x.fillText(kick.toUpperCase(),W/2,y);y+=90}
  const srcs=[...st.querySelectorAll('img')].map(i=>i.getAttribute('src')||'').filter(u=>u&&(u[0]==='/'||u.indexOf(location.origin)===0)).slice(0,6),ims=(await Promise.all(srcs.map(wImg))).filter(Boolean);
  if(ims.length){const pw=ims.length>3?260:340,ph=pw*1.5,gap=24,tw=ims.length*pw+(ims.length-1)*gap;let px=(W-tw)/2;
    ims.forEach(im=>{x.save();x.shadowColor='#000c';x.shadowBlur=30;x.drawImage(im,px,y,pw,ph);x.restore();px+=pw+gap});y+=ph+70}
  const fit=(t,font,color,lh,maxLines)=>{x.font=font;x.fillStyle=color;wLines(x,t,W-180).slice(0,maxLines).forEach(l=>{if(y<H-240){x.fillText(l,W/2,y);y+=lh}})};
  [...st.children].forEach(ch=>{
    if(y>H-260||ch.classList.contains('wk')||ch.classList.contains('wgbadge'))return;
    const t=(ch.innerText||'').replace(/\s+/g,' ').trim();if(!t&&!ch.querySelector('.wgr'))return;
    if(ch.classList.contains('wb')){x.font='900 230px Helvetica,Arial,sans-serif';x.fillStyle='#ffcf5a';x.fillText(t,W/2,y+170);y+=250}
    else if(ch.classList.contains('wm')){fit(t,(t.length>26?'800 62px':'800 88px')+' Helvetica,Arial,sans-serif','#fff',t.length>26?76:104,4);y+=14}
    else if(ch.classList.contains('ws')||ch.classList.contains('wruns')||ch.classList.contains('wsm')){fit(t,'500 42px Helvetica,Arial,sans-serif','#dfe6f2',56,4);y+=10}
    else if(ch.querySelector('.wgr')){[...ch.querySelectorAll('.wgr')].slice(0,6).forEach(r=>{const a=(r.querySelector('span')||{}).textContent||'',b=(r.querySelector('b')||{}).textContent||'';fit(a+'   '+b,'700 46px Helvetica,Arial,sans-serif','#fff',64,1)});y+=10}
    else{(ch.innerText||'').split('\n').map(l=>l.trim()).filter(Boolean).slice(0,7).forEach(l=>fit(l,'600 44px Helvetica,Arial,sans-serif','#fff',62,1));y+=10}
  });
  x.fillStyle='#ffffffb0';x.font='600 36px Helvetica,Arial,sans-serif';x.fillText((WR.sum&&WR.sum.y==='all'?'All time':WR.sum?WR.sum.y:'')+' in film',W/2,H-110);
  window.shareCanvas(c,'letterboxd-'+(kick||'wrapped').toLowerCase().replace(/[^a-z0-9]+/g,'-').replace(/^-|-$/g,'')+'.png','Save this slide');
}
document.addEventListener('keydown',e=>{if(e.key==='Escape'&&document.getElementById('wrap')&&document.querySelector('.mback')){e.stopImmediatePropagation();e.preventDefault();closeModal()}},true);
document.addEventListener('click',e=>{
  const b=e.target.closest('[data-ws]');if(!b)return;e.preventDefault();e.stopPropagation();
  if(b.dataset.ws==='open'){clearTimeout(WR.t);wrapShareCard()}
  else if(b.dataset.ws==='save'&&WR._cv)WR._cv.toBlob(bl=>{const a=document.createElement('a');a.href=URL.createObjectURL(bl);a.download=WR._cvName;document.body.appendChild(a);a.click();a.remove();setTimeout(()=>URL.revokeObjectURL(a.href),4000);toast('Saved to your Downloads folder')},'image/png');
  else if(b.dataset.ws==='copy'&&WR._cv){if(!(navigator.clipboard&&window.ClipboardItem)){toast('Copy is not supported here. Use Save image.');return}WR._cv.toBlob(bl=>navigator.clipboard.write([new ClipboardItem({'image/png':bl})]).then(()=>toast('Image copied')).catch(()=>toast('Could not copy. Use Save image.')),'image/png')}
},true);

/* optional music: you pick your own song (nothing is bundled), it plays softly while Wrapped is open */
const WM={info:null,audio:null,url:'',tm:0};
const wmWant=()=>{try{return localStorage.getItem('ml_wmusic')!=='0'}catch(e){return true}};
async function wmInfo(){try{WM.info=await api('/api/wrapped/music/info')}catch(e){WM.info={has:false}}return WM.info}
function wmFade(a,to,ms,done){clearInterval(WM.tm);const from=a.volume,t0=performance.now();
  WM.tm=setInterval(()=>{const p=Math.min(1,(performance.now()-t0)/ms);a.volume=Math.max(0,Math.min(1,from+(to-from)*p));if(p>=1){clearInterval(WM.tm);if(done)done()}},40)}
function wmChip(st){
  if(!st||WR.i!==0||!WM.info)return;
  const i=WM.info,h=i.has?`<span class="wmchip on">\u266B ${esc(i.name)} <a data-wm="choose">Change</a> <a data-wm="clear">Remove</a></span>`:`<button class="wmchip" data-wm="choose">\u266B Add your own music</button>`;
  const old=st.querySelector('.wmusic');if(old){if(old.innerHTML!==h)old.innerHTML=h;return}
  const chips=st.querySelector('[data-x="wyear"]'),host=chips?chips.parentElement:null,html='<div class="wmusic">'+h+'</div>';
  if(host&&host!==st)host.insertAdjacentHTML('afterend',html);else st.insertAdjacentHTML('beforeend',html);
}
function wmUI(){
  const el=document.getElementById('wrap');if(!el)return;
  let b=el.querySelector('.wmute');
  if(!(WM.info&&WM.info.has)){if(b)b.remove();return}
  if(!b){el.insertAdjacentHTML('beforeend','<span class="wmute" data-wm="mute"></span>');b=el.querySelector('.wmute')}
  const on=!!(WM.audio&&!WM.audio.paused);b.innerHTML=on?'\u{1F50A}':'\u{1F507}';b.title=on?'Mute the music':'Play the music';
}
async function wmStart(){
  const i=WM.info||await wmInfo();
  if(!document.getElementById('wrap'))return;
  wmUI();wmChip(document.querySelector('#wrap .wst'));
  if(!i.has||!wmWant())return;
  if(!WM.audio){try{const r=await fetch('/api/wrapped/music?v='+i.v);if(!r.ok)return;WM.url=URL.createObjectURL(await r.blob());WM.audio=new Audio(WM.url);WM.audio.loop=true;WM.audio.volume=0}catch(e){return}}
  if(!document.getElementById('wrap'))return;
  try{await WM.audio.play();wmFade(WM.audio,.55,1500)}catch(e){}
  wmUI();
}
function wmStop(){const a=WM.audio;if(!a||a.paused)return;wmFade(a,0,600,()=>{a.pause();wmUI()})}
function wmReset(){clearInterval(WM.tm);if(WM.audio){WM.audio.pause();WM.audio=null}if(WM.url){URL.revokeObjectURL(WM.url);WM.url=''}WM.info=null}
document.addEventListener('click',async e=>{
  const b=e.target.closest('#wrap [data-wm]');if(!b)return;e.preventDefault();e.stopPropagation();
  const k=b.dataset.wm;
  if(k==='mute'){const on=!!(WM.audio&&!WM.audio.paused);try{localStorage.setItem('ml_wmusic',on?'0':'1')}catch(er){}if(on)wmStop();else wmStart();setTimeout(wmUI,800)}
  else if(k==='choose'){clearTimeout(WR.t);toast('Choose a song in the window that opens...');
    let r;try{r=await api('/api/wrapped/music/choose',{})}catch(er){toast('Could not open the file window');return}
    if(r.error){toast(r.error);return}if(r.cancelled)return;
    wmReset();try{localStorage.setItem('ml_wmusic','1')}catch(er){}await wmStart();toast('Music added')}
  else if(k==='clear'){await api('/api/wrapped/music/clear',{});wmReset();WM.info={has:false};wmUI();wmChip(document.querySelector('#wrap .wst'));toast('Music removed')}
},true);

/* ---- shared "save this image" dialog, the year-in-colour card, next-year goal, single-slide mode ---- */
window.shareCanvas=function(c,name,title){
  WR._cv=c;WR._cvName=name;
  showModal('<button class="x" data-act="close">&#10005;</button><div class="setm"><h2>'+(title||'Save this image')+'</h2><div class="shp"><img id="wsimg" alt="" style="max-height:62vh;border-radius:10px"></div><div class="acts" style="margin-top:16px"><button class="btn r s" data-ws="save">Save image</button><button class="btn g s" data-ws="copy">Copy image</button></div></div>');
  const im=document.getElementById('wsimg');if(im)im.src=c.toDataURL('image/png');
};
window.stripCardCanvas=function(y){
  const ST=window.dayStrip(y),W=1080,H=1920,c=document.createElement('canvas');c.width=W;c.height=H;const x=c.getContext('2d');
  let g=x.createLinearGradient(0,0,W,H);g.addColorStop(0,'#0b0b14');g.addColorStop(1,'#1d1236');x.fillStyle=g;x.fillRect(0,0,W,H);
  x.save();x.globalCompositeOperation='screen';[['#ff8000',470],['#00e054',540],['#40bcf4',610]].forEach(([cl,cx])=>{x.fillStyle=cl;x.beginPath();x.arc(cx,170,50,0,6.283);x.fill()});x.restore();
  x.textAlign='center';x.fillStyle='#ffffffcc';x.font='700 34px Helvetica,Arial,sans-serif';x.fillText('L E T T E R B O X D',W/2,290);
  x.fillStyle='#fff';x.font='900 150px Helvetica,Arial,sans-serif';x.fillText(String(y),W/2,520);
  x.font='700 56px Helvetica,Arial,sans-serif';x.fillStyle='#ffffffd0';x.fillText('in colour',W/2,600);
  const X0=70,Y0=700,SW=W-140,SH=760,n=ST.days;
  x.save();x.beginPath();x.roundRect(X0,Y0,SW,SH,26);x.clip();x.fillStyle='#ffffff10';x.fillRect(X0,Y0,SW,SH);
  x.save();x.filter='blur(16px) saturate(1.5)';ST.cells.forEach(cl=>{if(cl.col){x.fillStyle=cl.col;x.fillRect(X0+cl.i*SW/n-1,Y0,SW/n+2,SH)}});x.restore();
  ST.cells.forEach(cl=>{if(cl.col){x.fillStyle=cl.col;x.fillRect(X0+cl.i*SW/n,Y0,SW/n+0.8,SH)}});x.restore();
  const MN3=['JAN','FEB','MAR','APR','MAY','JUN','JUL','AUG','SEP','OCT','NOV','DEC'];x.font='700 26px Helvetica,Arial,sans-serif';x.fillStyle='#ffffffb0';x.textAlign='left';
  for(let m=0;m<12;m++){const di=Math.round((new Date(+y,m,1)-new Date(+y,0,1))/864e5);x.fillText(MN3[m],X0+di*SW/n+4,Y0+SH+46)}
  x.textAlign='left';const L=ST.legend.slice(0,8);L.forEach((l,i)=>{const col=i%2,row=Math.floor(i/2),lx=X0+col*480,ly=1640+row*62;x.fillStyle=window.gcol(l[0]);x.beginPath();x.arc(lx+16,ly-10,14,0,6.283);x.fill();x.fillStyle='#fff';x.font='700 36px Helvetica,Arial,sans-serif';const nw=x.measureText(l[0]).width;x.fillText(l[0],lx+44,ly);x.fillStyle='#ffffff99';x.font='500 30px Helvetica,Arial,sans-serif';x.fillText(l[1]+' days',lx+44+nw+14,ly)});
  const films=new Set(ST.E.map(e=>e.m.id)).size;x.textAlign='center';x.fillStyle='#ffffffb0';x.font='600 34px Helvetica,Arial,sans-serif';x.fillText(films+' films on '+ST.cells.filter(k=>k.ms.length).length+' days',W/2,1880);
  return c;
};
function wrapNext(el){
  const box=el.querySelector('.wst .wnext');if(!box||!WR.sum)return;
  const D=WR.sum,cy=new Date().getFullYear(),y=+D.y;
  if(D.y==='all'||y>cy){box.remove();return}
  const ty=y>=cy?y+1:cy,doy=Math.max(1,Math.floor((new Date()-new Date(cy,0,0))/864e5)),proj=y===cy?Math.max(D.n,Math.round(D.n/doy*365)):D.n;
  let sug=proj<=40?Math.ceil(proj*1.15/5)*5:Math.ceil(proj*1.1/10)*10;sug=Math.max(10,sug);
  const g=(S.st&&S.st.goal)||{},already=ty===cy+1?(g.next&&g.next.y===ty?g.next.n:0):(g.year||0);
  WR.nx={ty,cy,n:already||sug,had:!!already};
  box.innerHTML=`<div class="wnx"><span>${y===cy?'At your pace '+y+' ends on about '+proj+' films.':'You watched '+D.n+' films in '+y+'.'} A goal for ${ty}?</span><div class="wnxr"><button data-nx="-" aria-label="Fewer">&minus;</button><b id="wnxn">${WR.nx.n}</b><button data-nx="+" aria-label="More">+</button><span class="wbtn" data-nx="set">${already?'Update':'Set'} my ${ty} goal</span></div></div>`;
}
document.addEventListener('click',async e=>{
  const b=e.target.closest('#wrap [data-nx]');if(!b||!WR.nx)return;e.preventDefault();e.stopPropagation();
  const k=b.dataset.nx,out=document.getElementById('wnxn');
  if(k==='-'){WR.nx.n=Math.max(5,WR.nx.n-5);out.textContent=WR.nx.n}
  else if(k==='+'){WR.nx.n=Math.min(2000,WR.nx.n+5);out.textContent=WR.nx.n}
  else if(k==='set'){
    const body=WR.nx.ty>WR.nx.cy?{next_y:WR.nx.ty,next_n:WR.nx.n}:{year:WR.nx.n};
    let r;try{r=await api('/api/goal',body)}catch(er){toast('Could not save the goal');return}
    if(r&&r.ok){S.st=Object.assign(S.st||{},{goal:r.goal});b.textContent='\u2713 Goal set: '+WR.nx.n+' in '+WR.nx.ty;b.style.background='#00e054';toast('Goal saved: '+WR.nx.n+' films in '+WR.nx.ty)}else toast('Could not save the goal');
  }
},true);
/* the Recap buttons: play just one Wrapped slide */
window.wrapOpenOne=function(y,k){
  WR.y=String(y);WR.single={k};wrapOpen();
  const i=(WR.sl||[]).findIndex(s=>s.h&&s.h.indexOf('<div class="wk">'+k+'</div>')>-1);
  if(i<0){WR.single=null;wrapClose();toast('That slide is not available for '+y+' yet (not enough data).');return}
  WR.single.i=i;wrapShow(i);setTimeout(()=>{const e=document.getElementById('wrap');if(e)e.classList.add('wready')},450);
};

const _wo7=wrapOpen;
wrapOpen=function(){
  _wo7();
  const el=document.getElementById('wrap');if(!el)return;
  if(!el.querySelector('.wscene')){
    const dust=Array.from({length:16},()=>{const z=2+Math.random()*5;
      return '<i class="wd" style="left:'+(Math.random()*100).toFixed(1)+'%;width:'+z.toFixed(1)+'px;height:'+z.toFixed(1)+'px;--o:'+(.18+Math.random()*.45).toFixed(2)+';--dx:'+((Math.random()*120-60)|0)+'px;animation-duration:'+(9+Math.random()*14).toFixed(1)+'s;animation-delay:-'+(Math.random()*20).toFixed(1)+'s'+'"></i>'}).join('');
    el.querySelector('.wbg').insertAdjacentHTML('afterend','<div class="wscene"></div><div class="wtint"></div><div class="wbeam"></div><div class="wwallw"></div><div class="wdustw">'+dust+'</div><div class="wspot"></div>');
  }
  WR.g={};if(!el.querySelector('.wshot'))el.insertAdjacentHTML('beforeend','<span class="wshot" data-ws="open" title="Save this slide as an image">\u{1F4F7}</span>');
  let px=innerWidth/2,py=innerHeight*.4,raf=0;
  el.addEventListener('pointermove',e=>{
    px=e.clientX;py=e.clientY;if(raf)return;
    raf=requestAnimationFrame(()=>{raf=0;el.style.setProperty('--mx',(px/innerWidth*2-1).toFixed(3));el.style.setProperty('--my',(py/innerHeight*2-1).toFixed(3));el.style.setProperty('--sx',px+'px');el.style.setProperty('--sy',py+'px')});
  });
  if(WR.single)el.classList.add('wsingle');else wmStart();
  /* weaker PCs: if the first second runs below ~30 fps, switch to the lighter look (static scene, no spotlight or dust) */
  {const ds=[];let last=0,skip=5,t0=0;const mon=t=>{if(!document.getElementById('wrap'))return;
    if(!t0)t0=t;if(last){const d=t-last;if(skip>0)skip--;else if(d<500)ds.push(d)}last=t;
    if(ds.length>=24||(t-t0>2600&&ds.length>=8)){ds.sort((a,b)=>a-b);if(ds[ds.length>>1]>34)el.classList.add('wlite');return}
    requestAnimationFrame(mon)};requestAnimationFrame(mon)}
  const st=el.querySelector('.wst');if(st)new MutationObserver(rs=>{if(rs.some(r=>[...r.removedNodes].some(n=>!(n.classList&&(n.classList.contains('wmusic')||n.classList.contains('wgbadge'))))))wrapFx()}).observe(st,{childList:true});
  wrapFx();
};
const _ws7=wrapShow;
wrapShow=function(i){
  if(WR.single&&WR.single.i!==undefined&&i!==WR.single.i){wrapClose();return}
  if(WR.sl&&!WR.sl._dur){WR.sl._dur=1;WR.sl.forEach((s,k)=>{if(!s.dur)s.dur=wrapDur(s,k)})}
  _ws7(i);
};
const _wc7=wrapClose;
wrapClose=function(){wmStop();clearTimeout(WR._cu);const c=document.getElementById('wconf');if(c)c.remove();WR.single=null;_wc7()};
/* ---------- poster page ---------- */
const PZI={};let PZST=[],PZN=0;
const tmi=(p,w)=>'https://image.tmdb.org/t/p/'+w+p;
async function pzOpen(id){
  const m=S.movies.find(x=>x.id===id);if(!m)return;
  pzClose();
  document.body.insertAdjacentHTML('beforeend',`<div id="pzp" style="--pz-h:${hue(m.title)}"><button class="pzx" data-x="pzclose" title="Close (Esc)">&#10005;</button><div class="pzs"><div class="pzld">LOADING</div></div></div>`);
  document.body.classList.add('lock');
  let info=PZI[id];
  if(!info){try{info=await api('/api/page?id='+id)}catch(e){info={error:'offline'}}if(info&&!info.error)PZI[id]=info}
  if(!document.querySelector('#pzp'))return;
  pzBuild(m,info);
}
function pzClose(){
  const lb=document.querySelector('#pzlb');if(lb)lb.remove();
  const p=document.querySelector('#pzp');if(p)p.remove();
  if(!modalOpen)document.body.classList.remove('lock');
}
function pzTheme(c){
  const p=document.querySelector('#pzp');if(!p||!c)return;
  p.style.setProperty('--pz-h',Math.round(c[0]));p.style.setProperty('--pz-s',Math.round(Math.min(.7,Math.max(.22,c[1]))*100)+'%');
}
const PZW=['','Terrible','Awful','Bad','Poor','Okay','Decent','Good','Great','Amazing','Masterpiece'];
const scHue=v=>Math.round(v*12);
function pzRing(v,label,txt,cls){const R=46,C=2*Math.PI*R;return `<div class="pzring ${cls||''}"><svg viewBox="0 0 110 110"><circle class="tr" cx="55" cy="55" r="${R}"/><circle class="fg" cx="55" cy="55" r="${R}" style="stroke-dasharray:${(C*v/10).toFixed(1)} ${C.toFixed(1)};opacity:${v?1:0}"/></svg><b>${txt}</b><span>${label}</span></div>`}
function heroRing(m){return m.rating?`<div class="hring">${pzRing(m.rating,'TMDB',m.rating.toFixed(1),'')}</div>`:''}
function pzBuild(m,info){
  const ok=info&&!info.error,dirs=m.director?m.director.split(', '):[];
  const meta=[m.year,ok&&info.cert?info.cert:'',rt(m)].filter(Boolean).map(esc).concat(ok&&info.lang?['Language : '+esc(info.lang)]:[]).join('<i>|</i>');
  const cur=Math.round((m.my_rating||0)*2),rate=m.rating||0;
  const widget=`<div class="pzrate" style="--sc:${scHue(cur)}"><div class="pzrings">${rate?pzRing(rate,'TMDB',rate.toFixed(1),''):''}${pzRing(cur,'YOU',cur||'-','you')}</div>
   <input class="pzsl" type="range" min="0" max="10" step="1" value="${cur}" data-pzsl="${m.id}" style="--p:${cur*10}%" aria-label="Your rating">
   <div class="pzslh"><span>SLIDE TO RATE</span><em id="pzsv">${cur?PZW[cur]:''}</em></div><a class="pzlog" id="pzlog" data-x="pzlog" data-id="${m.id}" style="display:none">&#127916; Log the movie</a></div>`;
  PZST=ok?info.stills:[];
  const im=(p,i)=>`<img loading="lazy" src="${tmi(p,'w780')}" data-x="pzzoom" data-i="${i}" alt="" onload="this.classList.add('ld')" onerror="this.remove()">`;
  const grid=PZST.slice(0,9).map((p,i)=>im(p,i)).join(''),strip=PZST.slice(9,13).map((p,i)=>im(p,9+i)).join('');
  const prov=ok&&info.providers.length?`<div class="pzwh"><h4>Where to watch${info.region?' ('+esc(info.region)+')':''}:</h4><div>${info.providers.map(p=>`<a ${info.link?`href="${esc(info.link)}" target="_blank" rel="noopener"`:''} title="${esc(p.name)}"><img src="${tmi(p.logo,'w92')}" alt="${esc(p.name)}"></a>`).join('')}</div><small>Streaming data by JustWatch</small></div>`:'';
  const cast=m.cast.length?`<h4>Cast:</h4>${m.cast.map(n=>`<a data-person="${esc(n)}">${esc(n)}</a>`).join('')}`:'';
  const pr=m.my_rating?`<div class="pzpr"><b>&#9733;</b> Personal Rate: ${m.my_rating*2}/10</div>`:'';
  const note=!ok?`<div class="pzcap" style="opacity:.7;letter-spacing:.05em">${esc(info&&info.error||'')} (the rest of the page still works.)</div>`:'';
  document.querySelector('#pzp .pzs').innerHTML=`
   <section class="pzh" style="${m.backdrop?`background-image:url(/img/b/${m.id}?v=${m.v})`:''}">${pr}
    <div class="pzw"><div class="pzti">
      <img class="pzlogo" src="/img/l/${m.id}" alt="" onload="this.nextElementSibling.style.display='none'" onerror="this.remove()"><h1>${esc(m.title)}</h1>
      <div class="pzmeta">${meta}</div></div>
     <div class="pzin">
      <div class="pzposter">${m.poster?`<img src="/img/p/${m.id}?v=${m.v}" alt="">`:`<div class="fb" style="--h:${hue(m.title)}">${esc(m.title)}</div>`}</div>
      <div class="pztx">${dirs.length?`<b>Directed by : ${esc(dirs.join(', '))}</b>`:''}${m.cast.length?`<div>Cast : ${esc(m.cast.slice(0,3).join(', '))}</div>`:''}
       <p>${esc(m.overview||'')}</p>
       <div class="pzch">${m.genres.slice(0,4).map(g=>`<span>${esc(g)}</span>`).join('')}</div>
       <div class="pzch"><a class="pzplay" data-play="${m.id}">&#9654; Play in mpv${m.resume_on&&m.resume_at?' ('+esc(m.resume_at)+')':''}</a>
        <a class="pzb2${m.watched?' on':''}" data-act="watch" data-id="${m.id}">${m.watched?'&#10003; Watched':'Mark watched'}</a>
        <a class="pzb2${m.mylist?' on':''}" data-act="mylist" data-id="${m.id}">${m.mylist?'&#9829; In watchlist':'+ Watchlist'}</a>
        ${m.trailer?`<a class="pzb2" data-x="pztrailer" data-id="${m.id}">&#9654; Trailer</a>`:''}
        <a class="pzb2" data-x="pzdetails" data-id="${m.id}">Details &amp; tools</a></div></div>
      ${widget}</div></div></section>
   ${grid?`<div class="pzcap">GALLERY<br>&#8964;</div><div class="pzgrid">${grid}</div>`:note}
   ${m.tagline?`<div class="pzq">&ldquo;${esc(m.tagline)}&rdquo;</div>`:'<div style="height:50px"></div>'}
   <footer class="pzft"><div class="pzfh"><span>${esc(ok&&info.orig?info.orig:m.title)}</span><small>${esc([m.year,m.genres.slice(0,2).join(' / ')].filter(Boolean).join(' - '))}</small></div>
    <div class="pzfb${strip?'':' solo'}">${strip?`<div class="pzstrip">${strip}</div>`:''}<div class="pzcol">${cast}${prov}</div></div></footer>`;
  const bi=new Image();bi.onload=()=>{try{pzTheme(extract(bi))}catch(e){}};
  bi.src=m.backdrop?`/img/b/${m.id}?v=${m.v}`:`/img/p/${m.id}?v=${m.v}`;
}
function pzZoom(i){
  PZN=(i+PZST.length)%PZST.length;
  let lb=document.querySelector('#pzlb');
  if(!lb){document.body.insertAdjacentHTML('beforeend','<div id="pzlb" data-x="pzlbclose"><button class="pzx" data-x="pzlbclose">&#10005;</button><span class="pza l" data-x="pzprev">&#8249;</span><img alt=""><span class="pza r" data-x="pznext">&#8250;</span></div>');lb=document.querySelector('#pzlb')}
  lb.querySelector('img').src=tmi(PZST[PZN],'w1280');
}
document.addEventListener('click',async e=>{
  const x=e.target.closest&&e.target.closest('[data-x]');
  if(e.target.closest&&e.target.closest('#pzp [data-person]')){setTimeout(pzClose,0);return}
  if(!x)return;const a=x.dataset.x;
  if(a==='pzopen'){pzOpen(x.dataset.id)}
  else if(a==='pzclose')pzClose();
  else if(a==='pzzoom')pzZoom(+x.dataset.i);
  else if(a==='pzlbclose'){if(e.target===x||x.tagName==='BUTTON'){const lb=document.querySelector('#pzlb');if(lb)lb.remove()}}
  else if(a==='pzlog'){
    const id=x.dataset.id,sl=document.querySelector('.pzsl'),v=sl?+sl.value:0;if(!v)return;
    x.textContent='Logging...';
    const r=await api('/api/diary/add',{id,rating:v/2,date:td()});
    if(r.error){toast(r.error);x.textContent='Log the movie';return}
    await loadMovies();try{confetti(40)}catch(er){}
    const wb=document.querySelector('#pzp .pzb2[data-act="watch"]');if(wb){wb.classList.add('on');wb.innerHTML='&#10003; Watched'}
    x.classList.add('done');x.dataset.x='pzdiary';x.innerHTML='&#10003; Logged to your diary &middot; view';toast('Logged: '+v+'/10');
  }
  else if(a==='pzdiary'){pzClose();const tb=document.querySelector('.tab[data-view="diary"]');if(tb)tb.click()}
  else if(a==='pztrailer'){pzClose();openDetails(x.dataset.id,false,true)}
  else if(a==='pzdetails'){const id=x.dataset.id;pzClose();_odPz(id)}
  else if(a==='pzprev'){e.stopPropagation();pzZoom(PZN-1)}
  else if(a==='pznext'){e.stopPropagation();pzZoom(PZN+1)}
});
window.addEventListener('keydown',e=>{
  const lb=document.querySelector('#pzlb'),p=document.querySelector('#pzp');
  if(!lb&&!p)return;
  if(e.key==='Escape'){e.stopImmediatePropagation();e.preventDefault();if(lb)lb.remove();else pzClose()}
  else if(lb&&e.key==='ArrowLeft'){e.stopImmediatePropagation();pzZoom(PZN-1)}
  else if(lb&&e.key==='ArrowRight'){e.stopImmediatePropagation();pzZoom(PZN+1)}
},true);

/* clicking a movie opens the poster page; the old details window is still behind "Details & tools" */
const _odPz=openDetails;
openDetails=function(id,matchOpen,trailer){
  if(matchOpen||trailer||modalOpen){pzClose();return _odPz(id,matchOpen,trailer)}
  pzOpen(id);
};
const PZSTR=['','Terrible','Awful','Bad','Poor','Okay','Decent','Good','Great','Amazing','Masterpiece'];
document.addEventListener('input',e=>{
  const s=e.target;if(!s.classList||!s.classList.contains('pzsl'))return;
  const v=+s.value,box=document.querySelector('.pzrate'),rg=box.querySelector('.pzring.you'),C=2*Math.PI*46;
  rg.querySelector('.fg').style.strokeDasharray=(C*v/10).toFixed(1)+' '+C.toFixed(1);rg.querySelector('.fg').style.opacity=v?1:0;
  rg.querySelector('b').textContent=v||'-';box.style.setProperty('--sc',scHue(v));s.style.setProperty('--p',v*10+'%');
  document.querySelector('#pzsv').textContent=PZSTR[v]||'';
  const m=S.movies.find(x=>x.id===s.dataset.pzsl),lg=document.querySelector('#pzlog');
  const same=m&&v===Math.round((m.my_rating||0)*2)&&(m.diary||[]).length>0;
  if(lg){lg.style.display=v>0&&!same?'inline-flex':'none';if(!lg.dataset.x||lg.dataset.x==='pzdiary'){lg.dataset.x='pzlog';lg.classList.remove('done');lg.innerHTML='&#127916; Log the movie'}}
});
/* the whole app takes on the colour of the poster under your mouse */
const TINT={};let TBASE=[262,.45],TLAST='';
const PZG=(h,s)=>`radial-gradient(ellipse 90% 70% at 15% -5%,hsl(${h} ${s}% 27% / .75),transparent 62%),radial-gradient(ellipse 70% 60% at 100% 35%,hsl(${(h+38)%360} ${s}% 22% / .5),transparent 62%),hsl(${h} ${Math.round(s*.7)}% 9%)`;
let PZL=0,PZK='',PZB=null;
document.body.insertAdjacentHTML('afterbegin','<div id="pzbg"><div class="l on" style="background:'+PZG(262,45)+'"></div><div class="l"></div></div>');
function tintSet(h,s,base){
  h=Math.round(h);s=Math.round(Math.min(65,Math.max(24,s*100)));
  const k=h+'/'+s;if(k===PZK)return;PZK=k;
  const L=document.querySelectorAll('#pzbg .l');if(L.length<2)return;
  const nx=L[PZL^1],pv=L[PZL];nx.style.background=PZG(h,s);nx.classList.add('on');pv.classList.remove('on');PZL^=1;
  if(base&&(!PZB||Math.abs(PZB[0]-h)>8)){PZB=[h,s];document.body.style.setProperty('--th',h);document.body.style.setProperty('--ts',s)}
}
function tintOf(img){const k=img.currentSrc||img.src;if(TINT[k])return TINT[k];try{const c=extract(img);TINT[k]=c;return c}catch(e){return null}}
let PZT=0,PZC=null;
document.addEventListener('mouseover',e=>{
  const x=e.target,c=x.closest&&x.closest('.card');
  if(c){
    if(c===PZC)return;PZC=c;clearTimeout(PZT);
    PZT=setTimeout(()=>{
      const im=c.querySelector('.poster img');if(!im||!im.complete||!im.naturalWidth)return;
      const t=tintOf(im);if(t){c.style.setProperty('--ch',Math.round(t[0]));tintSet(t[0],t[1])}
    },110);
    return;
  }
  if(x.closest&&x.closest('#pv'))return;              /* the hover preview belongs to its card */
  if(PZC){PZC=null;clearTimeout(PZT);PZT=setTimeout(()=>{if(!PZC)tintSet(TBASE[0],TBASE[1])},260)}
});
setInterval(()=>{
  if(document.querySelector('#pzp'))return;
  if(S.view!=='home'){if(TLAST!=='x'){TLAST='x';TBASE=[262,.45];tintSet(262,.45,true)}return}
  const bg=document.querySelector('.slide.on .bg');if(!bg)return;
  const m=/url\((.*?)\)/.exec(bg.style.backgroundImage||'');if(!m)return;
  const u=m[1].replace(/["']/g,'');if(u===TLAST)return;TLAST=u;
  const im=new Image();im.onload=()=>{const t=tintOf(im);if(t){TBASE=[t[0],t[1]];if(!document.querySelector('.card:hover'))tintSet(t[0],t[1],true)}};im.src=u;
},1200);

/* ---------- home: poster-style sections + footer on every page ---------- */
function heroInfo(m){
  const d=m.director?m.director.split(', '):[];
  return `<div class="hinfo">${m.poster?`<img class="hposter" src="/img/p/${m.id}?v=${m.v}" alt="">`:''}<div class="htx">${d.length?`<b>Directed by : ${esc(d.join(', '))}</b>`:''}${m.cast.length?`<div>Cast : ${esc(m.cast.slice(0,3).join(', '))}</div>`:''}<p>${esc(m.overview||'')}</p><div class="hpills">${m.genres.slice(0,3).map(g=>`<span>${esc(g)}</span>`).join('')}</div></div></div>`;
}
function pzGallery(list){
  const l=[...list].filter(m=>m.backdrop).sort((a,b)=>b.added-a.added).slice(0,9);
  const n=Math.floor(l.length/3)*3;if(n<3)return '';
  return `<div class="pzcap">RECENTLY ADDED<br>&#8964;</div><div class="pzgrid hgal">${l.slice(0,n).map(m=>`<div class="gt" data-info="${m.id}"><img loading="lazy" src="/img/b/${m.id}?v=${m.v}" alt="" onload="this.classList.add('ld')"><span><b>${esc(m.title)}</b>${m.year?' &middot; '+m.year:''}${m.rating?' &middot; &#9733; '+m.rating.toFixed(1):''}</span></div>`).join('')}</div>`;
}
function pzQuote(list){
  const l=list.filter(m=>m.tagline);if(!l.length)return '';
  const d=new Date(),k=Math.floor((d-new Date(d.getFullYear(),0,0))/864e5),m=l[k%l.length];
  return `<div class="pzq" data-info="${m.id}" style="cursor:pointer">&ldquo;${esc(m.tagline)}&rdquo;<small>${esc(m.title)}${m.year?' ('+m.year+')':''}</small></div>`;
}
function pzFoot(){
  const app=$('#app');if(!app||!S.movies.length||app.querySelector('.empty,.pzfoot'))return;
  const L=S.movies,n=L.length,hrs=Math.round(L.reduce((a,m)=>a+(m.runtime||0),0)/60),w=L.filter(m=>m.watched).length;
  const cnt=f=>{const c={};L.forEach(m=>f(m).forEach(k=>{if(k)c[k]=(c[k]||0)+1}));return Object.entries(c).sort((a,b)=>b[1]-a[1])};
  const dirs=cnt(m=>m.director?m.director.split(', '):[]).slice(0,5),gens=cnt(m=>m.genres).slice(0,5);
  const st=[...L].filter(m=>m.backdrop).sort((a,b)=>(b.rating||0)-(a.rating||0)).slice(0,4);
  app.insertAdjacentHTML('beforeend',`<div style="flex:1;min-height:70px"></div><footer class="pzft pzfoot"><div class="pzfh"><span>LETTERBOXD</span><small>${n} films &middot; ${hrs} h of movies &middot; ${w} watched</small></div>
   <div class="pzfb${st.length?'':' solo'}">${st.length?`<div class="pzstrip">${st.map(m=>`<img src="/img/b/${m.id}?v=${m.v}" data-info="${m.id}" loading="lazy" alt="" title="${esc(m.title)}">`).join('')}</div>`:''}
   <div class="pzcol"><h4>Top directors:</h4>${dirs.map(d=>`<a data-person="${esc(d[0])}">${esc(d[0])} <small>&middot; ${d[1]}</small></a>`).join('')||'<small>-</small>'}
   <div class="pzwh"><h4>Favourite genres:</h4>${gens.map(g=>`<span class="pzgp">${esc(g[0])}</span>`).join('')||'<small>-</small>'}</div></div></div></footer>`);
}

/* ---------- Recap page: Wrapped banner on top, old stats below (and a safety net) ---------- */
function pzRecapHero(){
  try{
    const E=diaryEntries(window.__recL||S.movies);if(!E.length)return '';
    const yrs=[...new Set(E.map(e=>e.d.slice(0,4)))].sort().reverse();
    const y=(WR.y==='all'||yrs.includes(WR.y))?WR.y:yrs[0],F=y==='all'?E:E.filter(e=>e.d.startsWith(y));
    const films=[...new Set(F.map(e=>e.m.id))].map(id=>F.find(e=>e.m.id===id).m);
    const mins=F.reduce((a,e)=>a+(e.m.runtime||0),0),gc={};
    F.forEach(e=>(e.m.genres||[]).forEach(g=>gc[g]=(gc[g]||0)+1));const g0=Object.entries(gc).sort((a,b)=>b[1]-a[1])[0];
    const ps=films.filter(m=>m.poster).sort((a,b)=>(b.my_rating||0)-(a.my_rating||0)||(b.rating||0)-(a.rating||0)).slice(0,4);
    const lab=y==='all'?'ALL-TIME':y;
    return `<section class="wrh" style="--hh:${hue(String(y))}"><div class="wrh-t"><span class="wrh-k">YOUR ${lab} WRAPPED</span><h2>Your year<br>in film.</h2>
     <p>${F.length} films &middot; ${Math.round(mins/60)} hours${g0?' &middot; mostly '+esc(g0[0]):''}</p>
     <div class="wrh-b"><a class="wrh-play" data-x="wrapped">&#9654; Play my Wrapped</a>${yrs.slice(0,6).map(v=>`<a class="wrh-y${v===y?' on':''}" data-x="wrapyear" data-y="${v}">${v}</a>`).join('')}<a class="wrh-y${y==='all'?' on':''}" data-x="wrapyear" data-y="all">All time</a></div></div>
     <div class="wrh-p">${ps.map((m,i)=>`<img src="/img/p/${m.id}?v=${m.v}" style="--i:${i}" alt="">`).join('')}</div></section>`;
  }catch(e){console.error(e);return ''}
}
window.addEventListener('load',()=>{const _rvPz=recapView;recapView=function(list){
  let body='';
  try{body=_rvPz(list)}catch(e){console.error(e);body='<div class="bar"><h2>Year in Film</h2></div><div class="note" style="margin:10px 5%">The detailed stats could not be drawn ('+esc(String(e&&e.message||e))+'). Your Wrapped still works.</div>'}
  const hero=pzRecapHero(),k=body.indexOf('</a></div>');
  return k>-1&&k<900?body.slice(0,k+10)+hero+body.slice(k+10):hero+body;
}});
document.addEventListener('click',e=>{
  const x=e.target.closest&&e.target.closest('[data-x="wrapyear"]');if(!x)return;
  WR.y=x.dataset.y;if(x.dataset.y!=='all')S.ry=x.dataset.y;render();
});

/* ---------- Wrapped: bolder colours, ranked lists, summary card ---------- */
function pzAugment(sl){
  if(!sl||!WR.sum)return sl;
  try{
    const D=WR.sum,lab=D.y==='all'?'ALL-TIME':D.y,PAL=[['#1b0b3a','#7b2ff7'],['#06402b','#1ed760'],['#4a0f2a','#ff3d81'],['#0a2a66','#2f80ff'],['#5a2a00','#ff9100'],['#003d3d','#00e5c3'],['#3a0a5a','#e040fb'],['#4a1010','#ff5252']];
    const rank=(k,rows)=>`<div class="wk">${k}</div><div class="wrank">${rows.map((r,i)=>`<div class="wrk" style="animation-delay:${.2+i*.13}s"><b>${i+1}</b>${r.img?`<img src="${r.img}" alt="">`:''}<div><span>${r.t}</span><small>${r.s}</small></div></div>`).join('')}</div>`;
    const add=(after,s)=>{let i=sl.findIndex(x=>x.h&&x.h.indexOf(after)>-1);if(i<0)i=Math.max(0,sl.length-2);sl.splice(i+1,0,s)};
    if(D.gs.length>=3)add(sl.some(x=>x.h&&x.h.indexOf('>Guess time<')>-1)?'>Guess time<':'You watched',{c:PAL[0],gk:'genre',ans:D.gs[0][0],h:rank('Your top genres',D.gs.slice(0,5).map(g=>({t:esc((typeof EG9!=='undefined'&&EG9[g[0]]?EG9[g[0]]+' ':'')+g[0]),s:g[1]+' watch'+(g[1]===1?'':'es')})))});
    if(D.dr.length>=2)add('Who you kept',{c:PAL[2],h:rank('Your top directors',D.dr.slice(0,5).map(d=>({t:esc(d[0]),s:d[1]+' film'+(d[1]===1?'':'s')})))});
    if(D.top5.length>=3)add('Your favourite',{c:PAL[3],bd:D.top5[0],h:rank('Your top films',D.top5.slice(0,5).map(m=>({t:esc(m.title),s:esc([m.year,m.my_rating?hst(m.my_rating):(m.rating?'\u2605 '+m.rating.toFixed(1):'')].filter(Boolean).join(' \u00B7 ')),img:`/img/p/${m.id}?v=${m.v}`})))});
    const tp=D.top5.slice(0,5),gg=D.gs.slice(0,5),pp=D.posters.slice(0,3);
    sl.splice(Math.max(1,sl.length-1),0,{c:PAL[4],h:`<div class="wcard"><div class="wcl"><div class="wcs">YOUR ${lab} WRAPPED</div>
      <div class="wcc"><div><h4>TOP FILMS</h4><ol>${tp.map(m=>`<li>${esc(m.title)}</li>`).join('')||'<li>-</li>'}</ol></div><div><h4>TOP GENRES</h4><ol>${gg.map(g=>`<li>${esc(g[0])}</li>`).join('')||'<li>-</li>'}</ol></div></div>
      <div class="wcn"><div><b>${D.n}</b><span>films</span></div><div><b>${D.hrs}</b><span>hours</span></div><div><b>${D.st.best}</b><span>day streak</span></div></div>
      <div class="wcp">${D.pe[2]} ${esc(D.pe[0])}</div></div>
      <div class="wcr">${pp.map((m,i)=>`<img src="/img/p/${m.id}?v=${m.v}" style="--i:${i}" alt="">`).join('')}</div></div>`,dur:7500});
    sl.forEach((s,i)=>{s.c=PAL[i%PAL.length]});
  }catch(e){console.error(e)}
  return sl;
}
window.addEventListener('load',()=>{const _ws=window.wrapShow;window.wrapShow=function(i){if(i===0&&WR.sl&&!WR.sl._pz){WR.sl._pz=1;pzAugment(WR.sl)}return _ws.apply(this,arguments)}});
const _rndPz=render;
render=function(){
  try{_rndPz()}catch(e){console.error(e);const ap=$('#app');if(ap)ap.innerHTML='<div class="note" style="margin:130px 5% 40px">This page could not be drawn ('+esc(String(e&&e.message||e))+'). Try another tab, or tell me this message.</div>'}
  try{pzLib()}catch(e){}try{pzFoot()}catch(e){}
};

/* ---------- new layout: clean poster cards, chapter sections, wide "continue watching", stills mode ---------- */
S.lmode=localStorage.getItem('ml_lmode')||'posters';
card=function(m,rank,wide){
  wide=wide===true;
  const has=wide?(m.backdrop||m.poster):m.poster,src=(wide&&m.backdrop)?`/img/b/${m.id}?v=${m.v}`:`/img/p/${m.id}?v=${m.v}`;
  const img=has?`<img loading="lazy" src="${src}" alt="" onload="this.classList.add('ld')" onerror="this.remove()">`:'';
  const pct=m.resume_on?(m.resume_pct||0):0,left=pct&&m.runtime?Math.max(1,Math.round(m.runtime*(100-pct)/100)):0;
  const lt=left?(Math.floor(left/60)?Math.floor(left/60)+'h ':'')+(left%60)+'m left':'';
  const bar=pct?`<i class="pbar"><u style="width:${pct}%"></u></i>`:'';
  return `<div class="card${wide?' wc':''}" data-id="${m.id}"><div class="poster"><div class="fb" style="--h:${hue(m.title)}">${esc(m.title)}<i class="fy">${m.year||''}</i><span class="fa" data-pe="${m.id}">+ Add poster</span></div>${img}<span class="shine"></span>${m.media==='tv'?'<span class="tvb">TV</span>':''}
  <div class="ov"><div class="oi"><div class="ot">${esc(m.title)}</div><div class="om">${[m.year,rt(m),fmtSize(m.size)].filter(Boolean).join(' &bull; ')}</div>${qbHtml(m)}${m.my_rating?`<div class="lbs">${hs(m.my_rating)}</div>`:''}${qrHtml(m)}
   <div class="oa"><button class="rb play" data-play="${m.id}" title="Play in mpv">&#9654;</button><button class="rb${m.watched?' on':''}" data-w="${m.id}" title="Mark watched">&#10003;</button><button class="rb${m.mylist?' on':''}" data-ml="${m.id}" title="${m.mylist?'Remove from My List':'Add to My List'}">${m.mylist?'&#9829;':'+'}</button><button class="rb" data-info="${m.id}" title="More info">i</button></div></div></div>
  ${m.watched?'<span class="sn">&#10003;</span>':''}${m.liked?'<span class="lk">&#9829;</span>':''}${m.trend?`<span class="ht">&#128293; ${m.trend}</span>`:''}${m.new?'<span class="nb">NEW</span>':''}${bar}</div>
  <div class="cap2"><div class="ct">${esc(m.title)}</div><div class="cm"><span>${lt||[m.year,rt(m)].filter(Boolean).join(' &bull; ')}</span>${m.rating?`<b class="cr">&#9733; ${m.rating.toFixed(1)}</b>`:''}</div></div></div>`;
};
rowHtml=function(t,list,rank,extra){
  const wide=t==='Continue watching';
  return `<section class="row${wide?' wide':''}" data-t="${esc(t)}"><h2>${esc(t)}<small>${list.length}</small>${extra||''}</h2><button class="arrow l" data-sc="-1">&#8249;</button>
  <div class="scroller">${list.map(m=>card(m,0,wide)).join('')}</div><button class="arrow r" data-sc="1">&#8250;</button></section>`;
};
function pzLib(){
  const app=$('#app');if(!app)return;
  const st=S.view==='all'&&!S.person&&S.lmode==='stills';
  app.classList.toggle('stills',st);
  const bar=app.querySelector('.bar');
  if(S.view==='all'&&bar&&app.querySelector('.grid')&&!bar.querySelector('[data-x="pzmode"]'))
    bar.insertAdjacentHTML('beforeend',`<button class="btn s g" data-x="pzmode" style="margin-left:8px">${S.lmode==='stills'?'POSTERS':'STILLS'}</button>`);
  const rows=[...app.querySelectorAll('.pzbody>.row')].map((r,i)=>[r,+getComputedStyle(r).order||0,i]).sort((a,b)=>a[1]-b[1]||a[2]-b[2]);
  rows.forEach((x,i)=>x[0].style.setProperty('--n','"'+String(i+1).padStart(2,'0')+'"'));
  if(st)app.querySelectorAll('.grid .poster img').forEach(i=>{if(i.src.indexOf('/img/p/')>-1)i.src=i.src.replace('/img/p/','/img/b/')});
}
document.addEventListener('click',e=>{
  const x=e.target.closest&&e.target.closest('[data-x="pzmode"]');if(!x)return;
  S.lmode=S.lmode==='stills'?'posters':'stills';localStorage.setItem('ml_lmode',S.lmode);S.anim=false;render();
});

poll();setInterval(poll,2000);
</script></body></html>
"""

REMOTE_PAGE = r"""<!DOCTYPE html>
<html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1,viewport-fit=cover">
<title>Letterboxd remote</title>
<style>
:root{--bg:#06060d;--s1:#11111e;--s2:#1b1b2f;--ink:#f4f4fb;--mute:#9a9ab8;--line:#2a2a44;--grad:linear-gradient(135deg,#4a2bff,#b03cff)}
*{box-sizing:border-box;-webkit-tap-highlight-color:transparent}
body{margin:0;background:var(--bg);color:var(--ink);font-family:"Segoe UI",system-ui,Helvetica,Arial,sans-serif}
header{position:sticky;top:0;z-index:5;display:flex;gap:8px;align-items:center;padding:10px 12px;background:#06060dee;border-bottom:1px solid var(--line)}
.logo{font-weight:900;letter-spacing:2px;font-size:15px;background:var(--grad);-webkit-background-clip:text;background-clip:text;color:transparent;white-space:nowrap}
input,select{background:var(--s2);border:1px solid var(--line);color:#fff;border-radius:999px;padding:10px 14px;font-size:16px;outline:none;min-width:0}
header input{flex:1}
.grid{display:grid;grid-template-columns:repeat(auto-fill,minmax(110px,1fr));gap:14px 10px;padding:14px}
.c{cursor:pointer}.p{position:relative;aspect-ratio:2/3;border-radius:9px;overflow:hidden;background:var(--s1)}
.p img{position:absolute;inset:0;width:100%;height:100%;object-fit:cover}
.fb{position:absolute;inset:0;display:flex;align-items:center;justify-content:center;text-align:center;padding:8px;font-weight:700;font-size:13px;background:linear-gradient(135deg,#2a2a5a,#12122a)}
.tk{position:absolute;top:5px;right:5px;background:#46d369;color:#000;border-radius:50%;width:19px;height:19px;font-size:11px;font-weight:900;display:flex;align-items:center;justify-content:center}
.t{font-size:12px;margin-top:5px;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}.m{font-size:11px;color:var(--mute)}
#login{min-height:100vh;display:none;flex-direction:column;align-items:center;justify-content:center;gap:14px;padding:20px;text-align:center}
#login input{width:min(280px,90vw);text-align:center;font-size:20px}
.btn{border:0;border-radius:999px;padding:12px 26px;font-size:16px;font-weight:700;color:#fff;background:var(--grad);cursor:pointer}
.btn.g{background:#ffffff26}
#err{color:#f88;min-height:20px}
#sheet{position:fixed;left:0;right:0;bottom:0;z-index:20;background:var(--s1);border-radius:18px 18px 0 0;padding:18px 18px calc(18px + env(safe-area-inset-bottom));box-shadow:0 -10px 40px #000;display:none;max-height:80vh;overflow:auto}
#shade{position:fixed;inset:0;background:#0009;z-index:15;display:none}
#sheet h2{margin:0 0 4px;font-size:21px}.meta{color:var(--mute);font-size:13px;margin-bottom:10px}
#sheet p{line-height:1.5;color:#dcdcf0;font-size:14px}.acts{display:flex;gap:10px;flex-wrap:wrap;margin-top:12px}
#toast{position:fixed;left:50%;bottom:24px;transform:translateX(-50%);background:#fff;color:#000;padding:10px 20px;border-radius:999px;z-index:50;display:none;font-weight:600}
</style></head><body>
<div id="login"><div class="logo" style="font-size:26px">LETTERBOXD</div><div style="color:var(--mute)">Enter your PIN to use this phone as a remote.</div>
 <input id="pin" type="password" inputmode="numeric" autocomplete="off" placeholder="PIN"><button class="btn" id="go">Unlock</button><div id="err"></div></div>
<div id="app" style="display:none"><header><span class="logo">MOVIES</span><input id="q" placeholder="Search..." autocomplete="off">
 <select id="so"><option value="az">A-Z</option><option value="rate">Top rated</option><option value="unw">Not watched</option></select></header>
 <div class="grid" id="grid"></div></div>
<div id="shade"></div><div id="sheet"></div><div id="toast"></div>
<script>
const $=s=>document.querySelector(s),esc=s=>String(s==null?'':s).replace(/[&<>"']/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
let M=[];
function fmt(b){return b?(b>=1073741824?(b/1073741824).toFixed(1)+' GB':Math.round(b/1048576)+' MB'):''}
function rt(m){return m.runtime?(Math.floor(m.runtime/60)?Math.floor(m.runtime/60)+'h ':'')+(m.runtime%60)+'m':''}
function toast(t){const e=$('#toast');e.textContent=t;e.style.display='block';clearTimeout(toast.t);toast.t=setTimeout(()=>e.style.display='none',3000)}
async function j(p,b){const r=await fetch(p,b===undefined?{}:{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify(b)});let d={};try{d=await r.json()}catch(e){}return{s:r.status,d}}
async function load(){
  const r=await j('/r/movies');
  if(r.s!==200){$('#login').style.display='flex';$('#app').style.display='none';return}
  $('#login').style.display='none';$('#app').style.display='block';M=r.d;draw();
}
async function login(){const r=await j('/r/login',{pin:$('#pin').value});if(r.d.error){$('#err').textContent=r.d.error;return}$('#pin').value='';$('#err').textContent='';load()}
function draw(){
  const q=$('#q').value.trim().toLowerCase(),so=$('#so').value;
  let l=M.filter(m=>!q||(m.title+' '+m.genres.join(' ')).toLowerCase().includes(q));
  if(so==='unw')l=l.filter(m=>!m.watched);
  l.sort(so==='rate'?(a,b)=>b.rating-a.rating:(a,b)=>a.title.localeCompare(b.title));
  $('#grid').innerHTML=l.map(m=>`<div class="c" data-id="${m.id}"><div class="p"><div class="fb">${esc(m.title)}</div>${m.poster?`<img loading="lazy" src="/r/img/${m.id}?v=${m.v}" onerror="this.remove()">`:''}${m.watched?'<span class="tk">&#10003;</span>':''}</div>
   <div class="t">${esc(m.title)}</div><div class="m">${[m.year,rt(m)].filter(Boolean).join(' &bull; ')}</div></div>`).join('')||'<div style="padding:30px;color:#9a9ab8">Nothing found.</div>';
}
function open(id){
  const m=M.find(x=>x.id===id);if(!m)return;
  const chips=[m.res,m.hdr,fmt(m.size)].filter(Boolean).join(' \u2022 ');
  $('#sheet').innerHTML=`<h2>${esc(m.title)}</h2><div class="meta">${[m.rating?'\u2605 '+m.rating.toFixed(1):'',m.year,rt(m),chips].filter(Boolean).join(' \u2022 ')}</div>
   <p>${esc(m.overview||'')}</p><div class="acts"><button class="btn" data-play="${m.id}">&#9654; Play on PC${m.resume_on&&m.resume_at?' ('+esc(m.resume_at)+')':''}</button>
   ${m.resume_on&&m.resume_at?`<button class="btn g" data-play="${m.id}" data-fresh="1">From start</button>`:''}<button class="btn g" id="cl">Close</button></div>`;
  $('#sheet').style.display='block';$('#shade').style.display='block';
}
function close(){$('#sheet').style.display='none';$('#shade').style.display='none'}
document.addEventListener('click',async e=>{
  const t=e.target,pl=t.closest('[data-play]');
  if(pl){const r=await j('/r/play',{id:pl.dataset.play,fresh:!!pl.dataset.fresh});toast(r.d.error||('Playing on your PC'+(r.d.start?' from '+r.d.start:'')));if(!r.d.error)close();return}
  if(t.id==='cl'||t.id==='shade'){close();return}
  const c=t.closest('.c');if(c)open(c.dataset.id);
});
$('#go').addEventListener('click',login);
$('#pin').addEventListener('keydown',e=>{if(e.key==='Enter')login()});
$('#q').addEventListener('input',draw);$('#so').addEventListener('change',draw);
load();
</script></body></html>
"""


if __name__ == "__main__":
    main()

"""
Merged DoodStream + Bysejikuar Extractor & Same-IP Ad-Free Streaming Server.

Ready for free single-IP hosting on:
  - Hugging Face Spaces (Docker SDK, port 7860, no credit card)
  - Koyeb / Render / Railway / Oracle Cloud VPS (uses $PORT)

Zero proxies, zero third-party ad iframes:
  1. Extracts DoodStream (MP4) via cloudscraper and Bysejikuar (AES-GCM HLS) directly.
  2. Proxies master playlists, sub-playlists, TS segments, and MP4 Range requests
     from the exact same server IP so IP-locked tokens play cleanly and ad-free.
"""

from __future__ import annotations

import base64
import html as html_lib
import json
import logging
import os
import random
import re
import string
import sys
import threading
import time
from typing import Any, Iterable, List, Optional, Tuple
from urllib.parse import quote, unquote, urljoin, urlparse, urlunparse

import requests
from cryptography.hazmat.primitives.ciphers.aead import AESGCM
from flask import Flask, Response, jsonify, request, stream_with_context

try:
    import cloudscraper  # type: ignore
except Exception:
    cloudscraper = None

# ---------------------------------------------------------------------------
# Logging & App
# ---------------------------------------------------------------------------

logging.basicConfig(
    level=logging.INFO,
    format="%(asctime)s [%(levelname)s] %(message)s",
    handlers=[logging.StreamHandler(sys.stdout)],
)
logger = logging.getLogger("merged_server")

app = Flask(__name__)

# ---------------------------------------------------------------------------
# Config
# ---------------------------------------------------------------------------

UA = (
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
    "(KHTML, like Gecko) Chrome/147.0.0.0 Safari/537.36"
)

BROWSER_HEADERS = {
    "User-Agent": UA,
    "Accept": (
        "text/html,application/xhtml+xml,application/xml;q=0.9,"
        "image/avif,image/webp,image/apng,*/*;q=0.8"
    ),
    "Accept-Language": "en-US,en;q=0.9",
    "Accept-Encoding": "gzip, deflate",
    "Upgrade-Insecure-Requests": "1",
    "DNT": "1",
}

DOOD_MIRRORS: List[str] = [
    "dood.watch",
    "playmogo.com",
    "dood.so",
    "dood.li",
    "doods.pro",
    "vidply.com",
    "ds2play.com",
    "ds2video.com",
    "d000d.com",
    "d0000d.com",
    "dood.ws",
    "dood.pm",
    "dood.re",
    "dood.to",
]

DOOD_HOST_HINTS = (
    "dood",
    "playmogo",
    "playmongo",
    "ds2play",
    "ds2video",
    "d000d",
    "d0000d",
    "d-s.io",
    "vidply",
)

BYSE_ALIASES = {
    "bysejikuar.com",
    "bikebyse.com",
    "byse.com",
    "bysejikuar",
}
BYSE_CANONICAL = "bysejikuar.com"

VIDARA_ORIGIN = "https://vidara.so"
LULU_ORIGIN = "https://lulustream.com"
VIDARA_RE = re.compile(r"vidara\.so/(?:v|e)/([A-Za-z0-9_-]{6,32})", re.IGNORECASE)
LULU_RE = re.compile(
    r"(?:lulustream\.com|lplaygo\.com|luluvdo\.com|lulu\.st)/(?:e|d|v)/([A-Za-z0-9_-]{6,32})",
    re.IGNORECASE,
)
DIRECT_MEDIA_RE = re.compile(r"^https?://.+\.(?:m3u8|mp4|webm)(?:$|[?#])", re.IGNORECASE)

LOCAL_DB_FILE = os.getenv("DATABASE_FILE", "custom_merged_data.json")
DB_URL = os.getenv(
    "DB_URL",
    "https://raw.githubusercontent.com/ytbro8326-sudo/primesrc_single_flaresolver/refs/heads/main/custom_merged_data.json",
)
GITHUB_TOKEN = os.getenv("GITHUB_TOKEN", "")
DB_REFRESH_SECS = int(os.getenv("DB_REFRESH_SECS", "3600"))

# Dedicated Proxy Pool (host:port:user:pass)
PROXY_RAW_LIST: List[str] = [
    "45.38.107.97:6014:viqhajod:aisg6z1gsn25",
    "198.23.243.226:6361:viqhajod:aisg6z1gsn25",
    "38.154.185.97:6370:viqhajod:aisg6z1gsn25",
    "198.46.161.42:5092:viqhajod:aisg6z1gsn25",
    "64.137.10.153:5803:viqhajod:aisg6z1gsn25",
    "104.164.49.38:7693:viqhajod:aisg6z1gsn25",
    "23.26.71.145:5628:viqhajod:aisg6z1gsn25",
    "104.239.107.47:5699:viqhajod:aisg6z1gsn25",
    "23.27.208.120:5830:viqhajod:aisg6z1gsn25",
    "23.229.19.94:8689:viqhajod:aisg6z1gsn25",
]


# Optional alternative proxies via env vars:
#   WARP_PROXY=socks5h://127.0.0.1:40000   (Cloudflare WARP / wireproxy local SOCKS5)
#   EXTRA_PROXIES=socks5h://host:port,http://user:pass@host:port
WARP_PROXY = os.getenv("WARP_PROXY", "").strip()
EXTRA_PROXIES = os.getenv("EXTRA_PROXIES", "").strip()


def _parse_proxy(raw: str) -> Optional[Tuple[str, str]]:
    s = raw.strip()
    if not s:
        return None
    # Full URL format: http://, https://, socks5://, socks5h://
    if "://" in s:
        parsed = urlparse(s)
        label = f"{parsed.scheme}://{parsed.hostname}:{parsed.port}" if parsed.port else f"{parsed.scheme}://{parsed.hostname}"
        return s, label
    parts = s.split(":")
    if len(parts) < 2:
        return None
    host, port = parts[0], parts[1]
    if len(parts) >= 4:
        user = parts[2]
        pw = ":".join(parts[3:])
        return f"http://{user}:{pw}@{host}:{port}", f"{host}:{port}"
    return f"http://{host}:{port}", f"{host}:{port}"


_all_raw_proxies: List[str] = list(PROXY_RAW_LIST)
if WARP_PROXY:
    _all_raw_proxies.append(WARP_PROXY)
if EXTRA_PROXIES:
    _all_raw_proxies.extend(p.strip() for p in EXTRA_PROXIES.split(",") if p.strip())

PARSED_PROXIES: List[Tuple[str, str]] = [
    p for p in (_parse_proxy(r) for r in _all_raw_proxies) if p is not None
]


def _candidate_proxy_indices(primary_limit: int = 4) -> List[int]:
    """Shuffles primary proxies first, then appends WARP / EXTRA_PROXIES as alternatives."""
    primary_count = min(len(PROXY_RAW_LIST), len(PARSED_PROXIES))
    primary = list(range(primary_count))
    random.shuffle(primary)
    alternatives = list(range(primary_count, len(PARSED_PROXIES)))
    return primary[:primary_limit] + alternatives


# Verified proxy indices that pass pornhoarder.gd without Cloudflare 403
PH_CLEAN_PROXY_INDICES: List[int] = [5, 6, 7]


def _ph_proxy_candidates() -> List[Optional[int]]:
    """Direct first, then verified PornHoarder-clean proxies, then remaining proxies."""
    clean = [i for i in PH_CLEAN_PROXY_INDICES if i < len(PARSED_PROXIES)]
    random.shuffle(clean)
    rest = [i for i in range(len(PARSED_PROXIES)) if i not in clean]
    random.shuffle(rest)
    return [None] + clean + rest

_db: list = []
_db_lock = threading.Lock()
_db_fetched_at: float = 0.0

CORS_HEADERS = {
    "Access-Control-Allow-Origin": "*",
    "Access-Control-Allow-Methods": "GET, HEAD, OPTIONS",
    "Access-Control-Allow-Headers": "*",
    "Access-Control-Expose-Headers": "Content-Length, Content-Range, Accept-Ranges, Content-Type",
}


@app.after_request
def add_cors(resp: Response) -> Response:
    for k, v in CORS_HEADERS.items():
        resp.headers.setdefault(k, v)
    return resp


# ---------------------------------------------------------------------------
# Session & Detection Helpers
# ---------------------------------------------------------------------------

def _build_session(engine: str = "cloudscraper", proxy_index: Optional[int] = None):
    if engine == "cloudscraper" and cloudscraper is not None:
        s = cloudscraper.create_scraper(
            browser={"browser": "chrome", "platform": "windows", "mobile": False}
        )
    else:
        s = requests.Session()
    s.trust_env = False
    s.headers.update(BROWSER_HEADERS)
    if proxy_index is not None and 0 <= proxy_index < len(PARSED_PROXIES):
        purl = PARSED_PROXIES[proxy_index][0]
        s.proxies = {"http": purl, "https": purl}
    return s


def detect_provider(url_or_id: str, explicit: str = "") -> str:
    hint = (explicit or "").strip().lower()
    if hint in ("dood", "doodstream", "playmogo"):
        return "dood"
    if hint in ("byse", "bysejikuar"):
        return "byse"
    if hint == "vidara":
        return "vidara"
    if hint in ("lulu", "lulustream", "lplaygo"):
        return "lulustream"
    if hint == "streamruby":
        return "streamruby"
    if hint == "voe":
        return "voe"
    if hint == "mixdrop":
        return "mixdrop"
    if hint in ("streamtape", "advtpe"):
        return "streamtape"
    if hint == "vidmoly":
        return "vidmoly"
    if hint == "savefiles":
        return "savefiles"
    if hint in ("vids_st", "vidsst", "vids.st"):
        return "vids_st"
    if hint == "streamplay":
        return "streamplay"
    if hint in ("streamwish", "wish", "vibuxer", "hglink"):
        return "streamwish"
    if hint in ("pornhoarder", "ph"):
        return "pornhoarder"
    if hint == "direct":
        return "direct"

    raw = (url_or_id or "").strip()
    lower = raw.lower()
    if VIDARA_RE.search(raw) or "vidara.so" in lower:
        return "vidara"
    if LULU_RE.search(raw) or any(h in lower for h in ("lulustream.com", "lplaygo.com", "luluvdo.com", "lulu.st")):
        return "lulustream"
    if any(h in lower for h in ("streamruby.com", "rubystm.com", "rubyvidhub.com", "stmruby.com")):
        return "streamruby"
    if any(h in lower for h in ("voe.sx", "voe-unblock", "loritrainingstate.com")):
        return "voe"
    if any(h in lower for h in ("mixdrop.", "mxdrop.", "mdy48tn97.com")):
        return "mixdrop"
    if any(h in lower for h in ("advtpe.com", "streamtape.", "shavetape.", "tapepops.", "adblocktape.")):
        return "streamtape"
    if any(h in lower for h in ("vidmoly.biz", "vidmoly.to", "vidmoly.net", "vidmoly.me")):
        return "vidmoly"
    if "savefiles.com" in lower:
        return "savefiles"
    if "vids.st" in lower:
        return "vids_st"
    if any(h in lower for h in ("streamplay.to", "straemplay.org")):
        return "streamplay"
    if any(h in lower for h in ("streamwish.", "vibuxer.com", "hglink.to", "dhcplay.com", "strwish.com", "awish.pro", "dwish.pro", "hlswish.com", "embedwish.com", "sfastwish.com", "flaswish.com", "cdnwish.com", "wishembed.pro")):
        return "streamwish"
    if any(h in lower for h in ("pornhoarder.tv", "pornhoarder.st", "pornhoarder.gd", "pornhoarder.net")):
        return "pornhoarder"
    if any(alias in lower for alias in BYSE_ALIASES):
        return "byse"
    if any(h in lower for h in DOOD_HOST_HINTS):
        return "dood"
    if DIRECT_MEDIA_RE.match(raw):
        return "direct"
    return "auto"


def extract_video_id(s: str) -> str:
    s = s.strip()
    m = re.search(r"/(?:e|v|d|embed|videos)/([A-Za-z0-9_-]+)", s)
    if m:
        return m.group(1)
    if re.match(r"^[A-Za-z0-9_-]+$", s):
        return s
    return s.rstrip("/").split("/")[-1].split("?")[0]


def _external_base_url() -> str:
    proto = (request.headers.get("X-Forwarded-Proto") or "").split(",")[0].strip()
    base = request.host_url.rstrip("/")
    if proto == "https" and base.startswith("http://"):
        base = "https://" + base[7:]
    return base


def build_proxy_url(target_url: str, referer: str = "", proxy_index: Optional[int] = None) -> str:
    base = _external_base_url()
    qs = f"url={quote(target_url, safe='')}"
    if referer:
        qs += f"&ref={quote(referer, safe='')}"
    if proxy_index is not None and 0 <= proxy_index < len(PARSED_PROXIES):
        qs += f"&px={proxy_index}"
    return f"{base}/proxy?{qs}"


def wants_html() -> bool:
    fmt = (request.args.get("format") or "").lower()
    if fmt == "json":
        return False
    if fmt == "html":
        return True
    return "text/html" in (request.headers.get("Accept") or "")


# ---------------------------------------------------------------------------
# Bysejikuar Extractor (AES-GCM)
# ---------------------------------------------------------------------------

def _b64url_decode(s: str) -> bytes:
    s = s.replace("-", "+").replace("_", "/")
    pad = len(s) % 4
    if pad != 0:
        s += "=" * (4 - pad)
    return base64.b64decode(s)


def _get_key_indices(version: str, length: int) -> list[int]:
    try:
        n = int(str(version).strip())
        if 1 <= n <= 20:
            a = n
            b = 31 - n
            if 1 <= a <= length and 1 <= b <= length:
                return [a, b]
    except Exception:
        pass
    return []


def _decrypt_byse_playback(playback: dict) -> dict:
    version = playback.get("version", "")
    key_parts = playback.get("key_parts", [])
    iv_b64 = playback.get("iv", "")
    payload_b64 = playback.get("payload", "")

    indices = _get_key_indices(version, len(key_parts))
    selected = [key_parts[i - 1] for i in indices] if indices else key_parts

    key_bytes = b"".join(_b64url_decode(p) for p in selected)
    iv_bytes = _b64url_decode(iv_b64)
    payload_bytes = _b64url_decode(payload_b64)

    decrypted = AESGCM(key_bytes).decrypt(iv_bytes, payload_bytes, None)
    return json.loads(decrypted.decode("utf-8"))


def normalize_byse_url(url: str) -> str:
    try:
        parsed = urlparse(url)
        host = parsed.netloc.lower().lstrip("www.")
        if host in BYSE_ALIASES and host != BYSE_CANONICAL:
            return urlunparse(parsed._replace(netloc=BYSE_CANONICAL))
    except Exception:
        pass
    return url


def extract_byse(url_or_id: str, retries: int = 2) -> dict:
    url_or_id = normalize_byse_url(url_or_id)
    vid = extract_video_id(url_or_id)
    api_url = f"https://{BYSE_CANONICAL}/api/videos/{vid}"
    player_url = f"https://{BYSE_CANONICAL}/e/{vid}"
    last_err = None

    # Try primary proxies, then WARP / EXTRA_PROXIES alternatives, then direct fallback
    candidates: List[Optional[int]] = _candidate_proxy_indices(primary_limit=3) + [None]

    for px_idx in candidates:
        for engine in ("cloudscraper", "requests"):
            if engine == "cloudscraper" and cloudscraper is None:
                continue
            session = _build_session(engine, proxy_index=px_idx)
            try:
                resp = session.get(
                    api_url,
                    headers={
                        "User-Agent": UA,
                        "Referer": player_url,
                        "Origin": f"https://{BYSE_CANONICAL}",
                        "Accept": "application/json, text/plain, */*",
                    },
                    timeout=(8, 15),
                )
                resp.raise_for_status()
                data = resp.json()
                sources_data = _decrypt_byse_playback(data.get("playback", {}))
                sources = sources_data.get("sources", [])
                master_m3u8 = sources[0]["url"] if sources else None
                if not master_m3u8:
                    raise RuntimeError("No stream sources found in decrypted Byse payload")

                return {
                    "status": "success",
                    "provider": "byse",
                    "type": "hls",
                    "container": "application/vnd.apple.mpegurl",
                    "video_id": vid,
                    "title": data.get("title") or vid,
                    "duration_seconds": data.get("duration_seconds"),
                    "poster_url": data.get("poster_url") or sources_data.get("poster_url"),
                    "player_page": player_url,
                    "raw_stream_url": master_m3u8,
                    "proxy_index": px_idx,
                    "proxy_used": PARSED_PROXIES[px_idx][1] if px_idx is not None else "direct",
                    "sources": sources,
                    "tracks": sources_data.get("tracks", []),
                    "required_headers": {
                        "User-Agent": UA,
                        "Referer": player_url,
                    },
                }
            except Exception as err:
                last_err = err
                tag = PARSED_PROXIES[px_idx][1] if px_idx is not None else "direct"
                logger.warning(f"Byse ({engine} via {tag}) failed for {vid}: {err}")
    raise RuntimeError(f"Byse extraction failed for {vid}: {last_err}")


# ---------------------------------------------------------------------------
# DoodStream / Playmogo Extractor
# ---------------------------------------------------------------------------

def _make_dood_play(token: str) -> str:
    rnd = "".join(random.choices(string.ascii_letters + string.digits, k=10))
    return f"{rnd}?token={token}&expiry={int(time.time() * 1000)}"


def _ordered_dood_mirrors(url_or_id: str) -> List[str]:
    ordered: List[str] = []
    parsed = urlparse(url_or_id.strip())
    if parsed.netloc:
        ordered.append(parsed.netloc.lower())
    for m in DOOD_MIRRORS:
        if m.lower() not in ordered:
            ordered.append(m)
    return ordered


def _try_dood_mirror(session, mirror: str, vid: str) -> Optional[Tuple[str, str]]:
    url = f"https://{mirror}/e/{vid}"
    try:
        r = session.get(url, timeout=(6, 12), allow_redirects=True)
        html_text = r.text
        if r.status_code == 200 and "/pass_md5/" in html_text:
            return str(r.url), html_text
    except Exception:
        return None
    return None


def extract_dood(url_or_id: str) -> dict:
    vid = extract_video_id(url_or_id)
    mirrors = _ordered_dood_mirrors(url_or_id)

    session = None
    player_url = None
    html_text = None
    used_px: Optional[int] = None

    # 1. Try primary proxy pool, then WARP / EXTRA_PROXIES alternatives
    for px_idx in _candidate_proxy_indices(primary_limit=4):
        for engine in ("cloudscraper", "requests"):
            if engine == "cloudscraper" and cloudscraper is None:
                continue
            s = _build_session(engine, proxy_index=px_idx)
            for m in mirrors[:5]:
                hit = _try_dood_mirror(s, m, vid)
                if hit:
                    session = s
                    player_url, html_text = hit
                    used_px = px_idx
                    break
            if session:
                break
        if session:
            break

    # 2. Direct fallback (no proxy)
    if not session:
        for engine in ("cloudscraper", "requests"):
            if engine == "cloudscraper" and cloudscraper is None:
                continue
            s = _build_session(engine, proxy_index=None)
            for m in mirrors:
                hit = _try_dood_mirror(s, m, vid)
                if hit:
                    session = s
                    player_url, html_text = hit
                    used_px = None
                    break
            if session:
                break

    if not session or not player_url or not html_text:
        raise RuntimeError(f"All Dood mirrors and proxies failed for video_id={vid!r}")

    parsed = urlparse(player_url)
    base = f"{parsed.scheme}://{parsed.netloc}"

    m = re.search(r"\$\.get\(['\"](/pass_md5/[^'\"]+)['\"]", html_text)
    if not m:
        raise RuntimeError("pass_md5 endpoint not present in Dood player HTML")
    pass_md5_path = m.group(1)
    token = pass_md5_path.rstrip("/").rsplit("/", 1)[-1]

    r2 = session.get(
        base + pass_md5_path,
        headers={
            "Referer": player_url,
            "X-Requested-With": "XMLHttpRequest",
            "Accept": "*/*",
        },
        timeout=(6, 12),
    )
    r2.raise_for_status()
    body = r2.text.strip()
    if body == "RELOAD" or not body.startswith("http"):
        raise RuntimeError(f"pass_md5 returned non-URL body: {body!r}")

    title_m = re.search(r"<title[^>]*>([^<]+)</title>", html_text, re.IGNORECASE)
    title = title_m.group(1).strip() if title_m else vid
    direct_url = body + _make_dood_play(token)

    return {
        "status": "success",
        "provider": "dood",
        "type": "mp4",
        "container": "video/mp4",
        "video_id": vid,
        "title": title,
        "mirror": base,
        "player_page": player_url,
        "pass_md5": base + pass_md5_path,
        "token": token,
        "raw_stream_url": direct_url,
        "proxy_index": used_px,
        "proxy_used": PARSED_PROXIES[used_px][1] if used_px is not None else "direct",
        "required_headers": {
            "User-Agent": UA,
            "Referer": player_url,
        },
    }


# ---------------------------------------------------------------------------
# Vidara, LuluStream / LPlayGo & Direct Media Extractors (Direct-First -> Proxy Fallback)
# ---------------------------------------------------------------------------

def _unpack_packer(html_text: str) -> str:
    """Dean Edwards p,a,c,k,e,d unpacker for LuluStream / LPlayGo JWPlayer config."""
    m = re.search(
        r"return\s+p\}\('([\s\S]*?)',\s*(\d+),\s*(\d+),\s*'([\s\S]*?)'\.split\('\|'\)",
        html_text,
    )
    if not m:
        return ""
    p = m.group(1)
    a = int(m.group(2))
    c = int(m.group(3))
    k = m.group(4).split("|")
    chars = "0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ"

    def encode_base(num: int) -> str:
        if num == 0:
            return "0"
        res = ""
        while num > 0:
            res = chars[num % a] + res
            num //= a
        return res

    while c > 0:
        c -= 1
        if c < len(k) and k[c]:
            token = encode_base(c)
            p = re.sub(rf"\b{re.escape(token)}\b", lambda _, rep=k[c]: rep, p)
    return p


def extract_vidara(url_or_code: str) -> dict:
    """Extract Vidara stream (POST /api/stream). Tries direct first, then proxy fallback."""
    vm = VIDARA_RE.search(url_or_code)
    code = vm.group(1) if vm else extract_video_id(url_or_code)
    api_url = f"{VIDARA_ORIGIN}/api/stream"
    player_url = f"{VIDARA_ORIGIN}/e/{code}"
    last_err = None

    # Direct first (no proxy), then verified clean proxies + remaining pool
    candidates: List[Optional[int]] = _ph_proxy_candidates()

    for px_idx in candidates:
        for engine in ("requests", "cloudscraper"):
            if engine == "cloudscraper" and cloudscraper is None:
                continue
            session = _build_session(engine, proxy_index=px_idx)
            try:
                resp = session.post(
                    api_url,
                    headers={
                        "User-Agent": UA,
                        "Content-Type": "application/json",
                        "Origin": VIDARA_ORIGIN,
                        "Referer": player_url,
                    },
                    json={"filecode": code, "device": "desktop", "codecs": []},
                    timeout=(8, 15),
                )
                resp.raise_for_status()
                info = resp.json()
                streaming_url = info.get("streaming_url")
                if not streaming_url:
                    raise RuntimeError("vidara /api/stream returned no streaming_url")

                return {
                    "status": "success",
                    "provider": "vidara",
                    "type": "hls",
                    "container": "application/vnd.apple.mpegurl",
                    "video_id": code,
                    "title": info.get("title") or code,
                    "poster_url": info.get("thumbnail"),
                    "subtitles": info.get("subtitles") or [],
                    "player_page": f"{VIDARA_ORIGIN}/v/{code}",
                    "raw_stream_url": streaming_url,
                    "proxy_index": px_idx,
                    "proxy_used": PARSED_PROXIES[px_idx][1] if px_idx is not None else "direct",
                    "required_headers": {
                        "User-Agent": UA,
                        "Referer": f"{VIDARA_ORIGIN}/",
                    },
                }
            except Exception as err:
                last_err = err
                tag = PARSED_PROXIES[px_idx][1] if px_idx is not None else "direct"
                logger.warning(f"Vidara ({engine} via {tag}) failed for {code}: {err}")

    raise RuntimeError(f"Vidara extraction failed for {code}: {last_err}")


def extract_lulu(url_or_code: str) -> dict:
    """Extract LuluStream / LPlayGo HLS stream. Tries direct first, then proxy fallback."""
    lm = LULU_RE.search(url_or_code)
    code = lm.group(1) if lm else extract_video_id(url_or_code)
    fetch_url = (
        url_or_code.strip()
        if LULU_RE.search(url_or_code) and url_or_code.strip().startswith("http")
        else f"{LULU_ORIGIN}/e/{code}"
    )
    last_err = None

    # Direct first (no proxy), then verified clean proxies + remaining pool
    candidates: List[Optional[int]] = _ph_proxy_candidates()

    for px_idx in candidates:
        for engine in ("requests", "cloudscraper"):
            if engine == "cloudscraper" and cloudscraper is None:
                continue
            session = _build_session(engine, proxy_index=px_idx)
            try:
                resp = session.get(
                    fetch_url,
                    headers={"User-Agent": UA, "Referer": f"{LULU_ORIGIN}/"},
                    timeout=(8, 15),
                    allow_redirects=True,
                )
                resp.raise_for_status()
                final_url = str(resp.url or fetch_url)
                html_text = resp.text

                unpacked = _unpack_packer(html_text)
                search_area = unpacked or html_text
                m3u8_m = re.search(r"https?://[^\"'\s<>\\]+\.m3u8[^\"'\s<>\\]*", search_area, re.IGNORECASE)
                if not m3u8_m:
                    raise RuntimeError("No master.m3u8 found in lulustream/lplaygo embed")

                img_m = re.search(r"image\s*:\s*['\"](https?://[^'\"]+)['\"]", search_area, re.IGNORECASE)
                title_m = re.search(r"<title[^>]*>([\s\S]*?)</title>", html_text, re.IGNORECASE)
                title = None
                if title_m:
                    title = re.sub(r"\s*[-|].*$", "", title_m.group(1)).strip()
                    title = re.sub(r"^Watch\s+", "", title, flags=re.IGNORECASE).strip() or None

                parsed_final = urlparse(final_url)
                origin_ref = f"{parsed_final.scheme}://{parsed_final.netloc}/"

                return {
                    "status": "success",
                    "provider": "lulustream",
                    "type": "hls",
                    "container": "application/vnd.apple.mpegurl",
                    "video_id": code,
                    "title": title or code,
                    "poster_url": img_m.group(1) if img_m else None,
                    "subtitles": [],
                    "player_page": final_url,
                    "raw_stream_url": m3u8_m.group(0),
                    "proxy_index": px_idx,
                    "proxy_used": PARSED_PROXIES[px_idx][1] if px_idx is not None else "direct",
                    "required_headers": {
                        "User-Agent": UA,
                        "Referer": origin_ref,
                    },
                }
            except Exception as err:
                last_err = err
                tag = PARSED_PROXIES[px_idx][1] if px_idx is not None else "direct"
                logger.warning(f"LuluStream ({engine} via {tag}) failed for {code}: {err}")

    raise RuntimeError(f"LuluStream extraction failed for {code}: {last_err}")


def extract_direct_media(url: str) -> dict:
    clean_url = url.strip()
    is_hls = ".m3u8" in clean_url.lower()
    return {
        "status": "success",
        "provider": "direct",
        "type": "hls" if is_hls else "mp4",
        "container": "application/vnd.apple.mpegurl" if is_hls else "video/mp4",
        "video_id": "",
        "title": "Direct Stream",
        "poster_url": None,
        "subtitles": [],
        "player_page": clean_url,
        "raw_stream_url": clean_url,
        "proxy_index": None,
        "proxy_used": "direct",
        "required_headers": {"User-Agent": UA},
    }


# ---------------------------------------------------------------------------
# Additional Host Extractors (Direct-First -> Proxy Fallback)
#   StreamRuby, VOE, MixDrop, Streamtape/Advtpe, Vidmoly, SaveFiles, Vids.st, StreamPlay
# ---------------------------------------------------------------------------

def _direct_then_proxy_candidates(primary_limit: int = 3) -> List[Optional[int]]:
    return [None] + _candidate_proxy_indices(primary_limit=primary_limit)


def _decode_voe_payload(encoded: str) -> dict:
    rot = []
    for ch in encoded:
        o = ord(ch)
        if 65 <= o <= 90:
            rot.append(chr((o - 65 + 13) % 26 + 65))
        elif 97 <= o <= 122:
            rot.append(chr((o - 97 + 13) % 26 + 97))
        else:
            rot.append(ch)
    s1 = "".join(rot)
    for tok in ("@$", "^^", "~@", "%?", "*~", "!!", "#&"):
        s1 = s1.replace(tok, "")
    s3 = base64.b64decode(s1 + "=" * (-len(s1) % 4)).decode("utf-8", errors="replace")
    s4 = "".join(chr(ord(c) - 3) for c in s3)
    s5 = s4[::-1]
    s6 = base64.b64decode(s5 + "=" * (-len(s5) % 4)).decode("utf-8")
    return json.loads(s6)


def extract_voe(url_or_id: str) -> dict:
    target = url_or_id.strip()
    if not target.startswith("http"):
        target = f"https://voe.sx/e/{extract_video_id(target)}"
    vid = extract_video_id(target)
    last_err = None

    for px_idx in _ph_proxy_candidates():
        for engine in ("cloudscraper", "requests"):
            if engine == "cloudscraper" and cloudscraper is None:
                continue
            session = _build_session(engine, proxy_index=px_idx)
            try:
                r1 = session.get(target, timeout=(8, 15), allow_redirects=True)
                r1.raise_for_status()
                html_text = r1.text
                final_url = str(r1.url)

                loc = re.search(r"window\.location\.href\s*=\s*['\"](https?://[^'\"]+)['\"]", html_text)
                if loc:
                    r2 = session.get(loc.group(1), headers={"Referer": final_url}, timeout=(8, 15), allow_redirects=True)
                    r2.raise_for_status()
                    html_text = r2.text
                    final_url = str(r2.url)

                m = re.search(
                    r'<script[^>]*type=["\']application/json["\'][^>]*>\s*\[\s*"([^"]+)"\s*\]\s*</script>',
                    html_text,
                    re.IGNORECASE,
                )
                if not m:
                    raise RuntimeError("VOE encoded JSON script not found")

                voe_data = _decode_voe_payload(m.group(1))
                stream_url = voe_data.get("source") or voe_data.get("direct_access_url")
                if not stream_url:
                    raise RuntimeError("VOE payload missing source URL")

                parsed = urlparse(final_url)
                origin_ref = f"{parsed.scheme}://{parsed.netloc}/"
                is_hls = ".m3u8" in stream_url.lower()

                return {
                    "status": "success",
                    "provider": "voe",
                    "type": "hls" if is_hls else "mp4",
                    "container": "application/vnd.apple.mpegurl" if is_hls else "video/mp4",
                    "video_id": vid,
                    "title": voe_data.get("title") or vid,
                    "poster_url": voe_data.get("thumbnail"),
                    "player_page": final_url,
                    "raw_stream_url": stream_url,
                    "proxy_index": px_idx,
                    "proxy_used": PARSED_PROXIES[px_idx][1] if px_idx is not None else "direct",
                    "required_headers": {"User-Agent": UA, "Referer": origin_ref},
                }
            except Exception as err:
                last_err = err
    raise RuntimeError(f"VOE extraction failed for {vid}: {last_err}")


def extract_mixdrop(url_or_id: str) -> dict:
    target = url_or_id.strip()
    if not target.startswith("http"):
        target = f"https://mixdrop.ag/e/{extract_video_id(target)}"
    vid = extract_video_id(target)
    last_err = None

    for px_idx in _ph_proxy_candidates():
        for engine in ("cloudscraper", "requests"):
            if engine == "cloudscraper" and cloudscraper is None:
                continue
            session = _build_session(engine, proxy_index=px_idx)
            try:
                r = session.get(target, timeout=(8, 15), allow_redirects=True)
                r.raise_for_status()
                final_url = str(r.url)
                unpacked = _unpack_packer(r.text) or r.text

                m = re.search(r'MDCore\.wurl\s*=\s*["\']([^"\']+)["\']', unpacked)
                if not m:
                    m = re.search(r'(?:https?:)?//[^"\'\s<>\\]+\.mp4[^"\'\s<>\\]*', unpacked, re.IGNORECASE)
                if not m:
                    raise RuntimeError("MixDrop MP4 URL not found")

                stream_url = m.group(1) if m.lastindex else m.group(0)
                if stream_url.startswith("//"):
                    stream_url = "https:" + stream_url

                parsed = urlparse(final_url)
                origin_ref = f"{parsed.scheme}://{parsed.netloc}/"

                return {
                    "status": "success",
                    "provider": "mixdrop",
                    "type": "mp4",
                    "container": "video/mp4",
                    "video_id": vid,
                    "title": vid,
                    "player_page": final_url,
                    "raw_stream_url": stream_url,
                    "proxy_index": px_idx,
                    "proxy_used": PARSED_PROXIES[px_idx][1] if px_idx is not None else "direct",
                    "required_headers": {"User-Agent": UA, "Referer": origin_ref},
                }
            except Exception as err:
                last_err = err
    raise RuntimeError(f"MixDrop extraction failed for {vid}: {last_err}")


def _eval_streamtape_robotlink(html_text: str) -> Optional[str]:
    m = re.search(
        r"document\.getElementById\(['\"]robotlink['\"]\)\.innerHTML\s*=\s*['\"]([^'\"]+)['\"]\s*\+\s*(?:''\s*\+\s*)?\(['\"]([^'\"]+)['\"]\)((?:\.substring\(\d+\))+)",
        html_text,
    )
    if not m:
        return None
    prefix, part, subs = m.group(1), m.group(2), m.group(3)
    for n in re.findall(r"\.substring\((\d+)\)", subs):
        part = part[int(n):]
    url = prefix + part
    if url.startswith("//"):
        url = "https:" + url
    elif url.startswith("/"):
        url = "https:/" + url
    if "stream=1" not in url:
        url += "&stream=1"
    return url


def extract_streamtape(url_or_id: str) -> dict:
    target = url_or_id.strip()
    if not target.startswith("http"):
        target = f"https://advtpe.com/e/{extract_video_id(target)}/"
    vid = extract_video_id(target)
    last_err = None

    for px_idx in _ph_proxy_candidates():
        for engine in ("cloudscraper", "requests"):
            if engine == "cloudscraper" and cloudscraper is None:
                continue
            session = _build_session(engine, proxy_index=px_idx)
            try:
                r = session.get(target, timeout=(8, 15), allow_redirects=True)
                r.raise_for_status()
                final_url = str(r.url)
                stream_url = _eval_streamtape_robotlink(r.text)
                if not stream_url:
                    raise RuntimeError("Streamtape/Advtpe robotlink not found")

                title_m = re.search(r"<meta[^>]*name=['\"]og:title['\"][^>]*content=['\"]([^'\"]+)['\"]", r.text, re.IGNORECASE)
                title = title_m.group(1).strip() if title_m else vid

                return {
                    "status": "success",
                    "provider": "streamtape",
                    "type": "mp4",
                    "container": "video/mp4",
                    "video_id": vid,
                    "title": title,
                    "player_page": final_url,
                    "raw_stream_url": stream_url,
                    "proxy_index": px_idx,
                    "proxy_used": PARSED_PROXIES[px_idx][1] if px_idx is not None else "direct",
                    "required_headers": {"User-Agent": UA, "Referer": final_url},
                }
            except Exception as err:
                last_err = err
    raise RuntimeError(f"Streamtape/Advtpe extraction failed for {vid}: {last_err}")


def _extract_jwplayer_m3u8(provider: str, url: str) -> dict:
    """Shared direct-first extractor for StreamRuby, Vidmoly, and StreamPlay."""
    vid = extract_video_id(url)
    last_err = None

    for px_idx in _ph_proxy_candidates():
        for engine in ("cloudscraper", "requests"):
            if engine == "cloudscraper" and cloudscraper is None:
                continue
            session = _build_session(engine, proxy_index=px_idx)
            try:
                r = session.get(url, timeout=(8, 15), allow_redirects=True)
                r.raise_for_status()
                final_url = str(r.url)
                html_text = r.text
                if len(html_text.strip()) < 64 and "not found" in html_text.lower():
                    raise RuntimeError(f"{provider}: file not found")

                unpacked = _unpack_packer(html_text)
                m3u8 = None
                for area in (html_text, unpacked):
                    if not area:
                        continue
                    m = re.search(r"https?://[^\"'\s<>\\]+\.m3u8[^\"'\s<>\\]*", area, re.IGNORECASE)
                    if m:
                        m3u8 = m.group(0)
                        break
                if not m3u8:
                    raise RuntimeError(f"No master.m3u8 found in {provider} page")

                title_m = re.search(r"<title[^>]*>([\s\S]*?)</title>", html_text, re.IGNORECASE)
                title = title_m.group(1).strip() if title_m and title_m.group(1).strip() else vid
                parsed = urlparse(final_url)
                origin_ref = f"{parsed.scheme}://{parsed.netloc}/"

                return {
                    "status": "success",
                    "provider": provider,
                    "type": "hls",
                    "container": "application/vnd.apple.mpegurl",
                    "video_id": vid,
                    "title": title,
                    "player_page": final_url,
                    "raw_stream_url": m3u8,
                    "proxy_index": px_idx,
                    "proxy_used": PARSED_PROXIES[px_idx][1] if px_idx is not None else "direct",
                    "required_headers": {"User-Agent": UA, "Referer": origin_ref},
                }
            except Exception as err:
                last_err = err
    raise RuntimeError(f"{provider} extraction failed for {vid}: {last_err}")


def extract_savefiles(url_or_id: str) -> dict:
    target = url_or_id.strip()
    vid = extract_video_id(target)
    player_url = target if target.startswith("http") else f"https://savefiles.com/e/{vid}"
    last_err = None

    for px_idx in _ph_proxy_candidates():
        for engine in ("cloudscraper", "requests"):
            if engine == "cloudscraper" and cloudscraper is None:
                continue
            session = _build_session(engine, proxy_index=px_idx)
            try:
                r = session.post(
                    "https://savefiles.com/dl",
                    data={"op": "embed", "file_code": vid, "auto": "1", "referer": ""},
                    headers={"Referer": player_url, "Origin": "https://savefiles.com"},
                    timeout=(8, 15),
                )
                r.raise_for_status()
                unpacked = _unpack_packer(r.text)
                m3u8 = None
                for area in (r.text, unpacked):
                    if not area:
                        continue
                    m = re.search(r"https?://[^\"'\s<>\\]+\.m3u8[^\"'\s<>\\]*", area, re.IGNORECASE)
                    if m:
                        m3u8 = m.group(0)
                        break
                if not m3u8:
                    raise RuntimeError("No master.m3u8 found in SaveFiles /dl response")

                return {
                    "status": "success",
                    "provider": "savefiles",
                    "type": "hls",
                    "container": "application/vnd.apple.mpegurl",
                    "video_id": vid,
                    "title": vid,
                    "player_page": player_url,
                    "raw_stream_url": m3u8,
                    "proxy_index": px_idx,
                    "proxy_used": PARSED_PROXIES[px_idx][1] if px_idx is not None else "direct",
                    "required_headers": {"User-Agent": UA, "Referer": "https://savefiles.com/"},
                }
            except Exception as err:
                last_err = err
    raise RuntimeError(f"SaveFiles extraction failed for {vid}: {last_err}")


def extract_vids_st(url_or_id: str) -> dict:
    target = url_or_id.strip()
    vid = extract_video_id(target)
    player_url = target if target.startswith("http") else f"https://vids.st/e/{vid}"
    last_err = None

    for px_idx in _ph_proxy_candidates():
        for engine in ("cloudscraper", "requests"):
            if engine == "cloudscraper" and cloudscraper is None:
                continue
            session = _build_session(engine, proxy_index=px_idx)
            try:
                r = session.get(player_url, timeout=(8, 15), allow_redirects=True)
                r.raise_for_status()
                html_text = r.text
                final_url = str(r.url)

                url_m = re.search(r'const\s+url\s*=\s*"([^"]+)"', html_text)
                if not url_m:
                    raise RuntimeError("vids.st const url not found")
                stream_url = url_m.group(1).replace("\\/", "/")

                poster_m = re.search(r'const\s+poster\s*=\s*"([^"]+)"', html_text)
                poster = poster_m.group(1).replace("\\/", "/") if poster_m else None
                title_m = re.search(r"<title[^>]*>([\s\S]*?)</title>", html_text, re.IGNORECASE)
                title = title_m.group(1).strip() if title_m else vid
                is_hls = ".m3u8" in stream_url.lower()

                return {
                    "status": "success",
                    "provider": "vids_st",
                    "type": "hls" if is_hls else "mp4",
                    "container": "application/vnd.apple.mpegurl" if is_hls else "video/mp4",
                    "video_id": vid,
                    "title": title,
                    "poster_url": poster,
                    "player_page": final_url,
                    "raw_stream_url": stream_url,
                    "proxy_index": px_idx,
                    "proxy_used": PARSED_PROXIES[px_idx][1] if px_idx is not None else "direct",
                    "required_headers": {"User-Agent": UA, "Referer": "https://vids.st/"},
                }
            except Exception as err:
                last_err = err
    raise RuntimeError(f"vids.st extraction failed for {vid}: {last_err}")


STREAMWISH_MIRRORS: List[str] = [
    "vibuxer.com",
    "dhcplay.com",
    "strwish.com",
    "awish.pro",
    "dwish.pro",
    "hlswish.com",
    "embedwish.com",
    "sfastwish.com",
    "flaswish.com",
    "cdnwish.com",
    "streamwish.to",
    "streamwish.com",
]


def extract_streamwish(url_or_id: str) -> dict:
    """Extract StreamWish HLS stream across active mirrors (direct-first -> proxy fallback)."""
    vid = extract_video_id(url_or_id)
    last_err = None

    for px_idx in _ph_proxy_candidates():
        for engine in ("cloudscraper", "requests"):
            if engine == "cloudscraper" and cloudscraper is None:
                continue
            session = _build_session(engine, proxy_index=px_idx)
            for mirror in STREAMWISH_MIRRORS:
                target = f"https://{mirror}/e/{vid}"
                try:
                    r = session.get(target, timeout=(6, 12), allow_redirects=True)
                    if r.status_code != 200 or len(r.text) < 1500:
                        continue
                    final_url = str(r.url)
                    unpacked = _unpack_packer(r.text)
                    m3u8 = None
                    for area in (unpacked, r.text):
                        if not area:
                            continue
                        # Match full URL or relative HLS path (e.g. "/stream/.../master.m3u8")
                        m = re.search(r"https?://[^\"'\s<>\\]+\.m3u8[^\"'\s<>\\]*", area, re.IGNORECASE)
                        if m:
                            m3u8 = m.group(0)
                            break
                        m_rel = re.search(r"['\"](/[^\"'\s<>\\]+\.m3u8[^\"'\s<>\\]*)['\"]", area, re.IGNORECASE)
                        if m_rel:
                            m3u8 = urljoin(final_url, m_rel.group(1))
                            break
                    if not m3u8:
                        continue

                    parsed = urlparse(final_url)
                    origin_ref = f"{parsed.scheme}://{parsed.netloc}/"
                    title_m = re.search(r"<title[^>]*>([\s\S]*?)</title>", r.text, re.IGNORECASE)
                    title = title_m.group(1).strip() if title_m and title_m.group(1).strip() else vid

                    return {
                        "status": "success",
                        "provider": "streamwish",
                        "type": "hls",
                        "container": "application/vnd.apple.mpegurl",
                        "video_id": vid,
                        "title": title,
                        "mirror": origin_ref.rstrip("/"),
                        "player_page": final_url,
                        "raw_stream_url": m3u8,
                        "proxy_index": px_idx,
                        "proxy_used": PARSED_PROXIES[px_idx][1] if px_idx is not None else "direct",
                        "required_headers": {"User-Agent": UA, "Referer": origin_ref},
                    }
                except Exception as err:
                    last_err = err
    raise RuntimeError(f"StreamWish extraction failed for {vid}: {last_err}")


PH_IFRAME_RE = re.compile(r'<iframe[^>]+src=["\'](https?://[^"\']+)["\']', re.IGNORECASE)
PH_PLAYER_RE = re.compile(
    r'(?:<iframe[^>]+src=["\']|"embedUrl"\s*:\s*")(https?://[^"\']+player\.php\?[^"\']+)',
    re.IGNORECASE,
)


def _ph_extract_embed_fast(session, player_url: str, referer: str = "https://pornhoarder.gd/") -> str:
    parsed = urlparse(player_url)
    origin = f"{parsed.scheme}://{parsed.netloc}"
    with session.post(
        player_url,
        data={"play": ""},
        headers={"Referer": referer, "Origin": origin},
        timeout=(8, 15),
        stream=True,
        allow_redirects=True,
    ) as resp:
        resp.raise_for_status()
        buf = ""
        for chunk in resp.iter_content(chunk_size=16384, decode_unicode=True):
            if not chunk:
                continue
            buf += chunk
            m = PH_IFRAME_RE.search(buf)
            if m and "player.php" not in m.group(1):
                return m.group(1)
            if len(buf) > 65536:
                buf = buf[-4096:]
    raise RuntimeError("Final embed iframe not found in player.php response")


def extract_pornhoarder(url: str) -> dict:
    """Resolves PornHoarder video page or player.php -> inner host embed -> unified stream."""
    clean = url.strip()
    parsed = urlparse(clean)
    if parsed.netloc.lower() in ("pornhoarder.tv", "www.pornhoarder.tv", "pornhoarder.st", "www.pornhoarder.st"):
        fetch_url = urlunparse(parsed._replace(netloc="pornhoarder.gd"))
    else:
        fetch_url = clean

    last_err = None
    embed_url = None
    player_url = None
    title = None
    thumbnail = None

    for px_idx in _ph_proxy_candidates():
        for engine in ("cloudscraper", "requests"):
            if engine == "cloudscraper" and cloudscraper is None:
                continue
            session = _build_session(engine, proxy_index=px_idx)
            try:
                if "player.php" in fetch_url:
                    player_url = fetch_url
                    embed_url = _ph_extract_embed_fast(session, player_url)
                else:
                    r = session.get(fetch_url, timeout=(8, 15), allow_redirects=True)
                    r.raise_for_status()
                    html_text = r.text
                    m = PH_PLAYER_RE.search(html_text)
                    if not m:
                        raise RuntimeError("player.php embed URL not found on PornHoarder page")
                    player_url = m.group(1).replace("\\/", "/")
                    title_m = re.search(
                        r'<meta[^>]+property=["\']og:title["\'][^>]+content=["\']([^"\']+)["\']',
                        html_text,
                        re.IGNORECASE,
                    )
                    title = title_m.group(1).strip() if title_m else None
                    thumb_m = re.search(
                        r'<meta[^>]+property=["\']og:image["\'][^>]+content=["\']([^"\']+)["\']',
                        html_text,
                        re.IGNORECASE,
                    )
                    thumbnail = thumb_m.group(1).strip() if thumb_m else None
                    embed_url = _ph_extract_embed_fast(session, player_url, referer=str(r.url))
                break
            except Exception as err:
                last_err = err
        if embed_url:
            break

    if not embed_url:
        hint = (
            " (pornhoarder.gd blocks cloud/datacenter IPs with 403; "
            "pass the pornhoarder.net/player.php?video=... URL directly or set a residential WARP_PROXY/EXTRA_PROXIES)"
            if "403" in str(last_err)
            else ""
        )
        raise RuntimeError(f"PornHoarder resolution failed: {last_err}{hint}")

    # Chain directly into the inner host extractor (Playmogo/Dood, LPlayGo/Lulu, etc.)
    result = extract_unified(embed_url)
    result["source_page"] = clean
    result["player_php"] = player_url
    result["resolved_embed"] = embed_url
    if title and (not result.get("title") or result["title"] == result.get("video_id")):
        result["title"] = title
    if thumbnail and not result.get("poster_url"):
        result["poster_url"] = thumbnail
    return result


def extract_unified(url_or_id: str, explicit_provider: str = "") -> dict:
    provider = detect_provider(url_or_id, explicit_provider)
    if provider == "pornhoarder":
        return extract_pornhoarder(url_or_id)
    if provider == "vidara":
        return extract_vidara(url_or_id)
    if provider == "lulustream":
        return extract_lulu(url_or_id)
    if provider == "streamwish":
        return extract_streamwish(url_or_id)
    if provider == "streamruby":
        return _extract_jwplayer_m3u8("streamruby", url_or_id)
    if provider == "vidmoly":
        return _extract_jwplayer_m3u8("vidmoly", url_or_id)
    if provider == "streamplay":
        return _extract_jwplayer_m3u8("streamplay", url_or_id)
    if provider == "voe":
        return extract_voe(url_or_id)
    if provider == "mixdrop":
        return extract_mixdrop(url_or_id)
    if provider == "streamtape":
        return extract_streamtape(url_or_id)
    if provider == "savefiles":
        return extract_savefiles(url_or_id)
    if provider == "vids_st":
        return extract_vids_st(url_or_id)
    if provider == "direct":
        return extract_direct_media(url_or_id)
    if provider == "byse":
        return extract_byse(url_or_id)
    if provider == "dood":
        return extract_dood(url_or_id)

    byse_err = None
    try:
        return extract_byse(url_or_id, retries=1)
    except Exception as e:
        byse_err = e

    try:
        return extract_dood(url_or_id)
    except Exception as dood_err:
        raise RuntimeError(f"Auto-extraction failed | Byse: {byse_err} | Dood: {dood_err}")


# ---------------------------------------------------------------------------
# Database Lookup (Local JSON or Remote DB_URL)
# ---------------------------------------------------------------------------

def _load_db() -> list:
    if os.path.exists(LOCAL_DB_FILE):
        try:
            with open(LOCAL_DB_FILE, "r", encoding="utf-8") as f:
                data = json.load(f)
                if isinstance(data, list):
                    logger.info(f"Loaded local DB ({len(data)} entries) from {LOCAL_DB_FILE}")
                    return data
        except Exception as e:
            logger.warning(f"Local DB load failed: {e}")

    try:
        headers = {"User-Agent": UA}
        if GITHUB_TOKEN:
            headers["Authorization"] = f"Bearer {GITHUB_TOKEN}"
        r = _build_session("requests").get(DB_URL, headers=headers, timeout=20)
        r.raise_for_status()
        data = r.json()
        if isinstance(data, list):
            logger.info(f"Loaded remote DB ({len(data)} entries)")
            return data
    except Exception as e:
        logger.warning(f"Remote DB fetch failed: {e}")
    return []


def get_db() -> list:
    global _db, _db_fetched_at
    now = time.time()
    with _db_lock:
        if not _db or (now - _db_fetched_at) > DB_REFRESH_SECS:
            _db = _load_db()
            _db_fetched_at = now
        return _db


def find_in_db(query_id: str) -> Optional[dict]:
    q = query_id.strip().lower()
    for entry in get_db():
        if not isinstance(entry, dict):
            continue
        combo = str(entry.get("tmdb/imdb") or "").strip().lower()
        if not combo:
            continue
        if combo == q:
            return entry
        parts = [p.strip() for p in combo.split("/")]
        if q in parts:
            return entry
    return None


def supported_hosts_from_entry(entry: dict) -> List[Tuple[str, str]]:
    priority = {
        "vidara": 0,
        "lulustream": 1,
        "streamruby": 2,
        "streamwish": 3,
        "vidmoly": 4,
        "voe": 5,
        "savefiles": 6,
        "mixdrop": 7,
        "streamtape": 8,
        "vids_st": 9,
        "streamplay": 10,
        "byse": 11,
        "dood": 12,
    }
    hosts: List[Tuple[str, str]] = []
    for v in entry.values():
        if isinstance(v, str) and v.startswith("http"):
            prov = detect_provider(v)
            if prov in priority:
                hosts.append((prov, v))
    hosts.sort(key=lambda item: priority.get(item[0], 99))
    return hosts


# ---------------------------------------------------------------------------
# M3U8 Rewriter & Ad-Free HTML Player
# ---------------------------------------------------------------------------

def rewrite_m3u8(
    content: str, base_url: str, referer: str = "", proxy_index: Optional[int] = None
) -> str:
    lines: List[str] = []
    for raw_line in content.splitlines():
        line = raw_line.strip()
        if not line:
            continue
        if line.startswith("#"):
            def repl(m):
                full_uri = urljoin(base_url, m.group(1))
                return f'URI="{build_proxy_url(full_uri, referer, proxy_index)}"'
            lines.append(re.sub(r'URI="([^"]+)"', repl, line))
        else:
            full_url = urljoin(base_url, line)
            lines.append(build_proxy_url(full_url, referer, proxy_index))
    return "\n".join(lines)


def render_player_html(result: dict, proxied_stream_url: str) -> str:
    title = html_lib.escape(str(result.get("title") or result.get("video_id") or "Stream"))
    provider = html_lib.escape(str(result.get("provider") or "stream").upper())
    is_hls = result.get("type") == "hls"
    poster = html_lib.escape(str(result.get("poster_url") or ""))
    hls_script = '<script src="https://cdn.jsdelivr.net/npm/hls.js@latest"></script>' if is_hls else ""
    poster_attr = f'poster="{poster}"' if poster else ""

    return f"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="UTF-8">
<meta name="viewport" content="width=device-width,initial-scale=1,maximum-scale=1,user-scalable=no">
<title>{title}</title>
{hls_script}
<style>
  * {{ margin: 0; padding: 0; box-sizing: border-box; }}
  html, body {{ width: 100%; height: 100%; background: #000; overflow: hidden; font-family: system-ui, -apple-system, sans-serif; }}
  .wrap {{ position: relative; width: 100%; height: 100%; display: flex; align-items: center; justify-content: center; background: #000; }}
  video {{ width: 100%; height: 100%; object-fit: contain; background: #000; }}
  .badge {{
    position: absolute; top: 14px; left: 14px; z-index: 20;
    background: rgba(15, 23, 42, 0.8); color: #86efac;
    border: 1px solid rgba(134, 239, 172, 0.3); border-radius: 999px;
    padding: 5px 12px; font-size: 12px; font-weight: 600;
    pointer-events: none; transition: opacity 0.4s;
  }}
  #unmuteBtn {{
    display: none; position: absolute; top: 16px; right: 16px; z-index: 30;
    background: rgba(17, 24, 39, 0.9); color: #fff;
    border: 1px solid rgba(255,255,255,0.22); border-radius: 999px;
    padding: 9px 16px; font-size: 13px; font-weight: 600; cursor: pointer;
  }}
  #err {{
    display: none; position: fixed; inset: 0; z-index: 50;
    background: rgba(0,0,0,0.92); color: #f87171;
    align-items: center; justify-content: center; flex-direction: column;
    gap: 10px; padding: 24px; text-align: center; font-family: monospace;
  }}
  #err small {{ color: #a1a1aa; }}
</style>
</head>
<body>
<div class="wrap">
  <div class="badge" id="badge">{provider} • Ad-Free Same-IP Stream</div>
  <video id="v" autoplay controls playsinline {poster_attr}></video>
  <button id="unmuteBtn" onclick="unmute()">Click to Unmute</button>
</div>
<div id="err">
  <div>Stream playback error — token may have expired or source is unavailable.</div>
  <small>Reload the page to extract a fresh stream.</small>
</div>
<script>
  const streamUrl = {json.dumps(proxied_stream_url)};
  const isHls = {json.dumps(is_hls)};
  const video = document.getElementById("v");
  const errBox = document.getElementById("err");
  const unmuteBtn = document.getElementById("unmuteBtn");
  const badge = document.getElementById("badge");

  setTimeout(() => {{ badge.style.opacity = "0"; }}, 3500);
  function showError() {{ errBox.style.display = "flex"; }}
  function unmute() {{ video.muted = false; unmuteBtn.style.display = "none"; }}

  function tryAutoPlay() {{
    const p = video.play();
    if (p !== undefined) {{
      p.then(() => {{
        if (video.muted) unmuteBtn.style.display = "block";
      }}).catch(() => {{
        video.muted = true;
        video.play().then(() => {{ unmuteBtn.style.display = "block"; }}).catch(() => {{}});
      }});
    }}
  }}

  if (isHls && window.Hls && Hls.isSupported()) {{
    const hls = new Hls({{ enableWorker: true, lowLatencyMode: false, backBufferLength: 90 }});
    hls.loadSource(streamUrl);
    hls.attachMedia(video);
    hls.on(Hls.Events.MANIFEST_PARSED, tryAutoPlay);
    hls.on(Hls.Events.ERROR, (_, data) => {{
      if (data.fatal) {{
        if (data.type === Hls.ErrorTypes.NETWORK_ERROR) hls.startLoad();
        else if (data.type === Hls.ErrorTypes.MEDIA_ERROR) hls.recoverMediaError();
        else {{ hls.destroy(); showError(); }}
      }}
    }});
  }} else {{
    video.src = streamUrl;
    video.addEventListener("loadedmetadata", tryAutoPlay);
    video.onerror = showError;
  }}
</script>
</body>
</html>"""


def attach_proxy_urls(result: dict) -> dict:
    referer = result.get("required_headers", {}).get("Referer") or result.get("player_page") or ""
    px_idx = result.get("proxy_index")
    proxied = build_proxy_url(result["raw_stream_url"], referer, px_idx)
    base = _external_base_url()
    play_url = (
        f"{base}/play?url={quote(result.get('player_page') or result['video_id'], safe='')}"
        f"&provider={result['provider']}"
    )
    return {
        **result,
        "stream_url": proxied,
        "play_url": play_url,
    }


UI_HTML = """<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="UTF-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>Unified Stream Player & Site Embed</title>
<script src="https://cdn.jsdelivr.net/npm/hls.js@latest"></script>
<style>
  * { box-sizing: border-box; margin: 0; padding: 0; }
  html, body {
    width: 100%; height: 100%; height: 100dvh; overflow: hidden;
    background: #0f0f11; color: #f4f4f5;
    font-family: system-ui, -apple-system, Segoe UI, Roboto, sans-serif;
  }
  body { display: flex; flex-direction: column; }
  header {
    display: flex; flex-wrap: wrap; align-items: center; gap: 8px;
    padding: 10px 14px; background: #16161a;
    border-bottom: 1px solid rgba(255,255,255,0.08);
    z-index: 20; flex-shrink: 0;
  }
  .brand {
    font-weight: 900; font-size: 14px; letter-spacing: 0.3px;
    color: #111; background: #ffa300; padding: 6px 11px; border-radius: 6px;
    white-space: nowrap; cursor: pointer;
  }
  #urlForm { display: flex; flex: 1; min-width: 220px; gap: 8px; }
  #urlInput {
    flex: 1; background: #232329; color: #fff;
    border: 1px solid rgba(255,255,255,0.12); border-radius: 6px;
    padding: 8px 12px; font-size: 13px; outline: none;
  }
  #urlInput:focus { border-color: #ffa300; }
  .btn {
    background: #232329; color: #e4e4e7;
    border: 1px solid rgba(255,255,255,0.12); border-radius: 6px;
    padding: 8px 12px; font-size: 12px; font-weight: 600;
    cursor: pointer; white-space: nowrap; transition: background 0.15s, border-color 0.15s;
  }
  .btn:hover { background: #32323a; color: #fff; }
  .btn.primary { background: #ffa300; border-color: #ffa300; color: #111; font-weight: 700; }
  .btn.primary:hover { background: #ffb52e; }
  .btn.active { background: #ffa300; border-color: #ffa300; color: #111; font-weight: 700; }
  #metaBar {
    display: none; align-items: center; justify-content: space-between; gap: 10px;
    padding: 7px 14px; background: #121215; font-size: 12px; color: #a1a1aa;
    border-bottom: 1px solid rgba(255,255,255,0.08); flex-shrink: 0;
  }
  #metaTitle { color: #f4f4f5; font-weight: 600; overflow: hidden; text-overflow: ellipsis; white-space: nowrap; }
  #metaBadge {
    background: rgba(255, 163, 0, 0.16); color: #ffa300;
    border: 1px solid rgba(255, 163, 0, 0.35); padding: 3px 9px; border-radius: 999px;
    font-size: 11px; font-weight: 700; white-space: nowrap;
  }
  main { position: relative; flex: 1; width: 100%; height: 100%; background: #000; overflow: hidden; }
  #videoWrap, #iframeWrap, #browseWrap {
    position: absolute; inset: 0; width: 100%; height: 100%; display: none;
  }
  #videoWrap.active, #iframeWrap.active { display: flex; align-items: center; justify-content: center; }
  #browseWrap.active { display: flex; flex-direction: column; background: #0f0f11; }
  .browse-bar {
    display: flex; flex-wrap: wrap; align-items: center; gap: 8px;
    padding: 10px 14px; background: #141418;
    border-bottom: 1px solid rgba(255,255,255,0.07); flex-shrink: 0;
  }
  #browseSearch {
    flex: 1; min-width: 180px; background: #232329; color: #fff;
    border: 1px solid rgba(255,255,255,0.12); border-radius: 6px;
    padding: 8px 12px; font-size: 13px; outline: none;
  }
  #browseSearch:focus { border-color: #ffa300; }
  #browseSort {
    background: #232329; color: #e4e4e7; border: 1px solid rgba(255,255,255,0.12);
    border-radius: 6px; padding: 7px 10px; font-size: 12px; outline: none; cursor: pointer;
  }
  #browseGrid {
    flex: 1; overflow-y: auto; padding: 14px;
    display: grid; grid-template-columns: repeat(auto-fill, minmax(245px, 1fr));
    gap: 14px; align-content: start;
  }
  .card {
    background: transparent; border: none;
    border-radius: 10px; overflow: hidden; cursor: pointer;
    transition: transform 0.15s;
    display: flex; flex-direction: column;
  }
  .card:hover { transform: translateY(-2px); }
  .thumb-box {
    position: relative; width: 100%; padding-bottom: 60%;
    border-radius: 10px; overflow: hidden; background: #1f1f1f;
  }
  .thumb-box img {
    position: absolute; left: 0; top: 0; width: 100%; height: 100%;
    object-fit: cover; object-position: center; display: block;
    transition: opacity 0.2s ease;
  }
  .thumb-box img.secondary { opacity: 0; z-index: 2; }
  .card:hover .thumb-box img.secondary { opacity: 1; }
  .card-body { padding: 8px 2px 4px; display: flex; flex-direction: column; gap: 5px; }
  .card-title {
    font-size: 13px; font-weight: 600; color: #f4f4f5; line-height: 1.35;
    display: -webkit-box; -webkit-line-clamp: 2; -webkit-box-orient: vertical; overflow: hidden;
  }
  .card:hover .card-title { color: #ffa300; }
  .card-meta {
    display: flex; flex-wrap: wrap; align-items: center; gap: 8px;
    font-size: 11px; color: #9ca3af;
  }
  .card-host { color: #d4d4d8; font-weight: 600; }
  .browse-pager {
    display: flex; align-items: center; justify-content: center; gap: 10px;
    padding: 9px; background: #141418; border-top: 1px solid rgba(255,255,255,0.07); flex-shrink: 0;
  }
  video { width: 100%; height: 100%; object-fit: contain; background: #000; }
  iframe { width: 100%; height: 100%; border: 0; background: #000; }
  #statusBox {
    position: absolute; top: 50%; left: 50%; transform: translate(-50%, -50%);
    background: rgba(24, 24, 27, 0.92); color: #e4e4e7;
    border: 1px solid rgba(255,255,255,0.12); border-radius: 10px;
    padding: 14px 20px; font-size: 13px; text-align: center; max-width: 90%; z-index: 15;
  }
  #qualitySel {
    position: absolute; top: 12px; right: 12px; z-index: 16; display: none;
    background: rgba(0,0,0,0.8); color: #fff; border: 1px solid rgba(255,255,255,0.25);
    border-radius: 6px; padding: 5px 8px; font-size: 12px; cursor: pointer;
  }
  @media (max-width: 768px) {
    header { padding: 8px 10px; gap: 6px; }
    .brand { font-size: 12px; padding: 5px 8px; }
    #urlForm { order: 10; flex-basis: 100%; min-width: 100%; }
    #urlInput { font-size: 16px; padding: 8px 10px; }
    .btn { padding: 7px 10px; font-size: 11px; min-height: 34px; }
    #metaBar { padding: 6px 10px; font-size: 11px; flex-wrap: wrap; }
  }
</style>
</head>
<body>
<header>
  <span class="brand">STREAM HUB</span>
  <form id="urlForm">
    <input id="urlInput" type="text" placeholder="Paste PornHoarder, Dood, Byse, Vidara, Lulu, VOE, StreamWish, MixDrop, Vidmoly URL..." autocomplete="off" spellcheck="false">
    <button type="submit" class="btn primary">Extract &amp; Play</button>
  </form>
  <button type="button" class="btn active" id="modeSite">Browse Site</button>
  <button type="button" class="btn" id="modePlayer">Ad-Free Player</button>
  <button type="button" class="btn" id="modeEmbed">Raw Embed</button>
  <a href="/movies" class="btn" style="background:#e50914;border-color:#e50914;color:#fff;text-decoration:none;">&#127916; Movies / TV / Anime</a>
</header>

<div id="metaBar">
  <span id="metaTitle">Ready</span>
  <span id="metaBadge">IDLE</span>
</div>

<main>
  <div id="videoWrap">
    <video id="video" controls playsinline preload="auto"></video>
    <select id="qualitySel" title="Quality"></select>
  </div>
  <div id="browseWrap" class="active">
    <iframe id="browseFrame" src="/site/trending-videos/" allowfullscreen></iframe>
  </div>
  <div id="iframeWrap">
    <iframe id="siteFrame" allowfullscreen allow="autoplay; fullscreen; picture-in-picture"></iframe>
  </div>
  <div id="statusBox" style="display:none;"></div>
</main>

<script>
  const DEFAULT_SITE = "https://pornhoarder.gd/";
  const urlInput = document.getElementById("urlInput");
  const videoWrap = document.getElementById("videoWrap");
  const browseWrap = document.getElementById("browseWrap");
  const browseGrid = document.getElementById("browseGrid");
  const browseSearch = document.getElementById("browseSearch");
  const pageLabel = document.getElementById("pageLabel");
  const iframeWrap = document.getElementById("iframeWrap");
  const video = document.getElementById("video");
  const siteFrame = document.getElementById("siteFrame");
  const statusBox = document.getElementById("statusBox");
  const qualitySel = document.getElementById("qualitySel");
  const metaBar = document.getElementById("metaBar");
  const metaTitle = document.getElementById("metaTitle");
  const metaBadge = document.getElementById("metaBadge");

  const btnPlayer = document.getElementById("modePlayer");
  const btnSite = document.getElementById("modeSite");
  const btnEmbed = document.getElementById("modeEmbed");

  let hls = null;
  let lastExtracted = null;
  let browseMode = "trending";
  let browseQuery = "";
  let browsePage = 1;
  let browseLoaded = false;

  function setStatus(msg) {
    statusBox.innerHTML = msg || "";
    statusBox.style.display = msg ? "block" : "none";
  }

  function setActiveMode(mode) {
    [btnPlayer, btnSite, btnEmbed].forEach(b => b.classList.remove("active"));
    [videoWrap, browseWrap, iframeWrap].forEach(w => w.classList.remove("active"));
    if (mode === "player") {
      btnPlayer.classList.add("active");
      videoWrap.classList.add("active");
    } else if (mode === "site") {
      btnSite.classList.add("active");
      browseWrap.classList.add("active");
      video.pause();
    } else {
      btnEmbed.classList.add("active");
      iframeWrap.classList.add("active");
      video.pause();
    }
  }

  async function loadBrowse(mode, q, page) {
    browseMode = mode || "trending";
    browseQuery = q || "";
    browsePage = Math.max(1, page || 1);
    const sortVal = document.getElementById("browseSort").value || "0";
    pageLabel.textContent = "Page " + browsePage;
    browseGrid.innerHTML = '<div style="grid-column:1/-1;text-align:center;color:#a1a1aa;padding:30px;">Loading ad-free video list...</div>';

    try {
      const qs = new URLSearchParams({ mode: browseMode, q: browseQuery, sort: sortVal, page: String(browsePage) });
      const res = await fetch("/api/browse?" + qs.toString());
      const data = await res.json();
      if (!res.ok || data.status !== "success") {
        browseGrid.innerHTML = '<div style="grid-column:1/-1;text-align:center;color:#f87171;padding:30px;">' + (data.error || "Failed to load videos") + '</div>';
        return;
      }
      browseLoaded = true;
      browseGrid.innerHTML = "";
      if (!data.items || !data.items.length) {
        browseGrid.innerHTML = '<div style="grid-column:1/-1;text-align:center;color:#a1a1aa;padding:30px;">No videos found.</div>';
        return;
      }
      data.items.forEach(item => {
        const card = document.createElement("div");
        card.className = "card";
        card.innerHTML =
          '<div class="thumb-box" style="background:' + (item.bg_color || '#1f1f1f') + '">' +
            '<img class="primary" loading="lazy" referrerpolicy="no-referrer" src="' + (item.thumbnail || "") + '" alt="">' +
            '<img class="secondary" loading="lazy" referrerpolicy="no-referrer" src="' + (item.thumbnail2 || item.thumbnail || "") + '" alt="">' +
          '</div>' +
          '<div class="card-body">' +
            '<div class="card-title"></div>' +
            '<div class="card-meta">' +
              '<span class="card-host"></span>' +
              '<span class="card-age"></span>' +
              '<span class="card-size"></span>' +
            '</div>' +
          '</div>';
        card.querySelector(".card-title").textContent = item.title || "Untitled";
        card.querySelector(".card-host").textContent = item.host || "";
        card.querySelector(".card-age").textContent = item.age || "";
        card.querySelector(".card-size").textContent = item.size || "";
        card.addEventListener("click", (e) => {
          e.preventDefault();
          e.stopPropagation();
          extractAndPlay(item.url);
        });
        browseGrid.appendChild(card);
      });
    } catch (err) {
      browseGrid.innerHTML = '<div style="grid-column:1/-1;text-align:center;color:#f87171;padding:30px;">Error: ' + err.message + '</div>';
    }
  }

  function destroyHls() {
    if (hls) { hls.destroy(); hls = null; }
    qualitySel.style.display = "none";
    qualitySel.innerHTML = "";
  }

  async function extractAndPlay(rawUrl) {
    const target = (rawUrl || "").trim();
    if (!target) return;
    urlInput.value = target;
    setActiveMode("player");
    destroyHls();
    setStatus("Extracting ad-free stream...");

    try {
      const res = await fetch("/extract?url=" + encodeURIComponent(target));
      const data = await res.json();
      if (!res.ok || data.status === "error") {
        setStatus("Error: " + (data.error || "Extraction failed"));
        return;
      }

      lastExtracted = data;
      metaBar.style.display = "flex";
      metaTitle.textContent = data.title || data.video_id || target;
      metaBadge.textContent = (data.provider || "stream").toUpperCase() + " • " + (data.type || "").toUpperCase() + " • " + (data.proxy_used || "direct");

      if (data.poster_url) video.poster = data.poster_url;
      const streamUrl = data.stream_url;

      if (data.type === "hls" && window.Hls && Hls.isSupported()) {
        hls = new Hls({ enableWorker: true, maxBufferLength: 30, backBufferLength: 90 });
        hls.loadSource(streamUrl);
        hls.attachMedia(video);
        hls.on(Hls.Events.MANIFEST_PARSED, (_, ev) => {
          setStatus("");
          if (ev.levels && ev.levels.length > 1) {
            qualitySel.innerHTML = '<option value="-1">Auto</option>';
            ev.levels.forEach((lv, i) => {
              const opt = document.createElement("option");
              opt.value = String(i);
              opt.textContent = lv.height ? lv.height + "p" : "Level " + i;
              qualitySel.appendChild(opt);
            });
            qualitySel.style.display = "block";
            qualitySel.onchange = () => { hls.currentLevel = Number(qualitySel.value); };
          }
          video.play().catch(() => {});
        });
        hls.on(Hls.Events.ERROR, (_, errData) => {
          if (errData.fatal) {
            if (errData.type === Hls.ErrorTypes.NETWORK_ERROR) hls.startLoad();
            else if (errData.type === Hls.ErrorTypes.MEDIA_ERROR) hls.recoverMediaError();
            else { hls.destroy(); setStatus("Playback error — try Raw Embed mode or reload."); }
          }
        });
      } else {
        video.src = streamUrl;
        video.onloadedmetadata = () => { setStatus(""); video.play().catch(() => {}); };
        video.onerror = () => setStatus("Playback error — try Raw Embed mode or reload.");
      }
    } catch (err) {
      setStatus("Request failed: " + err.message);
    }
  }

  document.getElementById("urlForm").addEventListener("submit", (e) => {
    e.preventDefault();
    extractAndPlay(urlInput.value);
  });

  btnPlayer.addEventListener("click", () => {
    setActiveMode("player");
    if (lastExtracted) setStatus("");
  });

  btnSite.addEventListener("click", () => {
    setActiveMode("site");
    setStatus("");
  });

  window.addEventListener("message", (e) => {
    if (e.data && e.data.type === "PLAY_VIDEO" && e.data.url) {
      extractAndPlay(e.data.url);
    }
  });

  btnEmbed.addEventListener("click", () => {
    const embedTarget =
      (lastExtracted && (lastExtracted.resolved_embed || lastExtracted.player_page)) ||
      urlInput.value.trim() ||
      DEFAULT_SITE;
    setActiveMode("embed");
    setStatus("");
    siteFrame.src = embedTarget;
  });

  const initial = new URLSearchParams(location.search).get("url");
  if (initial) {
    extractAndPlay(initial);
  }
</script>
</body>
</html>"""


# ---------------------------------------------------------------------------
# Routes
# ---------------------------------------------------------------------------

def _parse_ph_articles(html_text: str) -> List[dict]:
    items: List[dict] = []
    seen = set()
    for block in re.findall(r"<article>([\s\S]*?)</article>", html_text, re.IGNORECASE):
        href_m = re.search(r'href=["\'](/pornvideo/[^"\']+)["\']', block, re.IGNORECASE)
        if not href_m:
            continue
        rel = href_m.group(1)
        full_url = f"https://pornhoarder.gd{rel}"
        if full_url in seen:
            continue
        seen.add(full_url)

        title_m = re.search(r"<h1[^>]*>([\s\S]*?)</h1>", block, re.IGNORECASE)
        title = (
            html_lib.unescape(re.sub(r"<[^>]+>", "", title_m.group(1)).strip())
            if title_m
            else rel.split("/")[2].replace("-", " ").title()
        )

        thumbs = re.findall(r'data-src=["\'](https?://[^"\']+)["\']', block, re.IGNORECASE)
        thumb1 = thumbs[0] if len(thumbs) > 0 else ""
        thumb2 = thumbs[1] if len(thumbs) > 1 else thumb1

        bg_m = re.search(r"background-color:\s*(#[0-9a-fA-F]{3,6})", block)
        bg_color = bg_m.group(1) if bg_m else "#1f1f1f"

        meta_parts = [
            html_lib.unescape(re.sub(r"\s+", " ", re.sub(r"<[^>]+>", "", m)).strip())
            for m in re.findall(r'<div class="item">([\s\S]*?)</div>', block, re.IGNORECASE)
        ]
        meta_parts = [p for p in meta_parts if p]

        host = meta_parts[0] if len(meta_parts) > 0 else ""
        age = meta_parts[1] if len(meta_parts) > 1 else ""
        size = meta_parts[2] if len(meta_parts) > 2 else ""

        items.append({
            "title": title,
            "url": full_url,
            "thumbnail": thumb1,
            "thumbnail2": thumb2,
            "bg_color": bg_color,
            "host": host,
            "age": age,
            "size": size,
            "meta": " • ".join(meta_parts),
        })
    return items


AD_SCRIPT_RE = re.compile(
    r"<script[^>]+src=[\"'][^\"']*(?:tsyndicate|officeklafter|sufae|bingebang|exoclick|juicyads|popads|adserver|doubleclick|googlesyndication|astronaut|earmuff)[^\"']*[\"'][^>]*>\s*</script>",
    re.IGNORECASE,
)
AD_IFRAME_RE = re.compile(
    r"<iframe[^>]+src=[\"'][^\"']*(?:bingebang|tsyndicate|exoclick|juicyads|adserver)[^\"']*[\"'][^>]*>[\s\S]*?</iframe>",
    re.IGNORECASE,
)

SITE_INJECT_SCRIPT = """<script>
(function(){
  // Block all popups/popunders
  window.open = function(){ return null; };

  function loadLazyImages(root){
    (root || document).querySelectorAll('[data-src]').forEach(function(el){
      var ds = el.getAttribute('data-src');
      if (!ds) return;
      if (el.tagName === 'IMG') {
        if (!el.src || el.src.indexOf('data:') === 0) el.src = ds;
      } else {
        el.style.backgroundImage = 'url("' + ds + '")';
      }
      el.classList.add('b-loaded');
    });
  }

  function rewriteLinks(root){
    (root || document).querySelectorAll('a[href]').forEach(function(a){
      var href = a.getAttribute('href') || '';
      if (!href || href.startsWith('#') || href.startsWith('javascript:') || href.startsWith('/site/')) return;
      if (href.startsWith('https://pornhoarder.gd/')) {
        href = href.slice('https://pornhoarder.gd'.length);
      }
      if (href.startsWith('/') && !href.startsWith('//')) {
        if (href.indexOf('/pornvideo/') === -1) {
          a.setAttribute('href', '/site' + href);
        }
      }
    });
    (root || document).querySelectorAll('form[action]').forEach(function(f){
      var act = f.getAttribute('action') || '';
      if (act.startsWith('/') && !act.startsWith('/site/')) {
        f.setAttribute('action', '/site' + act);
      }
    });
  }

  // Intercept any click on a video card -> send to parent Ad-Free Player
  document.addEventListener('click', function(e){
    var a = e.target && e.target.closest ? e.target.closest('a[href]') : null;
    if (!a) return;
    var href = a.getAttribute('href') || '';
    if (href.indexOf('/pornvideo/') !== -1) {
      e.preventDefault();
      e.stopPropagation();
      if (e.stopImmediatePropagation) e.stopImmediatePropagation();
      var full = href.startsWith('http') ? href : ('https://pornhoarder.gd' + (href.startsWith('/site/') ? href.slice(5) : href));
      window.parent.postMessage({ type: 'PLAY_VIDEO', url: full }, '*');
      return false;
    }
  }, true);

  // Rewrite XHR / fetch calls to ajax_search.php -> /site/ajax_search.php
  var origOpen = XMLHttpRequest.prototype.open;
  XMLHttpRequest.prototype.open = function(method, url){
    if (typeof url === 'string' && url.startsWith('/') && !url.startsWith('/site/') && !url.startsWith('//')) {
      url = '/site' + url;
    }
    return origOpen.apply(this, [method, url].concat(Array.prototype.slice.call(arguments, 2)));
  };

  function init(){
    loadLazyImages(document);
    rewriteLinks(document);
    var mo = new MutationObserver(function(muts){
      muts.forEach(function(m){
        m.addedNodes.forEach(function(n){
          if (n.nodeType === 1) { loadLazyImages(n); rewriteLinks(n); }
        });
      });
    });
    if (document.body) mo.observe(document.body, { childList: true, subtree: true });
  }

  if (document.readyState === 'loading') document.addEventListener('DOMContentLoaded', init);
  else init();
})();
</script>"""


@app.route("/site", defaults={"subpath": ""}, methods=["GET", "POST"])
@app.route("/site/<path:subpath>", methods=["GET", "POST"])
def route_site_proxy(subpath: str):
    """Proxies pornhoarder.gd with ad scripts stripped and video clicks wired to Ad-Free Player."""
    target = f"https://pornhoarder.gd/{subpath}"
    if request.query_string:
        target += "?" + request.query_string.decode("utf-8", errors="ignore")

    last_err = None
    for px_idx in _ph_proxy_candidates():
        for engine in ("cloudscraper", "requests"):
            if engine == "cloudscraper" and cloudscraper is None:
                continue
            session = _build_session(engine, proxy_index=px_idx)
            try:
                hdrs = {
                    "User-Agent": UA,
                    "Referer": "https://pornhoarder.gd/",
                    "Origin": "https://pornhoarder.gd",
                }
                if request.headers.get("X-Requested-With"):
                    hdrs["X-Requested-With"] = request.headers["X-Requested-With"]

                if request.method == "POST":
                    r = session.post(target, data=request.form or request.get_data(), headers=hdrs, timeout=(8, 15))
                else:
                    r = session.get(target, headers=hdrs, timeout=(8, 15), allow_redirects=True)
                r.raise_for_status()

                ct = r.headers.get("Content-Type", "text/html; charset=utf-8")
                if "text/html" in ct.lower() or subpath.endswith(".php"):
                    body = r.text
                    body = AD_SCRIPT_RE.sub("", body)
                    body = AD_IFRAME_RE.sub("", body)
                    if "<head" in body.lower():
                        body = re.sub(
                            r"(<head[^>]*>)",
                            r'\1<base href="https://pornhoarder.gd/">',
                            body,
                            count=1,
                            flags=re.IGNORECASE,
                        )
                    if "</body>" in body.lower():
                        body = re.sub(r"</body>", SITE_INJECT_SCRIPT + "</body>", body, count=1, flags=re.IGNORECASE)
                    elif "<article>" in body.lower():
                        # AJAX fragment (ajax_search.php) — parent MutationObserver handles it
                        pass
                    else:
                        body += SITE_INJECT_SCRIPT
                    return Response(body, status=r.status_code, content_type=ct)

                return Response(r.content, status=r.status_code, content_type=ct)
            except Exception as err:
                last_err = err

    return Response(f"Failed to load site: {last_err}", status=502)


@app.route("/api/browse")
def route_browse():
    mode = (request.args.get("mode") or "trending").strip().lower()
    q = (request.args.get("q") or "").strip()
    sort = (request.args.get("sort") or "0").strip()
    page = max(1, int(request.args.get("page") or "1"))
    last_err = None

    for px_idx in _ph_proxy_candidates():
        for engine in ("cloudscraper", "requests"):
            if engine == "cloudscraper" and cloudscraper is None:
                continue
            session = _build_session(engine, proxy_index=px_idx)
            try:
                if mode == "search" or q:
                    r = session.post(
                        "https://pornhoarder.gd/ajax_search.php",
                        data={"search": q, "page": str(page), "sort": sort},
                        headers={
                            "Referer": "https://pornhoarder.gd/search/",
                            "Origin": "https://pornhoarder.gd",
                            "X-Requested-With": "XMLHttpRequest",
                        },
                        timeout=(8, 15),
                    )
                elif mode == "random":
                    r = session.get("https://pornhoarder.gd/random-videos/", timeout=(8, 15))
                elif mode == "latest":
                    r = session.post(
                        "https://pornhoarder.gd/ajax_search.php",
                        data={"search": "", "page": str(page), "sort": sort},
                        headers={
                            "Referer": "https://pornhoarder.gd/search/",
                            "Origin": "https://pornhoarder.gd",
                            "X-Requested-With": "XMLHttpRequest",
                        },
                        timeout=(8, 15),
                    )
                else:
                    r = session.get("https://pornhoarder.gd/trending-videos/", timeout=(8, 15))

                r.raise_for_status()
                items = _parse_ph_articles(r.text)
                return jsonify({
                    "status": "success",
                    "mode": mode,
                    "query": q,
                    "sort": sort,
                    "page": page,
                    "count": len(items),
                    "items": items,
                })
            except Exception as err:
                last_err = err

    return jsonify({"status": "error", "error": f"Browse failed: {last_err}"}), 502


MOVIES_UI_HTML = """<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="UTF-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>CineBinge — Movies, TV &amp; Anime Streaming</title>
<style>
  * { box-sizing: border-box; margin: 0; padding: 0; }
  html, body {
    min-height: 100%; background: #0a0a0e; color: #f4f4f5;
    font-family: system-ui, -apple-system, Segoe UI, Roboto, sans-serif;
  }
  a { color: inherit; text-decoration: none; }
  .nav {
    position: sticky; top: 0; z-index: 40;
    display: flex; flex-wrap: wrap; align-items: center; gap: 10px;
    padding: 12px 20px; background: rgba(10, 10, 14, 0.92);
    backdrop-filter: blur(12px); border-bottom: 1px solid rgba(255,255,255,0.08);
  }
  .logo {
    font-size: 18px; font-weight: 900; letter-spacing: 0.6px; color: #e50914;
    cursor: pointer; margin-right: 6px;
  }
  .logo span { color: #fff; }
  .nav-tabs { display: flex; gap: 6px; flex-wrap: wrap; }
  .tab {
    background: transparent; color: #a1a1aa; border: 1px solid transparent;
    border-radius: 999px; padding: 7px 14px; font-size: 13px; font-weight: 600;
    cursor: pointer; transition: all 0.15s;
  }
  .tab:hover { color: #fff; background: rgba(255,255,255,0.06); }
  .tab.active { background: #e50914; color: #fff; }
  .search-wrap {
    margin-left: auto; display: flex; gap: 6px; flex: 1; max-width: 380px; min-width: 200px;
  }
  .search-wrap input {
    flex: 1; background: #18181f; color: #fff;
    border: 1px solid rgba(255,255,255,0.12); border-radius: 999px;
    padding: 8px 14px; font-size: 13px; outline: none;
  }
  .search-wrap input:focus { border-color: #e50914; }
  .btn {
    background: #1c1c24; color: #e4e4e7; border: 1px solid rgba(255,255,255,0.14);
    border-radius: 999px; padding: 7px 14px; font-size: 12px; font-weight: 600;
    cursor: pointer; white-space: nowrap;
  }
  .btn:hover { background: #2a2a36; color: #fff; }
  .btn.red { background: #e50914; border-color: #e50914; color: #fff; }
  .btn.red:hover { background: #f6121d; }

  .container { max-width: 1380px; margin: 0 auto; padding: 20px; }
  .section-head {
    display: flex; align-items: center; justify-content: space-between;
    margin-bottom: 16px; gap: 10px;
  }
  .section-head h2 { font-size: 20px; font-weight: 800; }
  .grid {
    display: grid; grid-template-columns: repeat(auto-fill, minmax(168px, 1fr));
    gap: 16px;
  }
  .mcard {
    background: #14141b; border: 1px solid rgba(255,255,255,0.06);
    border-radius: 10px; overflow: hidden; cursor: pointer;
    transition: transform 0.18s, border-color 0.18s, box-shadow 0.18s;
    display: flex; flex-direction: column;
  }
  .mcard:hover {
    transform: translateY(-4px); border-color: #e50914;
    box-shadow: 0 12px 28px rgba(0,0,0,0.55);
  }
  .poster-wrap { position: relative; width: 100%; aspect-ratio: 2/3; background: #1e1e26; overflow: hidden; }
  .poster-wrap img { width: 100%; height: 100%; object-fit: cover; display: block; }
  .rating-pill {
    position: absolute; top: 8px; right: 8px;
    background: rgba(0,0,0,0.82); color: #facc15;
    padding: 2px 7px; border-radius: 6px; font-size: 11px; font-weight: 700;
  }
  .type-pill {
    position: absolute; top: 8px; left: 8px;
    background: rgba(229, 9, 20, 0.9); color: #fff;
    padding: 2px 7px; border-radius: 6px; font-size: 10px; font-weight: 800; text-transform: uppercase;
  }
  .mcard-body { padding: 10px; display: flex; flex-direction: column; gap: 4px; }
  .mcard-title {
    font-size: 13px; font-weight: 700; color: #f4f4f5; line-height: 1.3;
    display: -webkit-box; -webkit-line-clamp: 2; -webkit-box-orient: vertical; overflow: hidden;
  }
  .mcard-sub { font-size: 11px; color: #9ca3af; }
  .pager { display: flex; justify-content: center; align-items: center; gap: 12px; margin: 26px 0 10px; }

  /* Dedicated Watch View */
  #watchView { display: none; }
  #watchView.active { display: block; }
  #catalogView.hidden { display: none; }
  .watch-top {
    display: flex; flex-wrap: wrap; align-items: center; justify-content: space-between;
    gap: 10px; margin-bottom: 14px;
  }
  .player-shell {
    position: relative; width: 100%; padding-top: 56.25%;
    background: #000; border-radius: 12px; overflow: hidden;
    border: 1px solid rgba(255,255,255,0.1); box-shadow: 0 20px 50px rgba(0,0,0,0.65);
  }
  .player-shell iframe {
    position: absolute; inset: 0; width: 100%; height: 100%; border: 0;
  }
  .watch-meta {
    display: flex; flex-wrap: wrap; gap: 20px; margin-top: 20px;
    background: #14141b; border: 1px solid rgba(255,255,255,0.07);
    border-radius: 12px; padding: 18px;
  }
  .watch-poster { width: 120px; border-radius: 8px; object-fit: cover; flex-shrink: 0; }
  .watch-info { flex: 1; min-width: 240px; display: flex; flex-direction: column; gap: 8px; }
  .watch-info h1 { font-size: 22px; font-weight: 800; }
  .watch-tags { display: flex; flex-wrap: wrap; gap: 8px; font-size: 12px; color: #a1a1aa; }
  .watch-overview { font-size: 14px; line-height: 1.55; color: #d4d4d8; }

  /* TV / Anime Season & Episode Selector */
  #tvControls {
    display: none; margin-top: 18px; background: #14141b;
    border: 1px solid rgba(255,255,255,0.07); border-radius: 12px; padding: 16px;
  }
  #tvControls.active { display: block; }
  .tv-bar { display: flex; flex-wrap: wrap; align-items: center; gap: 10px; margin-bottom: 14px; }
  .tv-bar select {
    background: #23232e; color: #fff; border: 1px solid rgba(255,255,255,0.15);
    border-radius: 8px; padding: 7px 12px; font-size: 13px; outline: none;
  }
  .ep-grid {
    display: grid; grid-template-columns: repeat(auto-fill, minmax(190px, 1fr));
    gap: 10px; max-height: 320px; overflow-y: auto;
  }
  .ep-btn {
    text-align: left; background: #1d1d26; color: #e4e4e7;
    border: 1px solid rgba(255,255,255,0.08); border-radius: 8px;
    padding: 9px 11px; cursor: pointer; font-size: 12px; transition: all 0.15s;
  }
  .ep-btn:hover { border-color: #e50914; background: #262633; }
  .ep-btn.active { background: #e50914; border-color: #e50914; color: #fff; font-weight: 700; }
  @media (max-width: 768px) {
    .nav { padding: 10px 12px; gap: 8px; }
    .logo { font-size: 16px; }
    .nav-tabs { order: 3; width: 100%; overflow-x: auto; flex-wrap: nowrap; padding-bottom: 2px; }
    .search-wrap { order: 2; max-width: 100%; width: 100%; margin-left: 0; }
    .search-wrap input { font-size: 16px; padding: 8px 12px; }
    .container { padding: 12px; }
    .section-head h2 { font-size: 17px; }
    .grid { grid-template-columns: repeat(auto-fill, minmax(126px, 1fr)); gap: 10px; }
    .mcard-body { padding: 8px; }
    .mcard-title { font-size: 12px; }
    .watch-meta { padding: 12px; gap: 12px; }
    .watch-poster { width: 88px; }
    .watch-info { min-width: 0; }
    .watch-info h1 { font-size: 18px; }
    .watch-overview { font-size: 13px; }
    .ep-grid { grid-template-columns: repeat(auto-fill, minmax(140px, 1fr)); max-height: 260px; }
    #embedUrlBadge { max-width: 100%; overflow: hidden; text-overflow: ellipsis; white-space: nowrap; }
  }
</style>
</head>
<body>
<nav class="nav">
  <div class="logo" id="logoBtn">CINE<span>BINGE</span></div>
  <div class="nav-tabs">
    <button class="tab active" data-tab="movies">Movies</button>
    <button class="tab" data-tab="tv">TV Shows</button>
    <button class="tab" data-tab="anime">Anime</button>
  </div>
  <form class="search-wrap" id="searchForm">
    <input id="searchInput" type="text" placeholder="Search movies, TV, anime, or TMDB/IMDb ID..." autocomplete="off">
    <button type="submit" class="btn red">Search</button>
  </form>
  <a href="/" class="btn">&larr; Stream Hub</a>
</nav>

<div class="container">
  <section id="catalogView">
    <div class="section-head">
      <h2 id="sectionTitle">Trending Movies</h2>
      <span id="pageInfo" style="font-size:12px;color:#a1a1aa;">Page 1</span>
    </div>
    <div class="grid" id="catalogGrid"></div>
    <div class="pager">
      <button class="btn" id="prevBtn">&larr; Previous</button>
      <button class="btn" id="nextBtn">Next &rarr;</button>
    </div>
  </section>

  <section id="watchView">
    <div class="watch-top">
      <button class="btn" id="backBtn">&larr; Back to Browse</button>
      <div style="display:flex;gap:8px;align-items:center;flex-wrap:wrap;">
        <span id="embedUrlBadge" style="font-size:11px;color:#a1a1aa;font-family:monospace;"></span>
        <button class="btn" id="copyEmbedBtn">Copy Embed URL</button>
      </div>
    </div>
    <div class="player-shell">
      <iframe
        id="bingeFrame"
        width="100%"
        height="100%"
        frameborder="0"
        allow="autoplay; fullscreen; picture-in-picture; encrypted-media"
        allowfullscreen
      ></iframe>
    </div>

    <div id="tvControls">
      <div class="tv-bar">
        <strong style="font-size:14px;">Seasons &amp; Episodes</strong>
        <select id="seasonSelect"></select>
      </div>
      <div class="ep-grid" id="epGrid"></div>
    </div>

    <div class="watch-meta">
      <img id="watchPoster" class="watch-poster" src="" alt="">
      <div class="watch-info">
        <h1 id="watchTitle"></h1>
        <div class="watch-tags" id="watchTags"></div>
        <p class="watch-overview" id="watchOverview"></p>
      </div>
    </div>

    <div style="margin-top:26px;">
      <div class="section-head"><h2>More Like This</h2></div>
      <div class="grid" id="similarGrid"></div>
    </div>
  </section>
</div>

<script>
  const TMDB_KEY = "6fad3f86b8452ee232deb7977d7dcf58";
  const TMDB_BASE = "https://api.themoviedb.org/3";
  const IMG_W342 = "https://image.tmdb.org/t/p/w342";
  const BINGE_BASE = "https://bingeapi.st";

  let currentTab = "movies";
  let currentQuery = "";
  let currentPage = 1;
  let activeEmbedUrl = "";

  const catalogView = document.getElementById("catalogView");
  const watchView = document.getElementById("watchView");
  const catalogGrid = document.getElementById("catalogGrid");
  const sectionTitle = document.getElementById("sectionTitle");
  const pageInfo = document.getElementById("pageInfo");
  const bingeFrame = document.getElementById("bingeFrame");
  const tvControls = document.getElementById("tvControls");
  const seasonSelect = document.getElementById("seasonSelect");
  const epGrid = document.getElementById("epGrid");

  async function tmdb(path, params = {}) {
    const u = new URL(TMDB_BASE + path);
    u.searchParams.set("api_key", TMDB_KEY);
    for (const [k, v] of Object.entries(params)) u.searchParams.set(k, v);
    const r = await fetch(u.toString());
    if (!r.ok) throw new Error("TMDB HTTP " + r.status);
    return r.json();
  }

  function showCatalog() {
    bingeFrame.src = "about:blank";
    watchView.classList.remove("active");
    catalogView.classList.remove("hidden");
  }

  function renderCards(targetEl, items, forcedType = null) {
    targetEl.innerHTML = "";
    items.forEach(item => {
      const mtype = forcedType || (item.media_type === "tv" || item.first_air_date ? "tv" : "movie");
      if (item.media_type === "person") return;
      const title = item.title || item.name || "Untitled";
      const date = (item.release_date || item.first_air_date || "").slice(0, 4);
      const rating = item.vote_average ? item.vote_average.toFixed(1) : "N/A";
      const poster = item.poster_path ? IMG_W342 + item.poster_path : "";
      const isAnime = (item.genre_ids || []).includes(16) && item.original_language === "ja";
      const badge = isAnime ? "ANIME" : mtype.toUpperCase();

      const card = document.createElement("div");
      card.className = "mcard";
      card.innerHTML =
        '<div class="poster-wrap">' +
          (poster ? '<img loading="lazy" src="' + poster + '" alt="">' : '') +
          '<span class="type-pill">' + badge + '</span>' +
          '<span class="rating-pill">&#9733; ' + rating + '</span>' +
        '</div>' +
        '<div class="mcard-body">' +
          '<div class="mcard-title"></div>' +
          '<div class="mcard-sub">' + (date || "—") + '</div>' +
        '</div>';
      card.querySelector(".mcard-title").textContent = title;
      card.onclick = () => openWatch(mtype, item.id);
      targetEl.appendChild(card);
    });
  }

  async function loadCatalog(tab, query = "", page = 1) {
    currentTab = tab;
    currentQuery = query;
    currentPage = Math.max(1, page);
    showCatalog();
    pageInfo.textContent = "Page " + currentPage;
    catalogGrid.innerHTML = '<div style="grid-column:1/-1;text-align:center;color:#a1a1aa;padding:40px;">Loading...</div>';

    document.querySelectorAll(".tab").forEach(b => b.classList.toggle("active", b.dataset.tab === tab && !query));

    try {
      let data;
      let forcedType = null;
      if (query) {
        // Direct TMDB numeric ID or IMDb tt... shortcut
        if (/^tt\\d+$/.test(query) || /^\\d+$/.test(query)) {
          openWatch("movie", query);
          return;
        }
        sectionTitle.textContent = 'Search: "' + query + '"';
        data = await tmdb("/search/multi", { query, page: currentPage });
      } else if (tab === "movies") {
        sectionTitle.textContent = "Trending Movies";
        forcedType = "movie";
        data = await tmdb("/trending/movie/week", { page: currentPage });
      } else if (tab === "tv") {
        sectionTitle.textContent = "Trending TV Shows";
        forcedType = "tv";
        data = await tmdb("/trending/tv/week", { page: currentPage });
      } else {
        sectionTitle.textContent = "Popular Anime";
        forcedType = "tv";
        data = await tmdb("/discover/tv", {
          with_genres: "16",
          with_original_language: "ja",
          sort_by: "popularity.desc",
          page: currentPage
        });
      }
      renderCards(catalogGrid, data.results || [], forcedType);
    } catch (err) {
      catalogGrid.innerHTML = '<div style="grid-column:1/-1;color:#f87171;padding:30px;">Error: ' + err.message + '</div>';
    }
  }

  function setBingeEmbed(mtype, id, season = 1, episode = 1) {
    const base = mtype === "tv"
      ? `${BINGE_BASE}/embed/tv/${id}/${season}/${episode}`
      : `${BINGE_BASE}/embed/movie/${id}`;
    activeEmbedUrl = `${base}?theme=dark&color=e50914&autoplay=1`;
    bingeFrame.src = activeEmbedUrl;
    document.getElementById("embedUrlBadge").textContent = base;
  }

  async function loadSeasonEpisodes(tvId, seasonNum, activeEp = 1) {
    epGrid.innerHTML = '<div style="color:#a1a1aa;font-size:12px;">Loading episodes...</div>';
    try {
      const sData = await tmdb(`/tv/${tvId}/season/${seasonNum}`);
      epGrid.innerHTML = "";
      (sData.episodes || []).forEach(ep => {
        const btn = document.createElement("button");
        btn.className = "ep-btn" + (ep.episode_number === activeEp ? " active" : "");
        btn.textContent = `E${ep.episode_number}: ${ep.name || "Episode " + ep.episode_number}`;
        btn.onclick = () => {
          document.querySelectorAll(".ep-btn").forEach(b => b.classList.remove("active"));
          btn.classList.add("active");
          setBingeEmbed("tv", tvId, seasonNum, ep.episode_number);
        };
        epGrid.appendChild(btn);
      });
    } catch (err) {
      epGrid.innerHTML = '<div style="color:#f87171;font-size:12px;">Could not load episodes.</div>';
    }
  }

  async function openWatch(mtype, id, season = 1, episode = 1) {
    catalogView.classList.add("hidden");
    watchView.classList.add("active");
    window.scrollTo({ top: 0, behavior: "smooth" });
    setBingeEmbed(mtype, id, season, episode);

    tvControls.classList.toggle("active", mtype === "tv");
    document.getElementById("watchTitle").textContent = "Loading details...";
    document.getElementById("watchOverview").textContent = "";
    document.getElementById("watchTags").textContent = "";
    document.getElementById("similarGrid").innerHTML = "";

    try {
      const details = await tmdb(`/${mtype}/${id}`, { append_to_response: "similar" });
      document.getElementById("watchTitle").textContent = details.title || details.name || String(id);
      document.getElementById("watchOverview").textContent = details.overview || "No description available.";
      document.getElementById("watchPoster").src = details.poster_path ? IMG_W342 + details.poster_path : "";
      const genres = (details.genres || []).map(g => g.name).join(" • ");
      const yr = (details.release_date || details.first_air_date || "").slice(0, 4);
      const rating = details.vote_average ? "★ " + details.vote_average.toFixed(1) : "";
      document.getElementById("watchTags").textContent = [yr, rating, genres].filter(Boolean).join("  |  ");

      if (mtype === "tv") {
        const seasons = (details.seasons || []).filter(s => s.season_number >= 1);
        seasonSelect.innerHTML = "";
        seasons.forEach(s => {
          const opt = document.createElement("option");
          opt.value = String(s.season_number);
          opt.textContent = `Season ${s.season_number} (${s.episode_count || "?"} eps)`;
          if (s.season_number === season) opt.selected = true;
          seasonSelect.appendChild(opt);
        });
        seasonSelect.onchange = () => {
          const sn = Number(seasonSelect.value);
          setBingeEmbed("tv", id, sn, 1);
          loadSeasonEpisodes(id, sn, 1);
        };
        loadSeasonEpisodes(id, season, episode);
      }

      renderCards(document.getElementById("similarGrid"), (details.similar?.results || []).slice(0, 12), mtype);
    } catch {
      document.getElementById("watchTitle").textContent = `${mtype.toUpperCase()} #${id}`;
    }
  }

  document.querySelectorAll(".tab").forEach(btn => {
    btn.onclick = () => {
      document.getElementById("searchInput").value = "";
      loadCatalog(btn.dataset.tab, "", 1);
    };
  });
  document.getElementById("logoBtn").onclick = () => {
    document.getElementById("searchInput").value = "";
    loadCatalog("movies", "", 1);
  };
  document.getElementById("searchForm").onsubmit = (e) => {
    e.preventDefault();
    loadCatalog(currentTab, document.getElementById("searchInput").value.trim(), 1);
  };
  document.getElementById("prevBtn").onclick = () => {
    if (currentPage > 1) loadCatalog(currentTab, currentQuery, currentPage - 1);
  };
  document.getElementById("nextBtn").onclick = () => {
    loadCatalog(currentTab, currentQuery, currentPage + 1);
  };
  document.getElementById("backBtn").onclick = showCatalog;
  document.getElementById("copyEmbedBtn").onclick = () => {
    if (activeEmbedUrl) navigator.clipboard?.writeText(activeEmbedUrl);
  };

  // Support direct deep links: /movies?movie=69775 or /movies?tv=1396&s=1&e=1
  const sp = new URLSearchParams(location.search);
  if (sp.get("movie")) openWatch("movie", sp.get("movie"));
  else if (sp.get("tv")) openWatch("tv", sp.get("tv"), Number(sp.get("s") || 1), Number(sp.get("e") || 1));
  else loadCatalog("movies", "", 1);
</script>
</body>
</html>"""


@app.route("/movies")
def route_movies_ui():
    return Response(MOVIES_UI_HTML, content_type="text/html; charset=utf-8")


@app.route("/ui")
def route_ui():
    return Response(UI_HTML, content_type="text/html; charset=utf-8")


@app.route("/")
def index():
    quick_url = request.args.get("url")
    if quick_url:
        try:
            res = attach_proxy_urls(extract_unified(quick_url, request.args.get("provider", "")))
            return Response(render_player_html(res, res["stream_url"]), content_type="text/html") if wants_html() else jsonify(res)
        except Exception as e:
            return jsonify({"status": "error", "error": str(e)}), 502

    if wants_html():
        return Response(UI_HTML, content_type="text/html; charset=utf-8")

    base = _external_base_url()
    return jsonify({
        "service": "merged-universal-stream-server",
        "status": "online",
        "proxies_configured": len(PARSED_PROXIES),
        "providers": [
            "dood", "byse", "vidara", "lulustream",
            "streamruby", "streamwish", "voe", "mixdrop", "streamtape",
            "vidmoly", "savefiles", "vids_st", "streamplay", "pornhoarder", "direct",
        ],
        "examples": [
            f"{base}/play?url=https://bysejikuar.com/e/8qdz2dlnzzv7/",
            f"{base}/play?url=https://dood.watch/e/yf1wzl7rq2yv",
            f"{base}/play?url=https://voe.sx/e/rmibbiuz1bmp",
            f"{base}/play?url=https://streamruby.com/embed-sj5uzlc0r8kl.html",
            f"{base}/play?url=https://mixdrop.ag/e/gn6mr3wnin4rz7",
        ],
    })


@app.route("/health")
@app.route("/healthz")
def health():
    return jsonify({"status": "healthy", "timestamp": time.time()})


@app.route("/extract")
@app.route("/api/extract")
def route_extract():
    target = request.args.get("url") or request.args.get("id")
    if not target:
        return jsonify({"status": "error", "error": "Missing 'url' or 'id' query parameter"}), 400
    try:
        res = attach_proxy_urls(extract_unified(target, request.args.get("provider", "")))
        return jsonify(res)
    except Exception as e:
        return jsonify({"status": "error", "error": str(e)}), 502


@app.route("/play")
def route_play():
    target = request.args.get("url") or request.args.get("id")
    if not target:
        return jsonify({"status": "error", "error": "Missing 'url' or 'id' query parameter"}), 400
    try:
        res = attach_proxy_urls(extract_unified(target, request.args.get("provider", "")))
        return Response(render_player_html(res, res["stream_url"]), content_type="text/html")
    except Exception as e:
        return jsonify({"status": "error", "error": str(e)}), 502


@app.route("/dood/<path:target>")
def route_dood(target: str):
    if target.startswith("https:/") and not target.startswith("https://"):
        target = "https://" + target[7:]
    elif target.startswith("http:/") and not target.startswith("http://"):
        target = "http://" + target[6:]
    try:
        res = attach_proxy_urls(extract_dood(target))
        return Response(render_player_html(res, res["stream_url"]), content_type="text/html") if wants_html() else jsonify(res)
    except Exception as e:
        return jsonify({"status": "error", "error": str(e)}), 502


@app.route("/byse/<path:target>")
def route_byse(target: str):
    if target.startswith("https:/") and not target.startswith("https://"):
        target = "https://" + target[7:]
    elif target.startswith("http:/") and not target.startswith("http://"):
        target = "http://" + target[6:]
    try:
        res = attach_proxy_urls(extract_byse(target))
        return Response(render_player_html(res, res["stream_url"]), content_type="text/html") if wants_html() else jsonify(res)
    except Exception as e:
        return jsonify({"status": "error", "error": str(e)}), 502


@app.route("/v/<path:code>")
@app.route("/vidara/<path:code>")
def route_vidara(code: str):
    try:
        res = attach_proxy_urls(extract_vidara(code))
        return Response(render_player_html(res, res["stream_url"]), content_type="text/html") if wants_html() else jsonify(res)
    except Exception as e:
        return jsonify({"status": "error", "error": str(e)}), 502


@app.route("/e/<path:code>")
@app.route("/lulu/<path:code>")
def route_lulu(code: str):
    try:
        res = attach_proxy_urls(extract_lulu(code))
        return Response(render_player_html(res, res["stream_url"]), content_type="text/html") if wants_html() else jsonify(res)
    except Exception as e:
        return jsonify({"status": "error", "error": str(e)}), 502


@app.route("/api/<path:query_id>")
def route_api(query_id: str):
    q = query_id.strip()
    if q.startswith("https:/") and not q.startswith("https://"):
        q = "https://" + q[7:]
    elif q.startswith("http:/") and not q.startswith("http://"):
        q = "http://" + q[6:]

    prov = detect_provider(q)
    if prov != "auto" or q.startswith("http"):
        try:
            res = attach_proxy_urls(extract_unified(q, "" if prov == "auto" else prov))
            return Response(render_player_html(res, res["stream_url"]), content_type="text/html") if wants_html() else jsonify(res)
        except Exception as e:
            return jsonify({"status": "error", "error": str(e)}), 502

    entry = find_in_db(q)
    if not entry:
        if re.match(r"^[A-Za-z0-9]{8,20}$", q):
            try:
                res = attach_proxy_urls(extract_unified(q))
                return Response(render_player_html(res, res["stream_url"]), content_type="text/html") if wants_html() else jsonify(res)
            except Exception:
                pass
        return jsonify({"status": "error", "error": f"ID '{q}' not found in database"}), 404

    hosts = supported_hosts_from_entry(entry)
    if not hosts:
        return jsonify({"status": "error", "error": "No Dood or Byse hosts found for this entry", "movie": entry}), 404

    last_err = None
    for host_prov, host_url in hosts:
        try:
            extracted = extract_unified(host_url, host_prov)
            extracted["title"] = entry.get("title") or extracted.get("title")
            extracted["tmdb_imdb"] = entry.get("tmdb/imdb")
            extracted["host_used"] = host_url
            res = attach_proxy_urls(extracted)
            return Response(render_player_html(res, res["stream_url"]), content_type="text/html") if wants_html() else jsonify(res)
        except Exception as e:
            last_err = e

    return jsonify({"status": "error", "error": f"All hosts failed: {last_err}"}), 502


@app.route("/proxy")
def route_proxy():
    target_url = request.args.get("url")
    if not target_url:
        return Response("Missing 'url' query parameter.", status=400)

    target_url = unquote(target_url)
    parsed = urlparse(target_url)
    if parsed.scheme not in ("http", "https"):
        return Response("Invalid URL scheme.", status=400)

    referer = unquote(request.args.get("ref", ""))
    px_param = request.args.get("px")
    px_idx: Optional[int] = None
    if px_param is not None and px_param.isdigit():
        val = int(px_param)
        if 0 <= val < len(PARSED_PROXIES):
            px_idx = val

    req_headers = {"User-Agent": UA, "Accept": "*/*"}
    if referer:
        req_headers["Referer"] = referer
        if any(h in referer.lower() for h in ("vidara.so", "lulustream.com", "lplaygo.com", "luluvdo.com", "lulu.st")):
            req_headers["Origin"] = referer.rstrip("/")
    range_header = request.headers.get("Range")
    if range_header:
        req_headers["Range"] = range_header

    try:
        sess = _build_session("requests", proxy_index=px_idx)
        upstream = sess.get(
            target_url,
            headers=req_headers,
            stream=True,
            timeout=(10, 30),
            allow_redirects=True,
        )

        content_type = upstream.headers.get("Content-Type", "")
        final_url = upstream.url or target_url
        is_m3u8 = (
            "mpegurl" in content_type.lower()
            or final_url.split("?")[0].lower().endswith(".m3u8")
        )

        if is_m3u8:
            text = upstream.text
            upstream.close()
            if text.lstrip().startswith("#EXTM3U"):
                rewritten = rewrite_m3u8(text, final_url, referer, px_idx)
                return Response(
                    rewritten,
                    status=200,
                    headers={
                        "Content-Type": "application/vnd.apple.mpegurl",
                        "Cache-Control": "no-cache",
                    },
                )
            return Response(text, status=upstream.status_code, content_type=content_type or "text/plain")

        resp_headers = {
            "Content-Type": content_type or "application/octet-stream",
            "Accept-Ranges": upstream.headers.get("Accept-Ranges", "bytes"),
            "Cache-Control": "no-cache",
        }
        for h in ("Content-Length", "Content-Range", "ETag", "Last-Modified"):
            if h in upstream.headers:
                resp_headers[h] = upstream.headers[h]

        def generate():
            try:
                for chunk in upstream.iter_content(chunk_size=65536):
                    if chunk:
                        yield chunk
            finally:
                upstream.close()

        return Response(
            stream_with_context(generate()),
            status=upstream.status_code,
            headers=resp_headers,
            direct_passthrough=True,
        )
    except Exception as e:
        logger.error(f"Proxy error for {target_url}: {e}")
        return Response(f"Proxy error: {e}", status=502)


if __name__ == "__main__":
    port = int(os.getenv("PORT", "10000"))
    logger.info(f"Starting Embed Site + Unified Stream Server on :{port}")
    app.run(host="0.0.0.0", port=port, debug=False, threaded=True)

"""
Streamlit port of the merged DoodStream / Byse / Vidara / Lulu / VOE / ... extractor.

Run:  streamlit run streamlit_app.py

How playback works
------------------
Streamlit can't serve custom HTTP routes or Range requests, so the original
/proxy endpoint runs as a tiny Flask server in a background thread (started once
per process). Extraction happens server-side; the browser plays through that proxy,
so IP-locked tokens keep working because every request leaves from the same IP.

Config (env vars or .streamlit/secrets.toml):
  PROXIES            comma-separated: host:port:user:pass  or  http://u:p@host:port / socks5h://...
  WARP_PROXY         optional socks5h://127.0.0.1:40000
  PROXY_PORT         port for the background stream proxy (default 8502)
  PUBLIC_PROXY_BASE  URL the BROWSER uses to reach that port (default http://localhost:8502)
  TMDB_KEY           for the Movies/TV search tab
  DATABASE_FILE / DB_URL / GITHUB_TOKEN   optional ID->host database
"""

from __future__ import annotations

import base64
import json
import logging
import os
import random
import re
import string
import threading
import time
from typing import List, Optional, Tuple
from urllib.parse import quote, unquote, urljoin, urlparse, urlunparse

import requests
import streamlit as st
import streamlit.components.v1 as components
from cryptography.hazmat.primitives.ciphers.aead import AESGCM
from flask import Flask, Response, request, stream_with_context

try:
    import cloudscraper  # type: ignore
except Exception:
    cloudscraper = None

logging.basicConfig(level=logging.INFO, format="%(asctime)s [%(levelname)s] %(message)s")
logger = logging.getLogger("stream_app")


def _cfg(name: str, default: str = "") -> str:
    v = os.getenv(name)
    if v:
        return v
    try:
        return str(st.secrets.get(name, default))
    except Exception:
        return default


# ---------------------------------------------------------------------------
# Config
# ---------------------------------------------------------------------------

UA = (
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
    "(KHTML, like Gecko) Chrome/147.0.0.0 Safari/537.36"
)
BROWSER_HEADERS = {
    "User-Agent": UA,
    "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,image/avif,image/webp,*/*;q=0.8",
    "Accept-Language": "en-US,en;q=0.9",
    "Accept-Encoding": "gzip, deflate",
    "Upgrade-Insecure-Requests": "1",
    "DNT": "1",
}

DOOD_MIRRORS = [
    "dood.watch", "playmogo.com", "dood.so", "dood.li", "doods.pro", "vidply.com",
    "ds2play.com", "ds2video.com", "d000d.com", "d0000d.com", "dood.ws", "dood.pm",
    "dood.re", "dood.to",
]
DOOD_HOST_HINTS = ("dood", "playmogo", "playmongo", "ds2play", "ds2video", "d000d", "d0000d", "d-s.io", "vidply")
BYSE_ALIASES = {"bysejikuar.com", "bikebyse.com", "byse.com", "bysejikuar"}
BYSE_CANONICAL = "bysejikuar.com"
VIDARA_ORIGIN = "https://vidara.so"
LULU_ORIGIN = "https://lulustream.com"
VIDARA_RE = re.compile(r"vidara\.so/(?:v|e)/([A-Za-z0-9_-]{6,32})", re.I)
LULU_RE = re.compile(r"(?:lulustream\.com|lplaygo\.com|luluvdo\.com|lulu\.st)/(?:e|d|v)/([A-Za-z0-9_-]{6,32})", re.I)
DIRECT_MEDIA_RE = re.compile(r"^https?://.+\.(?:m3u8|mp4|webm)(?:$|[?#])", re.I)
STREAMWISH_MIRRORS = [
    "vibuxer.com", "dhcplay.com", "strwish.com", "awish.pro", "dwish.pro", "hlswish.com",
    "embedwish.com", "sfastwish.com", "flaswish.com", "cdnwish.com", "streamwish.to", "streamwish.com",
]
M3U8_RE = re.compile(r"https?://[^\"'\s<>\\]+\.m3u8[^\"'\s<>\\]*", re.I)

PROXY_PORT = int(_cfg("PROXY_PORT", "8502"))
PUBLIC_PROXY_BASE = _cfg("PUBLIC_PROXY_BASE", f"http://localhost:{PROXY_PORT}").rstrip("/")
TMDB_KEY = _cfg("TMDB_KEY")
LOCAL_DB_FILE = _cfg("DATABASE_FILE", "custom_merged_data.json")
DB_URL = _cfg("DB_URL")
GITHUB_TOKEN = _cfg("GITHUB_TOKEN")


def _parse_proxy(raw: str) -> Optional[Tuple[str, str]]:
    s = raw.strip()
    if not s:
        return None
    if "://" in s:
        p = urlparse(s)
        return s, f"{p.scheme}://{p.hostname}:{p.port}" if p.port else f"{p.scheme}://{p.hostname}"
    parts = s.split(":")
    if len(parts) < 2:
        return None
    host, port = parts[0], parts[1]
    if len(parts) >= 4:
        return f"http://{parts[2]}:{':'.join(parts[3:])}@{host}:{port}", f"{host}:{port}"
    return f"http://{host}:{port}", f"{host}:{port}"


_raw = [p for p in _cfg("PROXIES").split(",") if p.strip()]
if _cfg("WARP_PROXY"):
    _raw.append(_cfg("WARP_PROXY"))
PARSED_PROXIES: List[Tuple[str, str]] = [p for p in map(_parse_proxy, _raw) if p]


def candidates(direct_first: bool = True, limit: int = 4) -> List[Optional[int]]:
    idx = list(range(len(PARSED_PROXIES)))
    random.shuffle(idx)
    idx = idx[:limit] if limit else idx
    return ([None] + idx) if direct_first else (idx + [None])


def _build_session(engine: str, px: Optional[int]):
    s = cloudscraper.create_scraper(browser={"browser": "chrome", "platform": "windows", "mobile": False}) \
        if engine == "cloudscraper" and cloudscraper else requests.Session()
    s.trust_env = False
    s.headers.update(BROWSER_HEADERS)
    if px is not None and 0 <= px < len(PARSED_PROXIES):
        s.proxies = {"http": PARSED_PROXIES[px][0], "https": PARSED_PROXIES[px][0]}
    return s


def sessions(cands, engines=("cloudscraper", "requests")):
    for px in cands:
        for eng in engines:
            if eng == "cloudscraper" and cloudscraper is None:
                continue
            yield px, _build_session(eng, px)


def _tag(px: Optional[int]) -> str:
    return PARSED_PROXIES[px][1] if px is not None else "direct"


def _result(provider, typ, vid, title, page, raw, px, headers, **extra) -> dict:
    hls = typ == "hls"
    return {
        "status": "success", "provider": provider, "type": typ,
        "container": "application/vnd.apple.mpegurl" if hls else "video/mp4",
        "video_id": vid, "title": title or vid, "player_page": page, "raw_stream_url": raw,
        "proxy_index": px, "proxy_used": _tag(px),
        "required_headers": {"User-Agent": UA, **headers}, **extra,
    }


def _origin(url: str) -> str:
    p = urlparse(url)
    return f"{p.scheme}://{p.netloc}/"


def _title(html: str, fallback: str) -> str:
    m = re.search(r"<title[^>]*>([\s\S]*?)</title>", html, re.I)
    return m.group(1).strip() if m and m.group(1).strip() else fallback


# ---------------------------------------------------------------------------
# Detection helpers
# ---------------------------------------------------------------------------

HOST_MAP = [
    ("vidara", ("vidara.so",)),
    ("lulustream", ("lulustream.com", "lplaygo.com", "luluvdo.com", "lulu.st")),
    ("streamruby", ("streamruby.com", "rubystm.com", "rubyvidhub.com", "stmruby.com")),
    ("voe", ("voe.sx", "voe-unblock", "loritrainingstate.com")),
    ("mixdrop", ("mixdrop.", "mxdrop.", "mdy48tn97.com")),
    ("streamtape", ("advtpe.com", "streamtape.", "shavetape.", "tapepops.", "adblocktape.")),
    ("vidmoly", ("vidmoly.biz", "vidmoly.to", "vidmoly.net", "vidmoly.me")),
    ("savefiles", ("savefiles.com",)),
    ("vids_st", ("vids.st",)),
    ("streamplay", ("streamplay.to", "straemplay.org")),
    ("streamwish", ("streamwish.", "vibuxer.com", "hglink.to", "dhcplay.com", "strwish.com", "awish.pro",
                    "dwish.pro", "hlswish.com", "embedwish.com", "sfastwish.com", "flaswish.com",
                    "cdnwish.com", "wishembed.pro")),
    ("pornhoarder", ("pornhoarder.tv", "pornhoarder.st", "pornhoarder.gd", "pornhoarder.net")),
]
HINTS = {
    "dood": "dood", "doodstream": "dood", "playmogo": "dood", "byse": "byse", "bysejikuar": "byse",
    "lulu": "lulustream", "lplaygo": "lulustream", "advtpe": "streamtape", "vidsst": "vids_st",
    "vids.st": "vids_st", "wish": "streamwish", "vibuxer": "streamwish", "hglink": "streamwish",
    "ph": "pornhoarder",
}
KNOWN = {"vidara", "lulustream", "streamruby", "voe", "mixdrop", "streamtape", "vidmoly", "savefiles",
         "vids_st", "streamplay", "streamwish", "pornhoarder", "direct", "byse", "dood"}


def detect_provider(s: str, explicit: str = "") -> str:
    h = (explicit or "").strip().lower()
    if h in KNOWN:
        return h
    if h in HINTS:
        return HINTS[h]
    raw = (s or "").strip()
    low = raw.lower()
    for prov, needles in HOST_MAP:
        if any(n in low for n in needles):
            return prov
    if any(a in low for a in BYSE_ALIASES):
        return "byse"
    if any(x in low for x in DOOD_HOST_HINTS):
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


def _unpack_packer(html: str) -> str:
    m = re.search(r"return\s+p\}\('([\s\S]*?)',\s*(\d+),\s*(\d+),\s*'([\s\S]*?)'\.split\('\|'\)", html)
    if not m:
        return ""
    p, a, c, k = m.group(1), int(m.group(2)), int(m.group(3)), m.group(4).split("|")
    chars = "0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ"

    def enc(n: int) -> str:
        if n == 0:
            return "0"
        r = ""
        while n > 0:
            r = chars[n % a] + r
            n //= a
        return r

    while c > 0:
        c -= 1
        if c < len(k) and k[c]:
            p = re.sub(rf"\b{re.escape(enc(c))}\b", lambda _, rep=k[c]: rep, p)
    return p


def _find_m3u8(*areas: str) -> Optional[str]:
    for a in areas:
        if a:
            m = M3U8_RE.search(a)
            if m:
                return m.group(0)
    return None


# ---------------------------------------------------------------------------
# Extractors
# ---------------------------------------------------------------------------

def _b64url(s: str) -> bytes:
    s = s.replace("-", "+").replace("_", "/")
    return base64.b64decode(s + "=" * (-len(s) % 4))


def _byse_decrypt(pb: dict) -> dict:
    parts = pb.get("key_parts", [])
    sel = parts
    try:
        n = int(str(pb.get("version", "")).strip())
        if 1 <= n <= 20 and 1 <= 31 - n <= len(parts):
            sel = [parts[n - 1], parts[31 - n - 1]]
    except Exception:
        pass
    key = b"".join(_b64url(p) for p in sel)
    return json.loads(AESGCM(key).decrypt(_b64url(pb.get("iv", "")), _b64url(pb.get("payload", "")), None).decode())


def extract_byse(url_or_id: str) -> dict:
    try:
        p = urlparse(url_or_id)
        host = p.netloc.lower().removeprefix("www.")
        if host in BYSE_ALIASES and host != BYSE_CANONICAL:
            url_or_id = urlunparse(p._replace(netloc=BYSE_CANONICAL))
    except Exception:
        pass
    vid = extract_video_id(url_or_id)
    api = f"https://{BYSE_CANONICAL}/api/videos/{vid}"
    page = f"https://{BYSE_CANONICAL}/e/{vid}"
    last = None
    for px, s in sessions(candidates(False, 3)):
        try:
            r = s.get(api, headers={"Referer": page, "Origin": f"https://{BYSE_CANONICAL}",
                                    "Accept": "application/json, text/plain, */*"}, timeout=(8, 15))
            r.raise_for_status()
            data = r.json()
            sd = _byse_decrypt(data.get("playback", {}))
            sources = sd.get("sources", [])
            if not sources:
                raise RuntimeError("No sources in decrypted Byse payload")
            return _result("byse", "hls", vid, data.get("title"), page, sources[0]["url"], px,
                           {"Referer": page}, duration_seconds=data.get("duration_seconds"),
                           poster_url=data.get("poster_url") or sd.get("poster_url"),
                           sources=sources, tracks=sd.get("tracks", []))
        except Exception as e:
            last = e
            logger.warning(f"Byse via {_tag(px)} failed: {e}")
    raise RuntimeError(f"Byse extraction failed for {vid}: {last}")


def extract_dood(url_or_id: str) -> dict:
    vid = extract_video_id(url_or_id)
    mirrors: List[str] = []
    host = urlparse(url_or_id.strip()).netloc.lower()
    if host:
        mirrors.append(host)
    mirrors += [m for m in DOOD_MIRRORS if m not in mirrors]

    sess = page = html = used = None
    for px, s in sessions(candidates(False, 4)):
        for m in (mirrors[:5] if px is not None else mirrors):
            try:
                r = s.get(f"https://{m}/e/{vid}", timeout=(6, 12), allow_redirects=True)
                if r.status_code == 200 and "/pass_md5/" in r.text:
                    sess, page, html, used = s, str(r.url), r.text, px
                    break
            except Exception:
                continue
        if sess:
            break
    if not sess:
        raise RuntimeError(f"All Dood mirrors and proxies failed for {vid!r}")

    base = _origin(page).rstrip("/")
    m = re.search(r"\$\.get\(['\"](/pass_md5/[^'\"]+)['\"]", html)
    if not m:
        raise RuntimeError("pass_md5 endpoint not found in Dood HTML")
    path = m.group(1)
    token = path.rstrip("/").rsplit("/", 1)[-1]
    r2 = sess.get(base + path, headers={"Referer": page, "X-Requested-With": "XMLHttpRequest", "Accept": "*/*"},
                  timeout=(6, 12))
    r2.raise_for_status()
    body = r2.text.strip()
    if not body.startswith("http"):
        raise RuntimeError(f"pass_md5 returned non-URL body: {body!r}")
    rnd = "".join(random.choices(string.ascii_letters + string.digits, k=10))
    direct = f"{body}{rnd}?token={token}&expiry={int(time.time() * 1000)}"
    return _result("dood", "mp4", vid, _title(html, vid), page, direct, used, {"Referer": page},
                   mirror=base, pass_md5=base + path, token=token)


def extract_vidara(s_in: str) -> dict:
    m = VIDARA_RE.search(s_in)
    code = m.group(1) if m else extract_video_id(s_in)
    player = f"{VIDARA_ORIGIN}/e/{code}"
    last = None
    for px, s in sessions(candidates(), ("requests", "cloudscraper")):
        try:
            r = s.post(f"{VIDARA_ORIGIN}/api/stream",
                       headers={"Content-Type": "application/json", "Origin": VIDARA_ORIGIN, "Referer": player},
                       json={"filecode": code, "device": "desktop", "codecs": []}, timeout=(8, 15))
            r.raise_for_status()
            info = r.json()
            if not info.get("streaming_url"):
                raise RuntimeError("no streaming_url")
            return _result("vidara", "hls", code, info.get("title"), f"{VIDARA_ORIGIN}/v/{code}",
                           info["streaming_url"], px, {"Referer": f"{VIDARA_ORIGIN}/"},
                           poster_url=info.get("thumbnail"), subtitles=info.get("subtitles") or [])
        except Exception as e:
            last = e
    raise RuntimeError(f"Vidara extraction failed for {code}: {last}")


def extract_lulu(s_in: str) -> dict:
    m = LULU_RE.search(s_in)
    code = m.group(1) if m else extract_video_id(s_in)
    url = s_in.strip() if m and s_in.strip().startswith("http") else f"{LULU_ORIGIN}/e/{code}"
    last = None
    for px, s in sessions(candidates(), ("requests", "cloudscraper")):
        try:
            r = s.get(url, headers={"Referer": f"{LULU_ORIGIN}/"}, timeout=(8, 15), allow_redirects=True)
            r.raise_for_status()
            area = _unpack_packer(r.text) or r.text
            m3 = M3U8_RE.search(area)
            if not m3:
                raise RuntimeError("No master.m3u8 found")
            img = re.search(r"image\s*:\s*['\"](https?://[^'\"]+)['\"]", area, re.I)
            t = re.sub(r"^Watch\s+", "", re.sub(r"\s*[-|].*$", "", _title(r.text, "")), flags=re.I).strip() or None
            return _result("lulustream", "hls", code, t, str(r.url), m3.group(0), px,
                           {"Referer": _origin(str(r.url))}, poster_url=img.group(1) if img else None)
        except Exception as e:
            last = e
    raise RuntimeError(f"LuluStream extraction failed for {code}: {last}")


def extract_direct(url: str) -> dict:
    u = url.strip()
    return _result("direct", "hls" if ".m3u8" in u.lower() else "mp4", "", "Direct Stream", u, u, None, {})


def _voe_decode(enc: str) -> dict:
    rot = "".join(
        chr((ord(c) - 65 + 13) % 26 + 65) if "A" <= c <= "Z" else
        chr((ord(c) - 97 + 13) % 26 + 97) if "a" <= c <= "z" else c for c in enc)
    for t in ("@$", "^^", "~@", "%?", "*~", "!!", "#&"):
        rot = rot.replace(t, "")
    s3 = base64.b64decode(rot + "=" * (-len(rot) % 4)).decode("utf-8", errors="replace")
    s5 = "".join(chr(ord(c) - 3) for c in s3)[::-1]
    return json.loads(base64.b64decode(s5 + "=" * (-len(s5) % 4)).decode())


def extract_voe(s_in: str) -> dict:
    target = s_in.strip()
    if not target.startswith("http"):
        target = f"https://voe.sx/e/{extract_video_id(target)}"
    vid = extract_video_id(target)
    last = None
    for px, s in sessions(candidates(limit=0)):
        try:
            r = s.get(target, timeout=(8, 15), allow_redirects=True)
            r.raise_for_status()
            html, final = r.text, str(r.url)
            loc = re.search(r"window\.location\.href\s*=\s*['\"](https?://[^'\"]+)['\"]", html)
            if loc:
                r = s.get(loc.group(1), headers={"Referer": final}, timeout=(8, 15), allow_redirects=True)
                r.raise_for_status()
                html, final = r.text, str(r.url)
            m = re.search(r'<script[^>]*type=["\']application/json["\'][^>]*>\s*\[\s*"([^"]+)"\s*\]\s*</script>',
                          html, re.I)
            if not m:
                raise RuntimeError("VOE encoded JSON not found")
            d = _voe_decode(m.group(1))
            url = d.get("source") or d.get("direct_access_url")
            if not url:
                raise RuntimeError("VOE payload missing source")
            return _result("voe", "hls" if ".m3u8" in url.lower() else "mp4", vid, d.get("title"), final, url, px,
                           {"Referer": _origin(final)}, poster_url=d.get("thumbnail"))
        except Exception as e:
            last = e
    raise RuntimeError(f"VOE extraction failed for {vid}: {last}")


def extract_mixdrop(s_in: str) -> dict:
    target = s_in.strip()
    if not target.startswith("http"):
        target = f"https://mixdrop.ag/e/{extract_video_id(target)}"
    vid = extract_video_id(target)
    last = None
    for px, s in sessions(candidates(limit=0)):
        try:
            r = s.get(target, timeout=(8, 15), allow_redirects=True)
            r.raise_for_status()
            un = _unpack_packer(r.text) or r.text
            m = re.search(r'MDCore\.wurl\s*=\s*["\']([^"\']+)["\']', un) or \
                re.search(r'(?:https?:)?//[^"\'\s<>\\]+\.mp4[^"\'\s<>\\]*', un, re.I)
            if not m:
                raise RuntimeError("MixDrop MP4 URL not found")
            url = m.group(1) if m.lastindex else m.group(0)
            if url.startswith("//"):
                url = "https:" + url
            return _result("mixdrop", "mp4", vid, vid, str(r.url), url, px, {"Referer": _origin(str(r.url))})
        except Exception as e:
            last = e
    raise RuntimeError(f"MixDrop extraction failed for {vid}: {last}")


def _streamtape_link(html: str) -> Optional[str]:
    m = re.search(r"document\.getElementById\(['\"]robotlink['\"]\)\.innerHTML\s*=\s*['\"]([^'\"]+)['\"]\s*\+\s*"
                  r"(?:''\s*\+\s*)?\(['\"]([^'\"]+)['\"]\)((?:\.substring\(\d+\))+)", html)
    if not m:
        return None
    part = m.group(2)
    for n in re.findall(r"\.substring\((\d+)\)", m.group(3)):
        part = part[int(n):]
    url = m.group(1) + part
    url = "https:" + url if url.startswith("//") else ("https:/" + url if url.startswith("/") else url)
    return url if "stream=1" in url else url + "&stream=1"


def extract_streamtape(s_in: str) -> dict:
    target = s_in.strip()
    if not target.startswith("http"):
        target = f"https://advtpe.com/e/{extract_video_id(target)}/"
    vid = extract_video_id(target)
    last = None
    for px, s in sessions(candidates(limit=0)):
        try:
            r = s.get(target, timeout=(8, 15), allow_redirects=True)
            r.raise_for_status()
            url = _streamtape_link(r.text)
            if not url:
                raise RuntimeError("robotlink not found")
            tm = re.search(r"<meta[^>]*name=['\"]og:title['\"][^>]*content=['\"]([^'\"]+)['\"]", r.text, re.I)
            return _result("streamtape", "mp4", vid, tm.group(1).strip() if tm else vid, str(r.url), url, px,
                           {"Referer": str(r.url)})
        except Exception as e:
            last = e
    raise RuntimeError(f"Streamtape extraction failed for {vid}: {last}")


def extract_jw(provider: str, url: str) -> dict:
    """StreamRuby / Vidmoly / StreamPlay."""
    vid = extract_video_id(url)
    last = None
    for px, s in sessions(candidates(limit=0)):
        try:
            r = s.get(url, timeout=(8, 15), allow_redirects=True)
            r.raise_for_status()
            if len(r.text.strip()) < 64 and "not found" in r.text.lower():
                raise RuntimeError("file not found")
            m3 = _find_m3u8(r.text, _unpack_packer(r.text))
            if not m3:
                raise RuntimeError("No master.m3u8 found")
            return _result(provider, "hls", vid, _title(r.text, vid), str(r.url), m3, px,
                           {"Referer": _origin(str(r.url))})
        except Exception as e:
            last = e
    raise RuntimeError(f"{provider} extraction failed for {vid}: {last}")


def extract_savefiles(s_in: str) -> dict:
    vid = extract_video_id(s_in)
    page = s_in.strip() if s_in.strip().startswith("http") else f"https://savefiles.com/e/{vid}"
    last = None
    for px, s in sessions(candidates(limit=0)):
        try:
            r = s.post("https://savefiles.com/dl", data={"op": "embed", "file_code": vid, "auto": "1", "referer": ""},
                       headers={"Referer": page, "Origin": "https://savefiles.com"}, timeout=(8, 15))
            r.raise_for_status()
            m3 = _find_m3u8(r.text, _unpack_packer(r.text))
            if not m3:
                raise RuntimeError("No master.m3u8 in /dl response")
            return _result("savefiles", "hls", vid, vid, page, m3, px, {"Referer": "https://savefiles.com/"})
        except Exception as e:
            last = e
    raise RuntimeError(f"SaveFiles extraction failed for {vid}: {last}")


def extract_vids_st(s_in: str) -> dict:
    vid = extract_video_id(s_in)
    page = s_in.strip() if s_in.strip().startswith("http") else f"https://vids.st/e/{vid}"
    last = None
    for px, s in sessions(candidates(limit=0)):
        try:
            r = s.get(page, timeout=(8, 15), allow_redirects=True)
            r.raise_for_status()
            m = re.search(r'const\s+url\s*=\s*"([^"]+)"', r.text)
            if not m:
                raise RuntimeError("const url not found")
            url = m.group(1).replace("\\/", "/")
            pm = re.search(r'const\s+poster\s*=\s*"([^"]+)"', r.text)
            return _result("vids_st", "hls" if ".m3u8" in url.lower() else "mp4", vid, _title(r.text, vid),
                           str(r.url), url, px, {"Referer": "https://vids.st/"},
                           poster_url=pm.group(1).replace("\\/", "/") if pm else None)
        except Exception as e:
            last = e
    raise RuntimeError(f"vids.st extraction failed for {vid}: {last}")


def extract_streamwish(s_in: str) -> dict:
    vid = extract_video_id(s_in)
    last = None
    for px, s in sessions(candidates(limit=0)):
        for mirror in STREAMWISH_MIRRORS:
            try:
                r = s.get(f"https://{mirror}/e/{vid}", timeout=(6, 12), allow_redirects=True)
                if r.status_code != 200 or len(r.text) < 1500:
                    continue
                final = str(r.url)
                un = _unpack_packer(r.text)
                m3 = _find_m3u8(un, r.text)
                if not m3:
                    for area in (un, r.text):
                        rel = re.search(r"['\"](/[^\"'\s<>\\]+\.m3u8[^\"'\s<>\\]*)['\"]", area or "", re.I)
                        if rel:
                            m3 = urljoin(final, rel.group(1))
                            break
                if not m3:
                    continue
                return _result("streamwish", "hls", vid, _title(r.text, vid), final, m3, px,
                               {"Referer": _origin(final)}, mirror=_origin(final).rstrip("/"))
            except Exception as e:
                last = e
    raise RuntimeError(f"StreamWish extraction failed for {vid}: {last}")


PH_IFRAME_RE = re.compile(r'<iframe[^>]+src=["\'](https?://[^"\']+)["\']', re.I)
PH_PLAYER_RE = re.compile(r'(?:<iframe[^>]+src=["\']|"embedUrl"\s*:\s*")(https?://[^"\']+player\.php\?[^"\']+)', re.I)


def _ph_embed(session, player_url: str, referer: str = "https://pornhoarder.gd/") -> str:
    p = urlparse(player_url)
    with session.post(player_url, data={"play": ""}, headers={"Referer": referer, "Origin": f"{p.scheme}://{p.netloc}"},
                      timeout=(8, 15), stream=True, allow_redirects=True) as resp:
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
    raise RuntimeError("Final embed iframe not found")


def extract_pornhoarder(url: str) -> dict:
    clean = url.strip()
    p = urlparse(clean)
    fetch = urlunparse(p._replace(netloc="pornhoarder.gd")) if p.netloc.lower().removeprefix("www.") in (
        "pornhoarder.tv", "pornhoarder.st") else clean
    last = embed = player = title = thumb = None
    for px, s in sessions(candidates(limit=0)):
        try:
            if "player.php" in fetch:
                player = fetch
                embed = _ph_embed(s, player)
            else:
                r = s.get(fetch, timeout=(8, 15), allow_redirects=True)
                r.raise_for_status()
                m = PH_PLAYER_RE.search(r.text)
                if not m:
                    raise RuntimeError("player.php URL not found on page")
                player = m.group(1).replace("\\/", "/")
                tm = re.search(r'<meta[^>]+property=["\']og:title["\'][^>]+content=["\']([^"\']+)["\']', r.text, re.I)
                im = re.search(r'<meta[^>]+property=["\']og:image["\'][^>]+content=["\']([^"\']+)["\']', r.text, re.I)
                title = tm.group(1).strip() if tm else None
                thumb = im.group(1).strip() if im else None
                embed = _ph_embed(s, player, referer=str(r.url))
            break
        except Exception as e:
            last = e
    if not embed:
        hint = " (site blocks datacenter IPs with 403; use a residential proxy)" if "403" in str(last) else ""
        raise RuntimeError(f"PornHoarder resolution failed: {last}{hint}")
    res = extract_unified(embed)
    res.update(source_page=clean, player_php=player, resolved_embed=embed)
    if title and (not res.get("title") or res["title"] == res.get("video_id")):
        res["title"] = title
    if thumb and not res.get("poster_url"):
        res["poster_url"] = thumb
    return res


def extract_unified(url_or_id: str, explicit: str = "") -> dict:
    prov = detect_provider(url_or_id, explicit)
    table = {
        "pornhoarder": extract_pornhoarder, "vidara": extract_vidara, "lulustream": extract_lulu,
        "streamwish": extract_streamwish, "voe": extract_voe, "mixdrop": extract_mixdrop,
        "streamtape": extract_streamtape, "savefiles": extract_savefiles, "vids_st": extract_vids_st,
        "direct": extract_direct, "byse": extract_byse, "dood": extract_dood,
    }
    if prov in table:
        return table[prov](url_or_id)
    if prov in ("streamruby", "vidmoly", "streamplay"):
        return extract_jw(prov, url_or_id)
    try:
        return extract_byse(url_or_id)
    except Exception as be:
        try:
            return extract_dood(url_or_id)
        except Exception as de:
            raise RuntimeError(f"Auto-extraction failed | Byse: {be} | Dood: {de}")


# ---------------------------------------------------------------------------
# Optional ID -> hosts database
# ---------------------------------------------------------------------------

@st.cache_data(ttl=3600, show_spinner=False)
def load_db() -> list:
    if os.path.exists(LOCAL_DB_FILE):
        try:
            with open(LOCAL_DB_FILE, encoding="utf-8") as f:
                d = json.load(f)
            if isinstance(d, list):
                return d
        except Exception as e:
            logger.warning(f"Local DB load failed: {e}")
    if DB_URL:
        try:
            h = {"User-Agent": UA}
            if GITHUB_TOKEN:
                h["Authorization"] = f"Bearer {GITHUB_TOKEN}"
            d = requests.get(DB_URL, headers=h, timeout=20).json()
            if isinstance(d, list):
                return d
        except Exception as e:
            logger.warning(f"Remote DB fetch failed: {e}")
    return []


def find_in_db(q: str) -> Optional[dict]:
    q = q.strip().lower()
    for e in load_db():
        combo = str(e.get("tmdb/imdb") or "").strip().lower() if isinstance(e, dict) else ""
        if combo and (combo == q or q in [p.strip() for p in combo.split("/")]):
            return e
    return None


DB_PRIORITY = ["vidara", "lulustream", "streamruby", "streamwish", "vidmoly", "voe", "savefiles",
               "mixdrop", "streamtape", "vids_st", "streamplay", "byse", "dood"]


def hosts_from_entry(entry: dict) -> List[Tuple[str, str]]:
    hosts = [(detect_provider(v), v) for v in entry.values() if isinstance(v, str) and v.startswith("http")]
    hosts = [h for h in hosts if h[0] in DB_PRIORITY]
    return sorted(hosts, key=lambda h: DB_PRIORITY.index(h[0]))


# ---------------------------------------------------------------------------
# Same-IP stream proxy (Flask in a background thread)
# ---------------------------------------------------------------------------

def build_proxy_url(target: str, referer: str = "", px: Optional[int] = None) -> str:
    qs = f"url={quote(target, safe='')}"
    if referer:
        qs += f"&ref={quote(referer, safe='')}"
    if px is not None and 0 <= px < len(PARSED_PROXIES):
        qs += f"&px={px}"
    return f"{PUBLIC_PROXY_BASE}/proxy?{qs}"


def rewrite_m3u8(content: str, base: str, referer: str, px: Optional[int]) -> str:
    out = []
    for raw in content.splitlines():
        line = raw.strip()
        if not line:
            continue
        if line.startswith("#"):
            out.append(re.sub(r'URI="([^"]+)"',
                              lambda m: f'URI="{build_proxy_url(urljoin(base, m.group(1)), referer, px)}"', line))
        else:
            out.append(build_proxy_url(urljoin(base, line), referer, px))
    return "\n".join(out)


def make_proxy_app() -> Flask:
    app = Flask("stream_proxy")

    @app.after_request
    def cors(resp):
        resp.headers.setdefault("Access-Control-Allow-Origin", "*")
        resp.headers.setdefault("Access-Control-Allow-Headers", "*")
        resp.headers.setdefault("Access-Control-Expose-Headers",
                                "Content-Length, Content-Range, Accept-Ranges, Content-Type")
        return resp

    @app.route("/health")
    def health():
        return {"status": "healthy"}

    @app.route("/proxy")
    def proxy():
        target = request.args.get("url")
        if not target:
            return Response("Missing 'url'", status=400)
        target = unquote(target)
        if urlparse(target).scheme not in ("http", "https"):
            return Response("Invalid URL scheme", status=400)
        referer = unquote(request.args.get("ref", ""))
        px = request.args.get("px")
        px_idx = int(px) if px and px.isdigit() and int(px) < len(PARSED_PROXIES) else None

        hdrs = {"User-Agent": UA, "Accept": "*/*"}
        if referer:
            hdrs["Referer"] = referer
            if any(h in referer.lower() for h in ("vidara.so", "lulustream.com", "lplaygo.com", "luluvdo.com", "lulu.st")):
                hdrs["Origin"] = referer.rstrip("/")
        if request.headers.get("Range"):
            hdrs["Range"] = request.headers["Range"]
        try:
            up = _build_session("requests", px_idx).get(target, headers=hdrs, stream=True, timeout=(10, 30),
                                                        allow_redirects=True)
            ct = up.headers.get("Content-Type", "")
            final = up.url or target
            if "mpegurl" in ct.lower() or final.split("?")[0].lower().endswith(".m3u8"):
                text = up.text
                up.close()
                if text.lstrip().startswith("#EXTM3U"):
                    return Response(rewrite_m3u8(text, final, referer, px_idx),
                                    headers={"Content-Type": "application/vnd.apple.mpegurl",
                                             "Cache-Control": "no-cache"})
                return Response(text, status=up.status_code, content_type=ct or "text/plain")

            h = {"Content-Type": ct or "application/octet-stream",
                 "Accept-Ranges": up.headers.get("Accept-Ranges", "bytes"), "Cache-Control": "no-cache"}
            for k in ("Content-Length", "Content-Range", "ETag", "Last-Modified"):
                if k in up.headers:
                    h[k] = up.headers[k]

            def gen():
                try:
                    for c in up.iter_content(65536):
                        if c:
                            yield c
                finally:
                    up.close()

            return Response(stream_with_context(gen()), status=up.status_code, headers=h, direct_passthrough=True)
        except Exception as e:
            logger.error(f"Proxy error for {target}: {e}")
            return Response(f"Proxy error: {e}", status=502)

    return app


@st.cache_resource
def start_proxy_server() -> int:
    """Starts the proxy once per Streamlit process (cached across reruns/sessions)."""
    app = make_proxy_app()
    t = threading.Thread(
        target=lambda: app.run(host="0.0.0.0", port=PROXY_PORT, debug=False, threaded=True, use_reloader=False),
        daemon=True,
    )
    t.start()
    return PROXY_PORT


def attach_proxy(res: dict) -> dict:
    ref = res.get("required_headers", {}).get("Referer") or res.get("player_page") or ""
    return {**res, "stream_url": build_proxy_url(res["raw_stream_url"], ref, res.get("proxy_index"))}


# ---------------------------------------------------------------------------
# Player component
# ---------------------------------------------------------------------------

def player_html(stream_url: str, is_hls: bool, poster: str = "") -> str:
    return f"""
<style>
  html,body{{margin:0;height:100%;background:#000}}
  video{{width:100%;height:100%;background:#000;object-fit:contain}}
  #err{{display:none;position:absolute;inset:0;color:#f87171;background:#000e;font-family:monospace;
       align-items:center;justify-content:center;text-align:center;padding:20px}}
</style>
<video id="v" controls autoplay playsinline {f'poster="{poster}"' if poster else ''}></video>
<div id="err">Playback error — token may have expired or the proxy port is unreachable from your browser.<br>
Check PUBLIC_PROXY_BASE, then re-extract.</div>
<script src="https://cdn.jsdelivr.net/npm/hls.js@1.5.17/dist/hls.min.js"></script>
<script>
  const url = {json.dumps(stream_url)}, isHls = {json.dumps(is_hls)};
  const v = document.getElementById("v"), err = document.getElementById("err");
  const fail = () => err.style.display = "flex";
  const play = () => v.play().catch(() => {{ v.muted = true; v.play().catch(()=>{{}}); }});
  if (isHls && window.Hls && Hls.isSupported()) {{
    const h = new Hls({{enableWorker: true, backBufferLength: 90}});
    h.loadSource(url); h.attachMedia(v);
    h.on(Hls.Events.MANIFEST_PARSED, play);
    h.on(Hls.Events.ERROR, (_, d) => {{
      if (!d.fatal) return;
      if (d.type === Hls.ErrorTypes.NETWORK_ERROR) h.startLoad();
      else if (d.type === Hls.ErrorTypes.MEDIA_ERROR) h.recoverMediaError();
      else {{ h.destroy(); fail(); }}
    }});
  }} else {{
    v.src = url; v.addEventListener("loadedmetadata", play); v.onerror = fail;
  }}
</script>"""


def show_result(res: dict):
    st.success(f"{res.get('title')}  —  {res['provider'].upper()} · {res['type'].upper()} · via {res['proxy_used']}")
    components.html(player_html(res["stream_url"], res["type"] == "hls", res.get("poster_url") or ""),
                    height=520)
    with st.expander("Extraction details / JSON"):
        st.json(res)


# ---------------------------------------------------------------------------
# Movies / TV tab (TMDB search + bingeapi embed)
# ---------------------------------------------------------------------------

def tmdb(path: str, **params):
    r = requests.get(f"https://api.themoviedb.org/3{path}", params={"api_key": TMDB_KEY, **params}, timeout=15)
    r.raise_for_status()
    return r.json()


def movies_tab():
    kind = st.radio("Type", ["movie", "tv"], horizontal=True, format_func=lambda x: "Movie" if x == "movie" else "TV / Anime")
    tmdb_id = ""
    q = st.text_input("Search title (needs TMDB_KEY) or enter a TMDB ID below", key="mv_q")
    if q and TMDB_KEY:
        try:
            results = tmdb("/search/" + kind, query=q).get("results", [])[:10]
            opts = {f"{r.get('title') or r.get('name')} ({(r.get('release_date') or r.get('first_air_date') or '')[:4]}) · {r['id']}": r["id"]
                    for r in results}
            if opts:
                tmdb_id = str(opts[st.selectbox("Results", list(opts))])
        except Exception as e:
            st.error(f"TMDB error: {e}")
    elif q:
        st.info("Set TMDB_KEY to enable title search, or type an ID.")
    manual = st.text_input("TMDB ID", value=tmdb_id, key="mv_id")
    season = episode = 1
    if kind == "tv":
        c1, c2 = st.columns(2)
        season = c1.number_input("Season", 1, 100, 1)
        episode = c2.number_input("Episode", 1, 1000, 1)
    if manual:
        base = f"https://bingeapi.st/embed/tv/{manual}/{season}/{episode}" if kind == "tv" \
            else f"https://bingeapi.st/embed/movie/{manual}"
        url = f"{base}?theme=dark&color=e50914&autoplay=1"
        st.caption(base)
        components.iframe(url, height=520)


# ---------------------------------------------------------------------------
# App
# ---------------------------------------------------------------------------

def main():
    st.set_page_config(page_title="Stream Hub", page_icon="🎬", layout="wide")
    start_proxy_server()

    st.title("🎬 Stream Hub")
    st.caption(f"{len(PARSED_PROXIES)} upstream proxies configured · stream proxy on {PUBLIC_PROXY_BASE}")

    tab_play, tab_db, tab_movies = st.tabs(["Extract & Play", "Database ID", "Movies / TV / Anime"])

    with tab_play:
        with st.form("extract_form"):
            url = st.text_input("Video URL", placeholder="Paste a Dood, Byse, Vidara, Lulu, VOE, StreamWish, MixDrop, Vidmoly... URL")
            prov = st.selectbox("Provider", ["auto-detect"] + sorted(KNOWN))
            go = st.form_submit_button("Extract & Play", type="primary")
        if go and url.strip():
            with st.spinner("Extracting stream..."):
                try:
                    st.session_state["result"] = attach_proxy(
                        extract_unified(url.strip(), "" if prov == "auto-detect" else prov))
                except Exception as e:
                    st.session_state.pop("result", None)
                    st.error(str(e))
        if "result" in st.session_state:
            show_result(st.session_state["result"])

    with tab_db:
        if not load_db():
            st.info("No database loaded. Set DATABASE_FILE or DB_URL.")
        qid = st.text_input("TMDB / IMDb ID", key="db_q")
        if st.button("Look up & play") and qid.strip():
            entry = find_in_db(qid)
            if not entry:
                st.error(f"ID '{qid}' not found in database")
            else:
                last, done = None, False
                for hp, hu in hosts_from_entry(entry):
                    try:
                        with st.spinner(f"Trying {hp}..."):
                            r = extract_unified(hu, hp)
                        r["title"] = entry.get("title") or r.get("title")
                        st.session_state["db_result"] = attach_proxy(r)
                        done = True
                        break
                    except Exception as e:
                        last = e
                if not done:
                    st.error(f"All hosts failed: {last}")
        if "db_result" in st.session_state:
            show_result(st.session_state["db_result"])

    with tab_movies:
        movies_tab()


main()

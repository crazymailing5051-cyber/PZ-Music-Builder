import difflib
import hashlib
import io
import json
import os
import queue
import re
import shutil
import subprocess
import sys
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
import uuid
import tkinter as tk
import tkinter.font as tkfont
import unicodedata
from collections import Counter
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path
from string import Template
from tkinter import filedialog, messagebox, simpledialog, ttk

from PIL import Image, ImageDraw, ImageOps, ImageTk

try:
    import sv_ttk  # pip install sv-ttk  (optional, gives the modern look)
    HAS_THEME = True
except ImportError:
    HAS_THEME = False

try:
    from tkinterdnd2 import DND_FILES, TkinterDnD
    Root = TkinterDnD.Tk
    HAS_DND = True
except ImportError:
    Root = tk.Tk
    HAS_DND = False

# filled in automatically when GitHub builds a release; leave as they are
APP_VERSION = "dev"
GITHUB_REPO = ""
EXE_ASSET = "PZMusicBuilder.exe"
APP_DIR = Path(sys.argv[0]).resolve().parent
TEMPLATE_FILE = APP_DIR / "pz_templates.json"
COVER_DIR = APP_DIR / "cover_cache"
SAVE_DIR = APP_DIR / "Saves"
AUTOSAVE = SAVE_DIR / "autosave.pzmusic"
STEAM_DESC_LIMIT = 8000
OGG_DIR = APP_DIR / "converted_songs"  # kept between builds
TEMPLATE_VERSION = 4  # bump when DEFAULT_TEMPLATES change so stale pz_templates.json files get replaced
AUDIO_EXT = {".mp3", ".wav", ".ogg", ".flac", ".m4a", ".aac", ".wma", ".opus"}
VIDEO_EXT = {".mp4", ".webm", ".mkv", ".mov", ".avi", ".m4v"}  # only the sound is used
MEDIA_EXT = AUDIO_EXT | VIDEO_EXT
# "(Official Music Video)", "[Lyrics]" and the like
VIDEO_LABEL = r"\s*[\(\[][^\)\]]*\b(?:official|music video|video|audio|lyrics?|visuali[sz]er|hd|hq|4k)\b[^\)\]]*[\)\]]"
NO_WINDOW = getattr(subprocess, "CREATE_NO_WINDOW", 0)
PROJECT_TYPES = [("Music addon project", "*.pzmusic")]

# TrueMoozic decides which players (walkman, boombox, vinyl player...) accept an item through
# GlobalMusic[<item type>] = <player type>. The base pack uses these two values for cassettes / vinyl.
PLAYER_TYPE = {"Cassette": "tsarcraft_music_01_62", "Vinyl": "tsarcraft_music_01_63"}
# Ground models that ship with TrueMoozic (module Tsarcraft).
WORLD_MODEL = {"Cassette": "Tsarcraft.TCTape1", "Vinyl": "Tsarcraft.TMVinylrecord1"}
TC_MOD_ID = "TrueMoozic"
STEAM_WORKSHOP_DIRS = (
    r"D:\SteamLibrary\steamapps\workshop\content\108600",
    r"C:\Program Files (x86)\Steam\steamapps\workshop\content\108600",
)

DEFAULT_TEMPLATES = {
    "mod_info": "name=$name\nid=$modid\nauthor=$author\ndescription=$desc\nrequire=$require\nversionMin=42.13\nposter=poster.png\n",
    "workshop": "version=1\ntitle=$name\ndescription=$desc\ntags=Build 42;Misc\nvisibility=public\n",
    "items_file": "module $module\n{\n    imports\n    {\n        Base\n    }\n\n$body}\n",
    "item2": "    item $id\n    {\n        DisplayCategory = Entertainment,\n        ItemType = base:normal,\n        DisplayName = $display,\n        Icon = $icon,\n        Weight = 0.02,\n        WorldStaticModel = $model,\n    }\n\n",
    "sound": "    sound $id\n    {\n        category = True Music,\n        master = Ambient,\n        clip\n        {\n            file = media/sound/$id.ogg,\n            distanceMax = 500,\n        }\n    }\n\n",
    "music_lua": "require \"TCMusicDefenitions\"\n\n$body",
    "music_line": "GlobalMusic[\"$id\"] = \"$sound\"\n",
    "spawn_lua2": "require \"Items/ProceduralDistributions\"\n\nlocal items = {\n$items}\nlocal containers = {$containers}\nlocal keywords = {$keywords}\n\nlocal function wanted(name)\n    for _, c in ipairs(containers) do\n        if c == name then\n            return true\n        end\n    end\n    for _, k in ipairs(keywords) do\n        if string.find(name, k, 1, true) then\n            return true\n        end\n    end\n    return false\nend\n\nlocal count = 0\nfor name, dist in pairs(ProceduralDistributions.list) do\n    if dist.items and wanted(name) then\n        count = count + 1\n        for _, i in ipairs(items) do\n            table.insert(dist.items, i)\n            table.insert(dist.items, $chance)\n        end\n    end\nend\nprint(\"[$modid] added music to \" .. count .. \" containers\")\n",
}


def steam_workshop_dirs():
    """Project Zomboid workshop folders in every Steam library on this PC."""
    roots = [Path(r"C:\Program Files (x86)\Steam")]
    try:
        import winreg
        with winreg.OpenKey(winreg.HKEY_CURRENT_USER, r"Software\Valve\Steam") as key:
            roots.insert(0, Path(winreg.QueryValueEx(key, "SteamPath")[0]))
    except (ImportError, OSError):
        pass
    for root in list(roots):
        try:
            text = (root / "steamapps" / "libraryfolders.vdf").read_text("utf-8", "ignore")
            roots += [Path(x.replace("\\\\", "\\")) for x in re.findall(r'"path"\s*"([^"]+)"', text)]
        except OSError:
            pass
    found = [str(r / "steamapps" / "workshop" / "content" / "108600") for r in roots]
    return list(dict.fromkeys([*found, *STEAM_WORKSHOP_DIRS]))


def version_number(tag):
    m = re.fullmatch(r"v?(\d+)", str(tag or "").strip())
    return int(m.group(1)) if m else 0


def find_update():
    """(version tag, download url, size) of a newer release on GitHub, or None."""
    req = urllib.request.Request(f"https://api.github.com/repos/{GITHUB_REPO}/releases/latest",
                                 headers={"User-Agent": "PZMusicBuilder"})
    with urllib.request.urlopen(req, timeout=15) as resp:
        release = json.load(resp)
    if version_number(release.get("tag_name")) <= version_number(APP_VERSION):
        return None
    for asset in release.get("assets", []):
        if asset.get("name") == EXE_ASSET:
            return release["tag_name"], asset["browser_download_url"], asset.get("size", 0)
    return None


def install_update(url, size, exe):
    """Download the new .exe and swap it in. Windows lets a running .exe be renamed, not overwritten."""
    new, old = exe.with_name(exe.stem + ".new"), exe.with_name(exe.stem + ".old")
    req = urllib.request.Request(url, headers={"User-Agent": "PZMusicBuilder"})
    with urllib.request.urlopen(req, timeout=60) as resp, open(new, "wb") as out:
        shutil.copyfileobj(resp, out)
    with open(new, "rb") as f:
        header = f.read(2)
    if header != b"MZ" or (size and new.stat().st_size != size):
        new.unlink()
        raise RuntimeError("The download was incomplete. Please try again.")
    old.unlink(missing_ok=True)
    exe.replace(old)
    try:
        new.replace(exe)
    except OSError:
        old.replace(exe)  # put the working copy back
        raise


def local_cover(path):
    """Projects remember where each cover was. Point at our own copy if the app folder has moved."""
    parts = re.split(r"[\\/]", str(path or ""))
    if len(parts) > 1 and parts[-2] == COVER_DIR.name and (COVER_DIR / parts[-1]).is_file():
        return str(COVER_DIR / parts[-1])
    return path


def import_folder(old):
    """Bring projects, covers and converted songs over from another copy of the app.

    Nothing already here is overwritten, and the old folder is left as it was.
    Returns (projects imported, number of other files copied).
    """
    old = Path(old)
    if old.name.lower() == "saves":
        old = old.parent
    copied = 0
    for target in (COVER_DIR, OGG_DIR):
        source = old / target.name
        if source.is_dir() and source.resolve() != target.resolve():
            target.mkdir(exist_ok=True)
            for f in source.iterdir():
                if f.is_file() and not (target / f.name).exists():
                    shutil.copy2(f, target / f.name)
                    copied += 1
    if (old / "ffmpeg.exe").is_file() and not (APP_DIR / "ffmpeg.exe").exists():
        shutil.copy2(old / "ffmpeg.exe", APP_DIR / "ffmpeg.exe")
        copied += 1

    projects = []
    # older versions saved projects anywhere, often straight into the app folder
    for f in [*old.glob("*.pzmusic"), *old.glob("Saves/*.pzmusic")]:
        if f.parent.resolve() == SAVE_DIR.resolve():
            continue
        try:
            data = json.loads(f.read_text("utf-8"))
            for t in data.get("tracks", []):
                t["icon"] = local_cover(t.get("icon", ""))
        except (OSError, ValueError, AttributeError):
            continue
        text = json.dumps(data, indent=2)
        SAVE_DIR.mkdir(exist_ok=True)
        dst, n = SAVE_DIR / f.name, 1
        if f.stem.startswith("autosave"):
            dst = SAVE_DIR / f"imported {f.name}"  # don't clash with this copy's own auto-save
        stem = dst.stem
        while dst.exists() and dst.read_text("utf-8") != text:
            n += 1
            dst = SAVE_DIR / f"{stem} ({n}).pzmusic"
        dst.write_text(text, "utf-8")
        shutil.copystat(f, dst)  # keep the date, so the newest is still the newest
        projects.append(dst)
    return projects, copied


def load_templates():
    tpl = dict(DEFAULT_TEMPLATES)
    if TEMPLATE_FILE.exists():
        try:
            saved = json.loads(TEMPLATE_FILE.read_text("utf-8"))
        except (ValueError, OSError):
            saved = None
        if isinstance(saved, dict) and saved.get("_version") == TEMPLATE_VERSION:
            tpl.update({k: v for k, v in saved.items() if k in DEFAULT_TEMPLATES})
            return tpl
        # Outdated (or unreadable) template file: keep a backup and write fresh defaults.
        try:
            shutil.copy(TEMPLATE_FILE, TEMPLATE_FILE.with_name(TEMPLATE_FILE.name + ".bak"))
        except OSError:
            pass
    try:
        TEMPLATE_FILE.write_text(json.dumps({"_version": TEMPLATE_VERSION, **tpl}, indent=2), "utf-8")
    except OSError:
        pass
    return tpl


def slug(text):
    # Capitalise each word but keep existing capitals, so slug(slug(x)) == slug(x) ("MyAddon" stays "MyAddon").
    words = [w for w in re.split(r"[^A-Za-z0-9]+", text) if w]
    return "".join(w[:1].upper() + w[1:] for w in words) or "Track"


def clean(text):
    return re.sub(r"[,{}=]", "", text).strip()


def make_item_id(kind, modid, title, used):
    """Build an item type name that TrueMoozic's detector and spawn controller classify correctly.

    Cassettes must contain 'cassette'; vinyl records must START with 'Vinyl' (but not 'VinylAlbum').
    The kind therefore goes first, and the other kind's keyword is stripped from the title.
    """
    t = slug(title)[:28]
    other = "cassette" if kind == "Vinyl" else "vinyl"
    t = re.sub(other, "", t, flags=re.I) or "Track"
    base = kind + slug(modid)[:12] + t
    if base.startswith("VinylAlbum"):
        base = "VinylTM" + base[len("VinylAlbum"):]
    i, k = base, 2
    while i in used:
        i, k = f"{base}{k}", k + 1
    used.add(i)
    return i


def find_ffmpeg():
    local = APP_DIR / "ffmpeg.exe"
    if local.exists():
        return str(local)
    return shutil.which("ffmpeg")


def clean_title(text):
    """Remove what downloads from video sites add: '(Official Video)', '- Official Audio', '[video id]'."""
    t = str(text or "")
    if " " not in t:
        t = t.replace("_", " ")
    t = re.sub(r"\s*\[(?=[\w-]*[\d_-])[\w-]{11}\]\s*$", "", t)
    t = re.sub(VIDEO_LABEL, "", t, flags=re.I)
    t = re.sub(r"\s*(?:[-|\u2013\u2014]\s*)?\bofficial\s+(?:(?:music|lyrics?|hd)\s+)?(?:video|audio|visuali[sz]er)\b.*$", "", t, flags=re.I)
    t = re.sub(r"\s*[-|\u2013\u2014]\s*(?:music|lyrics?)\s+video\s*$", "", t, flags=re.I)
    return t.strip() or str(text or "").strip()


def clean_artist(text):
    """'Queen - Topic' and 'QueenVEVO' are channel names for 'Queen'."""
    return re.sub(r"\s*-\s*Topic$|\s*VEVO$|\s+Official$", "", str(text or ""), flags=re.I).strip()


def strip_artist(title, artist):
    """'SLIPKNOT - Duality' by Slipknot -> 'Duality' (also handles 'Duality - Slipknot')."""
    parts = re.split(r"\s+[-\u2013\u2014|:]\s+|\s*[\u2013\u2014|]\s*", str(title))
    if len(parts) < 2 or not _norm(artist):
        return title
    same = lambda x: _norm(clean_artist(x)) == _norm(artist)
    if same(parts[0]):
        return " - ".join(parts[1:]).strip() or title
    if same(parts[-1]):
        return " - ".join(parts[:-1]).strip() or title
    return title


def from_video_site(path, tags):
    names = f"{Path(path).stem} {tags.get('title', '')}"
    source = " ".join(tags.get(k, "") for k in ("comment", "purl", "description", "artist"))
    return (clean_title(names) != names.strip()
            or bool(re.search(r"youtu\.?be|yt-?dlp|- Topic\b|VEVO\b", source, re.I)))


def parse_name(path):
    stem = re.sub(r"^\d+[\s._-]+", "", path.stem)
    stem = clean_title(stem) or path.stem
    if " - " in stem:
        artist, title = stem.split(" - ", 1)
        return strip_artist(title.strip(), clean_artist(artist)), clean_artist(artist)
    return stem.strip(), ""


def make_icon_image(kind, seed):
    h = hashlib.md5(seed.encode()).digest()
    col = (70 + h[0] % 150, 70 + h[1] % 150, 70 + h[2] % 150, 255)
    dark = (35, 35, 35, 255)
    im = Image.new("RGBA", (32, 32), (0, 0, 0, 0))
    d = ImageDraw.Draw(im)
    if kind == "Vinyl":
        d.ellipse((2, 2, 29, 29), fill=(25, 25, 25, 255), outline=(0, 0, 0, 255))
        d.ellipse((10, 10, 21, 21), fill=col)
        d.ellipse((15, 15, 16, 16), fill=(0, 0, 0, 255))
    else:
        d.rectangle((2, 7, 29, 25), fill=col, outline=(0, 0, 0, 255))
        d.rectangle((6, 10, 25, 17), fill=(235, 235, 225, 255))
        d.ellipse((9, 12, 13, 16), fill=dark)
        d.ellipse((18, 12, 22, 16), fill=dark)
        d.rectangle((9, 20, 22, 25), fill=dark)
    return im


def make_icon(dst, kind, seed, custom=""):
    if custom and Path(custom).exists():
        ImageOps.fit(Image.open(custom).convert("RGBA"), (32, 32), Image.LANCZOS).save(dst)
        return
    make_icon_image(kind, seed).save(dst)


def make_collage(covers):
    """256x256 grid of album covers, up to 4x4. Returns None if there are none."""
    images, seen = [], set()
    for path in covers:
        try:
            data = Path(path).read_bytes()
            digest = hashlib.md5(data).digest()
            if digest not in seen:  # the same art only once
                seen.add(digest)
                images.append(Image.open(io.BytesIO(data)).convert("RGB"))
        except Exception:
            continue
        if len(images) == 16:
            break
    if not images:
        return None
    side = next(n for n in (1, 2, 3, 4) if n * n >= len(images))
    out = Image.new("RGB", (256, 256))
    edges = [round(i * 256 / side) for i in range(side + 1)]
    for i in range(side * side):  # repeat covers to fill any gaps
        x, y = i % side, i // side
        size = (edges[x + 1] - edges[x], edges[y + 1] - edges[y])
        out.paste(ImageOps.fit(images[i % len(images)], size, Image.LANCZOS), (edges[x], edges[y]))
    return out


def make_poster(dst, name, custom="", covers=()):
    if custom and Path(custom).exists():
        ImageOps.fit(Image.open(custom).convert("RGBA"), (256, 256), Image.LANCZOS).save(dst)
        return
    collage = make_collage(covers)
    if collage:
        collage.save(dst)
        return
    h = hashlib.md5(name.encode()).digest()
    im = Image.new("RGB", (256, 256), (30 + h[0] % 60, 30 + h[1] % 60, 30 + h[2] % 60))
    d = ImageDraw.Draw(im)
    d.ellipse((48, 48, 208, 208), fill=(20, 20, 20), outline=(200, 200, 200))
    d.ellipse((108, 108, 148, 148), fill=(180, 60, 60))
    d.text((12, 12), name[:34], fill=(235, 235, 235))
    im.save(dst)


# ---------------------------------------------------------------- tags and cover art
def strip_year(title):
    """'Song (1996)' -> 'Song'."""
    return re.sub(r"\s*[\(\[]\s*(?:19|20)\d{2}\s*[\)\]]\s*$", "", title).strip() or title


def album_key(name):
    return "alb::" + name.lower() if name else ""


def read_tags(ff, path):
    """Title/artist/album/etc. from the audio file's own tags (via ffmpeg, so no extra tools needed)."""
    tags = {}
    # MP3/M4A/FLAC keep tags on the file; OGG/Opus keep them on the audio stream, so read both.
    for extra in ([], ["-map_metadata", "0:s:a:0"]):
        try:
            r = subprocess.run([ff, "-v", "quiet", "-i", str(path), *extra, "-f", "ffmetadata", "-"],
                               capture_output=True, creationflags=NO_WINDOW, timeout=30)
        except Exception:
            continue
        for line in r.stdout.decode("utf-8", "ignore").splitlines()[1:]:
            if "=" in line and not line.startswith((";", "#", "[")):
                k, v = line.split("=", 1)
                v = re.sub(r"\\(.)", r"\1", v).strip()
                if v:
                    tags.setdefault(k.strip().lower(), v)
    return tags


def year_of(text):
    m = re.search(r"(?<!\d)(?:19|20)\d{2}(?!\d)", str(text or ""))
    return m.group(0) if m else ""


def earliest_year(*values):
    years = [y for y in map(year_of, values) if y]
    return min(years) if years else ""


def name_year(path):
    """Year written in the file name, as in 'Song (1996).mp3'."""
    m = re.search(r"[\(\[]\s*((?:19|20)\d{2})\s*[\)\]]\s*$", Path(path).stem)
    return m.group(1) if m else ""


def tag_year(tags):
    """Release year from the file's tags, or '' when the date there can't be trusted.

    Downloaders stamp files with the upload or download date, which is not when the song came out.
    """
    original = earliest_year(*(tags.get(k) for k in ("originaldate", "originalyear", "tdor", "tory")))
    if original:
        return original
    source = " ".join(tags.get(k, "") for k in ("comment", "purl", "description", "synopsis", "encoded_by"))
    downloaded = re.search(r"youtu\.?be|soundcloud|yt-?dlp|https?://\S*(?:watch|track)", source, re.I)
    dates = [d for d in (tags.get("date"), tags.get("year")) if d and not re.fullmatch(r"\d{8}", d.strip())]
    year = earliest_year(*dates)
    # A date of "this year" that nothing online backs up is most often just when the file was saved.
    if downloaded or year == str(time.localtime().tm_year):
        return ""
    return year


def album_year(songs, name):
    """An album is dated by its release, not by its oldest song."""
    dates = [a["year"] for t in songs for a in t.get("albums", []) if _norm(a["name"]) == _norm(name)]
    return earliest_year(*dates) or max((year_of(t["year"]) for t in songs), default="")


def song_key(artist, title):
    """Same artist and title = same song. None when there's no artist to be sure by."""
    return (_norm(artist), _norm(title)) if _norm(artist) and _norm(title) else None


def file_size(path):
    try:
        return Path(path).stat().st_size
    except OSError:
        return -1


def file_digest(path):
    try:
        return hashlib.md5(Path(path).read_bytes()).hexdigest()
    except OSError:
        return str(path)


def number_of(text):
    """'3/12' -> 3."""
    m = re.match(r"\s*(\d+)", str(text or ""))
    return int(m.group(1)) if m else 0


def save_square(src, dst, size=256):
    im = src if isinstance(src, Image.Image) else Image.open(src)
    ImageOps.fit(im.convert("RGB"), (size, size), Image.LANCZOS).save(dst, "JPEG", quality=90)


def _norm(text):
    text = re.sub(r"[\u0300-\u036f]", "", unicodedata.normalize("NFKD", str(text)))
    text = unicodedata.normalize("NFC", text).lower().replace("&", "and")
    return re.sub(r"[^\w]+", "", text).replace("_", "")


# Text in brackets (or after a dash) that describes the release rather than the song.
JUNK = r"(?:remaster|official|video|audio|lyric|visuali[sz]er|feat\.?|ft\.|featuring|radio edit|single version|album version|" \
       r"explicit|deluxe|expanded|anniversary|edition|bonus|mono|stereo|hq|hd|4k|from )"
VARIANTS = ("live", "remix", "karaoke", "instrumental", "acoustic", "cover", "demo", "tribute", "sped up", "slowed")


def tidy(text):
    """'Song (Remastered 2011)' -> 'Song'."""
    t = re.sub(r"\s*[\(\[][^\)\]]*\b" + JUNK + r"[^\)\]]*[\)\]]", "", str(text), flags=re.I)
    t = re.sub(r"\s+-\s+[^-]*\b(?:remaster(?:ed)?|radio edit|single version|album version)\b.*$", "", t, flags=re.I)
    t = re.sub(r"\s+(?:feat\.|ft\.|featuring)\s.*$", "", t, flags=re.I)
    return t.strip() or str(text).strip()


def clean_album(name):
    """Album name without edition wording, so different editions group together. Singles give ''."""
    name = str(name or "").strip()
    if re.search(r"(?:\s-\s|[\(\[])single[\)\]]?$", name, flags=re.I) or _norm(name) in ("", "unknownalbum", "unknown"):
        return ""
    return tidy(re.sub(r"\s-\sEP$", "", name, flags=re.I))


def artist_matches(want, got):
    def parts(a):
        out = re.split(r"\s*(?:,|;|/|&|\band\b|\bfeat\.?|\bft\.|\bfeaturing\b|\bx\b)\s*", a, flags=re.I)
        return {_norm(re.sub(r"^the\s+", "", p, flags=re.I)) for p in [a, *out]} - {""}
    return bool(parts(want) & parts(got))


def title_matches(want, got, fuzzy=False):
    a, b = _norm(tidy(want)), _norm(tidy(got))
    if a != b:
        # allow a small typo, but never a different number ('Part 1' is not 'Part 2')
        close = (fuzzy and len(a) >= 6 and re.findall(r"\d+", a) == re.findall(r"\d+", b)
                 and difflib.SequenceMatcher(None, a, b).ratio() >= 0.9)
        if not close:
            return False
    # don't accept a live/remix/karaoke version unless the file is one too
    return all(re.search(rf"\b{v}\b", got, re.I) is None or re.search(rf"\b{v}\b", want, re.I) for v in VARIANTS)


CANCEL = threading.Event()  # set by the Stop button


class Throttle:
    """Allow up to `count` requests in any `period` seconds, shared by all threads.

    Small batches go out at once; only big ones have to wait.
    """

    def __init__(self, count, period):
        self.count, self.period, self.sent, self.lock = count, period, [], threading.Lock()

    def wait(self):
        with self.lock:
            while True:
                now = time.monotonic()
                self.sent = [x for x in self.sent if now - x < self.period]
                if len(self.sent) < self.count:
                    self.sent.append(now)
                    return
                if CANCEL.wait(self.period - (now - self.sent[0])):
                    raise RuntimeError("stopped")


ITUNES_LIMIT = Throttle(20, 60.0)  # Apple allows about 20 searches a minute
MB_LIMIT = Throttle(1, 1.1)        # MusicBrainz allows 1 a second
DEEZER_LIMIT = Throttle(40, 5.0)   # Deezer allows 50 every 5 seconds
LOOKUP_THREADS = 4
USER_AGENT = "PZMusicAddonBuilder/1.1 (personal Project Zomboid mod tool)"
_json_cache = {}
_url_locks = {}


def http_bytes(url, timeout=10):
    with urllib.request.urlopen(urllib.request.Request(url, headers={"User-Agent": USER_AGENT}), timeout=timeout) as resp:
        return resp.read()


def get_json(url, limiter):
    with _url_locks.setdefault(url, threading.Lock()):  # never ask for the same thing twice at once
        return fetch_json(url, limiter)


def fetch_json(url, limiter):
    if url in _json_cache:
        return _json_cache[url]
    for attempt in range(3):
        limiter.wait()
        try:
            data = json.loads(http_bytes(url))
            _json_cache[url] = data
            return data
        except (OSError, ValueError) as ex:
            code = getattr(ex, "code", None)
            busy = code in (403, 429, 500, 502, 503, 504)
            if attempt == 2 or (code and not busy):
                raise
            if CANCEL.wait(10 * (attempt + 1) if busy else 2):
                raise


def itunes_search(artist, title):
    url = "https://itunes.apple.com/search?" + urllib.parse.urlencode(
        {"term": f"{artist} {tidy(title)}".strip(), "media": "music", "entity": "song", "limit": 50})
    return get_json(url, ITUNES_LIMIT).get("results", [])


def itunes_catalogue(artist):
    """Up to 200 of one artist's songs in a single request."""
    url = "https://itunes.apple.com/search?" + urllib.parse.urlencode(
        {"term": artist, "media": "music", "entity": "song", "attribute": "artistTerm", "limit": 200})
    return get_json(url, ITUNES_LIMIT).get("results", [])


def deezer_search(artist, title):
    """Second music database, used when iTunes has nothing. Results are shaped like iTunes ones."""
    def ask(url):
        data = get_json(url, DEEZER_LIMIT)
        if "error" in data:
            _json_cache.pop(url, None)
            raise RuntimeError("Deezer is busy")
        return data

    url = "https://api.deezer.com/search?" + urllib.parse.urlencode({"q": f"{artist} {tidy(title)}".strip(), "limit": 30})
    hits = [r for r in ask(url).get("data", [])
            if title_matches(title, r.get("title", ""), bool(artist))
            and (not artist or artist_matches(artist, r.get("artist", {}).get("name", "")))]
    albums, out = {}, []
    for r in hits:
        album_id = r.get("album", {}).get("id")
        if album_id not in albums:
            if len(albums) == 4:
                continue
            albums[album_id] = ask(f"https://api.deezer.com/album/{album_id}")
        album = albums[album_id]
        kind, name = album.get("record_type", ""), album.get("title", "")
        ids = [x.get("id") for x in album.get("tracks", {}).get("data", [])]
        out.append({
            "trackName": r.get("title", ""), "artistName": r.get("artist", {}).get("name", ""),
            "collectionName": f"{name} - Single" if kind == "single" else name,
            "collectionArtistName": "Various Artists" if kind.startswith("compil") else "",
            "releaseDate": album.get("release_date", ""), "trackCount": album.get("nb_tracks", 0),
            "trackNumber": ids.index(r.get("id")) + 1 if r.get("id") in ids else 0, "discNumber": 1,
            "artworkUrl100": album.get("cover_xl") or album.get("cover_big") or ""})
    return out


def musicbrainz_search(artist, title):
    q = lambda x: x.replace("\\", " ").replace('"', " ")
    query = f'recording:"{q(tidy(title))}" AND artist:"{q(artist)}"'
    url = "https://musicbrainz.org/ws/2/recording?" + urllib.parse.urlencode({"query": query, "fmt": "json", "limit": 25})
    return get_json(url, MB_LIMIT).get("recordings", [])


COMPILATION = r"greatest|best of|\bhits\b|collection|essential|anthology|ultimate|now that|playlist|classics|top \d+|\b\d0s\b"


def lookup_song(artist, title, shared_artist=False, swapping=True):
    """Best-effort artist / year / album candidates for one song.

    Returns {"artist", "year", "albums": [{"name", "year", "track", "disc", "art"}], "art", "failed"}.
    Albums are ordered best first: original studio releases before compilations.
    """
    info = {"artist": "", "year": "", "albums": [], "art": "", "failed": False}
    if not title:
        return info
    def matching(results, fuzzy=False):
        return [r for r in results
                if title_matches(title, r.get("trackName", ""), fuzzy and bool(artist))
                and (not artist or artist_matches(artist, r.get("artistName", "")))]

    def on_an_album(r):
        name = clean_album(r.get("collectionName", ""))
        return (bool(name) and r.get("trackCount", 0) > 3 and not re.search(COMPILATION, name, re.I)
                and r.get("collectionArtistName") != "Various Artists")

    def from_itunes(who):
        results = itunes_search(who, title)
        return matching(results) or matching(results, True)

    main = re.split(r"\s*(?:,|;|\s/\s|\bfeat\.?\s|\bft\.\s|\bfeaturing\b)\s*", artist, flags=re.I)[0]
    attempts = [lambda: from_itunes(artist), lambda: matching(deezer_search(main, title), True)]
    if artist:
        attempts.append(lambda: from_itunes(""))  # by title alone, still checking the artist
    hits, errors = [], 0
    try:
        # several songs by one artist: one catalogue request usually answers all of them
        if shared_artist and artist:
            hits = matching(itunes_catalogue(artist))
    except Exception:
        errors += 1
    for number, attempt in enumerate(attempts):
        if any(map(on_an_album, hits)) or (hits and number >= 2) or CANCEL.is_set():
            break
        try:
            hits = hits + attempt()
        except Exception:
            errors += 1
    info["failed"] = bool(errors) and not hits
    # With no artist to check against, only trust a title that a single artist has.
    if not artist and len({_norm(r.get("artistName", "")) for r in hits}) != 1:
        hits = []
    if hits:
        info["artist"] = artist or hits[0].get("artistName", "")
    albums, years = {}, []
    for r in hits:
        year = year_of(r.get("releaseDate"))
        years.append(year)
        art = re.sub(r"/\d+x\d+bb", "/600x600bb", r.get("artworkUrl100") or "")
        info["art"] = info["art"] or art
        raw = r.get("collectionName", "")
        name = clean_album(raw)
        if not name or 0 < r.get("trackCount", 0) <= 3:
            continue
        comp = _norm(r.get("collectionArtistName", "")) == "variousartists" or bool(re.search(COMPILATION, name, re.I))
        entry = {"name": name, "year": year, "track": r.get("trackNumber", 0), "disc": r.get("discNumber", 1),
                 "art": art, "comp": comp, "extra": raw != name}
        old = albums.get(_norm(name))
        if old is None or (old["extra"] and not entry["extra"]):
            albums[_norm(name)] = entry
    info["albums"] = sorted(albums.values(), key=lambda a: (a["comp"], a["year"] or "9999", a["extra"]))
    if info["albums"]:
        info["art"] = info["albums"][0]["art"] or info["art"]
    # MusicBrainz knows the date a recording was FIRST released, which beats a remaster date.
    who = artist or info["artist"]
    if who:
        try:
            for rec in musicbrainz_search(who, title):
                credit = " & ".join(c.get("name", "") for c in rec.get("artist-credit", []) if isinstance(c, dict))
                if title_matches(title, rec.get("title", "")) and artist_matches(who, credit):
                    years.append(year_of(rec.get("first-release-date")))
        except Exception:
            info["failed"] = True
    info["year"] = earliest_year(*years)
    # nothing at all: the file name may be 'Title - Artist' rather than 'Artist - Title'
    if not hits and artist and swapping and not info["failed"] and not CANCEL.is_set():
        other = lookup_song(title, artist, swapping=False)
        if other["albums"] or other["art"]:
            other["swapped"] = True
            return other
    return info


def cached_art(url):
    """Download artwork once. Returns a cached path or ''."""
    if not url:
        return ""
    COVER_DIR.mkdir(exist_ok=True)
    dst = COVER_DIR / ("web_" + hashlib.md5(url.encode("utf-8")).hexdigest() + ".jpg")
    if not dst.exists():
        try:
            tmp = dst.with_suffix(f".{threading.get_ident()}.jpg")
            save_square(Image.open(io.BytesIO(http_bytes(url))), tmp)
            tmp.replace(dst)
        except Exception:
            return ""
    return str(dst)


def find_cover(ff, file, artist, title, art_url="", force=False, video_rip=False):
    """Cover for one song: embedded art -> cover/folder image beside the file -> online.

    A video thumbnail (from a video download, or simply not square) is only used if nothing else is found.
    Returns (cached path or '', came_from_online).
    """
    COVER_DIR.mkdir(exist_ok=True)
    dst = COVER_DIR / (hashlib.md5(f"{file}|{artist}|{title}".encode("utf-8")).hexdigest() + ".jpg")
    thumbnail = None
    if ff and Path(file).suffix.lower() not in VIDEO_EXT:  # a video frame is not cover art
        tmp = dst.with_suffix(".tmp.jpg")
        try:
            r = subprocess.run([ff, "-y", "-v", "error", "-i", str(file), "-an", "-frames:v", "1", str(tmp)],
                               capture_output=True, creationflags=NO_WINDOW, timeout=60)
            if r.returncode == 0 and tmp.exists() and tmp.stat().st_size > 0:
                with Image.open(tmp) as im:
                    art = im.convert("RGB")
                if not video_rip and 0.9 <= art.width / art.height <= 1.1:
                    save_square(art, dst)
                    return str(dst), False
                thumbnail = art
        except Exception:
            pass
        finally:
            try:
                tmp.unlink()
            except OSError:
                pass
    try:
        names = {p.name.lower(): p for p in Path(file).parent.iterdir() if p.is_file()}
        for stem in ("cover", "folder", "front", "album", "albumart"):
            for ext in (".jpg", ".jpeg", ".png"):
                if stem + ext in names:
                    save_square(names[stem + ext], dst)
                    return str(dst), False
    except Exception:
        pass
    path = cached_art(art_url)
    if path:
        return path, True
    if thumbnail:
        save_square(thumbnail, dst)
        return str(dst), True  # replaceable by real album art later
    return "", False


def convert(ff, srcs, dst, quality, mono):
    layout = "mono" if mono else "stereo"
    cmd = [ff, "-y"]
    for s in srcs:
        cmd += ["-i", s]
    n = len(srcs)
    chain = "".join(f"[{i}:a]aresample=44100,aformat=sample_fmts=fltp:channel_layouts={layout}[a{i}];" for i in range(n))
    chain += "".join(f"[a{i}]" for i in range(n)) + f"concat=n={n}:v=0:a=1[out]"
    cmd += ["-filter_complex", chain, "-map", "[out]", "-map_metadata", "-1", "-c:a", "libvorbis", "-q:a", str(quality), str(dst)]
    res = subprocess.run(cmd, capture_output=True, creationflags=NO_WINDOW)
    if res.returncode != 0:
        raise RuntimeError(res.stderr.decode("utf-8", "ignore")[-400:])


def describe(intro, units, extra_tags="", limit=STEAM_DESC_LIMIT):
    """Workshop description listing what's in the pack, shortened step by step until it fits.

    units: [{"title", "artist", "album": bool, "year", "songs": [(artist, title)]}]
    """
    def unique(values):
        return sorted({v.strip() for v in values if v and v.strip()}, key=str.lower)

    artists = unique(a for u in units for a, _t in u["songs"])
    albums = [u for u in units if u["album"]]
    in_album = {song for u in albums for song in u["songs"]}
    singles = unique(f"{a} - {t}" if a else t for u in units for a, t in u["songs"] if (a, t) not in in_album)
    total = len({song for u in units for song in u["songs"]})
    tags = unique([*extra_tags.split(","), "True Moozic", "music", "cassette", "vinyl"])

    def album_line(u):
        year = f" ({u['year']})" if u["year"] else ""
        return f"{u['artist']} - {u['title']}{year}" if u["artist"] else f"{u['title']}{year}"

    def build(detail):
        out = [intro.strip(), "", f"Songs: {total}  |  Artists: {len(artists)}  |  Albums: {len(albums)}",
               "", "ARTISTS", ", ".join(artists)]
        if albums and detail >= 1:
            out += ["", "ALBUMS (vinyl)"]
            for u in sorted(albums, key=lambda u: album_line(u).lower()):
                out.append(album_line(u))
                if detail >= 3:
                    out += [f"  {n}. {t}" for n, (_a, t) in enumerate(u["songs"], 1)]
        if singles and detail >= 2:
            out += ["", "SINGLES (cassette)", *singles]
        out += ["", "Tags: " + ", ".join(tags)]
        return "\n".join(out).strip()

    for detail in (3, 2, 1, 0):
        text = build(detail)
        if len(text) <= limit:
            return text
    return text[:limit]


_convert_locks = {}


_index_lock = threading.Lock()


def _index_edit(src, name=None):
    """converted_songs/index.json remembers which saved copy belongs to which source file, at any quality."""
    path = OGG_DIR / "index.json"
    with _index_lock:
        try:
            index = json.loads(path.read_text("utf-8"))
        except (OSError, ValueError):
            index = {}
        if name is None:
            return index.get(src)
        if index.get(src) != name:
            index[src] = name
            OGG_DIR.mkdir(exist_ok=True)
            path.write_text(json.dumps(index), "utf-8")


def convert_cached(ff, srcs, dst, quality, mono, name):
    """Convert once and keep the .ogg. Any saved copy of the same source is reused, whatever quality it was made at,
    unless nothing has been saved for it yet."""
    stamp = "|".join(f"{s}|{Path(s).stat().st_size}|{Path(s).stat().st_mtime_ns}" for s in srcs)
    src = hashlib.md5(stamp.encode("utf-8")).hexdigest()
    key = hashlib.md5(f"{stamp}|{quality}|{mono}".encode("utf-8")).hexdigest()[:8]
    safe = re.sub(r'[<>:"/\\|?*\x00-\x1f]+', "", name).strip(" .")[:80] or "Track"
    with _convert_locks.setdefault(src, threading.Lock()):  # the same song is never converted twice at once
        exact = next(iter(OGG_DIR.glob(f"* [[]{key}[]].ogg")), None) if OGG_DIR.is_dir() else None
        other = OGG_DIR / (_index_edit(src) or "-")
        saved = exact or (other if other.is_file() else None)
        if not saved:
            OGG_DIR.mkdir(exist_ok=True)
            saved = OGG_DIR / f"{safe} [{key}].ogg"
            tmp = OGG_DIR / f"{key}.part.ogg"  # so a failed conversion is never kept
            convert(ff, srcs, tmp, quality, mono)
            tmp.replace(saved)
        _index_edit(src, saved.name)
    shutil.copyfile(saved, dst)


VIEWS = {
    "All songs": lambda t: True,
    "Vinyl albums": lambda t: t["kind"] == "Vinyl",
    "Cassettes": lambda t: t["kind"] == "Cassette",
    "Missing year": lambda t: not t["year"],
    "Missing album": lambda t: not t["album"],
    "Missing cover": lambda t: not t["icon"],
    "Not searched": lambda t: not t.get("looked_up"),
    "Duplicates": None,  # same artist and title; worked out from the whole list
}


HEADINGS = {"no": "#", "title": "Title", "artist": "Artist", "year": "Year", "kind": "Type", "album": "Album / playlist"}


class App:
    def __init__(self, root):
        self.root = root
        self.tpl = load_templates()
        self.tracks = {}
        self.headers = {}  # album_id -> the collapsible album row
        self.full = None   # the whole list's order while a search or filter is hiding some of it
        self._search_job = None
        self.project = None
        self.modid_touched = False
        self.thumbs = {}
        self.preview_img = None
        self.sort_state = (None, False)
        self._loading = False
        self._drag = None
        self.pending = 0  # background lookups still running
        self.history = []  # earlier copies of the song list, for Undo
        self.skipped = 0   # duplicates left out of the current import
        self.q = queue.Queue()
        self.defaults = {
            "name": "My Music Addon",
            "modid": "MyMusicAddon",
            "author": "",
            "desc": "Custom music for True Moozic",
            "name_fmt": "{kind} {artist} - {title}",
            "require": "\\" + TC_MOD_ID,
            "containers": "BedroomDresser,BedroomSideTable,WardrobeGeneric,CrateRandomJunk",
            "keywords": "",
            "chance": "0.3",
            "poster": "",
            "tags": "",
            "tc_folder": "",
            "tc_cassette": "",
            "tc_vinyl": "",
            "out": str(Path.home() / "Zomboid" / "Workshop"),
        }
        self.v = {k: tk.StringVar(value=d) for k, d in self.defaults.items()}
        self.v["name"].trace_add("write", self.sync_modid)
        self.quality = tk.StringVar(value="5")
        self.mono = tk.BooleanVar(value=False)
        self.auto_spawn = tk.BooleanVar(value=True)
        self.opts = {
            "covers": tk.BooleanVar(value=True),
            "online": tk.BooleanVar(value=True),
            "year": tk.BooleanVar(value=True),
            "year_name": tk.BooleanVar(value=True),
            "auto_sort": tk.BooleanVar(value=True),
            "folder_album": tk.BooleanVar(value=False),
            "singles_too": tk.BooleanVar(value=True),
            "no_dupes": tk.BooleanVar(value=True),
            "use_cover": tk.BooleanVar(value=False),
        }
        self.t_title = tk.StringVar()
        self.t_artist = tk.StringVar()
        self.t_kind = tk.StringVar(value="Cassette")
        self.t_album = tk.StringVar()
        self.t_year = tk.StringVar()
        self.t_file = tk.StringVar()
        self.panel_title = tk.StringVar(value="No song selected")
        self.t_title.trace_add("write", lambda *_: self.live_edit("title", self.t_title))
        self.t_artist.trace_add("write", lambda *_: self.live_edit("artist", self.t_artist))
        self.t_year.trace_add("write", lambda *_: self.live_edit("year", self.t_year))
        self.t_kind.trace_add("write", lambda *_: self.apply_kind())
        self.dark = tk.BooleanVar(value=True)
        self.progress = tk.DoubleVar()
        self.status = tk.StringVar(value="Add songs to begin" + ("" if HAS_DND else " (pip install tkinterdnd2 for drag and drop)"))
        self.apply_theme()
        self.build_menu()
        self.build_ui()
        self.build_shortcuts()
        self.keep_previous_autosave()
        self.saved_state = self.state_text()
        self.autosaved_state = self.saved_state
        self.root.protocol("WM_DELETE_WINDOW", self.on_close)
        self.root.after(60000, self.autosave)
        self.set_title()
        self.find_true_moozic()
        self.root.after(150, self.poll)
        if getattr(sys, "frozen", False) and GITHUB_REPO:  # only the released .exe updates itself
            try:
                Path(sys.executable).with_suffix(".old").unlink(missing_ok=True)
            except OSError:
                pass
            self.root.after(1500, self.check_for_update)

    def apply_theme(self):
        if HAS_THEME:
            sv_ttk.set_theme("dark" if self.dark.get() else "light")
        else:
            try:
                ttk.Style().theme_use("clam")
            except tk.TclError:
                pass
        st = ttk.Style()
        st.configure("Treeview", rowheight=36)
        self.hint_fg = "#8b8b93" if self.dark.get() else "#6a6a72"
        st.map("TEntry", foreground=[("disabled", self.hint_fg)])
        self.f_head = tkfont.Font(font="TkDefaultFont")
        self.f_head.configure(weight="bold", size=abs(self.f_head.cget("size")) + 1)
        self.accent = "Accent.TButton" if HAS_THEME else "TButton"
        self.recolor_hints(self.root)
        if hasattr(self, "tree"):
            a, b = ("#26344b", "#322a49") if self.dark.get() else ("#dde8f8", "#eae1f6")
            self.tree.tag_configure("alb0", background=a)
            self.tree.tag_configure("alb1", background=b)
            self.f_album = tkfont.Font(font="TkDefaultFont")
            self.f_album.configure(weight="bold")
            self.tree.tag_configure("head", font=self.f_album)
        if hasattr(self, "spawn_entries"):
            self.toggle_spawn()
        if hasattr(self, "desc_box"):  # plain Tk widget, so it has to be coloured by hand
            bg, fg = ("#262626", "#f0f0f0") if self.dark.get() else ("#ffffff", "#1a1a1a")
            self.desc_box.configure(bg=bg, fg=fg, insertbackground=fg)

    def recolor_hints(self, widget):
        for w in widget.winfo_children():
            if w.winfo_class() == "TLabel" and str(w.cget("style")) == "Hint.TLabel":
                w.configure(foreground=self.hint_fg)
            self.recolor_hints(w)

    def set_title(self):
        name = self.project.name if self.project else "unsaved project"
        self.root.title(f"True Moozic Addon Builder (Build 42) - {name}")

    def build_menu(self):
        bar = tk.Menu(self.root)
        m = tk.Menu(bar, tearoff=0)
        m.add_command(label="New", command=self.new_project)
        m.add_command(label="Open project...", command=self.open_project)
        m.add_command(label="Save", command=self.save_project)
        m.add_command(label="Save as...", command=lambda: self.save_project(True))
        m.add_command(label="Import from an older folder...", command=self.import_old)
        m.add_separator()
        m.add_command(label="Open Saves folder", command=lambda: (SAVE_DIR.mkdir(exist_ok=True), self.open_folder(SAVE_DIR)))
        m.add_command(label="Open output folder", command=lambda: self.open_folder(self.v["out"].get()))
        bar.add_cascade(label="Project", menu=m)
        v = tk.Menu(bar, tearoff=0)
        v.add_checkbutton(label="Dark theme", variable=self.dark, command=self.apply_theme)
        bar.add_cascade(label="View", menu=v)
        h = tk.Menu(bar, tearoff=0)
        h.add_command(label="Shortcuts and tips", command=lambda: messagebox.showinfo(
            "Shortcuts and tips",
            "Double-click or Space: play the song\nRight-click: actions for the selected songs\n"
            "Ctrl+A: select everything shown\nCtrl+Z: undo\nDelete: remove\nCtrl+F: search\n"
            "Esc: clear search and filters\nCtrl+S / Ctrl+O: save / open\n\n"
            "Click a column title to sort. Drag rows to reorder."))
        h.add_command(label="Check for updates", command=lambda: self.check_for_update(True))
        h.add_command(label=f"Version: {APP_VERSION}", state="disabled")
        bar.add_cascade(label="Help", menu=h)
        self.root.config(menu=bar)
        self.root.bind("<Control-s>", lambda _e: self.save_project())
        self.root.bind("<Control-o>", lambda _e: self.open_project())

    # ------------------------------------------------------------------ UI
    def build_ui(self):
        self.root.geometry("1120x760")
        self.root.minsize(1000, 660)
        self.build_bottom()  # packed to the bottom first so it never gets clipped
        body = ttk.Frame(self.root, padding=(16, 12, 16, 0))
        body.pack(fill="both", expand=True)
        nb = ttk.Notebook(body)
        self.notebook = nb
        nb.pack(fill="both", expand=True)
        songs = ttk.Frame(nb, padding=14)
        addon = ttk.Frame(nb, padding=22)
        spawn = ttk.Frame(nb, padding=22)
        nb.add(songs, text="Songs")
        nb.add(addon, text="Addon info")
        about = ttk.Frame(nb, padding=22)
        nb.add(about, text="Description")
        nb.add(spawn, text="Spawning and icons")
        self.build_songs_tab(songs)
        self.build_addon_tab(addon)
        self.build_description(about)
        self.build_spawn_tab(spawn)
        self.auto_spawn.trace_add("write", lambda *_: self.toggle_spawn())
        self.toggle_spawn()
        self.update_empty()
        self.on_select()
        self.apply_theme()
        self.recolor_hints(self.root)

    def form_row(self, parent, row, label, var, browse=None, extra=None, ncols=2):
        # ncols = grid columns to the right of the label; the entry fills whatever the buttons don't use.
        parent.columnconfigure(0, minsize=150)
        ttk.Label(parent, text=label).grid(row=row, column=0, sticky="w", padx=(0, 18), pady=6)
        e = ttk.Entry(parent, textvariable=var)
        e.grid(row=row, column=1, columnspan=ncols - (1 if browse else 0) - (1 if extra else 0), sticky="we", pady=6)
        if browse:
            ttk.Button(parent, text="Browse", command=browse).grid(row=row, column=ncols - (1 if extra else 0), padx=(8, 0))
        if extra:
            ttk.Button(parent, text=extra[0], command=extra[1]).grid(row=row, column=ncols, padx=(8, 0))
        return e

    def build_songs_tab(self, parent):
        parent.columnconfigure(0, weight=1)
        parent.rowconfigure(1, weight=1)

        # ---- top bar
        bar = ttk.Frame(parent)
        bar.grid(row=0, column=0, columnspan=2, sticky="we", pady=(0, 10))
        ttk.Button(bar, text="+  Add songs", style=self.accent, command=self.add_dialog).pack(side="left")
        ttk.Button(bar, text="+  Add folder", command=self.add_folder).pack(side="left", padx=8)
        mb = ttk.Menubutton(bar, text="Import options")
        menu = tk.Menu(mb, tearoff=0)
        for key, text in (("covers", "Find cover art automatically"),
                          ("online", "Search online for album, year and cover art"),
                          ("auto_sort", "Auto-sort: albums become vinyl, singles become cassettes"),
                          ("singles_too", "Albums also get a cassette single for each song"),
                          ("year_name", "Add the year to item names"),
                          ("year", "Remove (year) from song titles"),
                          ("folder_album", "Make each folder one album / playlist"),
                          ("no_dupes", "Skip duplicate songs")):
            menu.add_checkbutton(label=text, variable=self.opts[key])
        mb["menu"] = menu
        mb.pack(side="left")
        ttk.Button(bar, text="Detect and sort", command=self.redetect).pack(side="left", padx=8)
        ttk.Button(bar, text="Search unsearched", command=self.search_unsearched).pack(side="left", padx=(0, 8))
        self.stop_btn = ttk.Button(bar, text="Stop", command=self.stop_lookup)
        self.stop_btn.pack(side="left")
        self.stop_btn.state(["disabled"])
        ttk.Button(bar, text="Undo", command=self.undo).pack(side="right")

        # ---- song list
        left = ttk.Frame(parent)
        left.grid(row=1, column=0, sticky="nsew")
        find = ttk.Frame(left)
        find.pack(fill="x", pady=(0, 8))
        self.search = tk.StringVar()
        self.view = tk.StringVar(value="All songs")
        self.count_text = tk.StringVar()
        ttk.Label(find, text="Search").pack(side="left")
        ttk.Entry(find, textvariable=self.search, width=18).pack(side="left", padx=(8, 6))
        ttk.Button(find, text="Clear", command=self.show_all).pack(side="left")
        ttk.Label(find, text="Show").pack(side="left", padx=(16, 8))
        box = ttk.Combobox(find, textvariable=self.view, values=list(VIEWS), state="readonly", width=15)
        box.pack(side="left")
        box.bind("<<ComboboxSelected>>", lambda _e: self.apply_filter())
        self.artist_filter = tk.StringVar(value="All artists")
        self.c_artists = ttk.Combobox(find, textvariable=self.artist_filter, values=["All artists"], state="readonly", width=18)
        self.c_artists.pack(side="left", padx=(8, 0))
        self.c_artists.bind("<<ComboboxSelected>>", lambda _e: self.apply_filter())
        self.search_entry = find.winfo_children()[1]
        ttk.Label(left, textvariable=self.count_text, style="Hint.TLabel").pack(side="bottom", anchor="w", pady=(6, 0))
        self.search.trace_add("write", lambda *_: self.queue_filter())
        wrap = ttk.Frame(left)
        wrap.pack(fill="both", expand=True)
        cols = tuple(HEADINGS)
        self.tree = ttk.Treeview(wrap, columns=cols, show="tree headings", selectmode="extended")
        self.tree.heading("#0", text="Cover", anchor="center")
        self.tree.column("#0", width=92, minwidth=92, stretch=False, anchor="center")
        for c, w, stretch in zip(cols, (36, 220, 150, 52, 74, 160), (False, True, True, False, False, True)):
            self.tree.heading(c, text=HEADINGS[c], anchor="w", command=(lambda c=c: self.sort_by(c)) if c != "no" else "")
            self.tree.column(c, width=w, minwidth=36, anchor="w", stretch=stretch)
        sb = ttk.Scrollbar(wrap, orient="vertical", command=self.tree.yview)
        self.tree.configure(yscrollcommand=sb.set)
        sb.pack(side="right", fill="y")
        self.tree.pack(side="left", fill="both", expand=True)
        self.tree.bind("<<TreeviewSelect>>", self.on_select)
        self.tree.bind("<ButtonPress-1>", self.drag_start, add="+")
        self.tree.bind("<B1-Motion>", self.drag_move)
        self.tree.bind("<ButtonRelease-1>", lambda _e: self.drag_end())
        self.tree.bind("<Delete>", lambda _e: self.remove())
        self.tree.bind("<Double-1>", self.double_click)
        self.tree.bind("<space>", lambda _e: (self.play(), "break")[1])
        self.tree.bind("<Control-a>", lambda _e: (self.tree.selection_set(self.tree.get_children()), "break")[1])
        self.empty_lbl = ttk.Label(wrap, text="Drop audio files or folders here,\nor press  + Add songs.\n\n"
                                              "Titles, artists and cover art are filled in for you.",
                                   style="Hint.TLabel", justify="center")
        if HAS_DND:
            for w in (self.tree, self.empty_lbl):
                w.drop_target_register(DND_FILES)
                w.dnd_bind("<<Drop>>", lambda e: self.add_paths(self.root.tk.splitlist(e.data)))

        tools = ttk.Frame(left)
        tools.pack(fill="x", pady=(10, 0))
        ttk.Button(tools, text="Move up", command=lambda: self.move(-1)).pack(side="left")
        ttk.Button(tools, text="Move down", command=lambda: self.move(1)).pack(side="left", padx=8)
        self.fold_btn = ttk.Button(tools, text="Collapse albums", command=self.toggle_albums)
        self.fold_btn.pack(side="left")
        ttk.Button(tools, text="Clear all", command=self.clear_all).pack(side="right")
        ttk.Button(tools, text="Remove selected", command=self.remove).pack(side="right", padx=8)

        # ---- details panel
        right = ttk.Frame(parent, padding=(18, 0, 0, 0), width=310)
        right.grid(row=1, column=1, sticky="ns")
        right.grid_propagate(False)
        right.columnconfigure(0, weight=1)
        ttk.Label(right, textvariable=self.panel_title, font=self.f_head).grid(row=0, column=0, sticky="w")
        self.cover_lbl = ttk.Label(right, anchor="center")
        self.cover_lbl.grid(row=1, column=0, pady=(10, 6))
        cbar = ttk.Frame(right)
        cbar.grid(row=2, column=0, sticky="we")
        cbar.columnconfigure((0, 1, 2), weight=1, uniform="c")
        self.cover_btns = [
            ttk.Button(cbar, text="Find cover", command=self.find_selected_covers),
            ttk.Button(cbar, text="Choose...", command=self.choose_cover),
            ttk.Button(cbar, text="Remove", command=self.clear_cover),
        ]
        for i, b in enumerate(self.cover_btns):
            b.grid(row=0, column=i, sticky="we", padx=(0 if i == 0 else 3, 0))
        ttk.Label(right, text="Title").grid(row=3, column=0, sticky="w", pady=(14, 2))
        self.e_title = ttk.Entry(right, textvariable=self.t_title)
        self.e_title.grid(row=4, column=0, sticky="we")
        ttk.Label(right, text="Artist").grid(row=5, column=0, sticky="w", pady=(10, 2))
        self.e_artist = ttk.Entry(right, textvariable=self.t_artist)
        self.e_artist.grid(row=6, column=0, sticky="we")
        ttk.Label(right, text="Type").grid(row=7, column=0, sticky="w", pady=(10, 2))
        kinds = ttk.Frame(right)
        kinds.grid(row=8, column=0, sticky="we")
        self.r_kinds = [ttk.Radiobutton(kinds, text=k, value=k, variable=self.t_kind) for k in ("Cassette", "Vinyl")]
        for i, r in enumerate(self.r_kinds):
            r.pack(side="left", padx=(0, 14))
        self.e_year = ttk.Entry(kinds, textvariable=self.t_year, width=6)
        self.e_year.pack(side="right")
        ttk.Label(kinds, text="Year").pack(side="right", padx=(0, 6))
        ttk.Label(right, text="Album / playlist (optional)").grid(row=9, column=0, sticky="w", pady=(10, 2))
        self.c_album = ttk.Combobox(right, textvariable=self.t_album)
        self.c_album.grid(row=10, column=0, sticky="we")
        for ev in ("<Return>", "<FocusOut>", "<<ComboboxSelected>>"):
            self.c_album.bind(ev, lambda _e: self.apply_album(), add="+")
        ttk.Label(right, style="Hint.TLabel", wraplength=280, justify="left",
                  text="Songs with the same album name are merged into ONE item that plays them in order. "
                       "Leave empty to make a separate item per song.").grid(row=11, column=0, sticky="w", pady=(4, 0))
        ttk.Label(right, textvariable=self.t_file, style="Hint.TLabel", wraplength=280, justify="left").grid(row=12, column=0, sticky="w", pady=(14, 0))
        self.panel_widgets = self.cover_btns + self.r_kinds + [self.e_title, self.e_artist, self.e_year, self.c_album]

    def build_addon_tab(self, parent):
        form = ttk.Frame(parent)
        form.pack(fill="x", anchor="n")
        form.columnconfigure(1, weight=1)
        self.form_row(form, 0, "Addon name", self.v["name"])
        e = self.form_row(form, 1, "Mod ID", self.v["modid"])
        e.bind("<Key>", lambda _e: setattr(self, "modid_touched", True))
        self.form_row(form, 2, "Author", self.v["author"])
        self.form_row(form, 3, "Short intro", self.v["desc"])
        self.form_row(form, 4, "Requires", self.v["require"])
        ttk.Label(form, text="The True Moozic mod ID. Leave this as it is unless the mod is renamed.",
                  style="Hint.TLabel").grid(row=5, column=1, sticky="w")
        ttk.Separator(form).grid(row=6, column=0, columnspan=3, sticky="we", pady=8)
        self.form_row(form, 7, "Poster image", self.v["poster"], browse=self.pick_poster)
        self.form_row(form, 8, "Output folder", self.v["out"], browse=self.pick_out)
        self.form_row(form, 9, "Item name format", self.v["name_fmt"])
        ttk.Label(form, text="Leave Poster image empty for a collage of your album covers.", style="Hint.TLabel").grid(row=11, column=1, sticky="w", pady=(8, 0))
        ttk.Label(form, wraplength=760, justify="left", text="In-game item name. Use {artist}, {title}, {year} and {kind} (Cassette or Vinyl). "
                             "Example: {kind} {artist} - {title} ({year})",
                  style="Hint.TLabel").grid(row=10, column=1, sticky="w")

    def build_description(self, parent):
        head = ttk.Frame(parent)
        head.pack(fill="x")
        ttk.Label(head, text="Workshop description", font=self.f_head).pack(side="left")
        ttk.Button(head, text="Copy", command=self.copy_description).pack(side="right")
        ttk.Button(head, text="Generate from songs", command=self.generate_description).pack(side="right", padx=8)
        self.desc_count = tk.StringVar(value="Leave empty to generate it when you build.")
        ttk.Label(parent, textvariable=self.desc_count, style="Hint.TLabel").pack(anchor="w", pady=(4, 6))
        tags = ttk.Frame(parent)
        tags.pack(fill="x", pady=(0, 6))
        tags.columnconfigure(1, weight=1)
        self.form_row(tags, 0, "Extra search tags", self.v["tags"])
        wrap = ttk.Frame(parent)
        wrap.pack(fill="both", expand=True)
        self.desc_box = tk.Text(wrap, height=10, wrap="word", font="TkDefaultFont", undo=True, relief="flat", padx=8, pady=8)
        sb = ttk.Scrollbar(wrap, orient="vertical", command=self.desc_box.yview)
        self.desc_box.configure(yscrollcommand=sb.set)
        sb.pack(side="right", fill="y")
        self.desc_box.pack(side="left", fill="both", expand=True)
        self.desc_box.bind("<KeyRelease>", lambda _e: self.count_description())

    def long_description(self):
        return self.desc_box.get("1.0", "end").strip()

    def set_description(self, text):
        self.desc_box.delete("1.0", "end")
        self.desc_box.insert("1.0", text)
        self.count_description()

    def count_description(self):
        n = len(self.long_description())
        note = " - too long for Steam, it will be cut off" if n > STEAM_DESC_LIMIT else ""
        self.desc_count.set(f"{n} of {STEAM_DESC_LIMIT} characters{note}" if n else "Leave empty to generate it when you build.")

    def description_units(self):
        groups = {}
        for i in self.rows():
            t = self.tracks[i]
            groups.setdefault(t["album_id"] or i, []).append(t)
        units = []
        for songs in groups.values():
            album = bool(songs[0]["album_id"]) and len(songs) > 1
            artists = {t["artist"] for t in songs if t["artist"]}
            units.append({"title": songs[0]["album"] if album else songs[0]["title"], "album": album,
                          "artist": artists.pop() if len(artists) == 1 else "Various Artists" if artists else "",
                          "year": album_year(songs, songs[0]["album"]) if album else songs[0]["year"],
                          "songs": [(t["artist"], t["title"]) for t in songs]})
        return units

    def generate_description(self):
        if not self.tracks:
            messagebox.showinfo("No songs", "Add some songs first.")
            return
        if self.long_description() and not messagebox.askyesno("Description", "Replace the current description?"):
            return
        self.set_description(describe(self.v["desc"].get(), self.description_units(), self.v["tags"].get()))

    def copy_description(self):
        self.root.clipboard_clear()
        self.root.clipboard_append(self.long_description())
        self.status.set("Description copied")

    # ---- shortcuts and right-click menu
    def build_shortcuts(self):
        self.root.bind("<Control-f>", lambda _e: (self.notebook.select(0), self.search_entry.focus_set()))
        self.root.bind("<Escape>", lambda _e: self.show_all())
        self.tree.bind("<Control-z>", lambda _e: self.undo())
        self.menu = tk.Menu(self.root, tearoff=0)
        for label, command in (("Play", self.play),
                               (None, None),
                               ("Make vinyl", lambda: self.t_kind.set("Vinyl")),
                               ("Make cassette", lambda: self.t_kind.set("Cassette")),
                               ("Put in album...", self.ask_album),
                               (None, None),
                               ("Detect and sort", self.redetect),
                               ("Find cover", self.find_selected_covers),
                               ("Open file location", self.open_location),
                               (None, None),
                               ("Remove", self.remove)):
            if label:
                self.menu.add_command(label=label, command=command)
            else:
                self.menu.add_separator()
        self.tree.bind("<Button-3>", self.popup)

    def popup(self, e):
        item = self.tree.identify_row(e.y)
        if not item:
            return
        if item not in self.tree.selection():
            self.tree.selection_set(item)
        self.on_select()
        self.menu.tk_popup(e.x_root, e.y_root)

    def ask_album(self):
        if not self.selected():
            return
        name = simpledialog.askstring("Album", "Album name (leave empty to remove from the album):",
                                      initialvalue=self.t_album.get(), parent=self.root)
        if name is not None:
            self.t_album.set(name)
            self.apply_album()

    def open_folder(self, path):
        path = Path(path)
        if not path.is_dir():
            messagebox.showinfo("Folder", f"{path} doesn't exist yet.")
        elif sys.platform == "win32":
            os.startfile(path)
        else:
            subprocess.Popen(["open" if sys.platform == "darwin" else "xdg-open", str(path)])

    def open_location(self):
        sel = self.selected()
        if sel:
            self.open_folder(Path(self.tracks[sel[0]]["file"]).parent)

    # ---- auto-save and unsaved changes
    def project_data(self):
        return {
            "version": 1,
            "settings": {k: v.get() for k, v in self.v.items()},
            "options": {k: v.get() for k, v in self.opts.items()},
            "quality": self.quality.get(),
            "mono": self.mono.get(),
            "auto_spawn": self.auto_spawn.get(),
            "description": self.long_description(),
            "tracks": [self.tracks[i] for i in self.rows()],
        }

    def state_text(self):
        data = self.project_data()
        data["tracks"] = [{k: t.get(k) for k in ("file", "title", "artist", "year", "kind", "album", "icon")}
                          for t in data["tracks"]]
        data["settings"].pop("tc_folder"), data["settings"].pop("tc_cassette"), data["settings"].pop("tc_vinyl")
        return json.dumps(data, sort_keys=True)

    def keep_previous_autosave(self):
        try:
            if AUTOSAVE.exists():
                AUTOSAVE.replace(AUTOSAVE.with_name("autosave_previous.pzmusic"))
        except OSError:
            pass

    def autosave(self):
        try:
            state = self.state_text()
            if self.tracks and state != self.autosaved_state:
                SAVE_DIR.mkdir(exist_ok=True)
                AUTOSAVE.write_text(json.dumps(self.project_data(), indent=2), "utf-8")
                self.autosaved_state = state
        except OSError as ex:
            self.status.set(f"Auto-save failed: {ex}")
        self.root.after(60000, self.autosave)

    def on_close(self):
        if self.tracks and self.state_text() != self.saved_state:
            answer = messagebox.askyesnocancel("Unsaved changes", "Save the project before closing?")
            if answer is None or (answer and not self.save_project()):
                return
        self.root.destroy()

    def build_spawn_tab(self, parent):
        ttk.Checkbutton(parent, variable=self.auto_spawn,
                        text="Let True Moozic spawn my songs automatically").pack(anchor="w")
        ttk.Label(parent, style="Hint.TLabel", justify="left", wraplength=780,
                  text="Recommended. True Moozic finds addon cassettes and vinyl by name and adds them to loot "
                       "tables, with a spawn rate you can set per addon in the sandbox options. "
                       "Turn this off to write your own spawn script using the fields below.",
                  ).pack(anchor="w", pady=(2, 14))
        manual = ttk.Frame(parent)
        manual.pack(fill="x")
        manual.columnconfigure(1, weight=1)
        self.spawn_entries = [
            self.form_row(manual, 0, "Containers", self.v["containers"]),
            self.form_row(manual, 1, "Keywords", self.v["keywords"]),
            self.form_row(manual, 2, "Spawn chance", self.v["chance"]),
        ]
        ttk.Separator(parent).pack(fill="x", pady=18)
        ttk.Label(parent, text="Icons", font=self.f_head).pack(anchor="w")
        ttk.Checkbutton(parent, variable=self.opts["use_cover"],
                        text="Use each song's cover art as its item icon").pack(anchor="w", pady=(6, 0))
        ttk.Label(parent, style="Hint.TLabel", justify="left", wraplength=780,
                  text="Songs without cover art use the True Moozic icons below if set, otherwise a simple generated icon. "
                       "Point this at the True Moozic mod folder to reuse its tape and vinyl icons.",
                  ).pack(anchor="w", pady=(2, 8))
        icons = ttk.Frame(parent)
        icons.pack(fill="x")
        icons.columnconfigure(1, weight=1)
        self.form_row(icons, 0, "True Moozic folder", self.v["tc_folder"], browse=self.pick_tc, extra=("Detect icons", self.detect_icons), ncols=3)
        self.form_row(icons, 1, "Cassette icons", self.v["tc_cassette"], ncols=3)
        self.form_row(icons, 2, "Vinyl icons", self.v["tc_vinyl"], ncols=3)

    def build_bottom(self):
        bot = ttk.Frame(self.root, padding=(16, 10, 16, 12))
        bot.pack(side="bottom", fill="x")
        ttk.Label(bot, text="OGG quality").pack(side="left")
        ttk.Spinbox(bot, from_=0, to=10, textvariable=self.quality, width=4).pack(side="left", padx=(8, 12))
        ttk.Checkbutton(bot, text="Mono", variable=self.mono).pack(side="left")
        self.build_btn = ttk.Button(bot, text="Build addon", style=self.accent, command=self.build)
        self.build_btn.pack(side="right")
        ttk.Button(bot, text="Save project", command=self.save_project).pack(side="right", padx=8)
        status = ttk.Label(self.root, textvariable=self.status, style="Hint.TLabel", padding=(16, 0, 16, 0))
        status.pack(side="bottom", anchor="w")
        bar = ttk.Progressbar(self.root, variable=self.progress, maximum=100)

        def show_progress(*_):
            if self.progress.get() <= 0:
                bar.pack_forget()
            elif not bar.winfo_manager():
                bar.pack(side="bottom", fill="x", padx=16, pady=(0, 4), before=status)

        self.progress.trace_add("write", show_progress)

    def toggle_spawn(self):
        off = self.auto_spawn.get()
        for e in getattr(self, "spawn_entries", []):
            e.configure(state="disabled" if off else "normal", foreground=self.hint_fg if off else "")
            for lbl in e.master.grid_slaves(row=e.grid_info()["row"], column=0):
                lbl.configure(foreground=self.hint_fg if off else "")

    def update_empty(self):
        lbl = getattr(self, "empty_lbl", None)
        if lbl is None:
            return
        if self.tree.get_children():
            lbl.place_forget()
        else:
            lbl.place(relx=0.5, rely=0.45, anchor="center")

    def sync_modid(self, *_):
        if not self.modid_touched:
            self.v["modid"].set(slug(self.v["name"].get()))

    def pick_poster(self):
        p = filedialog.askopenfilename(filetypes=[("Images", "*.png *.jpg *.jpeg")])
        if p:
            self.v["poster"].set(p)

    def pick_out(self):
        p = filedialog.askdirectory()
        if p:
            self.v["out"].set(p)

    def pick_tc(self):
        start = next((d for d in steam_workshop_dirs() if Path(d).exists()), None)
        p = filedialog.askdirectory(initialdir=start)
        if p:
            self.v["tc_folder"].set(p)
            self.detect_icons()

    def find_true_moozic(self):
        """Fill in the True Moozic folder and its icons from the Steam workshop, if they're not set."""
        if self.v["tc_folder"].get().strip():
            return
        for workshop in map(Path, steam_workshop_dirs()):
            for info in workshop.glob("*/mods/*/**/mod.info"):
                try:
                    text = info.read_text("utf-8", "ignore")
                except OSError:
                    continue
                if re.search(rf"^id\s*=\s*\\?{TC_MOD_ID}\s*$", text, re.M):
                    folder = info.parent.parent if info.parent.name.startswith(("42", "common")) else info.parent
                    self.v["tc_folder"].set(str(folder))
                    self.detect_icons(quiet=True)
                    return

    def detect_icons(self, quiet=False):
        root = Path(self.v["tc_folder"].get().strip())
        if not root.is_dir():
            messagebox.showwarning("True Moozic folder", "Pick the True Moozic B42 mod folder first.")
            return
        skip = ("walkman", "boombox", "player", "radio", "battery", "tsar", "case")
        found = {"cassette": set(), "vinyl": set()}
        for f in root.rglob("Item_*.png"):
            name = f.stem[5:]
            low = name.lower()
            if any(k in low for k in skip):
                continue
            if "tape" in low or "cassette" in low:
                found["cassette"].add(name)
            elif "vinyl" in low or "record" in low:
                found["vinyl"].add(name)
        for kind, names in found.items():
            self.v["tc_" + kind].set(",".join(sorted(names)))
        self.status.set(f"Found {len(found['cassette'])} cassette and {len(found['vinyl'])} vinyl icon(s)")
        if not quiet and not any(found.values()):
            messagebox.showinfo("No icons found", "No tape or vinyl icons found there. Type the icon names into the fields manually.")

    # ------------------------------------------------------------------ song list
    def thumb_for(self, t, size=30):
        path = t.get("icon", "")
        key = (path, size) if path and Path(path).exists() else ("ph", t["kind"], size)
        if key not in self.thumbs:
            if key[0] == "ph":
                im = make_icon_image(t["kind"], t["kind"]).resize((size, size), Image.NEAREST)
            else:
                try:
                    im = ImageOps.fit(Image.open(path).convert("RGBA"), (size, size), Image.LANCZOS)
                except Exception:
                    im = make_icon_image(t["kind"], t["kind"]).resize((size, size), Image.NEAREST)
            self.thumbs[key] = ImageTk.PhotoImage(im)
        return self.thumbs[key]

    def insert_track(self, t):
        for k, d in (("icon", ""), ("album", ""), ("album_id", ""), ("kind", "Cassette"), ("artist", ""), ("year", ""), ("id", "t" + uuid.uuid4().hex[:10])):
            t.setdefault(k, d)
        iid = self.tree.insert("", "end", text="", image=self.thumb_for(t), values=("", "", "", "", "", ""))
        self.tracks[iid] = t
        if self.full is not None:
            self.full.append(iid)
        self.update_empty()
        return iid

    def rows(self):
        """Every song row in list order, including ones a search is hiding."""
        if self.full is not None:
            return [i for i in self.full if i in self.tracks]
        out = []
        for item in self.tree.get_children():
            out += [item] if item in self.tracks else self.tree.get_children(item)
        return out

    def set_order(self, rows):
        if self.full is not None:
            self.full = list(rows)
        else:
            for pos, iid in enumerate(rows):
                self.tree.move(iid, "", pos)
        self.refresh_all()

    def queue_filter(self):
        if self._search_job:
            self.root.after_cancel(self._search_job)
        self._search_job = self.root.after(200, self.apply_filter)  # wait for a pause in typing

    def apply_filter(self):
        self._search_job = None
        self.refresh_all()
        if self.search.get().strip():
            for h in self.headers.values():
                self.tree.item(h, open=True)
        self.tree.yview_moveto(0)
        self.on_select()

    def show_all(self):
        self.search.set("")
        self.view.set("All songs")
        self.artist_filter.set("All artists")
        self.apply_filter()

    def matches(self, t):
        text = f"{t['title']} {t['artist']} {t['album']} {t['year']}".lower()
        view, artist = self.view.get(), self.artist_filter.get()
        if artist != "All artists" and t["artist"] != artist:
            return False
        if view == "Duplicates":
            kept = (_norm(t["artist"]), _norm(t["title"])) in self.dupes
        else:
            kept = VIEWS[view](t)
        return kept and all(word in text for word in self.search.get().lower().split())

    def refresh_all(self):
        order = self.rows()
        filtering = (bool(self.search.get().strip()) or self.view.get() != "All songs"
                     or self.artist_filter.get() != "All artists")
        pairs = Counter((_norm(self.tracks[i]["artist"]), _norm(self.tracks[i]["title"])) for i in order)
        self.dupes = {k for k, n in pairs.items() if n > 1}
        self.full = order if filtering else None
        shown = {i for i in order if self.matches(self.tracks[i])} if filtering else set(order)
        hidden = [i for i in order if i not in shown]
        if hidden:
            self.tree.selection_remove(*hidden)
            self.tree.detach(*hidden)
        sizes = Counter(self.tracks[i]["album_id"] for i in order if self.tracks[i]["album_id"])
        shade = {aid: f"alb{n % 2}" for n, aid in enumerate(sizes)}
        albums, visible, top = {}, {}, 0  # album_id -> all its songs / how many are showing
        for n, iid in enumerate(order, 1):
            t = self.tracks[iid]
            aid, parent, index = t["album_id"], "", top
            grouped = sizes[aid] >= 2
            if grouped:
                albums.setdefault(aid, []).append(t)
                if aid not in self.headers:
                    self.headers[aid] = self.tree.insert("", "end", open=True)
            if iid not in shown:
                continue
            if grouped:
                if aid not in visible:
                    self.tree.move(self.headers[aid], "", top)
                    top += 1
                    visible[aid] = 0
                parent, index = self.headers[aid], visible[aid]
                visible[aid] += 1
            else:
                top += 1
            self.tree.move(iid, parent, index)
            self.tree.item(iid, image=self.thumb_for(t), tags=(shade[aid],) if aid else (),
                           values=(n, t["title"], t["artist"], t["year"], t["kind"], "" if parent else t["album"]))
        for aid in [a for a in self.headers if a not in albums]:
            self.tree.delete(self.headers.pop(aid))
        for aid, songs in albums.items():
            if aid not in visible:
                self.tree.detach(self.headers[aid])
            artists = {t["artist"] for t in songs if t["artist"]}
            self.tree.item(self.headers[aid], image=self.thumb_for(songs[0]), tags=("head", shade[aid]),
                           values=("", f"{songs[0]['album']}  ({len(songs)} songs)",
                                   artists.pop() if len(artists) == 1 else "Various" if artists else "",
                                   album_year(songs, songs[0]["album"]), songs[0]["kind"], ""))
        artists = sorted({self.tracks[i]["artist"] for i in order if self.tracks[i]["artist"]}, key=str.lower)
        self.c_artists.configure(values=["All artists", *artists])
        summary = f"Songs: {len(order)}  |  Albums: {len(albums)}  |  Artists: {len(artists)}"
        self.count_text.set(f"Showing {len(shown)}  |  {summary}" if filtering else summary)
        names = sorted({t["album"] for t in self.tracks.values() if t["album"]}, key=str.lower)
        self.c_album.configure(values=names)
        self.update_empty()

    def toggle_albums(self):
        show = not any(self.tree.item(h, "open") for h in self.headers.values())
        for h in self.headers.values():
            self.tree.item(h, open=show)
        self.fold_btn.configure(text="Collapse albums" if show else "Expand albums")

    def collect(self, paths):
        out = []
        for p in map(Path, paths):
            if p.is_dir():
                out += [(f, f.parent) for f in sorted(p.rglob("*")) if f.suffix.lower() in MEDIA_EXT]
            elif p.suffix.lower() in MEDIA_EXT:
                out.append((p, None))
        return out

    def add_dialog(self):
        self.add_paths(filedialog.askopenfilenames(filetypes=[("Audio and video", " ".join("*" + e for e in sorted(MEDIA_EXT)))]))

    def add_folder(self):
        p = filedialog.askdirectory()
        if p:
            self.add_paths([p])

    def add_paths(self, paths):
        have = {os.path.normcase(t["file"]) for t in self.tracks.values()}
        found = []
        for f, g in self.collect(paths):
            if os.path.normcase(str(f)) not in have:
                have.add(os.path.normcase(str(f)))
                found.append((f, g))
        skipped = 0
        if self.opts["no_dupes"].get():
            found, skipped = self.drop_duplicates(found)
        note = f", {skipped} duplicate(s) skipped" if skipped else ""
        if not found:
            self.status.set("No new audio files found" + note)
            return
        self.skipped = self.skipped + skipped if self.pending else skipped
        sizes = Counter(g for _f, g in found if g)
        jobs = []
        for f, g in found:
            title, artist = parse_name(f)
            dated = re.search(r"[\(\[]\s*(?:19|20)\d{2}\s*[\)\]]\s*$", title)
            year = year_of(dated and dated.group())
            if self.opts["year"].get():
                title = strip_year(title)
            album = g.name if (self.opts["folder_album"].get() and g and sizes[g] >= 2) else ""
            t = {"title": title, "artist": artist, "year": year, "kind": "Cassette", "file": str(f),
                 "album": album, "album_id": album_key(album), "album_source": "folder" if album else ""}
            t["new"] = True  # checked again for duplicates once its tags are read
            iid = self.insert_track(t)
            jobs.append((iid, self.snapshot(t)))
        self.refresh_all()
        self.status.set(f"{len(self.tracks)} song(s) loaded{note} - reading tags and looking songs up...")
        self.start_enrich(jobs, covers=self.opts["covers"].get(), online=self.opts["online"].get())

    def drop_duplicates(self, found):
        """Leave out files that are a copy of, or the same artist and title as, a song already there."""
        keys, by_size = set(), {}
        for t in self.tracks.values():
            keys.add(song_key(t["artist"], t["title"]))
            by_size.setdefault(file_size(t["file"]), []).append(t["file"])
        kept = []
        for f, g in found:
            title, artist = parse_name(f)
            key, size = song_key(artist, strip_year(title)), file_size(f)
            same = list(by_size.get(size, [])) if size >= 0 else []
            by_size.setdefault(size, []).append(str(f))  # copies of a skipped file are duplicates too
            if (key and key in keys) or (same and file_digest(f) in {file_digest(x) for x in same}):
                continue
            keys.add(key)
            kept.append((f, g))
        return kept, len(found) - len(kept)

    def remove_new_duplicates(self):
        """Tags can show that two differently named files are one song."""
        rows = self.rows()
        keys = {song_key(self.tracks[i]["artist"], self.tracks[i]["title"]) for i in rows if not self.tracks[i].get("new")}
        extra = []
        for i in rows:
            t = self.tracks[i]
            if t.pop("new", False):
                key = song_key(t["artist"], t["title"])
                if key and key in keys:
                    extra.append(i)
                keys.add(key)
        if extra and self.opts["no_dupes"].get():
            self.remember()  # Undo brings them back
            for i in extra:
                self.tree.delete(i)
                self.tracks.pop(i)
            self.skipped += len(extra)
            self.refresh_all()

    def snapshot(self, t):
        return {k: t.get(k, "") for k in ("file", "title", "artist", "year", "album", "icon")}

    # ---- background tag / online / cover reader (results come back through a queue; Tk is only touched in poll)
    def start_enrich(self, jobs, covers=True, online=True, force=False):
        ff, strip = find_ffmpeg(), self.opts["year"].get()
        total = len(jobs)
        if not self.pending:
            CANCEL.clear()
        self.pending += 1
        self.stop_btn.state(["!disabled"])

        def run():
            with ThreadPoolExecutor(LOOKUP_THREADS) as pool:
                # read every file's tags first: it's quick, and shows which artists repeat
                tags = list(pool.map(lambda job: read_tags(ff, job[1]["file"]) if ff else {}, jobs))
                rips = [from_video_site(snap["file"], tg) for tg, (_iid, snap) in zip(tags, jobs)]
                for tg in tags:
                    for key, fix in (("title", clean_title), ("artist", clean_artist), ("album_artist", clean_artist)):
                        if tg.get(key):
                            tg[key] = fix(tg[key])
                for tg, (_iid, snap) in zip(tags, jobs):
                    if tg.get("title"):
                        by = tg.get("artist") or tg.get("album_artist") or snap["artist"]
                        tg["title"] = strip_artist(tg["title"], by)
                names = [(tg.get("artist") or tg.get("album_artist") or snap["artist"], tg.get("title") or snap["title"])
                         for tg, (_iid, snap) in zip(tags, jobs)]
                repeats = Counter(_norm(artist) for artist, _title in names)

                def one(job, tg, name, rip):
                    (iid, snap), (artist, title) = job, name
                    web = {"artist": "", "year": "", "albums": [], "art": "", "failed": False}
                    if CANCEL.is_set():
                        return title, False
                    try:
                        if online:
                            web = lookup_song(artist, title, repeats[_norm(artist)] >= 3)
                            if web.get("failed") and not CANCEL.wait(5):  # one more go
                                web = lookup_song(artist, title)
                            web["searched"] = not web.get("failed") and not CANCEL.is_set()
                            if web.get("swapped"):
                                artist, title = title, artist
                        self.q.put(("meta", iid, snap, tg, web, strip))
                        if covers:
                            path, from_web = find_cover(ff, snap["file"], artist or web["artist"], title, web["art"], force, rip)
                            self.q.put(("cover", iid, path, from_web, force))
                    except Exception:
                        web["failed"] = True
                    return title, web["failed"]

                failed = 0
                self.q.put(("status", f"Looking up {total} song(s)..."))
                work = [pool.submit(one, *x) for x in zip(jobs, tags, names, rips)]
                for n, done in enumerate(as_completed(work), 1):
                    title, bad = done.result()
                    failed += bool(bad)
                    self.q.put(("status", f"Looked up {n}/{total}: {title}"))
                    self.q.put(("progress", n / total * 100))
            self.q.put(("done", failed))

        threading.Thread(target=run, daemon=True).start()

    def poll(self):
        try:
            while True:
                msg = self.q.get_nowait()
                if msg[0] == "meta":
                    self.apply_meta(*msg[1:])
                elif msg[0] == "cover":
                    self.apply_cover(*msg[1:])
                elif msg[0] == "call":
                    msg[1]()
                elif msg[0] == "status":
                    self.status.set(msg[1])
                elif msg[0] == "progress":
                    self.progress.set(msg[1])
                elif msg[0] == "done":
                    self.finish_lookup(msg[1])
        except queue.Empty:
            pass
        self.root.after(150, self.poll)

    def finish_lookup(self, failed):
        self.pending -= 1
        if self.pending:
            return
        self.progress.set(0)
        self.stop_btn.state(["disabled"])
        self.remove_new_duplicates()
        if self.opts["auto_sort"].get():
            self.auto_arrange()
        got = sum(1 for t in self.tracks.values() if t["icon"])
        vinyl = len({t["album_id"] for t in self.tracks.values() if t["album_id"] and t["kind"] == "Vinyl"})
        undated = sum(1 for t in self.tracks.values() if not t["year"])
        note = f", {undated} without a year (type it in the Year box)" if undated else ""
        note += f" - {failed} online lookup(s) failed, select them and press Detect and sort to retry" if failed else ""
        if CANCEL.is_set():
            note = " - stopped early; select the unfinished songs and press Detect and sort to carry on"
        if self.skipped:
            note = f" - {self.skipped} duplicate(s) skipped" + note
            self.skipped = 0
        self.status.set(f"{len(self.tracks)} song(s), {got} with cover art, {vinyl} album vinyl{note}")

    def apply_meta(self, iid, snap, tags, web, strip):
        t = self.tracks.get(iid)
        if not t:
            return

        def fill(field, value):
            # only replace what the user hasn't edited since the lookup started
            if value and t.get(field, "") == snap[field]:
                t[field] = value

        if web.get("searched"):
            t["looked_up"] = True
        swapped = web.get("swapped") and not t.get("edited")
        if swapped:
            t["title"], t["artist"] = t["artist"], t["title"]
            snap = {**snap, "title": t["title"], "artist": t["artist"]}
            tags = {k: v for k, v in tags.items() if k not in ("title", "artist", "album_artist")}
            web = {**web, "artist": ""}
        title = None if t.get("edited") else tags.get("title")
        if t.get("edited"):
            tags = {k: v for k, v in tags.items() if k not in ("title", "artist", "album_artist")}
        fill("title", strip_year(title) if title and strip else title)
        fill("artist", tags.get("artist") or tags.get("album_artist") or web["artist"])
        # a year typed in the file name wins; otherwise the earliest known (remasters report later years)
        fill("year", snap["year"] or earliest_year(web["year"], tag_year(tags)))
        t["albums"] = web["albums"]
        t["tag_album"] = clean_album(tags.get("album"))
        t["album_artist"] = tags.get("album_artist", "")
        t["track"], t["disc"] = number_of(tags.get("track")), number_of(tags.get("disc"))
        t["compilation"] = tags.get("compilation") == "1"
        self.refresh_after_change(iid)

    def apply_cover(self, iid, path, from_web, force):
        t = self.tracks.get(iid)
        if t and path and (force or not t["icon"]):
            t["icon"], t["web_cover"] = path, from_web
            self.refresh_after_change(iid)

    def refresh_after_change(self, iid):
        self.refresh_all()
        if iid in self.selected():
            self.on_select()

    # ---- automatic albums (vinyl) and singles (cassettes)
    def auto_arrange(self):
        """Songs sharing an album become one vinyl; everything else stays a single cassette.

        Songs whose type or album you set by hand are left alone.
        """
        auto = [t for i in self.rows() for t in [self.tracks[i]] if not t.get("manual")]
        who = lambda t: _norm(t.get("album_artist") or re.split(r"\s+(?:feat\.?|ft\.|featuring)\s|;", t["artist"], flags=re.I)[0])

        # How many of your songs could each album hold? Used to pick between several candidates.
        votes = Counter((who(t), _norm(a["name"])) for t in auto if not t.get("tag_album") for a in t.get("albums", []))
        votes.update((who(t), _norm(t["tag_album"])) for t in auto if t.get("tag_album"))
        votes.update((who(t), _norm(t["album"])) for t in self.tracks.values() if t.get("manual") and t["album"])

        groups = {}
        for t in auto:
            cand = None
            if t.get("album_source") == "folder":
                name, key = t["album"], "alb::" + t["album"].lower()
            else:
                if t.get("tag_album"):
                    name = t["tag_album"]
                    cand = next((a for a in t.get("albums", []) if _norm(a["name"]) == _norm(name)), None)
                else:
                    # list is best-first, and max() keeps the first of equals
                    cand = max(t.get("albums", []), default=None,
                               key=lambda a: (votes[(who(t), _norm(a["name"]))], not a["comp"]))
                    name = cand["name"] if cand else ""
                owner = "various" if t.get("compilation") or _norm(t.get("album_artist", "")) == "variousartists" else who(t)
                key = f"alb::{owner}|{_norm(name)}" if name else ""
            t["album"], t["album_id"], t["kind"] = name, "", "Cassette"
            if name:
                groups.setdefault(key, []).append((t, cand))

        downloads = []
        for key, members in groups.items():
            name = members[0][0]["album"]
            manual = [t for t in self.tracks.values() if t.get("manual") and t["album_id"] and _norm(t["album"]) == _norm(name)]
            if len(members) < 2 and not manual:
                continue  # one song from an album = a single (the album name is still shown)
            for t, cand in members:
                t["album_id"], t["kind"] = key, "Vinyl"
                if manual:
                    t["album"], t["album_id"], t["kind"] = manual[0]["album"], manual[0]["album_id"], manual[0]["kind"]
                if cand:
                    t["track"] = t.get("track") or cand["track"]
                    t["disc"] = t.get("disc") or cand["disc"]
            # every online-sourced cover in the album should be that album's cover, not a single's or compilation's
            art = next((c["art"] for _t, c in members if c and c["art"]), "")
            if art and self.opts["covers"].get():
                wrong = [t for t, _c in members if t.get("web_cover") or not t["icon"]]
                if wrong:
                    downloads.append((art, wrong))

        self.order_albums()
        self.refresh_all()
        self.on_select()
        if downloads:
            def fetch():
                for url, members in downloads:
                    path = cached_art(url)
                    if path:
                        self.ui(lambda path=path, members=members: self.set_covers(members, path))
            threading.Thread(target=fetch, daemon=True).start()

    def set_covers(self, members, path):
        for t in members:
            t["icon"], t["web_cover"] = path, True
        self.refresh_all()
        self.on_select()

    def order_albums(self):
        """Keep each album's songs together, in disc / track order."""
        rows = self.rows()
        first = {}
        for n, iid in enumerate(rows):
            first.setdefault(self.tracks[iid]["album_id"] or iid, n)

        def key(pair):
            n, iid = pair
            t = self.tracks[iid]
            if t.get("manual") or not t["album_id"]:
                return (first[t["album_id"] or iid], 0, 0, n)
            return (first[t["album_id"]], t.get("disc") or 1, t.get("track") or 999, n)

        self.set_order([iid for _n, iid in sorted(enumerate(rows), key=key)])

    def search_unsearched(self):
        """Look up only the songs that haven't been searched yet, without resetting anything else."""
        if self.pending:
            return
        if not self.opts["online"].get():
            messagebox.showinfo("Online search is off", "Turn on 'Search online' under Import options first.")
            return
        todo = [i for i in self.rows() if not self.tracks[i].get("looked_up")]
        if not todo:
            self.status.set("Every song has already been searched")
            return
        self.remember()
        for i in todo:
            if not self.tracks[i]["album"]:
                self.tracks[i]["manual"] = False  # let it be sorted into an album
        self.status.set(f"Searching {len(todo)} song(s)...")
        self.start_enrich([(i, self.snapshot(self.tracks[i])) for i in todo],
                          covers=self.opts["covers"].get(), online=True)

    def check_for_update(self, asked=False):
        if not (getattr(sys, "frozen", False) and GITHUB_REPO):
            messagebox.showinfo("Updates", "Updating only works in the .exe downloaded from GitHub.")
            return

        def run():
            try:
                found = find_update()
            except Exception as ex:
                if asked:
                    msg = str(ex)
                    self.ui(lambda: messagebox.showerror("Updates", f"Couldn't check for updates:\n{msg}"))
                return
            if found:
                self.ui(lambda: self.offer_update(*found))
            elif asked:
                self.ui(lambda: messagebox.showinfo("Updates", f"You have the latest version ({APP_VERSION})."))

        threading.Thread(target=run, daemon=True).start()

    def offer_update(self, tag, url, size):
        if self.pending or self.build_btn.instate(["disabled"]):
            self.status.set(f"Update {tag} is available: use Help > Check for updates when you're finished")
            return
        if not messagebox.askyesno("Update available", f"Version {tag} is available. Update now?"):
            return
        if self.tracks and self.state_text() != self.saved_state:
            answer = messagebox.askyesnocancel("Unsaved changes", "Save the project before updating?")
            if answer is None or (answer and not self.save_project()):
                return
        self.status.set("Downloading the update...")
        self.build_btn.state(["disabled"])

        def run():
            exe = Path(sys.executable)
            try:
                install_update(url, size, exe)
            except Exception as ex:
                msg = str(ex)
                self.ui(lambda: (self.build_btn.state(["!disabled"]), messagebox.showerror("Update failed", msg)))
                return
            self.ui(lambda: self.restart(exe))

        threading.Thread(target=run, daemon=True).start()

    def restart(self, exe):
        subprocess.Popen([str(exe)], env={**os.environ, "PYINSTALLER_RESET_ENVIRONMENT": "1"})
        self.root.destroy()

    def stop_lookup(self):
        CANCEL.set()
        self.status.set("Stopping...")

    def remember(self):
        """Call just before changing the list so Undo can put it back."""
        self.history = self.history[-19:] + [[dict(self.tracks[i]) for i in self.rows()]]

    def undo(self):
        if self.pending:
            self.status.set("Wait for the lookup to finish (or press Stop) before undoing")
            return
        if not self.history:
            self.status.set("Nothing to undo")
            return
        saved = self.history.pop()
        self.clear()
        for t in saved:
            self.insert_track(t)
        self.apply_filter()
        self.status.set("Undone")

    def clear_all(self):
        if self.tracks and messagebox.askyesno("Clear all", f"Remove all {len(self.tracks)} songs from the list?"):
            self.remember()
            self.clear()

    def play(self):
        sel = self.selected()
        if not sel:
            return
        path = Path(self.tracks[sel[0]]["file"])
        if not path.is_file():
            self.status.set(f"File not found: {path}")
        elif sys.platform == "win32":
            os.startfile(path)
        else:
            subprocess.Popen(["open" if sys.platform == "darwin" else "xdg-open", str(path)])

    def double_click(self, e):
        item = self.tree.identify_row(e.y)
        if item in self.tracks:  # album rows keep their normal open / close
            self.tree.selection_set(item)
            self.play()

    def redetect(self):
        """Look up the selected songs (or all) again and re-sort them, replacing hand-picked type/album."""
        sel = self.selected() or list(self.rows())
        if not sel or self.pending:
            return
        if len(sel) > 50 and not messagebox.askyesno(
                "Detect and sort", f"Look up {len(sel)} songs again? This can take a while, and replaces "
                                   "hand-set types and albums on those songs."):
            return
        self.remember()
        jobs = []
        for i in sel:
            t = self.tracks[i]
            t["manual"] = False
            t["artist"] = clean_artist(t["artist"])
            t["title"] = strip_artist(clean_title(t["title"]), t["artist"])
            if not t.get("manual_cover"):
                t["icon"] = ""
            if not t.get("year_manual"):
                t["year"] = name_year(t["file"])  # look the year up afresh
            jobs.append((i, self.snapshot(t)))
        _json_cache.clear()
        self.start_enrich(jobs, covers=self.opts["covers"].get(), online=self.opts["online"].get())

    # ---- selection + details panel
    def selected(self):
        out = {}
        for item in self.tree.selection():
            for iid in ([item] if item in self.tracks else self.tree.get_children(item)):
                out[iid] = None
        return list(out)

    def on_select(self, _e=None):
        sel = self.selected()
        self._loading = True
        try:
            for w in self.panel_widgets:
                w.state(["!disabled"] if sel else ["disabled"])
            for w in (self.e_title, self.e_artist, self.e_year):
                w.state(["!disabled"] if len(sel) == 1 else ["disabled"])
            if not sel:
                self.panel_title.set("No song selected")
                self.t_title.set(""), self.t_artist.set(""), self.t_album.set(""), self.t_file.set(""), self.t_year.set("")
                self.show_cover(None)
                return
            first = self.tracks[sel[0]]
            if len(sel) == 1:
                self.panel_title.set("Selected song")
                self.t_title.set(first["title"])
                self.t_artist.set(first["artist"])
                self.t_year.set(first["year"])
                self.t_file.set(Path(first["file"]).name)
            else:
                self.panel_title.set(f"{len(sel)} songs selected")
                self.t_title.set(""), self.t_artist.set(""), self.t_file.set(""), self.t_year.set("")
            self.t_kind.set(first["kind"])
            albums = {self.tracks[i]["album"] for i in sel}
            self.t_album.set(albums.pop() if len(albums) == 1 else "")
            self.show_cover(first)
        finally:
            self._loading = False

    def show_cover(self, t):
        path = t.get("icon", "") if t else ""
        try:
            if path and Path(path).exists():
                im = ImageOps.fit(Image.open(path).convert("RGBA"), (112, 112), Image.LANCZOS)
            else:
                im = make_icon_image(t["kind"] if t else "Cassette", "x").resize((112, 112), Image.NEAREST)
                if not t:
                    im.putalpha(60)
        except Exception:
            im = make_icon_image("Cassette", "x").resize((112, 112), Image.NEAREST)
        self.preview_img = ImageTk.PhotoImage(im)
        self.cover_lbl.configure(image=self.preview_img)

    def live_edit(self, field, var):
        sel = self.selected()
        if self._loading or len(sel) != 1:
            return
        val = var.get()
        self.tracks[sel[0]][field] = val.strip() if field in ("artist", "year") else val
        if field != "year":
            self.tracks[sel[0]]["edited"] = True  # lookups leave hand-typed names alone
        if field == "year":
            self.tracks[sel[0]]["year_manual"] = bool(val.strip())
        self.refresh_all()

    def apply_kind(self):
        sel = self.selected()
        if self._loading or not sel:
            return
        kind = self.t_kind.get()
        if any(self.tracks[i]["kind"] != kind for i in sel):
            self.remember()
        albums = {self.tracks[i]["album_id"] for i in sel if self.tracks[i]["album_id"]}
        for t in self.tracks.values():
            if t["album_id"] in albums:
                t["kind"], t["manual"] = kind, True
        for i in sel:
            self.tracks[i]["kind"], self.tracks[i]["manual"] = kind, True
        self.refresh_all()
        self.show_cover(self.tracks[sel[0]])

    def apply_album(self):
        sel = self.selected()
        if self._loading or not sel:
            return
        name = self.t_album.get().strip()
        if name and all(self.tracks[i]["album"] == name for i in sel):
            return
        if not name and all(not self.tracks[i]["album"] for i in sel):
            return
        kind = self.tracks[sel[0]]["kind"]
        self.remember()
        # joining an album that already exists (auto-detected or not) uses its id
        key = next((t["album_id"] for t in self.tracks.values() if t["album_id"] and t["album"] == name), album_key(name))
        others = [t for i, t in self.tracks.items() if i not in sel and t["album_id"] == key]
        if len(others) >= 2:
            kind = others[0]["kind"]  # joining an album: match it
        elif name and len(others) + len(sel) >= 2:
            kind = "Vinyl"  # a new album
        for i in sel:
            self.tracks[i].update(album=name, album_id=key if name else "", album_source="", manual=True)
        if name:  # every track of one album must be the same type
            for t in self.tracks.values():
                if t["album_id"] == key:
                    t["kind"], t["manual"] = kind, True
        self.refresh_all()
        self.on_select()

    # ---- covers
    def find_selected_covers(self):
        sel = self.selected()
        if not sel:
            return
        jobs = [(i, self.snapshot(self.tracks[i])) for i in sel]
        self.status.set("Searching for cover art...")
        self.start_enrich(jobs, covers=True, online=True, force=True)

    def choose_cover(self):
        sel = self.selected()
        if not sel:
            return
        p = filedialog.askopenfilename(filetypes=[("Images", "*.png *.jpg *.jpeg *.webp *.bmp")])
        if not p:
            return
        COVER_DIR.mkdir(exist_ok=True)
        dst = COVER_DIR / (hashlib.md5(f"manual|{p}".encode("utf-8")).hexdigest() + ".jpg")
        try:
            save_square(p, dst)
        except Exception as ex:
            messagebox.showerror("Cover image", str(ex))
            return
        for i in sel:
            self.tracks[i].update(icon=str(dst), web_cover=False, manual_cover=True)
        self.refresh_all()
        self.on_select()

    def clear_cover(self):
        for i in self.selected():
            self.tracks[i]["icon"] = ""
        self.refresh_all()
        self.on_select()

    # ---- ordering
    def sort_by(self, col):
        if self.full is not None:
            self.show_all()
        self.remember()
        prev, rev = self.sort_state
        rev = (not rev) if prev == col else False
        self.sort_state = (col, rev)
        column = list(HEADINGS).index(col)
        blocks = sorted(self.tree.get_children(), key=lambda i: str(self.tree.item(i, "values")[column]).lower(), reverse=rev)
        if col == "album":  # album rows leave that column blank
            blocks = sorted(self.tree.get_children(),
                            key=lambda i: (self.tracks.get(i) or self.tracks[self.tree.get_children(i)[0]])["album"].lower(), reverse=rev)
        order = []
        for item in blocks:
            order += [item] if item in self.tracks else self.tree.get_children(item)
        self.set_order(order)
        for c, text in HEADINGS.items():
            self.tree.heading(c, text=text + ((" ▼" if rev else " ▲") if c == col else ""))

    def drag_start(self, e):
        iid = self.tree.identify_row(e.y)
        self._drag = iid if iid and self.full is None and not (e.state & 0x5) else None  # not while Shift/Ctrl multi-selecting

    def drag_move(self, e):
        if not self._drag:
            return
        target = self.tree.identify_row(e.y)
        if not target or target == self._drag:
            return
        parent = self.tree.parent(self._drag)
        if not parent and self.tree.parent(target):
            target = self.tree.parent(target)  # dragging past an open album
        if target != self._drag and self.tree.parent(target) == parent:  # songs stay inside their album
            self.tree.move(self._drag, parent, self.tree.index(target))
            self.tree.selection_set(self._drag)

    def drag_end(self):
        if self._drag:
            self._drag = None
            self.refresh_all()

    def move(self, d):
        if self.full is not None:
            self.status.set("Clear the search and filter to reorder songs")
            return
        chosen = set(self.tree.selection())
        if chosen:
            self.remember()
        by_parent = {}
        for item in chosen:
            parent = self.tree.parent(item)
            if parent not in chosen:
                by_parent.setdefault(parent, []).append(item)
        for parent, items in by_parent.items():
            rows = list(self.tree.get_children(parent))
            sel = sorted(rows.index(i) for i in items)
            if (d < 0 and sel[0] == 0) or (d > 0 and sel[-1] == len(rows) - 1):
                continue
            for idx in (sel if d < 0 else reversed(sel)):
                self.tree.move(rows[idx], parent, idx + d)
        self.refresh_all()

    def remove(self):
        if self.selected():
            self.remember()
        for iid in self.selected():
            self.tree.delete(iid)
            self.tracks.pop(iid, None)
        self.refresh_all()
        self.on_select()

    def clear(self):
        items = list(self.tracks) + list(self.headers.values())
        for item in items:
            if self.tree.exists(item):
                self.tree.delete(item)
        self.full = None
        self.tracks.clear()
        self.headers.clear()
        self.refresh_all()
        self.on_select()

    # ------------------------------------------------------------------ projects
    def new_project(self):
        if self.tracks and not messagebox.askyesno("New project", "Discard the current project?"):
            return
        self.clear()
        self.history.clear()
        for k, d in self.defaults.items():
            self.v[k].set(d)
        self.find_true_moozic()
        self.set_description("")
        self.show_all()
        self.auto_spawn.set(True)
        self.modid_touched = False
        self.project = None
        self.set_title()
        self.saved_state = self.state_text()

    def save_project(self, as_new=False):
        if as_new or not self.project:
            SAVE_DIR.mkdir(exist_ok=True)
            p = filedialog.asksaveasfilename(defaultextension=".pzmusic", filetypes=PROJECT_TYPES, initialdir=SAVE_DIR,
                                             initialfile=slug(self.v["modid"].get()) + ".pzmusic")
            if not p:
                return False
            self.project = Path(p)
        try:
            self.project.write_text(json.dumps(self.project_data(), indent=2), "utf-8")
        except OSError as ex:
            messagebox.showerror("Save project", str(ex))
            return False
        self.saved_state = self.state_text()
        self.set_title()
        self.status.set(f"Saved {self.project}")
        return True

    def import_old(self):
        if self.pending:
            messagebox.showinfo("Import", "Wait for the song lookup to finish first.")
            return
        folder = filedialog.askdirectory(title="Pick your old PZMusic folder")
        if not folder:
            return
        try:
            projects, copied = import_folder(folder)
        except OSError as ex:
            messagebox.showerror("Import", str(ex))
            return
        if not projects:
            messagebox.showinfo("Import", f"Copied {copied} file(s), but found no saved projects (.pzmusic) there."
                                          "\n\nIf you saved yours somewhere else, use Project > Open project.")
            return
        newest = max(projects, key=lambda f: f.stat().st_mtime)
        unsaved = self.tracks and self.state_text() != self.saved_state
        warning = "\n\nUnsaved changes to the current list will be lost." if unsaved else ""
        if messagebox.askyesno("Import", f"Imported {len(projects)} project(s) into Saves and copied {copied} other "
                                         f"file(s).\n\nOpen {newest.name} now?{warning}"):
            self.open_project(newest)

    def open_project(self, p=None):
        SAVE_DIR.mkdir(exist_ok=True)
        p = p or filedialog.askopenfilename(filetypes=PROJECT_TYPES, initialdir=SAVE_DIR)
        if not p:
            return
        try:
            data = json.loads(Path(p).read_text("utf-8"))
        except (ValueError, OSError) as ex:
            messagebox.showerror("Open project", str(ex))
            return
        self.clear()
        self.history.clear()
        self.search.set(""), self.view.set("All songs"), self.artist_filter.set("All artists")
        self.modid_touched = True
        for k, val in data.get("settings", {}).items():
            if k in self.v:
                self.v[k].set(val)
        for k, val in data.get("options", {}).items():
            if k in self.opts:
                self.opts[k].set(val)
        # Projects made for the old True Music builder point at the wrong dependency.
        if self.v["require"].get().strip().lower() in ("\\truemusic", "truemusic"):
            self.v["require"].set("\\" + TC_MOD_ID)
        self.quality.set(data.get("quality", "5"))
        self.mono.set(data.get("mono", False))
        self.auto_spawn.set(data.get("auto_spawn", True))
        for t in data.get("tracks", []):
            t["icon"] = local_cover(t.get("icon", ""))
            t.setdefault("looked_up", bool(t.get("albums") or t.get("year")))
            t.setdefault("manual", True)  # older projects: keep the albums and types you already set up
            self.insert_track(t)
        self.refresh_all()
        self.set_description(data.get("description", ""))
        self.project = Path(p)
        if self.project.name.startswith("autosave"):
            self.project = None  # make Save ask for a proper name
        self.set_title()
        self.saved_state = self.state_text()
        missing = sum(1 for t in self.tracks.values() if not Path(t["file"]).exists())
        self.status.set(f"Loaded {len(self.tracks)} song(s)" + (f", {missing} source file(s) missing" if missing else ""))

    def ui(self, fn):
        # Worker threads never touch Tk directly; poll() runs this on the main thread.
        self.q.put(("call", fn))

    def build(self):
        if not self.tracks:
            messagebox.showwarning("No songs", "Add at least one song first.")
            return
        if self.pending:
            messagebox.showinfo("Still looking songs up", "Wait for the song lookup to finish, then build.")
            return
        ff = find_ffmpeg()
        if not ff:
            messagebox.showerror("ffmpeg missing", "Install ffmpeg and add it to PATH, or put ffmpeg.exe next to this script.")
            return
        cfg = {k: v.get().strip() for k, v in self.v.items()}
        cfg["modid"] = slug(cfg["modid"])
        cfg["auto_spawn"] = self.auto_spawn.get()
        cfg["year_name"] = self.opts["year_name"].get()
        cfg["quality"] = self.quality.get()
        cfg["mono"] = self.mono.get()
        try:
            cfg["chance"] = float(cfg["chance"])
        except ValueError:
            messagebox.showerror("Spawn chance", "Spawn chance must be a number such as 0.3")
            return
        rows = [self.tracks[i] for i in self.rows()]
        missing = [Path(r["file"]).name for r in rows if not Path(r["file"]).exists()]
        if missing:
            messagebox.showerror("Missing files", "These source files no longer exist:\n" + "\n".join(missing[:10]))
            return
        cfg["covers"] = [r["icon"] for r in rows if r["icon"]]
        cfg["long_desc"] = self.long_description() or describe(cfg["desc"], self.description_units(), cfg["tags"])
        cfg["artists"] = sorted({r["artist"] for r in rows if r["artist"]}, key=str.lower)
        base = Path(cfg["out"]) / cfg["modid"]
        if base.exists():
            if not messagebox.askyesno("Overwrite", f"{base} already exists. Replace it?"):
                return
            try:  # the Workshop id links this folder to your uploaded item, so keep it
                old = (base / "workshop.txt").read_text("utf-8", "ignore")
                found = re.search(r"^id=\d+", old, re.M)
                cfg["workshop_id"] = found.group() if found else ""
            except OSError:
                pass
            shutil.rmtree(base)
        units, order = {}, []
        for r in rows:
            key = r["album_id"] or r["id"]
            if key not in units:
                units[key] = {"id": "", "kind": r["kind"], "title": r["album"] or r["title"], "rows": [], "icon": ""}
                order.append(key)
            units[key]["rows"].append(r)
            units[key]["icon"] = units[key]["icon"] or (r["icon"] if self.opts["use_cover"].get() else "")
        if self.opts["singles_too"].get():
            # each vinyl album also gets its songs as separate cassette singles, listed just before it
            expanded = {}
            for key in order:
                u = units[key]
                if u["kind"] == "Vinyl" and u["rows"][0]["album_id"]:
                    for r in u["rows"]:
                        expanded["single::" + r["id"]] = {
                            "id": "", "kind": "Cassette", "title": r["title"], "rows": [dict(r, album_id="")],
                            "icon": r["icon"] if self.opts["use_cover"].get() else ""}
                expanded[key] = u
            units, order = expanded, list(expanded)
        out, used = [], set()
        for key in order:
            u = units[key]
            # Item ids are regenerated here so they always follow the naming rules True Moozic's detector expects.
            u["id"] = make_item_id(u["kind"], cfg["modid"], u["title"], used)
            artists = {r["artist"] for r in u["rows"] if r["artist"]}
            u["artist"] = (next(iter(artists)) if len(artists) == 1 else "Various") if (u["rows"][0]["album_id"] and artists) else (u["rows"][0]["artist"])
            u["year"] = earliest_year(*(r["year"] for r in u["rows"]))
            if u["rows"][0]["album_id"]:
                u["year"] = album_year(u["rows"], u["title"])
            out.append(u)
        self.build_btn.state(["disabled"])
        threading.Thread(target=self.work, args=(cfg, out, ff, base), daemon=True).start()

    def work(self, cfg, units, ff, base):
        try:
            T = lambda key, **kw: Template(self.tpl[key]).safe_substitute(**kw)
            mod = base / "Contents" / "mods" / cfg["modid"]
            media = mod / "42" / "media"
            for p in (mod / "common", media / "scripts", media / "sound", media / "textures", media / "lua" / "shared", media / "lua" / "server"):
                p.mkdir(parents=True, exist_ok=True)
            (mod / "common" / "placeholder.txt").write_text("common", "utf-8")
            # Must stay Tsarcraft: True Moozic's eject code (ISTCBoomboxAction.resolveMediaFullType) only looks for
            # "Tsarcraft.<type>", so media in another module can be lost when taken out of a walkman/boombox.
            module = "Tsarcraft"
            items, sounds, music, spawn, tracklist = "", "", "", "", ""
            total = len(units)
            quality = int(float(cfg["quality"] or 5))
            # convert several songs at once (one ffmpeg per CPU core); already-converted songs are just copied
            def job(u):
                convert_cached(ff, [r["file"] for r in u["rows"]], media / "sound" / f"{u['id']}.ogg", quality, cfg["mono"],
                               f"{u['artist']} - {u['title']}" if u["artist"] else u["title"])
                return u["title"]

            workers = max(2, min(os.cpu_count() or 4, 16))
            with ThreadPoolExecutor(workers) as pool:
                futures = [pool.submit(job, u) for u in units]
                for done, fut in enumerate(as_completed(futures), 1):
                    try:
                        title = fut.result()
                    except Exception:
                        for f in futures:
                            f.cancel()
                        raise
                    if done % 3 == 0 or done == total:
                        self.ui(lambda n=done, t=title: (self.status.set(f"Converted {n}/{total} (using {workers} at once): {t}"),
                                                         self.progress.set(max(n / total * 100, 1))))
            for n, u in enumerate(units, 1):
                iid = u["id"]
                names = [x.strip() for x in cfg["tc_" + u["kind"].lower()].split(",") if x.strip()]
                if names and not u["icon"]:
                    icon = names[hashlib.md5(iid.encode()).digest()[0] % len(names)]
                else:
                    make_icon(media / "textures" / f"Item_{iid}.png", u["kind"], iid, u["icon"])
                    icon = iid
                label = u["title"] or "Untitled"
                fmt = cfg.get("name_fmt") or "{kind} {artist} - {title}"
                if not u["artist"]:
                    fmt = fmt.replace("{artist} - ", "").replace("{artist} ", "").replace("{artist}", "")
                if cfg.get("year_name") and "{year}" not in fmt:
                    fmt += " ({year})"
                display = fmt.replace("{kind}", u["kind"]).replace("{artist}", u["artist"]).replace("{title}", label)
                display = re.sub(r"\s*[\(\[]\s*[\)\]]", "", display.replace("{year}", u["year"]))  # no year: drop "()"
                display = clean(display).strip(" -:") or label
                items += T("item2", id=iid, display=display, icon=icon, model=WORLD_MODEL[u["kind"]])
                sounds += T("sound", id=iid)
                music += T("music_line", id=iid, sound=PLAYER_TYPE[u["kind"]])
                spawn += f'    "{module}.{iid}",\n'
                tracklist += f"{display}\n"
                if u["rows"][0]["album_id"]:
                    for i, r in enumerate(u["rows"], 1):
                        tracklist += f"  {i}. {r['artist'] + ' - ' if r['artist'] else ''}{r['title']}\n"
            mid = cfg["modid"]
            (media / "scripts" / f"{mid}_items.txt").write_text(T("items_file", body=items, module=module), "utf-8")
            (media / "scripts" / f"{mid}_sounds.txt").write_text(T("items_file", body=sounds, module=module), "utf-8")
            check = ", ".join(f'"{module}.{u["id"]}"' for u in units)
            (media / "lua" / "shared" / f"{mid}_Check.lua").write_text(
                f'Events.OnGameStart.Add(function()\n'
                f'    local sm = getScriptManager()\n'
                f'    for _, t in ipairs({{{check}}}) do\n'
                f'        local ok, it = pcall(function() return sm:FindItem(t) end)\n'
                f'        print("[{mid}] " .. t .. " -> " .. ((ok and it) and ("OK, modID=" .. tostring(it:getModID())) or "MISSING"))\n'
                f'    end\n'
                f'end)\n', "utf-8")
            (media / "lua" / "shared" / f"{mid}_Music.lua").write_text(T("music_lua", body=music), "utf-8")
            if not cfg["auto_spawn"]:
                containers = ", ".join(f'"{c.strip()}"' for c in cfg["containers"].split(",") if c.strip())
                keywords = ", ".join(f'"{k.strip()}"' for k in cfg["keywords"].split(",") if k.strip())
                (media / "lua" / "server" / f"{mid}_Spawn.lua").write_text(
                    T("spawn_lua2", items=spawn, containers=containers, keywords=keywords, chance=cfg["chance"], modid=mid), "utf-8")
            summary = cfg["desc"]
            if cfg["artists"]:  # artist names in mod.info, kept short for the Mods menu
                names = ", ".join(cfg["artists"])
                summary += " Artists: " + (names if len(names) <= 600 else names[:600].rsplit(",", 1)[0] + " and more")
            info = dict(name=cfg["name"], modid=mid, author=cfg["author"], desc=summary, require=cfg["require"])
            # B42 mods (including True Moozic itself) ship mod.info in the mod root AND in the 42 folder.
            # Without the root copy the game doesn't list/load the mod, so none of its items exist.
            (mod / "mod.info").write_text(T("mod_info", **info), "utf-8")
            (mod / "42" / "mod.info").write_text(T("mod_info", **info), "utf-8")
            # workshop.txt takes one "description=" line per line of text
            text = cfg["long_desc"][:STEAM_DESC_LIMIT]
            workshop = T("workshop", **{**info, "desc": "\ndescription=".join(text.splitlines())})
            if cfg.get("workshop_id"):
                workshop = workshop.replace("version=1\n", f"version=1\n{cfg['workshop_id']}\n", 1)
            (base / "workshop.txt").write_text(workshop, "utf-8")
            (base / "description.txt").write_text(text, "utf-8")
            (base / "tracklist.txt").write_text(tracklist, "utf-8")
            make_poster(mod / "poster.png", cfg["name"], cfg["poster"], cfg["covers"])
            make_poster(mod / "42" / "poster.png", cfg["name"], cfg["poster"], cfg["covers"])
            make_poster(base / "preview.png", cfg["name"], cfg["poster"], cfg["covers"])
            missing = [f for f in (mod / "mod.info", mod / "42" / "mod.info", media / "scripts" / f"{mid}_items.txt",
                                   media / "scripts" / f"{mid}_sounds.txt", media / "lua" / "shared" / f"{mid}_Music.lua")
                       if not f.exists()]
            if missing:
                raise RuntimeError("Build finished but these files were not written:\n" + "\n".join(str(m) for m in missing))
            n = len(units)
            self.ui(lambda: (self.progress.set(0), self.status.set(f"Done: {base}"), self.build_btn.state(["!disabled"]),
                             messagebox.showinfo("Done", f"Addon built with {n} item(s) at:\n{base}\n\n"
                                                 f"Copy the Contents/mods/{mid} folder into Zomboid/mods, then enable BOTH "
                                                 f"True Moozic and '{cfg['name']}' in the Mods menu.")))
        except Exception as ex:
            msg = str(ex)
            self.ui(lambda: (self.status.set("Build failed"), self.build_btn.state(["!disabled"]), messagebox.showerror("Build failed", msg)))


if __name__ == "__main__":
    if sys.platform == "win32":
        try:
            import ctypes
            ctypes.windll.shcore.SetProcessDpiAwareness(1)
        except Exception:
            pass
    root = Root()
    App(root)
    root.mainloop()

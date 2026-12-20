#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
新澳门开奖 + 下注 Telegram 双机器人（极速修复版 v4）
盘口A 21:30/21:34 -> @aichat8888_bot      群 -1005712751809
盘口B 22:30/22:34 -> @aichat888888_bot    群 -1005766686564
官方客服飞机：@cc0549888

重点：
- 解除拉黑按钮直接显示在拉黑提示/订单消息上
- 修复重复「订单已处理或不存在 / 已拉黑」刷屏
- 极速 Telegram 连接（短连接超时+IP直连SNI+缓存快速IP）
- 数据库紧凑JSON+异步落盘+RLock，不卡顿不损坏
- A/B 两机器人严格分离
"""

import os
import re
import sys
import json
import time
import gzip
import ssl
import socket
import fcntl
import threading
import http.client
import urllib.request
import urllib.error
import urllib.parse
from datetime import datetime, timezone, timedelta
from concurrent.futures import ThreadPoolExecutor, as_completed

# ==================== 1. 基础配置 ====================
BOTS = {
    "A": {
        "name": "新澳门21:30",
        "title": "新澳門六合彩21:30投注機器人",
        "username": "@aichat8888_bot",
        "token": "9161552313:AAFszqI9QhZWZnQXaZtFHrpb_5v8SHKE8Q8",
        "pool": "A",
    },
    "B": {
        "name": "新澳门22:30",
        "title": "新澳門六合彩22:30投注機器人",
        "username": "@aichat888888_bot",
        "token": "9077202616:AAFWLwOVKsZXOMmnbObWNtxIuql3abMDnCg",
        "pool": "B",
    },
}

CS_ID = "7568950844"
CS_USERNAME = "cc0549888"
CS_LINK = "https://t.me/cc0549888"
CS_VERIFY_TIP = "⚠️ 请核对仔细客服的用户名 @cc0549888，防止有人冒充客服！"

DEFAULT_GROUPS = {
    "A": ["-1005712751809"],
    "B": ["-1005766686564"],
}
LEGACY_GROUPS = {"-1005689480402"}

SEAL_IMAGE_URL = "https://s1.tuoguanyun.cn/autoupload/f/r926g/20261219/asGy/2048X1092/IMG_20261219_215155.png"

TG_API_BASE = os.environ.get("TG_API_BASE", "https://api.telegram.org").strip().rstrip("/")
HTTP_PROXY = (
    os.environ.get("HTTP_PROXY")
    or os.environ.get("HTTPS_PROXY")
    or os.environ.get("http_proxy")
    or os.environ.get("https_proxy")
    or ""
).strip()

ROOT = os.path.dirname(os.path.abspath(__file__))
OLD_DB_FILES = [
    os.path.join(ROOT, "bet_data.json"),
    os.path.join(ROOT, "bet_data_v2.json"),
    os.path.join(ROOT, "bet_data_v3.json"),
]
DB_FILE = os.path.join(ROOT, "bet_data_v4.json")
LOG_FILE = os.path.join(ROOT, "bot.log")
LOCK_FILE = os.path.join(ROOT, "bot.lock")

INIT_BALANCE = 0.0
MIN_DEPOSIT_U = 20.0
MIN_DEPOSIT_RMB = 100.0

ODDS = {
    "特码": 48.5,
    "特大小单双": 2.02,
    "特肖_马": 9.0,
    "特肖_其他": 12.0,
    "平特肖_马": 1.80,
    "平特肖_其他": 2.01,
    "红波": 2.45,
    "蓝波": 2.85,
    "绿波": 2.85,
}

LIANXIAO_ODDS = {
    2: (4.2, 3.8),
    3: (11.5, 9.5),
    4: (31.0, 29.8),
    5: (100.0, 88.0),
}
LIANXIAO_CN = {2: "二连肖", 3: "三连肖", 4: "四连肖", 5: "五连肖"}

SEAL_HM = {"A": (21, 25), "B": (22, 25)}
DRAW_HM = {"A": (21, 34), "B": (22, 34)}
HISTORY_LIMIT = 20

# ==================== 2. 工具/日志 ====================
BJ_TZ = timezone(timedelta(hours=8))
_log_lock = threading.Lock()
_SSL_CTX = ssl._create_unverified_context()

_update_pool = ThreadPoolExecutor(max_workers=64)
_fetch_pool = ThreadPoolExecutor(max_workers=24)
_bg_pool = ThreadPoolExecutor(max_workers=64)

HEARTBEATS = {"bot_A": 0.0, "bot_B": 0.0, "sync_A": 0.0, "sync_B": 0.0}
TEMP_PWD = {}
_lock_fd = None
_worker_lock = threading.Lock()


def bj_now():
    return datetime.now(BJ_TZ)


def bj_year():
    return bj_now().year


def bj_str():
    return bj_now().strftime("%Y-%m-%d %H:%M:%S")


def log(*args):
    msg = " ".join(str(x) for x in args)
    line = bj_now().strftime("[%Y-%m-%d %H:%M:%S] ") + msg
    with _log_lock:
        print(line, flush=True)
        try:
            with open(LOG_FILE, "a", encoding="utf-8") as f:
                f.write(line + "\n")
        except Exception:
            pass


def esc(s):
    return str(s or "").replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")


def mask_uid(uid):
    s = str(uid or "")
    return ("**" + s[-3:]) if len(s) >= 3 else ("**" + s)


def clean_btn(text):
    s = str(text or "").strip()
    if not s:
        return ""
    if s.startswith("/"):
        return s.split()[0].split("@")[0].lower()
    return re.sub(r"[^\u4e00-\u9fa5A-Za-z0-9]", "", s)


def fmt_amount(x):
    v = float(x or 0)
    if abs(v - round(v)) < 1e-9:
        return str(int(round(v)))
    return f"{v:.2f}".rstrip("0").rstrip(".")


def parse_amount_currency(text):
    s = str(text or "").strip().replace(" ", "")
    m = re.match(r"^(\d+(?:\.\d+)?)(U|USDT|u|usdt|人民币|元|RMB|rmb|CNY|cny)?$", s)
    if not m:
        return None
    amt = float(m.group(1))
    if amt <= 0:
        return None
    unit = (m.group(2) or "").lower()
    cur = "U" if unit in ("", "u", "usdt") else "人民币"
    return amt, cur


def fmt_currency(amount, currency, is_withdraw=False):
    amt = fmt_amount(amount)
    if currency == "人民币":
        return f"{amt} 人民币"
    if is_withdraw:
        return f"{amt} USDT"
    return f"{amt} U"


def parse_draw_nums(rec):
    return [int(x) for x in str(rec.get("openCode") or "").split(",") if str(x).strip().isdigit()]


def is_valid_draw(rec):
    if not isinstance(rec, dict):
        return False
    nums = parse_draw_nums(rec)
    if len(nums) != 7 or len(set(nums)) != 7:
        return False
    if not all(1 <= n <= 49 for n in nums):
        return False
    exp = str(rec.get("expect") or "")
    cur_y = bj_year()
    if exp and exp.isdigit() and len(exp) >= 4:
        try:
            if int(exp[:4]) < cur_y:
                return False
        except Exception:
            pass
    yr = rec.get("year")
    if yr is not None:
        try:
            if int(yr) < cur_y:
                return False
        except Exception:
            pass
    return True


def expect_num(v):
    s = str(v or "")
    return int(s) if s.isdigit() else 0


# ==================== 3. 固定波色/生肖 ====================
WAVE_EXACT = {
    1: "red", 2: "red", 3: "blue", 4: "blue", 5: "green", 6: "green",
    7: "red", 8: "red", 9: "blue", 10: "blue", 11: "green", 12: "red",
    13: "red", 14: "blue", 15: "blue", 16: "green", 17: "green", 18: "red",
    19: "red", 20: "blue", 21: "green", 22: "green", 23: "red", 24: "red",
    25: "blue", 26: "blue", 27: "green", 28: "green", 29: "red", 30: "red",
    31: "blue", 32: "blue", 33: "green", 34: "green", 35: "red", 36: "blue",
    37: "blue", 38: "green", 39: "green", 40: "red", 41: "blue", 42: "blue",
    43: "blue", 44: "green", 45: "red", 46: "red", 47: "blue", 48: "blue", 49: "green",
}
WAVE_CN = {"red": "红", "blue": "蓝", "green": "绿", "n": "?"}
WAVE_FULL = {"red": "红波", "blue": "蓝波", "green": "绿波", "n": "未知"}
WAVE_EMOJI = {"red": "🔴", "blue": "🔵", "green": "🟢", "n": "⚪"}

ZS = ["马", "蛇", "龙", "兔", "虎", "牛", "鼠", "猪", "狗", "鸡", "猴", "羊"]
ZS_STD = ["鼠", "牛", "虎", "兔", "龙", "蛇", "马", "羊", "猴", "鸡", "狗", "猪"]


def zodiac_of_year(y=2026):
    y = int(y or 2026)
    return ZS[((ZS.index("马") - (y - 2026)) % 12 + 12) % 12]


def num_zodiac(n, y=2026):
    y = int(y or 2026)
    base = ZS.index(zodiac_of_year(y))
    return ZS[(base + (int(n) - 1) % 12) % 12]


def zodiac_rows(y=2026):
    y = int(y or 2026)
    own = zodiac_of_year(y)
    return [
        {"zodiac": zz, "nums": [n for n in range(1, 50) if num_zodiac(n, y) == zz], "cur": zz == own}
        for zz in ZS_STD
    ]


def colored_ball_plain(n, year, special=False):
    n = int(n)
    w = WAVE_EXACT.get(n, "n")
    emoji = WAVE_EMOJI.get(w, "⚪")
    cn = WAVE_CN.get(w, "?")
    z = num_zodiac(n, year)
    core = f"{n:02d}{emoji}{cn}{z}"
    return f"<b>{core}★</b>" if special else core


def colored_ball(n, year, special=False):
    core = colored_ball_plain(n, year, special)
    return f"<b>[{core}★]</b>" if special else f"[{core}]"


# ==================== 4. 开奖 API ====================
POOLS = {
    "A": {
        "name": "21:34",
        "hosts": ["macaumarksix.com", "history.macaumarksix.com"],
        "paths": {
            "latest": ["https://{h}/api/macaujc2.com", "https://{h}/api/live2"],
            "year": ["https://{h}/history/macaujc2/y/{v}"],
        },
        "direct": "https://macaumarksix.com/api/macaujc2.com",
    },
    "B": {
        "name": "22:34",
        "hosts": ["macaujc.lhc2230.com"],
        "paths": {
            "latest": ["https://{h}/api/draw/12/latest/", "https://{h}/api/draw/12/live/"],
            "year": ["https://{h}/api/draw/12/history/y/{v}/"],
        },
        "direct": "https://macaujc.lhc2230.com/api/draw/12/latest/",
    },
}

SNAP = {
    "A": {"latest": None, "list": [], "yr": 2026, "updated": 0.0, "error": ""},
    "B": {"latest": None, "list": [], "yr": 2026, "updated": 0.0, "error": ""},
}

_lock = threading.Lock()
_refreshing = {"A": False, "B": False}
TIMEOUT = 3.0
RECORD_LIMIT = 100

UA = (
    "Mozilla/5.0 (iPhone; CPU iPhone OS 17_0 like Mac OS X) AppleWebKit/605.1.15 "
    "(KHTML, like Gecko) Version/17.0 Mobile/15E148 Safari/604.1"
)
HDRS = {
    "User-Agent": UA,
    "Accept": "application/json, text/plain, */*",
    "Accept-Language": "zh-CN,zh;q=0.9,zh-TW;q=0.8",
    "Accept-Encoding": "gzip, deflate",
    "Cache-Control": "no-cache",
    "Connection": "close",
}


def http_get(url, timeout=TIMEOUT):
    try:
        opener = urllib.request.build_opener(urllib.request.HTTPSHandler(context=_SSL_CTX))
        req = urllib.request.Request(url, headers=HDRS)
        with opener.open(req, timeout=timeout) as r:
            raw = r.read()
            if raw[:2] == b"\x1f\x8b":
                raw = gzip.decompress(raw)
            return r.getcode(), raw.decode("utf-8", "ignore")
    except urllib.error.HTTPError as e:
        return e.code, ""
    except Exception:
        return 0, ""


def pick(rec, *keys):
    for k in keys:
        v = rec.get(k)
        if v not in (None, "", [], {}):
            return v
    return ""


def to_list(v):
    if isinstance(v, list):
        return [str(x).strip() for x in v if str(x).strip() != ""]
    return [x.strip() for x in re.split(r"[,\s，、\+]+", str(v or "").strip()) if x.strip()]


def norm(rec):
    if not isinstance(rec, dict):
        return None
    d = dict(rec)
    nums = []
    for x in to_list(pick(d, "openCode", "opencode", "code", "num", "nums", "number")):
        if str(x).isdigit() and 1 <= int(x) <= 49:
            nums.append(str(int(x)).zfill(2))
    if len(nums) != 7 or len(set(nums)) != 7:
        return None
    d["openCode"] = ",".join(nums)

    yr = str(pick(d, "year", "lunarYear") or "")
    if not yr:
        m = re.match(r"^(\d{4})", str(pick(d, "openTime", "time", "date")))
        yr = m.group(1) if m else str(bj_year())
    try:
        y = int(yr)
    except Exception:
        y = bj_year()
    cur_y = bj_year()
    if y < cur_y:
        return None

    d["year"] = y
    d["wave"] = ",".join(WAVE_EXACT.get(int(n), "n") for n in nums)
    d["zodiac"] = ",".join(num_zodiac(int(n), y) for n in nums)
    if not d.get("expect"):
        d["expect"] = str(pick(d, "issue", "expect", "number", "qi", "term"))
    exp = str(d.get("expect") or "").strip()
    if exp.isdigit() and len(exp) >= 4 and int(exp[:4]) < cur_y:
        return None
    if not d.get("openTime"):
        d["openTime"] = str(pick(d, "time", "date", "open_time"))
    return d


def build_urls(pool, kind, val=""):
    cfg = POOLS[pool]
    urls = []
    for h in cfg["hosts"]:
        for t in cfg["paths"].get(kind) or cfg["paths"]["latest"]:
            urls.append(t.replace("{h}", h).replace("{v}", str(val)))
    if kind == "latest" and cfg.get("direct"):
        urls.append(cfg["direct"])
    out, seen = [], set()
    for u in urls:
        if u not in seen:
            seen.add(u)
            out.append(u)
    return out


def extract_list(o):
    if isinstance(o, list):
        return o
    if isinstance(o, dict):
        for k in ("data", "list", "rows", "result", "records", "items"):
            if k in o:
                v = o[k]
                if isinstance(v, list):
                    return v
                if isinstance(v, dict):
                    r = extract_list(v)
                    if r:
                        return r
        for v in o.values():
            if isinstance(v, list) and v and isinstance(v[0], dict):
                if any(k in v[0] for k in ("openCode", "opencode", "code", "num")):
                    return v
    return []


def dedup_sort(lst):
    seen, out = set(), []
    for r in lst:
        if not isinstance(r, dict) or not is_valid_draw(r):
            continue
        k = (str(r.get("expect") or ""), str(r.get("openCode") or ""), str(r.get("openTime") or ""))
        if k in seen:
            continue
        seen.add(k)
        out.append(r)

    def sk(r):
        e = str(r.get("expect") or "")
        return (int(e) if e.isdigit() else 0, str(r.get("openTime") or ""))

    out.sort(key=sk, reverse=True)
    return out


def fetch(pool, kind, val=""):
    urls = build_urls(pool, kind, val)
    errs = []

    def try_url(u):
        sep = "&" if "?" in u else "?"
        u2 = f"{u}{sep}_={int(time.time() * 1000)}"
        st, tx = http_get(u2)
        if st != 200 or not tx:
            return None, f"{u}->{st}"
        try:
            obj = json.loads(tx)
        except Exception:
            return None, f"{u}->非JSON"
        lst = dedup_sort([norm(x) for x in extract_list(obj) if isinstance(x, dict)])
        if lst:
            return (lst[:RECORD_LIMIT], {"url": u, "n": len(lst)}), None
        return None, f"{u}->空/不足7码/旧年份"

    futures = [_fetch_pool.submit(try_url, u) for u in urls]
    try:
        for fut in as_completed(futures, timeout=3.5):
            try:
                res, err = fut.result()
            except Exception:
                res, err = None, "异常"
            if res:
                return res[0], res[1]
            if err:
                errs.append(err)
    except Exception:
        pass
    return [], {"error": " | ".join(errs[:3]) or "timeout"}


def do_refresh(pool, force=False, min_interval=1.0):
    now = time.time()
    with _lock:
        if _refreshing[pool]:
            return bool(SNAP[pool]["latest"] or SNAP[pool]["list"])
        if not force and SNAP[pool]["updated"] and now - SNAP[pool]["updated"] < min_interval:
            return bool(SNAP[pool]["latest"] or SNAP[pool]["list"])
        _refreshing[pool] = True

    try:
        yr = str(bj_year())
        f_latest = _fetch_pool.submit(fetch, pool, "latest", "")
        f_year = _fetch_pool.submit(fetch, pool, "year", yr)
        latest_list, year_list = [], []
        try:
            latest_list, _ = f_latest.result(timeout=3.0)
        except Exception:
            pass
        try:
            year_list, _ = f_year.result(timeout=3.2)
        except Exception:
            pass

        with _lock:
            old = dict(SNAP[pool])
        old_list = [r for r in (old.get("list") or []) if is_valid_draw(r)]
        base = year_list if year_list else old_list
        merged = dedup_sort(list(latest_list) + list(base))[:RECORD_LIMIT]

        lt = merged[0] if merged else None
        if merged and lt and is_valid_draw(lt):
            y_int = lt["year"] if isinstance(lt.get("year"), int) else bj_year()
            with _lock:
                SNAP[pool] = {
                    "latest": lt,
                    "list": merged,
                    "yr": y_int,
                    "updated": time.time(),
                    "error": "",
                }
            return True
        return bool(old_list)
    finally:
        with _lock:
            _refreshing[pool] = False


def get_recent(pool, n=HISTORY_LIMIT, force=False):
    with _lock:
        snap = dict(SNAP[pool])
    fresh = snap["updated"] and (time.time() - snap["updated"] < 2.5)
    if force or not fresh or len(snap["list"]) < n:
        do_refresh(pool, force=True)
        with _lock:
            snap = dict(SNAP[pool])
    lst = [r for r in (snap["list"] or []) if is_valid_draw(r)]
    if not lst and is_valid_draw(snap.get("latest")):
        lst = [snap["latest"]]
    return lst[:n], (lst[0] if lst else snap.get("latest"))


# ==================== 5. Telegram API（极速版） ====================
_tg_u = urllib.parse.urlparse(TG_API_BASE)
TG_SCHEME = _tg_u.scheme or "https"
TG_HOST = _tg_u.hostname or "api.telegram.org"
TG_PORT = _tg_u.port or (443 if TG_SCHEME == "https" else 80)
TG_PREFIX = (_tg_u.path or "").rstrip("/")

TG_FALLBACK_IPS = [
    "149.154.167.220",
    "149.154.167.221",
    "149.154.175.50",
    "149.154.167.50",
    "91.108.56.130",
]
_dns_cache = {"ip": None, "ts": 0.0, "idx": 0}


class SNIHTTPSConnection(http.client.HTTPSConnection):
    def __init__(self, host, port, ip, connect_timeout, read_timeout, context):
        super().__init__(host, port, timeout=read_timeout, context=context)
        self._ip = ip
        self._connect_timeout = connect_timeout
        self._read_timeout = read_timeout

    def connect(self):
        sock = socket.create_connection((self._ip, self.port), self._connect_timeout)
        self.sock = self._context.wrap_socket(sock, server_hostname=self.host)
        self.sock.settimeout(self._read_timeout)


def resolve_tg_ip():
    now = time.time()
    cached = _dns_cache.get("ip")
    if cached and now - _dns_cache.get("ts", 0.0) < 600:
        return cached
    try:
        infos = socket.getaddrinfo(TG_HOST, TG_PORT, socket.AF_INET, socket.SOCK_STREAM)
        if infos:
            ip = infos[0][4][0]
            _dns_cache["ip"] = ip
            _dns_cache["ts"] = now
            return ip
    except Exception:
        pass
    idx = _dns_cache["idx"] % len(TG_FALLBACK_IPS)
    _dns_cache["idx"] += 1
    ip = TG_FALLBACK_IPS[idx]
    _dns_cache["ip"] = ip
    _dns_cache["ts"] = now
    return ip


def _http_req_via_urllib(url, http_method, headers, body, timeout, use_proxy):
    handlers = [urllib.request.HTTPSHandler(context=_SSL_CTX)]
    if use_proxy and HTTP_PROXY:
        handlers.append(urllib.request.ProxyHandler({"http": HTTP_PROXY, "https": HTTP_PROXY}))
    opener = urllib.request.build_opener(*handlers)
    req = urllib.request.Request(url, data=body, headers=headers, method=http_method)
    with opener.open(req, timeout=timeout) as r:
        return r.read().decode("utf-8", "ignore")


def _http_req_fast_direct(path, http_method, headers, body, connect_timeout, read_timeout):
    ips = []
    cached = _dns_cache.get("ip")
    if cached:
        ips.append(cached)
    dns_ip = resolve_tg_ip()
    if dns_ip and dns_ip not in ips:
        ips.insert(0, dns_ip)
    for ip in TG_FALLBACK_IPS:
        if ip not in ips:
            ips.append(ip)

    last_err = ""
    for ip in ips[:3]:
        conn = None
        try:
            conn = SNIHTTPSConnection(TG_HOST, TG_PORT, ip, connect_timeout, read_timeout, _SSL_CTX)
            hdrs = dict(headers)
            hdrs["Host"] = TG_HOST
            hdrs["Connection"] = "close"
            conn.request(http_method, path, body=body, headers=hdrs)
            resp = conn.getresponse()
            raw = resp.read().decode("utf-8", "ignore")
            _dns_cache["ip"] = ip
            _dns_cache["ts"] = time.time()
            return raw
        except Exception as e:
            last_err = str(e)
        finally:
            if conn:
                try:
                    conn.close()
                except Exception:
                    pass
    raise RuntimeError(last_err or "direct tg failed")


def tg_call(token, method, params=None, timeout=10, http_method=None):
    params = params or {}
    path = f"{TG_PREFIX}/bot{token}/{method}"
    headers = {"User-Agent": "Mozilla/5.0", "Connection": "close"}

    if http_method is None:
        http_method = "GET" if method in ("getMe", "getUpdates") else "POST"

    body = None
    full_url = TG_API_BASE + path
    if http_method == "GET":
        qs = urllib.parse.urlencode(params)
        if qs:
            full_url += "?" + qs
            path += "?" + qs
    else:
        body = json.dumps(params, ensure_ascii=False).encode("utf-8")
        headers["Content-Type"] = "application/json; charset=utf-8"

    connect_timeout = 3.5
    read_timeout = timeout
    last_err = ""

    for attempt in range(2):
        try:
            if HTTP_PROXY:
                try:
                    raw = _http_req_via_urllib(full_url, http_method, headers, body, read_timeout, use_proxy=True)
                except Exception:
                    raw = _http_req_fast_direct(path, http_method, headers, body, connect_timeout, read_timeout)
            else:
                raw = _http_req_fast_direct(path, http_method, headers, body, connect_timeout, read_timeout)
            try:
                return json.loads(raw)
            except Exception:
                return {"ok": False, "description": raw[:200]}
        except urllib.error.HTTPError as e:
            try:
                return json.loads(e.read().decode("utf-8", "ignore"))
            except Exception:
                last_err = f"HTTP {e.code}"
        except Exception as e:
            last_err = str(e)
        if attempt < 1:
            time.sleep(0.25)
    return {"ok": False, "description": last_err or "unknown"}


def tg_send(token, chat_id, text, reply_markup=None, silent=False):
    max_len = 3800
    chunks = []
    while len(text) > max_len:
        cut = text.rfind("\n", 0, max_len)
        if cut < 1000:
            cut = max_len
        chunks.append(text[:cut])
        text = text[cut:].lstrip("\n")
    chunks.append(text)
    last = None
    for idx, ch in enumerate(chunks):
        p = {
            "chat_id": chat_id,
            "text": ch,
            "parse_mode": "HTML",
            "disable_web_page_preview": True,
        }
        if silent:
            p["disable_notification"] = True
        if reply_markup and idx == len(chunks) - 1:
            p["reply_markup"] = reply_markup
        last = tg_call(token, "sendMessage", p, timeout=8)
    return last


def tg_send_async(token, chat_id, text, reply_markup=None):
    _bg_pool.submit(tg_send, token, chat_id, text, reply_markup)


def tg_send_photo(token, chat_id, photo_url, caption=None, reply_markup=None):
    p = {"chat_id": chat_id, "photo": photo_url}
    if caption:
        p["caption"] = caption[:1024]
        p["parse_mode"] = "HTML"
    if reply_markup:
        p["reply_markup"] = reply_markup
    return tg_call(token, "sendPhoto", p, timeout=12)


def tg_answer_cb(token, cb_id, text=""):
    if not cb_id:
        return
    tg_call(token, "answerCallbackQuery", {"callback_query_id": cb_id, "text": text}, timeout=5)


def tg_clear_markup(token, chat_id, message_id):
    if not chat_id or not message_id:
        return
    tg_call(token, "editMessageReplyMarkup", {
        "chat_id": chat_id,
        "message_id": message_id,
        "reply_markup": {"inline_keyboard": []},
    }, timeout=5)


# ==================== 6. 反诈风控 ====================
class AntiFraudAgent:
    FRAUD_KEYWORDS = [
        "银行卡", "收款码", "付款码", "支付宝", "微信支付",
        "usdt", "trc20", "erc20", "钱包地址", "真钱充值", "充值真钱",
        "真钱下注", "杀猪盘", "解冻费", "刷流水", "包赢", "稳赚",
        "点击链接", "代充", "博彩充值", "验证码",
    ]

    def check_text(self, text):
        low = str(text or "").lower()
        for kw in self.FRAUD_KEYWORDS:
            if kw in low:
                return False, (
                    "🛡️ <b>反诈风控代理已拦截</b>\n"
                    "检测到疑似涉诈/外部充值诱导关键词。\n"
                    f"如需充值/提现请联系官方客服 <a href=\"{CS_LINK}\">@{CS_USERNAME}</a>\n"
                    f"{CS_VERIFY_TIP}"
                )
        return True, ""


RISK = AntiFraudAgent()


# ==================== 7. 数据存储（RLock + 紧凑JSON + 异步落盘） ====================
class BetStore:
    def __init__(self, path):
        self.path = path
        self.lock = threading.RLock()
        self._dirty = False
        self._flush_running = False
        self.data = {
            "users": {}, "bets": [], "orders": [], "blacklist": {},
            "next_id": 1, "order_next_id": 1,
            "announce": {"A": list(DEFAULT_GROUPS["A"]), "B": list(DEFAULT_GROUPS["B"])},
            "last_seal_key": {"A": "", "B": ""},
            "wait_state": {},
            "last_expect": {"A": "", "B": ""},
            "announced_expect": {"A": "", "B": ""},
            "announced_sp": {"A": "", "B": ""},
        }
        self._load()

    def _load(self):
        if os.path.exists(self.path):
            try:
                with open(self.path, "r", encoding="utf-8") as f:
                    self.data = json.load(f)
            except Exception:
                pass
        self.data.setdefault("users", {})
        self.data.setdefault("bets", [])
        self.data.setdefault("orders", [])
        self.data.setdefault("blacklist", {})
        self.data.setdefault("next_id", 1)
        self.data.setdefault("order_next_id", 1)
        self.data.setdefault("announce", {})
        self.data.setdefault("last_seal_key", {"A": "", "B": ""})
        self.data.setdefault("wait_state", {})
        self.data.setdefault("last_expect", {"A": "", "B": ""})
        self.data.setdefault("announced_expect", {"A": "", "B": ""})
        self.data.setdefault("announced_sp", {"A": "", "B": ""})

        for p in ("A", "B"):
            other = "B" if p == "A" else "A"
            other_default = set(DEFAULT_GROUPS[other])
            own_default = set(DEFAULT_GROUPS[p])
            lst = [str(x) for x in self.data["announce"].get(p, [])]
            cleaned = []
            for x in lst:
                if not x.startswith("-"):
                    continue
                if x == str(CS_ID) or x in LEGACY_GROUPS:
                    continue
                if x in other_default and x not in own_default:
                    continue
                if x not in cleaned:
                    cleaned.append(x)
            for g in DEFAULT_GROUPS[p]:
                if g not in cleaned:
                    cleaned.append(g)
            self.data["announce"][p] = cleaned
        self._save()

    def _save(self):
        with self.lock:
            self._dirty = False
            try:
                tmp = self.path + ".tmp"
                with open(tmp, "w", encoding="utf-8") as f:
                    json.dump(self.data, f, ensure_ascii=False, separators=(",", ":"))
                os.replace(tmp, self.path)
            except Exception as e:
                log("保存数据库失败:", e)

    def _schedule_save(self):
        with self.lock:
            self._dirty = True
            if not self._flush_running:
                self._flush_running = True
                _bg_pool.submit(self._delayed_flush)

    def _delayed_flush(self):
        try:
            time.sleep(0.4)
            with self.lock:
                if self._dirty:
                    self._save()
        finally:
            with self.lock:
                self._flush_running = False

    def is_blacklisted(self, uid):
        with self.lock:
            return str(uid) in self.data.get("blacklist", {})

    def ban_user(self, uid, reason="", by=CS_USERNAME):
        with self.lock:
            self.data.setdefault("blacklist", {})[str(uid)] = {
                "reason": reason, "by": by, "time": bj_str()
            }
            self._save()

    def unban_user(self, uid):
        with self.lock:
            bl = self.data.setdefault("blacklist", {})
            if str(uid) in bl:
                bl.pop(str(uid), None)
                self._save()
                return True
            return False

    def list_blacklist(self):
        with self.lock:
            return dict(self.data.get("blacklist", {}))

    def set_wait(self, pool, uid, chat_id, state):
        key = f"{pool}|{uid}|{chat_id}"
        with self.lock:
            if state:
                self.data["wait_state"][key] = state
            else:
                self.data["wait_state"].pop(key, None)
            self._schedule_save()

    def get_wait(self, pool, uid, chat_id):
        with self.lock:
            return self.data["wait_state"].get(f"{pool}|{uid}|{chat_id}")

    def add_announce(self, pool, chat_id):
        cid = str(chat_id)
        if not cid.startswith("-") or cid == str(CS_ID):
            return
        with self.lock:
            lst = self.data["announce"].setdefault(pool, [])
            if cid not in [str(x) for x in lst]:
                lst.append(cid)
                self._save()

    def get_announce(self, pool):
        with self.lock:
            lst = []
            for x in self.data["announce"].get(pool, []):
                sx = str(x)
                if sx.startswith("-") and sx != str(CS_ID) and sx not in LEGACY_GROUPS:
                    if sx not in lst:
                        lst.append(sx)
            for g in DEFAULT_GROUPS[pool]:
                if g not in lst:
                    lst.append(g)
            return lst

    def ensure_user(self, uid, name="", username=""):
        uid = str(uid)
        with self.lock:
            u = self.data["users"].get(uid)
            if not u:
                u = {
                    "id": uid,
                    "name": name,
                    "username": username,
                    "balance": INIT_BALANCE,
                    "created": bj_str(),
                }
                self.data["users"][uid] = u
                self._schedule_save()
            else:
                changed = False
                if name and u.get("name") != name:
                    u["name"] = name
                    changed = True
                if username and u.get("username") != username:
                    u["username"] = username
                    changed = True
                if changed:
                    self._schedule_save()
            return dict(u)

    def set_pay_pwd(self, uid, pwd):
        uid = str(uid)
        with self.lock:
            u = self.data["users"].setdefault(uid, {
                "id": uid, "name": "", "username": "", "balance": INIT_BALANCE, "created": bj_str()
            })
            u["pay_pwd"] = str(pwd)
            self._save()

    def get_pay_pwd(self, uid):
        with self.lock:
            return str(self.data["users"].get(str(uid), {}).get("pay_pwd") or "")

    def clear_pay_pwd(self, uid):
        uid = str(uid)
        with self.lock:
            u = self.data["users"].get(uid)
            if u and "pay_pwd" in u:
                u.pop("pay_pwd", None)
                self._save()

    def get_balance(self, uid):
        with self.lock:
            return float(self.data["users"].get(str(uid), {}).get("balance", 0.0))

    def deduct_balance(self, uid, total_cost):
        uid = str(uid)
        with self.lock:
            u = self.data["users"].get(uid)
            if not u:
                return False, 0.0
            bal = float(u.get("balance", 0.0))
            if bal < total_cost:
                return False, bal
            u["balance"] = round(bal - total_cost, 2)
            self._save()
            return True, u["balance"]

    def add_balance(self, uid, delta):
        uid = str(uid)
        with self.lock:
            u = self.data["users"].setdefault(uid, {
                "id": uid, "name": "", "username": "", "balance": INIT_BALANCE, "created": bj_str()
            })
            u["balance"] = round(float(u.get("balance", 0.0)) + float(delta), 2)
            self._save()
            return u["balance"]

    def add_bets(self, bet_list):
        with self.lock:
            ids = []
            for bet in bet_list:
                bet["id"] = self.data["next_id"]
                self.data["next_id"] += 1
                bet["created"] = bj_str()
                bet["status"] = "pending"
                self.data["bets"].append(bet)
                ids.append(bet["id"])
            self._save()
            return ids

    def pending_bets_for_pool(self, pool, base_expect=None):
        with self.lock:
            out = []
            for b in self.data["bets"]:
                if b.get("pool") != pool or b.get("status") != "pending":
                    continue
                if base_expect is not None and str(b.get("base_expect") or "") != str(base_expect):
                    continue
                out.append(dict(b))
            return out

    def cancel_user_bets(self, pool, uid):
        uid = str(uid)
        with self.lock:
            cancelled = []
            total = 0.0
            for b in self.data["bets"]:
                if b.get("pool") == pool and str(b.get("user_id")) == uid and b.get("status") == "pending":
                    b["status"] = "cancelled"
                    b["cancelled_at"] = bj_str()
                    total += float(b.get("amount") or 0.0)
                    cancelled.append(b["id"])
            if cancelled:
                u = self.data["users"].setdefault(uid, {
                    "id": uid, "name": "", "username": "", "balance": INIT_BALANCE, "created": bj_str()
                })
                u["balance"] = round(float(u.get("balance", 0.0)) + total, 2)
                self._save()
            return len(cancelled), round(total, 2)

    def mark_settled(self, bet_id, status, result):
        with self.lock:
            for b in self.data["bets"]:
                if b.get("id") == bet_id and b.get("status") == "pending":
                    b["status"] = status
                    b["result"] = result
                    b["settled_at"] = bj_str()
                    self._save()
                    return True
            return False

    def user_bets(self, uid, limit=10, pool=None):
        uid = str(uid)
        with self.lock:
            arr = [
                dict(b) for b in self.data["bets"]
                if str(b.get("user_id")) == uid and (pool is None or b.get("pool") == pool)
            ]
            arr.reverse()
            return arr[:limit]

    def user_orders(self, uid, limit=10):
        uid = str(uid)
        with self.lock:
            arr = [dict(o) for o in self.data["orders"] if str(o.get("user_id")) == uid]
            arr.reverse()
            return arr[:limit]

    def user_stats(self, uid):
        uid = str(uid)
        with self.lock:
            arr = [b for b in self.data["bets"] if str(b.get("user_id")) == uid]
            profit = 0.0
            for b in arr:
                if b.get("status") in ("won", "lost", "push"):
                    profit += float((b.get("result") or {}).get("net_profit", 0.0))
            return {
                "total": len(arr),
                "won": sum(1 for b in arr if b.get("status") == "won"),
                "pending": sum(1 for b in arr if b.get("status") == "pending"),
                "profit": round(profit, 2),
            }

    def create_order(self, order):
        with self.lock:
            order["id"] = self.data["order_next_id"]
            self.data["order_next_id"] += 1
            order["created"] = bj_str()
            order["status"] = "pending"
            self.data["orders"].append(order)
            self._save()
            return order["id"]

    def get_order(self, oid):
        with self.lock:
            for o in self.data["orders"]:
                if o.get("id") == int(oid):
                    return dict(o)
            return None

    def update_order(self, oid, status, extra=None):
        with self.lock:
            for o in self.data["orders"]:
                if o.get("id") == int(oid):
                    o["status"] = status
                    o["updated"] = bj_str()
                    if extra:
                        o.update(extra)
                    self._save()
                    return dict(o)
            return None

    def pending_orders(self, limit=20):
        with self.lock:
            arr = [dict(o) for o in self.data["orders"] if o.get("status") == "pending"]
            arr.reverse()
            return arr[:limit]


STORE = BetStore(DB_FILE)
SEALED_STATE = {"A": False, "B": False}


def is_cs(user):
    return str(user.get("id") or "") == CS_ID or str(user.get("username") or "").lower() == CS_USERNAME.lower()


def broadcast(pool, text, reply_markup=None):
    token = BOTS[pool]["token"]
    targets = set(STORE.get_announce(pool))
    targets.add(CS_ID)

    def _do():
        for cid in targets:
            tg_send(token, cid, text, reply_markup)

    _bg_pool.submit(_do)


def client_display_name(order):
    return str(order.get("name") or order.get("username") or order.get("user_id") or "老板").strip()


def broadcast_recharge(pool, order):
    name = client_display_name(order)
    cur = order.get("currency") or "U"
    amt_str = fmt_currency(order.get("amount"), cur, is_withdraw=False)
    text = (
        f"(●♡◡♡●)👍👍👍\n"
        f"欢迎老板：{name}\n"
        f"成功充值：{amt_str}\n"
        f"祝老板好运连连，期期中特！"
    )
    broadcast(pool, text)


def broadcast_withdraw(pool, order):
    name = client_display_name(order)
    cur = order.get("currency") or "U"
    amt_str = fmt_currency(order.get("amount"), cur, is_withdraw=True)
    text = (
        f"꒰^ↀωↀ^꒱❤❤\n"
        f"恭喜老板：{name}\n"
        f"成功提现：{amt_str}\n"
        f"祝老板生活愉快！！"
    )
    broadcast(pool, text)


# ==================== 8. 时间判断 ====================
def now_minutes():
    now = bj_now()
    return now.hour * 60 + now.minute


def in_seal_window(pool):
    cur = now_minutes()
    sh, sm = SEAL_HM[pool]
    dh, dm = DRAW_HM[pool]
    return sh * 60 + sm <= cur < dh * 60 + dm + 2


def is_sealed(pool):
    return SEALED_STATE[pool] or in_seal_window(pool)


def after_draw_time(pool):
    cur = now_minutes()
    dh, dm = DRAW_HM[pool]
    return cur >= dh * 60 + dm


def in_draw_hot_window(pool):
    cur = now_minutes()
    dh, dm = DRAW_HM[pool]
    draw_m = dh * 60 + dm
    return (draw_m - 1) <= cur <= (draw_m + 5)


# ==================== 9. 开奖格式化 ====================
def build_history_text(pool, records):
    valid = [r for r in records if is_valid_draw(r)][:HISTORY_LIMIT]
    if not valid:
        return "❌ 暂时无法获取完整开奖数据，请稍后再试。"
    yr = valid[0].get("year") if valid[0].get("year") else bj_year()
    lines = [
        f"📜 <b>{BOTS[pool]['name']} 最近 {len(valid)} 期开奖</b>",
        f"🐎 {yr}年（{zodiac_of_year(yr)}年）| 🔴红波 🔵蓝波 🟢绿波",
        "━━━━━━━━━━━━━━━━━━━━",
    ]
    for i, r in enumerate(valid, 1):
        exp = r.get("expect") or "----"
        nums = parse_draw_nums(r)
        sp = nums[-1]
        w = WAVE_EXACT.get(sp, "n")
        emoji = WAVE_EMOJI.get(w, "⚪")
        wcn = WAVE_CN.get(w, "?")
        big = "和" if sp == 49 else ("大" if sp >= 25 else "小")
        odd = "单" if sp % 2 == 1 else "双"
        sp_z = num_zodiac(sp, yr)
        nums_str = " ".join(
            f"{n:02d}{WAVE_EMOJI.get(WAVE_EXACT.get(n, 'n'), '⚪')}" for n in nums
        )
        lines.append(
            f"{i}. {esc(exp)} | {nums_str} | 特{sp:02d}{emoji}{wcn}{sp_z}{big}{odd}"
        )
    lines.append("━━━━━━━━━━━━━━━━━━━━")
    lines.append("✅ 已开奖，请下注下一期")
    return "\n".join(lines)


def build_zodiac_text(pool, year=None):
    y = int(year or bj_year())
    own = zodiac_of_year(y)
    lines = [
        f"🐉 <b>十二生肖对照（{y}年 {own}年）</b>",
        "本命取01，倒推加1，每隔12号成组至49",
        "🔴红波 🔵蓝波 🟢绿波",
        "━━━━━━━━━━━━━━━━━━━━",
    ]
    for r in zodiac_rows(y):
        tag = "（本命）" if r["cur"] else ""
        lines.append(f"<b>{r['zodiac']}{tag}</b>：" + " ".join(colored_ball_plain(n, y) for n in r["nums"]))
    return "\n".join(lines)


def fmt_ball(n, year, special=False):
    return colored_ball(n, year, special)


# ==================== 10. 下注解析 ====================
def normalize_bet_text(text):
    s = str(text or "").strip()
    s = s.replace("：", " ").replace(":", " ").replace("，", " ").replace(",", " ")
    return re.sub(r"\s+", " ", s)


CN_NUM = {"二": 2, "三": 3, "四": 4, "五": 5, "2": 2, "3": 3, "4": 4, "5": 5}


def parse_lianxiao(line):
    s = normalize_bet_text(line)
    s = re.sub(r"^(下注|投注|押注|bet)\s*", "", s, flags=re.I).strip()
    m = re.match(r"^([二三四五2-5])连肖\s*(.+)$", s)
    if not m:
        return None, None

    cnt = CN_NUM.get(m.group(1))
    if not cnt:
        return None, "连肖格式错误"
    rest = m.group(2).strip()

    if "押" in rest or "压" in rest:
        zs_part, amt_part = re.split(r"[押压]", rest, maxsplit=1)
    else:
        toks = rest.split()
        if len(toks) < 2:
            return None, f"格式：{m.group(1)}连肖{'猪狗' if cnt == 2 else '猪狗马'}押50"
        zs_part, amt_part = " ".join(toks[:-1]), toks[-1]

    amt_part = amt_part.strip()
    if not re.match(r"^\d+(?:\.\d+)?$", amt_part):
        return None, "金额必须为数字，例如：二连肖猪狗押50"
    amt = float(amt_part)
    if amt <= 0:
        return None, "金额必须大于0"

    zs = re.findall(r"[鼠牛虎兔龙蛇马羊猴鸡狗猪]", zs_part)
    if len(zs) != cnt:
        return None, f"❌ {LIANXIAO_CN[cnt]}必须正好选择 {cnt} 个生肖，不多不少。您输入了 {len(zs)} 个。"
    if len(set(zs)) != cnt:
        return None, f"❌ {LIANXIAO_CN[cnt]}不能选择重复生肖。"
    cleaned = re.sub(r"[鼠牛虎兔龙蛇马羊猴鸡狗猪\s,，、]+", "", zs_part)
    if cleaned:
        return None, "生肖格式有误，请只输入生肖，例如：二连肖猪狗押50"

    return ("连肖", ",".join(zs), amt), None


def parse_single_bet(line):
    lx_res, lx_err = parse_lianxiao(line)
    if lx_res:
        return lx_res, None
    if lx_err:
        return None, lx_err

    s = normalize_bet_text(line)
    s = re.sub(r"^(下注|投注|押注|bet)\s*", "", s, flags=re.I).strip()
    if not s:
        return None, ""

    m = re.match(r"^特码\s*(.+)$", s)
    if m:
        rest = m.group(1).strip()
        if "押" in rest or "压" in rest:
            nums_part, amt_part = re.split(r"[押压]", rest, maxsplit=1)
        else:
            toks = rest.split()
            if len(toks) < 2:
                return None, "格式：特码08 押10 或 特码08 18 押10"
            nums_part, amt_part = " ".join(toks[:-1]), toks[-1]
        amt_part = amt_part.strip()
        if not re.match(r"^\d+(?:\.\d+)?$", amt_part):
            return None, "金额必须为数字，例如：特码08 押10"
        nums = re.findall(r"\d{1,2}", nums_part)
        if not nums:
            return None, "请输入特码号码01-49"
        clean = []
        for x in nums:
            v = int(x)
            if not (1 <= v <= 49):
                return None, "特码号码必须在01-49之间"
            clean.append(f"{v:02d}")
        return ("特码", ",".join(clean), float(amt_part)), None

    m = re.match(r"^特(大|小|单|双)\s*(?:押|压)?\s*(\d+(?:\.\d+)?)$", s)
    if m:
        return ("特大小单双", m.group(1), float(m.group(2))), None

    m = re.match(r"^特肖\s*([鼠牛虎兔龙蛇马羊猴鸡狗猪])\s*(?:押|压)?\s*(\d+(?:\.\d+)?)$", s)
    if m:
        return ("特肖", m.group(1), float(m.group(2))), None

    m = re.match(r"^(?:平特一肖|平特肖|一肖)\s*([鼠牛虎兔龙蛇马羊猴鸡狗猪])\s*(?:押|压)?\s*(\d+(?:\.\d+)?)$", s)
    if m:
        return ("平特肖", m.group(1), float(m.group(2))), None

    m = re.match(r"^(?:特)?(红波|蓝波|绿波|红|蓝|绿)\s*(?:押|压)?\s*(\d+(?:\.\d+)?)$", s)
    if m:
        t = m.group(1)
        t = t if t.endswith("波") else t + "波"
        return ("波色", t, float(m.group(2))), None

    return None, (
        "无法识别下注格式，支持：\n"
        "<code>特码08 押10</code> / <code>特码08 18 押10</code>\n"
        "<code>特双 押88</code> / <code>特大 押88</code> / <code>特小 押88</code> / <code>特单 押88</code>\n"
        "<code>特肖龙 押10</code>\n"
        "<code>一肖蛇 押100</code> / <code>平特一肖兔 1000</code>\n"
        "<code>红波 押10</code> / <code>蓝波 押10</code> / <code>绿波 押10</code>\n"
        "<b>连肖：</b>\n"
        "<code>二连肖猪狗押50</code>（4.2倍，含马3.8）\n"
        "<code>三连肖猪狗马押50</code>（11.5倍，含马9.5）\n"
        "<code>四连肖猪狗马兔押50</code>（31倍，含马29.8）\n"
        "<code>五连肖猪狗马兔龙押50</code>（100倍，含马88）"
    )


def bet_odds(bet_type, target):
    if bet_type == "特码":
        return ODDS["特码"]
    if bet_type == "特大小单双":
        return ODDS["特大小单双"]
    if bet_type == "特肖":
        return ODDS["特肖_马"] if target == "马" else ODDS["特肖_其他"]
    if bet_type == "平特肖":
        return ODDS["平特肖_马"] if target == "马" else ODDS["平特肖_其他"]
    if bet_type == "波色":
        return ODDS["红波"] if target == "红波" else ODDS["蓝波"]
    if bet_type == "连肖":
        zs = [z for z in str(target or "").split(",") if z]
        cnt = len(zs)
        normal, horse = LIANXIAO_ODDS.get(cnt, (0.0, 0.0))
        return horse if "马" in zs else normal
    return 0.0


def bet_label(bet):
    bt = bet.get("bet_type")
    tg = str(bet.get("target") or "")
    if bt == "平特肖":
        return f"平特一肖{tg}"
    if bt == "特肖":
        return f"特肖{tg}"
    if bt == "特大小单双":
        return f"特{tg}"
    if bt == "特码":
        return f"特码{tg}"
    if bt == "波色":
        return tg
    if bt == "连肖":
        zs = [z for z in tg.split(",") if z]
        return f"{LIANXIAO_CN.get(len(zs), str(len(zs)) + '连肖')}{''.join(zs)}"
    return f"{bt}{tg}"


def build_bet_orders(pool, uid, chat_id, bet_type, target, amount, base_expect):
    base = {
        "pool": pool,
        "user_id": str(uid),
        "chat_id": chat_id,
        "base_expect": str(base_expect or ""),
    }
    if bet_type == "特码":
        orders = []
        for num in [x for x in target.split(",") if x]:
            o = dict(base)
            o.update({"bet_type": "特码", "target": num, "amount": amount})
            orders.append(o)
        return orders, amount * len(orders)

    o = dict(base)
    o.update({"bet_type": bet_type, "target": target, "amount": amount})
    return [o], amount


# ==================== 11. 结算 ====================
def judge_bet(bet, rec):
    yr = rec.get("year") or bj_year()
    nums = parse_draw_nums(rec)
    if not is_valid_draw(rec):
        return "lost", 0.0, "开奖号码无效", 0.0

    sp = nums[-1]
    w_sp = WAVE_EXACT.get(sp, "n")
    z_sp = num_zodiac(sp, yr)
    all_z = [num_zodiac(n, yr) for n in nums]
    all_z_set = set(all_z)
    bt = str(bet.get("bet_type") or "")
    tg = str(bet.get("target") or "")
    amt = float(bet.get("amount") or 0.0)

    if bt == "特码":
        if int(tg) == sp:
            mult = ODDS["特码"]
            payout = amt * mult
            return "won", payout, f"特码命中 {colored_ball_plain(sp, yr, True)}", payout - amt
        return "lost", 0.0, f"特码 {sp:02d} 未命中", -amt

    if bt == "特大小单双":
        if sp == 49:
            return "push", amt, "特码49和局，退回本金", 0.0
        is_big = 25 <= sp <= 48
        is_small = 1 <= sp <= 24
        is_odd = sp % 2 == 1
        win = (
            (tg == "大" and is_big) or
            (tg == "小" and is_small) or
            (tg == "单" and is_odd) or
            (tg == "双" and not is_odd)
        )
        if win:
            mult = ODDS["特大小单双"]
            payout = amt * mult
            return "won", payout, f"特{tg}命中，特码 {colored_ball_plain(sp, yr, True)}", payout - amt
        return "lost", 0.0, f"特{tg}未命中，特码 {sp:02d}", -amt

    if bt == "特肖":
        if z_sp == tg:
            mult = ODDS["特肖_马"] if tg == "马" else ODDS["特肖_其他"]
            payout = amt * mult
            return "won", payout, f"特肖{tg}命中，{colored_ball_plain(sp, yr, True)}", payout - amt
        return "lost", 0.0, f"特肖{tg}未中，特码 {sp:02d} 属{z_sp}", -amt

    if bt == "平特肖":
        if tg in all_z_set:
            mult = ODDS["平特肖_马"] if tg == "马" else ODDS["平特肖_其他"]
            payout = amt * mult
            return "won", payout, f"平特肖{tg}命中，开奖号码含{tg}", payout - amt
        return "lost", 0.0, f"平特肖{tg}未中", -amt

    if bt == "波色":
        want = {"红波": "red", "蓝波": "blue", "绿波": "green"}.get(tg, "")
        if w_sp == want:
            mult = ODDS[tg]
            payout = amt * mult
            return "won", payout, f"{tg}命中，特码 {colored_ball_plain(sp, yr, True)}", payout - amt
        return "lost", 0.0, f"{tg}未中，特码 {sp:02d} 为{WAVE_FULL.get(w_sp, '?')}", -amt

    if bt == "连肖":
        zs = [z for z in tg.split(",") if z]
        if zs and all(z in all_z_set for z in zs):
            mult = bet_odds("连肖", tg)
            payout = amt * mult
            label = f"{LIANXIAO_CN.get(len(zs), '连肖')}{''.join(zs)}"
            return "won", payout, f"{label}命中，开奖号码生肖含{''.join(zs)}", payout - amt
        label = f"{LIANXIAO_CN.get(len(zs), '连肖')}{''.join(zs)}"
        return "lost", 0.0, f"{label}未中", -amt

    return "lost", 0.0, "未知类型", -amt


# ==================== 12. 封盘播报 ====================
def build_seal_broadcast(pool, base_expect=None):
    if base_expect is None:
        _, lt = get_recent(pool, 2, force=False)
        base_expect = str((lt or {}).get("expect") or "")
    bets = STORE.pending_bets_for_pool(pool, base_expect if base_expect else None)
    users = set(str(b.get("user_id")) for b in bets)
    total = sum(float(b.get("amount") or 0.0) for b in bets)
    lines = [
        BOTS[pool]["title"],
        f"盘口：{BOTS[pool]['name']}",
        f"本期人数：{len(users)}",
        f"列表总分：{total:.0f}",
    ]
    if base_expect:
        lines.append(f"期号基准：{esc(base_expect)}")
    lines.append("-----本期下注玩家-----")
    if not bets:
        lines.append("本期暂无下注")
    else:
        for b in bets:
            label = bet_label(b)
            amt = float(b.get("amount") or 0.0)
            o = bet_odds(b.get("bet_type"), str(b.get("target") or ""))
            lines.append(f"私 [{mask_uid(b.get('user_id'))}] {label} {amt:.0f}({o}赔率)")
    return "\n".join(lines)


def send_seal_broadcast(pool, base_expect):
    text = (
        f"本期已封盘\n\n"
        f"期号：{esc(base_expect or '-')}\n"
        f"状态：本期已停止接收下注。\n\n"
        f"祝所有老板今晚爆庄（中大奖发大财）"
    )
    token = BOTS[pool]["token"]
    targets = set(STORE.get_announce(pool))
    targets.add(CS_ID)

    def _do():
        for cid in targets:
            tg_send_photo(token, cid, SEAL_IMAGE_URL)
            tg_send(token, cid, text)
            tg_send(token, cid, build_seal_broadcast(pool, base_expect))

    _bg_pool.submit(_do)


# ==================== 13. 开奖结算 & 群播报 ====================
def announce_and_settle_pool(pool, rec):
    if not is_valid_draw(rec):
        return
    exp = str(rec.get("expect") or "")
    if not exp or not exp.startswith(str(bj_year())):
        return

    nums = parse_draw_nums(rec)
    sp = nums[-1]
    sp_str = str(sp)
    exp_n = expect_num(exp)

    with STORE.lock:
        ann_exp = str(STORE.data.get("announced_expect", {}).get(pool) or "")
        ann_sp = str(STORE.data.get("announced_sp", {}).get(pool) or "")
        if ann_exp == exp and ann_sp == sp_str:
            return

    by_chat = {}
    pending = STORE.pending_bets_for_pool(pool)
    for bet in pending:
        base = str(bet.get("base_expect") or "")
        if base == exp:
            continue
        base_n = expect_num(base)
        if base_n and exp_n and exp_n <= base_n:
            continue
        win, payout, detail, net = judge_bet(bet, rec)
        if payout > 0:
            STORE.add_balance(bet["user_id"], payout)
        if STORE.mark_settled(bet["id"], win, {
            "expect": exp,
            "win": win,
            "payout": round(payout, 2),
            "net_profit": round(net, 2),
            "detail": detail,
            "sp": sp_str,
        }):
            key = (bet["user_id"], bet["chat_id"])
            by_chat.setdefault(key, []).append((bet, win, payout, detail, net))

    with STORE.lock:
        STORE.data.setdefault("announced_expect", {})[pool] = exp
        STORE.data.setdefault("last_expect", {})[pool] = exp
        STORE.data.setdefault("announced_sp", {})[pool] = sp_str
        STORE._save()

    cfg = BOTS[pool]
    token = cfg["token"]
    yr = rec.get("year") or bj_year()
    w_sp = WAVE_EXACT.get(sp, "n")
    emoji_sp = WAVE_EMOJI.get(w_sp, "⚪")
    wcn_sp = WAVE_CN.get(w_sp, "?")

    colored_line = " ".join(colored_ball_plain(n, yr) for n in nums)
    big = "和" if sp == 49 else ("大" if sp >= 25 else "小")
    odd = "单" if sp % 2 == 1 else "双"
    wave_line = f"{emoji_sp}{wcn_sp}{big}{odd}"

    winners_broadcast = []
    with STORE.lock:
        for b in STORE.data["bets"]:
            if b.get("pool") != pool or b.get("status") != "won":
                continue
            res = b.get("result") or {}
            if str(res.get("expect") or "") != exp:
                continue
            payout = float(res.get("payout") or 0.0)
            o = bet_odds(b.get("bet_type"), str(b.get("target") or ""))
            winners_broadcast.append(
                f"私 [{mask_uid(b.get('user_id'))}] {bet_label(b)} {payout:.1f} (赔率：{o})"
            )

    big_reminder = (
        "🔔🔔🔔🔔🔔🔔🔔🔔🔔🔔\n"
        "<b><u>【 已　开　奖　，　请　下　注　下　一　期 】</u></b>\n"
        "<b><u>没中奖的不要灰心，看准点下一个爆庄的就是你</u></b>\n"
        "🔔🔔🔔🔔🔔🔔🔔🔔🔔🔔"
    )

    bcast = [
        cfg["title"],
        f"盘口：{cfg['name']}",
        f"◆期号：{esc(exp)}",
        f"◆本期结果：{colored_line}",
        wave_line,
        "",
        "本期中奖玩家：",
    ]
    if winners_broadcast:
        bcast.extend(winners_broadcast)
    else:
        bcast.append("无")
    bcast.append("")
    bcast.append(big_reminder)

    broadcast(pool, "\n".join(bcast))

    for (uid, chat_id), items in by_chat.items():
        bal = STORE.get_balance(uid)
        total_payout = sum(x[2] for x in items)
        total_net = sum(x[4] for x in items)
        lines = [
            f"🔔 开奖结算 · {cfg['name']}",
            f"期号：<b>{esc(exp)}</b>",
            f"开奖：{' '.join(fmt_ball(n, yr) for n in nums[:-1])} + {fmt_ball(sp, yr, True)}",
            f"特码：<b>{sp:02d}{emoji_sp}{wcn_sp}{num_zodiac(sp, yr)}</b>",
            "━━━━━━━━━━━━━━━━━━━━",
        ]
        for bet, st, payout, detail, net in items:
            icon = "🎉 中奖" if st == "won" else ("↩️ 和局" if st == "push" else "📉 未中")
            lines.append(
                f"{icon} | {esc(bet['bet_type'])} {esc(bet['target'])} | 押{float(bet['amount']):.0f}\n"
                f"  {esc(detail)} | 派彩 {payout:.2f} | 净盈亏 {net:+.2f}"
            )
        lines.append("━━━━━━━━━━━━━━━━━━━━")
        lines.append(f"💰 本次派彩合计：<b>{total_payout:.2f}</b> | 净盈亏：<b>{total_net:+.2f}</b>")
        lines.append(f"当前余额：<b>{bal:.2f}</b>")
        lines.append("")
        lines.append(big_reminder)
        tg_send_async(token, chat_id, "\n".join(lines))


# ==================== 14. 后台同步 ====================
def init_baseline_expect():
    for p in ("A", "B"):
        try:
            recs, lt = get_recent(p, 5, force=True)
            rec = lt if is_valid_draw(lt) else (recs[0] if recs else None)
            exp = str((rec or {}).get("expect") or "")
            if exp and exp.startswith(str(bj_year())):
                with STORE.lock:
                    STORE.data.setdefault("last_expect", {})[p] = exp
                    if is_valid_draw(rec):
                        nums = parse_draw_nums(rec)
                        STORE.data.setdefault("announced_expect", {})[p] = exp
                        STORE.data.setdefault("announced_sp", {})[p] = str(nums[-1])
                    STORE._save()
                log(f"[{p}] 启动基准期号={exp}")
        except Exception as e:
            log(f"[{p}] 初始化基准异常:", e)


def sync_pool_worker(pool):
    while True:
        try:
            HEARTBEATS[f"sync_{pool}"] = time.time()
            today = bj_now().strftime("%Y-%m-%d")
            in_win = in_seal_window(pool)
            SEALED_STATE[pool] = in_win

            if in_win:
                with STORE.lock:
                    already = STORE.data.get("last_seal_key", {}).get(pool) == today
                if not already:
                    with STORE.lock:
                        STORE.data.setdefault("last_seal_key", {})[pool] = today
                        STORE._save()
                    _, lt = get_recent(pool, 2, force=False)
                    base_exp = str((lt or {}).get("expect") or "")
                    send_seal_broadcast(pool, base_exp)

            min_int = 0.35 if in_draw_hot_window(pool) else 1.0
            do_refresh(pool, force=False, min_interval=min_int)

            with _lock:
                rec = SNAP[pool].get("latest")
            if not is_valid_draw(rec):
                time.sleep(0.5)
                continue

            exp = str(rec.get("expect") or "")
            if not exp.startswith(str(bj_year())):
                time.sleep(0.5)
                continue

            exp_n = expect_num(exp)
            with STORE.lock:
                last_n = expect_num(STORE.data.get("last_expect", {}).get(pool) or "")

            if after_draw_time(pool):
                if exp_n > last_n:
                    announce_and_settle_pool(pool, rec)
                elif last_n == 0:
                    with STORE.lock:
                        STORE.data.setdefault("last_expect", {})[pool] = exp
                        STORE._save()
            elif exp_n > 0 and last_n == 0:
                with STORE.lock:
                    STORE.data.setdefault("last_expect", {})[pool] = exp
                    STORE._save()
        except Exception as e:
            log(f"[sync {pool}] 异常:", e)
        time.sleep(0.5)


# ==================== 15. 键盘 ====================
def grid_keyboard():
    return {
        "keyboard": [
            [{"text": "🟢 开始"}, {"text": "📋 近期投注账单"}, {"text": "🥇 个人中心"}],
            [{"text": "🏦 余额"}, {"text": "📜 历史开奖"}, {"text": "🧾 流水"}],
            [{"text": "💰 充值"}, {"text": "💸 提现"}, {"text": "💬 客服"}],
            [{"text": "❌ 取消下注/改单"}],
        ],
        "resize_keyboard": True,
        "is_persistent": True,
        "one_time_keyboard": False,
    }


def remove_keyboard():
    return {"remove_keyboard": True}


def unban_keyboard(pool, target_uid):
    return {
        "inline_keyboard": [[
            {"text": f"✅ 解除拉黑用户 {target_uid}", "callback_data": f"cs_unban:{pool}:{target_uid}"}
        ]]
    }


def send_welcome(pool, chat_id, is_group=False):
    if is_group:
        tg_send(
            BOTS[pool]["token"],
            chat_id,
            "群里直接发「历史记录」查看近20期开奖，发「客服」联系官方客服。",
            remove_keyboard(),
        )
        return

    sh, sm = SEAL_HM[pool]
    dh, dm = DRAW_HM[pool]
    text = (
        f"🟢 <b>{BOTS[pool]['title']}</b>\n\n"
        f"⏰ 封盘时间：<b>{sh:02d}:{sm:02d}</b>\n"
        f"🎯 开奖时间：<b>{dh:02d}:{dm:02d}</b>\n\n"
        "底部九宫格按钮：\n"
        "🟢开始｜📋近期投注账单｜🥇个人中心\n"
        "🏦余额｜📜历史开奖｜🧾流水\n"
        "💰充值｜💸提现｜💬客服\n\n"
        "波色标记：🔴红波 🔵蓝波 🟢绿波\n"
        "━━━━━━━━━━━━━━━━━━━━\n"
        "【特码】第7个开奖号，48.5倍。\n"
        "格式：<code>特码08 押10</code> / <code>特码08 18 押10</code>\n"
        "【特大小单双】01-24小，25-48大，49和局，2.02倍。\n"
        "格式：<code>特双 押88</code>\n"
        "【特肖】马9倍，其他12倍。\n"
        "格式：<code>特肖龙 押10</code>\n"
        "【平特肖】7个号中出现即中，马1.80倍，其他2.01倍。\n"
        "格式：<code>一肖蛇 押100</code> / <code>平特一肖兔 1000</code>\n"
        "【波色】看特码波色，红波2.45倍，蓝波/绿波2.85倍。\n"
        "格式：<code>红波 押10</code>\n"
        "━━━━━━━━━━━━━━━━━━━━\n"
        "<b>【连肖玩法】</b>（7个开奖号生肖包含所选全部生肖即中，顺序不限）\n"
        "• 二连肖：选2个生肖，<b>4.2倍</b>（含马3.8倍）\n"
        "  格式：<code>二连肖猪狗押50</code>\n"
        "• 三连肖：选3个生肖，<b>11.5倍</b>（含马9.5倍）\n"
        "  格式：<code>三连肖猪狗马押50</code>\n"
        "• 四连肖：选4个生肖，<b>31倍</b>（含马29.8倍）\n"
        "  格式：<code>四连肖猪狗马兔押50</code>\n"
        "• 五连肖：选5个生肖，<b>100倍</b>（含马88倍）\n"
        "  格式：<code>五连肖猪狗马兔龙押50</code>\n"
        "━━━━━━━━━━━━━━━━━━━━\n"
        f"充值最低：人民币 {MIN_DEPOSIT_RMB:.0f} 起 / U {MIN_DEPOSIT_U:.0f} 起\n"
        "提现需设置6位纯数字密码，请妥善保管。\n"
        f"官方客服：<a href=\"{CS_LINK}\">@{CS_USERNAME}</a>\n"
        f"{CS_VERIFY_TIP}"
    )
    tg_send(BOTS[pool]["token"], chat_id, text, grid_keyboard())


def send_bill(pool, chat_id, uid):
    bets = STORE.user_bets(uid, limit=15, pool=pool)
    bal = STORE.get_balance(uid)
    with _lock:
        lt = SNAP[pool].get("latest")
    base_exp = str((lt or {}).get("expect") or "-") if is_valid_draw(lt) else "-"
    pending = [b for b in bets if b.get("status") == "pending"]
    pending_total = sum(float(b.get("amount") or 0) for b in pending)

    lines = [
        "📋 <b>近期投注账单</b>",
        f"盘口：{BOTS[pool]['name']}",
        f"当前基准期号：<b>{esc(base_exp)}</b>",
        f"待开奖注单：{len(pending)}笔 / 共 <b>{pending_total:.0f}</b>",
        f"当前余额：<b>{bal:.2f}</b>",
        "━━━━━━━━━━━━━━━━━━━━",
    ]
    if not bets:
        lines.append("暂无投注记录")
    else:
        st_map = {
            "pending": "⏳待开奖",
            "won": "🎉中奖",
            "lost": "📉未中",
            "push": "↩️和局",
            "cancelled": "❌已取消",
        }
        for b in bets:
            st = st_map.get(b.get("status"), "?")
            res = b.get("result") or {}
            extra = ""
            if res:
                extra = f" | 开奖:{esc(res.get('expect'))} 派彩:{float(res.get('payout') or 0):.2f}"
            lines.append(
                f"#{b['id']} {bet_label(b)} 押{float(b.get('amount') or 0):.0f} [{st}]\n"
                f"  基准期:{esc(b.get('base_expect') or '-')} | {b.get('created')}{extra}"
            )
    tg_send(BOTS[pool]["token"], chat_id, "\n".join(lines), grid_keyboard())


def send_profile(pool, chat_id, uid):
    bal = STORE.get_balance(uid)
    st = STORE.user_stats(uid)
    with STORE.lock:
        u = dict(STORE.data["users"].get(str(uid), {}))
    has_pwd = "已设置" if STORE.get_pay_pwd(uid) else "未设置"
    text = (
        f"🥇 <b>个人中心</b>\n"
        f"用户名：@{esc(u.get('username') or '-')}\n"
        f"昵称：{esc(u.get('name') or '-')}\n"
        f"盘口：{BOTS[pool]['name']} ({pool})\n"
        f"提现密码：{has_pwd}\n"
        f"━━━━━━━━━━━━━━━━━━━━\n"
        f"💰 当前余额：<b>{bal:.2f}</b>\n"
        f"📋 总注单：{st['total']} | 中奖：{st['won']} | 待开奖：{st['pending']}\n"
        f"📈 累计净盈亏：<b>{st['profit']:+.2f}</b>"
    )
    tg_send(BOTS[pool]["token"], chat_id, text, grid_keyboard())


def send_balance(pool, chat_id, uid):
    bal = STORE.get_balance(uid)
    tg_send(BOTS[pool]["token"], chat_id, f"🏦 <b>我的余额</b>\n当前余额：<b>{bal:.2f}</b>", grid_keyboard())


def send_history(pool, chat_id, is_group=False):
    kb = remove_keyboard() if is_group else grid_keyboard()
    with _lock:
        lst = [r for r in (SNAP[pool]["list"] or []) if is_valid_draw(r)]
    if len(lst) >= HISTORY_LIMIT:
        tg_send(BOTS[pool]["token"], chat_id, build_history_text(pool, lst[:HISTORY_LIMIT]), kb)
        _bg_pool.submit(do_refresh, pool, False, 1.0)
    else:
        recs, _ = get_recent(pool, HISTORY_LIMIT, force=True)
        tg_send(BOTS[pool]["token"], chat_id, build_history_text(pool, recs[:HISTORY_LIMIT]), kb)


def send_flow(pool, chat_id, uid):
    bets = STORE.user_bets(uid, 10, pool=pool)
    orders = STORE.user_orders(uid, 10)
    lines = ["🧾 <b>最近流水（投注/充提）</b>", "━━━━━━━━━━━━━━━━━━━━"]
    if orders:
        lines.append("<b>【充提订单】</b>")
        for o in orders:
            tcn = "充值" if o["type"] == "deposit" else "提现"
            cur = o.get("currency") or "U"
            amt_str = fmt_currency(o.get("amount"), cur, is_withdraw=(o["type"] == "withdraw"))
            stcn = {"pending": "待客服确认", "confirmed": "已确认", "rejected": "已拒绝"}.get(o.get("status"), o.get("status"))
            lines.append(f"#{o['id']} {tcn} {amt_str} [{stcn}] {o.get('created')}")
    else:
        lines.append("暂无充提订单")
    lines.append("───")
    if bets:
        lines.append("<b>【最近投注】</b>")
        for b in bets:
            st_cn = {"pending": "待开奖", "won": "中奖", "lost": "未中", "push": "和局", "cancelled": "已取消"}.get(b.get("status"), "?")
            lines.append(f"#{b['id']} {bet_label(b)} 押{float(b.get('amount', 0)):.0f} [{st_cn}] {b.get('created')}")
    else:
        lines.append("暂无投注记录")
    tg_send(BOTS[pool]["token"], chat_id, "\n".join(lines), grid_keyboard())


def send_service(pool, chat_id, is_group=False):
    kb = remove_keyboard() if is_group else grid_keyboard()
    tg_send(BOTS[pool]["token"], chat_id, (
        f"💬 <b>官方客服</b>\n\n"
        f"客服飞机用户名：<a href=\"{CS_LINK}\">@{CS_USERNAME}</a>\n"
        f"{CS_VERIFY_TIP}\n\n"
        "点击上方 @cc0549888 即可联系客服办理充值、提现。"
    ), kb)


def prompt_recharge(pool, chat_id):
    kb = {
        "inline_keyboard": [
            [{"text": "💬 联系客服 @cc0549888", "url": CS_LINK}],
            [{"text": "✅ 确认充值", "callback_data": f"confirm_dep:{pool}"}],
        ]
    }
    tg_send(BOTS[pool]["token"], chat_id, (
        f"💰 <b>充值申请</b>\n\n"
        f"请联系客服 <a href=\"{CS_LINK}\">@{CS_USERNAME}</a> 完成充值。\n"
        f"{CS_VERIFY_TIP}\n"
        f"最低充值：人民币 <b>{MIN_DEPOSIT_RMB:.0f}</b> 起，U <b>{MIN_DEPOSIT_U:.0f}</b> 起。\n"
        f"确认后点击下方【✅ 确认充值】，再输入充值金额：\n"
        f"• U 请输入如：<code>500U</code>\n"
        f"• 人民币请输入如：<code>500人民币</code>\n"
        f"• 纯数字默认按 U 处理\n\n"
        f"⚠️ <b>重要提示：</b>请如实提交，如果恶意 P 图戏耍客服，一经核实将<b>永久封号</b>！"
    ), kb)


def prompt_withdraw(pool, chat_id):
    kb = {
        "inline_keyboard": [
            [{"text": "💬 联系客服 @cc0549888", "url": CS_LINK}],
            [{"text": "✅ 确认提现", "callback_data": f"confirm_wd:{pool}"}],
        ]
    }
    tg_send(BOTS[pool]["token"], chat_id, (
        f"💸 <b>提现申请</b>\n\n"
        f"请联系客服 <a href=\"{CS_LINK}\">@{CS_USERNAME}</a> 办理提现。\n"
        f"{CS_VERIFY_TIP}\n"
        f"提现需要验证 6 位纯数字提现密码。\n"
        f"确认后点击下方【✅ 确认提现】开始。\n\n"
        f"⚠️ 严禁恶意 P 图戏耍客服，一经核实将<b>永久封号</b>！"
    ), kb)


def do_cancel_all(pool, chat_id, uid):
    if is_sealed(pool):
        tg_send(BOTS[pool]["token"], chat_id,
                f"⛔ 已到封盘时间（{SEAL_HM[pool][0]:02d}:{SEAL_HM[pool][1]:02d}），禁止取消或修改下注。",
                grid_keyboard())
        return
    cnt, refund = STORE.cancel_user_bets(pool, uid)
    if cnt == 0:
        tg_send(BOTS[pool]["token"], chat_id, "当前没有可取消的待开奖下注。", grid_keyboard())
    else:
        tg_send(BOTS[pool]["token"], chat_id, (
            f"✅ 已全部取消 {cnt} 笔下注，退回 <b>{refund:.2f}</b>。\n"
            f"当前余额：<b>{STORE.get_balance(uid):.2f}</b>\n"
            "请重新发送下注指令进行改单。"
        ), grid_keyboard())


def cs_order_keyboard(order):
    oid = order["id"]
    uid = str(order["user_id"])
    pool = order["pool"]
    if STORE.is_blacklisted(uid):
        ban_row = [{"text": f"✅ 解除拉黑用户 {uid}", "callback_data": f"cs_unban:{pool}:{uid}"}]
    else:
        ban_row = [{"text": "🚫 拉黑该用户", "callback_data": f"cs_ban:{pool}:{uid}"}]
    return {
        "inline_keyboard": [
            [
                {"text": "✅ 手动确认", "callback_data": f"cs_ok:{pool}:{oid}"},
                {"text": "❌ 拒绝", "callback_data": f"cs_no:{pool}:{oid}"},
            ],
            ban_row,
        ]
    }


def create_and_notify_order(pool, uid, chat_id, username, full_name, otype, amount, currency="U"):
    order = {
        "pool": pool,
        "user_id": str(uid),
        "chat_id": chat_id,
        "username": username,
        "name": full_name,
        "type": otype,
        "amount": float(amount),
        "currency": currency,
        "status": "pending",
    }
    oid = STORE.create_order(order)
    o = STORE.get_order(oid)
    type_cn = "充值" if otype == "deposit" else "提现"
    amt_str = fmt_currency(amount, currency, is_withdraw=(otype == "withdraw"))
    token = BOTS[pool]["token"]
    msg = (
        f"🆕 <b>客服待确认 · {type_cn}申请</b>\n"
        f"订单号：#{oid}\n"
        f"盘口：{BOTS[pool]['name']} ({pool})\n"
        f"用户：{esc(full_name or '')} (@{esc(username or '-')}) / ID: {uid}\n"
        f"金额：<b>{amt_str}</b>\n"
        f"状态：等待客服 @{CS_USERNAME} 手动确认"
    )

    def _notify():
        res = tg_send(token, CS_ID, msg, cs_order_keyboard(o))
        if not res or not res.get("ok"):
            for g in DEFAULT_GROUPS[pool]:
                tg_send(token, g, "【订单通知-客服请处理】\n" + msg, cs_order_keyboard(o))

    _bg_pool.submit(_notify)
    return o


def submit_deposit(pool, uid, chat_id, username, full_name, amt, currency):
    if currency == "人民币" and amt < MIN_DEPOSIT_RMB:
        tg_send(BOTS[pool]["token"], chat_id,
                f"❌ 人民币充值最低 {MIN_DEPOSIT_RMB:.0f} 起，您输入的是 {fmt_currency(amt, currency)}。",
                grid_keyboard())
        return
    if currency == "U" and amt < MIN_DEPOSIT_U:
        tg_send(BOTS[pool]["token"], chat_id,
                f"❌ U 充值最低 {MIN_DEPOSIT_U:.0f} 起，您输入的是 {fmt_currency(amt, currency)}。",
                grid_keyboard())
        return

    o = create_and_notify_order(pool, uid, chat_id, username, full_name, "deposit", amt, currency)
    tg_send(BOTS[pool]["token"], chat_id, (
        f"✅ <b>充值申请已提交</b>\n"
        f"订单号：#{o['id']}\n"
        f"金额：<b>{fmt_currency(amt, currency, False)}</b>\n"
        f"状态：⏳等待客服 <a href=\"{CS_LINK}\">@{CS_USERNAME}</a> 手动确认到账。\n"
        f"{CS_VERIFY_TIP}"
    ), grid_keyboard())


def submit_withdraw(pool, uid, chat_id, username, full_name, amt, currency):
    bal = STORE.get_balance(uid)
    if amt > bal:
        tg_send(BOTS[pool]["token"], chat_id,
                f"❌ 余额不足，当前余额 {bal:.2f}，无法提现 {fmt_currency(amt, currency, True)}。",
                grid_keyboard())
        return
    ok, new_bal = STORE.deduct_balance(uid, amt)
    if not ok:
        tg_send(BOTS[pool]["token"], chat_id, "❌ 扣减余额失败。", grid_keyboard())
        return
    o = create_and_notify_order(pool, uid, chat_id, username, full_name, "withdraw", amt, currency)
    tg_send(BOTS[pool]["token"], chat_id, (
        f"✅ <b>提现申请已提交</b>\n"
        f"订单号：#{o['id']}\n"
        f"金额：<b>{fmt_currency(amt, currency, True)}</b>（已冻结）\n"
        f"当前可用余额：<b>{new_bal:.2f}</b>\n"
        f"状态：⏳等待客服 <a href=\"{CS_LINK}\">@{CS_USERNAME}</a> 手动确认。"
    ), grid_keyboard())


# ==================== 16. 菜单设置 ====================
def setup_bot_menus(bot_cfg):
    token = bot_cfg["token"]
    pool = bot_cfg["pool"]

    private_cmds = [
        {"command": "start", "description": "🟢 开始 / 下注说明"},
        {"command": "bill", "description": "📋 近期投注账单"},
        {"command": "history", "description": "📜 历史开奖(近20期)"},
        {"command": "balance", "description": "🏦 我的余额"},
        {"command": "flow", "description": "🧾 我的流水"},
        {"command": "recharge", "description": "💰 充值"},
        {"command": "withdraw", "description": "💸 提现"},
        {"command": "service", "description": "💬 客服"},
        {"command": "cancel", "description": "❌ 取消全部下注/改单"},
    ]
    group_cmds = [
        {"command": "history", "description": "📜 历史开奖(近20期)"},
        {"command": "service", "description": "💬 客服"},
    ]

    tg_call(token, "setMyCommands", {"commands": private_cmds, "scope": {"type": "default"}}, timeout=8)
    tg_call(token, "setMyCommands", {"commands": private_cmds, "scope": {"type": "all_private_chats"}}, timeout=8)
    tg_call(token, "setMyCommands", {"commands": group_cmds, "scope": {"type": "all_group_chats"}}, timeout=8)
    tg_call(token, "setMyCommands", {"commands": group_cmds, "scope": {"type": "all_chat_administrators"}}, timeout=8)

    for gid in DEFAULT_GROUPS[pool]:
        try:
            gid_val = int(gid)
        except Exception:
            continue
        tg_call(token, "setMyCommands", {
            "commands": group_cmds,
            "scope": {"type": "chat", "chat_id": gid_val}
        }, timeout=8)

    tg_call(token, "setChatMenuButton", {"menu_button": {"type": "commands"}}, timeout=8)
    log(f"[{pool}] 菜单命令设置完成")


# ==================== 17. 更新处理 ====================
def handle_update(bot_cfg, update):
    token = bot_cfg["token"]
    pool = bot_cfg["pool"]

    if "my_chat_member" in update:
        return

    if "callback_query" in update:
        cb = update["callback_query"]
        cb_id = cb.get("id")
        data = cb.get("data") or ""
        msg = cb.get("message") or {}
        chat = msg.get("chat") or {}
        chat_id = chat.get("id")
        msg_id = msg.get("message_id")
        chat_type = chat.get("type") or ""
        is_group = chat_type in ("group", "supergroup", "channel")
        user = cb.get("from") or {}
        uid = user.get("id")
        uname = user.get("username") or ""
        if not chat_id or not uid:
            _bg_pool.submit(tg_answer_cb, token, cb_id, "")
            return

        # 秒回回调，不阻塞业务
        _bg_pool.submit(tg_answer_cb, token, cb_id, "")

        if not is_cs(user) and STORE.is_blacklisted(uid):
            tg_send_async(token, chat_id,
                          f"🚫 您已被拉黑，请联系客服 <a href=\"{CS_LINK}\">@{CS_USERNAME}</a> 处理。\n{CS_VERIFY_TIP}")
            return

        def _work():
            try:
                STORE.ensure_user(uid, (user.get("first_name") or ""), uname)
                if is_group:
                    if not data.startswith(("cs_ok:", "cs_no:", "cs_ban:", "cs_unban:")):
                        return
                else:
                    if data.startswith("confirm_dep:"):
                        STORE.set_wait(pool, uid, chat_id, "deposit_amount")
                        tg_send(token, chat_id, (
                            f"请输入充值金额：\n"
                            f"• U 请输入如：<code>500U</code>（最低 {MIN_DEPOSIT_U:.0f} U）\n"
                            f"• 人民币请输入如：<code>500人民币</code>（最低 {MIN_DEPOSIT_RMB:.0f} 人民币）\n"
                            f"• 纯数字默认按 U 处理\n"
                            f"提交后将等待客服 <a href=\"{CS_LINK}\">@{CS_USERNAME}</a> 手动确认。\n"
                            f"{CS_VERIFY_TIP}\n"
                            f"⚠️ 恶意 P 图戏耍客服将永久封号！"
                        ))
                        return

                    if data.startswith("confirm_wd:"):
                        pwd = STORE.get_pay_pwd(uid)
                        if pwd:
                            STORE.set_wait(pool, uid, chat_id, "withdraw_pwd_verify")
                            kb = {
                                "inline_keyboard": [[
                                    {"text": "❓ 忘记密码", "callback_data": f"forgot_pwd:{pool}"}
                                ]]
                            }
                            tg_send(token, chat_id, "请输入 6 位纯数字提现密码进行验证：", kb)
                        else:
                            STORE.set_wait(pool, uid, chat_id, "withdraw_set_pwd_1")
                            tg_send(token, chat_id, "您还未设置提现密码。\n请先输入 6 位纯数字提现密码（第 1 次）：")
                        return

                    if data.startswith("forgot_pwd:"):
                        STORE.clear_pay_pwd(uid)
                        TEMP_PWD.pop((pool, str(uid)), None)
                        STORE.set_wait(pool, uid, chat_id, "withdraw_set_pwd_1")
                        tg_send(token, chat_id, "已进入重置提现密码流程。\n请重新输入 6 位纯数字提现密码（第 1 次）：")
                        return

                    if data.startswith("seal_bal:"):
                        send_balance(pool, chat_id, uid)
                        return
                    if data.startswith("seal_bill:"):
                        send_bill(pool, chat_id, uid)
                        return
                    if data.startswith("seal_dep:"):
                        prompt_recharge(pool, chat_id)
                        return
                    if data.startswith("seal_wd:"):
                        prompt_withdraw(pool, chat_id)
                        return

                if data.startswith("cs_ok:") or data.startswith("cs_no:"):
                    if not is_cs(user):
                        return
                    parts = data.split(":")
                    action, p2, oid = parts[0], parts[1], int(parts[2])
                    o = STORE.get_order(oid)
                    if not o or o.get("status") != "pending":
                        _bg_pool.submit(tg_clear_markup, token, chat_id, msg_id)
                        return
                    _bg_pool.submit(tg_clear_markup, token, chat_id, msg_id)
                    cs_type = "充值" if o["type"] == "deposit" else "提现"
                    cur = o.get("currency") or "U"
                    amt_str = fmt_currency(o["amount"], cur, is_withdraw=(o["type"] == "withdraw"))

                    if action == "cs_ok":
                        if o["type"] == "deposit":
                            STORE.add_balance(o["user_id"], o["amount"])
                            _bg_pool.submit(broadcast_recharge, o["pool"], o)
                        else:
                            _bg_pool.submit(broadcast_withdraw, o["pool"], o)
                        STORE.update_order(oid, "confirmed", {"confirmed_by": CS_USERNAME})
                        tg_send(token, chat_id, f"✅ 订单 #{oid}（{cs_type} {amt_str}）已手动确认。")
                        bal = STORE.get_balance(o["user_id"])
                        tg_send(BOTS[o["pool"]]["token"], o["chat_id"], (
                            f"✅ <b>客服已确认您的{cs_type}</b>\n"
                            f"订单号：#{oid}\n"
                            f"金额：<b>{amt_str}</b>\n"
                            f"当前余额：<b>{bal:.2f}</b>"
                        ))
                    else:
                        if o["type"] == "withdraw":
                            STORE.add_balance(o["user_id"], o["amount"])
                        STORE.update_order(oid, "rejected", {"rejected_by": CS_USERNAME})
                        tg_send(token, chat_id, f"❌ 订单 #{oid}（{cs_type} {amt_str}）已拒绝。")
                        tg_send(BOTS[o["pool"]]["token"], o["chat_id"], (
                            f"❌ <b>客服拒绝了您的{cs_type}申请</b>\n"
                            f"订单号：#{oid}\n"
                            f"金额：{amt_str}\n"
                            f"请联系客服 <a href=\"{CS_LINK}\">@{CS_USERNAME}</a>\n"
                            f"{CS_VERIFY_TIP}"
                        ))
                    return

                if data.startswith("cs_ban:"):
                    if not is_cs(user):
                        return
                    target_uid = data.split(":")[2]
                    was_banned = STORE.is_blacklisted(target_uid)
                    if not was_banned:
                        STORE.ban_user(target_uid, "客服手动拉黑", CS_USERNAME)
                    tg_send(
                        token,
                        chat_id,
                        f"🚫 已拉黑用户 <code>{target_uid}</code>。" if not was_banned
                        else f"🚫 用户 <code>{target_uid}</code> 已在黑名单中。",
                        unban_keyboard(pool, target_uid),
                    )
                    if not was_banned:
                        tg_send_async(token, target_uid,
                                      f"🚫 您已被拉黑，请联系客服 <a href=\"{CS_LINK}\">@{CS_USERNAME}</a> 处理。\n{CS_VERIFY_TIP}")
                    return

                if data.startswith("cs_unban:"):
                    if not is_cs(user):
                        return
                    target_uid = data.split(":")[2]
                    ok = STORE.unban_user(target_uid)
                    _bg_pool.submit(tg_clear_markup, token, chat_id, msg_id)
                    tg_send(token, chat_id,
                            f"✅ 已解除拉黑用户 <code>{target_uid}</code>。" if ok
                            else f"该用户 <code>{target_uid}</code> 不在黑名单中。")
                    return
            except Exception as e:
                log(f"[{pool}] callback 异常:", e)

        _update_pool.submit(_work)
        return

    # ---------- 普通消息 ----------
    msg = update.get("message")
    if not msg:
        return
    chat = msg.get("chat") or {}
    chat_id = chat.get("id")
    chat_type = chat.get("type") or ""
    is_group = chat_type in ("group", "supergroup", "channel")
    user = msg.get("from") or {}
    uid = user.get("id")
    uname = user.get("username") or ""
    text = (msg.get("text") or "").strip()

    if msg.get("new_chat_members") or msg.get("new_chat_participant"):
        return
    if not chat_id or not uid or not text:
        return

    if not is_cs(user) and STORE.is_blacklisted(uid):
        tg_send(token, chat_id,
                f"🚫 您已被拉黑，请联系客服 <a href=\"{CS_LINK}\">@{CS_USERNAME}</a> 处理。\n{CS_VERIFY_TIP}")
        return

    name = ((user.get("first_name") or "") + " " + (user.get("last_name") or "")).strip()
    STORE.ensure_user(uid, name, uname)
    c = clean_btn(text)

    # ==================== 群聊 ====================
    if is_group:
        if text == "/setannounce":
            if str(chat_id) in DEFAULT_GROUPS["A"] + DEFAULT_GROUPS["B"] and str(chat_id) not in DEFAULT_GROUPS[pool]:
                return
            STORE.add_announce(pool, chat_id)
            tg_send(token, chat_id, f"✅ 已将本群设为{BOTS[pool]['name']}播报群。", remove_keyboard())
            return

        if is_cs(user):
            if text == "/seal":
                _, lt = get_recent(pool, 2, force=False)
                send_seal_broadcast(pool, str((lt or {}).get("expect") or ""))
                return
            if text == "/testdraw":
                recs, lt = get_recent(pool, 2, force=True)
                rec = lt or (recs[0] if recs else None)
                if rec:
                    with STORE.lock:
                        STORE.data.setdefault("announced_expect", {})[pool] = ""
                        STORE.data.setdefault("announced_sp", {})[pool] = ""
                    announce_and_settle_pool(pool, rec)
                return
            if text in ("/pending", "待确认"):
                arr = STORE.pending_orders(20)
                for o in arr:
                    tcn = "充值" if o["type"] == "deposit" else "提现"
                    cur = o.get("currency") or "U"
                    tg_send(token, chat_id, (
                        f"⏳ <b>待确认{tcn}订单 #{o['id']}</b>\n"
                        f"盘口：{o['pool']} | 用户：{esc(o.get('name'))} @{esc(o.get('username'))} / {o['user_id']}\n"
                        f"金额：<b>{fmt_currency(o['amount'], cur, o['type'] == 'withdraw')}</b>"
                    ), cs_order_keyboard(o))
                return
            if text.startswith("/ban"):
                parts = text.split()
                if len(parts) >= 2:
                    target_uid = parts[1].strip()
                    STORE.ban_user(target_uid, " ".join(parts[2:]) or "客服拉黑", CS_USERNAME)
                    tg_send(token, chat_id, f"🚫 已拉黑用户 <code>{target_uid}</code>。",
                            unban_keyboard(pool, target_uid))
                return
            if text.startswith("/unban"):
                parts = text.split()
                if len(parts) >= 2:
                    target_uid = parts[1].strip()
                    ok = STORE.unban_user(target_uid)
                    tg_send(token, chat_id,
                            f"✅ 已解除 <code>{target_uid}</code>。" if ok else "不在黑名单中。",
                            remove_keyboard())
                return
            if text in ("/blacklist", "/banlist"):
                bl = STORE.list_blacklist()
                if not bl:
                    tg_send(token, chat_id, "当前黑名单为空。", remove_keyboard())
                    return
                lines = ["🚫 <b>黑名单列表</b>"]
                kb_rows = []
                for u, info in bl.items():
                    lines.append(f"ID: <code>{u}</code> | 原因:{esc(info.get('reason'))}")
                    kb_rows.append([{"text": f"✅ 解除拉黑 {u}", "callback_data": f"cs_unban:{pool}:{u}"}])
                tg_send(token, chat_id, "\n".join(lines), {"inline_keyboard": kb_rows[:20]})
                return
            if text == "/id":
                tg_send(token, chat_id, f"你的ID: {uid}\nChatID: {chat_id}", remove_keyboard())
                return
            m_cmd = re.match(r"^/(ok|no)\s+(\d+)$", text)
            if m_cmd:
                act, oid = m_cmd.group(1), int(m_cmd.group(2))
                o = STORE.get_order(oid)
                if not o or o.get("status") != "pending":
                    return
                cs_type = "充值" if o["type"] == "deposit" else "提现"
                cur = o.get("currency") or "U"
                amt_str = fmt_currency(o["amount"], cur, is_withdraw=(o["type"] == "withdraw"))
                if act == "ok":
                    if o["type"] == "deposit":
                        STORE.add_balance(o["user_id"], o["amount"])
                        _bg_pool.submit(broadcast_recharge, o["pool"], o)
                    else:
                        _bg_pool.submit(broadcast_withdraw, o["pool"], o)
                    STORE.update_order(oid, "confirmed", {"confirmed_by": CS_USERNAME})
                    tg_send(token, chat_id, f"✅ 订单 #{oid}（{cs_type} {amt_str}）已手动确认。", remove_keyboard())
                    bal = STORE.get_balance(o["user_id"])
                    tg_send(BOTS[o["pool"]]["token"], o["chat_id"], (
                        f"✅ <b>客服已确认您的{cs_type}</b>\n"
                        f"订单号：#{oid}\n"
                        f"金额：<b>{amt_str}</b>\n"
                        f"当前余额：<b>{bal:.2f}</b>"
                    ))
                else:
                    if o["type"] == "withdraw":
                        STORE.add_balance(o["user_id"], o["amount"])
                    STORE.update_order(oid, "rejected", {"rejected_by": CS_USERNAME})
                    tg_send(token, chat_id, f"❌ 订单 #{oid}（{cs_type} {amt_str}）已拒绝。", remove_keyboard())
                return

        if c in ("/history", "history", "历史记录", "历史开奖", "历史", "近期开奖", "开奖记录"):
            send_history(pool, chat_id, is_group=True)
            return

        if c in ("/service", "service", "客服"):
            send_service(pool, chat_id, is_group=True)
            return

        return

    # ==================== 私聊 ====================
    if text == "/setannounce":
        STORE.add_announce(pool, chat_id)
        tg_send(token, chat_id, f"✅ 已绑定{BOTS[pool]['name']}播报。", grid_keyboard())
        return

    if is_cs(user):
        if text.startswith("/ban"):
            parts = text.split()
            if len(parts) < 2:
                tg_send(token, chat_id, "用法：<code>/ban 用户ID [原因]</code>", grid_keyboard())
                return
            target_uid = parts[1].strip()
            reason = " ".join(parts[2:]) if len(parts) > 2 else "客服拉黑"
            STORE.ban_user(target_uid, reason, CS_USERNAME)
            tg_send(token, chat_id, f"🚫 已拉黑用户 <code>{target_uid}</code>（原因：{esc(reason)}）。",
                    unban_keyboard(pool, target_uid))
            tg_send_async(token, target_uid,
                          f"🚫 您已被拉黑，请联系客服 <a href=\"{CS_LINK}\">@{CS_USERNAME}</a> 处理。\n{CS_VERIFY_TIP}")
            return
        if text.startswith("/unban"):
            parts = text.split()
            if len(parts) < 2:
                tg_send(token, chat_id, "用法：<code>/unban 用户ID</code>", grid_keyboard())
                return
            target_uid = parts[1].strip()
            ok = STORE.unban_user(target_uid)
            tg_send(token, chat_id,
                    f"✅ 已解除拉黑用户 <code>{target_uid}</code>。" if ok else f"用户 <code>{target_uid}</code> 不在黑名单中。",
                    grid_keyboard())
            return
        if text in ("/blacklist", "/banlist", "黑名单"):
            bl = STORE.list_blacklist()
            if not bl:
                tg_send(token, chat_id, "当前黑名单为空。", grid_keyboard())
                return
            lines = ["🚫 <b>黑名单列表</b>", "━━━━━━━━━━━━━━━━━━━━"]
            kb_rows = []
            for u, info in bl.items():
                lines.append(f"ID: <code>{u}</code> | 原因:{esc(info.get('reason'))} | {info.get('time')}")
                kb_rows.append([{"text": f"✅ 解除拉黑 {u}", "callback_data": f"cs_unban:{pool}:{u}"}])
            tg_send(token, chat_id, "\n".join(lines), {"inline_keyboard": kb_rows[:20]})
            return
        if text == "/seal":
            _, lt = get_recent(pool, 2, force=False)
            send_seal_broadcast(pool, str((lt or {}).get("expect") or ""))
            return
        if text == "/testdraw":
            recs, lt = get_recent(pool, 2, force=True)
            rec = lt or (recs[0] if recs else None)
            if rec:
                with STORE.lock:
                    STORE.data.setdefault("announced_expect", {})[pool] = ""
                    STORE.data.setdefault("announced_sp", {})[pool] = ""
                announce_and_settle_pool(pool, rec)
            return
        if text in ("/pending", "待确认", "订单"):
            arr = STORE.pending_orders(20)
            if not arr:
                tg_send(token, chat_id, "当前没有待确认订单。", grid_keyboard())
                return
            for o in arr:
                tcn = "充值" if o["type"] == "deposit" else "提现"
                cur = o.get("currency") or "U"
                amt_str = fmt_currency(o["amount"], cur, is_withdraw=(o["type"] == "withdraw"))
                tg_send(token, chat_id, (
                    f"⏳ <b>待确认{tcn}订单 #{o['id']}</b>\n"
                    f"盘口：{o['pool']} | 用户：{esc(o.get('name'))} @{esc(o.get('username'))} / {o['user_id']}\n"
                    f"金额：<b>{amt_str}</b>\n"
                    f"提交时间：{o.get('created')}"
                ), cs_order_keyboard(o))
            return
        if text == "/id":
            tg_send(token, chat_id, f"你的ID: {uid}\nChatID: {chat_id}\n用户名: @{uname or '-'}", grid_keyboard())
            return
        m_cmd = re.match(r"^/(ok|no)\s+(\d+)$", text)
        if m_cmd:
            act, oid = m_cmd.group(1), int(m_cmd.group(2))
            o = STORE.get_order(oid)
            if not o or o.get("status") != "pending":
                return
            cs_type = "充值" if o["type"] == "deposit" else "提现"
            cur = o.get("currency") or "U"
            amt_str = fmt_currency(o["amount"], cur, is_withdraw=(o["type"] == "withdraw"))
            if act == "ok":
                if o["type"] == "deposit":
                    STORE.add_balance(o["user_id"], o["amount"])
                    _bg_pool.submit(broadcast_recharge, o["pool"], o)
                else:
                    _bg_pool.submit(broadcast_withdraw, o["pool"], o)
                STORE.update_order(oid, "confirmed", {"confirmed_by": CS_USERNAME})
                tg_send(token, chat_id, f"✅ 订单 #{oid}（{cs_type} {amt_str}）已手动确认。")
                bal = STORE.get_balance(o["user_id"])
                tg_send(BOTS[o["pool"]]["token"], o["chat_id"], (
                    f"✅ <b>客服已确认您的{cs_type}</b>\n"
                    f"订单号：#{oid}\n"
                    f"金额：<b>{amt_str}</b>\n"
                    f"当前余额：<b>{bal:.2f}</b>"
                ))
            else:
                if o["type"] == "withdraw":
                    STORE.add_balance(o["user_id"], o["amount"])
                STORE.update_order(oid, "rejected", {"rejected_by": CS_USERNAME})
                tg_send(token, chat_id, f"❌ 订单 #{oid}（{cs_type} {amt_str}）已拒绝。", grid_keyboard())
            return

    # ---------- 按钮优先处理 ----------
    BTN_START = ("/start", "start", "开始", "/menu", "menu", "菜单", "帮助", "说明")
    BTN_BILL = ("近期投注账单", "投注账单", "账单", "/bill", "bill")
    BTN_PROFILE = ("个人中心", "/profile", "profile")
    BTN_BAL = ("余额", "我的余额", "/balance", "balance")
    BTN_HIS = ("历史开奖", "历史", "近期开奖", "历史记录", "/history", "history")
    BTN_FLOW = ("流水", "我的流水", "/flow", "flow")
    BTN_SERVICE = ("客服", "/service", "service")
    BTN_CANCEL = ("取消下注改单", "取消下注", "取消全部", "全部取消", "改单", "/cancel", "cancel")
    BTN_DEP = ("充值", "我要充值", "/recharge", "recharge")
    BTN_WD = ("提现", "我要提现", "/withdraw", "withdraw")

    raw_text = text.strip()
    is_btn = (
        c in BTN_START or c in BTN_BILL or c in BTN_PROFILE or c in BTN_BAL
        or c in BTN_HIS or c in BTN_FLOW or c in BTN_SERVICE or c in BTN_CANCEL
        or c in BTN_DEP or c in BTN_WD
    )

    if is_btn:
        if STORE.get_wait(pool, uid, chat_id):
            STORE.set_wait(pool, uid, chat_id, "")
            TEMP_PWD.pop((pool, str(uid)), None)

        if c in BTN_START or raw_text in ("🟢 开始",):
            send_welcome(pool, chat_id, is_group=False)
            return
        if c in BTN_BILL or raw_text in ("📋 近期投注账单",):
            send_bill(pool, chat_id, uid)
            return
        if c in BTN_PROFILE or raw_text in ("🥇 个人中心",):
            send_profile(pool, chat_id, uid)
            return
        if c in BTN_BAL or raw_text in ("🏦 余额",):
            send_balance(pool, chat_id, uid)
            return
        if c in BTN_HIS or raw_text in ("📜 历史开奖",):
            send_history(pool, chat_id, is_group=False)
            return
        if c in BTN_FLOW or raw_text in ("🧾 流水",):
            send_flow(pool, chat_id, uid)
            return
        if c in BTN_SERVICE or raw_text in ("💬 客服",):
            send_service(pool, chat_id, is_group=False)
            return
        if c in BTN_CANCEL or raw_text in ("❌ 取消下注/改单",):
            do_cancel_all(pool, chat_id, uid)
            return
        if c in BTN_DEP or raw_text in ("💰 充值",):
            prompt_recharge(pool, chat_id)
            return
        if c in BTN_WD or raw_text in ("💸 提现",):
            prompt_withdraw(pool, chat_id)
            return

    ok, fraud_msg = RISK.check_text(text)
    if not ok:
        tg_send(token, chat_id, fraud_msg, grid_keyboard())
        return

    # ---------- 状态机 ----------
    state = STORE.get_wait(pool, uid, chat_id)

    if state == "deposit_amount":
        if text in ("取消", "/cancel"):
            STORE.set_wait(pool, uid, chat_id, "")
            tg_send(token, chat_id, "已取消本次输入。", grid_keyboard())
            return
        parsed = parse_amount_currency(text)
        if parsed:
            amt, cur = parsed
            STORE.set_wait(pool, uid, chat_id, "")
            submit_deposit(pool, uid, chat_id, uname, name, amt, cur)
            return
        STORE.set_wait(pool, uid, chat_id, "")
        tg_send(token, chat_id, "金额格式错误：\n• U 请输入如 <code>500U</code>\n• 人民币请输入如 <code>500人民币</code>\n• 纯数字默认按 U 处理", grid_keyboard())
        return

    if state == "withdraw_pwd_verify":
        if text in ("取消", "/cancel"):
            STORE.set_wait(pool, uid, chat_id, "")
            tg_send(token, chat_id, "已取消本次提现。", grid_keyboard())
            return
        if not re.match(r"^\d{6}$", text):
            tg_send(token, chat_id, "提现密码必须为 6 位纯数字，请重新输入：", grid_keyboard())
            return
        if text == STORE.get_pay_pwd(uid):
            STORE.set_wait(pool, uid, chat_id, "withdraw_amount")
            tg_send(token, chat_id,
                    "密码验证成功。\n请输入提现金额：\n"
                    "• U 请输入如 <code>300U</code>\n"
                    "• 人民币请输入如 <code>300人民币</code>\n"
                    "• 纯数字默认按 U 处理", grid_keyboard())
        else:
            tg_send(token, chat_id, "❌ 提现密码错误，请重新输入 6 位密码（或点忘记密码）：", grid_keyboard())
        return

    if state == "withdraw_set_pwd_1":
        if text in ("取消", "/cancel"):
            STORE.set_wait(pool, uid, chat_id, "")
            TEMP_PWD.pop((pool, str(uid)), None)
            tg_send(token, chat_id, "已取消设置。", grid_keyboard())
            return
        if not re.match(r"^\d{6}$", text):
            tg_send(token, chat_id, "密码必须为 6 位纯数字，请重新输入（第 1 次）：", grid_keyboard())
            return
        TEMP_PWD[(pool, str(uid))] = text
        STORE.set_wait(pool, uid, chat_id, "withdraw_set_pwd_2")
        tg_send(token, chat_id, "请再输入一次相同的 6 位纯数字密码（第 2 次确认）：", grid_keyboard())
        return

    if state == "withdraw_set_pwd_2":
        if text in ("取消", "/cancel"):
            STORE.set_wait(pool, uid, chat_id, "")
            TEMP_PWD.pop((pool, str(uid)), None)
            tg_send(token, chat_id, "已取消设置。", grid_keyboard())
            return
        if not re.match(r"^\d{6}$", text):
            tg_send(token, chat_id, "密码必须为 6 位纯数字，请重新输入第 2 次确认密码：", grid_keyboard())
            return
        first = TEMP_PWD.get((pool, str(uid)))
        if text != first:
            TEMP_PWD.pop((pool, str(uid)), None)
            STORE.set_wait(pool, uid, chat_id, "withdraw_set_pwd_1")
            tg_send(token, chat_id, "❌ 两次密码不一致。\n请重新输入 6 位纯数字提现密码（第 1 次）：", grid_keyboard())
            return
        STORE.set_pay_pwd(uid, first)
        TEMP_PWD.pop((pool, str(uid)), None)
        STORE.set_wait(pool, uid, chat_id, "withdraw_amount")
        tg_send(token, chat_id,
                "✅ 提现密码设置成功！\n请输入提现金额：\n"
                "• U 请输入如 <code>300U</code>\n"
                "• 人民币请输入如 <code>300人民币</code>\n"
                "• 纯数字默认按 U 处理", grid_keyboard())
        return

    if state == "withdraw_amount":
        if text in ("取消", "/cancel"):
            STORE.set_wait(pool, uid, chat_id, "")
            tg_send(token, chat_id, "已取消本次提现。", grid_keyboard())
            return
        parsed = parse_amount_currency(text)
        if parsed:
            amt, cur = parsed
            STORE.set_wait(pool, uid, chat_id, "")
            submit_withdraw(pool, uid, chat_id, uname, name, amt, cur)
            return
        STORE.set_wait(pool, uid, chat_id, "")
        tg_send(token, chat_id, "金额格式错误：\n• U 请输入如 <code>300U</code>\n• 人民币请输入如 <code>300人民币</code>\n• 纯数字默认按 U 处理", grid_keyboard())
        return

    m_dep = re.match(r"^(?:/recharge|确认充值|充值确认|充值)\s*(.+)$", text, flags=re.I)
    if m_dep:
        parsed = parse_amount_currency(m_dep.group(1))
        if parsed:
            amt, cur = parsed
            submit_deposit(pool, uid, chat_id, uname, name, amt, cur)
            return
    m_wd = re.match(r"^(?:/withdraw|确认提现|提现确认|提现)\s*(.+)$", text, flags=re.I)
    if m_wd:
        parsed = parse_amount_currency(m_wd.group(1))
        if parsed:
            if STORE.get_pay_pwd(uid):
                STORE.set_wait(pool, uid, chat_id, "withdraw_pwd_verify")
                kb = {"inline_keyboard": [[{"text": "❓ 忘记密码", "callback_data": f"forgot_pwd:{pool}"}]]}
                tg_send(token, chat_id, "请先输入 6 位纯数字提现密码验证：", kb)
            else:
                STORE.set_wait(pool, uid, chat_id, "withdraw_set_pwd_1")
                tg_send(token, chat_id, "您还未设置提现密码。\n请先输入 6 位纯数字提现密码（第 1 次）：", grid_keyboard())
            return

    if "生肖" in c and any(k in c for k in ("表", "对照", "号码", "查询")):
        with _lock:
            lt = SNAP[pool].get("latest")
        tg_send(token, chat_id, build_zodiac_text(pool, lt.get("year") if lt else bj_year()), grid_keyboard())
        return

    res, res_err = parse_single_bet(text)
    if res is not None:
        bet_type, target, amount = res
    else:
        if res_err and any(k in text for k in ("特码", "特肖", "一肖", "平特肖", "波", "押", "连肖")):
            tg_send(token, chat_id, res_err, grid_keyboard())
        elif not res_err:
            tg_send(token, chat_id, "已收到。请点击底部按钮或发送下注指令。", grid_keyboard())
        return

    if is_sealed(pool):
        tg_send(token, chat_id, f"⛔ 已到封盘时间（{SEAL_HM[pool][0]:02d}:{SEAL_HM[pool][1]:02d}），已停止下注，等待开奖结算。", grid_keyboard())
        return

    with _lock:
        lt = SNAP[pool].get("latest")
    base_expect = str(lt.get("expect") or "") if is_valid_draw(lt) else ""
    if not base_expect:
        recs, lt2 = get_recent(pool, 2, force=True)
        lt = lt if is_valid_draw(lt) else (lt2 or (recs[0] if recs else None))
        base_expect = str((lt or {}).get("expect") or "")

    orders, total_cost = build_bet_orders(pool, uid, chat_id, bet_type, target, amount, base_expect)
    if total_cost <= 0:
        tg_send(token, chat_id, "下注金额无效", grid_keyboard())
        return

    ok, bal = STORE.deduct_balance(uid, total_cost)
    if not ok:
        tg_send(token, chat_id, f"❌ 余额不足，需要 {total_cost:.2f}，当前 {bal:.2f}。请先点击【💰充值】联系客服 <a href=\"{CS_LINK}\">@{CS_USERNAME}</a> 充值。", grid_keyboard())
        return

    STORE.add_bets(orders)

    lines = [
        "✅ <b>下注成功</b>",
        f"盘口：{BOTS[pool]['name']}",
        f"基准期号：<b>{esc(base_expect or '-')}</b>（下一期开奖后自动结算）",
        f"封盘时间：<b>{SEAL_HM[pool][0]:02d}:{SEAL_HM[pool][1]:02d}</b>，封盘后不可下注/取消",
        "━━━━━━━━━━━━━━━━━━━━",
    ]
    if bet_type == "特码":
        nums = target.split(",")
        lines.append(f"类型：特码 | 号码：{' '.join(nums)} | 单注：{amount:.0f} × {len(nums)}注")
        lines.append(f"赔率：<b>{ODDS['特码']}倍</b>（含本金）")
    elif bet_type == "连肖":
        zs = [z for z in target.split(",") if z]
        label = f"{LIANXIAO_CN.get(len(zs), '连肖')}{''.join(zs)}"
        lines.append(f"类型：{label} | 金额：<b>{amount:.0f}</b>")
        lines.append(f"赔率：<b>{bet_odds(bet_type, target)}倍</b>（含本金，{'含马' if '马' in zs else '不含马'}）")
    else:
        lines.append(f"类型：{esc(bet_type)} | 选项：<b>{esc(target)}</b> | 金额：<b>{amount:.0f}</b>")
        lines.append(f"赔率：<b>{bet_odds(bet_type, target)}倍</b>（含本金）")
    lines.append("━━━━━━━━━━━━━━━━━━━━")
    lines.append(f"扣款合计：<b>{total_cost:.2f}</b>")
    lines.append(f"当前余额：<b>{bal:.2f}</b>")
    lines.append("⚠️ 封盘前如需修改，请发送「取消下注」全部取消再重新下注；封盘后不可取消。")
    tg_send(token, chat_id, "\n".join(lines), grid_keyboard())


def safe_handle_update(bot_cfg, up):
    try:
        handle_update(bot_cfg, up)
    except Exception as e:
        log(f"[{bot_cfg['pool']}] 处理更新异常:", e)


# ==================== 18. 轮询 & 看门狗 ====================
def bot_loop(bot_cfg):
    token = bot_cfg["token"]
    pool = bot_cfg["pool"]
    hb_key = f"bot_{pool}"
    backoff = 1.0

    while True:
        try:
            HEARTBEATS[hb_key] = time.time()
            me = tg_call(token, "getMe", {}, timeout=8)
            if not me.get("ok"):
                log(f"❌ 机器人 {bot_cfg['username']} ({pool}) getMe失败: {me.get('description')}")
                time.sleep(min(backoff, 8.0))
                backoff = min(backoff * 1.5, 8.0)
                continue
            backoff = 1.0
            log(f"✅ 机器人 @{me['result'].get('username')} ({bot_cfg['name']}) 已上线，Token已生效")
            tg_call(token, "deleteWebhook", {"drop_pending_updates": False}, timeout=6)
            _bg_pool.submit(setup_bot_menus, bot_cfg)

            offset = 0
            while True:
                HEARTBEATS[hb_key] = time.time()
                try:
                    r = tg_call(token, "getUpdates", {
                        "offset": offset,
                        "timeout": 25,
                        "limit": 100,
                        "allowed_updates": json.dumps(["message", "callback_query", "my_chat_member"]),
                    }, timeout=35, http_method="GET")
                    if not r.get("ok"):
                        desc = str(r.get("description") or "")
                        if "Conflict" in desc:
                            log(f"[{pool}] getUpdates冲突: {desc}")
                            time.sleep(3.0)
                            continue
                        if "Unauthorized" in desc or "401" in desc:
                            log(f"[{pool}] Token失效: {desc}")
                            time.sleep(3.0)
                            continue
                        log(f"[{pool}] getUpdates 失败: {desc}")
                        time.sleep(min(backoff, 4.0))
                        backoff = min(backoff * 1.5, 8.0)
                        continue
                    backoff = 1.0
                    for up in r.get("result") or []:
                        uid = up.get("update_id", 0)
                        if uid >= offset:
                            offset = uid + 1
                        _update_pool.submit(safe_handle_update, bot_cfg, up)
                except Exception as e:
                    log(f"[{pool}] 轮询异常: {e}")
                    time.sleep(min(backoff, 4.0))
                    backoff = min(backoff * 1.5, 8.0)
        except Exception as e:
            log(f"[{pool}] 外层异常: {e}")
            time.sleep(min(backoff, 4.0))
            backoff = min(backoff * 1.5, 8.0)


def start_worker_thread(name, target, *args):
    def _runner():
        while True:
            try:
                target(*args)
            except Exception as e:
                log(f"[{name}] 异常退出: {e}")
                time.sleep(1)

    t = threading.Thread(target=_runner, name=name, daemon=True)
    t.start()
    return t


def ensure_worker(name, target, *args):
    with _worker_lock:
        alive = any(t.name == name and t.is_alive() for t in threading.enumerate())
        if alive:
            return
        start_worker_thread(name, target, *args)


def watchdog_loop():
    while True:
        try:
            now = time.time()
            mapping = {
                "bot_A": ("bot-A", bot_loop, BOTS["A"]),
                "bot_B": ("bot-B", bot_loop, BOTS["B"]),
                "sync_A": ("sync-A", sync_pool_worker, "A"),
                "sync_B": ("sync-B", sync_pool_worker, "B"),
            }
            for key, (tname, target, arg) in mapping.items():
                hb = HEARTBEATS.get(key, 0.0)
                if hb == 0.0 or (now - hb > 90.0):
                    ensure_worker(tname, target, arg)
                    HEARTBEATS[key] = time.time()
        except Exception as e:
            log("[watchdog] 异常:", e)
        time.sleep(5)


# ==================== 19. 单实例锁 ====================
def acquire_lock():
    global _lock_fd
    try:
        _lock_fd = open(LOCK_FILE, "w")
        fcntl.flock(_lock_fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
        _lock_fd.write(str(os.getpid()))
        _lock_fd.flush()
        return True
    except BlockingIOError:
        return False
    except Exception as e:
        log("单实例锁异常:", e)
        return True


def main():
    log("=" * 60)
    log("新澳门开奖 + 下注双机器人启动（极速修复版 v4）")
    log(f"官方客服：@{CS_USERNAME}")
    log(f"A群：{DEFAULT_GROUPS['A'][0]} | B群：{DEFAULT_GROUPS['B'][0]}")
    log("=" * 60)

    if not acquire_lock():
        log("❌ 检测到另一个实例正在运行，请先停止旧实例后再启动。")
        sys.exit(1)

    for f in OLD_DB_FILES:
        if os.path.exists(f):
            try:
                os.remove(f)
                log("🗑️ 已删除旧数据:", os.path.basename(f))
            except Exception:
                pass

    init_baseline_expect()

    ensure_worker("sync-A", sync_pool_worker, "A")
    ensure_worker("sync-B", sync_pool_worker, "B")
    ensure_worker("bot-A", bot_loop, BOTS["A"])
    ensure_worker("bot-B", bot_loop, BOTS["B"])

    threading.Thread(target=watchdog_loop, name="watchdog", daemon=True).start()

    while True:
        try:
            time.sleep(1)
        except KeyboardInterrupt:
            log("已停止")
            break


if __name__ == "__main__":
    main()

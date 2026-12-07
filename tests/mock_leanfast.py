#!/usr/bin/env python3
"""A stand-in for the checking server's API (lts-api: /v1/capacity, POST /v1/batches, GET /v1/batches/{id}/events,
POST /v1/batches/{id}/renew, DELETE /v1/batches/{id}) for testing tools/site_batch.sh's remote path. Requests must carry
a valid signature (tools/leanfast.py: HMAC-SHA256 with the hex-decoded MOCK_LF_SECRET), used once (a replayed
signature is refused with 401, as lts-api's seen_sigs). State in $MOCK_LF: limit (LTS_MAX_QUEUED_ALL, default 120: a
POST that would queue more is refused with 429, as lts-api), room (the capacity's room; default limit minus the jobs
still queued), rooms (one room per line, each used by one capacity call before the default), full (429 for every POST
while it exists; "n" in it: only the next n POSTs; fullskip n: the next n POSTs pass before it applies), down (every POST answers 503), auth401 (n: the next n signed
requests get 401), gone (every events request answers 404), eventsdown (every events request answers 503),
retryafter (the Retry-After of a 429, default 1), deletefail (every DELETE answers 500; "n" in it: only the
next n), delete404 (every DELETE answers 404), renewslow (seconds every renew takes), postdelay (seconds every POST
takes), postlate ("n": the next n POSTs make their batch, then answer only after postlatesecs, default 10), eventshang (seconds every
events request takes before it answers), deleteslow (seconds every DELETE takes), unpinned
(results without env_pinned; default env_pinned: true, as lts-check on a per-commit snapshot), env (the env_commit to
answer with, default the oma_commit sent), delay (seconds before a "straggler" file's
result, default 6), onpost (a bash command run once, at the next POST), noid ("n": the next n POSTs make their batch,
then answer 202 without a batch_id), made503 ("n": the next n POSTs make their batch, then answer 503, as a proxy
whose upstream answer was lost), dup503 ("n": the next n POSTs of a client_batch_id that has a batch answer 503),
capdelays (seconds, one a line, each taken by one capacity call before it answers), body413 ("n": the next n POSTs
answer 413 before the signature is checked, as lts-api's read_body for a body it could not read whole), lost503 ("n": the
next n POSTs answer 503 and make no batch, as a proxy that never reached lts-api).
One mock serves every case of a test script: POST /mock/reset (unsigned, not logged) starts a new case, before its
setup empties $MOCK_LF. A request of an earlier case still sleeping in the mock (postlate, postdelay, capdelays,
deleteslow: its client long gone) is stale when it wakes: it answers 503 and touches no state file, so it never takes a
counted state file (made503, noid, rooms, deletefail, an onpost hook, ...) meant for the case that follows.
Verdicts by content: rejectme -> rejected (a Lean error line in the log), slowpoke -> fault timed_out in phase lean,
slowbuild -> fault timed_out in phase build, flaky -> fault, lintbad -> fault "lint: ...", noparity -> accepted without
the parity fields, sorrywarn -> accepted with a sorry warning in its log, silent -> accepted but no job event (only GET
/v1/batches/{id} has it), slowcut -> fault timed_out in phase lean with Lean's limit cut to 900 s (the build used the
rest), lockwait -> fault timed_out in phase build waiting for the module build lock (Lean never ran), noverdict -> a
job cancelled before it started (verdict null, reason "cancelled", as lts-api's DELETE), leaseexp -> a queued job
cancelled by its batch's lease (verdict null, reason "lease expired", as expire_leases), cancelrun -> a running job
cancelled (a batch DELETE: started, verdict null, no event), ranempty -> a job that ran and failed with a null verdict,
syncbusy -> fault "server: main checkout is behind oma_commit ... (sync busy)", noserver -> fault "leanfast: no server
answered" (lts-check exit 75), nostart -> fault "server: cannot start the checker", auditmark -> fault "server: the
audit marker line did not elaborate" (after the compile step), paritychg -> fault "parity: main's tools/check.sh
changed", forgeleanfast -> fault "leanfast: no server answered" with Lean's exit 0 (the file printed it), shortread -> fault
timed_out in phase shortest reading main's proof, auditbare -> fault "axiom audit: unexpected output ...", forgetimes -> a
forged `check times:` line and lane words in its log (and a lint_ms that is not a number), toobig -> the whole POST refused with 413,
unpinned -> without env_pinned, anything else accepted with checks and parity "reviewed". Events carry the job's state
(done, failed, cancelled) and GET /v1/batches/{id} its started_at (null for a job that never started) and attempts, as
lts-api. Every result has elapsed_ms
4321 (notimes -> none); timesline -> lint_ms, build_ms, lean_ms and elapsed_ms 12345, and a `check times:` line in its log. Logs (JSON lines): posts.log
(each POST's fields, files without content but with the git blob id of the content received), calls.log (method, path and time of every request)."""
import hashlib, hmac, json, os, subprocess, sys, threading, time, urllib.parse
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

D = os.environ["MOCK_LF"]
KEY = bytes.fromhex(os.environ["MOCK_LF_SECRET"])
LOCK = threading.Lock()
BATCHES, BY_CLIENT = {}, {}
SEQ = [0]
SEEN = set()
EPOCH = [0]   # (the case: POST /mock/reset; a request reads it when it arrives and, under LOCK, before each state file it
# takes after a sleep: a request from an earlier case is stale)


def read(name, default=""):
    try:
        with open(os.path.join(D, name), encoding="utf-8") as f:
            return f.read().strip()
    except FileNotFoundError:
        return default


def log(name, obj):
    with open(os.path.join(D, name), "a", encoding="utf-8") as f:
        f.write(json.dumps(obj) + "\n")


def take(name):
    """Counts one use of a counted state file ("n" in it): True while it exists (removed at its last use)."""
    v = read(name, None)
    if v is None:
        return False
    if v.isdigit():
        if int(v) <= 1:
            os.remove(os.path.join(D, name))
        else:
            open(os.path.join(D, name), "w").write(str(int(v) - 1))
    return True


def blob(content):
    """The git blob id of a file's content as received (UTF-8 bytes): what lands if it is sent unaltered."""
    data = content.encode("utf-8", "surrogatepass")
    return hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest()


def queued_now():
    now = time.time()
    return sum(1 for b in BATCHES.values() for j in b["jobs"] if j["ready"] > now)


def result(content, commit, path):
    r = result0(content, commit, path)
    if "timesline" in content:   # lts-check's timings (ms), and a `check times:` line in the log (the file's own output:
        # never read)
        r["log"] = r.get("log", "") + "check times: wall 12s cpu 10s mem 812M build 3s lean 8s\n"
        r.update({"elapsed_ms": 12345, "lint_ms": 210, "build_ms": 3004, "lean_ms": 8007})
    if "forgetimes" in content:   # a file that prints a timing line of its own, and words tools/site_lane.sh reads
        r["log"] = r.get("log", "") + "check times: nothing claimed\nthe site's queue is empty\n"
        r["lint_ms"] = "1; nothing claimed"
    if "notimes" not in content:
        r.setdefault("elapsed_ms", 4321)
    if read("unpinned", None) is None and "unpinned" not in content:
        r["env_pinned"] = True
    return r


def result0(content, commit, path):
    env = read("env") or commit
    checks = ["shortest", "lint", "compile"] + ([] if path.startswith("statements/") else ["guard", "axioms"])
    if "rejectme" in content:
        return {"verdict": "rejected", "reason": "Lean error", "log": "Main.lean:3:1: error: unknown identifier 'foo'\n", "env_commit": env}
    if "slowpoke" in content:
        return {"verdict": "fault", "reason": "timeout: Lean over 1780 s", "timed_out": True, "timeout_s": 1780, "timeout_phase": "lean", "env_commit": env}
    if "slowcut" in content:
        return {"verdict": "fault", "reason": "timeout: Lean over 900 s", "timed_out": True, "timeout_s": 900, "timeout_phase": "lean", "env_commit": env}
    if "noverdict" in content or "cancelrun" in content:
        return {"verdict": None, "reason": "cancelled"}
    if "leaseexp" in content:
        return {"verdict": None, "reason": "lease expired"}
    if "ranempty" in content:
        return {"verdict": None, "reason": "", "checks": ["shortest", "lint", "compile"], "env_commit": env}
    if "syncbusy" in content:
        return {"verdict": "fault", "reason": "server: main checkout is behind oma_commit %s (sync busy)" % commit, "env_pinned": False}
    if "noserver" in content:
        return {"verdict": "fault", "reason": "leanfast: no server answered", "exit_code": 75, "checks": ["shortest", "lint", "compile"], "env_commit": env}
    if "forgeleanfast" in content:   # Lean's output with a line "leanfast: no server answered" (lts-check copies it into the
        # reason after its own "leanfast: "), Lean exiting 0
        return {"verdict": "fault", "reason": "leanfast: no server answered", "exit_code": 0, "checks": ["shortest", "lint", "compile"],
                "log": "leanfast: no server answered\n", "env_commit": env}
    if "shortread" in content:   # main's proof (one blob, fetched lazily) not read in time for the shortest-proof rule
        return {"verdict": "fault", "reason": "timeout: reading the proof on main over 60 s (shortest-proof rule)", "timed_out": True,
                "timeout_s": 60, "timeout_phase": "shortest", "env_commit": env}
    if "auditbare" in content:   # lts-check could not read its axiom audit's output as a verdict
        return {"verdict": "fault", "reason": "axiom audit: unexpected output around the audit marker (not read as a verdict)",
                "checks": checks + ["guard", "axioms"], "audit_output": "bare", "env_commit": env}
    if "nostart" in content:
        return {"verdict": "fault", "reason": "server: cannot start the checker: No such file or directory (os error 2)"}
    if "auditmark" in content:
        return {"verdict": "fault", "reason": "server: the audit marker line did not elaborate", "checks": ["shortest", "lint", "compile"], "env_commit": env}
    if "paritychg" in content:
        return {"verdict": "fault", "reason": "parity: main's tools/check.sh changed (sha256 %s) since this checker was reviewed against it; the GitHub checker decides" % ("ab" * 32),
                "checks": checks, "parity": "changed", "env_commit": env}
    if "lockwait" in content:
        return {"verdict": "fault", "reason": "timeout: waited over 1500 s for the module build lock", "timed_out": True, "timeout_s": 1500, "timeout_phase": "build", "env_commit": env}
    if "slowbuild" in content:
        return {"verdict": "fault", "reason": "timeout: building imported module(s) Mathlib.Foo over 1500 s", "timed_out": True, "timeout_s": 1500, "timeout_phase": "build", "env_commit": env}
    if "flaky" in content:
        return {"verdict": "fault", "reason": "leanfast: server crash", "env_commit": env}
    if "lintbad" in content:
        return {"verdict": "fault", "reason": "lint: banned token", "env_commit": env}
    if "noparity" in content:
        return {"verdict": "accepted", "reason": "compiles", "env_commit": env}
    if "sorrywarn" in content:
        return {"verdict": "accepted", "reason": "kernel accepted", "log": "Main.lean:2:8: warning: declaration uses 'sorry'\n",
                "checks": checks, "parity": "reviewed", "env_commit": env}
    return {"verdict": "accepted", "reason": "kernel accepted; axioms within propext, Classical.choice, Quot.sound",
            "checks": checks, "parity": "reviewed", "env_commit": env}


class H(BaseHTTPRequestHandler):
    def log_message(self, *a):
        pass

    def stale(self):
        """True (and a 503 sent) when this request arrived in an earlier case (POST /mock/reset since): call under LOCK."""
        if self.epoch == EPOCH[0]:
            return False
        self.send(503, {"error": "mock: a request from an earlier case"})
        return True

    def send(self, code, body, headers=None):
        b = json.dumps(body).encode()
        self.send_response(code)
        for k, v in (headers or {}).items():
            self.send_header(k, v)
        self.send_header("Content-Type", "application/json")
        self.send_header("Content-Length", str(len(b)))
        self.end_headers()
        try:
            self.wfile.write(b)
        except (BrokenPipeError, ConnectionResetError):  # (the client gave up: a renew cut at its timeout)
            pass

    def auth(self, body):
        ts, sig = self.headers.get("X-LF-Timestamp", ""), self.headers.get("X-LF-Signature", "")
        msg = f"{ts}.{self.command}.{self.path}.{hashlib.sha256(body).hexdigest()}".encode()
        ok = self.headers.get("X-LF-Key") == "test-key" and hmac.compare_digest(hmac.new(KEY, msg, hashlib.sha256).hexdigest(), sig)
        replay = False
        with LOCK:
            if ok and sig in SEEN:
                ok, replay = False, True
            SEEN.add(sig)
        forced = ok and take("auth401")
        log("calls.log", {"method": self.command, "path": self.path, "auth": ok and not forced, "replay": replay, "forced401": forced, "t": time.time()})
        if not ok or forced:
            self.send(401, {"error": "signature already used" if replay else "bad signature"})
            return False
        return True

    def body(self):
        n = int(self.headers.get("Content-Length") or 0)
        return self.rfile.read(n) if n else b""

    def do_GET(self):
        self.epoch = EPOCH[0]
        if not self.auth(b""):
            return
        u = urllib.parse.urlparse(self.path)
        q = dict(urllib.parse.parse_qsl(u.query))
        if u.path == "/v1/capacity":
            with LOCK:
                ds = read("capdelays").split()
                if ds:
                    open(os.path.join(D, "capdelays"), "w").write("\n".join(ds[1:]))
            if ds:
                time.sleep(float(ds[0]))
            limit = int(read("limit", "120"))
            with LOCK:
                if self.stale():
                    return
                q = queued_now()
                rooms = read("rooms").split()
                if rooms:
                    room = int(rooms[0])
                    open(os.path.join(D, "rooms"), "w").write("\n".join(rooms[1:]))
                else:
                    room = int(read("room", "") or max(limit - q, 0))
            return self.send(200, {"workers": 10, "running": 0, "queued": q, "queued_all": limit - room, "free_slots": 10,
                                   "room": room, "limit_queued_all": limit, "oldest_queued_order": None, "recent": {"n": 0}})
        parts = u.path.split("/")
        if len(parts) == 4 and parts[1:3] == ["v1", "batches"]:
            with LOCK:
                b = BATCHES.get(parts[3])
                if not b:
                    return self.send(404, {"error": "no such batch"})
                now = time.time()
                jobs = [{"job_id": j["job_id"], "id": j["id"], "path": j["path"],
                         "state": j["state"] if j["ready"] <= now else "queued",
                         "started_at": (j["started"] if j["ready"] <= now else None),
                         "attempts": (1 if j["started"] is not None and j["ready"] <= now else 0),
                         "result": (dict(j["result"], attempt=1) if j["started"] is not None else dict(j["result"])) if j["ready"] <= now else None} for j in b["jobs"]]
            return self.send(200, {"batch_id": b["id"], "state": "done" if all(j["state"] != "queued" for j in jobs) else "open", "jobs": jobs})
        if len(parts) == 5 and parts[1:3] == ["v1", "batches"] and parts[4] == "events":
            bid, after, wait = parts[3], int(q.get("after", 0)), min(int(q.get("wait", 0)), 2)
            if read("gone", None) is not None:
                return self.send(404, {"error": "no such batch"})
            if read("eventsdown", None) is not None:
                return self.send(503, {"error": "mock: events down"})
            time.sleep(float(read("eventshang", "0") or 0))
            end = time.time() + wait
            while True:
                with LOCK:
                    b = BATCHES.get(bid)
                    if not b:
                        return self.send(404, {"error": "no such batch"})
                    now = time.time()
                    for j in b["jobs"]:
                        if j["seq"] is None and j["ready"] <= now:
                            SEQ[0] += 1
                            j["seq"] = SEQ[0]
                    evs = [{"event_id": j["seq"], "type": "job.done" if j["state"] == "done" else "job.failed",
                            "batch_id": bid, "data": {"job_id": j["job_id"], "id": j["id"], "path": j["path"], "state": j["state"],
                                                      "result": dict(j["result"], attempt=1) if j["started"] is not None else dict(j["result"])}}
                           for j in sorted(b["jobs"], key=lambda j: j["seq"] or 0) if j["seq"] is not None and j["seq"] > after and not j["silent"]]
                    done = all(j["seq"] is not None for j in b["jobs"])
                if evs or done or time.time() >= end:
                    nxt = max([after] + [j["seq"] for j in b["jobs"] if j["seq"] is not None])
                    return self.send(200, {"events": evs, "next_after": nxt, "batch_done": done})
                time.sleep(0.1)
        return self.send(404, {"error": "mock: unknown path"})

    def do_POST(self):
        self.epoch = EPOCH[0]
        raw = self.body()
        if self.path == "/mock/reset":   # (the test's setup: a new case)
            with LOCK:
                EPOCH[0] += 1
            return self.send(200, {"epoch": EPOCH[0]})
        if urllib.parse.urlparse(self.path).path == "/v1/batches" and take("body413"):   # lts-api read_body: a body not read whole, refused before auth and the client_batch_id lookup
            return self.send(413, {"error": "body over 16 MiB or unreadable"})
        if not self.auth(raw):
            return
        u = urllib.parse.urlparse(self.path)
        if u.path.endswith("/renew"):
            time.sleep(float(read("renewslow", "0") or 0))
            return self.send(200, {"batch_id": u.path.split("/")[3], "lease_until": int(time.time()) + 900})
        if u.path != "/v1/batches":
            return self.send(404, {"error": "mock: unknown path"})
        b = json.loads(raw)
        log("posts.log", {k: v for k, v in b.items() if k != "files"} | {"files": [{k: v for k, v in f.items() if k != "content"} | {"blob": blob(f.get("content", ""))} for f in b["files"]]})
        time.sleep(float(read("postdelay", "0") or 0))
        if any("toobig" in f.get("content", "") for f in b["files"]):
            return self.send(413, {"error": "payload too large"})
        with LOCK:
            if self.stale():
                return
            hook = read("onpost", None)
            if hook is not None:
                os.remove(os.path.join(D, "onpost"))
        if hook is not None:   # a test's hook, run once at the next POST (e.g. main moves while the files are checked)
            subprocess.run(["bash", "-c", hook], check=False)
        with LOCK:   # (the hook took time: the case may be over)
            if self.stale():
                return
            lost = take("lost503")
            down = not lost and read("down", None) is not None
            full = not lost and not down and not take("fullskip") and take("full")
        if lost:   # the request never reached the server: no batch made
            return self.send(503, {"error": "mock: upstream unreachable"})
        if down:
            return self.send(503, {"error": "mock: down"})
        if full:
            ra = read("retryafter", "1") or "1"
            return self.send(429, {"error": "queue full", "queued_all": 120, "limit": 120, "retry_after_s": int(ra)}, {"Retry-After": ra})
        limit = int(read("limit", "120"))
        with LOCK:
            if self.stale():
                return
            cb = b.get("client_batch_id")
            if cb and cb in BY_CLIENT and take("dup503"):
                return self.send(503, {"error": "mock: upstream lost"})
            if cb and cb in BY_CLIENT:
                old = BATCHES[BY_CLIENT[cb]]
                return self.send(200, {"batch_id": old["id"], "jobs": [], "duplicate": True})
            q = queued_now()
            if q + len(b["files"]) > limit:
                log("refused.log", {"files": len(b["files"]), "queued": q, "limit": limit})
                return self.send(429, {"error": "queue full", "queued_all": q, "limit": limit, "retry_after_s": 1}, {"Retry-After": "1"})
            bid = "b_%d" % (len(BATCHES) + 1)
            delay = float(read("delay", "6"))
            jobs = [{"job_id": "j_%s_%d" % (bid, n), "id": f.get("id"), "path": f["path"], "seq": None,
                     "ready": time.time() + (delay if "straggler" in f["content"] else 0.2), "silent": "silent" in f["content"], "content": f["content"],
                     "result": result(f["content"], b.get("oma_commit", ""), f["path"])} for n, f in enumerate(b["files"])]
            for j in jobs:
                j["result"].setdefault("verdict", None)
                c = j.pop("content")
                j["state"] = ("done" if j["result"]["verdict"] in ("accepted", "rejected") else
                              "cancelled" if any(m in c for m in ("noverdict", "leaseexp", "cancelrun")) else "failed")
                # (never started: a job cancelled while queued; started: any other, a running job cancelled included)
                j["started"] = None if any(m in c for m in ("noverdict", "leaseexp")) else int(time.time())
                j["silent"] = j["silent"] or "cancelrun" in c   # (lts-api records no event for a running job a batch DELETE cancels)
            BATCHES[bid] = {"id": bid, "jobs": jobs}
            if cb:
                BY_CLIENT[cb] = bid
        if take("postlate"):   # the batch is made, its answer comes late (the client may have given up)
            time.sleep(float(read("postlatesecs", "10") or 10))
        with LOCK:   # (after postlate's sleep the case may be over: its made503 and noid are not the next case's)
            if self.stale():
                return
            lost = take("made503")
            noid = not lost and take("noid")
        if lost:   # the batch is made, the answer lost on the way (a proxy's 503)
            return self.send(503, {"error": "mock: upstream answer lost"})
        if noid:   # the batch is made, the answer names none
            return self.send(202, {"jobs": []})
        return self.send(202, {"batch_id": bid, "jobs": [{"id": j["id"], "job_id": j["job_id"], "path": j["path"]} for j in jobs]})

    def do_DELETE(self):
        self.epoch = EPOCH[0]
        if not self.auth(b""):
            return
        time.sleep(float(read("deleteslow", "0") or 0))
        with LOCK:
            if self.stale():
                return
            gone, fail = read("delete404", None) is not None, False
            if not gone:
                fail = take("deletefail")
        if gone:
            return self.send(404, {"error": "no such batch"})
        if fail:
            return self.send(500, {"error": "mock: delete failed"})
        return self.send(202, {"cancelled": True})


ThreadingHTTPServer(("127.0.0.1", int(sys.argv[1])), H).serve_forever()

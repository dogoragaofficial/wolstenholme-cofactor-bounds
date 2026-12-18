#!/usr/bin/env python3
"""Checkpoint driver and transcript checker for mixed.cpp. Python 3.11+.

Start or resume: python tools/mixed_sweep.py --exe ./mixed --output DIR
Audit an existing transcript: use --audit-only in place of --exe ./mixed.
The default N is 10^9. Supply --limit 20000000000000 for the long run.
Use a fresh output directory for each binary or limit. Never run two writers
in one output directory. Counts at 10^12 are obtained by restriction.
"""
import argparse
from bisect import bisect_left, bisect_right
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
from hashlib import sha256
import json
from math import isqrt
import os
from pathlib import Path
import queue
import re
import subprocess
import threading
import time

MAX = 20_000_000_000_000
LOW = 1_000_000_000_000
HERE = Path(__file__).resolve().parent


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def digest(x):
    return sha256(x).hexdigest()


def stamp():
    return datetime.now(timezone.utc).isoformat(timespec="seconds")


def cubert(n):
    lo, hi = 0, 30000
    while lo + 1 < hi:
        m = (lo + hi) // 2
        if m**3 <= n:
            lo = m
        else:
            hi = m
    return lo


def primes_to(n):
    arr = bytearray(b"\1") * (n + 1)
    for p in range(2, isqrt(n) + 1):
        if arr[p]:
            arr[p*p::p] = bytes((n - p*p) // p + 1)
    return [p for p in range(3, n+1, 2) if arr[p]]


def jobs_for(n, primes):
    cube, maximum = cubert(n), isqrt(n // 2)
    tasks = []
    end = min(cube, 2000)
    # Split the smallest primes by ordinal number of the upper half.
    for q in primes[:bisect_right(primes, end)]:
        parts = min(256, max(1, (n * 1550) // (MAX * q)))
        if n < 10**12:
            parts = 4 if q <= 11 else 1  # exercise sharding in small checks
        for i in range(parts):
            tasks.append((q, q, i, parts))
    lo = end + 1
    while lo <= cube:
        hi = min(cube, lo + max(12, (lo * lo) // 240000) - 1)
        tasks.append((lo, hi, 0, 1))
        lo = hi + 1
    lo = cube + 1
    while lo <= maximum:
        hi = min(maximum, lo + min(5000, max(800, lo // 60)) - 1)
        tasks.append((lo, hi, 0, 1))
        lo = hi + 1
    # Cover all jobs exactly once. Stable mixing makes ETA estimates
    # less sensitive to the very different costs in the three regions.
    require(len(tasks) == len(set(tasks)), "duplicate work unit")
    require(sum(bisect_right(primes, hi) - bisect_left(primes, lo)
                for lo, hi, shard, parts in tasks if not shard) == len(primes),
            "coverage mismatch")
    return sorted(tasks, key=lambda x: digest(str(x).encode("ascii")))


def task_id(t):
    return "-".join(map(str, t))


def parse(raw, task, n, primes):
    lo, hi, part, parts = task
    cube = cubert(n)
    cap = max(n // (cube+1), min(n // 3, 50000000))
    header = f"N={n} q=[{lo},{hi}] shard={part}/{parts} cube={cube} sieve={cap}"
    lines = raw.splitlines()
    require(lines and lines[0] == header and lines[-1] == "done", ("incomplete", task))
    found, counts = [], []
    sums = {}
    for line in lines[1:-1]:
        hit = re.fullmatch(r"hit (\d+) least=(\d+)", line)
        if hit:
            x, q = map(int, hit.groups())
            require(lo <= q <= hi and 3 <= x <= n and x % q == 0 and x % 2, line)
            require(q in primes and all(x % d for d in primes if d < q), ("least", line))
            found.append(x)
            continue
        tag, *items = line.split()
        require(tag == ("small" if not counts else "large"), line)
        data = dict(item.split("=") for item in items)
        require(set(data) == set("q generated matches digit_scan factor_trials extra_tests "
                                 "product_length mixed lower seconds".split()), line)
        end = min(cube, hi) if tag == "small" else hi
        start = lo if tag == "small" else max(cube+1, lo)
        expected = max(0, bisect_right(primes, end) - bisect_left(primes, start))
        require(int(data["q"]) == expected, ("q coverage", task, line))
        counts.append((int(data["mixed"]), int(data["lower"])))
        for key in ("matches", "digit_scan", "factor_trials", "extra_tests", "product_length"):
            sums[key] = sums.get(key, 0) + int(data[key])
    require(len(counts) == 2 and sum(x for x, _ in counts) == len(found), ("hits", task))
    require(sum(y for _, y in counts) == sum(x <= LOW for x in found), ("lower", task))
    return found, sums


def atomic(path, obj):
    tmp = path.with_suffix(".tmp")
    tmp.write_text(json.dumps(obj, sort_keys=True, indent=1) + "\n", encoding="utf-8")
    os.replace(tmp, path)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=10**9)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--exe", type=Path)
    parser.add_argument("--audit-only", action="store_true")
    args = parser.parse_args()
    n, root = args.limit, args.output.resolve()
    require(27 <= n <= MAX and 1 <= args.jobs <= 64, "invalid limit or job count")
    require(args.audit_only or args.exe, "pass --exe for a new run")
    primes = primes_to(isqrt(n // 2))
    tasks = jobs_for(n, primes)
    directory = root / "units"
    meta = root / "manifest.json"
    manifest = {
        "limit": n, "max_q": isqrt(n//2), "cube": cubert(n),
        "cpp_sha256": digest((HERE / "mixed.cpp").read_bytes().replace(b"\r\n", b"\n")),
        "driver_sha256": digest(Path(__file__).read_bytes().replace(b"\r\n", b"\n")),
        "tasks_sha256": digest(json.dumps(tasks).encode("ascii")), "units": len(tasks),
        "q_primes": len(primes),
    }
    exe = args.exe.resolve() if args.exe else None
    if exe:
        manifest["exe_sha256"] = digest(exe.read_bytes())
    if meta.exists():
        saved = json.loads(meta.read_text(encoding="utf-8"))
        require(all(saved.get(k) == v for k, v in manifest.items()), "manifest differs")
    else:
        require(not args.audit_only, "missing manifest")
        directory.mkdir(parents=True, exist_ok=True)
        atomic(meta, manifest)
    pending = queue.Queue()
    done, hits, totals = 0, set(), {}
    hashes = {}
    start = time.monotonic()
    stopping = threading.Event()
    lock = threading.Lock()

    def add(task, raw, expected_digest):
        nonlocal done
        require(digest(raw.encode("ascii")) == expected_digest, ("digest", task))
        values, counts = parse(raw, task, n, primes)
        for x in values:
            require(x not in hits, ("duplicate", x))
            hits.add(x)
        for k, v in counts.items():
            totals[k] = totals.get(k, 0) + v
        hashes[task_id(task)] = expected_digest
        done += 1

    def path(task):
        return directory / (task_id(task) + ".json")

    for task in tasks:
        file = path(task)
        if file.exists():
            unit = json.loads(file.read_text(encoding="utf-8"))
            add(task, unit["raw"], unit["sha256"])
        else:
            pending.put(task)
    original = done
    print(stamp(), "N", n, "q count", len(primes), "finished", done, "of", len(tasks),
          "known hits", sorted(hits), flush=True)
    if args.audit_only:
        require(pending.empty(), ("unfinished", pending.qsize()))

    def worker(worker_id):
        flags = (subprocess.BELOW_NORMAL_PRIORITY_CLASS | subprocess.CREATE_NO_WINDOW
                 if os.name == "nt" else 0)
        child = subprocess.Popen([str(exe), str(n), "--worker"], stdin=subprocess.PIPE,
                                 stdout=subprocess.PIPE, text=True, encoding="ascii",
                                 creationflags=flags)
        print(stamp(), "worker", worker_id, "PID", child.pid, flush=True)
        try:
            while not stopping.is_set():
                try:
                    task = pending.get_nowait()
                except queue.Empty:
                    break
                child.stdin.write(" ".join(map(str, task)) + "\n")
                child.stdin.flush()
                lines = []
                while True:
                    line = child.stdout.readline()
                    require(line, ("worker stopped", worker_id, child.poll(), task))
                    lines.append(line)
                    if line.strip() == "done":
                        break
                raw = "".join(lines)
                checksum = digest(raw.encode("ascii"))
                with lock:
                    add(task, raw, checksum)
                    atomic(path(task), {"raw": raw, "sha256": checksum})
                    elapsed = time.monotonic() - start
                    eta = int(elapsed * (len(tasks) - done) / (done - original))
                    status = {"utc": stamp(), "done": done, "total": len(tasks),
                              "elapsed_s": round(elapsed, 2), "eta_s": eta,
                              "mixed": sorted(hits), "totals": totals}
                    atomic(root / "progress.json", status)
                    if done % 10 == 0 or "hit " in raw:
                        print(stamp(), done, "/", len(tasks), task_id(task), "elapsed",
                              int(elapsed), "eta", eta, "hits", sorted(hits), flush=True)
            child.stdin.close()
            require(child.wait() == 0, ("worker failed", worker_id))
        except BaseException:
            stopping.set()
            child.kill()
            child.wait()
            raise

    if not pending.empty():
        if os.name == "posix":
            os.nice(5)
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            list(pool.map(worker, range(args.jobs)))
    require(done == len(tasks), "incomplete sweep")
    require(len(list(directory.glob("*.json"))) == len(tasks), "unknown units")
    summary = {"N": n, "complete": True, "units": done, "mixed": sorted(hits),
               "lower_limit": min(n, LOW), "lower_mixed": sorted(x for x in hits if x<=LOW),
               "totals": totals, "raw_sha256": digest(json.dumps(hashes, sort_keys=True).encode())}
    print(json.dumps(summary, indent=2), flush=True)
    if not args.audit_only:
        atomic(root / "summary.json", summary)
    elif (root / "summary.json").exists():
        require(json.loads((root / "summary.json").read_text(encoding="utf-8")) == summary,
                "summary mismatch")


if __name__ == "__main__":
    main()


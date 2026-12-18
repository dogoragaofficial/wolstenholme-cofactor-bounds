#!/usr/bin/env python3
"""Compact and verify mixed-sieve transcripts, with independent count tests.

python tools/mixed_archive.py --pack RUN_DIR transcript.json.gz
python tools/mixed_archive.py transcript.json.gz

This checks the archived execution *record*. Rerunning the C++ program
is necessary for an independent replay of the mathematical computation.
"""
from argparse import ArgumentParser
from bisect import bisect_left, bisect_right
from collections import Counter
import gzip
import json
from math import comb, isqrt
from pathlib import Path
import re

if __package__:
    from . import mixed_sweep as driver
else:
    import mixed_sweep as driver

require = driver.require
digest = driver.digest


def digits(n, q):
    out = []
    while n:
        n, d = divmod(n, q)
        out.append(d)
    return list(reversed(out)) or [0]


def no_carry_count(n, q):
    """Count numbers in [0,n] with every digit at most floor(q/2)."""
    h = q // 2
    lower = 0
    ds = digits(n, q)
    for i, d in enumerate(ds):
        lower += min(d, h+1) * (h+1)**(len(ds)-i-1)
        if d > h:
            return lower
    return lower + 1


def expected_generation(n, q, part, parts):
    """Derive exact work sizes from the digit cutoff, without enumerating halves."""
    limit = n // q
    best = None
    for width in range(1, len(digits(limit, q))):
        low = (q//2 + 1)**width
        high = no_carry_count(limit // q**width, q)
        option = (low + high, width, low, high)
        if best is None or option < best:
            best = option
    _, _, low, high = best
    return low + (high + parts - 1 - part) // parts


def digit_dp(n, q):
    """Count matches before factor tests independently of the C++ partition."""
    coeff = [comb(2*d, d) % q for d in range(q//2+1)]

    def count(bound):
        state = {(1, 0, True): 1}
        for upper in digits(bound, q):
            new = Counter()
            for (r, bit, tight), ways in state.items():
                stop = min(upper, q//2) if tight else q//2
                for d in range(stop+1):
                    new[(r*coeff[d] % q, (bit+d)&1, tight and d == upper)] += ways
            state = new
        return state[2, 1, False] + state[2, 1, True]

    return count(n//q) - count(q-1)


def audit(obj):
    meta, summary, units = obj["manifest"], obj["summary"], obj["units"]
    n = meta["limit"]
    require(27 <= n <= driver.MAX, "out of range")
    prime_limit = isqrt(n//2)
    primes = driver.primes_to(prime_limit)
    tasks = driver.jobs_for(n, primes)
    cube = driver.cubert(n)
    require((meta["cube"],meta["max_q"],meta["units"],meta["q_primes"]) ==
            (cube, prime_limit, len(tasks), len(primes)), "manifest coverage")
    require(meta["tasks_sha256"] == digest(json.dumps(tasks).encode("ascii")), "schedule")
    for src, tag in (("mixed.cpp","cpp_sha256"),("mixed_sweep.py","driver_sha256")):
        require(digest((driver.HERE/src).read_bytes().replace(b"\r\n",b"\n")) == meta[tag], src)
    require(len(units) == len(tasks), "missing or extra units")
    hits, hashes, totals = [], {}, Counter()
    dp_counts = Counter()
    for task in tasks:
        lo, hi, part, parts = task
        name = driver.task_id(task)
        unit = units[name]
        raw = unit["raw"]
        require(digest(raw.encode("ascii")) == unit["sha256"], ("hash", name))
        hashes[name] = unit["sha256"]
        values, counts = driver.parse(raw, task, n, primes)
        hits.extend(values)
        totals.update(counts)
        expected = scanned = 0
        for q in primes[bisect_left(primes, lo):bisect_right(primes, hi)]:
            if q <= cube:
                expected += expected_generation(n, q, part, parts)
                if q <= 251 and lo == hi:
                    dp_counts[q] += counts["matches"]
            else:
                h = q//2
                top = min(h, (n//q)//q)
                scanned += min(h, n//q - 2*q) if top == 2 else h
        gen = re.findall(r" generated=(\d+) ",raw)
        require(gen == [str(expected),"0"], ("halves", name, gen, expected))
        require(counts["digit_scan"] == scanned, ("scan bounds", name))
    for q in primes[:bisect_right(primes, min(251, cube))]:
        require(dp_counts[q] == digit_dp(n,q), ("independent DP",q))
    require(len(hits) == len(set(hits)), "overlap")
    report = {"N":n,"complete":True,"units":len(tasks),"mixed":sorted(hits),
              "lower_limit":min(n,driver.LOW),
              "lower_mixed":sorted(x for x in hits if x<=driver.LOW),
              "totals":dict(totals),"raw_sha256":digest(json.dumps(hashes,sort_keys=True).encode())}
    require(report == summary, "recorded totals do not match")
    print(f"PASS {len(tasks)} work units, {len(primes)} least-prime strata, "
          f"{len(dp_counts)} independent digit counts")
    print(json.dumps(report,indent=2))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--pack", type=Path, help="directory with completed mixed_sweep run")
    parser.add_argument("archive", type=Path)
    args = parser.parse_args()
    if args.pack:
        def read(p):
            return json.loads(p.read_text(encoding="utf-8"))
        root = args.pack
        obj = {"manifest":read(root/"manifest.json"),"summary":read(root/"summary.json"),
               "units":{p.stem:read(p) for p in (root/"units").glob("*.json")}}
        audit(obj)
        blob = json.dumps(obj,sort_keys=True,separators=(",",":")).encode("ascii")
        with args.archive.open("xb") as file:
            with gzip.GzipFile(filename="",fileobj=file,mode="wb",mtime=0) as out:
                out.write(blob)
    else:
        with gzip.open(args.archive,"rb") as file:
            audit(json.load(file))
    print("Archive SHA256", digest(args.archive.read_bytes()))


if __name__ == "__main__":
    main()


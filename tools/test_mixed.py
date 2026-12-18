#!/usr/bin/env python3
"""Check the exact native mixed sieve against a direct odd scan.

Usage from the repository root: python tools/test_mixed.py ./mixed
"""
from itertools import chain
from math import comb, isqrt
from pathlib import Path
import subprocess
import sys
import re

if __package__:
    from . import mixed_sweep as driver
else:
    import mixed_sweep as driver


def require(test, name):
    if not test:
        raise ArithmeticError(name)


def accepts(m, q):
    """Lucas on binom(2*m-1,m-1), independent of central symmetry."""
    x, y = 2*m-1, m-1
    r = 1
    while x or y:
        x, a = divmod(x, q)
        y, b = divmod(y, q)
        r = (r*comb(a, b)) % q
        if not r:
            return False
    return r == 1


def trial(n):
    p = 3
    while p*p <= n:
        if n % p == 0:
            yield p
            while n % p == 0:
                n //= p
        p += 2
    if n > 1:
        yield n


def reference(n):
    """Directly count all matches *before* roughness and primality tests."""
    cube = driver.cubert(n)
    matches = [0, 0]
    for q in driver.primes_to(isqrt(n//2)):
        begin = q if q <= cube else 2*q+1
        for m in range(begin, n//q+1, 2):
            if q>cube and m%q == 0:
                continue
            if accepts(m, q):
                matches[int(q > cube)] += 1
    hits = []
    for x in range(3, n+1, 2):
        ps = list(trial(x))
        if len(ps) >= 2 and all(accepts(x, p) for p in ps):
            hits.append(x)
    return matches, hits


def main():
    exe = Path(sys.argv[1]).resolve()
    for n in chain((27, 28, 29, 49, 50, 51, 125, 332, 333, 334, 1000, 1001),
                   (p**3 + delta for p in (7,11,13,31) for delta in (-1,0,1)),
                   (27172, 27173, 27174, 30899, 61479, 100000)):
        expected = reference(n)
        raw = subprocess.check_output([str(exe), str(n)], text=True, encoding="ascii")
        qmax = isqrt(n//2)
        primes = driver.primes_to(qmax)
        hits, _ = driver.parse(raw, (3, qmax, 0, 1), n, primes)
        got = ([int(x) for x in re.findall(r" matches=(\d+) ",raw)], sorted(hits))
        require(got == expected, (n, got, expected))
        print("PASS", n, got)
    # Check sharding independently of the unsharded invocation.
    n = 100000
    tasks = driver.jobs_for(n, driver.primes_to(isqrt(n//2)))
    commands = "".join("%d %d %d %d\n" % t for t in tasks)
    got = subprocess.check_output([str(exe), str(n), "--worker"], input=commands,
                                  text=True, encoding="ascii")
    lst = got.split("done\n")
    require(len(lst) == len(tasks)+1 and not lst[-1], "worker framing")
    all_hits = []
    count = 0
    for task, output in zip(tasks, lst):
        hits, totals = driver.parse(output+"done\n", task, n, driver.primes_to(isqrt(n//2)))
        all_hits.extend(hits)
        count += totals["matches"]
    require((count, sorted(all_hits)) == (sum(expected[0]),expected[1]), "shards")
    print("PASS", len(tasks), "shards, matching candidates", count)


if __name__ == "__main__":
    main()


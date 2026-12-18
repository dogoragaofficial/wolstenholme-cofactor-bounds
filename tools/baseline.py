#!/usr/bin/env python3
"""Independent exact replay for the cofactor theorem in Hughes, edition 6.

Run with Python 3.11+ from any working directory. This uses Hughes's T2Data
only as untrusted factor and prime-certificate witnesses. Other arithmetic
is recomputed. It does NOT perform the large mixed-integer search in §5.
Every check, including the negative controls, remains active under python -O.
"""

from __future__ import annotations

import ast
import json
import re
from math import comb, gcd, isqrt, prod
from pathlib import Path

SOURCE = Path(__file__).resolve().parents[1] / "WolstenholmeConversePrimePowers"
LIMIT = 1 << 20


class Invalid(ValueError):
    """Missing, malformed or mathematically invalid evidence."""


def check(ok, *info):
    if not ok:
        raise Invalid(" ".join(map(str, info)))


def parse(text):
    """Accept the seven literal witness arrays and a literal table, no eval."""
    rows = {}
    pattern = r"^def (pockCerts\d+|t2Table) [^\n]*? := (\[\n.*?^\s*\])\s*$"
    for name, value in re.findall(pattern, text, re.M | re.S):
        check(name not in rows and re.fullmatch(r"[\s0-9(),\[\]]+", value),
              "unexpected syntax or duplicate array", name)
        rows[name] = ast.literal_eval(value)
    keys = [f"pockCerts{i}" for i in range(7)]
    check(set(rows) == set(keys + ["t2Table"]), "missing certificate arrays")
    return [c for key in keys for c in rows[key]], rows["t2Table"]


def trial(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def factor(n):
    """Small integers only. Used for cofactors and the named §5 cases."""
    check(n >= 1, "invalid integer", n)
    fs = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            fs[d] = fs.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        fs[n] = 1
    return fs


def prime_product(fs, bound, depth):
    """Check all prime inputs and multiplicities before forming the product."""
    check(type(fs) is list and fs, "empty factors", bound)
    seen = set()
    value = 1
    for p, e in fs:
        check(type(p) is int and type(e) is int and 2 <= p <= bound
              and p not in seen and 1 <= e <= bound.bit_length(),
              "invalid prime power", p, e)
        seen.add(p)
        if p < LIMIT:
            check(trial(p), "failed trial division", p)
        else:
            check(p in depth, "missing Pocklington proof", p)
        value *= p ** e
        check(value <= bound, "factor product too large", bound)
    return value


def validate(certs, table):
    """Rederive primality by increasing integer, never by probable-prime test."""
    check(len(certs) == 647, "Pocklington count")
    depth = {}
    for n, a, fs in sorted(certs, key=lambda row: row[0]):
        check(type(n) is int and LIMIT <= n < 10**72 and n not in depth
              and type(a) is int and 1 < a < n, "invalid certificate", n)
        f = prime_product(fs, n - 1, depth)
        check((n - 1) % f == 0 and n < (f + 1)**2, "Pocklington size", n)
        check(pow(a, n - 1, n) == 1, "power residue", n)
        for q, _ in fs:
            check(gcd(pow(a, (n - 1) // q, n) - 1, n) == 1,
                  "nontrivial gcd", n, q)
        depth[n] = 1 + max(depth.get(q, 0) for q, _ in fs)
    check(max(depth.values()) == 7, "unexpected tree depth")
    check([m for m, _ in table] == list(range(2, 141)), "cofactor coverage")
    for m, fs in table:
        target = comb(2 * m, m) // 2 - 1
        check(prime_product(fs, target, depth) == target, "factor equality", m)
    needed = {q for row in certs + table for q, _ in row[-1] if q >= LIMIT}
    check(needed == set(depth), "unreferenced or missing primality proofs")
    return {"factorizations": len(table), "prime_power_terms": sum(len(fs) for _, fs in table),
            "certificates": len(depth), "depth": max(depth.values()),
            "longest_prime_digits": len(str(max(depth)))}


def w(n):
    return comb(2 * n - 1, n - 1)


def lucas(n, p):
    """w(n) modulo p. This uses the noncentral representation, including at 2."""
    x, y = 2 * n - 1, n - 1
    z = 1
    while x or y:
        x, a = divmod(x, p)
        y, b = divmod(y, p)
        z = z * comb(a, b) % p
        if not z:
            return 0
    return z


def w_local(n, p, e):
    """w(n) mod p^e by factorial unit parts, without Jacobsthal or Lucas.

    Each full block of units has product -1 except at 2^e with e >= 3, where
    it is +1 (pair every unit with its inverse). Multiples of p are handled
    recursively after extracting a factor p from each. For large odd p at
    e = 2, the product over 1 <= j < p of (b*p+j) is (p-1)! mod p^2,
    since sum(1/j) = 0 mod p by pairing j with p-j. Use blocks of length p
    in this case, even if p^2 and n are both very large.
    """
    mod = p ** e
    block, period = mod, 1 if p == 2 and e >= 3 else -1
    if p != 2 and e == 2:
        block, period = p, 1
        for j in range(1, p):
            period = period * j % mod

    def unit(x):
        val, u = 0, 1
        while x:
            blocks, r = divmod(x, block)
            u = u * pow(period, blocks, mod) % mod
            for j in range(x - r + 1, x + 1):
                if j % p:
                    u = u * j % mod
            x //= p
            val += x
        return val, u

    a, u = unit(2 * n - 1)
    b, v = unit(n)
    c, t = unit(n - 1)
    check(a >= b + c, "negative valuation", n, p, e)
    return pow(p, a - b - c, mod) * u * pow(v * t, -1, mod) % mod


def cofactor_cases(table):
    total = even = lucas_reject = 0
    rad_hits, hits = [], []
    for m, fs in table:
        mf = factor(m)
        for p, e in fs:
            if p <= 2 * m:
                continue
            total += 1
            n = m * p
            check(e == 1 and (w(m) - 1) % (p * p), "large square", m, p)
            # Directly check the large prime too, without a p-sized factorial.
            check(comb(2 * m, m) % p == 2, "large prime residue", m, p)
            rad = all(lucas(n, r) == 1 for r in mf)
            full = all(w_local(n, r, a) == 1 for r, a in mf.items())
            if not m % 2:
                check(not rad and lucas(n, 2) == 0, "parity failure", m, p)
                even += 1
            elif not rad:
                lucas_reject += 1
            if rad:
                rad_hits.append([m, p])
            if full:
                hits.append([m, p])
    check((total, even, lucas_reject) == (384, 206, 176), "large prime counts")
    check(rad_hits == [[9, 37], [29, 937]] and hits == [[29, 937]], "large prime survivors")
    # Enumerate independently of T2Data's small factors.
    small, squares, threes = [], [], []
    for m in range(2, 141):
        t = w(m) - 1
        for p in range(5, m):
            if m % p and trial(p) and t % p == 0:
                small.append([m, p])
                check(t % p**3, "cube obstruction failed", m, p)
                check(w(m * p) % (m * p) != 1, "intermediate k=1", m, p)
                if t % p**2 == 0:
                    squares.append([m, p])
                    check(w(m * p**2) % (m * p**2) != 1, "intermediate k=2", m, p)
        if m % 2 and m % 3:
            threes.append(m)
            check(w(3 * m) % 81 != 1, "3-adic obstruction failed", m)
            for k in (1, 2, 3):
                n = m * 3**k
                check(w(n) % n != 1, "small 3-adic case", m, k)
    check(len(small) == 62 and squares == [[104, 17], [107, 7], [113, 7], [137, 17]]
          and len(threes) == 46, "small prime counts")
    return {"large_candidates": total, "even": even, "odd_Lucas_rejections": lucas_reject,
            "radical_survivors": rad_hits, "C1_survivors": hits, "intermediate": len(small),
            "intermediate_squares": squares, "odd_cofactors_coprime_to_3": len(threes)}


def named_examples():
    check([w(i) for i in range(1, 13)] ==
          [1, 3, 10, 35, 126, 462, 1716, 6435, 24310, 92378, 352716, 1352078], "small w")
    check(w(9) - w(3) == 100 * 3**5 and w(4) - w(2) == 32, "sharpness examples")
    check((w(37) % 9, w(73) % 9, w(53) % 11, w(50) % 5**6, w(418) % 418)
          == (7, 0, 0, 14253, 210), "residue examples")
    check(w(29) % 937**2 == 175220 and w(937) % 29 == 1, "semiprime factors")
    n = 29 * 937
    t = w(n)
    check(n == 27173 and t % n == 1 and t % n**2 != 1, "semiprime witness")
    for n in range(1, 121):
        for p in (2, 3, 5, 7, 11, 17):
            check(lucas(n, p) == w(n) % p, "Lucas control", n, p)
            for e in range(1, 5):
                check(w_local(n, p, e) == w(n) % p**e, "unit control", n, p, e)


def prime_residues():
    result = {}
    for p, expected_d, expected_n, digit in (
        (16843, 522521531550420813011, 255092756000738918088, 3323),
        (2124679, 24620674631675752683628330993976, 34816165614395017212486850536681, 1624374),
    ):
        check(trial(p), "not prime", p)
        d = num = 1
        mod = p**5
        for j in range(1, p):
            d = d * j % mod
            num = num * (p + j) % mod
        value = num * pow(d, -1, mod) % mod
        check((d, num) == (expected_d, expected_n) and value == 1 + digit * p**4,
              "p^5 residue", p)
        result[p] = {"w_mod_p5": value, "digit": digit}
    return result


MIXED = [333, 27173, 30899, 61479, 115625, 708831, 2001341, 2126493, 16024189487]


def mixed_cases():
    records = {}
    for n in MIXED:
        fs = factor(n)
        check(len(fs) > 1 and all(lucas(n, p) == 1 for p in fs), "radical condition", n)
        bad = [(p**e, w_local(n, p, e)) for p, e in fs.items()]
        bad = [(m, r) for m, r in bad if r != 1]
        if bad:
            records[n] = {"C1": False, "failing_modulus_and_residue": bad[0]}
        else:
            # Compute locally at n itself, then independently check the lift.
            check(len(fs) == 2 and all(p >= 5 and e == 1 for p, e in fs.items()), "shape", n)
            p = min(fs)
            r = w_local(n, p, 2)
            check(r == w_local(n // p, p, 2) and r != 1, "C2 check", n)
            records[n] = {"C1": True, "C2_failing_modulus_and_residue": (p**2, r)}
    check([n for n, rec in records.items() if rec["C1"]] == [27173, 2001341, 16024189487],
          "mixed survivors")
    return records



def prime_powers():
    """Count all odd prime powers at both §5 cutoffs and classify their C1.

    For exponent >= 4, p <= floor((2*10^13)^(1/4)), so direct w(p) mod p^4
    calculations suffice. The exponent 2 and 3 counts use Wolstenholme and
    Jacobsthal for p >= 5. The lone p = 3 contribution to C1 is n = 9.
    No exhaustive Wolstenholme-prime search for C2 is inferred here.
    """
    top = 2 * 10**13
    high = isqrt(top)
    primes = bytearray([1]) * (high + 1)
    primes[:2] = bytes(2)
    for p in range(2, isqrt(high) + 1):
        if primes[p]:
            primes[p * p::p] = bytes((high - p * p) // p + 1)
    for p in range(5, isqrt(high) + 1, 2):
        if primes[p]:
            check(w(p) % p**4 != 1, "higher prime power needs review", p)
    totals = {}
    for cap, pi2, pi3, pp, c1 in [(10**12, 78498, 1229, 80032, 79724),
                                    (top, 314113, 2976, 317613, 317086)]:
        powers = squares = cubes = 0
        for p in range(3, isqrt(cap) + 1, 2):
            if primes[p]:
                squares += 1
                cubes += int(p**3 <= cap)
                x = p * p
                while x <= cap:
                    powers += 1
                    x *= p
        check((squares + 1, cubes + 1, powers, squares + cubes - 1) == (pi2, pi3, pp, c1),
              "prime power counts", cap)
        totals[cap] = {"odd_prime_powers": powers, "C1": squares + cubes - 1,
                       "pi_floor_sqrt": squares + 1, "pi_floor_cuberoot": cubes + 1}
    return totals


def direct_scan():
    """For each composite n <= 100000, compare the prefilter and exact w(n)."""
    rad = passes = 0
    mixed_rad, mixed_passes = [], []
    value = 1
    for n in range(2, 100001):
        value, rem = divmod(value * (4 * n - 2), n)
        check(rem == 0, "nonintegral recurrence", n)
        if trial(n):
            continue
        fs = factor(n)
        pre = n % 2 == 1 and all(lucas(n, p) == 1 for p in fs)
        if pre:
            rad += 1
            if len(fs) > 1:
                mixed_rad.append(n)
            check(all(w_local(n, p, e) == 1 for p, e in fs.items()) == (value % n == 1),
                  "prefilter replay", n)
        if value % n == 1:
            check(pre and value % (n * n) != 1, "small full scan", n)
            passes += 1
            if len(fs) > 1:
                mixed_passes.append(n)
    check((rad, passes, mixed_rad, mixed_passes) == (97, 77, MIXED[:4], [27173]),
          "small scan counts")
    return {"limit": 100000, "odd_composite_radical_hits": rad,
            "mixed_radical_hits": mixed_rad, "C1": passes, "C1_mixed": mixed_passes,
            "C2": 0, "C3": 0}


def negative_controls(certs, table):
    """Deliberately corrupt individual inputs, keeping the originals untouched."""
    n, _, fs = certs[0]
    bad = [
        (certs[1:], table, "missing proof"),
        (certs[:1] + certs[:-1], table, "duplicate proof"),
        ([(n, n - 1, fs)] + certs[1:], table, "gcd failure"),
        ([(n, 2, [(2, 1)])] + certs[1:], table, "undersized divisor"),
        ([(n, 2, [(4, 1)])] + certs[1:], table, "composite base"),
        ([(n, 2, [(n, 1)])] + certs[1:], table, "self-reference"),
        (certs, table[:-1], "incomplete range"),
        (certs, [(2, [(2, 0)])] + table[1:], "zero multiplicity"),
        (certs, [table[0], (3, [(3, 1)])] + table[2:], "wrong product"),
    ]
    for witnesses, rows, label in bad:
        try:
            validate(witnesses, rows)
        except Invalid:
            continue
        raise Invalid("accepted corrupted input " + label)
    return len(bad)


def main():
    certs, table = parse((SOURCE / "T2Data.lean").read_text(encoding="utf-8"))
    report = {"table": validate(certs, table), "cofactors": cofactor_cases(table)}
    named_examples()
    report["p5"] = prime_residues()
    report["nine_listed_mixed_cases_only"] = mixed_cases()
    report["odd_prime_powers"] = prime_powers()
    report["small_scan"] = direct_scan()
    report["rejected_mutations"] = negative_controls(certs, table)
    report["full_mixed_search_to_2e13_repeated"] = False
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()


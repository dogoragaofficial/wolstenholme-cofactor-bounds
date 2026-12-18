#!/usr/bin/env python3
"""Exact tests for the cubic spectrum of base-p words with digits 0 and 1.

Run python3 tools/spectrum.py from anywhere, with the path adapted as needed.
Python 3.11+ and sibling baseline.py suffice. All checks survive python -O.
The combinatorial proof is in docs/spectrum.md. This program supplies finite tests.
"""

from __future__ import annotations

import json
from collections import Counter
from itertools import product
from math import comb
from pathlib import Path
from runpy import run_path

w_local = run_path(str(Path(__file__).with_name("baseline.py")))["w_local"]


def check(ok, *information):
    if not ok:
        raise ValueError(" ".join(map(str, information)))


def positions(gaps):
    out = [0]
    for g in gaps:
        check(g >= 1, "bad gap", g)
        out.append(out[-1] + g)
    return out


def statistics(x):
    """Count from actual position differences, without a gap recurrence."""
    indices = set(x)
    return tuple(sum(i + d in indices for i in indices) for d in (1, 2))


def bounds(t, a):
    """The ordinary lower and upper endpoints. Free words lose one at the top."""
    check(0 <= a <= t, "invalid A", t, a)
    return (0, t) if a == 0 else (max(0, 2 * a - t - 1), t - 1)


def realize(t, a, b):
    """Return one gap tuple, with a gap at least 3 if one is possible."""
    lo, hi = bounds(t, a)
    check(lo <= b <= hi, "invalid B", t, a, b)
    if a == 0:
        return (2,) * b + (3,) * (t - b)
    runs = max(1, a - b)
    twos = b - a + runs
    other = (2,) * twos + (3,) * (t - a - twos)
    first = (1,) * (a - runs + 1)
    middle = tuple(i for g in other[:runs - 1] for i in (g, 1))
    return first + middle + other[runs - 1:]


def extend(states):
    """Append one gap, counting every word over the reduced alphabet."""
    result = Counter()
    for (prev, free, a, b), count in states.items():
        for g in (1, 2, 3):
            state = (g == 1, free or g == 3, a + (g == 1),
                     b + (g == 2) + (prev and g == 1))
            result[state] += count
    return result


def direct_counts(t):
    out = Counter()
    for gaps in product((1, 2, 3), repeat=t):
        a, b = statistics(positions(gaps))
        out[(3 in gaps, a, b)] += 1
    return out


def residue(p, t, a, b):
    mod = p ** 3
    return pow(2, t, mod) * (1 + p * a + p * p * (b - a + comb(a, 2))) % mod


def check_pairs(t, states):
    measured = Counter()
    for (_, free, a, b), count in states.items():
        measured[(free, a, b)] += count
    check(sum(measured.values()) == 3 ** t, "incomplete word counts", t)
    if t <= 9:
        check(measured == direct_counts(t), "direct enumeration mismatch", t)
    ordinary = {(a, b) for _, a, b in measured}
    infinite = {(a, b) for free, a, b in measured if free}
    expected = set()
    expected_free = set()
    for a in range(t + 1):
        lo, hi = bounds(t, a)
        for b in range(lo, hi + 1):
            gaps = realize(t, a, b)
            check(len(gaps) == t and statistics(positions(gaps)) == (a, b),
                  "wrong construction", t, a, b, gaps)
            check((3 in gaps) == (b < hi), "wrong free status", t, a, b)
            expected.add((a, b))
            if b < hi:
                expected_free.add((a, b))
            else:
                multiplicity = 1 if a == 0 else t - a + 1
                check(measured[(False, a, b)] == multiplicity,
                      "finite pair count", t, a, b)
    check(expected == ordinary and expected_free == infinite, "pair support", t)
    check(all(a < t for a, _ in infinite), "free gap with A=t", t)
    return measured


def check_residues(p, t, measured):
    """Compare canonical intervals with all multiplicities in the gap counts."""
    ordinary = Counter()
    infinite = set()
    for (free, a, b), count in measured.items():
        w = residue(p, t, a, b)
        ordinary[w] += count
        if free:
            infinite.add(w)
    finite = {w: count for w, count in ordinary.items() if w not in infinite}
    expected = set()
    expected_free = set()
    expected_finite = {}
    total = free_total = 0
    for a in range(min(t, p - 1) + 1):
        lo, hi = bounds(t, a)
        d = hi - lo + 1
        total += min(p, d)
        free_total += min(p, d - 1)
        expected.update(residue(p, t, a, b) for b in range(lo, hi + 1))
        expected_free.update(residue(p, t, a, b) for b in range(lo, hi))
        if d <= p:
            expected_finite[residue(p, t, a, hi)] = 1 if a == 0 else t - a + 1
    check(set(ordinary) == expected and len(ordinary) == total, "spectrum", p, t)
    check(infinite == expected_free and len(infinite) == free_total, "free", p, t)
    check(finite == expected_finite, "finite multiplicity", p, t)
    lifts = set(range(pow(2, t, p), p ** 3, p))
    critical = (3 * p - 1) // 2
    s = t + 1
    check(set(ordinary) <= lifts and (set(ordinary) == lifts) == (s >= critical),
          "ordinary threshold", p, s)
    check((infinite == lifts) == (s > critical), "free threshold", p, s)
    if s == critical - 1:
        check(total == p * p - 2, "one below threshold", p, s)
    if s == critical:
        exceptional = residue(p, t, p - 1, t - 1)
        check(finite == {exceptional: (p + 1) // 2}, "boundary count", p)
    return {"s": s, "lift_count": total, "infinite_lift_count": free_total,
            "finite_multiplicities": sorted(finite.items())}


def check_actual(p, x, k=0):
    """The independent left hand side uses factorial unit parts, not the formula."""
    m = sum(p ** i for i in x)
    a, b = statistics(x)
    expected = residue(p, len(x) - 1, a, b)
    actual = w_local(m * p ** k, p, 3)
    check(expected == actual, "factorial disagreement", p, x, k, expected, actual)
    return actual


def all_lift_witnesses(p):
    """Verify one cofactor for each lift at first coverage and two at first free coverage."""
    critical = (3 * p - 1) // 2
    calls = 0
    for s in (critical, critical + 1):
        t = s - 1
        found = set()
        for a in range(p):
            lo, hi = bounds(t, a)
            for b in range(lo, lo + p):
                gaps = realize(t, a, b)
                w = check_actual(p, positions(gaps))
                calls += 1
                found.add(w)
                if s > critical:
                    check(b < hi, "no spare gap", p, t, a, b)
                    j = gaps.index(3)
                    changed = gaps[:j] + (7,) + gaps[j + 1:]
                    check(check_actual(p, positions(changed), 1) == w, "stretch", p, s)
                    calls += 1
        check(len(found) == p * p, "missing lift", p, s)
    return calls


def controls():
    """Falsify stronger statements. A local pass alone is not a global example."""
    check(w_local(4, 3, 3) == 8 and residue(3, 1, 1, 0) == 17, "ternary extension")
    check(comb(11, 5) % 625 == 462 and 2 * (1 + 5 - 25) % 625 == 587, "fourth digit")
    check(check_actual(5, [0, 1, 2]) != residue(5, 2, 2, 0), "omitted overlap")
    check(check_actual(5, [0, 1, 2, 4, 6]) == 101, "five units mod 25")
    check(check_actual(43, list(range(7)) + list(range(8, 23, 2))) == 70263,
          "fifteen units mod 1849")
    check(w_local(121 * 27, 3, 3) == 1 and w_local(121 * 27, 11, 1) == 8,
          "ternary local vs global")
    x = [0, 1, 2, 3, 4, 6, 7]
    n = 7 ** 3 * sum(7 ** j for j in x)
    check(check_actual(7, x, 3) == 1 and n % 17 == 0 and w_local(n, 17, 1) == 0,
          "seven units local vs global")
    check(2 ** 4 - 1 == 3 * 5 and 2 ** 14 - 1 == 3 * 43 * 127, "candidate list")
    for p in (5, 43, 127):
        check(all(p % d for d in range(2, p)), "composite candidate", p)
    for s, p, a, b in [(5, 5, 2, 4), (15, 43, 6, 18), (15, 127, 125, 124)]:
        t = s - 1
        solutions = [(u, v) for u in range(p) for v in range(p)
                     if residue(p, t, u, v) == 1]
        check(solutions == [(a, b)], "canonical target", p, s, solutions)
        check(all(residue(p, t, u, v) != 1 for u in range(t + 1)
                  for v in range(bounds(t, u)[0], bounds(t, u)[1] + 1)),
              "unexpected cubic pass", p, s)


def fast_weight(p, e):
    """Factorial unit parts for all words at one modulus, using a prefix table."""
    mod = p ** e
    prefix = [1]
    for i in range(1, mod + 1):
        prefix.append(prefix[-1] * (i if i % p else 1) % mod)

    def stripped(n):
        u, v = 1, 0
        while n:
            q, r = divmod(n, mod)
            u = u * prefix[r] * pow(prefix[mod], q, mod) % mod
            n //= p
            v += n
        return u, v

    def evaluate(n):
        a, b = stripped(2 * n)
        c, d = stripped(n)
        check(b == 2 * d, "unexpected carry", p, e, n)
        return a * pow(2 * c * c, -1, mod) % mod

    return evaluate


def all_precisions():
    """Enumerate all stage choices using exact factorial evaluation for each word."""
    tests = leaf_count = 0
    for p, maximum in [(3, 6), (5, 4), (7, 3), (11, 3)]:
        for e in range(1, maximum + 1):
            mod = p ** e
            weight = fast_weight(p, e)
            u = 2 * weight(p ** e) % mod
            for k in (0, 1, 3):
                x = p ** k
                check(weight(x) == w_local(x, p, e), "factorial cross-check", p, e, k)
                leaves = [(x, k, weight(x))]
                for j in range(1, e):
                    new = []
                    precision = p ** (j + 1)
                    for x, d, wx in leaves:
                        for c in range(p):
                            y, h = x, d
                            for slot in range(p - 1):
                                h += j if slot < c else e
                                y += p ** h
                            wy = weight(y)
                            expected = wx * pow(u, p - 1, precision) * (1 + c * p ** j)
                            check((wy - expected) % precision == 0, "stage", p, e, k, j, c)
                            new.append((y, h, wy))
                    leaves = new
                t = (e - 1) * (p - 1)
                check({w for _, _, w in leaves} == set(range(pow(2, t, p), mod, p)),
                      "precision threshold", p, e, k)
                longer = set()
                for x, d, wx in leaves:
                    wy = weight(x + p ** (d + e))
                    wz = weight(x + p ** (d + e + 2))
                    check(wy == wz == wx * u % mod, "free extension", p, e, k)
                    longer.add(wy)
                check(longer == set(range(pow(2, t + 1, p), mod, p)),
                      "precision free threshold", p, e, k)
                tests += 1
                leaf_count += len(leaves)
    return tests, leaf_count


def truncated_gaps():
    """Check internal gap truncation and the exact square endpoint."""
    count = 0
    for p in (3, 5, 7):
        for e in range(1, 5):
            weight = fast_weight(p, e)
            for t in range(5):
                for gaps in product(range(1, e + 2), repeat=t):
                    capped = tuple(min(g, e) for g in gaps)
                    n = p * sum(p ** i for i in positions(gaps))
                    m = p * sum(p ** i for i in positions(capped))
                    check(weight(n) == weight(m), "internal gap", p, e, gaps)
                    count += 1
            if e > 1:
                check(weight(1 + p ** (e - 1)) != weight(1 + p ** e),
                      "one gap shorter", p, e)
            if e == 2:
                for t in (p - 2, p - 1, p):
                    full, free = set(), set()
                    for gaps in product((1, 2), repeat=t):
                        result = weight(p * sum(p ** i for i in positions(gaps)))
                        full.add(result)
                        if 2 in gaps:
                            free.add(result)
                    check(len(full) == min(t + 1, p) and len(free) == min(t, p),
                          "square endpoint", p, t)
    return count


def main():
    states = Counter({(False, False, 0, 0): 1})
    primes = (5, 7, 11, 13, 17, 19, 23)
    max_t = 2 * max(primes)
    summary = {p: [] for p in (5, 7)}
    for t in range(max_t + 1):
        measured = check_pairs(t, states)
        for p in primes:
            row = check_residues(p, t, measured)
            critical = (3 * p - 1) // 2
            if p in summary and t + 1 in {critical - 1, critical, critical + 1, 2*p - 2}:
                summary[p].append(row)
        states = extend(states)
    masks = 0
    for p in primes[:5]:
        for mask in range(1, 1 << 9, 2):
            check_actual(p, [i for i in range(9) if (mask >> i) & 1])
            masks += 1
    actual_calls = sum(all_lift_witnesses(p) for p in (5, 7))
    controls()
    tests, leaves = all_precisions()
    print(json.dumps({"gap_truncation_tests": truncated_gaps(),
                      "precision_cases": tests, "stage_choice_words": leaves,
                      "max_gaps": max_t, "direct_words": sum(3 ** t for t in range(10)),
                      "prime_weight_tests": len(primes) * (max_t + 1),
                      "short_word_factorial_tests": masks,
                      "boundary_factorial_tests": actual_calls,
                      "boundaries": summary, "controls": "passed"}, indent=2))


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Independent arithmetic checks of Hughes, edition 6, Proposition 45.

Run with Python 3.11+ and the standard library. The full-scale mixed list
is input data, not a computed exhaustion. This module has no role in the
Lean theorem. Optional --primecount PATH checks the population counts via
two algorithms in Kim Walisch's primecount executable.
"""
import argparse
from array import array
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from math import comb, isqrt
import subprocess

if __package__:
    from . import baseline
else:
    import baseline

# The nine entries printed on p. 6 of the Dec 13 preprint, in numerical order.
MIXED = (333, 27173, 30899, 61479, 115625, 708831, 2001341, 2126493, 16024189487)
BOOKER = (16843, 2124679)  # External Theorem 1.1, arXiv:2101.11157
LIMITS = (10**12, 2 * 10**13)
# π(N), prefilter, prime-power C1, total C1, C2, C3
EXPECTED = {
    10**12: (37607912018, 80041, 79724, 79727, 1, 0),
    2 * 10**13: (675895909271, 317622, 317086, 317089, 2, 0),
}


def require(test, detail):
    if not test:
        raise ArithmeticError(detail)


def odd_primes(bound):
    """Eratosthenes on odd integers, position j represents 2j+1."""
    size = (bound + 1) // 2
    flag = bytearray(b"\1") * size
    for p in range(3, isqrt(bound) + 1, 2):
        if flag[p // 2]:
            start = p * p // 2
            flag[start::p] = bytes((size - start + p - 1) // p)
    for j in range(1, size):
        if flag[j]:
            yield 2 * j + 1


def power_rows(bound):
    """All odd prime powers p^e, e >= 2, pass Lucas modulo p.

    For p >= 5 the e=2,3 rows pass C1 by Wolstenholme and Jacobsthal.
    Higher exponents here imply p <= 2114. Direct exact binomials at p
    have nonzero p^3 coefficient, which persists modulo p^4 for all e>=1.
    For p=3 the fixed residue w(3^e) = 10 (mod 243) suffices.
    """
    hist = Counter()
    count = high_bases = 0
    digest = sha256()
    for p in odd_primes(isqrt(bound)):
        if p >= 5 and p**4 <= bound:
            high_bases += 1
            u = comb(2 * p - 1, p - 1) - 1
            require(u % p**3 == 0 and u % p**4 != 0, ("unexpected valuation", p))
        n, e = p * p, 2
        while n <= bound:
            hist[e] += 1
            c1 = (e == 2) or (p >= 5 and e == 3)
            count += int(c1)
            digest.update(f"{p} {e} {n} {int(c1)}\n".encode("ascii"))
            n *= p
            e += 1
    return hist, count, high_bases, digest.hexdigest()


@lru_cache(maxsize=16384)
def digit_coeff(d, p):
    return comb(2 * d, d) % p


def local_prefilter(m, p):
    """Test C(2m,m) = 2 modulo the odd prime p digit by digit."""
    value = 1
    while m:
        m, d = divmod(m, p)
        if 2 * d >= p:
            return False
        if d:
            value = (value * digit_coeff(d, p)) % p
    return value == 2


def small_exhaustion(bound):
    """All odd composites <= bound. No mixed survivor data enter the sieve."""
    size = (bound + 1) // 2
    # Descending overwrites leave the smallest odd prime factor at each
    # composite index. Array lookup also factors each remaining quotient.
    smallest = array("H", [0]) * size
    for p in reversed(list(odd_primes(isqrt(bound)))):
        start = p * p // 2
        smallest[start::p] = array("H", [p]) * ((size - start + p - 1) // p)
    mixed = []
    powers = checked = 0
    for index in range(1, size):
        first = smallest[index]
        if first == 0:
            continue
        checked += 1
        n = 2 * index + 1
        m, p = n, first
        while True:
            while m % p == 0:
                m //= p
            # The removed p-powers shift digits. Earlier prime factors
            # must be restored when checking any subsequent prime.
            if not local_prefilter(m if p == first else n, p):
                break
            if m == 1:
                if p == first:
                    powers += 1
                else:
                    mixed.append(n)
                break
            p = smallest[m // 2] or m
    return checked, powers, tuple(mixed)


def check_population(path, bound, expected):
    for method in ("--gourdon", "--deleglise-rivat"):
        got = subprocess.check_output([path, str(bound), method, "-t1"], text=True)
        require(int(got.strip()) == expected, (method, bound, got, expected))
    print(f"  primecount (two algorithms) pi={expected} odd composites={bound//2-expected}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--primecount", help="optional path to a primecount executable")
    parser.add_argument("--skip-small", action="store_true", help="omit the 10^7 mixed sieve")
    opts = parser.parse_args()
    require(list(odd_primes(17)) == [3, 5, 7, 11, 13, 17], "sieve endpoints")
    for p in odd_primes(31):
        for m in range(1, 250):
            require(local_prefilter(m, p) == (comb(2 * m, m) % p == 2), (m, p))
    records = baseline.mixed_cases()
    require(tuple(records) == MIXED, "mixed candidates differ from p. 6")
    mixed_c1 = tuple(n for n, result in records.items() if result["C1"])
    require(all("C2_failing_modulus_and_residue" in records[n] for n in mixed_c1),
            "missing mixed C2 exclusion")
    if not opts.skip_small:
        limit = 10**7
        checked, pp, actual = small_exhaustion(limit)
        require(checked == limit // 2 - 664579, ("population", checked))
        by_exponent, pp1, _, _ = power_rows(limit)
        require(pp == sum(by_exponent.values()), ("powers", pp))
        require(actual == tuple(n for n in MIXED if n <= limit), ("mixed", actual))
        print(f"Exhaustive odd prefilter to {limit}: {checked} composites, "
              f"{pp} prime powers, mixed={actual}")
        # No literature assumption below this limit. For odd p >= 5
        # a C2 prime power of exponent >= 2 requires w(p) = 1 mod p^4.
        for p in odd_primes(isqrt(limit)):
            if p >= 5:
                require(comb(2*p-1, p-1) % p**4 != 1, ("possible C2", p))
        total1 = pp1 + sum(records[n]["C1"] for n in actual)
        require(total1 == 492, ("C1 small", total1))
        print(f"  small composite C1={total1}, C2=0, C3=0")
        if opts.primecount:
            check_population(opts.primecount, limit, 664579)
    print("At higher limits the nine reported mixed rows are INPUT, not a completeness proof.")
    print("C2/C3 for prime powers use Booker et al. and the two checked fifth-power residues.")
    residues = baseline.prime_residues()
    require(tuple(residues) == BOOKER and all(0 < residues[p]["digit"] < p for p in BOOKER),
            "special residues")
    for bound in LIMITS:
        hist, pp1, high_bases, digest = power_rows(bound)
        # Hughes Corollary 2 applies since sqrt(bound) < 10^11. The two
        # fifth-power residues are independently tested in the baseline.
        require(isqrt(bound) < 10**11, "Booker threshold exceeded")
        pp2 = tuple(p**2 for p in BOOKER if p**2 <= bound)
        pre = sum(hist.values()) + sum(n <= bound for n in MIXED)
        c1 = pp1 + sum(n <= bound for n in mixed_c1)
        got = (pre, pp1, c1, len(pp2), 0)
        require(got == EXPECTED[bound][1:], (bound, got))
        print(f"N={bound} odd prime powers={sum(hist.values())} C1 powers={pp1} "
              f"bases with p>=5 and p^4<=N tested={high_bases}")
        print(f"  powers by exponent={dict(sorted(hist.items()))}")
        print(f"  power row SHA256={digest}")
        print(f"  reconstructed prefilter={pre} C1={c1} C2={pp2} C3=none")
        if opts.primecount:
            check_population(opts.primecount, bound, EXPECTED[bound][0])


if __name__ == "__main__":
    main()


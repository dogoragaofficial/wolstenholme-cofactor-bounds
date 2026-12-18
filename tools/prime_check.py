#!/usr/bin/env python3
"""Check or reproduce the Wolstenholme-prime scan up to floor(sqrt(2*10^13)).
With no arguments reads the compact table. --replay EXE recomputes all entries.
All arithmetic checks remain on in Python's optimized mode.
"""
import argparse, gzip, hashlib, subprocess
from pathlib import Path
from math import comb, isqrt

root = Path(__file__).resolve().parents[1]
bound = isqrt(2 * 10**13)
archive = root / 'evidence' / 'primes.csv.gz'

def check(b, msg):
    if not b:
        raise ValueError(msg)

def check_rows(raw):
    s = bytearray(b'\1') * (bound+1)
    for i in range(2, isqrt(bound)+1):
        if s[i]:
            s[i*i::i] = bytes((bound - i*i)//i+1)
    rows = iter(raw.splitlines())
    zeros = []
    count = small = samples = terms = 0
    for p in range(5, bound+1, 2):
        if not s[p]:
            continue
        if p <= 7:
            check(comb(2*p-1, p-1) % (p**4) != 1, p)
            continue
        a, t = map(int, next(rows).split(b','))
        check(a == p and 0 <= t < p, ('order or range',p))
        terms += p//4-p//6
        if not t:
            zeros.append(p)
        if p <= 2114:
            d, r = divmod(comb(2*p-1,p-1)-1,p**3)
            check(r == 0 and (63*d + 2*t) % p == 0, ('binomial',p))
            small += 1
        if count % 8192 == 0 or t == 0:
            v = sum(pow(i, -3, p) for i in range(p//6+1,p//4+1)) % p
            check(v == t, ('inverse cubes',p))
            samples += 1
        count += 1
    check(next(rows,None) is None and count == 314109, 'incomplete or excess records')
    check(zeros == [16843,2124679], ('unexpected list',zeros))
    print('Exact prime cutoff',bound,'primes from 5',count+2,'interval rows',count,'summands',terms)
    print('Direct small comparisons',small,'plus 5 and 7. Independent inverse-cube sums',samples)
    print('Wolstenholme primes in range',zeros,'squares',[p*p for p in zeros])
    print('SHA256 (canonical CSV)',hashlib.sha256(raw).hexdigest())

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--replay',type=Path,metavar='EXE')
    mode.add_argument('--pack',type=Path,metavar='CSV')
    args = parser.parse_args()
    if args.pack:
        raw = args.pack.read_bytes().replace(b'\r\n',b'\n')
        check_rows(raw)
        with archive.open('xb') as f:
            f.write(gzip.compress(raw,compresslevel=7,mtime=0))
        return
    raw = gzip.decompress(archive.read_bytes())
    if args.replay:
        second = subprocess.check_output([args.replay.resolve()]).replace(b'\r\n',b'\n')
        check(second == raw,'independent rerun differs')
        print('Recomputed all archived entries.')
    else:
        print('Reading saved data. Use --replay EXE for a full recomputation.')
    check_rows(raw)
if __name__ == '__main__':
    main()

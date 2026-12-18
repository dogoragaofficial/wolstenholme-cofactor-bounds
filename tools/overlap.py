#!/usr/bin/env python3
"""Independent overlap check on all small-prime witnesses, using just integers."""
import csv
from math import comb, isqrt
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]

def require(value, detail):
    if not value:
        raise ValueError(detail)

def primes(m):
    return [q for q in range(2, m+1) if all(q % i for i in range(2, isqrt(q)+1))]

def strip(n, q):
    while n % q == 0:
        n //= q
    return n

def classify(m, p, k):
    n = m*p**k
    if m % 2 == 0:
        return "even", ()
    factors = [q for q in primes(m) if m % q == 0]
    for q in factors:
        b = strip(n, q)
        if 2 <= b <= 140:
            require(n != 27173, ("original exception", m,p,k))
            return "overlap", (q,b)
    for q in factors:
        x = n
        i = 0
        while x > 0:
            x,digit = divmod(x,q)
            if 2*digit >= q:
                return "carry", (q,i,digit)
            i += 1
    raise ValueError(("unclassified",m,p,k))

def main():
    triples = []
    for m in range(141,251):
        D = comb(2*m,m)//2-1
        for p in primes(m-1):
            if p==2 or m % p==0:
                continue
            require(D % (p**(2 if p==3 else 3)) != 0, ("precision",m,p))
            for k in (1,2):
                if D % (p**k)==0:
                    triples.append((m,p,k))
    with (ROOT/'data/small.csv').open(encoding="utf-8") as file:
        supplied = [(int(r["m"]),int(r["p"]),int(r["k"])) for r in csv.DictReader(file)]
    require(triples == supplied, "small-prime witness list differs")
    rows = [(m,p,k,*classify(m,p,k)) for m,p,k in triples]
    for limit,expected in [(200,(20,15,5)),(226,(24,15,9)),(250,(27,17,10))]:
        odd = [tag for m,p,k,tag,_ in rows if m<=limit and m%2 and p>=5 and k==1]
        counts = len(odd), odd.count("overlap"), odd.count("carry")
        require(counts == expected, (limit,counts))
        print(limit, "odd m, p>=5, k=1: candidates / overlap / carry", *counts)
    totals = [sum(row[3]==tag for row in rows) for tag in ("even","overlap","carry")]
    require(totals == [18,19,10] and len(rows)==47, totals)
    print("All 47 triples: parity / another cofactor / carry", *totals)
    print("Witnesses: overlap (prime, reduced cofactor), carry (prime, position, digit)")
    for m,p,k,tag,w in rows:
        print(m,p,k,tag,*w)

if __name__=="__main__":
    main()

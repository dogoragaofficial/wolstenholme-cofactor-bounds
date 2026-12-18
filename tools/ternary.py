"""Exploratory ternary-gap computations. Reproduce the table in docs/structural.md."""
if not __debug__: raise RuntimeError("Run without -O so assertions are active.")
from functools import lru_cache
from itertools import product
from math import isqrt

@lru_cache(None)
def tables(e):
    m, w = 3**e, 3**((e+1)//2)
    u, s = [1], [0]
    for i in range(1, w+1):
        u.append(u[-1] * (i if i%3 else 1) % m)
        s.append((s[-1] + (pow(i, -1, w) if i%3 else 0)) % w)
    assert s[-1] == 0
    return m, w, u, s

def local(n, e):
    m, w, u, s = tables(e)
    def unit(a):
        z = 1
        while a:
            q, b = divmod(a, w)
            z = z * pow(u[w], q, m) * u[b] * (1 + q*w*s[b]) % m
            a //= 3
        return z
    return unit(2*n) * pow(2 * unit(n)**2, -1, m) % m

def word(ds):
    a = 1
    for d in ds:
        a = a * 3**d + 1
    return a

def witness(m):
    if m == 174528977452402942771233463:
        return 13559526637
    for q in range(3, isqrt(m)+1, 2):
        if m % q == 0:
            return q
    return m

def lucas(n, q):
    digits = []
    while n:
        n, b = divmod(n, q)
        if 2*b >= q:
            return 0
        digits.append(b)
    z = 1
    for b in digits:
        num = den = 1
        for i in range(1, b+1):
            num = num * (b+i) % q
            den = den * i % q
        z = z * num * pow(den, -1, q) % q
    return z

def control():
    from math import comb
    total=0
    for n in range(1,2501):
        a=n
        while a and a%3<2:
            a//=3
        if a: continue
        z=comb(2*n-1,n-1)
        for e in range(1,22):
            assert local(n,e)==z%3**e
            total+=1
    assert total==3675
    print('Exact binomial comparisons',total)
control()

for length, start, stop in [(5, 5, 7), (7, 9, 14), (9, 19, 21)]:
    keep = {(1,)*(length-1)}
    counts = [1]
    for e in range(2, stop+1):
        new = set()
        for row in keep:
            opts = [(d, e) if d == e-1 else (d,) for d in row]
            for ds in product(*opts):
                if local(3**max(1, e//3) * word(ds), e) == 1:
                    new.add(ds)
        keep = new
        counts.append(len(keep))
        if e == start:
            assert all(max(ds) < e for ds in keep)
            seeds = [word(ds) for ds in keep]
    assert not keep
    checks = 0
    for m in seeds:
        q = witness(m)
        assert q >= 3 and m % q == 0
        assert all(q % i for i in range(2, isqrt(q)+1))
        for r in [1, 2, 3]:
            for k in range(1, stop):
                if start <= k*r < stop and local(m * 3**k, k*r) == 1:
                    assert lucas(m * 3**k, q) != 2
                    checks += 1
    print(length, counts, checks)

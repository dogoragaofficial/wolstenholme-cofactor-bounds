from ast import literal_eval
from math import comb, gcd, isqrt, prod
from pathlib import Path
import re
if not __debug__: raise RuntimeError('Run without -O so assertions are active.')
def w(n):
    return comb(2*n, n)//2
def prime(n):
    return n >= 2 and all(n%d for d in range(2, isqrt(n)+1))
def lucas(n, q):
    a,b,u = 2*n-1,n-1,1
    while a or b:
        u = u * comb(a%q,b%q) % q
        a,b = a//q,b//q
    return u
root = Path(__file__).resolve().parents[1]
src = (root/'Extension/Small141.lean').read_text(encoding='utf8')
def table(label):
    return literal_eval(re.search(r'def '+label+r' : [^\n]+:=\s*(\[.*?\])\n\n',src,re.S)[1])
F = table('factors')
certified = set()
for n,a,fs in table('certs'):
    assert all(1 < q < n and e > 0 and (q in certified or (q < 10**6 and prime(q))) for q,e in fs)
    assert prod(q**e for q,e in fs) == n-1 and pow(a,n-1,n) == 1
    assert all(gcd(pow(a,(n-1)//q,n)-1,n) == 1 for q,e in fs)
    certified.add(n)
v = comb(281,140)-1
assert v == w(141)-1 == prod(q**e for q,e in F)
for p,e in F:
    assert p in certified or (p < 10**6 and prime(p))
    assert e == 1 and v%(p*p) != 0 and lucas(141*p,3) == lucas(141*p,47) == 0
    assert 141*p%9 == 6 or (p == 641 and 141*p%81 == 66)
assert [len(certified),len(F)] == [11,6]
print('cofactor 141', v, len(certified), len(F))
P = [p for p in range(2,1094) if prime(p)]
assert sum(5<=p<141 and 141%p!=0 for p in P) == 31
for stop in (220,250):
    pairs = [0,0]
    surviving = [[],[]]
    for m in range(141,stop+1):
        d = w(m)-1
        for p in P[1:]:
            if p>=m: break
            if m%p==0: continue
            pairs[int(p==3)] += 1
            assert d%p**(2 if p==3 else 3)
            for k in (1,2):
                if d%p**k: break
                n = m*p**k
                assert w(n)%n != 1
                assert any(m%q==0 and lucas(n,q)!=1 for q in P if q<=m)
                surviving[int(p==3)].append((m,p,k))
    assert pairs == ([3026,53] if stop==220 else [4454,73])
    assert len(surviving[0]) == (36 if stop==220 else 46)
    assert [x for x in surviving[0] if x[2]==2] == [(169,7,2)]
    assert surviving[1] == ([] if stop==220 else [(247,3,1)])
    print(stop, pairs, len(surviving[0]), [x for x in surviving[0] if x[2]==2],surviving[1])
print('small-prime exceptions',w(169)%343,w(1183)%1183,w(8281)%8281,w(247)%9,w(741)%741)
out = []
for m in range(141,1094):
    d = w(m)-1
    for p in P[1:]:
        if p>=m: break
        if m%p==0 or d%p: continue
        if d%p**(2 if p==3 else 3)==0: out.append(('precision',m,p))
        for k in (1,2):
            if d%p**k: break
            if all(lucas(m*p**k,q)==1 for q in P if q<=m and m%q==0):
                out.append(('Lucas',m,p,k))
assert out == [('precision',701,7),('precision',737,7),('Lucas',937,29,1),('precision',1093,3)]
print(out)
for m,p in [(701,7),(737,7),(1093,3)]:
    B = p**4
    q = 11 if m==737 else m
    residues = [lucas(m*p**k,q) for k in range(1,4)]
    assert 1 not in residues and w(m*p)%B != 1
    print(m,p,w(m)%B,w(m*p)%B,q,residues)
for m,p in [(937,29),(2543,787),(69239,231433)]:
    assert prime(m) and prime(p) and m!=p
    assert lucas(m*p,m)==lucas(m*p,p)==1
    print(m,p,m*p,'passes C1')

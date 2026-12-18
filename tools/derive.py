#!/usr/bin/env python3
"""Regenerate the two checked extension tables from untrusted arithmetic hints.
No factor search is run. Existing tables are compared unless --write is used.
"""
from pathlib import Path
from collections import Counter
import json, math, argparse
from certificates import verify, check, prime

ROOT = Path(__file__).resolve().parents[1]
def read(name):
    data = json.loads((ROOT/'discovery'/(name+'.json')).read_bytes())
    return {int(k):v for k,v in data.items()}

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    write = parser.parse_args().write
    factors, chains = read('factors'), read('pminus1')
    rest, pending = read('residuals'), read('pminus1_residuals')
    check(sorted(factors)==list(range(141,250,2)), 'cofactor hints')
    for p,qs in chains.items():
        check(p>2 and all(type(q) is int and 2<=q<p for q in qs), 'order')
        check(math.prod(qs)*pending.get(p,1)==p-1, 'predecessor product')
    for m,fs in factors.items():
        check(math.prod(fs)*rest.get(m,1)==math.comb(2*m,m)//2-1,'binomial product')
    for r in list(rest.values())+list(pending.values()):
        check(r>2 and pow(2,r-1,r)!=1, 'unresolved residual not certified composite at base 2')
    witnesses = {}
    def solve(p):
        if p<2**20:
            check(prime(p), 'composite leaf')
            return True
        if p in witnesses:
            return True
        powers = Counter(chains.get(p,[]))
        F, qs = 1, []
        for q in sorted(powers,key=lambda q:q**powers[q],reverse=True):
            if not solve(q):
                continue
            qs.append([q,powers[q]])
            F *= q**powers[q]
            if (F+1)**2>p:
                break
        else:
            return False
        for a in range(2,500):
            if pow(a,p-1,p)==1 and all(math.gcd(pow(a,(p-1)//q,p)-1,p)==1 for q,_ in qs):
                witnesses[p]=[a,qs]
                return True
        raise ValueError(f'no common base for {p}')
    for name,lo,hi in [('core',141,210),('extra',211,250)]:
        rows, used, gaps = [], set(), []
        def include(p):
            if p<2**20 or p in used:
                return
            used.add(p)
            for q,_ in witnesses[p][1]:
                include(q)
        for m in range(lo,hi+1,2):
            if m in rest or not all(solve(p) for p in factors[m]):
                gaps.append(m)
                continue
            for p in factors[m]:
                include(p)
            rows.append([m,[list(z) for z in sorted(Counter(factors[m]).items())]])
        data={'rows':rows,'certs':[[p,*witnesses[p]] for p in sorted(used)]}
        verify(data,lo,hi,gaps)
        target=ROOT/'data'/(name+'.json')
        text=json.dumps(data,indent=1)+'\n'
        if write:
            target.write_text(text,encoding='utf8',newline='\n')
        check(target.read_text(encoding='utf8')==text, 'data differ at '+name)
        print(name,len(rows),'odd rows,',len(used),'certificates, gaps',gaps)
if __name__=='__main__':
    main()

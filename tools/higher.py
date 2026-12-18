#!/usr/bin/env python3
"""Exploratory support of fixed-weight words above cubic precision (not Lean).
Evaluate reachable residues by retaining only the top E-1 old digit positions.
The factorial evaluator is also used on whole words as a separate comparator.
"""
from math import comb
from functools import lru_cache
from collections import defaultdict
from itertools import product
from spectrum import fast_weight,check

def experiment(p,E,shifts):
    M=p**E
    target=M//p
    weight=fast_weight(p,E)
    cap=E-1
    mask=(1<<cap)-1

    @lru_cache(None)
    def step(height,bits,g):
        a=min(height+g,cap)
        b=sum(p**(a-g-i) for i in range(a-g+1) if bits>>i & 1)
        ratio=(2*weight(p**a) if b==0 else weight(p**a+b)*pow(weight(b),-1,M))%M
        return (a,((bits<<g)|1)&mask,ratio)

    def verify(k,t,actual):
        expected=defaultdict(set)
        for gaps in product(range(1,E+1),repeat=t):
            x,d,h=p**k,k,1
            for g in gaps:
                d+=g
                x+=p**d
                h=(h<<g)|1
            expected[min(cap,d),h&mask,E in gaps].add(weight(x))
        check(expected==actual,'factorial cross-check',p,E,k,t)

    for k in shifts:
        states={(min(k,cap),1,False):{weight(p**k)}}
        coverage=unbounded=None
        seen=[]
        for t in range(3*(p-1)//2+(E-3)*(p-1)+2):
            if t<=4 or (p==3 and E==6 and k in (0,1) and t==5):
                verify(k,t,states)
            possible,free=set(),set()
            for (_,_,isfree),values in states.items():
                possible.update(values)
                if isfree:
                    free.update(values)
            check(all(v%p==pow(2,t,p) for v in possible),'base',p,E,k,t)
            seen.append((len(possible),len(free)))
            if coverage is None and len(possible)==target:
                coverage=t+1
            if len(free)==target:
                unbounded=t+1
                break
            nxt=defaultdict(set)
            for (height,bits,f),values in states.items():
                for g in range(1,E+1):
                    a,bits2,v=step(height,bits,g)
                    nxt[a,bits2,f or g==E].update(x*v%M for x in values)
            states=nxt
        check(coverage is not None and unbounded is not None,'bound failed',p,E,k)
        check(unbounded in (coverage,coverage+1),'free gap',p,E,k)
        if E==3:
            check((coverage,unbounded)==((3*p-1)//2,(3*p+1)//2),'cubic thresholds',p,k)
        print(','.join(map(str,(p,E,k,target,coverage,unbounded,
              1+3*(p-1)//2+(E-3)*(p-1),*seen[coverage-2],*seen[coverage-1]))),flush=True)

if __name__=='__main__':
    print('p,E,k,lifts,first_full,first_free,proved_sufficient,prior_count,prior_free,at_full,free_at_full')
    check([comb(2*n-1,n-1)%243 for n in (247,973,741,2919)]==[52,52,115,34], "shift collision")
    for p,top in [(3,7),(5,5),(7,5),(11,4),(13,4),(17,4),(19,4)]:
        for E in range(3,top+1):
            experiment(p,E,sorted(set([0,1,E-1])))

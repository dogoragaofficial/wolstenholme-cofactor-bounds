"""Independent factorial tests of the ternary correction and the shorter digit budget.
All decisions use integers. The all-prime proofs are in Extension, not this script.
"""
from collections import Counter
from itertools import product
from math import comb
from spectrum import check, fast_weight, residue, positions, statistics, bounds, realize

def ternary():
    w=fast_weight(3,3)
    count=0
    for t in range(7):
        for k in (0,1,2,7):
            ordinary=Counter()
            infinite=set()
            for ds in product((1,2,3),repeat=t):
                pos=positions(ds)
                a,b=statistics(pos)
                m=sum(3**i for i in pos)
                v=w(m*3**k)
                check((v-residue(3,t,a,b)-2**t*9*(t+int(k>0)))%27==0,'translation',t,k,ds)
                count+=1
                ordinary[v]+=1
                if 3 in ds:
                    infinite.add(v)
            check((len(ordinary)==9)==(t>=3),'coverage',t,k)
            check((len(infinite)==9)==(t>=4),'unbounded',t,k)
            if t==3:
                finite={a:n for a,n in ordinary.items() if a not in infinite}
                check(sorted(finite)==([20,23] if k==0 else [11,14]) and sorted(finite.values())==[2,3],'finite classes')
    print('Ternary formulas and both thresholds verified on',count,'shifted words.')

def seeded():
    """Enumerate all stage choices using the actual residues, not the digit expansion."""
    count=cases=0
    for p,max_e in [(3,7),(5,5),(7,4),(11,3)]:
        b=3*(p-1)//2
        for e in range(3,max_e+1):
            w=fast_weight(p,e)
            for k in (0,1,4):
                seed={}
                for a in range(p):
                    lo,hi=bounds(b,a)
                    for h in range(lo,hi+1):
                        gaps=realize(b,a,h)
                        pos=positions(gaps)
                        x=sum(p**(k+u) for u in pos)
                        seed[w(x)%p**3]=(x,k+pos[-1])
                check(len(seed)==p*p,'starting coverage',p,k,e)
                leaves=list(seed.values())
                for j in range(3,e):
                    new=[]
                    for x,d in leaves:
                        for c in range(p):
                            y,top=x,d
                            for slot in range(p-1):
                                top+=j if slot<c else e
                                y+=p**top
                            new.append((y,top))
                    leaves=new
                t=b+(e-3)*(p-1)
                values={w(x) for x,d in leaves}
                check(values==set(range(pow(2,t,p),p**e,p)),'shorter construction',p,e,k)
                extra=set()
                for x,d in leaves:
                    y=w(x+p**(d+e))
                    check(y==w(x+p**(d+e+5)), 'free high gap',p,e,k)
                    extra.add(y)
                check(extra==set(range(pow(2,t+1,p),p**e,p)),'unbounded construction',p,e,k)
                count+=len(leaves)
                cases+=1
    print('Improved digit budget verified on',count,'terminal words in',cases,'parameter sets.')

def shifts():
    for p,e in [(3,3),(5,4)]:
        m=1+p**(e+1)
        mod=p**e
        val=comb(2*m,m)%mod
        check(val==2*comb(2*p**e,p**e)%mod and val!=4,'block shift')
        check(len({pow(2,j,p*p) for j in range(p*(p-1))})==p*(p-1),'order')
        print('Two blocks at',m,'give',val,'modulo',mod,'versus 4 without the shift.')

if __name__=='__main__':
    ternary()
    seeded()
    shifts()

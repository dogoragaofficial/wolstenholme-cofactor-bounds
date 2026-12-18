"""One-command portable integer replay. No network, external libraries or Lean needed."""
from pathlib import Path
import argparse, csv, json, os, sys, subprocess
from math import comb, prod
ROOT=Path(__file__).resolve().parents[1]
def check(cond,label):
    if not cond: raise ValueError(label)
def extras():
    from certificates import verify, lucas, prime, check_small
    import baseline
    stats={}
    for name in ('core','extra'):
        data=json.loads((ROOT/'data'/(name+'.json')).read_bytes())
        for m,fs in data['rows']:
            v=1
            for j in range(1,m+1):
                v,r=divmod(v*(4*j-2),j)
                check(r==0,'nonintegral binomial recurrence')
            check(v//2-1==prod(p**e for p,e in fs),'second cofactor identity')
    with (ROOT/'data/small.csv').open() as f:
        small=list(csv.DictReader(f))
    for row in small:
        m,p,k,r,y=(int(row[key]) for key in ('m','p','k','r','residue'))
        n=m*p**k
        check(comb(2*n-1,n-1)%r==y!=1,'direct small check')
    with (ROOT/'data/large.csv').open() as f:
        large=list(csv.DictReader(f))
    for row in large:
        m,p,r,y=(int(row[key]) for key in ('m','p','r','residue'))
        check(baseline.w_local(m*p,r,1)==y!=1,'factorial witness')
    fs=dict(json.loads((ROOT/'data/core.json').read_bytes())['rows'])[141]
    check(len(fs)==6 and all(e==1 and p>282 for p,e in fs),'row 141')
    for p,e in fs:
        check(lucas(141*p,3)==0 and lucas(141*p,47)==0,'141 dual carry')
        check(141*p%(81 if p==641 else 9)==(66 if p==641 else 6),'141 digit')
    check(baseline.w_local(708831,3,2)==7 and baseline.w_local(708831,2917,1)==1,'243 exception')
    check(baseline.w_local(708831,3,5)==34,'243 exact remainder')
    for m,p in [(701,7),(737,7),(1093,3)]:
        check((comb(2*m,m)//2-1)%p**(2 if p==3 else 3)==0,'insufficient cutoff')
        check(comb(2*m*p,m*p)//2%p**4!=1,'fourth digit')
        for k in range(1,4):
            q=11 if m==737 else m
            check(prime(q) and m%q==0 and lucas(m*p**k,q)!=1,'early exponent')
    return f"Other checks passed. Direct small witnesses {len(small)}, factorial large witnesses {len(large)}, six dual carries at 141, 243 exception, three precision failures.\n"
def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--save',action='store_true',help='write new verification transcripts')
    parser.add_argument('--compare',action='store_true',help='require exact match to the archived transcripts')
    opt=parser.parse_args()
    if opt.save and opt.compare:parser.error('choose at most one mode')
    def record(name,s):
        f=ROOT/'evidence'/name
        if opt.save:f.write_text(s,encoding='utf8',newline='\n')
        if opt.compare:check(f.read_text(encoding='utf8')==s,'transcript mismatch '+name)
        print('PASS', name,flush=True)
    for name,ext in [('certificates','txt'),('baseline','json'),('spectrum','json'),('survivors','txt')]:
        result=subprocess.run([sys.executable,'-X','utf8','-B','-O',str(ROOT/'tools'/(name+'.py'))],
                check=True,capture_output=True,encoding='utf8',cwd=ROOT)
        if ext=='json':json.loads(result.stdout)
        record(name+'.'+ext,result.stdout)
    record('boundary.txt',extras())
if __name__=='__main__':main()

#!/usr/bin/env python3
"""Compare a new mixed_sweep summary with the paper. Run the separate audit first."""
import argparse, json, gzip
from pathlib import Path
import baseline
from survivors import power_rows, require, MIXED, EXPECTED

ROOT=Path(__file__).resolve().parents[1]
def compare(summary):
    bound=summary['N']
    require(summary['complete'] is True and bound in (10**9,2*10**13),'unknown cutoff')
    mixed=summary['mixed']
    require(mixed==[v for v in MIXED if v<=bound],('different mixed list',mixed))
    require(summary['lower_mixed']==[v for v in mixed if v<=min(bound,10**12)],'lower list')
    print('Exact mixed survivors at',bound,mixed)
    if bound==10**9:
        return
    with gzip.open(ROOT/'evidence/primes.csv.gz','rt',encoding='ascii') as f:
        hits=[int(line.split(',')[0]) for line in f if int(line.split(',')[1])==0]
    digits=baseline.prime_residues()
    require(hits==list(digits) and all(0<digits[p]['digit']<p for p in hits),'fourth powers')
    # The lists were compared first. Now classify every value by local unit factorials.
    records=baseline.mixed_cases()
    for N in (10**12,bound):
        group=[v for v in mixed if v<=N]
        accepted=[n for n in group if records[n]['C1']]
        require(all('C2_failing_modulus_and_residue' in records[n] for n in accepted),'mixed lift')
        hist,count,_,_=power_rows(N)
        squares=[p*p for p in hits if p*p<=N]
        actual=(sum(hist.values())+len(group),count,count+len(accepted),len(squares),0)
        require(actual==EXPECTED[N][1:],('unexpected counts',N,actual))
        print('N',N,'prefilter',actual[0],'C1',actual[2],'mixed C1',accepted,'C2',squares,'C3 none')

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('summary',type=Path,help='summary.json or an audited .json.gz transcript')
    args=parser.parse_args()
    if args.summary.suffix=='.gz':
        compare(json.loads(gzip.decompress(args.summary.read_bytes()))['summary'])
    else:
        compare(json.loads(args.summary.read_bytes()))

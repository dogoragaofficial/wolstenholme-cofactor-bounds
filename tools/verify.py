#!/usr/bin/env python3
"""Replay this edition's integer checks, validate its transcripts and optionally rebuild Lean."""
from pathlib import Path
import argparse, sys, subprocess, gzip, json, tempfile
ROOT=Path(__file__).resolve().parents[1]
def check(cond,label):
    if not cond: raise ValueError(label)
def script(name,*args,capture=False):
    print('Running',name,*args,flush=True)
    return subprocess.run([sys.executable,'-X','utf8','-B',str(ROOT/'tools'/(name+'.py')),*args],
                          check=True,cwd=ROOT,stdout=subprocess.PIPE if capture else None,
                          text=True,encoding='utf8').stdout
def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean',action='store_true',help='fresh build of all local Lean modules')
    parser.add_argument('--upstream',type=Path,help='also check original Git blobs in this clone')
    args=parser.parse_args()
    script('manifest')
    script('check_sources')
    script('derive')
    if args.upstream:
        script('hughes',str(args.upstream.resolve()))
    script('arithmetic','--compare')
    for tool in ('row141','lifts','ternary'):
        out=script(tool,capture=True)
        check(out==(ROOT/'evidence'/(tool+'.txt')).read_text(encoding='utf8'),'replay '+tool)
        print(out,end='')
    out=script('higher',capture=True)
    check(out==(ROOT/'evidence/higher.csv').read_text(encoding='utf8'),'higher precision support')
    print('PASS  Higher-precision table,',len(out.splitlines())-1,'parameter sets.')
    out=script('prime_check',capture=True)
    check(out==(ROOT/'evidence/primes.txt').read_text(encoding='utf8'),'prime report')
    print(out,end='')
    from survivors import MIXED, BOOKER
    with gzip.open(ROOT/'evidence/primes.csv.gz','rt',encoding='ascii') as f:
        hits=tuple(int(x.split(',')[0]) for x in f if int(x.split(',')[1])==0)
    check(hits==BOOKER,'prime list')
    for name,limit in [('pilot-1e9',10**9),('mixed-transcript',2*10**13)]:
        path=ROOT/'evidence'/(name+'.json.gz')
        out=script('mixed_archive',str(path),capture=True)
        report=json.loads(gzip.decompress(path.read_bytes()))['summary']
        check(report['complete'] and report['N']==limit,'archive scope')
        check(report['mixed']==[n for n in MIXED if n<=limit],'mixed list')
        check(report['lower_mixed']==[n for n in MIXED if n<=min(limit,10**12)],'lower list')
        print(out.splitlines()[0])
        comparison=script("compare_mixed",str(path),capture=True)
        print(comparison,end='')
        if name=='mixed-transcript':
            census=(ROOT/'evidence/census.txt').read_text(encoding='utf8')
            check(census.partition('\n\n')[2]==out+'\n'+comparison,'archived census report')
    builds=(ROOT/'evidence/build.txt').read_text(encoding='utf8').splitlines()
    source_lines=[x for x in builds if x.startswith('Local source SHA-256 ')]
    checked_modules=[x.split()[1] for x in builds if x.startswith('OK  ')]
    observed=[]
    expected=[]
    for mode,name in [([], 'axioms.txt'),(['--collision'], 'collision-axioms.txt')]:
        build=script('lean_replay',*mode,'--plan',capture=True).splitlines()
        observed.append(build[0])
        expected.extend(build[1:-1])
        saved=ROOT/'evidence'/name
        out=script('lean_replay',*mode,'--check-report',str(saved),capture=True)
        print(out.splitlines()[-1], '(saved report)')
        if args.lean:
            with tempfile.TemporaryDirectory() as d:
                new=Path(d)/'audit.txt'
                script('lean_replay',*mode,'--save',str(new))
                check(new.read_text(encoding='utf8')==saved.read_text(encoding='utf8'),'fresh audit differs')
                print('Fresh build matches',name)
    check(source_lines==observed,'recorded build inputs differ from local sources')
    check(expected==checked_modules and len(set(expected))==54,'incomplete build record')
    from check_sources import scan
    check(set(scan())==set(expected),'local Lean sources missing from replay')
    print('PASS  Source digests and both build orders match the 54 distinct modules.')
    if not args.lean:
        print('Lean was not run. Use --lean to rebuild from source.')
    print('PASS  All requested checks matched. The C++ search programs are rerun separately.')
if __name__=='__main__':main()

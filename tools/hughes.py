"""Verify the exact provenance of the imported proofs in a pinned source checkout."""
from pathlib import Path
import argparse, subprocess, hashlib
PIN='c12885bb3a15a79cc8cd978071dbd9ab3bdbd083'
ROOT=Path(__file__).resolve().parents[1]
LIB='WolstenholmeConversePrimePowers'
def extract(s):
    pre=s[:s.index('/-!')].replace('public import '+LIB+'.PrimeCertLarge\n','')
    return (pre+'/- Modified for this study. Extracted only the cofactor proofs from External.lean,\n'
            'omitting the separate conditional prime-power corollary and its imports. -/\n'
            '@[expose] public section\nnamespace '+LIB+'\n\n'+
            s[s.index('theorem passesC_mono'):s.index('/-! ### Corollary 2 -/')]+
            s[s.index('/-! ### Target T2 -/'):])
def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source',type=Path)
    parser.add_argument('--write',action='store_true')
    a=parser.parse_args()
    def read(rel):
        raw=subprocess.check_output(['git','-C',str(a.source),'show',PIN+':'+rel])
        return raw.decode('utf-8').replace('\r\n','\n')
    files=list((ROOT/LIB).glob('*.lean'))+[ROOT/'lean-toolchain',ROOT/'lake-manifest.json']
    for path in sorted(files):
        rel=path.relative_to(ROOT).as_posix()
        if path.read_text(encoding='utf8')!=read(rel): raise ValueError('upstream mismatch '+rel)
    h=extract(read(LIB+'/External.lean'))
    dest=ROOT/'Extension/Hughes.lean'
    if a.write: dest.write_text(h, encoding='utf8',newline='\n')
    if dest.read_text(encoding='utf8')!=h: raise ValueError('extraction mismatch')
    print(f'{len(files)} unchanged files and one checked extraction from {PIN}')
if __name__=='__main__': main()

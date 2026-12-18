#!/usr/bin/env python3
"""Check or refresh SHA256SUMS at the repository root. No self-authentication."""
from pathlib import Path
import argparse, hashlib
root=Path(__file__).resolve().parents[1]
manifest=root/'SHA256SUMS'

def files():
    for path in sorted(root.rglob('*')):
        r=path.relative_to(root)
        if r.parts[0] in {'.git','.lake','scratch','run'} or '__pycache__' in r.parts:
            continue
        if path.is_symlink(): raise ValueError(f'linked entry {r}')
        if path.is_file() and path!=manifest:
            if r.suffix in {'.pyc','.exe','.obj','.olean','.ilean'} or r.as_posix() in {
                'new-audit.txt','prime_scan','mixed','test_mixed_arithmetic'}:
                continue
            yield r.as_posix(),hashlib.sha256(path.read_bytes()).hexdigest()
def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true',help='create a new manifest for a new edition')
    args=parser.parse_args()
    pairs=sorted(files())
    data=''.join(digest+'  '+name+'\n' for name,digest in pairs)
    if args.write:
        manifest.write_text(data,encoding='utf8',newline='\n')
    old=manifest.read_text(encoding='utf8')
    if old!=data:
        for diff in sorted(set(old.splitlines())^set(data.splitlines()))[:20]:
            print(diff)
        raise ValueError('manifest mismatch')
    print('PASS',len(pairs),'file hashes and file list')
if __name__=='__main__':main()

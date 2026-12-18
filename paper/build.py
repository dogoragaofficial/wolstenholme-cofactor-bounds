"""Typeset the self-contained manuscript. Optional dependency: typst 0.15.2."""
from pathlib import Path
import json,csv,typst
HERE=Path(__file__).resolve().parent
DATA=HERE.parent/'data'
def load(key):
    return json.loads((DATA/(key+'.json')).read_bytes())
rows=load('core')['rows']+load('extra')['rows']
gaps=sorted(set(range(141,251,2))-set(m for m,_ in rows))
maxm=min(gaps+[251])-1
with (DATA/'large.csv').open() as f: candidates=list(csv.DictReader(f))
with (DATA/'small.csv').open() as f: small=list(csv.DictReader(f))
def summary(upper):
    a=[t for t in candidates if int(t['m'])<=upper]
    b=[t for t in small if int(t['m'])<=upper]
    return [str(upper), str(sum(m<=upper for m,_ in rows)), str(len(a)),
            str(sum(t['residue']=='0' for t in a)),str(sum(t['k']=='1' for t in b)),
            str(sum(t['k']=='2' for t in b))]
params={'limit':str(maxm),'gaps':', '.join(map(str,gaps)),
        'count':str(110-len(gaps)),'certs':str(sum(len(load(k)['certs']) for k in ('core','extra'))),
        'maxdigits':str(max(len(str(n)) for m,f in rows for n,e in f)),
        'tab':[summary(200),summary(210),summary(maxm),summary(250)]}
checks=json.loads((HERE.parent/'evidence/baseline.json').read_bytes())['nine_listed_mixed_cases_only']
witnesses=[]
for key in sorted(checks, key=int):
    row=checks[key]
    r=2 if row['C1'] else 1
    modulus,residue=row[('C2_' if r==2 else '')+'failing_modulus_and_residue']
    if int(key)**r % modulus or not 0<=residue<modulus or residue==1:
        raise ValueError('inconsistent failure witness '+key)
    witnesses.append([key,str(r),str(modulus),str(residue)])
params['witnesses']=witnesses
(HERE/'statistics.json').write_text(json.dumps(params,indent=2)+'\n',encoding='utf8',newline='\n')
typst.compile(str(HERE/'Cofactors.typ'),output=str(HERE/'Cofactors.pdf'),root=str(HERE))
print(params)

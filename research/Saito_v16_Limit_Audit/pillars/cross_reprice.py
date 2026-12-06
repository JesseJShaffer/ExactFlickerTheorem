"""Reprice every already-issued post-opening law under every gear-family partition at its N,W."""
import argparse,csv,json
from pathlib import Path
from fractions import Fraction as F
from pillar_gears_audit import certified_witness,T,fmt
def main():
    ap=argparse.ArgumentParser();ap.add_argument('package',type=Path);ap.add_argument('output',type=Path);a=ap.parse_args()
    root=a.package/'gearpost';cases=list(csv.DictReader((root/'comparison.csv').open()))
    best={}; family=('Dyad','Fib','Heron3','Lucas')
    files=sorted([*root.glob('gearcert*.json'),*root.glob('refined*.dat'),*(root/'equality').glob('cert*.dat')])
    for p in files:
        doc=json.loads(p.read_bytes());n,w=doc['N'],doc['W']
        values,margin,_=certified_witness(doc,family)
        for k,upper in values.items():
            key=(n,w,k)
            if key not in best or upper<best[key][0]:best[key]=(upper,p.name,margin[k]>0)
    improvements=[]
    for r in cases:
        n,w,k=int(r['N']),int(r['W']),r['family'];u,name,sat=best[n,w,k];old=int(r['Cstar_upper_ticks']);low=int(r['Cstar_lower_ticks'])
        assert u>=low
        if u<old:
            improvements.append(dict(N=n,W=w,family=k,lower_ticks=low,release_upper_ticks=old,
                                      audited_upper_ticks=u,witness=name,B_over_H_attained=sat,
                                      old_display=fmt(F(old,T)),new_display=fmt(F(u,T))))
    a.output.write_text(json.dumps(dict(evidence_class='CERTIFIED_FINITE',phase='post_open_audit',improvements=improvements,existing_witnesses=len(files),
                                         denominator=T),indent=2,sort_keys=True)+'\n')
if __name__=='__main__':main()

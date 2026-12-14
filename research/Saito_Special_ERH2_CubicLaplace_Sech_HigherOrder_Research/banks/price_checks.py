"""Certify fixed kernel controls on every bank, including signed-moment and endpoint checks."""
from pathlib import Path
from fractions import Fraction as F
import json,sys
from prices import prime_bounds,raw,HERE,NQ
def main(out):
    bank=raw()
    rows=[]
    for key,rec in sorted(bank['records'].items()):
        d,f,x=map(int,key.split(','));values={}
        for kind,a in [('K1',F(9,16)),('K2',F(17,24)),('K3',F(1)),('K4',F(131,100)),('SECH1',F(9,16)),('USINH',F(1))]:
            l,h,c,v=prime_bounds(d,f,x,kind,a);assert 0<=c<=l<=h<=v
            values[kind]=[(l*10**12).__floor__(),(h*10**12).__ceil__(),int(c*NQ),int(v*NQ)]
        rows.append(dict(key=key,pi=rec['pi'],higher=rec['higher'],rays=values))
    out.write_text(json.dumps(dict(evidence_class='CERTIFIED_FINITE',primary_scale=10**12,native_scale=NQ,controls=['9/16','17/24','1','131/100','9/16','1'],rows=rows),separators=(',',':'),sort_keys=True)+'\n')
if __name__=='__main__':main(Path(sys.argv[1])if len(sys.argv)>1 else HERE/'price_checks.json')

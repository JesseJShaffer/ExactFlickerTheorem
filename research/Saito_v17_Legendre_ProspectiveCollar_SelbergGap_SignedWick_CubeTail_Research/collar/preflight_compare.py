"""Reprice the ceiling used by the supplied N=256, W=2 preflight."""
from fractions import Fraction as F
from pathlib import Path
from zipfile import ZipFile
import json
from receiver import ROOT,solve,matrix
from post_budget import Bint,span,logprice,seal

def run():
    seal()
    n=256;w=2;L=n*n;U=L+2*n
    with ZipFile(next((ROOT/'intake').glob('*.zip'))) as z:
        old=json.loads(z.read('preflight/saito_v17_legendre_preflight_probe.json'))
        supplement=json.loads(z.read('preflight/saito_v17_legendre_preflight_supplement.json'))
    row=next(r for r in old['probe1_t2_prosp'] if r['N']==n and r['W']==w)
    assert not any(r['N']==n and r['W']==w for r in supplement['t2_symmetric_collar'])
    out=[]
    for den,pin in ((32,'45/2'),(64,'30')):
        lo=(den-1)*L//den; limits=(lo,U,0)
        rec,cert=solve(n,w,'SYM',den,limits=limits)
        assert cert and F(rec['minimum'])==F(pin)
        a,b,rr,keys,_=matrix(n,w,'SYM',den,limits)
        bl,bh=Bint(n,w)
        budget=span(a,b,keys,lambda s: logprice(n,s),bl,bh)
        assert budget
        oldcut=next(c for c in row['cuts'] if c['lo_cut']==lo)
        new=next(r for r in json.loads((ROOT/'collar/ladder_summary.json').read_bytes())['cells'] if r['N']==n and r['W']==w and r['universe']=='SYM' and r['parameter']==den)
        out.append(dict(lower=lo,preflight_upper=U,symmetric_upper=(den+1)*L//den,asymmetric_incidence=pin,
            asymmetric_budget=[budget['lower'],budget['upper']],symmetric_incidence=new['incidence_minimum'],
            symmetric_budget=[new['zero_residual_lower'],new['zero_residual_upper']],prior_budget_display=str(oldcut['budget_min'])))
    (ROOT/'receipts'/'preflight_w1.json').write_text(json.dumps(dict(evidence_class='RETROSPECTIVE_CONTROL',rows=out),sort_keys=True,separators=(',',':'))+'\n')
if __name__=='__main__':run()

"""Sparse repeated-triprime physical intersections, no full bilateral raster."""
from bisect import bisect_left,bisect_right
from pathlib import Path
import json
import fg_engine as g
ROOT=Path(__file__).resolve().parent

def sparse_Q(E):
    U=E-1;z=g.iroot(U,4);q0=g.next_prime(z);assert U<g.ipow(q0,4)
    pmax=g.iroot(U//q0,2);rmax=U//(q0*q0);bank=g.prime_bank(max(pmax,rmax,z));j=bisect_left(bank,q0)
    head=bank[:j];L=set();R=set();offers=0
    for i in range(j,bisect_right(bank,pmax)):
        p=bank[i];p2=p*p;end=bisect_right(bank,(E-z-1)//p2)
        for k in range(j,end):
            q=bank[k]
            if q==p:continue
            x=p2*q;y=E-x;offers+=1
            if any(y%h==0 for h in head):continue
            if x<=y:assert x not in L;L.add(x)
            if y<=x:assert y not in R;R.add(y)
    inter=sorted(L&R);A,_=g.anchor_for(z,E//2)
    # Reconstruct full exact RSC and quotient witnesses on matched coordinates only.
    samples=[]
    for x in inter:
        f=g.verify_factor(x,bank);ff=g.verify_factor(E-x,bank)
        assert sorted(e for p,e in f)==sorted(e for p,e in ff)==[1,2]
        if len(samples)<12:samples.append([x,E-x,f,ff,g.rsc(f),g.rsc(ff),g.witness(x,A,f[0][0]),g.witness(E-x,A,ff[0][0])])
    return dict(E=E,z=z,q0=q0,pmax=pmax,rmax=rmax,offers=offers,Q_L=len(L),Q_U=len(R),QQ=len(inter),P5_integer_rounding_loss=len(inter)//9,witnesses=samples)

def main():
    rows=[]
    for E in (223092870,6469693230,200560490130):
        r=sparse_Q(E);rows.append(r);print('sparse',E,{k:v for k,v in r.items() if k!='witnesses'},flush=True)
        ROOT.joinpath('results','sparse.json').write_text(json.dumps(rows,sort_keys=True,indent=2)+'\n')
    assert rows[0]['QQ']==18 and rows[1]['QQ']==63
if __name__=='__main__':main()

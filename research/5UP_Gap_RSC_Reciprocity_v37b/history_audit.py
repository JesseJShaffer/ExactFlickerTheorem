#!/usr/bin/env python3
"""Canonical RSC history normalization audit; not a new primality test."""
from v37 import *
from hull_newton import load

def registers(fs):
    R=math.prod(p for p,e in fs if e==1);C=math.prod(p for p,e in fs if e>=3 and e%2);S=math.prod(p**(e//2-int(e>=3 and e%2)) for p,e in fs)
    D=math.prod(p for p,e in fs if e%2);T=math.prod(p**(e//2) for p,e in fs)
    k=sum(e==1 for p,e in fs);j0=sum(e>=2 and e%2==0 for p,e in fs);ell=sum(e>=3 and e%2 for p,e in fs);shared=sum(e>=5 and e%2 for p,e in fs);B=sum(e//2-int(e>=3 and e%2) for p,e in fs)
    return R,S,C,D,T,k,j0,ell,shared,B

def main():
    rows=[];stats=Counter();P=seed(22000)
    for r in load('source_audit.csv'):
        x=int(r['b']);fs=factor(x,P);assert ';'.join(f'{p}^{e}' for p,e in fs)==r['source'];R,S,C,D,T,k,j0,ell,shared,B=registers(fs)
        assert R*S*S*C**3==D*T*T==x and D==R*C and T==S*C and math.gcd(D,T)==C
        assert [R,S,C,D,T]==[int(r[a]) for a in ('R','S','C','D','T')]
        # Number of noncanonical algebraic decompositions, not histories of
        # source ordering. For unrestricted x=d*t² choose 0..floor(e/2).
        dt=math.prod(e//2+1 for p,e in fs);raw=math.prod(sum((e-3*c)//2+1 for c in range(e//3+1)) for p,e in fs)
        assert ranks(tuple(e for p,e in fs))==(k+B+2*ell,k+ell+int(B+ell>0))
        # Alternate attachment orders: unordered multiplicity permutations.
        omega=sum(e for p,e in fs);perm=math.factorial(omega)//math.prod(math.factorial(e) for p,e in fs)
        stats.update(rows=1,noncanonical_dt=dt-1,noncanonical_rsc=raw-1,alternate_orderings=perm-1,powered=int(T>1),dt_ambiguous=int(dt>1),rsc_ambiguous=int(raw>1))
        rows.append(dict(x=x,source=r['source'],R=R,S=S,C=C,D=D,T=T,k=k,j0=j0,ell=ell,shared=shared,B=B,raw_DT=dt,raw_RSC=raw,attachment_orders=perm,canonical=1))
    write('canonical_history.csv',rows);(ROOT/'history_audit.json').write_text(json.dumps(stats,indent=2));print(stats)
if __name__=='__main__':main()

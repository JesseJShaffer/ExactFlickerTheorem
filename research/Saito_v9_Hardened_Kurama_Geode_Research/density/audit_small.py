"""Independent, small literal checks of the three density proof steps."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import prod

def oracle():
    pset=(3,5,7,11);period=prod(pset)
    direct=Counter(tuple(prod(p-2+int((m+i)%p==0) for p in pset) for i in range(6)) for m in range(period))
    rows={(1,)*6:1}
    for p in pset:
        local=Counter(tuple(p-2+int((m+i)%p==0) for i in range(6)) for m in range(p))
        tmp=Counter()
        for a,n in rows.items():
            for b,v in local.items():tmp[tuple(x*y for x,y in zip(a,b))]+=n*v
        rows=tmp
    assert rows==direct and sum(rows.values())==period
    scale=prod(F(p*(p-2),(p-1)**2) for p in pset)
    atoms=[]
    for hits in product((0,1),repeat=len(pset)):
        mu=prod(F(1 if hit else p-1,p) for p,hit in zip(pset,hits))
        nu=prod(F(1 if hit else p-2,p-1) for p,hit in zip(pset,hits))
        z=scale*prod(F(p-1,p-2) for p,hit in zip(pset,hits) if hit)
        assert nu==z*mu
        atoms.append((z,mu))
    for tau in (F(0),F(11,10)):
        m=F(19,10);s=4;t=m-tau;primal=F(0)
        for z,mu in sorted(atoms,reverse=True):
            room=min(t,mu*(s*z-tau));primal+=room/(16*z-tau);t-=room
        assert t==0
        dual=max((m-tau-sum(mu*(s*z-tau)*max(F(0),1-k/(16*z-tau)) for z,mu in atoms))/k
                 for k in [16*z-tau for z,mu in atoms])
        assert dual==primal
    # Exact centered sawtooth energy on the 12-denominator period.
    n=12;mu=[0,1,-1,-1,0,-1,1,-1,0,0,1,-1,0];q=27720
    assert all(q%i==0 for i in range(1,n+1))
    y=[sum(mu[d]*(m%d)*(q//d) for d in range(1,n+1)) for m in range(q)]
    literal=(F(sum(v*v for v in y),q)-F(sum(y),q)**2)/(q*q)
    energy=F(0)
    for f in range(2,n+1):
        jordan=sum(mu[d]*(f//d)**2 for d in range(1,f+1) if f%d==0)
        energy+=F(jordan,12*f*f)*sum(F(mu[f*k],k) for k in range(1,n//f+1))**2
    assert literal==energy
    return dict(evidence_class='complete_census',literal_midpoints=period,rank_six_cells=len(rows),
                finite_lp_duality_checks=2,literal_sawtooth_period=q,variance=str(energy))

"""Reconstruct v14 pointwise bases and project their duals onto actual v15 groups."""
import json
from fractions import Fraction as F
from specmodel import SpecModel
from model import Model
from groups import partition,species
from check import HERE,bounds,lower,T,floor,basis_dual
from algebra import solve
def audit(n):
    m=Model(n,'physical','T2','PW');doc=json.loads((HERE/'controls'/f'{n}_physical_T2_PW.json').read_bytes())
    key=[(tag,int(d))for tag,d in doc['basis']];cols=[m.col(t)for t in key]
    assert len(set(key))==m.nr
    A=[{}for _ in range(m.nr)]
    for j,c in enumerate(cols):
        for i,v in c.items():A[i][j]=v
    x=[v.get(0,F())for v in solve(A,[{0:q}if q else {}for q in m.rhs()])]
    assert all(v>=0 for v in x)
    mass={d:v for (tag,d),v in zip(key,x) if tag=='x'};C=x[key.index(('C',0))]
    y=basis_dual(m,doc)
    if 'alternate_dual' in doc:
        y=[F(doc['alternate_dual'].get(str(i),0))for i in range(m.nr)]
    w=[max(F(0),-z)for z in y[m.lrow+1:]]
    load=[]
    for name,group in partition(n,'GlobalSpec').items():
        charge=sum(mass.get(d,0)*m.cost[d]for d in group);harm=sum(F(2*n,d)for d in group)
        active=sum(mass.get(d,0)==C*m.h[m.band[d]] for d in group)
        load.append({'species':name,'multipliers':len(group),'load_proxy_ticks':bounds(charge/harm,charge/harm),'saturated_on_v14_proxy':active})
    low={}
    for family in ['GlobalSpec','Dyad2Spec','Dyad5Spec','Heron3','Heron4']:
        M=SpecModel(n,'physical',family)
        costs=[max(w[d-2]/m.cost[d] for d in group) for group in partition(n,family).values()]
        lo,_=lower(M,y[:m.lrow+1]+[-a for a in costs])
        low[family]=floor(lo*T)
    return {'N':n,'v14_proxy_threshold_ticks':bounds(C,C),'loads':load,'projected_true_dual_lower_floor_ticks':low}

"""Sparse exact primal and dual reconstruction; transport proxy log prices to true prices."""
from fractions import Fraction as F
from functools import cache
import json
from pathlib import Path
from specmodel import SpecModel
from model import smooth_max,DEN,ticks,floor
from algebra import solve
from groups import species
HERE=Path(__file__).resolve().parent
T=1<<66

def bounds(lo,hi):
    assert lo<=hi
    return [floor(lo*T),-floor(-hi*T)]

@cache
def proper(n,rows):
    return {d:tuple(i for i,x in enumerate(rows) if d%x==0) for d in range(2,n+1)}

def finite(m,doc):
    keys=[(s,int(d)) for s,d in doc['basis']]
    assert len(keys)==len(set(keys))==m.nr
    smooth=set(m.prof)
    for tag,d in keys:
        assert ((tag=='s' and d in smooth) or (tag=='x' and d in m.cost) or
                (tag=='r' and 0<=d<m.nr) or (tag=='C' and d==0))
    cols=[m.col(c)for c in keys]
    A=[{}for i in range(m.nr)]
    for j,col in enumerate(cols):
        for i,v in col.items():A[i][j]=v
    eps=m.true_error
    # Tighten each fixed cap and increase the total charge by ample error margins.
    X=solve(A,[{0:v} if v else {} for v in m.rhs(4*eps)])
    x=[z.get(0,F())for z in X]
    assert all(v>=0 and (v==0 or t!='r' or d>m.lrow)for v,(t,d) in zip(x,keys)),[(tag,d,str(v)[:60])for v,(tag,d) in zip(x,keys) if v<0 or (tag=='r' and d<=m.lrow and v)]
    rhs=[F()for i in range(m.nr)]
    for z,col in zip(x,cols):
        if z:
            for i,v in col.items():rhs[i]+=z*v
    assert rhs==m.rhs(4*eps)
    err=F(10*m.n,DEN)
    mixed=sum(v for (t,d),v in zip(keys,x) if t=='x')
    assert mixed<=2*m.n and mixed*err<eps
    # Charge can only decrease along a mixed-to-matching-smooth transfer.
    # Every multiplier is itself an allowed smooth (T2) profile.
    assert all(d in smooth for (t,d),v in zip(keys,x) if t=='x' and v)
    up=x[keys.index(('C',0))]+mixed*err/min(h for h,free in zip(m.h,m.free)if free)
    Y=solve(cols,[{0:F(1)}if t=='C'else {}for t,d in keys]);y=[z.get(0,F()) for z in Y]
    lo,dual=lower(m,y);iv=bounds(lo,up)
    assert iv[1]-iv[0]<=1,('width',iv,iv[1]-iv[0])
    exact_charge_bound=False
    if m.fixed is None:
        conservative=[F()for _ in m.h]
        for (tag,d),mass in zip(keys,x):
            if tag=='x' and mass:conservative[m.band[d]]+=mass*(m.cost[d]-err)
        H=sum(m.h)
        exact_charge_bound=all(v*H>(m.B+eps)*h for v,h in zip(conservative,m.h))
    return {'zero_target':'finite_threshold','Cstar_ticks':iv,'exact_B_over_H_by_group_scaling':exact_charge_bound,'positive_mixed':sum(v>0 and t=='x'for (t,d),v in zip(keys,x)),'positive_smooth':sum(v>0 and t=='s'for (t,d),v in zip(keys,x)),
        'positive_dual_groups':[m.names[j]for j,w in enumerate(dual)if w]}

def pricing(m,y):
    yy=[floor(v*DEN)for v in y[:m.nb]]
    v=ticks(y[m.lrow]);ww=[max(F(),ticks(-z))for z in y[m.lrow+1:]]
    err=F(10*m.n,DEN);eps=m.true_error
    viol=F(smooth_max(m,dict(enumerate(yy))),DEN)
    div=proper(m.n,tuple(m.D))
    for d,l in m.cost.items():
        net=v-ww[m.band[d]]
        price=F(sum(yy[i]for i in div[d]),DEN)+net*l+abs(net)*err
        viol=max(viol,price)
    yy[0]-=-floor(-max(viol,F())*DEN)
    num=sum(F(a,DEN)*b for a,b in zip(yy,m.b))+v*m.B-abs(v)*eps
    return F(yy[0],DEN),v,tuple(ww),num

def basis_dual(m,doc):
    keys=[(s,int(d))for s,d in doc['basis']]
    Y=solve([m.col(c)for c in keys],[{0:F(1)}if t=='C'else {} for t,d in keys]);return [z.get(0,F()) for z in Y]

def lower(m,y):
    _,_,ww,num=pricing(m,y)
    if m.fixed is not None:
        num-=sum(w*h*m.fixed for h,w,free in zip(m.h,ww,m.free)if not free)
    den=sum(w*h for h,w,free in zip(m.h,ww,m.free)if free)
    assert den>0
    return num/den,ww

def ray_price(m,doc):
    y={int(j):F(v)for j,v in doc['ray'].items()}
    assert all(0<=i<=m.lrow for i in y)
    yy=[floor(y.get(i,0)*DEN)for i in range(m.nb)]
    v=y.get(m.lrow,F());err=F(10*m.n,DEN)
    viol=F(smooth_max(m,dict(enumerate(yy))),DEN)
    div=proper(m.n,tuple(m.D))
    for d,l in m.cost.items():
        viol=max(viol,F(sum(yy[i]for i in div[d]),DEN)+v*l+abs(v)*err)
    yy[0]-=-floor(-max(viol,F())*DEN)
    gap=sum(F(z,DEN)*b for z,b in zip(yy,m.b))+v*m.B-abs(v)*m.true_error
    assert gap>0
    return F(yy[0],DEN),v,gap

def cert_ray(m,doc):
    _,v,gap=ray_price(m,doc)
    y={int(j):F(z)for j,z in doc['ray'].items()}
    return {'zero_target':'infeasible_without_cap','Cstar':'infinity','gap_floor_ticks':floor(gap*T),'uses_charge':bool(v),
            'separator_rows':[[d,str(y[i])] for i,d in enumerate(m.D) if i in y]}
def decode(p):
    n,mode,family,fixed=p.stem.split('_')
    return SpecModel(int(n),mode,family,None if fixed=='unit'else F(int(fixed),100))
def one(p):
    m=decode(p);doc=json.loads(p.read_bytes());data=finite(m,doc)
    return dict(N=m.n,moments=m.mode,family=m.family,fixed_other=str(m.fixed) if m.fixed is not None else None,
                divisor_rows=m.nb,smooth_profiles=len(m.prof),**data)
if __name__=='__main__':
    import sys
    for p in sorted((HERE/'witnesses').glob(sys.argv[1] if len(sys.argv)>1 else '*.json')):
        try:print(p.stem,one(p)['Cstar_ticks'],flush=True)
        except Exception as e:print('FAIL',p.stem,repr(e)[:400],flush=True)

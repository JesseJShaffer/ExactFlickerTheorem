"""Exact rational LP witness validation with outward transport to the true log coefficients."""
from fractions import Fraction as F
from model import Model,HERE,DEN,smooth_max,floor,ticks
from algebra import solve
import json
T=1<<66
def bracket(a,b):return [floor(a*T),-floor(-b*T)]
def witness(m,doc):
    keys=[(s,int(d))for s,d in doc['basis']]
    assert len(keys)==len(set(keys))==m.nr
    comp=set(m.prof)
    def valid(t,d):
        if t=='s':
            if m.track!='T0':return d in comp
            if d<=1:return False
            for p in m.ps:
                while d%p==0:d//=p
            return d==1
        if t=='x':return d in m.cost
        if t=='C':return d==0
        return t=='r' and 0<=d<m.nr
    assert all(valid(*c)for c in keys)
    cols=[m.col(key) for key in keys];A=[{}for i in range(m.nr)]
    for j,col in enumerate(cols):
        for i,v in col.items():A[i][j]=v
    eps=m.true_error
    rhs=[{0:b}if b else {}for b in m.rhs()]
    rhs[m.lrow][1]=1
    X=solve(A,rhs)
    # Recover exact row potentials from the transposed rational system.
    Y=solve(cols,[{0:F(1)}if t=='C' else {} for t,d in keys])
    y=[z.get(0,F(0))for z in Y]
    xp=[a.get(0,0)+4*eps*a.get(1,0) for a in X]
    def get_core(x):
        return {key:val for key,val in zip(keys,x) if val}
    xx=get_core(xp)
    for (t,d),v in xx.items():
        assert v>=0 and (t!='r' or d>m.lrow),('negative or artificial',t,d,str(v)[:80])
    check=[0]*m.nr
    for col,x in zip(cols,xp):
        if x:
            for i,v in col.items():check[i]+=v*x
    assert check==m.rhs(4*eps)
    C=xx['C',0];assert C>0
    # True budget is reached by mixing with the zero-charge law obtained by
    # moving each x_d to its matching nonempty smooth divisibility profile.
    assert m.track in ('T0','T1','T2')
    # At most 2N total mass. Each true ell differs from its proxy by
    # <=(3k+1)/DEN. Rate and cost capacities are enclosed conservatively below.
    err=F(10*m.n,DEN);assert eps>2*m.n*err
    sd=sum((v for (t,d),v in xx.items() if t=='x'),F(0))
    assert sd<=2*m.n and 4*eps>eps+sd*err
    up=C
    if m.cap=='Theta':up+=sd*err/min(m.h)
    else:up+=(C*eps)/(min(m.h)-eps)
    return xx,up,y
def dual_fix(m,y):
    # Common dyadic rounding makes exhaustive support pricing an integer sum.
    yy=[floor(v*DEN)for v in y[:m.nb]]
    v=ticks(y[m.lrow]);w=[max(F(0),ticks(-z)) for z in y[m.lrow+1:]]
    E=F(10*m.n,DEN);eps=m.true_error
    viol=F(smooth_max(m,dict(enumerate(yy))),DEN)
    for d,l in m.cost.items():
        a=F(sum(yy[i] for i,j in enumerate(m.D)if d%j==0),DEN)+v*l-w[m.band[d]]*m.f[d]
        viol=max(viol,a+abs(v)*E+(w[m.band[d]]*E if m.cap=='Theta' else 0))
    viol=max(F(0),viol);delta=-floor(-viol*DEN);yy[0]-=delta
    num=sum(F(q,DEN)*b for q,b in zip(yy,m.b))+v*m.B-abs(v)*eps
    hplus=[h+(eps if m.cap!='Theta' else 0)for h in m.h]
    den=sum(wj*hj for wj,hj in zip(w,hplus));assert den>0
    return num/den
def forbid(m,doc):
    y={int(j):F(v)for j,v in doc['ray'].items()}
    # Farkas price over every allowed smooth and mixed column, with cap removed.
    a=[floor(y.get(i,0)*DEN)for i in range(m.nb)]
    v=y.get(m.lrow,F(0));err=F(10*m.n,DEN)
    viol=F(smooth_max(m,dict(enumerate(a))),DEN)
    for d,l in m.cost.items():
        viol=max(viol,F(sum(a[i]for i,j in enumerate(m.D)if d%j==0),DEN)+v*l+abs(v)*err)
    a[0]-=-floor(-max(F(0),viol)*DEN)
    gap=sum(F(z,DEN)*b for z,b in zip(a,m.b))+v*m.B-abs(v)*m.true_error
    assert gap>0,('Farkas deficit',str(gap)[:100])
    return {'zero_target':'infeasible_even_without_cap','Cstar':'infinity','farkas_budget_gap_floor_ticks':floor(gap*T),'uses_charge':bool(v)}
def check(m,doc):
    if doc['status']=='Infeasible':return forbid(m,doc)
    xx,up,y=witness(m,doc)
    if "alternate_dual" in doc:
        a=doc["alternate_dual"];assert all(0<=int(k)<m.nr for k in a)
        y=[F(a.get(str(i),0)) for i in range(m.nr)]
    lo=dual_fix(m,y)
    pair=bracket(lo,up);assert lo<=up and pair[1]-pair[0]<=2,('width',pair,'N',m.n,m.track,m.cap)
    return {'zero_target':'finite_threshold','Cstar_ticks':pair,'positive_mixed':sum(t=='x'for t,d in xx),'positive_smooth':sum(t=='s'for t,d in xx)}
def one(p):
    n,mode,track,cap=p.stem.split('_');m=Model(int(n),mode,track,cap)
    return {'N':int(n),'moments':mode,'support':track,'cap':cap,'rows':m.nb,'smooth_profile_count':len(m.prof) if track!='T0' else str(2**len(m.ps)-1),**check(m,json.loads(p.read_text()))}
if __name__=='__main__':
    import sys
    for p in sorted((HERE/'witnesses').glob(sys.argv[1] if len(sys.argv)>1 else '*.json')):
        try:print(p.stem,one(p),flush=True)
        except Exception as e:print('FAIL',p.stem,repr(e)[:250],flush=True)

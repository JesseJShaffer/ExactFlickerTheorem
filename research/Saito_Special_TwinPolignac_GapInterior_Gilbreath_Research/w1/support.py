"""Certified two-arm source on unfiltered progressions. The physical census is unreachable here."""
from pathlib import Path
from fractions import Fraction as F
from math import gcd,isqrt,lcm,prod
from functools import lru_cache
from decimal import Decimal as D,localcontext
from itertools import product
import json,sympy as sy
ROOT=Path(__file__).resolve().parents[1]
SCALE=1<<66
def save(name,obj):
    path=ROOT/name;path.parent.mkdir(exist_ok=True);path.write_text(json.dumps(obj,sort_keys=True,separators=(',',':'))+'\n')
def primes(n):
    a=bytearray([1])*(n+1);a[:2]=b'\0\0'
    for p in range(2,isqrt(n)+1):
        if a[p]:a[p*p:n+1:p]=bytes((n-p*p)//p+1)
    return [p for p in range(2,n+1) if a[p]]
@lru_cache(None)
def fac(n):
    ans=[];p=2
    while p*p<=n:
        if n%p==0:
            e=0
            while n%p==0:e+=1;n//=p
            ans.append((p,e))
        p+=1
    if n>1:ans.append((n,1))
    return ans
def subsets(n):
    a=[(1,1)]
    for p,_ in fac(n):a += [(d*p,-s) for d,s in a]
    return a
@lru_cache(None)
def roots(k,d):
    out=[0];m=1
    for p,e in fac(k):
        assert e==1
        out=[a+m*((b-a)*pow(m,-1,p)%p) for a in out for b in sorted({0,(-d)%p})];m*=p
    return out
class Source:
    def __init__(self,Q,L,U):
        self.Q,self.L,self.U=Q,L,U;self.maxD=0;self.calls=0;self.target_label_queries=0
    def progress(self,m,r):
        assert 1<=m<=self.Q
        self.maxD=max(self.maxD,m);self.calls+=1
        return (self.U-r)//m-(self.L-r)//m
    def target(self,*args):
        self.target_label_queries+=1
        raise RuntimeError('Physical target query in sealed source')
    @lru_cache(None)
    def rough_div(self,k,d):
        return sum(self.progress(k,r) for r in roots(k,d))
    def arm(self,W,d,a,b):
        # Solve two divisibility conditions, then impose the actual bilateral wheel.
        g=gcd(a,b)
        if d%g:return 0
        assert gcd(a*b,W)==1
        m=lcm(a,b);x=a*((-d//g)*pow(a//g,-1,b//g)%(b//g)) if b//g>1 else 0
        return sum(self.progress(m*W,x+m*((r-x)*pow(m,-1,W)%W)) for r in range(W) if gcd(r*(r+d),W)==1)
def basis(Q,W):
    R=isqrt(Q)
    return [n for n in range(1,R+1) if gcd(n,W)==1 and all(e==1 for _,e in fac(n))]
def gram(Q,d,src,W=30):
    E=basis(Q,W);R=isqrt(Q)
    # A positive Gram extension: column e is gated by w_e, and w_e*e<=R.
    # The effective feature on each admissible rail is exactly 1_{e|x(x+d)}.
    divs=[t for t in range(1,W+1) if W%t==0]
    gate=[max(t for t in divs if t*e<=R) for e in E]
    G=[]
    for i,e in enumerate(E):
        row=[]
        for j,f in enumerate(E):
            if j<i:row.append(G[j][i]);continue
            k=lcm(e,f);w=lcm(gate[i],gate[j])
            row.append(sum(s*src.rough_div(k*t,d) for t,s in subsets(w)))
        G.append(row)
    return E,gate,G
@lru_cache(None)
def ilog(n):
    with localcontext() as c:
        c.prec=70
        a=D(n).ln()
        if n==1:return F(0),F(0)
        return F(a.next_minus()),F(a.next_plus())
def lo66(x):return x.numerator*SCALE//x.denominator
def hi66(x):return -lo66(-x)
def min_square(G):
    # Exact fraction-free inverse column, followed by the raw linear equations.
    A=sy.polys.matrices.DomainMatrix.from_Matrix(sy.Matrix(G)).to_dense()
    b=sy.polys.matrices.DomainMatrix.from_Matrix(sy.eye(len(G))[:,0]).to_dense()
    sol,den=A.solve_den(b,method='rref')
    col=[int(x[0]) for x in sol.to_list()]
    norm=F(int(den),col[0]);w=[F(v,col[0]) for v in col]
    assert w[0]==1 and all(sum(x*y for x,y in zip(row,w))== (norm if i==0 else 0) for i,row in enumerate(G))
    return w,norm
def positive_definite(A):
    # Exact positive-pivot fraction-free elimination.
    a=[r[:] for r in A];prev=1
    for k in range(len(a)):
        p=a[k][k]
        if p<=0:return False
        for i in range(k+1,len(a)):
            for j in range(i,len(a)):
                z,rem=divmod(p*a[i][j]-a[k][i]*a[k][j],prev);assert rem==0;a[i][j]=z
        prev=p
    return True
def p_target_bound(src,d,W=30,h=7):
    # Guaranteed log of the first arm's residual on a known non-PA subset h|x.
    L,U,Q=src.L,src.U,src.Q
    r=[t for t in range(W) if gcd(t*(t+d),W)==1];A=src.arm(W,d,h,1)
    low=A*ilog(L)[0];overs=0
    for p in primes(isqrt(U+210)):
        if W%p==0:continue
        s=p
        while s<=U:
            k=lcm(s,h);period=k*W
            if period<=Q:C=src.arm(W,d,k,1)
            else:C=len(r)*((U-L+period-1)//period);overs+=1
            low-=C*ilog(p)[1];s*=p
    assert low>0
    return low,overs
def make_f1():
    rows=[]
    for Q,d in product((4096,16384,65536),(2,6,30)):
        L,U=500000,1000000
        src=Source(Q,L,U);src1=Source(Q,L,(U+L)//2);src2=Source(Q,(U+L)//2,U)
        E,gate,G=gram(Q,d,src)
        _,_,G1=gram(Q,d,src1);G2=[[x-y for x,y in zip(r,s)] for r,s in zip(G,G1)]
        w,norm=min_square(G);a,n1=min_square(G1);b,n2=min_square(G2)
        assert positive_definite(G) and positive_definite(G1) and positive_definite(G2)
        cap=n1.__floor__()+n2.__floor__(); assert cap<=norm
        # dyadic grid with odd denominator, even nonconstant numerators, prevents accidental zeros.
        den=511;lams=[den]+[2*round(den*x/2) for x in w[1:]]
        nt,above=p_target_bound(src,d)
        hi=ilog(U)[1]+ilog(U+d)[1];unseen=nt/(den**2)
        ub=cap*hi/(cap*hi+unseen)
        midpoint=(U+L)//2;lo_max=ilog(U)[0]+ilog(U+d)[0];hi_half=ilog(midpoint)[1]+ilog(midpoint+d)[1]
        # G1 >= G/4 is a full-direction certificate.
        assert positive_definite([[4*y-x for x,y in zip(r,s)]for r,s in zip(G,G1)])
        spectral=1-(1-hi_half/lo_max)/4
        rows.append(dict(Q=Q,d=d,L=L,U=U,W=30,coordinate='x in (L,U], second arm x+d',basis=E,
            feature_wheel=gate,weight_den=den,weight_num=lams,exact_sieve_min=str(norm),pair_cap=cap,
            non_pair_charge_lower=str(nt),off_support_phase_upper_uses=above,certificate_half_minima=list(map(str,(n1,n2))),
            weighted_PA_share_tick66=[0,hi66(ub)],rho_PA_tick66=[0,hi66(min(F(cap)/norm,spectral))],
            rho_Chen_tick66=[0,hi66(spectral)],max_D=max(src.maxD,src1.maxD),progression_calls=src.calls+src1.calls,
            target_label_queries=0))
    save('forecasts/F1.json',dict(id='F1',evidence_class='PROSPECTIVE_SEALED',target_label_queries=0,rows=rows,
      interpretation='Guaranteed enclosures. Denominator G_up=ln(U(U+d)) times raw feature Gram; physical sharp charge denominator is a separate post-opening control.'))
if __name__=='__main__':make_f1()

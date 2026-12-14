"""Finite support trees and exact rational Selberg upper certificates."""
from collections import defaultdict
from fractions import Fraction as F
from functools import cache
from math import isqrt, prod
from geometry import mass,primes_to,supported


def tree_prices(ps,Q,stats,upper,force_root=False):
    """Costs in a common integer unit, including one absolute error per term."""
    def visit(d,j,positive):
        main,err=stats[d]
        val=(main if positive else -main)+(err if upper else -err)
        for i in range(j):
            w=d*ps[i]
            if w>Q:break
            optional=(positive==upper)
            if optional and i and w*ps[i-1]>Q:break
            part=visit(w,i,not positive)
            if not optional or (part<0 if upper else part>0):val+=part
        return val
    total=stats[1][0]
    for j,p in enumerate(ps):
        if upper:
            if p<=isqrt(Q) and (j==0 or p*ps[j-1]<=Q):
                part=visit(p,j,False)
                total+=part if force_root else min(0,part)
        else:total+=visit(p,j,False)
        yield total


def price_table(n,bs,terms,den):
    W=mass(n,bs)
    return {d:(W*(den//d),abs(d*mass(n,bs,d)-W)*(den//d)) for d,fs in terms}


@cache
def selberg(Q,last):
    """Minimize the canonical quadratic form exactly and expand common multiples."""
    H=isqrt(Q)
    ds=sorted(supported(primes_to(min(last,H)),H))
    fs=dict(ds)
    phi={d:prod(p-1 for p in f) for d,f in ds}
    mu={d:(-1)**len(f) for d,f in ds}
    G=sum((F(1,phi[d]) for d,_ in ds),F())
    weights={}
    for a,fa in ds:
        weights[a]=a*sum((F(mu[j//a]*mu[j],phi[j]) for j,_ in ds if j%a==0),F())/G
    assert weights[1]==1
    den=1
    for v in weights.values():den*=F(v.denominator,den).numerator
    ints={a:(v*den).numerator for a,v in weights.items()}
    coef=defaultdict(int)
    for j,(a,fa) in enumerate(ds):
        for b,fb in ds[:j+1]:
            t=a*prod(p for p in fb if a%p)
            assert a*b<=Q and t<=Q
            coef[t]+=ints[a]*ints[b]*(1 if a==b else 2)
    coeff={d:v for d,v in coef.items() if v}
    assert sum((F(v,d*den**2) for d,v in coeff.items()),F())==1/G
    # J-transform stationarity and normalization certify the canonical minimizer.
    for l,_ in ds:
        assert sum((weights[a]/a for a,_ in ds if a%l==0),F())==F(mu[l],phi[l])/G
    return ints,den,coeff,G


def selberg_upper(Q,last,stats,den):
    weights,base,coeff,G=selberg(Q,last)
    actual_scaled=sum(c*stats[d][0]+abs(c)*stats[d][1] for d,c in coeff.items())
    return F(actual_scaled,den*base**2)


def cut_record(values,ps,n,den,peak):
    good=[j for j,v in enumerate(values) if v>0]
    if not good:return {'z':1,'last_prime':None,'positive_heads':0,'count_lower':None}
    j=good[-1]
    return {'z':ps[j+1]-1 if j+1<len(ps) else n,'last_prime':ps[j],
            'positive_heads':len(good),'count_lower':str(F(values[j],den*peak))}


def selberg_robust_path(Q,last,stats,den):
    """Exact minimum of canonical-plus-absolute-error price on a guaranteed upper path."""
    ints,s,full,_=selberg(Q,last)
    # w_t=(1+t*(sum lambda_d I_d-1))^2.  Every coefficient away
    # from 1 equals b_d*t+a_d*t^2, in common s^2 units.
    poly={}
    for d in sorted(set(full)|set(ints)):
        if d==1:continue
        b=2*s*ints.get(d,0);a=full.get(d,0)-b
        if a or b:poly[d]=(a,b)
    base=stats[1][0]*s*s
    cuts=sorted({F(0),F(1)}|{F(-b,a) for a,b in poly.values() if a and 0<F(-b,a)<1})
    best=None
    for left,right in zip(cuts,cuts[1:]):
        mid=(left+right)/2;aa=bb=0
        for d,(a,b) in poly.items():
            factor=stats[d][0]+(1 if a*mid+b>=0 else -1)*stats[d][1]
            aa+=a*factor;bb+=b*factor
        cand=[left,right]
        if aa>0:cand.append(max(left,min(right,F(-bb,2*aa))))
        for t in cand:
            value=(base+t*(aa*t+bb))/(den*s*s)
            if best is None or (value,t)<best:best=(value,t)
    return best


def observed_selberg(Q,last,physical):
    """Minimize the *physical wing square* over the full rational weight space."""
    sq=sorted(supported(primes_to(last),isqrt(Q)))
    divs=[d for d,fs in sq]
    un=[[a*prod(p for p in fb if a%p) for b,fb in sq] for a,_ in sq]
    G=[[physical[d] for d in row] for row in un]
    A=[r[1:]+[-r[0]] for r in G[1:]]
    size=len(A);prev=1
    active=[]
    for i in range(size):
        p=A[i][i]
        if not p:
            assert not any(A[i][i:])
            continue
        assert p>0
        active.append(i)
        for k in range(i+1,size):
            q=A[k][i]
            for j in range(i+1,size+1):
                A[k][j]=(p*A[k][j]-q*A[i][j])//prev
            A[k][i]=0
        prev=p
    vals=[F() for _ in A]
    for i in reversed(active):
        vals[i]=(A[i][-1]-sum((A[i][j]*vals[j] for j in range(i+1,size)),F()))/A[i][i]
    co=[F(1)]+vals
    assert all(sum((z*a for z,a in zip(co,row)),F())==0 for row in G[1:])
    den=1
    for v in co:den*=F(v.denominator,den).numerator
    ticks=[int(z*den) for z in co];coeff=defaultdict(int)
    for i,a in enumerate(ticks):
        for j,b in enumerate(ticks[:i+1]):coeff[un[i][j]]+=a*b*(1 if i==j else 2)
    loss=sum(F(abs(z)*abs(physical[d]*d-physical[1]),d*den*den) for d,z in coeff.items())
    main=sum(F(z*physical[1],d*den*den) for d,z in coeff.items())
    observed=sum(F(z*physical[d],den*den) for d,z in coeff.items())
    assert 0<=observed<=main+loss
    return {'corrected':main+loss,'actual':observed,'rank':len(active)}


def lower_coefficients(ps,Q,stats):
    chosen={1:1}
    def branch(d,j,positive):
        W,E=stats[d]
        val=(W if positive else -W)-E
        coeff={d:1 if positive else -1}
        for i in range(j):
            u=d*ps[i]
            if u>Q or (not positive and i and u*ps[i-1]>Q):break
            v,pick=branch(u,i,not positive)
            if positive or v>0:
                val+=v;coeff.update(pick)
        return val,coeff
    for j,p in enumerate(ps):
        if p>Q:break
        v,pick=branch(p,j,False)
        chosen.update(pick)
    assert all(d<=Q for d in chosen)
    return chosen

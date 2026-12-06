"""Dirichlet-series check of the character-dependent discrepancy at sigma=5/4."""
from pathlib import Path
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt
import sys,json
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'pole_engine'))
from optimize import DS,CS,Context,serialize
from arch import number,box,span
from mpmath import iv

BASE=1<<60; CLOCK=10**11
def chi(n,d):
    # n mod d -> Jacobi(n/d), by quadratic reciprocity for -d fundamental.
    a=n%d;b=d;t=1
    while a:
        while a%2==0:
            a//=2
            if b%8 in (3,5):t=-t
        a,b=b,a
        if a%4==3 and b%4==3:t=-t
        a%=b
    return t if b==1 else 0
@lru_cache(maxsize=None)
def term(n):
    assert n>=1
    w=isqrt(isqrt((BASE**4)//(n**5)))
    assert w**4*n**5<=BASE**4<(w+1)**4*n**5
    lo,hi=box(iv.ln(n),BASE)
    return w,w+1,w*lo//BASE,-((-(w+1)*hi)//BASE)
def periodic_tail(chars,M,order=10):
    # Center the periodic partial sums after every discrete summation by parts.
    # Repeated forward differences of both test functions decrease to zero.
    # For the log-weight this follows from
    # (-1)^k f^(k) = (s)_k x^(-s-k)(ln x - sum_{j<k} 1/(s+j)).
    from mpmath.ctx_iv import MPIntervalContext
    ctx=MPIntervalContext();ctx.dps=110
    d=len(chars); a=chars[:]; den=1;mu=[]
    for j in range(order+1):
        cs=[];acc=0
        for b in a:acc+=b;cs.append(acc)
        assert acc==0
        if j==order:
            bound=ctx.mpf(max(map(abs,cs)))/den;break
        tot=sum(cs);den*=d;mu.append(ctx.mpf(tot)/den)
        a=[d*b-tot for b in cs]
    sigma=ctx.mpf(5)/4;ns=[M+1+i for i in range(order+1)]
    assert ctx.log(M)>sum(1/(sigma+k)for k in range(order+2))
    A=[ctx.mpf(x)**(-sigma) for x in ns]
    B=[z*ctx.log(x)for z,x in zip(A,ns)];u=v=ctx.mpf(0)
    for t in mu:
        u+=t*A[0];v+=t*B[0]
        A=[x-y for x,y in zip(A,A[1:])];B=[x-y for x,y in zip(B,B[1:])]
    assert A[0].a>0 and B[0].a>0
    from arch import exact_end
    errA=bound*A[0];errB=bound*B[0]
    return span(exact_end(u-errA,0),exact_end(u+errA,1)),span(exact_end(v-errB,0),exact_end(v+errB,1))
def series(d):
    # For complete periods every partial sum is bounded by max_{r<=D}|sum chi|.
    chars=[chi(n,d) for n in range(1,d+1)]
    part=0;bound=0
    for z in chars:part+=z;bound=max(bound,abs(part))
    assert part==0
    M=6*d;L=[0,0];J=[0,0]
    for n in range(1,M+1):
        k=chars[(n-1)%d]
        if k==0:continue
        a,b,c,e=term(n)
        L[0]+= (a if k>0 else -b);L[1]+=(b if k>0 else -a)
        J[0]+= (c if k>0 else -e);J[1]+=(e if k>0 else -c)
    # The positive weights n^(-5/4) and log(n)n^(-5/4) decrease after M.
    a,b,c,e=term(M)
    t,v=periodic_tail(chars,M)
    assert t in span(F(-b*bound,BASE),F(b*bound,BASE)) and v in span(F(-e*bound,BASE),F(e*bound,BASE))
    L=span(F(L[0],BASE),F(L[1],BASE))+t
    J=span(F(J[0],BASE),F(J[1],BASE))+v
    assert L.a>0
    return J/L,bound,M
def zeta_slope():
    M=10000
    l=h=j=k=0
    for n in range(1,M+1):
        ai,bi,ci,di=term(n);l+=ai;h+=bi;j+=ci;k+=di
    sigma=number(F(5,4));x=number(M);inv=1/(sigma-1)
    # Decreasing series tail after M lies between integral from M+1 and from M.
    def tail(t):return t**(1-sigma)*inv,t**(1-sigma)*(iv.ln(t)*inv+inv**2)
    al,bl=tail(x+1);ar,br=tail(x)
    return (span(F(j,BASE),F(k,BASE))+span(bl,br))/(span(F(l,BASE),F(h,BASE))+span(al,ar))
def main():
    out=[];z=zeta_slope()
    for d in DS:
        ld=iv.ln(d);eta=ld/4;s=F(5,4);v,B,M=series(d)
        vals=[]
        for h in range(1,7 if d<10000 else 5):
            c=Context(d,h);s1,_=c.sums(s);price=c.rhs(s)[0];tail=z+v-s1
            assert tail.b>=0
            metrics={}
            for k in CS:
                beta=1-number(k)/ld
                act=(c.target(s,beta,'K1',2)-price)/ld
                benchmark=1/(eta+number(k))-iv.exp(-number(F(h,2))*eta)/eta-number(F(1,2))
                metrics[str(k)]=dict(actual=box(act,CLOCK),benchmark=box(benchmark,CLOCK),difference=box(act-benchmark,CLOCK))
            vals.append(dict(theta2=h,finite_S1=box(s1,CLOCK),omitted_positive_tail=box(tail,CLOCK),margins=metrics))
        out.append(dict(D=d,sigma='5/4',eta=box(eta,CLOCK),minus_Lprime_over_L=box(v,CLOCK),
                        normalized_character_contribution=box(v/ld,CLOCK),character_period_max=B,series_cutoff=M,rows=vals))
    p=Path(__file__).with_name('discrepancy.json')
    p.write_text(serialize(dict(evidence_class='CERTIFIED_FINITE',scale=CLOCK,minus_zetaprime_over_zeta=box(z,CLOCK),rows=out)))
if __name__=='__main__':main()

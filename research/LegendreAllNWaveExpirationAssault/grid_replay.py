"""Two exact readings of the upper cofactor band and rational phase-error bounds."""
from collections import Counter
from math import isqrt, prod
from gram_replay import first, axes

Q=1<<40


def sample_interval(m,p,x,crest):
    # The kernel is positive with exact total m*m. Bound only wrong-crest nodes
    # by |A(t)| <= 1/(2*distance(t,Z)), each rounded outwards on a Q grid.
    whole,rem=divmod(x,p)
    raw=crest(whole)
    assert whole*p+rem==x
    bad=0
    period=30*m*p
    for j in range(m):
        if crest(30*j//m)==raw:
            continue
        left=(30*j*p-m*x)%period
        d=min(left,period-left)
        assert d>0
        assert d>=m*min(rem,p-rem)
        den=4*d*d
        bad+=-(-Q*30*p*30*p//den)
    bad=min(Q,bad)
    return (Q-bad,Q) if raw else (0,bad)


def gram_example(m,p,x,y,crest):
    # Exact phase polynomials modulo T^(30pm)-1. No complex rounding.
    period=30*p*m
    coeff=Counter()
    moments=Counter()
    direct=Counter()
    for j in range(m):
        if not crest(30*j//m):
            continue
        for h in range(m):
            for k in range(m):
                coeff[h-k,j]+=1
    for (r,j),mult in coeff.items():
        assert mult==m-abs(r)
        for z,c in ((x,1),(y,-1)):
            moments[(30*j*p*r-r*z*m)%period]+=mult*c
    assert sum(moments.values())==0
    for j in range(m):
        for z,c in ((x,1),(y,-1)):
            powers=[(30*p*j-z*m)*h%period for h in range(m)]
            for a in powers:
                for b in powers:
                    direct[(a-b)%period]+=c*crest(30*j//m)
    assert direct==moments
    return dict(m=m,p=p,x=x,y=y,nonzero=sum(int(c!=0) for c in direct.values()),
                signed_total=sum(direct.values()),abs_total=sum(map(abs,direct.values())))


def trial(N,J,m,B,frozen,pulse,registers,crest):
    X=N*N
    L=N//3
    H=2*N-L
    U=(X+2*N)//(J+1)
    D=isqrt(isqrt(N))
    bank=frozen(isqrt(U))
    prices=Counter()
    assert J>=5 and 2*J<=N and J*U<=X
    for a,q,sign in axes(D,isqrt(U),bank,pulse,registers):
        for b in range(N//a+1,U//a+1):
            if b>D and q<=first(b,bank,pulse):
                p=a*b
                assert pulse(a,p) and pulse(b,p)
                prices[p]+=sign*(prod([p]*20).bit_length()-1)
    diag=Counter()
    trace={}
    for p,c in prices.items():
        if c==0:
            continue
        ref=0
        for j in range(J+1,N+1):
            x=p*j
            if X<x<=X+2*N:
                r= x-X
                assert pulse(p,x) and pulse(j,x)
                ref+=(crest(j)-crest(j-1))*(min(r,L)-max(0,r-H))
        raw=0
        for x,sign in ((X,-1),(X+H,1)):
            near=set()
            for s in range(L):
                z=x+s
                slot=z%p
                whole=z//p
                assert J<=whole<=N
                v=sign*c
                off=crest(whole)
                raw+=sign*off
                if B*slot<p or B*(p-slot)<p:
                    assert slot not in near
                    near.add(slot)
                lo,hi=sample_interval(m,p,z,crest)
                diag['sample_lo']+=min(v*lo,v*hi)
                diag['sample_hi']+=max(v*lo,v*hi)
                diag['raw_abs']+=abs(v)*off
                diag['sample_round_cap']+=abs(v)*(hi-lo)
                diag['slots']+=1
                if not trace and ref and off and x==X+H:
                    trace=dict(N=N,J=J,p=p,price=c,shift=s,endpoint=z,ruler=30,
                               wave=z//30,slot=z%30,cofactor=whole,rem=slot,
                               raw=off,interval=[lo,hi],gram=gram_example(12,p,z,z-H,crest))
            assert len(near)<=2*(p//B+1)
            diag['near']+=len(near)
            diag['near_cap']+=2*(p//B+1)
        assert raw==ref
        diag['source_abs']+=abs(raw*c)
        diag['raw']+=raw*c
    assert diag['sample_lo']<=Q*diag['raw']<=diag['sample_hi']
    assert diag['sample_hi']-diag['sample_lo']==diag['sample_round_cap']
    return dict(N=N,J=J,U=U,D=D,m=m,B=B,stats=diag,trace=trace)


def run(frozen,pulse,registers,crest):
    for ell in (181760,184599,184600,330000,500000,1000000):
        f=1<<(ell//2840)
        n=1<<ell
        assert prod([f]*2840)<=n and 117600000*(ell+2)*(ell+2)<=f
    return dict(Q=Q,rows=[trial(n,j,m,10,frozen,pulse,registers,crest)
        for n,j in [(30,15),(60,30),(90,30),(120,60),(210,105)] for m in (30,210)],
        scope="The grid applies to each shift on the same physical shell. Raw EFT-ON reassembles both endpoints before absolute values. OFF raw_abs splits endpoints, source_abs splits labels. Analytic grid readings have certified outward integer intervals scaled by Q. The small tests exercise identities only. The symbolic saving has separate scale hypotheses.")

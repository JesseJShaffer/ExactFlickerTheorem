"""Geometric difference on neighboring outer-axis labels, in exact rational turns."""
from collections import Counter
from math import isqrt
from gram_replay import first,axes


def wave(N,p,crest):
    X=N*N
    J=N//2
    m=N//3
    H=2*N-m
    visits=0
    for j in range(max(J,X//p)+1,min(N,(X+2*N)//p)+1):
        h=j*p-X
        visits+=(min(h,m)-max(0,h-H))*(crest(j)-crest(j-1))
    return visits


def probe(N,frozen,pulse,registers,crest):
    U=2*N
    root=isqrt(U)
    D=isqrt(isqrt(N))
    bank=frozen(root)
    S=list(axes(D,root,bank,pulse,registers))
    tot=Counter()
    sample={}
    period=120
    for (a,q,s),(t,r,w) in zip(S,S[1:]):
        if t>=2*a:
            continue
        hist=Counter()
        held=Counter()
        active=cor=allcor=diag=0
        for b in range(N//a+1,U//t+1):
            assert b>D and N<a*b<t*b<=U
            v=wave(N,a*b,crest)
            z=wave(N,t*b,crest)
            allcor+=s*w*v*z
            keep=max(q,r)<=first(b,bank,pulse)
            if keep:
                active+=1
                cor+=s*w*v*z
                diag+=v*v+z*z
            for x in (N*N+N//6,N*N+2*N-N//3+N//6):
                for h in (1,7,30):
                    numer=x*h*(t-a)
                    denom=30*a*t*b
                    k=period*numer//denom
                    assert numer*b==h*x*(t*b-a*b) and denom*b==30*(a*b)*(t*b)
                    u=k%period
                    hist[x,h,u]+=1
                    if keep:
                        held[x,h,u]+=1
                    if not sample and keep and v*z:
                        sample=dict(a=a,t=t,b=b,q=q,r=r,lpb=first(b,bank,pulse),x=x,h=h,
                                    numerator=numer,denominator=denom,sector=u,marks=[v,z])
        tot.update(pairs=1,kept=active,free=U//t-N//a,cross=2*cor,off_cross=2*allcor,diag=diag)
        for tag,histogram in (("free",hist),("kept",held)):
            for x,h,k in list(histogram):
                if k<period//2:
                    # Opposite sectors permit a chord error strictly below 7/period per matched pair.
                    tot[tag+str(h)]+=2*min(histogram[x,h,k],histogram[x,h,k+period//2])
    assert abs(tot["cross"])<=tot["diag"]
    assert all(tot[key+str(h)]<=2*tot[key] for key in ("free","kept") for h in (1,7,30))
    return dict(totals=tot,sample=sample)


def run(frozen,pulse,registers,crest):
    return dict(rows={n:probe(n,frozen,pulse,registers,crest) for n in [210,1000,2310,8192,30030,510510]},
        scope="Neighboring squarefree outer-axis products with ratio <2 at the fourth-root test cut. Cross terms include every shift on the j>N/2 carrier. Opposite bins at frequencies 1,7,30 measured at both mid-shift endpoints. Free omits the LPF rule. Kept applies it to both products. Bin counts diagnose phase spread only.")

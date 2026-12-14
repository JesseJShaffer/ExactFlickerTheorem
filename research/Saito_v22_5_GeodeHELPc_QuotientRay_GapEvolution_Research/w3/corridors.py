"""Deterministic source-only corridor planner and exact analytic safety budgets."""
from fractions import Fraction
from math import gcd,prod,isqrt
from collections import Counter
K=10**8
DELTAS=(2502,3002,3600,4200)
def primes(bound):
    out=[]
    for q in range(2,bound+1):
        if all(q%p for p in out if p*p<=q):out.append(q)
    return out
def exp_floor(x):
    term=s=Fraction(1);n=0
    while True:
        n+=1;term*=x/n;s+=term
        if n+2>x:
            upper=s+term*x/(n+1)/(1-x/(n+2))
            if s//1==upper//1:return s//1
def plan(delta):
    cap=exp_floor(Fraction(delta,20));M=1;ps=[]
    for q in primes(300):
        m=q*M
        if m>=10**75 or m*(K+1)>cap or m*(K+1)+5*delta>=2**256:break
        M=m;ps.append(q)
    assert len(str(M))>=45
    left=min(range(1,delta,2),key=lambda j:(abs(2*j-delta),j))
    right=delta-left
    live=list(range(-left+2,right,2));r0=0;mod=1;locks=[]
    for q in ps:
        hist=Counter(t%q for t in live)
        choices=[r for r in range(q) if r not in {(-left)%q,right%q}]
        phase=min(choices,key=lambda r:(-hist[r],r))
        r0+=mod*((-phase-r0)*pow(mod,-1,q)%q);mod*=q
        live=[t for t in live if t%q!=phase];locks.append((q,phase))
    assert mod==M and 0<=r0<M and gcd(r0-left,M)==gcd(r0+right,M)==1
    assert live==[t for t in range(-left+2,right,2) if gcd(r0+t,M)==1]
    true_max=(cap-r0+left)//M
    assert true_max>=K and r0+M-left>=2 and r0+M*K+5*delta<2**256
    live.sort(key=lambda t:(abs(t),t))
    return dict(delta=delta,K=K,L=left,R=right,M=M,r0=r0,max_admissible_k=true_max,
                merit20_max_left=cap,limbs=(r0+M*K+5*delta).bit_length()//64+int((r0+M*K+5*delta).bit_length()%64!=0),
                locks=locks,live_offsets=live)

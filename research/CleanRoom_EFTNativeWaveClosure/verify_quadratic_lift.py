#!/usr/bin/env python3
"""Four remaining labels, squared harmonic amplitudes and exact transmitted cost."""
from collections import Counter
from itertools import combinations,combinations_with_replacement
from math import factorial
import json
from verify_lifted_shadow import (HERE,source_bank,labels,signed_divisors,grid,factorial_ruler,
                                 prefix_data,pulse,defect)

def check_face(M,A,stats):
    d,c,b,a=A
    k=M-a
    assert 0<=d<=c<=b<=a<=M and sum(A)<=2*M
    def F(u,v):
        e=max(0,u+v-M)
        return e*e
    whole=M*M-sum(t*t for t in A)
    tri=whole+F(a,b)+F(a,c)+F(b,c)
    star=whole+F(a,b)+F(a,c)+F(a,d)
    if b+c>=M:
        assert tri==(2*M-a-b-c-d)*(2*M-a-b-c+d)>=0
        branch='triangle'
    elif d>=k:
        assert star==2*k*(2*M-sum(A))>=0
        branch='full_star'
    else:
        assert (k-b)*(k-b)-F(a,b)<=k*(M-b-c)
        assert (k-c)*(k-c)-F(a,c)<=(k-d)*(k-d)
        assert star>=k*(M-b-c)+2*(k-d)*d>=0
        branch='partial_star'
    assert whole+sum(F(u,v) for u,v in combinations(A,2))>=0
    stats[branch]+=1

def geometry(stats):
    for M in range(1,36):
        for A in combinations_with_replacement(range(M+1),4):
            if sum(A)<=M+M:
                check_face(M,A,stats)
    for h in list(range(2,40))+[48,64,104]:
        G=labels(h,factorial(h))
        def F(v):
            return G[v] if v<=h else 0
        for a,b,c in combinations_with_replacement(range(2,h+1),3):
            if a*b*c<h:
                continue
            d=max(c,(2*h*h-1)//(a*b*c)+1)
            A=(a,b,c,d)
            check_face(G[1],tuple(F(t) for t in reversed(A)),stats)
            assert all(F(r*s)+G[1]>=F(r)+F(s) for r,s in combinations(A,2))
            stats['quadratic_support']+=1

def trial(h,q,n,L,first,sign,stats):
    B=factorial(h) if h<=512 else h*h*h
    Z=h*B
    G=labels(h,B)
    u=n*n
    dc=off=cost=ac=0
    for d in range(1,h+1):
        v=G[d]*G[d]
        assert v*d<=2*h*Z*Z
        amp=v//d
        dc+=amp*sign[d]
        off+=amp*abs(sign[d])
        err=defect(q*d,L,n)
        ac+=sign[d]*amp*err
        cost+=d*v
    assert cost<=2*h*h*Z*Z
    assert 4*abs(ac)<=q*q*cost
    extra=0 if h<=512 else h
    # The raw DC bound is exact for factorial coefficients. On the other tapers
    # we check the inequality on the finite weights without inferring a theorem.
    assert dc<=2*(G[1]+extra)*Z+3*Z*Z
    assert 2*(u*dc+ac)<=u*(4*(G[1]+extra)*Z+7*Z*Z)
    stats['placed_moduli']+=h
    if h<=512:
        dual=0
        for m in range(1,h+1):
            x=m
            P=[]
            while x>1:
                p=first[x]
                if not P or P[-1]!=p:
                    P.append(p)
                assert pulse(p,x)
                x//=p
            V=sum(s*G[d] for d,s in signed_divisors(P,m))
            dual+=(Z//m-B)*V
        assert dc==dual
        stats['transpositions']+=1
    if n<=1500:
        actual=0
        for i in range(1,2*n):
            x=L+i
            if not pulse(q,x):
                continue
            t=x//q
            P=[]
            for p in range(2,h+1):
                if first[p]==p and pulse(p,t):
                    P.append(p)
            y=sum(s*G[d]*G[d] for d,s in signed_divisors(P,h))
            actual+=min(i,2*n-i)*q*y
        assert actual==u*dc+ac
        stats['direct_triangles']+=1
    return dict(q=q,h=h,scale=Z*Z,EFT_ON=dc,EFT_OFF=off,ac=ac,cap=q*q*cost,
                start=grid(L+1,max(n,2),q),prime=G[1]*G[1])

def run():
    stats=Counter()
    geometry(stats)
    bank=source_bank(265721)
    first,sign=prefix_data(265721,bank)
    for q in (2,3,5,7,11):
        for n in range(2*q,5*q+1):
            for L in range(n):
                trial(n//q,q,n,L,first,sign,stats)
                stats['origins']+=1
    out=[]
    for n in (30,91,210,511,512,2310,20887,30030,117091,510510,531441):
        cut=min(n//2,1<<((n.bit_length()+1)//2))
        pivots=sorted(set([2,3,5]+[max(p for p in bank if p<=cut)]))
        out.append(dict(N=n,ruler=factorial_ruler(n),reads=[trial(n//q,q,n,n*n,first,sign,stats)
            for q in pivots]))
    receipt=dict(all_checks_ok=True,shells=out,native_operator_receipts=stats,
        operators=dict(EFT_ON='Signed DC in the original cofactor lift with squared harmonic labels',
                       EFT_OFF='Absolute per-divisor DC on identical labels',
                       carrier='q times triangular sum of the cofactor shadow, lifted_pulse and phase_triangle_pulse',
                       scale='h factorial through h=512 then h cubed, integer labels, direct check on h through 512'))
    (HERE/'quadratic_lift_receipt.json').write_text(json.dumps(receipt,indent=2,sort_keys=True)+'\n')

if __name__=='__main__':
    run()


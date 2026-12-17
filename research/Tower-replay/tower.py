"""Endpoint-only Euler-factor summation. Pass the EFT root as argument."""
from pathlib import Path
from fractions import Fraction as Q
from math import isqrt,comb
from functools import lru_cache
from collections import Counter
from bisect import bisect_right
import sys,json
sys.path.insert(0,str(Path(sys.argv[1])/'research/LegendreHardeningLab_v364'))
from eft_set_spec import recursive_prime_wave_bank,grid_coord

def curve(x,k,a,b,c):
    w=b-a
    A=Q(2,2*w-1)-Q(1,w)
    B=Q(1,w)-Q(2,2*(c-b)-1)
    s=x-a
    return k+Q(s,w)+A*B*s*(w-s)/(A*s+B*(w-s))

def rulers(n,P):
    f=F=1
    while F*(f+1)<=n:f+=1;F*=f
    k=0;W=1
    while W*P[k]<=n:W*=P[k];k+=1
    fq=curve(n,f,F,F*(f+1),F*(f+1)*(f+2))
    pq=curve(n,k,W,W*P[k],W*P[k]*P[k+1])
    g=Q(1,F)-1
    assert int(fq)==f and int(pq)==k
    Y=n.bit_length()-1
    return dict(fLog=str(fq),pLog=str(pq),gLog=str(g),F=F,W=W,Y=Y,Z=n-2**Y,
                Foffset=n-F,Poffset=n-W,Gscaled=str(n*(1+g)),dyadic_fraction=str(Q(n-2**Y,2**Y)))

def case(n,width=None,deep=False):
    P=recursive_prime_wave_bank(n)
    r=rulers(n,P)
    A=width or r['W']
    assert 2<=A<=n
    frames=[('pin',n*n,A),('next',n*n+A,A),('whole',n*n,2*n)]
    if deep:
        F=r['F']
        frames += [('factorial',n*n,F),('factorial_next',n*n+F,F)]
    stat=Counter()
    # Source-side ordered divisor multiplicities tau_h, by prime power.
    levels=(1,2,4,8,16) if deep else (1,2,4,8)
    tau={m:[0]+[1]*n for m in levels}
    for p in P:
        pe=p;e=1
        while pe<=n:
            for v in range(pe,n+1,pe):
                for m in levels:
                    tau[m][v]=tau[m][v]*(m+e-1)//e
            pe*=p;e+=1
    prefix={}
    from itertools import accumulate
    for m in levels:prefix[m]=list(accumulate(tau[m]))
    @lru_cache(None)
    def D(m,x):
        if x<=n:return prefix[m][x]
        if m==1:return x
        a=isqrt(x);h=m//2
        stat['hyperbola_terms']+=a
        return 2*sum(tau[h][i]*D(h,x//i) for i in range(1,a+1))-prefix[h][a]**2
    def total(m,X):
        co=[(-1)**(e-1)*((m-1)*comb(m-1,e-1)-comb(m-1,e)) for e in range(1,m+1)]
        assert co[0]==0
        def descend(x,start):
            stat['correction_nodes']+=1
            stat['quotient_one']+=int(x==1)
            ans=D(m,x)
            for j in range(start,bisect_right(P,isqrt(x))):
                p=P[j];y=x//p
                for c in co[1:]:
                    y//=p
                    if not y:break
                    ans+=c*descend(y,j+1)
            return ans
        return descend(X,0)
    @lru_cache(None)
    def endpoint(X):
        # Sum r^j over 2..X. No factoring at the target.
        values=[]
        for m in levels[1:]:
            v=total(m,X)-1
            assert v%m==0
            values.append(v//m)
        guard=0
        for p in P:
            t=X//p//p
            while t:guard+=1;t//=p
        return values,guard
    out=[]
    for tag,L,w in frames:
        U=L+w
        assert n*n<=L<U<=(n+1)**2-1
        a,qa=endpoint(L);b,qb=endpoint(U)
        powers=[y-x for x,y in zip(a,b)];q=qb-qa
        s,t,u=powers[:3]
        C2=(t-s)//2;C3=(u-3*t+2*s)//6
        assert t==s+2*C2 and u==s+6*C2+6*C3
        Z=64*w-43*s+22*C2-6*C3-21*q
        assert Z==64*w-56*s+14*t-u-21*q
        d3=(Z*pow(21,-1,64))%64
        result=dict(tag=tag,frame=[L+1,U+1],width=w,phase=grid_coord(w,2,L+1)[:2],
                    powers=powers,guard=q,C2=C2,C3=C3,cubic=Z,residue64=d3)
        if deep:
            V=16*Z+16*21*q-(64*s-56*t+14*u-powers[3])-315*q
            d4=(V*pow(315,-1,1024))%1024
            assert d4%64==d3
            result.update(quartic=V,residue1024=d4)
        out.append(result)
    assert all(out[0]['powers'][j]+out[1]['powers'][j]==endpoint(n*n+2*A)[0][j]-endpoint(n*n)[0][j] for j in range(len(levels)-1))
    return dict(N=n,rulers=r,bank_size=len(P),source_ceiling=n,endpoint_count=endpoint.cache_info().misses,
                target_loops=0,target_label_queries=0,work=dict(stat),frames=out)

if __name__=='__main__':
    for n,w,deep in [(23,6,True),(29,6,True),(46,6,False),(92,6,False),(209,None,True),(210,None,True),(719,None,True),(720,None,True),(10000,None,False)]:
        print(json.dumps(case(n,w,deep)),flush=True)

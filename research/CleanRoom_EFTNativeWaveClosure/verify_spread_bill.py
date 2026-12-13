#!/usr/bin/env python3
"""Whole cofactor contrast and the moving terminal cutoff on the factorial ruler."""
from collections import Counter,defaultdict
from math import factorial,isqrt
import json
from verify_twin_taper import (HERE,source_bank,proper_flicker_rows,profile_from_flicker,
    labels,grid,pulse,signed_divisors,factorial_ruler,prefix_data,defect,payer)
from verify_tangent_cells import face,inverse

def controls(stats):
    for g in list(range(2,30))+[32,37]:
        h=g*g
        Z,l=payer(g)
        m=l[1][1]
        assert g*Z<=m or g<4
        for r in range(2,h+1):
            assert 8*g*h*(m-l[1][r])>=r*m
            for s in range(r,h+1):
                if r*s>8*g*h:
                    assert 8*g*h*(m-l[1][r]-l[1][s])>=r*m
                    stats['double_visible']+=1
        for p in [2,17,235711]:
            for n in [8*p*g*g*g,8*p*(g+1)*(g+1)*(g+1)-1]:
                for L in (n*n,n*n-1,n*n+n,2*n*n+189):
                    for table in [l[1]]:
                        v=sum(table[d]*sign[d]*(n*n+defect(p*d,L,n))//d for d in range(1,h+1))
                        assert v<=3*Z*n*n
                        stats['placed_bound']+=1
    for K in (64,512,4096,32768,1<<32):
        T=8*K*K
        n=T*T*T*T
        for p in [n//K+1,n//K+37,n//2,n]:
            u=n*n//p+1
            if p*u>n*n+2*n:
                continue
            assert u<=2*K*n and T*p>2*u
            stats['boundary']+=1

def late(n,K,t,pts,stats):
    xs=[(u,p) for u,p in pts if p*K>n]
    bad=defaultdict(list)
    level=width=covered=0
    for u,p in xs:
        assert n<u<=2*K*n
        a,b,c,d=face(p,u,t)
        if min(a,c)<3:
            f,j=(a,b) if a<3 else (c,d)
            assert abs(f*p-j*u)*t<=2*u
            if not j:
                assert t<8*K*K
            bad[f,j].append(u)
        elif u<level:
            i,j=a0*(p-p0)+b0*(u-u0),c0*(p-p0)+d0*(u-u0)
            assert abs(i)<=6*a0 and abs(j)<=6*c0
            assert inverse(i,j,(a0,b0,c0,d0))==(p-p0,u-u0)
            covered+=1
        else:
            level=u+a*c
            width+=a*c
            u0,p0,a0,b0,c0,d0=u,p,a,b,c,d
            covered+=1
    assert width<=2*K*n+t*t
    for (f,j),v in bad.items():
        if j:
            assert t*(v[-1]-v[0])<=16*K*n and t*len(v)<=34*K*n
    stats['placed_pairs']+=len(xs)
    return dict(K=K,pairs=len(xs),regular=covered,zero_axis=sum(len(v) for (f,j),v in bad.items() if not j))

def trial(n,W,bank,stats):
    L=n*n
    B=factorial(n) if n<=512 else n*n*n
    C=labels(n,B)
    C1=C[1]
    cache={}
    columns={}
    pts=[]
    gs=[v for v in (2,4,8,16,32) if 16*v*v*v<=n]
    cap=n//64
    for p in bank:
        if p>cap:
            break
        g=2
        while 8*p*(g+1)*(g+1)*(g+1)<=n:
            g+=1
        if g not in cache:
            cache[g]=payer(g)
        columns[p]=g
    sums={g:Counter() for g in gs}
    cks=Counter()
    examples={}
    for x,S in proper_flicker_rows(n,bank).items():
        pf=profile_from_flicker(x,S)
        w=min(x-L,L+2*n-x)
        k=sum(e for _,e in pf)
        if k==2:
            pts.append((x//S[0],S[0]))
        outer=pf[-1][0]>n
        D=sum(C[d]*s for d,s in signed_divisors(S,n))
        delta=defaultdict(int)
        for p,e in pf:
            if p>cap:
                break
            g=columns[p]
            h=g*g
            Z,(_,t,_)=cache[g]
            m=t[1]
            y=x//p
            vis=[r for r,j in pf if r<=h and (r!=p or j>1)]
            v=sum(t[d]*s for d,s in signed_divisors(vis,h))
            cks[p]+=w*v
            z=256*v
            if e>1 and p<=h:
                z+=t[p]*(256-1028*pulse(4,y//p))
            amt=(C1-C[p])*z//m
            if g>=8 and (k<=3 or (k==4 and not outer)):
                assert amt>=0
                if k<=3 or p==S[0]:
                    assert 256*D<=amt+256*(32*n+3)+1
                stats['low']+=1
            delta[g]+=amt
            if g>=8 and z<0 and 'negative' not in examples:
                examples['negative']=dict(x=x,grid=grid(x,W,p),g=g,visible=vis,profile=pf,
                    M=m,read=z,w=w,due=amt)
        for G,tally in sums.items():
            on=256*D-sum(v for g,v in delta.items() if g>=G)
            off=256*D
            islate=k==2 and S[0]*8*G*G*G>n
            if islate:
                tally['late']+=on*w
                continue
            for col,val in (('EFT_OFF',off),('EFT_ON',on)):
                tally[col]+=w*val
                tally['positive_'+col]+=w*max(0,val)
    for p,g in columns.items():
        Z,(_,t,_)=cache[g]
        assert p*cks[p]==sum(t[d]*sign[d]*(L+defect(p*d,L,n))//d for d in range(1,g*g+1))
        assert p*cks[p]<=3*Z*L
        stats['bills']+=1
    for G in gs:
        assert 8*G*G*G*min(columns)<=n
        mass=sum((C1-C[p])//p for p,g in columns.items() if G<=g<2*G)
        assert mass<=9*n*B
        stats['bands']+=1
    pts.sort()
    T=isqrt(isqrt(n))
    cuts=[late(n,8*G*G*G,T,pts,stats) for G in gs]
    return dict(N=n,W=W,ruler=factorial_ruler(n),scale=L*B*n*256,cuts=cuts,sums=sums,examples=examples)

if __name__=='__main__':
    stats=Counter()
    bank=source_bank(531441)
    _,sign=prefix_data(2000,bank)
    controls(stats)
    frames=json.loads((HERE/'rank_balance_receipt.json').read_text())['shells']
    tests=[trial(s['N'],s['W'],bank,stats) for s in frames if s['N']>=210]
    doc=dict(all_checks_ok=True,native_operator_receipts=stats,shells=tests,
        operators=dict(EFT_OFF='original taper, same late semiprimes excluded',
            EFT_ON='square and linear contrast on identical cofactor, second-hit top-up',
            normalization='factorial through 512 then cube at N, exact factorial on local reads. Floor at 1/256 tick for each payment.',
            diagnostics='G below 8 included for placement tests only. Physical small-scale triangles exclude the late semiprimes explicitly.'))
    (HERE/'spread_bill_receipt.json').write_text(json.dumps(doc,indent=2,sort_keys=True)+'\n')

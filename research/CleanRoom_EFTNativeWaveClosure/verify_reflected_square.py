#!/usr/bin/env python3
"""Calibrated difference of squares on the cofactor, paid from distinct lower pulses."""
from collections import Counter,defaultdict
from math import factorial
import json
from verify_lifted_shadow import (HERE,source_bank,proper_flicker_rows,profile_from_flicker,
    labels,grid,pulse,signed_divisors,factorial_ruler,prefix_data,defect)

def layer(h,B,first,mu,checks):
    G=labels(h,B)
    Z=B*h
    M=G[1]
    L=[0]*(h+1)
    DC=AC=0
    for d in range(1,h+1):
        L[d]=3*mu[d]*G[d]*(2*M-G[d])
        if d>1 and first[d]==d:
            A=M-G[d]
            L[d]-=Z*A
            assert 2*A>=Z
            assert 18*h*A*A>=d*M*M
            assert 64*h*A*(3*A-Z)>=3*d*M*M
            checks['slope']+=1
        DC-=(-L[d]*Z)//d
        AC+=abs(L[d])*d
    bound=4*64*64*h*h*DC+Z*AC
    if h>=128:
        assert bound<0
    checks['tiers']+=1
    return G,L,Z,bound

def geometry(checks,first,mu):
    out=[]
    for h in list(range(2,521))+[576,648,729,1024,1536,2310,4096,8192,16384]:
        G,L,Z,cost=layer(h,factorial(h) if h<=512 else h*h*h,first,mu,checks)
        if h in (64,100,110,120,127,128,150,256,512,1024):
            out.append([h,cost,12*64*64*h*h*Z*Z*Z])
        # Worst triangular phase is bounded without reading the destination.
        if h<=256:
            q=3
            n=64*q*h
            for origin in (0,n*n,n*n+1,n*n+n,2*n*n+5):
                val=sum(L[d]*(Z//d)*(n*n+defect(q*d,origin,n)) for d in range(1,h+1))
                assert 4*val<=q*q*cost
                checks['translated']+=1
    for m in (63,64,100,128,512,10000,100000000000):
        # 2^128 lower bound on h gives M >= 63.
        # Linear gain at most 1001/1000, square lower bound 31 M /16 - 13.
        assert 2*1001*m*48-1000*(93*m-624)<1000*15*(m-4)
        checks['budget']+=1
    return out

def run(n,W,bank,first,mu,checks):
    start=n*n
    B=factorial(n) if n<=512 else n*n*n
    T=labels(n,B)
    cuts={}
    buckets=defaultdict(Counter)
    samples={}
    cols=Counter()
    subset={}
    for q in bank:
        if 128*q>n:
            break
        h=n//(64*q)
        if h not in cuts:
            cuts[h]=layer(h,factorial(h) if h<=512 else h*h*h,first,mu,checks)
        G,L,Z,cost=cuts[h]
        subset[q]=cost<0
    for x,S in proper_flicker_rows(n,bank).items():
        pf=profile_from_flicker(x,S)
        k=sum(e for p,e in pf)
        wt=min(x-start,start+2*n-x)
        D=sum(s*T[d] for d,s in signed_divisors(S,n))
        r=S[0]
        early=k==2 and pf[-1][0]>n and subset.get(r,False)
        three=len(pf)==3 and k==3 and subset.get(r,False)
        group=('terminal' if early else 'three' if three else
               'late' if k==2 else 'repeated' if k>len(pf) else str(k))
        acc=buckets[group]
        naive=joint=0
        for q in S:
            if q not in subset:
                break
            if not subset[q]:
                continue
            h=n//(64*q)
            G,L,Z,cost=cuts[h]
            P=[p for p,e in pf if p<=h and (p!=q or e>1)]
            face=signed_divisors(P,h)
            M=G[1]
            amp=sum(s*G[d]*(2*M-G[d]) for d,s in face)
            tilt=sum(M-G[p] for p in P)
            v=3*amp-Z*tilt
            assert v==sum(L[d] for d,s in face)
            if k<=3:
                assert len(P)<=1 and v>=0
            m=T[1]-T[q]
            on=m*v//(3*M*M)
            off=m*amp//(M*M)
            cols[q]+=wt*v
            joint+=on
            naive+=off
            if wt and group not in samples:
                assert all(pulse(q*d,x) for d,s in face)
                samples[group]=dict(x=x,q=q,h=h,grid=grid(x,W,q),pf=pf,wt=wt,
                  visible=P,M=M,amp=amp,tilt=tilt,corrected=v)
            checks['physical_lifts']+=1
        if early:
            assert joint==D
            checks['terminal']+=1
        if three:
            assert D-joint<=32*n
            checks['three']+=1
        acc['rows']+=1
        acc['base']+=wt*D
        acc['EFT_ON']+=wt*(D-joint)
        acc['EFT_OFF']+=wt*(D-naive)
        acc['positive_on']+=wt*max(0,D-joint)
        acc['positive_off']+=wt*max(0,D-naive)
    for q,kept in subset.items():
        if not kept:
            continue
        G,L,Z,cost=cuts[n//(64*q)]
        val=sum(L[d]*((start+defect(q*d,start,n))//d) for d in range(1,len(G)))
        assert q*cols[q]==val and val<0
        checks['phase_columns']+=1
    total=Counter()
    for c in buckets.values():
        total.update(c)
    assert total['base']<=total['EFT_ON']
    return dict(N=n,W=W,ruler=factorial_ruler(n),scale=B*n*start,
                prefix=max((q for q in subset if subset[q]),default=0),
                kept=sum(subset.values()),tested=len(subset),total=total,groups=buckets,examples=samples)

if __name__=='__main__':
    checks=Counter()
    bank=source_bank(531441)
    first,mu=prefix_data(16384,bank)
    support=geometry(checks,first,mu)
    shells=json.loads((HERE/'rank_balance_receipt.json').read_text())['shells']
    runs=[run(s['N'],s['W'],bank,first,mu,checks) for s in shells if s['N']>=210]
    receipt=dict(all_checks_ok=True,native_operator_receipts=checks,shells=runs,
         cost_samples=support,operators=dict(EFT_ON='2 M times linear minus square minus one third the remaining prime bonds',
         EFT_OFF='Same lifted source selection, omit prime bonds',policy='Select by worst-phase DC plus absolute AC bound before seeing the destination',
         scale='N! and h! at own indices through 512, cubed indices above, one downward tick per calibrated read; DC rounded upward at each label.'))
    (HERE/'reflected_square_receipt.json').write_text(json.dumps(receipt,indent=2,sort_keys=True)+'\n')

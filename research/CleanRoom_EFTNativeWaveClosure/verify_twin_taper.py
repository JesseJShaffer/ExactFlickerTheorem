#!/usr/bin/env python3
"""Placed tandem cofactor rulers with a diminishing cubic-pulse correction."""
from collections import Counter,defaultdict
from math import factorial
import json
from verify_shared_strikes import (HERE,source_bank,proper_flicker_rows,profile_from_flicker,
    labels,grid,pulse,signed_divisors,factorial_ruler,prefix_data,defect)

def twin(g):
    h=g*g
    b=factorial(h)
    Z=b*h
    C=labels(h,b)
    G=labels(g,Z//g)+[0]*(h-g)
    return Z,C,G

def payer(g):
    Z,A,G=twin(g)
    return Z,[[g*a-c*b for a,b in zip(A,G)] for c in (0,g-1,g)]

def trial(n,W,bank,mu,stats):
    L=n*n
    B=factorial(n) if n<=512 else n*n*n
    C=labels(n,B)
    cols={}
    cache={}
    for p in bank:
        if p*64>n:
            break
        g=2
        while 8*p*(g+1)*(g+1)*(g+1)<=n:
            g+=1
        if g not in cache:
            cache[g]=payer(g)
        cols[p]=g
    bins=defaultdict(Counter)
    check=defaultdict(int)
    examples={}
    for x,S in proper_flicker_rows(n,bank).items():
        pf=profile_from_flicker(x,S)
        k=sum(e for p,e in pf)
        outer=pf[-1][0]>n
        w=min(x-L,L+2*n-x)
        D=sum(s*C[d] for d,s in signed_divisors(S,n))
        group=('out' if outer else 'in')+str(min(k,7))
        if k==2 and S[0] not in cols:
            group='late'
        TOT=[D*32]*4
        for p,depth in pf:
            if p not in cols:
                break
            y=x//p
            a=C[1]-C[p]
            g=cols[p]
            h=g*g
            Z,T=cache[g]
            vis=[r for r,j in pf if r<=h and (r!=p or j>1)]
            face=signed_divisors(vis,h)
            second=32-132*pulse(4,y//p) if depth>=2 and p<=h else 0
            charge=pulse(8,y)
            for i,t in enumerate(T):
                v=sum(t[d]*s for d,s in face)
                m=t[1]
                gap=t[p] if second else 0
                check[p,i]+=w*v
                gross=32*v+second*gap
                net=gross-32*charge*Z*(8*g if i==0 else 16 if i==1 else 8)
                if i==1:
                    TOT[3]-=a*gross//m
                    if k<=4 and (k<=3 or not outer):
                        assert net>=0 and charge==0 and second>=0
                        if k<=3 or p==S[0]:
                            assert a*net//m+32*(n*32+3)+1>=32*D,(x,p,k)
                        stats['low_shape']+=1
                    if k<=4 and outer:
                        stats['outer_nonnegative' if net>=0 else 'outer_negative']+=1
                TOT[i]-=a*net//m
        if w and group not in examples and S[0] in cols:
            examples[group]=dict(x=x,addr=grid(x,W,S[0]),factors=pf,weights=TOT,w=w,g=cols[S[0]])
        names=['EFT_OFF','EFT_ON','undamped','before_fee']
        c=bins[group]
        c['count']+=1
        for i,z in enumerate(TOT):
            c[names[i]]+=w*z
            c['positive_'+names[i]]+=w*max(z,0)
    for p,g in cols.items():
        Z,T=cache[g]
        for i,t in enumerate(T):
            due=sum(t[d]*mu[d]*((L+defect(d*p,L,n))//(d*p)) for d in range(1,g*g+1))
            assert check[p,i]==due
            fee=Z*(8*g if i==0 else 16 if i==1 else 8)*((L+defect(8*p,L,n))//(8*p))
            assert due<=fee
            stats['columns']+=1
    total=Counter()
    for c in bins.values():
        total.update(c)
    return dict(N=n,W=W,ruler=factorial_ruler(n),scale=L*B*n*32,groups=bins,total=total,examples=examples)

if __name__=='__main__':
    stats=Counter()
    bank=source_bank(531441)
    _,mu=prefix_data(2000,bank)
    frames=json.loads((HERE/'rank_balance_receipt.json').read_text())['shells']
    output=[trial(s['N'],s['W'],bank,mu,stats) for s in frames if s['N']>=210]
    doc=dict(all_checks_ok=True,native_operator_receipts=stats,shells=output,
        operators=dict(EFT_OFF='Use only the square of the cofactor rung as the taper length',
            EFT_ON='Subtract (1-1/g) times the linear rung on the same physical cofactor. Restore repeated pivots and charge the cubic 8 pulse.',
            undamped='Use the full linear rung instead',before_fee='Damped read before charging the cubic pulse',
            depth='7 includes all greater depths',scale='Local factorials, shell factorial through 512 and cube above, floor at 1/32 tick'))
    (HERE/'twin_taper_receipt.json').write_text(json.dumps(doc,indent=2,sort_keys=True)+'\n')

#!/usr/bin/env python3
"""Close a repeated triple at its second pulse. Test fallback q to 4q on the same rows."""
from collections import Counter,defaultdict
from math import factorial
import json
from verify_reflected_square import (HERE,source_bank,proper_flicker_rows,profile_from_flicker,
    labels,grid,pulse,signed_divisors,factorial_ruler,prefix_data,defect,layer)

def carry(n,L,d,k,stats):
    e=defect(d,L,n)
    t=defect(d*k,L,n)
    assert 4*abs(e)<=d*d and 4*abs(t)<=d*d*k*k and d*64<=n
    assert 256*(n*n+e)<=257*(n*n+t)
    stats['phase_bounds']+=1
    return (n*n+e)//d*256-(n*n+t)//(k*d)*(k*257)

def trial(n,W,bank,first,mu,stats):
    L=n*n
    B=factorial(n) if n<=512 else n*n*n
    C=labels(n,B)
    usable={}
    for p in bank:
        if p*128>n:
            break
        h=n//(64*p)
        G,V,Z,cost=layer(h,factorial(h) if h<=512 else h*h*h,first,mu,stats)
        if cost<0:
            usable[p]=(G,V,Z)
    tally=defaultdict(Counter)
    counters=Counter()
    A={}
    examples={}
    for x,S in proper_flicker_rows(n,bank).items():
        pf=profile_from_flicker(x,S)
        k=sum(e for p,e in pf)
        w=min(x-L,L+2*n-x)
        D=sum(s*C[d] for d,s in signed_divisors(S,n))
        main=second=fallback=0
        for p,e in pf:
            if p*64>n:
                break
            amt=C[1]-C[p]
            if p not in usable:
                z=256-k4*pulse(p*4,x)
                counters[(p,4)]+=w*z
                fallback+=amt*z
                if k<=3:
                    assert z==256
                continue
            G,V,Z=usable[p]
            M=G[1]
            h=n//(64*p)
            face=signed_divisors([r for r,j in pf if r<=h and (r!=p or j>1)],h)
            value=sum(V[d] for d,s in face)
            main+=amt*value//(3*M*M)
            if k<=3:
                assert value>=0
            if e>=2 and p<=h:
                d=p*p
                assert pulse(d,x)
                z=256-k2*pulse(d*2,x)
                counters[(d,2)]+=w*z
                A[p]=3*M*M-(V[1]+V[p])
                assert 0<=A[p]<=3*M*M
                second+=amt*A[p]*z//(3*M*M)
                if k==3:
                    assert z==256 and value+A[p]==3*M*M
                    stats['second_at_three']+=1
                    if 'square' not in examples:
                        examples['square']=dict(x=x,grid=grid(x,W,d),factors=pf,p=p,h=h,
                            w=w,original=D,first=value,missing=A[p],den=3*M*M)
        assert k>=2
        off=256*(D-main)
        on=off-second
        both=on-fallback
        group='same' if k==3 and len(pf)<3 else 'three' if k==3 else 'higher'
        if k==2:
            group='early' if S[0] in usable else ('extended' if 64*S[0]<=n else 'late')
        if group in ('early','extended'):
            assert both==0
            stats['paid_two']+=1
        if k==3 and S[0]*64<=n:
            assert both<=256*(32*n+3)+1
            stats['paid_three']+=1
        if k==3 and S[0] in usable:
            assert on<=256*(32*n+3)+1
            stats['base_three']+=1
        c=tally[group]
        c['rows']+=1
        for key,z in [('EFT_OFF',off),('EFT_ON',on),('extended',both)]:
            c[key]+=w*z
            c['positive_'+key]+=w*max(0,z)
        if group not in examples and w:
            examples[group]=dict(x=x,p=S[0],grid=grid(x,W,S[0]),factors=pf,w=w,
                start=off,square=second,late=fallback)
    for (d,k),v in counters.items():
        assert v==carry(n,L,d,k,stats)<=0
    total=Counter()
    for c in tally.values():
        total.update(c)
    return dict(N=n,W=W,ruler=factorial_ruler(n),cap=n//64,selected=sorted(usable),
                scale=L*B*n*256,groups=tally,total=total,examples=examples)

if __name__=='__main__':
    k4=257*4
    k2=257*2
    stats=Counter()
    for d in range(1,101):
        for k in (2,4):
            for n in (64*d,64*d+1,65*d-1):
                for L in range(k*d):
                    a=carry(n,L,d,k,stats)
                    assert a<=0
    bank=source_bank(531441)
    first,mu=prefix_data(16384,bank)
    frames=json.loads((HERE/'rank_balance_receipt.json').read_text())['shells']
    output=[trial(s['N'],s['W'],bank,first,mu,stats) for s in frames if s['N']>=210]
    receipt=dict(all_checks_ok=True,shells=output,native_operator_receipts=stats,
        operators=dict(EFT_OFF='Signed mirror without square completion',
        EFT_ON='Add the missing visible-pivot amplitude on the second pulse p times p',
        extended='Cover remaining p through N/64 by p and 4p',
        scale='N! and h! through 512 on each ruler, then own cube, one downward tick per main lift and one 256th tick per square lift.',
        evidence='Full placed prime profiles, distinct labels, repeats, and qd carry check over every activated source.'))
    (HERE/'quadratic_relay_receipt.json').write_text(json.dumps(receipt,indent=2,sort_keys=True)+'\n')

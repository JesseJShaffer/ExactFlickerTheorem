#!/usr/bin/env python3
"""Lifted cofactor read at a quintet, retaining the signed pair on each physical address."""
import json
from collections import Counter
from math import prod,factorial
from verify_lifted_shadow import (HERE,source_bank,proper_flicker_rows,profile_from_flicker,
    labels,grid,pulse,signed_divisors,factorial_ruler)

def mesh(stats):
    # Exact rational mesh, integer labels in nondecreasing order, no prime restriction.
    first={}
    for h in list(range(2,38))+[48,64,104]:
        G=labels(h,factorial(h))
        def F(v):
            return G[v] if v<=h else 0
        for a in range(2,h+1):
            for b in range(a,h+1):
                def J(d):
                    return F(d)-F(d*a)-F(d*b)+F(d*a*b)
                def S(d):
                    return F(d)*F(d)-F(d*a)*F(d*a)-F(d*b)*F(d*b)+F(d*a*b)*F(d*a*b)
                u=J(1)
                w=S(1)
                for c in range(b,h+1):
                    e=max(c,(2*h*h-1)//(a*b*c)+1)
                    assert c*e>h and J(c*e)==0
                    v=u-J(c)-J(e)
                    assert min(u,J(c),J(e))>=0
                    assert -v<=2*(F(1)-F(a))
                    assert -v<=F(c)+F(e)
                    if v<0 and 'signed' not in first:
                        first['signed']=[h,a,b,c,e,v]
                    if w<S(c)+S(e) and 'squared' not in first:
                        first['squared']=[h,a,b,c,e,w-S(c)-S(e)]
                    stats['mesh']+=1
    return first

def test(n,W,bank,stats):
    m=n.bit_length()
    L=n*n
    B=factorial(n) if n<=512 else n*n*n
    Z=B*n
    cut=min(n//2,1<<((m+1)//2))
    T=labels(n,B)
    table={q:labels(n//q,factorial(n//q) if n<=512 else B) for q in bank if q<=cut}
    out=Counter()
    samples={}
    for x,S in proper_flicker_rows(n,bank).items():
        if len(S)!=5 or prod(S)!=x:
            continue
        pf=profile_from_flicker(x,S)
        assert all(e==1 and pulse(p,x) for p,e in pf)
        w=min(x-L,L+2*n-x)
        D=sum(s*T[d] for d,s in signed_divisors(S,n))
        assert abs(D)<=4*Z+32*n
        out['rows']+=1
        net=D
        sq=D
        for q in S:
            if q>cut:
                break
            u=x//q
            a,b,c,e=[p for p in S if p!=q]
            h=n//q
            G=table[q]
            def F(d):
                return G[d] if d<=h else 0
            def J(d):
                return F(d)-F(d*a)-F(d*b)+F(d*a*b)
            assert q*u==x and a*b*c*e==u and c*e>h
            v=J(1)-J(c)-J(e)
            assert v==sum(s*F(d) for d,s in signed_divisors([a,b,c,e],h))
            sqv=sum(s*F(d)*F(d) for d,s in signed_divisors([a,b,c,e],h))
            assert min(J(1),J(c),J(e))>=-2*h
            assert -v<=2*(G[1]-F(a))+8*h
            assert -v<=F(c)+F(e)+6*h
            delta=T[1]-T[q]
            off=delta*(abs(J(1))+abs(J(c))+abs(J(e)))//G[1]
            on=delta*v//G[1]
            cur=delta*sqv//(G[1]*G[1])
            net-=on
            sq-=cur
            out['EFT_OFF']+=w*off
            out['EFT_ON']+=w*abs(on)
            out['loss']+=w*max(0,-on)
            out['linear_gain']+=w*max(0,on)
            out['square_loss']+=w*max(0,-cur)
            out['square_gain']+=w*max(0,cur)
            out['ticks']+=w
            k='squared_failure' if sqv<0 else ('linear_failure' if v<0 else 'gain')
            stats[k]+=1
            if k not in samples and w:
                direct=sum((G0//d-B0)*prod(1-p*pulse(p,u) for p in (a,b,c,e) if pulse(p,d))
                    for B0 in [factorial(h) if n<=512 else B] for G0 in [B0*h] for d in range(1,h+1))
                assert direct==v
                samples[k]=dict(x=x,grid=grid(x,W,q),h=h,q=q,profile=pf,weight=w,
                           cells=[J(1),J(c),J(e)],v=v,squared=sqv,prime=G[1])
                stats['direct_conductor']+=1
        out['D']+=w*D
        out['net']+=w*net
        out['positive']+=w*max(0,net)
        out['squared']+=w*sq
        out['square_positive']+=w*max(0,sq)
    assert out['EFT_ON']<=out['EFT_OFF']+out['ticks']
    stats['quintets']+=out['rows']
    return dict(N=n,W=W,cut=cut,scale=Z*L,triangle=out,examples=samples,ruler=factorial_ruler(n))

if __name__=='__main__':
    stats=Counter()
    first=mesh(stats)
    S=json.loads((HERE/'rank_balance_receipt.json').read_text())['shells']
    bank=source_bank(max(s['N'] for s in S))
    result=[test(s['N'],s['W'],bank,stats) for s in S]
    receipt=dict(all_checks_ok=True,shells=result,native_operator_receipts=stats,relaxed_examples=first,
        operators=dict(EFT_ON='Signed dualBond triple after lifting one of the five distinct prime strikes',
          EFT_OFF='Absolute values on the same three cells before the subtraction',
          squared='Experimental squared labels with same prime calibration, no supply assumption',
          scale='Factorial through 512, N cubed above. One tick floor on each lift, h ticks per large-shell cofactor label.'))
    (HERE/'quintet_crossing_receipt.json').write_text(json.dumps(receipt,indent=2,sort_keys=True)+'\n')


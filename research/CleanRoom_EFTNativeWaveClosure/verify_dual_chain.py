#!/usr/bin/env python3
"""Flicker, signed layers and the full factorial-chain budget."""
from collections import Counter
from itertools import permutations
from math import comb,factorial
import json
from verify_harmonic_pivots import (HERE,pulse,grid,factorial_ruler,
    source_bank,proper_flicker_rows,profile_from_flicker)
from verify_rotor_extended_pairs import divisor_rotor_labels

def replay(s,old,bank,stats):
    n=s['N']
    Z=s['Z']
    B=Z//n
    err=0 if n<=512 else n
    C=[0]+[d*sum(Z//r-B for r in range(d,n+1,d)) for d in range(1,n+1)]
    def G(d):
        return C[d] if d<=n else 0
    measure=Counter(EFT_ON=0,EFT_OFF=0,signed=0,tight=0,odd=0)
    samples={}
    for x,S in proper_flicker_rows(n,bank).items():
        j=len(S)
        if j<6:
            continue
        pf=profile_from_flicker(x,S)
        if pf[-1][0]>n:
            continue
        q,r=S[:2]
        T=S[2:]
        b=len(T)
        def A(d):
            return G(d)-G(d*q)
        V={d:(k,A(d)-A(r*d)) for d,k in divisor_rotor_labels(tuple(T))}
        layers=[comb(b,i) for i in range(b+1)]
        peak=max(layers[::2])
        by_chain=sum(factorial(i)*factorial(b-i)*v for i,v in V.values())
        plus=sum(v for k,v in V.values() if k%2==0)
        minus=sum(v for k,v in V.values() if k%2)
        assert plus-minus==sum((1-2*(k%2))*G(d) for d,k in divisor_rotor_labels(tuple(S)))
        assert by_chain<=factorial(b)*(A(1)+(4*b+6)*err)
        assert plus<=peak*(A(1)+(4*b+6)*err)+(2<<b)*err
        # Keep the excess from the odd faces and from the first stride.
        gain=sum(peak*factorial(i)*factorial(b-i)*v for i,v in V.values() if i%2)
        skip=factorial(b-1)*sum(A(r)-A(p) for p in T)
        tight=peak*(factorial(b)*A(1)-skip)-gain-factorial(b)*minus
        assert tight+factorial(b)*(peak*(4*b+12)+(2<<b))*err>=factorial(b)*(plus-minus)
        weight=min(x-n*n,n*n+2*n-x)
        F=factorial(12)
        assert b<=12
        measure['EFT_OFF']+=weight*peak*A(1)
        measure['odd']+=weight*minus
        measure['EFT_ON']+=weight*(peak*A(1)-minus)
        measure['signed']+=weight*(plus-minus)
        measure['tight']+=weight*tight*(F//factorial(b))
        stats['rows']+=1
        if str(j) not in samples:
            check=0
            for order in permutations(T):
                d=1
                single=0
                for p in order:
                    assert A(p*d)<=A(r*d)+4*err
                    single+=V[d][1]
                    d*=p
                single+=V[d][1]
                assert single<=A(1)+(4*b+6)*err
                check+=single
                stats['explicit_orders']+=1
            assert check==by_chain and pulse(q*r,x)
            samples[str(j)]=dict(x=x,profile=pf,grid=grid(x,s['W'],q*r),chain_ticks=by_chain,
                peak=peak,raw=plus-minus,raw_even=plus,odd=minus,first=A(1))
    assert measure['EFT_OFF']==old['measurements'].get('EFT_ON',0)
    assert measure['signed']==old['measurements'].get('signed',0)
    assert measure['EFT_ON']==measure['EFT_OFF']-measure['odd']
    stats['shells']+=1
    return dict(N=n,W=s['W'],ruler=factorial_ruler(n),scale=s['scale'],measurements=measure,examples=samples)

if __name__=='__main__':
    src=json.loads((HERE/'rank_balance_receipt.json').read_text())['shells']
    ref=json.loads((HERE/'dual_split_receipt.json').read_text())['shells']
    bank=source_bank(max(s['N'] for s in src))
    stats=Counter()
    rows=[replay(s,t,bank,stats) for s,t in zip(src,ref,strict=True)]
    report=dict(all_checks_ok=True,native_operator_receipts=stats,shells=rows,
        operators=dict(EFT_ON='Factorial chain cap retaining the negative contributions on each physical address',
         EFT_OFF='Same peak with the negative contributions discarded',
         scale='N! through 512, N cubed above. Up to N ticks per label above 512. tight includes an extra factor of 12!',
         address='Generated rays through N, physical valuation readback at x. Grid at q*r, chain equality by all permutations on a row per rank and shell.'))
    (HERE/'dual_chain_receipt.json').write_text(json.dumps(report,sort_keys=True,indent=2)+'\n')

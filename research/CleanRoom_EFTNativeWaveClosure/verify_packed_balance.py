#!/usr/bin/env python3
"""Resolve the residual by physical sign, owner depth and crossing location."""
from collections import Counter,defaultdict
from math import prod
import json
from verify_harmonic_pivots import (HERE,pulse,grid,prefix_waves,factorial_ruler,
    source_bank,proper_flicker_rows,profile_from_flicker,signed_divisors)

def replay(s,old,bank,waves,stats):
    n=s['N']
    L=n*n
    Z=s['Z']
    B=Z//n
    W=max(w for w in waves if w<=n)
    assert W==s['W']
    C=[0]+[d*sum(Z//r-B for r in range(d,n+1,d)) for d in range(1,n+1)]
    H=proper_flicker_rows(n,bank)
    bal={J:Counter() for J in (5,13)}
    split={J:Counter() for J in bal}
    samples={}
    rails=defaultdict(Counter)
    for x,S in H.items():
        pf=profile_from_flicker(x,S)
        j=len(pf)
        q=pf[0][0]
        g=pf[-1][0]
        rad=prod(p for p,v in pf)
        root=prod(p for p,v in pf for _ in range(v//2))
        assert pulse(q,x) and pulse(rad,x) and pulse(root*root,x)
        h=min(x-L,L+2*n-x)
        semi=(len(pf)==2 and root==1)
        multi=g>n and len(S)>=2
        base=1<<(2*j+17)
        terminal=semi and (q<=s['Q'] or q>s['Y'])
        signed=ab=0
        for d,sgn in signed_divisors(S[1:],n):
            a=C[d]-(C[q*d] if q*d<=n else 0)
            signed+=sgn*a
            ab+=abs(a)
        assert signed==sum(sgn*C[d] for d,sgn in signed_divisors(S,n))
        for J,t in bal.items():
            low=j<=J and (root>1 or q<=s['A'] or j%2==1 or j==4)
            paid=low or terminal or root>base or multi
            pay=max(signed,0) if paid else 0
            ret=signed-pay
            t['EFT_ON']+=h*ret
            t['EFT_OFF']+=h*(ab-pay)
            t['positive']+=h*max(0,ret)
            t['payment']+=h*pay
            t['exterior_gain']+=h*pay*int(multi and not low)
            if ret>0:
                if g>n:
                    assert semi and s['Q']<q<=s['Y']
                    key='terminal'
                else:
                    assert j>=6 and x<=base*base*rad
                    if j<=J:
                        assert root==1 and j%2==0 and q>s['A']
                    key='inside_'+str(j)
                stats['positive_shape']+=1
            elif ret<0:
                key='credit_'+('repeated' if root>1 else str(j))
            else:
                continue
            split[J][key]+=h*ret
            if J==13:
                rails[key][str((x%12,sum(e for p,e in pf)%4))]+=h*ret
                if key not in samples:
                    samples[key]=dict(x=x,profile=pf,grid=grid(x,W,q),ticks=ret)
    mean=B*(n-1)*L
    E=min(B*(29*n*L+468*L),72*B*n*(L-1))
    for J,t in bal.items():
        assert t['EFT_ON']==sum(split[J].values())
        assert t['positive']==sum(v for v in split[J].values() if v>0)
        assert t['EFT_OFF']>=t['positive']>=t['EFT_ON']
        assert t['exterior_gain']==old['extra_positive'].get(str(J),0)
        t['finite_floor_864']=864*(mean-t['EFT_ON']-t['payment'])-E
        assert 0<t['finite_floor_864']<=864*s['actual_prime_mass']
        stats['finite_signed']+=1
        stats['finite_abs']+=int(864*(mean-t['EFT_OFF']-t['payment'])>E)
    assert s['EFT_ON']==bal[13]['EFT_ON']+bal[13]['exterior_gain']
    assert all(sum(rails[k].values())==v for k,v in split[13].items())
    stats['shells']+=1
    stats['replayed_composites']+=len(H)
    stats['addressed_examples']+=len(samples)
    print(n,{k:v*1000000//s['scale'] for k,v in sorted(split[13].items()) if v>0},flush=True)
    return dict(N=n,W=W,ruler=factorial_ruler(n),scale=s['scale'],A=s['A'],Q=s['Q'],Y=s['Y'],
        comparison=bal,residual=split,rails13=rails,examples=samples)

def main():
    st=Counter()
    a=json.loads((HERE/'rank_balance_receipt.json').read_text())['shells']
    b=json.loads((HERE/'packed_support_receipt.json').read_text())['shells']
    bank=source_bank(max(s['N'] for s in a))
    waves=prefix_waves()
    rows=[replay(s,t,bank,waves,st) for s,t in zip(a,b,strict=True)]
    out=dict(all_checks_ok=True,native_operator_receipts=st,
        operators=dict(scope='finite measured payments at prior cutoffs, B=N! through 512 then B=N cubed',
         EFT_ON='packed_positive_shape. Preserve all negative charges, remove the measured positive union once',
         EFT_OFF='absolute LPF bonds, identical physical union and measured payment',
         grid='prime rays through N with depths, exact quotient, same-address signed full conductor, rails keyed by x mod 12 and total depth mod 4'),
        shells=rows)
    (HERE/'packed_balance_receipt.json').write_text(json.dumps(out,sort_keys=True,indent=2)+'\n')

if __name__=='__main__':
    main()

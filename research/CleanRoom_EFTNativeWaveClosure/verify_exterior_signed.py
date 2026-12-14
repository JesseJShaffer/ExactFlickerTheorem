#!/usr/bin/env python3
"""Directed natural log residual over every contained primorial-length clip."""
from collections import Counter
from math import prod
import json
from verify_exterior_diagonal import (HERE, S, tick, source_bank, coefficients, pulse, grid,
            proper_flicker_rows, profile_from_flicker, profile, exact_species, CHARTS)
from verify_smoothed_shadow_pairing import log_ratio
from verify_euler_head import root_floor

LOW,HIGH=log_ratio(2,1)


def geometric_guard(n,counts):
    z=root_floor(n,18)
    r=root_floor(prod([n]*19),18)
    h=root_floor(prod([n]*7),9)//192
    assert h>=1 and prod([192*h]*9)<=prod([n]*7)
    assert 96*h*z*z*z*(r+1)<=n*n
    counts['power_support']+=1
    return [z,r,h]


def check(frame,bank,counts):
    n=frame['N']
    L=n*n
    H=frame['H']
    W=frame['W']
    U=L+2*n
    raw=proper_flicker_rows(n,bank)
    outer=[]
    for x,labs in raw.items():
        f=profile_from_flicker(x,labs)
        b,e=f[-1]
        if b<=n:
            continue
        v=x//b
        assert pulse(b,x) and e==1 and 1<v<=n
        outer.append((x,v,b,tick(b,96)))
    counts['composite_terminal_rows']+=len(outer)
    results=[]
    for chart,history in zip(CHARTS,frame['tests'],strict=True):
        z,r,V=history['Z'],history['R'],history['V']
        den,c=coefficients(z,bank,counts)
        w=[0]*(V+1)
        for d,s in c.items():
            for j in range(1,V//d+1):
                v=d*j
                assert pulse(d,v)
                w[v]-=s
        assert w[1]==-den and not any(w[2:z+1])
        lower=[0]*(2*n)
        upper=[0]*(2*n)
        direct=0
        samples={}
        for x,v,b,t in outer:
            if b<=r or v<=z:
                continue
            g=w[v]
            direct+=g*t
            l,u=(t-1)*LOW,t*HIGH
            if g<0:
                l,u=u,l
            lower[x-L-1]=g*l
            upper[x-L-1]=g*u
            key='negative' if g<0 else 'positive'
            if g and key not in samples:
                f=profile(x,bank)
                assert f[-1][0]==b and g==-sum(s*pulse(d,v) for d,s in c.items())
                samples[key]=dict(x=x,v=v,b=b,weight=[g,den],profile=f,
                                  species=exact_species(f),grid=grid(x,W,b))
        assert direct*S//(96*den*2*n)==history['long']
        al=sum(lower[:H])
        au=sum(upper[:H])
        lo=hi=cur=0
        positive=0
        best=worst=None
        ceiling=None
        for i in range(2*n-H+1):
            if i:
                al+=lower[i+H-1]-lower[i-1]
                au+=upper[i+H-1]-upper[i-1]
            p=al//(96*den*H)
            q=-(-au//(96*den*H))
            assert p<=q
            positive+=int(p>0)
            B=L+H+i
            V0=B//(r+1)
            if cur==0:
                cur=z
            while cur<V0:
                cur+=1
                lo+=w[cur]*S//(den*cur)
                hi-=(-w[cur]*S)//(den*cur)
            assert cur==V0
            if V0>=96*z*z*z:
                assert hi>=lo>=S//2
                counts['half_applicable']+=1
            lower_error=p-hi
            upper_error=q-lo
            if worst is None or lower_error<worst[0]:
                worst=[lower_error,i,V0]
            if best is None or lower_error>best[0]:
                best=[lower_error,i,V0]
            ceiling=upper_error if ceiling is None else max(ceiling,upper_error)
        assert cur==V
        counts['physical_shift_checks']+=history['clips']
        counts['positive_lower']+=positive
        results.append(dict(chart=chart,Z=z,R=r,H=H,shifts=history['clips'],
            positive_lower=positive,min_error_lower=worst,max_error_lower=best,
            max_error_upper=ceiling,addressed=samples,
            EFT_ON=[sum(lower)//(den*96*2*n),-(-sum(upper)//(den*96*2*n))],
            EFT_OFF=-(-sum(max(abs(a),abs(b)) for a,b in zip(lower,upper))//(den*96*2*n))))
    return dict(N=n,ruler=frame['ruler'],W=W,results=results)


def main():
    counts=Counter()
    guards=[geometric_guard(n,counts) for n in (*range(1024,1125),510510,1<<180,1<<360)]
    src=json.loads((HERE/'exterior_diagonal_receipt.json').read_text())
    selected=[f for f in src['frames'] if f['N'] in (512,2310,20887,510510)]
    assert len(selected)==4
    bank=source_bank(max(f['N'] for f in selected))
    frames=[check(f,bank,counts) for f in selected]
    obj=dict(all_checks_ok=True,frames=frames,ticks=S,log_two=[LOW,HIGH],
        last_guards=guards[-3:],native_operator_receipts=counts,
        operator_map=dict(lean=['dyadic_terminal_window','dyadic_harmonic_credit',
                               'dyadic_harmonic_half','dyadic_balanced_mass'],
             on='Two-sided signed prime-terminal mass using directed log brackets',
             off='Absolute prime-terminal mass with the identical cuts',
             error='Normalized signed log-mass minus reciprocal reference. Offset zero at first clip.'))
    (HERE/'exterior_signed_receipt.json').write_text(json.dumps(obj,indent=1,sort_keys=True)+'\n')
    print(counts)


if __name__=='__main__':
    main()


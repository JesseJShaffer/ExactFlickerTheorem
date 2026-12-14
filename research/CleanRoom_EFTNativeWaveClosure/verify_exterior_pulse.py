#!/usr/bin/env python3
"""Select exterior prime terminals by matching proper source charges on x and v."""
from collections import Counter
import json
from verify_exterior_diagonal import (HERE, S, tick, source_bank, coefficients, pulse, grid,
    proper_flicker_rows, profile, exact_species, CHARTS)


def proper_charges(x,src,ticks):
    # Read only the proper prime bank of x. Exhaust the local powers.
    depth=charge=0
    for p in src:
        e=0
        while pulse(p,x):
            x//=p
            e+=1
        assert e>0
        depth+=e
        charge+=ticks[p]*e
    return depth,charge,len(src)


def test(f,selected,bank,cnt):
    n,W=f['N'],f['W']
    L=n*n
    U=L+2*n
    s=f['tests'][selected]
    z,r,V=s['Z'],s['R'],s['V']
    k=3
    table={p:tick(p,k) for p in bank if p<=n}
    raw=proper_flicker_rows(n,bank)
    data=[None]*(2*n)
    for x,src in raw.items():
        data[x-L-1]=proper_charges(x,src,table)
    den,c=coefficients(z,bank,cnt)
    count=lost=pos=neg=miss=rows=0
    samples={}
    for v in range(z+1,V+1):
        w=-sum(fee*pulse(d,v) for d,fee in c.items())
        pv=profile(v,bank)
        depth=sum(e for p,e in pv)
        fee=sum(e*table[p] for p,e in pv)
        for b in range(max(r,L//v)+1,U//v+1):
            x=v*b
            assert L<x<=U and b>r and pulse(v,x)
            a,g,h=data[x-L-1]
            assert a>=depth and g>=fee and h>=len(pv)
            on=a==depth
            off=h==len(pv)
            assert on==(g==fee) and (not on or off)
            rows+=1
            if n<=2310 or v<z+5:
                assert on==all(not pulse(p,b) for p in raw[x] if p*p<=b)
                cnt['independent_source_controls']+=1
            if not off:
                continue
            value=w*tick(b,96)
            if on:
                count+=1
                pos+=max(0,value)
                neg+=max(0,-value)
                name='selected'
            else:
                lost+=1
                miss+=value
                name='distinct_only'
            if name not in samples and w:
                fs=profile(x,bank)
                assert (fs[-1][0]==b)==on
                samples[name]=dict(x=x,b=b,v=v,depths=[a,depth],charges=[g,fee],
                    grid=grid(x,W,v),profile=fs,species=exact_species(fs),weight=[w,den])
    def normalized(a):
        return a*S//(den*96*2*n)
    assert normalized(pos-neg)==s['long']
    cnt['crossing_rows']+=rows
    cnt['charge_selected']+=count
    cnt['distinct_only_extra']+=lost
    return dict(N=n,W=W,ruler=f['ruler'],Z=z,R=r,V=V,k=k,rows=rows,selected=count,extra=lost,
          EFT_ON=normalized(pos-neg),EFT_OFF=normalized(pos-neg+miss),addressed=samples)


def main():
    src=json.loads((HERE/'exterior_diagonal_receipt.json').read_text())
    selected=CHARTS.index(((1,18),(1,18)))
    frames=[f for f in src['frames'] if f['N'] in (512,2310,20887,510510)]
    bank=source_bank(max(f['N'] for f in frames))
    cnt=Counter()
    rows=[test(f,selected,bank,cnt) for f in frames]
    obj=dict(all_checks_ok=True,frames=rows,native_operator_receipts=cnt,ticks=S,
          operator_map=dict(lean=['exterior_proper_support','proper_charge_terminal_iff',
                                  'dyadic_flicker_recovery'],
             on='Full proper multiplicity at k zero and three independently',
             off='Distinct source count ignoring repeated powers',
             scale='Signed binary terminal tick sum divided by precision 96 and full shell length'))
    (HERE/'exterior_pulse_receipt.json').write_text(json.dumps(obj,indent=1,sort_keys=True)+'\n')
    print(cnt)


if __name__=='__main__':
    main()


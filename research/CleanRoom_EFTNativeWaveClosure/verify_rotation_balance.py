#!/usr/bin/env python3
"""Replay simultaneous small/large cuts with address-level sign checks on every shift."""
from collections import Counter
from math import factorial
import json
from verify_harmonic_pivots import (source_bank,proper_flicker_rows,profile_from_flicker,
    pulse,signed_divisors,times,grid,HERE)

def replay(row,rot,bank,stat):
    n=row['N']
    z=row['scale']//(n*n)
    B=factorial(n) if n<=512 else times(n,3)
    assert B*n==z
    L=n*n
    y=n//2
    head=row['cuts'][0]['Q']
    assert head<=y and row['cuts'][0]['threshold_per_1000']==721
    marks=[0]*(2*n+1)
    rows=proper_flicker_rows(n,bank)
    unit=sum(z//j-B for j in range(1,n+1))
    picked=0
    old_signed=old_low=0
    example=None
    val=[0]+[d*sum(z//j-B for j in range(d,n+1,d)) for d in range(1,n+1)]
    assert val[1]==unit
    first=0
    for x,S in rows.items():
        prof=profile_from_flicker(x,S)
        rank=len(prof)
        q=S[0]
        i=x-L
        weight=min(i,2*n-i)
        v=sum(s*val[d] for d,s in signed_divisors(S,n))
        sf=all(e==1 for p,e in prof)
        low=sf and (rank==4 or (3<=rank<=13 and rank%2==1))
        terminal=rank==2 and sf
        assert terminal==(len(S)==1 and not pulse(q,x//q))
        if low or (terminal and q<=head):
            old_low+=weight*max(0,v)
        old_signed+=weight*v
        if not terminal or q<=y:
            continue
        u=x//q
        assert pulse(q,x) and n<u and prof==[(q,1),(u,1)] and not low
        assert 0<=v==unit-q*(z//q-B)
        marks[i]=v
        first+=int(i<=n)
        picked+=weight*v
        if not example:
            example=dict(x=x,q=q,grid=grid(x,row['W'],q),weight=weight,read=v)
        stat['late_semiprimes']+=1
    assert row['signed']==old_signed
    retained=old_signed-old_low
    assert retained==row['cuts'][0]['retained_ON']
    if rot:
        assert first==rot['terminals']
    clipped=sum(marks[1:n+1])
    mass=opt=wins=0
    lo=hi=clipped
    for i in range(n):
        if i:
            clipped+=marks[n+i]-marks[i]
        lo=min(lo,clipped)
        hi=max(hi,clipped)
        mass+=clipped
        advantage=1000*clipped-8*z*n
        opt+=max(0,advantage)
        wins+=int(advantage>0)
    assert mass==picked
    scale=row['scale']
    off=721*scale-1000*retained
    fixed=713*scale-1000*(retained-mass)
    assert off+opt>=max(off,fixed)
    stat['complete_shifts']+=n
    stat['physical_addresses']+=2*n
    print(n,wins,mass*1000000//scale,(off+opt)//(1000*z*n),flush=True)
    return dict(N=n,W=row['W'],ruler=row['ruler'],scale=scale,Q=head,Y=y,late_mass=mass,
       retained_after=retained-mass,extra_price_1000=8,OFF=off,fixed=fixed,ON=off+opt,
       late_clip_min=lo,late_clip_max=hi,example=example,choosing_late=wins)

def main():
    old=json.loads((HERE/'terminal_balance_receipt.json').read_text())
    rot=json.loads((HERE/'rotation_band_receipt.json').read_text())
    assert old['all_checks_ok'] and rot['all_checks_ok']
    table={r['N']:r for r in rot['shells']}
    stat=Counter()
    bank=source_bank(max(r['N'] for r in old['shells']))
    data=[replay(row,table.get(row['N']),bank,stat) for row in old['shells'] if row['N']>=6]
    out=dict(native_operator_receipts=stat,all_checks_ok=True,shells=data,
        operators=dict(EFT_ON='Per-shift maximum of two signed floors',EFT_OFF='Keep small cut only on same rows',
        scope='Sensitivity below proof onset. Y=N//2 (one octave), Q=floor twelfth root. The 8/1000 price is hypothetical here.',
        calibration='B=N! through 512, then N cubed, integer downward weights. Scores scaled by 1000*scale.'))
    (HERE/'rotation_balance_receipt.json').write_text(json.dumps(out,indent=2,sort_keys=True)+'\n')
if __name__=='__main__':
    main()

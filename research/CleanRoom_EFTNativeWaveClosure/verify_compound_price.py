#!/usr/bin/env python3
"""Check compound square credit, first live rank and exterior budget."""
from collections import Counter
from math import isqrt,prod
import json
from verify_harmonic_pivots import HERE,times,pulse,grid,factorial_ruler,source_bank,profile_from_flicker

def main():
    data=json.loads((HERE/'packed_support_receipt.json').read_text())
    assert data['all_checks_ok']
    st=Counter()
    witnesses=[]
    for j in range(1,10001):
        # Scale P'_j-P'_(j+1) by 2^(j+18).
        assert 32*(4*j+44)-16*(4*j+48)==32*(2*j+20)
        assert 12*(2*j+20)+4*(2*j+17)<=16*(2*j+20)
        st['telescopes']+=1
    assert 1000*16*48 < 3*(1<<18)
    M=4096
    b=1000000000000
    assert 10000*(2*b+2*M*M*(2*M+1))<=6*M*b
    assert 50+30+6<90
    bank=source_bank(50000)
    for j in (2,3,4,5,6):
        front=1<<(2*j+17)
        a=next(p for p in bank if p*p>front)
        b=next(p for p in bank if p>a)
        w=a*b
        # Odd cofactor changes the row off the perfect-square seam.
        if j==2:
            core=a
        else:
            core=prod(bank[:j-2])
        x=core*w*w
        n=isqrt(x)
        W=30030
        assert n*n<x<=n*n+2*n
        factors=profile_from_flicker(x,[p for p in bank if pulse(p,x)])
        assert all(p<=n for p,e in factors)
        assert len(factors)==j and pulse(w*w,x) and w>front
        assert not any(p>front and e>=2 for p,e in factors)
        witnesses.append(dict(N=n,x=x,profile=factors,base=w,cut=front,W=W,
            grid=grid(x,W,w*w),ruler=factorial_ruler(n),EFT_ON=1,EFT_OFF=0))
        st['compound_witnesses']+=1
    finite=[]
    for row in data['shells']:
        n=row['N']
        for key,e in row['examples'].items():
            P=e['P']
            assert (P>n)==(key=='exterior')
            assert e['R']<=n and e['joint_grid']==list(grid(e['x'],row['W'],e['R']))
            st['readdressed']+=1
        amounts=row['charges']
        on=amounts.get('EFT_ON',0)
        off=amounts.get('EFT_OFF',0)
        assert off>=on>=abs(amounts.get('signed',0))
        nscale=row['scale']
        finite.append(dict(N=n,scale=nscale,EFT_ON=on,EFT_OFF=off))
        st['ON_better']+=int(off>on)
    obj=dict(all_checks_ok=True,native_operator_receipts=st,
        operators=dict(exterior='EFT_ON keeps signed same-address bonds before absolute value, EFT_OFF drops signs first',
         compound='EFT_ON all square bases vs EFT_OFF repeated prime bases only. Constructed hits are outside the large-scale assumption',
         price='expensive high marks with least hit above the threshold use rep_height_shell. Other high marks use combined square pulses',
         limits='positive costs per 10000: 50 base, 30 all square, 6 exterior. Upper bound 90. The finite tests use measured ticks.'),
        witnesses=witnesses,finite=finite)
    (HERE/'compound_price_receipt.json').write_text(json.dumps(obj,indent=2,sort_keys=True)+'\n')
    print(st)

if __name__=='__main__':
    main()

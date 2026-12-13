#!/usr/bin/env python3
"""Choose how many bands to pay, keeping negative physical weights at the same address."""
from collections import Counter
from math import factorial,prod
import json
from verify_harmonic_pivots import HERE,grid,pulse,times,proper_flicker_rows,source_bank,profile_from_flicker

def price_bands(n,old,cube,primes,stats):
    w=old['W']
    z=old['Z']
    L=n*n
    B=z//n
    assert n==cube['N'] and B==(factorial(n) if n<=512 else times(n,3))
    assert old['scale']==cube['scale']==z*L
    u=sum(z//j-B for j in range(1,n+1))
    S=proper_flicker_rows(n,primes)
    stats['shell_addresses']+=2*n
    bill=0
    count=0
    partial=[]
    # Start at i=0, then slide each contained N-clip by exactly one address.
    chosen=[0]*n
    best=[0]*n
    moves=[0]*n
    initial=0
    denoms=[1099,999,899,799]
    D=prod(denoms)
    C=0
    last=1
    for i,cost in enumerate((184,387,611,864),start=1):
        C+=202*(D//denoms[i-1])
        assert C*1000<cost*D
        qmax=last
        high=times(n,i)
        while times(qmax+1,12)<=high:
            qmax+=1
        examples={}
        for q in primes:
            if q>qmax:
                break
            if q<=last:
                continue
            A=u-q*sum(z//j-B for j in range(q,n+1,q))
            for b in range(L//q+1,(L+n+n)//q+1):
                x=q*b
                if S[x]!=[q] or pulse(q,b):
                    continue
                pf=profile_from_flicker(x,S[x])
                assert pf==[(q,1),(b,1)] and b>n and pulse(q,x)
                delta=x-L
                if delta<=n:
                    initial+=A
                    if delta<n:
                        moves[delta]-=A
                elif delta<n+n:
                    moves[delta-n]+=A
                bill+=min(x-L,L+n+n-x)*A
                count+=1
                if q not in examples:
                    examples[q]=dict(x=x,grid=grid(x,w,q),cofactor=b)
        last=qmax
        data=old['signed']-bill
        on=data-old['positive_low']
        off=data-old['low']
        assert on<=off
        ceiling=905-cost
        stats['paired_prices']+=1
        clip=initial
        seen=0
        for j in range(n):
            clip+=moves[j]
            seen+=clip
            val=ceiling*n*z+1000*clip
            if val>best[j]:
                chosen[j]=i
                best[j]=val
        assert seen==bill
        stats['physical_cuts']+=n
        partial.append(dict(bands=i,Q=qmax,fee_per_1000=cost,threshold_per_1000=ceiling,
          actual_small_semiprime=bill,larger_semiprime=old['semiprimes']-bill,retained_ON=on,
          dropped_OFF=off,under_ON=1000*on<ceiling*z*L,under_OFF=1000*off<ceiling*z*L,rows=count,examples=examples))
    assert count==cube['count'] and bill==cube['terminal_ticks']
    stats['exterior_profiles']+=count
    opt=sum(best)-1000*(old['signed']-old['positive_low'])
    fixed=max(r['threshold_per_1000']*z*L-1000*r['retained_ON'] for r in partial)
    assert opt>=fixed and min(chosen)>=1
    return dict(N=n,W=w,ruler=old['ruler'],scale=z*L,signed=old['signed'],low=old['low'],
                chosen=Counter(chosen),best_gain_in_thousandths=opt-fixed,
                positive_low=old['positive_low'],cuts=partial)

def main():
    c=json.loads((HERE/'cube_terminal_receipt.json').read_text())
    h=json.loads((HERE/'harmonic_semiprime_receipt.json').read_text())
    assert c['all_checks_ok'] and h['all_checks_ok']
    bank=source_bank(max(x['N'] for x in c['shells']))
    stats=Counter()
    shells=[price_bands(x['N'],x,y,bank,stats) for x,y in zip(h['shells'],c['shells'],strict=True)]
    for s in shells:
        print(s['N'],[r['retained_ON']*1000000//s['scale'] for r in s['cuts']])
    rates=[[sum(int(s['cuts'][i][k]) for s in shells) for k in ('under_ON','under_OFF')] for i in range(4)]
    print(rates)
    data=dict(shells=shells,under_ON_OFF=rates,native_operator_receipts=stats,all_checks_ok=True,
        ON='retain signed low-rank credit after paying the positive terms on the same addresses',
        OFF='discard both low-rank signs after charging the same positive allowance',
        exact_check='First-hit cofactor re-read of cube_terminal_receipt, with signed all-rank totals from harmonic_semiprime_receipt',
        scope='Sensitivity below onset only. Finite floors of N to j/12 use smaller cuts than dyadic rounding up. Calibration as in the earlier receipts.')
    (HERE/'terminal_balance_receipt.json').write_text(json.dumps(data,indent=2,sort_keys=True)+'\n')
if __name__=='__main__':
    main()


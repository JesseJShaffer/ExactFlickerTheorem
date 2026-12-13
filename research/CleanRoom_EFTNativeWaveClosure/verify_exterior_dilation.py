#!/usr/bin/env python3
"""Common-cofactor Newton columns, projected through a four-class shift."""
from bisect import bisect_right
from collections import Counter
from math import prod
import json
from verify_exterior_newton import (HERE, S, source_bank, prefix_waves, proper_flicker_rows,
    pulse, profile, profile_from_flicker, exact_species, grid, tick, factorial_ruler, power_cutoff)
from verify_euler_head import root_floor


def c6(v):
    return (1-2*pulse(2,v))*(1-3*pulse(3,v))


def controls(cnt):
    assert sum(c6(i) for i in range(1,7))==0
    assert sum((1,-1,-1,1))==0
    # Cross-multiplied upper supports for the endpoint carry proof.
    # Unit 80000 represents exponent one. Worst-case D=N^(3/25).
    T=80000
    k=3*T//25
    for m in range(T-k-T//1000,T+1):
        # p-axis exponent m, attached d exponent a. All terms grow with a.
        for a in (0,k):
            h=m+a-T
            for b in (m//4,m//2):
                assert 8*h-m<0
                assert 16*h+4*T+m+4*b-8*(m+a)<0
                assert 16*h+4*b-4*(2*T-m-a)-m<0
                assert 4*h+2*T-3*m<0 and 2*h-(2*T-m-a)<0
                cnt['support_endpoints']+=1
    # The control point has d,2d,3d,6d strictly inside the proved power support.
    n=prod([2]*360)
    d=prod([2]*40)-1
    cap=power_cutoff(n,3,25)
    assert 6*d<cap
    w=30030
    x=n*n+1
    x+=d-1-(x-1)%d
    rows=[]
    for k in range(6):
        a=x+k*d
        assert n*n<a<=n*n+2*n and pulse(d,a)
        v=a//d
        sig=sum(c*pulse(b*d,a) for b,c in ((1,1),(2,-2),(3,-3),(6,6)))
        assert sig==c6(v)
        rows.append([a,grid(a,w,d),sig])
    return dict(N=n,d=d,cap=cap,ruler=factorial_ruler(n),rows=rows,
                role='coordinate and pulse test only')


def test(n,bank,stages,cnt,k=128):
    L=n*n
    U=L+2*n
    W=max(w for w in stages if w<=n)
    H=W*(n//W)
    head=bank[:bisect_right(bank,n)]
    cost={p:tick(p,k) for p in head}
    raw=proper_flicker_rows(n,bank)
    total=[0]*(2*n)
    outer=[0]*(n+1)
    examples={}
    slots=[0]*(2*n)
    for x in range(L+1,U+1):
        src=raw.get(x,())
        f=profile_from_flicker(x,src)
        b,j=f[-1]
        i=x-L-1
        total[i]=sum(e*cost[p] for p,e in f if p<=n)
        if b<=n:
            continue
        v=x//b
        assert v<=n and j==1 and prod(p for p,e in f[:-1] for _ in range(e))==v
        fee=tick(b,k)
        total[i]+=fee
        outer[v]+=fee
        slots[i]=fee*c6(v)
        tag=str(c6(v))
        if tag not in examples and v>1:
            assert f==profile(x,bank)
            examples[tag]=dict(x=x,v=v,b=b,grid=grid(x,W,b),
                               species=exact_species(f),profile=f,price=fee)
    cnt['physical_addresses']+=2*n
    proved_scale=power_cutoff(n,3,25)
    # Also check the identity beyond the analytic range at small N.
    D=min(n,6*max(1,root_floor(n,4)))
    actual=[0]*(D+1)
    for d in range(1,D+1):
        j=L//d
        h=U//d-j
        f=profile(d,bank)
        paid=sum(cost[p]*e for p,e in f)
        whole=sum(total[d*u-L-1] for u in range(j+1,j+h+1) if pulse(d,d*u))-h*paid
        internal=0
        for p in head:
            pulse_sum=0
            pk=p
            while pk<=j+h:
                pulse_sum+=(j+h)//pk-j//pk
                pk+=pk*(p-1)
            internal+=cost[p]*pulse_sum
        actual[d]=sum(outer[d*i] for i in range(1,n//d+1) if pulse(d,d*i))
        assert actual[d]==whole-internal
        if n<=2310:
            # Direct quotient read of the smaller physical addresses.
            assert whole==sum(sum(e*tick(p,k) for p,e in profile(u,bank))
                              for u in range(j+1,j+h+1))
            cnt['quotient_profile_checks']+=1
        cnt['divided_factorials']+=1
    signed=detached=0
    for d in range(1,D//6+1):
        a,b,c,e=(actual[d*i] for i in (1,2,3,6))
        net=a-2*b-3*c+6*e
        mass=a+2*b+3*c+6*e
        assert net==sum(outer[d*i]*c6(i) for i in range(1,n//d+1))
        assert abs(net)<=mass
        assert 6*d<=n
        signed+=abs(net)
        detached+=mass
        cnt['four_column_checks']+=1
    score=sum(slots[:H])
    top=abs(score)
    for t in range(H,2*n):
        score+=slots[t]-slots[t-H]
        top=max(top,abs(score))
    cnt['unit_window_shifts']+=2*n-H+1
    return dict(N=n,ruler=factorial_ruler(n),W=W,H=H,precision=k,
                power_cut=proved_scale,finite_cut=D,terminal_columns=actual[1:],
                addressed=examples,EFT_ON=signed,EFT_OFF=detached,
                ratio=signed*S//detached if detached else None,unit_clip_abs_max=top,
                unit_clip_scale=H*k)


def main():
    cnt=Counter()
    control=controls(cnt)
    ns=(4,6,9,17,64,210,999,2310,20887,30030,117091,510510)
    bank=source_bank(max(ns))
    stages=prefix_waves()
    frames=[]
    for n in ns:
        row=test(n,bank,stages,cnt)
        frames.append(row)
        print(n,row['power_cut'],row['finite_cut'],row['ratio'],flush=True)
    out=dict(all_checks_ok=True,ticks=S,frames=frames,control=control,
        native_operator_receipts=cnt,operator_map=dict(lean=['newton_factorial_shell',
        'exterior_ray_count','exterior_ray_factorial','exterior_six_transfer','exterior_shift_reserve'],
        on='One shared cofactor, four signed #163 lifts, absolute value after grouping',
        off='Absolute values before grouping on the same exterior columns'))
    (HERE/'exterior_dilation_receipt.json').write_text(json.dumps(out,sort_keys=True,indent=1)+'\n')
    print(cnt)


if __name__=='__main__':
    main()

#!/usr/bin/env python3
"""Sum over all marked partitions before taking absolute values on a physical quotient."""
import json
from math import prod
from collections import Counter
from functools import lru_cache
from itertools import accumulate
from verify_inside_triples import (HERE,WEIGHTS,FAC,source_bank,proper_flicker_rows,
    factorial_ruler,root_floor,shift_counts,bin_read,panels,power_cutoff,
    prefix_waves,grid,pulse,signed_divisors)

@lru_cache(maxsize=None)
def cuts(h):
    table=WEIGHTS[1]
    weights=[]
    for i in range(h+1):
        v=FAC*(table[i][h-i]+table[h-i][i])
        assert v.denominator==1
        weights.append(int(v))
    return weights

@lru_cache(maxsize=None)
def partitions(mask):
    h=mask.bit_count()
    c=(mask-1)&mask
    out=[]
    while c:
        a=c^mask
        out.append((c,a,cuts(h)[c.bit_count()]))
        c=(c-1)&mask
    return out

def shell(n,bank,ws,cells,previous,cnt):
    L=n*n
    W=max(w for w in ws if w<=n)
    H=W*(n//W)
    k,F,m=factorial_ruler(n)
    assert F+m==n
    y=root_floor(n,19)
    weights,axes=shift_counts(n,k,H)
    cum=[0]+list(accumulate(weights))
    den=FAC*H*cum[-1]
    rows=proper_flicker_rows(n,bank)
    idx=bin_read(n)
    low=power_cutoff(n,53,1000)
    high=root_floor(n,10)
    bound=power_cutoff(n,999,1000)
    stats=Counter()
    witness=None
    histogram=Counter()
    for x,ps in rows.items():
        if ps[0]<=y or prod(ps)!=x:
            continue
        ds=[1]
        for p in ps:
            ds.extend([d*p for d in ds])
        t=x-L-1
        mass=cum[min(len(weights),t+1)]-cum[max(0,t-H+1)]
        net=rem=0
        for mask,M in enumerate(ds):
            if M<=n or M>L:
                continue
            h=mask.bit_count()
            assert h>=2 and pulse(M,x)
            cnt['columns']+=1
            b=x//M
            assert b<=n and x==M*b
            sign=(1-2*(h%2))*FAC
            trim=sign-cuts(h)[0]
            value=removed=unsigned=0
            for c,a,v in partitions(mask):
                C=ds[c]
                if C<=M//(n+1):
                    trim-=v
                A=ds[a]
                if C>=A or A>n:
                    continue
                value+=v
                if (low<C<=high and A<=bound) or (h<=4 and (idx(A),idx(C)) in cells):
                    removed+=v
                else:
                    unsigned+=abs(v)
            assert trim==value
            if M<=n*(y+1):
                assert trim==sign-cuts(h)[0]
                cnt['unit_cuts']+=1
            price=trim-removed
            assert abs(price)<=unsigned
            if unsigned>abs(price):
                cnt['strict_decreases']+=1
                histogram[h]+=1
                if witness is None:
                    witness=dict(x=x,m=M,grid=grid(x,W,M),labels=ps,rank=h,
                        independent_ticks=unsigned,signed_ticks=price,removed_ticks=removed)
            stats['pair_abs']+=mass*unsigned
            stats['column_abs']+=mass*abs(price)
            net+=value
            rem+=price
        assert net==-FAC*sum(v for _,v in signed_divisors(ps,n))*int(len(ps)<14)
        stats['row_abs']+=mass*abs(rem)
        stats['signed']+=mass*rem
        cnt['physical']+=1
    assert stats['pair_abs']>=stats['column_abs']>=stats['row_abs']>=abs(stats['signed'])
    from verify_inside_triples import log_ratio
    a,b=log_ratio(F,1)
    c,d=log_ratio(n,F)
    def price(v):
        return [min(v*(a+c),v*(b+d))//den,-(-max(v*(a+c),v*(b+d))//den)]
    assert price(stats['signed'])==previous['residual']
    return dict(N=n,absolute_and_signed={k:price(z) for k,z in stats.items()},
        strictly_reduced_by_rank=histogram,example=witness,axes=axes)

def main():
    prior=json.loads((HERE/'inside_triples_receipt.json').read_text())
    n=max(z['N'] for z in prior['shells'])
    bank=source_bank(n)
    cells,_=panels(19,1)
    ws=prefix_waves()
    result=[]
    checks=Counter()
    for z in prior['shells']:
        row=shell(z['N'],bank,ws,cells,z,checks)
        result.append(row)
        print(z['N'],[u[0] for u in row['absolute_and_signed'].values()],flush=True)
    out=dict(shells=result,unit=prior['unit'],coefficient_ticks=FAC,all_checks_ok=True,
        native_operator_receipts=checks,
        operator_map=dict(lean=['free_grid_price','marked_third_interval','three_split_eval'],
            code='proper_flicker_rows -> disjoint marked pairs -> one weight for the same physical m',
            EFT_ON='Add signed contributions for each m before taking absolute values.',
            EFT_OFF='Take the absolute value on each contributing marked pair separately.',
            crosscheck='All-splits sum versus omitted complementary divisors. Signed residual compared with prior replay.'))
    (HERE/'inside_columns_receipt.json').write_text(json.dumps(out,sort_keys=True,indent=1)+'\n')
if __name__=='__main__':
    main()

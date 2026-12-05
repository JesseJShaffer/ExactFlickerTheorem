"""Construct and check rational lower-bound prices on ordered prefix cells."""
from bisect import insort


def construct_prices(rows,weights):
    slopes=[]
    left=right=0
    cuts=[]
    for (_,cap,_,_,lo,hi),w in zip(rows,weights):
        size=hi-left if cap is None else min(cap,hi-left)
        if size:
            insort(slopes,(w,size))
            right+=size
        cut_left=cut_right=None
        while left<lo:
            v,k=slopes.pop(0)
            take=min(k,lo-left)
            left+=take
            cut_left=v
            if take<k:
                slopes.insert(0,(v,k-take))
        while right>hi:
            v,k=slopes.pop()
            take=min(k,right-hi)
            right-=take
            cut_right=v
            if take<k:
                slopes.append((v,k-take))
        cuts.append((cut_left,cut_right))
    p=0
    prices=[]
    for a,b in reversed(cuts):
        if a is not None:
            p=max(a,p)
        if b is not None:
            p=min(b,p)
        prices.append(p)
    return prices[::-1]

def check_prices(rows,weights,prices):
    # Only feasibility of the input boxes and capacities is assumed. No optimizer.
    prev_lo=0
    total=0
    assert len(prices)==len(weights)==len(rows)
    for row,w,p,p_next in zip(rows,weights,prices,prices[1:]+[0]):
        _,cap,_,_,lo,hi=row
        capacity=hi-prev_lo if cap is None else min(cap,hi-prev_lo)
        assert capacity>=0 and hi>=lo
        total+=min(0,w-p)*capacity+min((p-p_next)*lo,(p-p_next)*hi)
        prev_lo=lo
    return total


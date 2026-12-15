"""Exact directed dyadic brackets and a physical two-arm replay on the same shell."""
from collections import Counter
from fractions import Fraction as Q
from math import prod
from pathlib import Path
import json
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"LabelOccupancy"))
from check_occupancy import control, physical, frozen, tick_read, floor
from replay import pulse

SCALE = 4096
RUNG = 10000000


def ppm(q):
    return int(1000000*q)


def bounds(x):
    # Certified SCALE * log_2(x) endpoints from one integer power.
    n = x**SCALE
    a,b = n.bit_length()-1,(n-1).bit_length()
    assert (1<<a) <= n <= (1<<b) and a<=b<=a+1
    return a,b


def profile(b,tally):
    ps = frozen(b)
    bank = {p:1<<i for i,p in enumerate(ps)}
    den = prod(p-1 for p in ps)
    bot,top = bounds(b)
    L = (RUNG-1)*bot
    right = (RUNG-1)*top
    ell = {p:RUNG*bounds(p)[1] for p in ps}
    lower = {p:RUNG*bounds(p)[0] for p in ps}
    # The support product of every active term is at most b.
    supports = [(0,1,den,L,right)]
    for p in ps:
        supports += [(m|bank[p],r*p,w//(p-1),max(0,t-ell[p]),max(0,u-lower[p]))
                     for m,r,w,t,u in supports if r*p<=b]
    assert len(supports)==len({m for m,*_ in supports})
    widths = {m:prod(p+1 for p in ps if m&bank[p]) for m,*_ in supports}
    J = sum(w*t for m,r,w,t,u in supports)
    upperJ = sum(w*u for m,r,w,t,u in supports)
    full = sum(w*t*t for m,r,w,t,u in supports)
    full_high = sum(w*u*u for m,r,w,t,u in supports)
    bill = sum(w*t*widths[m] for m,r,w,t,u in supports)
    mass,high,low,outer,price = {},{},{},{},{}
    slope = sum(Q(ell[p],p) for p in ps)
    extra = Q(0)
    for p in ps:
        v = [(m,w,t,u) for m,r,w,t,u in supports if not m&bank[p]]
        mass[p] = sum(w*min(t,ell[p])**2 for m,w,t,u in v)
        low[p] = sum(w*min(t,lower[p])**2 for m,w,t,u in v)
        high[p] = sum(w*min(u,ell[p])**2 for m,w,t,u in v)
        outer[p] = sum(w*t*t for m,w,t,u in v)
        price[p] = sum(w*min(t,ell[p])*widths[m] for m,w,t,u in v)
        extra += Q(sum(w*t*max(ell[p]-t,0) for m,w,t,u in v),p)
        assert low[p]<=mass[p]<=high[p]
        tally["rail_strike_transfer"] += 1
    flow = full - sum(Q(mass[p],p) for p in ps)
    assert flow == J*(L-slope)+extra
    cost = flow*den/(J*J)
    loose = (full-sum(Q(outer[p],p) for p in ps))*den/(J*J)
    assert cost >= loose
    # Certified interval for the genuine analytic flow divided by the unit read squared.
    left = (full-sum(Q(high[p],p) for p in ps))*den
    right = (full_high-sum(Q(low[p],p) for p in ps))*den
    mn = min(left/(J*J),left/(upperJ*upperJ))
    mx = max(right/(J*J),right/(upperJ*upperJ))
    assert mn <= cost <= mx
    tally.update(rail_flow_exact=1,rail_support_log=len(supports))
    data = dict(b=b,profiles=len(supports),paired_ppm=ppm(cost),no_drop_ppm=ppm(loose),
                edge_ppm=ppm(extra*den/(J*J)),
                real_bracket_ppm=[(mn*1000000).__floor__(),(mx*1000000).__ceil__()])
    return ps,bank,supports,den,J,ell,bill,full,mass,price,data


def couple(n,s,z,cols,early,upper,twin,T,priced,loose,refund,J,tally):
    # No cardinal of the cleared carrier enters the floor calculation.
    mu = sum((Q(1,p-1) for p in frozen(z) if p>s),Q(0))
    early_load = sum(map(len,early.values()))
    high_load = sum(upper)
    joint = sum(len(ps)*upper[i] for i,ps in early.items())
    gain = sum((len(ps)-1)*(upper[i]==0) for i,ps in early.items())
    results = {}
    for mode in ("twin","fixed","early"):
        channels = {}
        cost = Q(0)
        unsigned = Q(0)
        for p,col in cols.items():
            H = max(1,n//(4*p))
            seq = [((p+u)//2,(1-upper[i])*(twin[i] if mode=="twin" else 1))
                   for u,i in col if mode=="early" or i not in early]
            channels[p] = sum(f for _,f in seq)
            a = tick_read(n,z,H,[seq],Q(1,p-1),None)
            area = Q((p-1)*a["occupied"],H*H)
            cost += area*a["Q"]
            unsigned += area*a["off"]
        w = mu if mode=="early" else max(sum((Q(1,p-1) for p,c in channels.items() if c*d>0),Q(0))
                                         for d in (-1,1))
        if mode=="twin":
            assert sum(channels.values()) == T["parity_B"]
            assert floor(T["parity_B"],w*cost)==0
            results[mode] = dict(prime_floor=0)
            continue
        change = joint-early_load-high_load+(gain if mode=="fixed" else 0)
        loose_supply = loose//(J*J)+change
        base = priced//(J*J)+change
        supply = (priced+refund)//(J*J)+change
        assert base <= supply <= T["B" if mode=="fixed" else "lift"]
        results[mode] = dict(supply=supply, without_refund=base,
            prime_floor=floor(supply,w*cost),no_refund_floor=floor(base,w*cost),
            unsigned_floor=floor(supply,w*unsigned),unpaired_floor=floor(loose_supply,w*cost))
        assert 0 <= results[mode]["unsigned_floor"] <= results[mode]["prime_floor"] <= T["P"]
        tally["adaptive_owner_bound"] += 1
    return results


def placed(n,tally):
    b,s,z,T,cols,early,upper,twin = physical(n,tally)
    ps,bank,supports,den,J,ell,bill,full,mass,price,data = profile(b,tally)
    A = n*n
    B = A+2*n
    masks = [0]*(2*n)
    for p in ps:
        for u in range(A//p+1,B//p+1):
            x = p*u
            assert pulse(p,x) and A < x <= B
            masks[x-A-1] |= bank[p]
    groups = Counter(masks)
    assert groups[0] == T["b_rows"]
    example = {}
    for i,m in enumerate(masks,1):
        example.setdefault(m,A+i)
    track = {0:1}
    for p in ps:
        track.update({k|bank[p]:v*(1-p) for k,v in list(track.items())
                      if k|bank[p] in {m for m,r,w,t,u in supports}})
    assert set(track) == {m for m,r,w,t,u in supports}
    total = refund = 0
    on,off = Counter(),Counter()
    for m,num in groups.items():
        x = example[m]
        assert m == sum(bank[p] for p in ps if pulse(p,x))
        read = sum(w*t*track[m&d] for d,r,w,t,u in supports)
        if not m:
            assert read==J
        total += num*read*read
        refund += num*max(m.bit_count()-1,0)*read*read
        for p in ps:
            if not m&bank[p]:
                continue
            u = x//p
            assert x==p*u
            first = second = diff = 0
            for d,r,w,t,v in supports:
                if d&bank[p]:
                    continue
                g = w*track[m&d]
                first += g*t
                second += g*max(t-ell[p],0)
                diff += g*min(t,ell[p])
            assert diff == first-second == read
            on[p] += num*diff*diff
            off[p] += num*(abs(first)+abs(second))**2
            tally["strike_read"] += num
    # Independent divisor-shear evaluation over actual cofactors.
    for p in ps:
        hist = Counter(masks[p*u-A-1] for u in range(A//p+1,B//p+1))
        check = 0
        for m,num in hist.items():
            u = example[m]//p
            assert all((u%q==0) == bool(m&bank[q]) for q in ps if q!=p)
            c = sum(w*min(ell[p],t)*track[m&d] for d,r,w,t,v in supports if not d&bank[p])
            check += num*c*c
        assert check==on[p]<=off[p]
        assert abs(on[p]-(B//p-A//p)*mass[p]*den) <= price[p]*price[p]
        tally.update(strike_energy_exact=1,strike_square_clip=1)
    assert abs(total-(B-A)*full*den) <= bill*bill
    assert groups[0]*J*J+sum(on.values()) == total+refund
    lower = total-sum(on.values())
    loose = total-sum(off.values())
    assert loose <= lower <= groups[0]*J*J
    priced = (B-A)*full*den-bill*bill-sum(
        (B//p-A//p)*mass[p]*den+price[p]**2 for p in ps)
    assert priced<=lower
    tally.update(rail_gram_clip=1,strike_address=B-A,strike_ledger=1)
    data["coupled"] = couple(n,s,z,cols,early,upper,twin,T,priced,loose,refund,J,tally)
    data.update(n=n,occupancy=groups[0],physical_on=lower//(J*J),physical_off=loose//(J*J),
                clip_lower=priced//(J*J),refund_num=refund,unit_square=J*J,
                P=T["P"],L=T["lift"],B=T["B"],twin_L=T["parity_lift"],twin_B=T["parity_B"])
    if n==80:
        data["addresses"]=[]
        for x in [6457,6479,6523,6480]:
            i=x-A
            w,r=divmod(x,30)
            m=masks[i-1]
            hits=[p for p in ps if m&bank[p]]
            data["addresses"].append(dict(x=x,wave=w,slot=r,hits=hits,
                exponents=[(p,sum(pulse(p**j,x) for j in range(1,x.bit_length()+1))) for p in hits],
                owners=[dict(p=p,u=x//p,rem=x%p) for p in hits],
                middle=[dict(p=p,u=x//p,rem=x%p,sign=1-upper[i]) for p in cols if not m and pulse(p,x)],
                excess=max(len(hits)-1,0)))
    return data


def main():
    assert __debug__
    parity=control()
    tally=Counter()
    models=[profile(b,tally)[-1] for b in (4,6,10,30,79,100,300,1000)]
    rows=[placed(n,tally) for n in [*range(64,128),210,510,1024,2310,10000,30030,100003,510510]]
    summary={key:sum(r[key]>0 for r in rows) for key in ["physical_on","physical_off","clip_lower"]}
    for m in ["fixed","early"]:
        summary[m]={k:sum(r["coupled"][m][k]>0 for r in rows)
                    for k in ["prime_floor","no_refund_floor","unsigned_floor","unpaired_floor"]}
    print(json.dumps(dict(all_checks_ok=True,native_operator_receipts=tally,count=len(rows),
        parity=parity,models=models,summary=summary,rows=rows),sort_keys=True,indent=2))


if __name__=="__main__":
    main()

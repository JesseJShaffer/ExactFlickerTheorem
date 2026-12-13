#!/usr/bin/env python3
"""Exact transverse subtraction on one square shell, retaining every source depth."""
from collections import Counter
from math import prod
import json
from verify_exterior_rays import (HERE, S, tick, pulse, grid, exact_species, profile,
    profile_from_flicker, source_bank, proper_flicker_rows, prefix_waves,
    factorial_ruler, LOW, HIGH)
from verify_euler_head import root_floor
from verify_coupled_middle_modulus import signed_divisors

PREC = 128
SHELLS = [2, 3, 4, 6, 9, 10, 30, 210, 512, 2310, 20887, 117091, 510510]


def interval(c, t):
    l, h = (t-1)*LOW, t*HIGH
    return (c*l, c*h) if c >= 0 else (c*h, c*l)


def price_band(n, c, bank, vals, seen):
    # Independent endpoint reconstruction of the marked first pulses.
    L, U = n*n, n*n+2*n
    totals = [0, 0]
    for d in range(1, n+1):
        f = profile(d, bank)
        if any(e > 1 for p,e in f):
            continue
        mu = 1-2*(len(f) % 2)
        for p in bank:
            if d*p > c or p > n:
                break
            k = U//(d*p)-L//(d*p)
            totals[0] += mu * k * vals[p]
            b = d*p
            assert L % b-U % b == b*k-2*n
            totals[1] += 1
    seen['lifted_low_products'] += totals[1]
    return totals[0]


def independent(n,c,bank,vals,seen):
    # Full factorial valuation check on small shells, all d, powers included.
    L, U = n*n, n*n+2*n
    total = 0
    for d in range(1,n+1):
        f = profile(d, bank)
        if any(e > 1 for p,e in f):
            continue
        mu = 1-2*(len(f) % 2)
        lo, hi = L//d, U//d
        gross = 0
        for z in range(lo+1,hi+1):
            gross += sum(e*tick(p,PREC) for p,e in profile(z,bank))
        for p,t in vals.items():
            b=p
            while b<=hi:
                if p*d<=c or b!=p:
                    gross-=t*(hi//b-lo//b)
                b*=p
                seen['factorial_valuation_rungs']+=1
        total+=mu*gross
    return total


def edges(n,c,p,x,labels):
    h = min(n,c//p)
    s = labels[0]
    rad = prod(labels)
    pairs = signed_divisors(labels[1:],n)
    score = count = 0
    for d,mu in pairs:
        a = int(n<s*d<=s*n)
        b = int(h<s*d<=s*h)
        assert a-b==int(h<d<=n)-int(h<s*d<=n)
        score+=mu*(a-b)
        count+=abs(a-b)
    # Separate reciprocal test. Reverse all labels into the complementary support.
    mx = (p*rad-1)//c
    assert mx <= (n*n+2*n-1)//c
    parity = 1-2*(len(labels)%2)
    reverse = sum(parity*mu for e,mu in signed_divisors(labels,mx) if rad<=n*e)
    assert reverse==score and pulse(rad,x//p)
    return score,count


def run(n,bank,stages,cnt,frac):
    L = n*n
    U = L+2*n
    W = max(w for w in stages if w<=n)
    H = (n//W)*W
    C = root_floor(prod([n]*(frac[0]+frac[1])),frac[1])
    assert n<=C and prod([C]*frac[1])<=prod([n]*sum(frac))<prod([C+1]*frac[1])
    vals={p:tick(p,PREC) for p in bank if p<=n}
    raw=proper_flicker_rows(n,bank)
    off=abs1=abs2=0
    seen=Counter()
    lo,hi,cal,primes=[],[],[],[]
    examples={}
    depths=Counter()
    signed=Counter()
    low_control=0
    for x in range(L+1,U+1):
        src=raw.get(x,())
        f=profile_from_flicker(x,src)
        ext=f[-1][0] if f[-1][0]>n else 0
        expo=sum(e for p,e in f)
        divs=signed_divisors(src,n)
        if ext:
            # The exterior multiplier passes through the entire signed order ideal.
            assert x//ext<=n
            assert sum(mu for _,mu in divs)==int(x==ext)
            assert all(d<=x//ext for d,_ in divs)
            seen['exterior_composites']+=int(x!=ext)
        ct=0
        lower=upper=0
        gross=0
        if ext:
            gross=tick(ext,PREC)*sum(mu for _,mu in divs)
        for p,e0 in f:
            if p>n:
                continue
            t=vals[p]
            assert pulse(p,x)
            v=x//p
            if n*p<=C and n>2310:
                continue
            local=arrivals=0
            first=0
            for d,mu in divs:
                if pulse(d,v):
                    if d*p>C:
                        local+=mu
                        arrivals+=1
                        if not first:
                            first=d
                        assert d>1 and v>n and pulse(p*d,x)
                        assert x//(p*d)<=(U-1)//C
                        if expo<=3:
                            assert mu==-1 and d in src
                    elif n<=2310:
                        low_control+=mu*t
            if not arrivals:
                continue
            assert not ext
            labels=[a for a,e in f if a!=p or e>1]
            compare,left=edges(n,C,p,x,labels)
            assert compare==local and abs(local)<=left<=arrivals
            seen['complement_pivot_checks']+=1
            if len(labels)<=1:
                assert local<=0
            if expo<=3:
                assert local==-arrivals
            if local>0:
                assert expo>=4
            off+=arrivals*t
            abs1+=left*t
            abs2+=abs(local)*t
            gross+=local*t
            ct+=local*t
            a,b=interval(local,t)
            lower+=a
            upper+=b
            seen['first_marks']+=arrivals
            seen['uncancelled_edges']+=left
            seen['within_source_abs']+=abs(local)
            seen['repeated_p_strikes']+=int(e0>=2)
            tag='positive' if local>0 else 'negative' if local<0 else 'paired'
            if e0>=2:
                tag='repeated'
            if tag not in examples:
                assert profile(x,bank)==f
                examples[tag]=dict(x=x,p=p,d=first,grid=grid(x,W,p*first),
                   source_grid=grid(x,W,p),profile=f,species=exact_species(f),cofactor=v,
                   source_count=local,events=arrivals,edges=left,C=C)
        assert lower<=upper
        if ct>0:
            assert not ext and expo>=4
        if not ext:
            depths[expo]+=1
            signed[expo]+=ct
        prime=tick(x,PREC) if not src else 0
        assert gross==prime+ct
        primes.append(prime)
        cal.append(gross)
        lo.append(lower)
        hi.append(upper)
    assert abs2<=abs1<=off
    if n<=2310:
        assert low_control==price_band(n,C,bank,vals,seen)
        assert sum(cal)==independent(n,C,bank,vals,seen)
        seen['full_endpoint_checks']+=1
    # Every clip in the shell with width the largest fitting multiple of W <= N.
    l,h,g,b=sum(lo[:H]),sum(hi[:H]),sum(cal[:H]),sum(primes[:H])
    best=worst=top=pcmin=gmin=None
    bestshift=good=0
    for j in range(2*n-H+1):
        if j:
            i=j-1
            l+=lo[i+H]-lo[i]
            h+=hi[i+H]-hi[i]
            g+=cal[i+H]-cal[i]
            b+=primes[i+H]-primes[i]
        assert l<=h
        if best is None or h<best:
            best,bestshift=h,j
        worst=l if worst is None else min(worst,l)
        top=h if top is None else max(top,h)
        pcmin=b if pcmin is None else min(pcmin,b)
        gmin=g if gmin is None else min(gmin,g)
        good+=int(h<PREC*H*S)
    seen['shifts']=2*n-H+1
    seen['upper_below_one']=good
    seen['physical_rows']=2*n
    seen['prime_rows']=2*n-len(raw)
    cnt.update(seen)
    def norm(x):
        return x*S//(PREC*2*n)
    return dict(N=n,C=C,alpha=frac,W=W,H=H,factorial=factorial_ruler(n),checks=seen,
        examples=examples,interior_depths=dict(depths),
        EFT_OFF=norm(off),after_pairing=norm(abs1),after_source=norm(abs2),
        EFT_ON=norm(sum(cal)-sum(primes)),signed_depth={k:norm(x) for k,x in signed.items()},
        price_ticks=[sum(cal),sum(primes)],min_prime_ticks=pcmin,min_price_ticks=gmin,
        min_shift=bestshift,all_lower=worst//(PREC*H),min_upper=-(-best//(PREC*H)),
        max_upper=-(-top//(PREC*H)),full_interval=[sum(lo)//(PREC*2*n),-(-sum(hi)//(PREC*2*n))])


def main():
    cnt=Counter()
    bank=source_bank(max(SHELLS))
    stages=prefix_waves()
    frames=[]
    for n in SHELLS:
        row=run(n,bank,stages,cnt,(7,50))
        print(n,row['C'],row['min_upper'],row['max_upper'],flush=True)
        frames.append(row)
    out=dict(all_checks_ok=True,native_operator_receipts=cnt,scale=S,precision=PREC,frames=frames,
        operator_map=dict(on='Signed proper-source marks from full physical prime powers, all divisors kept through N',
         off='Absolute price for each independent (p,d) on the same row before pairing',
         reads=['sharpFrontierSources','exterior_ray_factorial','b_pulse_z','ray_first_recovers','shadow_divisor_weight_pivot'],
         units='EFT fields and signed_depth are lower binary tick ratios per shell address. Shift bounds use directed natural logs.',
         warning='A finite upper endpoint below one alone is not a proof of a live frame.'))
    (HERE/'interior_frontier_receipt.json').write_text(json.dumps(out,sort_keys=True,indent=1)+'\n')
    print(cnt)


if __name__=='__main__':
    main()

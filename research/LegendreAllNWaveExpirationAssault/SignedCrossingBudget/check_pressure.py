"""Compare upper prices in exact prime units. The evaluator need not query a shell prime."""
from collections import Counter
from fractions import Fraction as Q
from math import isqrt, prod
from hashlib import sha256
from pathlib import Path
import json
import sys

BASE = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(BASE/'BilateralRead'))
from check_turns import pulse, cube_root, frozen, floor6, turns


def full_columns(n,s,z,loads,tally):
    # Independent A_s. No chosen owner and no primality predicate on d.
    L,U=n*n,n*n+2*n
    clear=bytearray([1])*(2*n+1)
    for p in frozen(s):
        for a in range(L//p+1,U//p+1):
            clear[p*a-L]=0
    seen=bytearray(2*n+1)
    col=Counter()
    units=Counter()
    h=sum(clear[1:])
    total=sum(1-loads[i] for i in range(1,2*n+1) if clear[i])
    overlaps=placements=phase=0
    for d in range(s+1,z+1):
        for u in range(L//d+1,U//d+1):
            x=d*u
            i=x-L
            if clear[i]:
                assert pulse(d,x)
                if seen[i]:
                    assert loads[i]==1
                    overlaps+=1
                seen[i]=1
                placements+=1
                col[d]+=1-loads[i]
                units[d]+=abs(1-loads[i])
        if n<=1024 or d in (s+1,z):
            # #125 at each fixed position on the small shells and at the large edges.
            mode=sum((d*pulse(d,L+i)-1)*(1-loads[i]) for i in range(1,2*n+1) if clear[i])
            assert total+mode==d*col[d]
            phase+=1
    tally.update(overlaps=overlaps,screened_placements=placements,phase_reads=phase)
    return col,units,h,h-total,overlaps


def slides(M,p):
    # TurnSlides.prefixSlides, via two differences of an integer floor sum.
    def pre(k):
        q,r=divmod(k,p)
        return p*q*(q-1)//2+q*r
    return pre(2*M)-2*pre(M)


def price(n,tally):
    L = n*n
    U = L+2*n
    s,z = isqrt(n),cube_root(U)
    bank = frozen(z)
    owner = [0]*(2*n+1)
    for p in bank:
        for u in range(L//p+1,U//p+1):
            x = p*u
            assert pulse(p,x)
            if not owner[x-L]:
                owner[x-L]=p
    loads = [0]*(2*n+1)
    for d in range(z+1,n+1):
        for v in range(L//d+1,U//d+1):
            x=d*v
            assert pulse(d,x) and n<v
            loads[x-L]+=1
    counts = Counter(owner[1:])
    cells = Counter()
    shape = Counter()
    for i in range(1,2*n+1):
        d = owner[i]
        g = loads[i]
        cells[d]+=g
        if d>s:
            assert g<=2
            shape[d,g]+=1
    a = 2*n
    g = sum(cells.values())
    w = prod(Q(p-1,p) for p in bank)
    reserve = w*Q(7*n,10)
    start = w*(a-w*g)
    wheel = n*w+(Q(2*n,9)+z)*w*w
    lane = sum(Q(1,d) for d in range(1,z+1) if not pulse(2,d) and not pulse(3,d))
    assert 3*lane*w<=1 and reserve<wheel<=start
    before = early = late = signed = gross = joint = Q(0)
    first = True
    fixed,units,h0,g0,overlap=full_columns(n,s,z,loads,tally)
    fee=unsigned=Q(0)
    # Only the owner discharges are used for the upper prices.
    debt = sum(shape[p,0]-shape[p,2] for p in bank if p>s)
    excess = debt
    assert sum(fixed.values())==debt and all(d in bank for d in fixed if units[d])
    for p in bank:
        v = w*Q(p,p-1)
        hh = a-counts[p]
        gg = g-cells[p]
        drop = w*(a-w*g) - v*(hh-v*gg)
        if p<=s:
            early += max(0,drop)
        else:
            if first:
                before = w
                supply = a
                grid = g
                first = False
                assert (supply,grid)==(h0,g0)
            d = shape[p,0]-shape[p,2]
            assert d==counts[p]-cells[p]==fixed[p]
            assert units[p]==shape[p,0]+shape[p,2]
            fee+=w*max(0,fixed[p])+(w-before)*max(0,-fixed[p])
            unsigned+=w*units[p]
            # D_{>p} stays signed, including columns on old owners.
            after = excess-d
            drift = w*(1-w)*g-v*(1-v)*gg
            cap = w*excess-v*after
            assert drop <= cap+drift
            late += max(0,drop)
            signed += max(0,cap)
            joint += max(0,cap+drift)
            gross += w*(shape[p,0]+shape[p,2])+max(0,(w-v)*after)
            excess=after
        w,a,g = v,hh,gg
    assert w==1 and excess==0 and not first
    price_grid = (before*(1-before) if 2*before>=1 else Q(1,4))*grid
    full = early+price_grid+signed
    blind = early+price_grid+gross
    assert early+late<=early+joint<=full<=blind
    assert signed<=fee<=unsigned
    assert early+price_grid+unsigned<=blind
    # #125 common-column square, after fixing the sign within each column.
    energy=sum((p-1)*c*c for p,c in fixed.items())
    raw_energy=sum((p-1)*c*c for p,c in units.items())
    mids=[p for p in bank if s<p]
    largest=max(sum((Q(1,p-1) for p in mids if f*fixed[p]>0),Q(0)) for f in (1,-1))
    allmass=sum((Q(1,p-1) for p in mids),Q(0))
    unsigned_mass=sum((Q(1,p-1) for p in mids if units[p]),Q(0))
    M=s*(s+1)//2
    T=[s,*mids]
    assert z**3<=(s+1)**4 and z*sum(T)<4*M*M
    packs=[slides(M,p) for p in T]
    assert sum(packs)<=M*M and all(4*M*M<=p*(4*v+p) for p,v in zip(T,packs))
    if n<=256:
        assert all(v==sum((M+j)//p-j//p for j in range(M)) for p,v in zip(T,packs))
    assert debt*debt<=largest*energy and largest<=unsigned_mass<=allmass<1
    assert sum(units.values())**2<=unsigned_mass*raw_energy
    B=supply-grid
    assert B>0 and B==a-g+debt
    # From crossing_signed_square, B-P is integral and at most the floor of the square root.
    def count_floor(charge):
        return max(0,B-isqrt(charge.numerator//charge.denominator))
    signed_floor=count_floor(largest*energy)
    unsigned_floor=count_floor(unsigned_mass*raw_energy)
    integer_floor=max(0,B-isqrt(max(0,energy-1)))
    assert 0<=unsigned_floor<=signed_floor<=a-g and 0<=integer_floor<=a-g
    diag=sum((p-1)*units[p] for p in mids)
    tally.update(integer_signed_pass=int(energy<=B*B),integer_unsigned_pass=int(raw_energy<=B*B),
                 gram_signed_pass=int(largest*energy<B*B),gram_unsigned_pass=int(unsigned_mass*raw_energy<B*B),
                 pronic_checks=len(T),gram_floor=signed_floor,gram_raw_floor=unsigned_floor,
                 integer_floor=integer_floor)
    half=Q(1-before*before,2)
    assert fee*fee<=half*energy<=half*raw_energy and unsigned*unsigned<=half*raw_energy
    slack=wheel-early-price_grid
    old=reserve-early-price_grid
    assert slack>0
    for kind,e in [('signed',energy),('unsigned',raw_energy)]:
        tally['moment_'+kind+'_wheel_pass']+=int(half*e < slack*slack)
        tally['moment_'+kind+'_old_pass']+=int(old>=0 and half*e<=old*old)
    # Earlier launch into the unweighted signed read at s.
    jump = max(0,(1-before)*((1+before)*grid-supply))
    clipped = early+jump+sum(max(0,counts[p]-cells[p]) for p in bank if p>s)
    net = early+before*((1-before)*grid+debt)
    assert net<=early+joint<=full and start-net<=before*(a-g)
    assert start-(early+jump+debt)<=a-g
    ref=turns(n,z,n,counts,cells)
    assert floor6(early+late)==ref['EFT_ON'] and ref['terminal']==a-g
    # Independent physical check against every integer short divisor.
    struck=bytearray(2*n+1)
    for d in range(2,n+1):
        for u in range(L//d+1,U//d+1):
            struck[d*u-L]=1
    assert a-g == 2*n-sum(struck)
    prices=dict(actual=early+late,coupled=early+joint,split=full,absolute=blind,
                early=early,grid=price_grid,owner=signed,switched=clipped,net=net,
                fixed_on=early+price_grid+fee,fixed_off=early+price_grid+unsigned)
    tally.update(shells=1,physical=2*n,prime_slots=a-g,late_columns=sum(p>s for p in bank),
                 early_jump_cost=int(jump>0),negative_owners=sum(counts[p]<cells[p] for p in bank if p>s),
                 zero_or_positive_recovery=int(full<blind))
    tally.update({k+'_pass':int(v<=reserve) for k,v in prices.items()})
    tally.update({k+'_wheel_pass':int(v<wheel) for k,v in prices.items()})
    return dict(N=n,gram_floor=signed_floor,gram_raw_floor=unsigned_floor,integer_floor=integer_floor,
                overlap=overlap,energy=energy,raw_energy=raw_energy,B=B,diagonal=diag,
                integer_ppm=floor6(Q(energy,B*B)),integer_raw_ppm=floor6(Q(raw_energy,B*B)),
                gram_ppm=floor6(largest*energy/(B*B)),gram_raw_ppm=floor6(unsigned_mass*raw_energy/(B*B)),
                sign_mass_ppm=floor6(largest),full_mass_ppm=floor6(allmass),
                moment_ppm=floor6(half*energy/(slack*slack)),
                unsigned_moment_ppm=floor6(half*raw_energy/(slack*slack)),z=z,s=s,S=supply,G=grid,D=debt,P=a-g,cut_ppm=floor6(before),reserve=floor6(reserve),
                opening=floor6(start),wheel=floor6(wheel),
                wheel_ppm={k:floor6(v/wheel) for k,v in prices.items()},**{k:floor6(v/reserve) for k,v in prices.items()})


if __name__=='__main__':
    assert __debug__
    tally=Counter()
    extra=[2310,10000,30030,100003,510510]
    dense=[price(n,tally) for n in range(30,1025)]
    samples=[price(n,tally) for n in extra]
    total=dense+samples
    jumps=tally.pop("early_jump_cost")
    out=dict(all_checks_ok=True,dense=[30,1024],samples=samples,native_operator_receipts=tally,
             shells_with_positive_jump=jumps,
             worst_floor={k:min(total,key=lambda v:Q(v[k],v['P'])) for k in ('gram_floor','gram_raw_floor','integer_floor')},
             worst_discrete={k:max(total,key=lambda v:v[k]) for k in ('integer_ppm','integer_raw_ppm','gram_ppm','gram_raw_ppm','full_mass_ppm')},
             worst_moment=max(total,key=lambda v:v['moment_ppm']),
             worst_unsigned_moment=max(total,key=lambda v:v['unsigned_moment_ppm']),
             dense_sha256=sha256(json.dumps(dense,sort_keys=True).encode()).hexdigest(),
             units="Integer and Gram ppm compare energy and signed-mass-weighted energy against B squared. Raw takes row absolute values before summing within a column. Moment ppm compare squares against remaining wheel room squared. Prices in ppm of the old reserve and, in wheel_ppm, the new floor. Opening, reserve and wheel in millionths of a prime. Truncated only for output.",
             worst_wheel={k:max(total,key=lambda r:r['wheel_ppm'][k]) for k in ('actual','coupled','split','absolute','switched','net','fixed_on','fixed_off')},
             worst={k:max(total,key=lambda r:r[k]) for k in ('actual','coupled','split','absolute','switched','net','fixed_on','fixed_off')})
    print(json.dumps(out,indent=2,sort_keys=True))

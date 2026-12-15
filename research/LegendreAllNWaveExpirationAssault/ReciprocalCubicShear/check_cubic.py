"""Full square shells, distinct source clocks, addressed cubic shear and exact compensation."""
from bisect import bisect_right
from collections import Counter, defaultdict
from fractions import Fraction
from hashlib import sha256
import json
from math import isqrt, prod
from pathlib import Path
import sys

UP = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(UP / 'BilateralRead'))
from check_turns import turns
from replay import frozen, pulse, cube_root, registers


def trims(limit):
    hits = 0
    for X in range(1, limit+1):
        for gap in range(X):
            r = gap//2
            y = X-gap
            middle = 2*sum(range(r+1,X-r))
            if gap == r+r:
                assert middle+X == 2*sum(range(r,X-r))+y == X*y
            else:
                assert middle == X*y
            hits += 1
    return hits


def signature(x, cols):
    powers = {}
    v = x
    for d in cols:
        for _ in range(x.bit_length()):
            if not pulse(d, v):
                break
            v //= d
            powers[d] = powers.get(d, 0)+1
        assert powers[d] > 0
    if v > 1:
        assert v > isqrt(x)
        powers[v] = 1
    reg = registers(powers)
    assert prod(prod([p]*e) for p,e in powers.items()) == x
    # Both chiral lanes retain their signs and their actual physical denominators.
    phase = prod((1 if p%4 == 1 else -1)**e for p,e in powers.items())
    assert phase == (1 if x%4 == 1 else -1)
    return powers, reg, phase


def tab(n, primes, count, keep=False):
    L, U = n*n, n*n+2*n
    s, z = isqrt(n), cube_root(U)
    # Discrete d-axis. Every integer d participates, no prime oracle.
    owner = [0]*(2*n+1)
    grid = Counter()
    struck = bytearray(2*n+1)
    for d in range(2,n+1):
        for u in range(L//d+1, U//d+1):
            x = d*u
            assert pulse(d,x) and u > n
            j = x-L
            struck[j] = 1
            if d <= z:
                if not owner[j]:
                    owner[j] = d
            else:
                grid[owner[j]] += 1
    raw = {L+j for j in range(1,2*n+1) if not struck[j]}
    # Separate frozen prime-axis pass. Start at the physical s-clear rows.
    small = primes[:bisect_right(primes,s)]
    rows = {x: [] for x in range(L+1+L%2,U+1,2) if all(not pulse(p,x) for p in small)}
    by = defaultdict(list)
    upper = 0
    for p in primes[bisect_right(primes,s):bisect_right(primes,n)]:
        for u in range(L//p+1,U//p+1):
            x = p*u
            if x in rows:
                assert pulse(p,x) and u%2 == p%2 == 1 and u > p
                rows[x].append(p)
                if p <= z:
                    by[p].append(x)
                else:
                    upper += 1
                    if p < 80: columns[n,p] += 1
    assert raw == {x for x,ds in rows.items() if not ds}
    gross = sum(grid[p] for p in grid if p>s or not p)
    assert gross == upper
    detail, lanes, channels = [], Counter(), Counter()
    top = n*(n+2)
    assert top- n not in rows
    assert (top in rows) == (n in primes_set and
        (n+2 in primes_set or (s+1 in primes_set and n+2 == (s+1)*(s+1))))
    assert (top in rows and not owner[2*n]) == (n in primes_set and n+2 in primes_set)
    fixed = [0,0,0]
    for x,ds in rows.items():
        factors,reg,sign = signature(x,ds)
        lanes[sign] += 1
        assert sum(factors.values()) <= 3
        assert owner[x-L] == (ds[0] if ds and ds[0] <= z else 0)
        if owner[x-L]:
            rank = sum(d>z for d in ds)
            fixed[rank] += 1
            channels[sign] += 1-rank
        if n==80 and 11 in ds or n==36 and 11 in ds:
            wave, slot = divmod(x,30)
            p,u = 11,x//11
            a = (u-p)//2
            assert p*u == wave*30+slot == 2*sum(range(a,a+p))+p
            assert x+2*p*sum(range(p)) == p*p*p+2*p*a
            detail.append(dict(x=x,wave=wave,slot=slot,p=p,u=u,rem=x-p*u,radius=a,
                indexed=reg,ps=sorted(factors.items()),digits_above_z=[d for d in ds if d>z],
                catalan_weight=str(Fraction(sign,x*x))))
    S = len(rows)
    G = sum(map(len,rows.values()))
    score = S-G
    initial = score
    current = [0,0,0]
    # Fixed A_s. Update each struck address once on the moving cut t -> p.
    cube_moves=[]
    for p,bucket in sorted(by.items()):
        tick = L < p*p*p <= U
        gain = old = new = 0
        if tick:
            assert z == p and (p >= 5 or n == 5) and len(bucket) <= 1+isqrt(p)
        for x in bucket:
            ds = rows[x]
            earlier = ds[0] < p
            h = len(ds) - bisect_right(ds,p)
            if earlier:
                current[h+1] -= 1
                old += 1
                if tick:
                    assert h==1 and len(ds)==3 and x==ds[0]*p*ds[2]
            else:
                gain += h
                new += 1
                if h:
                    assert p*p*(p+1)<=x
                if tick:
                    assert h==0
            current[h] += 1
        if tick:
            assert not gain and old+new==len(bucket) and p*p*p in bucket
            cube_moves = [p,old,new]
            count.update(cubes=1, old_moves=old, new_moves=new)
        G -= len(bucket)
        score += gain
        assert S-G-current[0]+current[2] == score
        count.update(ticks=1,flat=int(not gain))
    assert current == fixed and G == gross and score == len(raw)
    assert channels[1]+channels[-1] == fixed[0]-fixed[2]
    off = S-gross-fixed[0]
    assert off+fixed[2] == score
    count.update(shells=1,rows=S,physical=2*n,positive=int(score>0),missed_credit=int(off!=score),
                 unsigned_pass=int(off>0),start_pass=int(initial>0),credits=fixed[2],
                 twins=int(n in primes_set and n+2 in primes_set),
                 square_override=int(top in rows and n+2 not in primes_set))
    item = dict(N=n,s=s,z=z,S=S,G=gross,Z=fixed,initial=initial,EFT_ON=score,EFT_OFF=off,
                signed_debit=fixed[0]-fixed[2],cube_p_old_new=cube_moves)
    if keep:
        item.update(lanes=lanes, signed_debit_by_chi4=channels,examples=detail)
    if n>=30:
        # Same-address #125 double-charge cancellation on the original grid.
        check = turns(n,z,n,Counter(owner[1:]),grid)
        assert check['terminal']==score
        count.update(fall_pass=int(check['prefix_pass']),fall_checks=1,off_fall_pass=int(check['split_pass']))
        item.update(fall_ppm=check['fall_ratio_ppm'],opening=check['opening_ok'])
    return item


def telescope(primes,columns):
    stats=Counter()
    samples=[]
    for d in range(2,80):
        stop=isqrt(d*d*d)
        def at(head,T):
            small=primes[:bisect_right(primes,head)]
            return {d*u for u in range(1,T//d+1)
                    if all(not pulse(p,d) and not pulse(p,u) for p in small)}
        start=at(isqrt(d),d*d)
        prev=start
        removed=volume=0
        for n in range(d,stop):
            upper=(n+1)*(n+1)
            s=isqrt(n)
            hits=at(s,upper)
            assert upper not in hits and prev<=hits
            cell=hits-prev
            assert len(cell)==columns[n,d], (d,n,len(cell),columns[n,d])
            after=hits if isqrt(n+1)==s else at(isqrt(n+1),upper)
            lost=hits-after
            if lost:
                assert (s+1)*(s+1)==n+1 and s+1 in primes_set
            removed+=len(lost)
            volume+=len(cell)
            prev=after
            stats.update(interior_steps=1,nonzero_prefix_losses=int(bool(lost)))
        assert volume-removed==len(prev)-len(start)
        stats.update(columns=1,placements=volume,removed=removed)
        if d in (5,11,31,79):
            samples.append([d,stop,len(start),len(prev),volume,removed])
    return dict(totals=stats,entry_exit_start_stop_volume_removed=samples)


if __name__ == "__main__":
    assert __debug__
    selected = {4,5,7,11,18,30,36,80,123,210,510,1024,2310,10000,30030,100003,510510}
    sizes = sorted(set(range(4,1025)) | selected)
    primes = frozen(max(sizes)+2)
    primes_set = set(primes)
    count = Counter()
    columns = Counter()
    # Only d=3 has a nonempty lifespan before the n>=4 entry theorem.
    columns[3,3] = sum(pulse(3,x) for x in range(10,16))
    records = [tab(n,primes,count,n in selected) for n in sizes]
    projections = [r for r in records if 'fall_ppm' in r]
    assert all(r['opening'] for r in projections)
    samples = [r for r in records if r['N'] in selected]
    data = dict(all_checks_ok=True, dense=[4,1024], extra=[n for n in sizes if n>1024],
        native_operator_receipts=dict(count,trim_pairs=trims(600)),telescope=telescope(primes,columns),
        max_fall=max(projections,key=lambda r:r['fall_ppm']),samples=samples,
        nonpositive_starts=[r['N'] for r in records if r['initial']<=0],
        sweep_sha256=sha256(json.dumps(records,sort_keys=True).encode()).hexdigest())
    print(json.dumps(data,indent=2,sort_keys=True))

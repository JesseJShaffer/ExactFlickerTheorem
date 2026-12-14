"""Exact #171 bank, two physical waves, #163 lifted cells and rational Gram replay.
No receipt or precomputed prime list is an evaluator input.
"""
from array import array
from bisect import bisect_right
from collections import Counter
from fractions import Fraction as Q
from math import isqrt, prod
import json
from hashlib import sha256
# Bank and placed-row construction specialized from the v3.47B clean room.

MISSION = "P4-LEG-V350B-TAIL98-LARGE-LCM-SPLIT"
STARTS = {3: 42918, 4: 811944, 5: 18306703, 6: 413851892, 7: 9587896482}
OPS = Counter()


def pair(x):
    return [x.numerator, x.denominator]


def pulse(q, x):
    return x // q - (x-1) // q


def cube_root(u):
    a, b = 0, u+1
    while a+1 < b:
        m = (a+b)//2
        if m*m*m <= u:
            a = m
        else:
            b = m
    return a


def seed(limit):
    primes = []
    for x in range(2, limit+1):
        clear = True
        for p in primes:
            if p*p > x:
                break
            OPS["bPulse_seed"] += 1
            if pulse(p,x):
                clear = False
                break
        if clear:
            primes.append(x)
    return primes


def extend_bank(limit):
    """#171 extendBankLead in square-bounded rounds, clipped odd slots in each tile.
    The mark q itself is never removed. A round uses only the previous prime bank.
    """
    M = min(127, limit)
    ps = array("I", seed(M))
    while M < limit:
        T = min(limit, (M+1)*(M+1)-1)
        old = ps[:bisect_right(ps, isqrt(T))]
        low = M+1
        while low <= T:
            high = min(T, low + 2097151)
            origin = low | 1
            size = (high-origin+2)//2
            clear = bytearray([1])*size
            for q in old:
                if q == 2:
                    continue
                if q*q > high:
                    break
                first = q * (max(q, (origin+q-1)//q) | 1)
                j0 = (first-origin)//2
                if j0 >= size:
                    continue
                for j in range(j0, size, q):
                    clear[j] = 0
                OPS["extendBankLead_wave_marks"] += 1+(size-1-j0)//q
            ps.extend(origin+2*i for i,bit in enumerate(clear) if bit)
            low = high+1
        M = T
        OPS["extendBankLead_rounds"] += 1
    OPS["promoted_primes"] += len(ps)
    return ps


def stage(n, base):
    W = prod(base[:n+1])
    end = (9*base[n+1]*base[n+1]*W+3)//4
    U = (end+2)*W-1
    z = cube_root(U)
    y = cube_root(U//(z+1))
    assert U < (z+1)*(y+1)*(y+1)*(y+1) and 2*W < (z+1)*(y+1)
    return W, end, z, y


def fresh(n, t, base):
    W, end, _, _ = stage(n, base)
    inherited = max(stage(n-1, base)[1], 4483 if n == 3 else 0)
    s = isqrt(t*W)
    return (1 <= t <= end and inherited < t*base[n] and
            s*s < t*W and (t+2)*W <= (s+1)*(s+1))


def physical(n, t, primes):
    """Full P-1 count, with every eligible a,p incidence retained on its own address."""
    W, end, z, y = stage(n, primes)
    L, U = t*W, (t+2)*W-1
    assert fresh(n, t, primes) and primes[n+1] <= z
    units = bytearray([1]) * W    # addresses L+2i+1, across both waves
    for q in primes[1:n+1]:
        for i in range(q//2, W, q):
            units[i] = 0
    phi = prod(q-1 for q in primes[:n+1])
    assert units.count(1) == 2*phi
    clear = units.copy()
    amin = bisect_right(primes, y)
    amax = bisect_right(primes, isqrt(U//(z+1)))
    pmin = bisect_right(primes, z)
    pmax = isqrt(U//2)
    A = array("I", [0])*W
    other = {}
    for a in primes[amin:amax]:
        for i in range((a*((L//a+1) | 1)-L)//2, W, a):
            if units[i]:
                if A[i]:
                    other.setdefault(i, []).append(a)
                else:
                    A[i] = a
    triples = []
    freq = Counter()
    strikes = 0
    for k in range(n+1, bisect_right(primes, isqrt(U))):
        p = primes[k]
        first = p * ((L//p+1) | 1)
        if first > U:
            continue
        j0 = (first-L)//2
        strikes += 1+(W-1-j0)//p
        active = k >= pmin and p <= pmax and p*(y+1)*(y+1) <= U
        for i in range(j0, W, p):
            clear[i] = 0
            if not active or not A[i]:
                continue
            x = L+2*i+1
            u = x//p
            if u < 2*p:
                continue
            for a in (A[i], *other.get(i, ())):
                if a > u//a:
                    continue
                # #010/#013/#163. Cross-check the physical intersection by U's lifted digit.
                wave, slot = divmod(U, a)
                b, rem = divmod(wave, p)
                assert y < a <= z < p and p*a > 2*W and a <= b < (y+1)*(y+1)
                assert p*a*b == x and slot + a*rem == U-x < 2*W
                assert pulse(p, x) and pulse(a, x) and units[(b % W)//2]
                freq[x] += 1
                triples.append((a,p,b,x))
    OPS["blockPure_late_wave_marks"] += strikes
    OPS["lifted_quotient_remainder_identity"] += len(triples)
    assert max(freq.values(), default=0) <= 2
    P = clear.count(1)
    shadow = sum(1 for i in range(W) if units[i] and not clear[i])
    assert P + shadow == 2*phi
    return P, shadow, triples, Counter(freq.values())


def mid_hits(b, mid, y):
    """Read all distinct mid-bank sources and peel their vertical powers."""
    hits = []
    rem = b
    for q in mid:
        if q*q > rem:
            break
        if rem % q == 0:
            hits.append(q)
            while rem % q == 0:
                rem //= q
    if 1 < rem <= y:
        hits.append(rem)
    return tuple(hits)


def subsets(hits):
    data = [(1,1,())]
    for p in hits:
        data += [(d*p,-sign,s+(p,)) for d,sign,s in data]
    return data


def prefix_rank(n, bank):
    # Two physical waves share this unit bitmap. Read its inclusive prefix by quotient.
    W = prod(bank[:n+1])
    bits = bytearray([1])*W
    for p in bank[:n+1]:
        for r in range(0, W, p):
            bits[r] = 0
    pref = array("I")
    count = 0
    for bit in bits:
        count += bit
        pref.append(count)
    assert count == prod(p-1 for p in bank[:n+1])

    def rank(x):
        wave, slot = divmod(x, W)
        return wave*count + pref[slot]
    return rank


def optimizer(mid, cut):
    supp = {1: (1, 1, ())}
    for p in mid:
        if p > cut:
            break
        for d, (sign, den, factors) in list(supp.items()):
            if d*p <= cut:
                supp[d*p] = (-sign, den*(p-1), factors+(p,))
    # G = g / scale and lambda(d) = w[d] / g, all divisions here are exact.
    scale = prod(p-1 for p in mid if p <= cut)
    mass = {d: scale//den for d, (_,den,_) in supp.items()}
    g = sum(mass.values())
    w = {d: sign*d*sum(v for e,v in mass.items() if pulse(d,e))
         for d,(sign,_,_) in supp.items()}
    assert w[1] == g and all(abs(v) <= g for v in w.values())
    return supp, scale, g, w


def digest(rows):
    sha = sha256()
    for row in rows:
        sha.update((" ".join(map(str,row))+"\n").encode())
    return sha.hexdigest()


def grouped(n, t, W, y, P, mid, cut, census, counts, rank):
    supp, scale, g, w = optimizer(mid, cut)
    factors, weights, mult = {}, Counter(), Counter()
    L, U = t*W, (t+2)*W-1
    A = counts[1]
    # Common integer denominator g² rad handles every rational entry, including m=1.
    rad = prod(p for p in mid if p <= cut)
    den = g*g*rad
    def frac(i):
        return pair(Q(i, den))
    def err(m):
        return rad*counts[m]-A*(rad//m)
    raw = tri = main = 0
    for d, wd in w.items():
        for e, we in w.items():
            union = set(supp[d][2]) | set(supp[e][2])
            m = prod(union)
            assert pulse(d,m) and pulse(e,m) and pulse(m,rad)
            factors[m] = union
            weights[m] += wd*we
            mult[m] += 1
            term = wd*we*err(m)
            raw += term
            tri += abs(term)
            main += wd*we*(rad//m)
    assert main == g*scale*rad
    assert weights[1] == g*g
    for p in mid:
        if p in w:
            assert weights[p] == 2*w[p]*g+w[p]*w[p]
    small = large = bound = off = grouped_tri = mean = 0
    ratios = [[0,1,0], [0,1,0]]
    cases = Counter()
    full = Counter()
    records = []
    for m,c in sorted(weights.items()):
        k = len(factors[m])
        max_pairs = prod(3 for _ in range(k))
        assert mult[m] <= max_pairs and (mult[m] == max_pairs) == (m in supp)
        full[(k, mult[m], max_pairs)] += 1
        side = int(m > y)
        # m is a product of non-prefix primes. m*u is a unit iff u is.
        Z = rank(U//m)-rank((L-1)//m)
        records.append((m,c,counts[m],Z,mult[m]))
        assert counts[m] <= (2-side)*Z
        if m >= (y+1)*(y+1):
            assert counts[m] == 0
        a,b,_ = ratios[side]
        if Z and (counts[m]*b > a*Z or not ratios[side][2]):
            ratios[side] = [counts[m],Z,m]
        cases["large" if side else "small"] += 1
        if side:
            large += c*err(m)
            bound += max(c,0)*Z*rad - c*A*(rad//m)
            off += max(c,0)*2*Z*rad - c*A*(rad//m)
            cases["large_positive"] += int(c>0)
        else:
            small += c*err(m)
        grouped_tri += abs(c*err(m))
        mean += c*(rad//m)
    cell = 0
    for hits, freq in census.items():
        sw = sum(w.get(d,0) for d,_,_ in subsets(hits))
        cell += freq*sw*sw
    assert mean == main and raw == small+large and cell*rad == A*main+raw
    assert abs(raw) <= grouped_tri <= tri and large <= bound <= off
    OPS["lambda2Weight"] += len(weights)
    OPS["cap2_large_charge"] += cases["large"]
    credit=sum(2*w[p]*w[p]*abs(err(p)) for p in mid if p in w)
    assert tri-grouped_tri >= credit
    OPS["main_minimum"] += 1
    budget = min(A*main, grouped_tri, small+bound)
    return dict(cut=cut, support=len(w), ordered=len(w)*len(w), image=len(weights), bands=cases,
        # For each class record rank, actual pairs, complete pairs, number of m.
        collision_histogram=[[*k,v] for k,v in sorted(full.items())],
        fiber_ratios_A_Z_m=[r if r[2] else None for r in ratios],
        G=pair(Q(g,scale)), weight_denominator=g*g, matrix_sha256=digest(records),
        prime_credit=frac(credit),inverseG=frac(mean), main=frac(A*mean), signed=frac(raw), form=frac(cell*rad),
        small=frac(small), large=frac(large), saved_triangle=frac(tri-grouped_tri),
        reduction_factor=pair(Q(tri,grouped_tri)) if grouped_tri else None,
        EFT_OFF=dict(weighted_triangle=frac(tri), large_centered_upper=frac(off)),
        EFT_ON=dict(grouped_triangle=frac(grouped_tri),large_centered_upper=frac(bound)),
        tail98_at_cut=raw <= A*main, tail99_at_cut=A*main+budget < P*den,
        exact_budget=A*main+raw < P*den, grouped_budget=A*main+grouped_tri < P*den)


def profile(n, t, bank, physical_data):
    W, _, z, y = stage(n,bank)
    P, shadow, rows, fibers = physical_data
    mid = bank[n+1:bisect_right(bank,y)]
    counts, census = Counter(), Counter()
    rank = prefix_rank(n,bank)
    U = (t+2)*W-1
    example = None
    for a,p,b,x in rows:
        hits = mid_hits(b,mid,y)
        census[hits] += 1
        for m,_,_ in subsets(hits):
            assert pulse(m,b) and U%(m*p*a) == U%a+a*((U//a)%p)
            assert m < (y+1)*(y+1)
            counts[m] += 1
            OPS["cap2_lcm_address_lift"] += 1
            if example is None or m > example["m"]:
                example = dict(x=x, wave=x//W, slot=x%W, a=a,p=p,b=b,m=m,
                               mid=list(hits),U=U,t_wave=U//a,r_slot=U%a,rem=U-x)
    assert len(rows) == counts[1] and max(fibers) <= 2
    assert rank(U)-rank(t*W-1) == P+shadow
    cuts = [isqrt(y),isqrt(isqrt(y*y*y))]
    wall=(y+1)*(y+1)
    assert max(b for _,_,b,_ in rows)<wall
    OPS["cap2DivCount_vanish"]+=len(rows)
    return dict(n=n,t=t,W=W,z=z,y=y,blockPure=P,shadow=shadow,cap2Card=len(rows),
        spill4=census[()],example=example,wall=wall,max_b=max(b for _,_,b,_ in rows),
        wall_error=pair(Q(-len(rows),wall)),rows_sha256=digest(sorted(rows)),
        fibers={str(k):v for k,v in sorted(fibers.items())},
        forms=[grouped(n,t,W,y,P,mid,c,census,counts,rank) for c in cuts])


def fresh_domain(n, bank):
    """Disjoint maximal runs of starts between successive squares.
    Compress the prime test on physical cells by its two possible truth values.
    """
    W, end, _, _ = stage(n,bank)
    lo = max(stage(n-1,bank)[1],4483 if n==3 else 0)//bank[n]+1
    j0, j1 = isqrt(lo*W), isqrt(end*W)
    total = runs = first = last = 0
    for j in range(j0,j1+1):
        low = max(lo,j*j//W+1)
        high = min(end,(j+1)*(j+1)//W-2)
        if low <= high:
            assert low > last and j*j < low*W and (high+2)*W <= (j+1)*(j+1)
            if not first:
                first = low
            last = high
            total += high-low+1
            runs += 1
    # A multiple of any bank member excluded by the prefix exceeds that member
    # even at the first start. Thus every rejected slot is composite for all t.
    assert first*W > bank[n]
    free = forced = 0
    for r in range(W):
        owner = next((p for p in bank[:n+1] if pulse(p,r+W)),None)
        if owner is not None:
            assert W//owner*owner == W and r//owner*owner == r
            forced += 1
        else:
            free += 1
        # The only remaining variable is the physical P-1 indicator i.
        for i in ((0,) if owner else (0,1)):
            lane = int(owner is None)
            assert lane*i+lane*(1-i)==lane and lane*i==i
    assert free == prod(p-1 for p in bank[:n+1]) and free+forced == W
    OPS["squareGap_runs"] += runs
    OPS["board_grid_slots"] += W
    out = dict(n=n,W=W,lo=lo,end=end,fresh=total,first=first,last=last,runs=runs,
               phi=free,forced_composite_slots=forced,unit_occurrences=2*free*total,
               all_starts_symbolic=total,physical_counts=0)
    if n <= 3:
        # Also test both identities numerically at every start on these stages.
        # At each placed x ≥ lo W, compare unit survival with the generated bank.
        ceiling=(end+2)*W-1
        assert bank[-1] >= ceiling
        bits = bytearray([1])*W
        for p in bank[:n+1]:
            for r in range(0,W,p):
                bits[r]=0
        lives = bytearray(bits)*(end+2-lo)
        for p in bank[n+1:bisect_right(bank,isqrt(ceiling))]:
            for j in range(max(p*p,((lo*W+p-1)//p)*p)-lo*W,len(lives),p):
                lives[j]=0
        numeric = 0
        P, C = {}, {}
        for j in range(lo,end+2):
            offset=(j-lo)*W
            tile=lives[offset:offset+W]
            P[j] = tile.count(1)
            C[j] = bytearray(a-b for a,b in zip(bits,tile)).count(1)
        for t in range(lo,end+1):
            if not fresh(n,t,bank):
                continue
            expected=bisect_right(bank,(t+2)*W-1)-bisect_right(bank,t*W-1)
            assert P[t]+P[t+1] == expected and expected+C[t]+C[t+1] == 2*free
            numeric += 1
        assert numeric == total
        out["physical_counts"]=numeric
    return out


def stage_three(bank):
    # Independently enumerate the entire transposed stage, including overlaps.
    W,end,z,y=stage(3,bank)
    U=(end+2)*W-1
    mid=bank[4:bisect_right(bank,y)]
    allowed={t for t in range(1,end+1) if fresh(3,t,bank)}
    rows={t:[] for t in allowed}
    for a in bank[bisect_right(bank,y):bisect_right(bank,isqrt(U//(z+1)))]:
        for p in bank[bisect_right(bank,z):bisect_right(bank,min(isqrt(U//2), U//(a*a)))]:
            for b in range(max(a,(2*p+a-1)//a), U//(a*p)+1):
                if any(pulse(q,b) for q in bank[:4]):
                    continue
                x=p*a*b
                j=x//W
                hits=tuple(v for v in mid if pulse(v,b))
                assert len(hits)<=2
                for t in (j-1,j):
                    if t in rows:
                        rows[t].append(hits)
    pure={t:bisect_right(bank,(t+2)*W-1)-bisect_right(bank,t*W-1) for t in allowed}
    margin={t:pure[t]-rows[t].count(()) for t in allowed}
    trough=[t for t,u in margin.items() if (t-1 not in allowed or u<margin[t-1])
            and (t+1 not in allowed or u<=margin[t+1])]
    anchors=[1,*mid]
    lookup={c:optimizer(mid,c)[1:] for c in anchors}
    passes=Counter()
    best_loss=0
    for t in trough:
        hit=rows[t]
        for c,(l,g,w) in lookup.items():
            cell=0
            for h in hit:
                sw=g+sum(w.get(p,0) for p in h)
                cell+=sw*sw
            assert cell <= 2*len(hit)*l*g
            # No large groups at c=11. The signed small cost suffices there.
            if cell < pure[t]*g*g:
                passes[c]+=1
        loss=pure[t]-sum(11 not in h for h in hit)
        assert loss > 0
        if not best_loss or loss<best_loss:
            best_loss=loss
    assert passes[11]==len(trough)
    OPS["stage3_support_tests"]=len(trough)*len(anchors)
    return dict(fresh=len(allowed),rows=sum(map(len,rows.values())),troughs=len(trough),
        distinct_cut_classes=anchors,tail98_over_troughs=len(trough),
        tail99_witness_cut=11,tail99_min_margin=best_loss,tail99_over_troughs=passes[11],
        exact_form_passes={str(c):passes[c] for c in anchors})


def main():
    assert __debug__
    base=seed(59)
    ps=extend_bank(isqrt((STARTS[7]+2)*stage(7,base)[0]-1))
    assert list(ps[:len(base)])==base
    blocks=[profile(n,t,ps,physical(n,t,ps)) for n,t in STARTS.items()]
    domains=[fresh_domain(n,ps) for n in range(2,7)]
    s3=stage_three(ps)
    assert domains[1]["fresh"]==s3["fresh"]
    for row in blocks:
        if row["n"] in (4,5,6):
            domains[row["n"]-2]["physical_counts"]+=1
    print(json.dumps(dict(mission=MISSION,all_checks_ok=True,native_operator_receipts=OPS,
        prime_bank_card=len(ps),bank_max=ps[-1],stages=blocks,stage3=s3,domains=domains,
        scope="Every fresh start by square runs and symbolic unit-slot cases. Numerical totals only at physical_counts plus the stage 7 witness.",
        spare_center="A zero count has error -cap2Card/m."),sort_keys=True,indent=2))


if __name__=="__main__":
    main()

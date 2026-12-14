"""Exact #171 bank, two physical waves, #163 lifted cells and rational Gram replay.
No receipt or precomputed prime list is an evaluator input.
"""
from array import array
from bisect import bisect_right
from collections import Counter
from fractions import Fraction as Q
from math import comb, isqrt, prod
import json

MISSION = "P4-LEG-V347B-QUAD-MAJORANT-AND-SQFREE-DEPTH"
STARTS = {3: 42918, 4: 811944, 5: 18306703, 6: 413851891, 7: 9587896482}
SURVEY_CUT = {3: 11, 4: 30, 5: 100, 6: 250, 7: 695}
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
    cap1, cap4 = 0, 0
    A = array("I", [0])*W
    other = {}
    for a in primes[amin:amax]:
        cap1 += max(0, bisect_right(primes, min(pmax, U//(a*a))) - pmin)
        cap4 += (2*phi+a-1)//a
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
    return clear.count(1), triples, Counter(freq.values()), cap1, cap4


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


def marks(n, t, primes, triples):
    W, _, z, y = stage(n, primes)
    mid = primes[n+1:bisect_right(primes,y)]
    # Split at the exact harmonic median, then compare with the frozen tick version.
    def median(f):
        vals = [f(p) for p in mid]
        total, mass = sum(vals), 0
        for p,v in zip(mid, vals):
            mass += v
            if 2*mass >= total:
                return p
    split = median(lambda p: Q(1,p))
    assert split == median(lambda p: 1000000000000//p)
    census = Counter()
    multiplicity = Counter(x for _,_,_,x in triples)
    protected = 0
    example = {}
    for a,p,b,x in triples:
        hits = mid_hits(b, mid, y)
        # An independent bank read at b, including the base and p^2 boundary.
        assert 1 < b <= primes[-1] and isqrt(b) <= y
        assert (not hits) == (primes[bisect_right(primes,b)-1] == b)
        # Every supported LCM divides the product of these distinct sources.
        # When this product clears y, even an unfiltered rival is impossible.
        radical = prod(hits)
        if radical > y:
            assert multiplicity[x] == 1 and x//radical == p*a*(b//radical)
            protected += 1
        census[hits] += 1
        if not example or len(hits) > len(example["mid_sources"]):
            u,v = divmod((t+2)*W-1,a)
            example = dict(W=W, wave=x//W, slot=x%W, address=x, a=a, p=p, b=b,
                           x_div_p=a*b, mid_sources=hits, U_div_a=u, U_mod_a=v, carry=u%p)
    OPS["midBankOmega"] += len(triples)
    return mid, split, census, example, protected


def subsets(hits):
    data = [(1,1,())]
    for p in hits:
        data += [(d*p,-sign,s+(p,)) for d,sign,s in data]
    return data


def odd_check(s, limit):
    front = 1
    for j,p in enumerate(reversed(s), 1):
        front *= p
        if j % 2 and front*p > limit:
            return False
    assert front <= limit
    return True


def geode(deg, r):
    return sum((-1 if j % 2 else 1)*comb(r, j) for j in range(deg+1))


def rank_profile(census, split, mid):
    hist = Counter()
    diag = 0
    counts = Counter()
    for hits, freq in census.items():
        r = len(hits)
        hist[r] += freq
        a = bisect_right(hits, split)
        b = r-a
        diag += freq*(9*geode(5, r)+comb(a, 2)*comb(b, 2)*(r-5))
        for d,_,_ in subsets(hits):
            counts[d] += freq
    OPS["P5_2D_diag_m2"] += counts[1]
    scores = {str(deg): sum(freq*geode(deg,r) for r,freq in hist.items()) for deg in (0,2,4,6)}
    assert diag == 9*hist[0] and scores["6"] == hist[0]
    return dict(mid_primes=len(mid), harmonic_split=split, ranks=[hist[i] for i in range(7)],
                spill4=hist[0], P5_2D_diag_m2_over_9=pair(Q(diag,9)), bonf=scores,
                unrestricted_Bonf6_terms=sum(comb(len(mid),j) for j in range(7))), counts


def quadratic(n, primes, mid, D, P, census, counts):
    """Exact diagonal optimizer evaluated once on cells and once on ordered LCM pairs."""
    supp = {1:(1,1,())}
    for p in mid:
        if p > D:
            break
        for d,(sign,phi,S) in list(supp.items()):
            if p*d <= D:
                supp[p*d] = (-sign, phi*(p-1), S+(p,))
    mass = {d: Q(1, phi) for d,(_,phi,_) in supp.items()}
    G = sum(mass.values())
    harmonic = Q(0)
    fibers = Counter()
    for m in range(1,D+1):
        if all(not pulse(p,m) for p in primes[:n+1]):
            rad = prod(p for p in mid if p <= m and pulse(p,m))
            assert rad in supp
            fibers[rad] += Q(1,m)
            harmonic += Q(1,m)
    assert harmonic <= G and all(fibers[d] <= mass[d] for d in supp)
    w = {d: sign*d*sum(v for e,v in mass.items() if pulse(d,e))/G
         for d,(sign,_,_) in supp.items()}
    assert w[1] == 1 and max(map(abs,w.values())) <= 1
    quad = Q(0)
    naive = odd = bad = 0
    limit = D*D
    for hits,freq in census.items():
        subs = subsets(hits)
        sw = sum(w.get(d,0) for d,_,_ in subs)
        quad += freq*sw*sw
        val = sum(sign for d,sign,_ in subs if d <= D)
        upper = sum(sign for d,sign,s in subs if odd_check(s,limit))
        assert upper >= int(not hits)
        odd += freq*upper
        naive += freq*val
        bad += freq*int(val < int(not hits))
    coh,tri,unitri,lcm_form,main_form = (Q(0) for _ in range(5))
    lcm_keys = set()
    for d,wd in w.items():
        for e,we in w.items():
            l = d*prod(p for p in supp[e][2] if not pulse(p,d))
            lcm_keys.add(l)
            assert pulse(d,l) and pulse(e,l)
            ww = wd*we
            err = counts[l] - Q(counts[1],l)
            coh += ww*err
            tri += abs(ww*err)
            unitri += abs(err)
            lcm_form += ww*counts[l]
            main_form += ww/l
    main = counts[1]/G
    assert main_form == 1/G and quad == lcm_form == main+coh
    assert quad >= census[()] and abs(coh) <= tri <= unitri
    y = stage(n,primes)[3]
    large = [v for v in lcm_keys if v>y]
    OPS["ordered_lcm_entries"] += len(w)*len(w)
    OPS["odd_step_cells"] += counts[1]
    return dict(D_cut=D,D_card=len(supp),G_exact=pair(G),coprime_harmonic=pair(harmonic),
                large_lcms=len(large), large_lcm_hits=sum(counts[d] for d in large),
                harmonic_fibers_pass=True, lcm_distinct=len(lcm_keys), main_over_P=pair(main/P),
                quad_over_P=pair(quad/P),coh_err_over_P=pair(coh/P),tri_err_over_P=pair(tri/P),
                main_plus_tri_over_P=pair((main+tri)/P), main_plus_unweighted_over_P=pair((main+unitri)/P),
                quad_lt_blockPure=quad<P, main_plus_tri_lt_blockPure=main+tri<P,
                odd_step_limit=limit,odd_step_total=odd,naive_total=naive,naive_bad_rows=bad)


def exhaustive_three(primes):
    """Reverse generation, by a,p,b in that order. Each x belongs to two starts before clipping."""
    W,end,z,y = stage(3,primes)
    U = (end+2)*W-1
    allowed = {t for t in range(1,end+1) if fresh(3,t,primes)}
    mid = primes[4:bisect_right(primes,y)]
    spill,score,rows = Counter(),Counter(),Counter()
    # At D = 11 only the unit and 11 are available, with best weights 1 and -1.
    q11 = Counter()
    for a in primes[bisect_right(primes,y):bisect_right(primes,isqrt(U//(z+1)))]:
        for p in primes[bisect_right(primes,z):bisect_right(primes,min(isqrt(U//2),U//(a*a)))]:
            for b in range(max(a,(2*p+a-1)//a),U//(p*a)+1):
                if any(pulse(v,b) for v in primes[:4]):
                    continue
                x = p*a*b
                j = x//W
                for t in (j-1,j):
                    if t in allowed:
                        r = sum(pulse(v,b) for v in mid)
                        assert r <= 2
                        rows[t] += 1
                        q11[t] += 1-pulse(11,b)
                        spill[t] += int(primes[bisect_right(primes,b)-1]==b)
                        score[t] += geode(2,r)
    pure = {t: bisect_right(primes,(t+2)*W-1)-bisect_right(primes,t*W-1) for t in allowed}
    gap = {t:pure[t]-spill[t] for t in allowed}
    assert len(allowed)==50336 and all(spill[t]==score[t] for t in allowed)
    assert all(P>0 for P in pure.values())
    worst = max(allowed, key=lambda t: (Q(spill[t],pure[t]),-t))
    ratio = Q(spill[worst],pure[worst])
    assert Q(spill[STARTS[3]],pure[STARTS[3]]) == ratio
    assert all(spill[t] <= q11[t] <= rows[t] for t in allowed)
    OPS["reverse_stage_three_rows"] += sum(rows.values())
    return dict(fresh=len(allowed),Bonf2_exact=len(allowed),cap_rows=sum(rows.values()),
                quad_D11_strict=sum(q11[t]<pure[t] for t in allowed),
                min_D11_margin=min(pure[t]-q11[t] for t in allowed),
                min_margin=min(gap.values()),worst_ratio=pair(ratio),first_worst_t=worst,
                troughs=sum((t-1 not in gap or g<gap[t-1]) and (t+1 not in gap or g<=gap[t+1])
                            for t,g in gap.items()))


def replay_stage(n,t,primes):
    W, end, z, y = stage(n, primes)
    P,rows,fibers,cap1,cap4 = physical(n,t,primes)
    mid,split,census,example,protected = marks(n,t,primes,rows)
    prof,counts = rank_profile(census,split,mid)
    assert sum(prof['ranks']) == len(rows) == sum(i*j for i,j in fibers.items())
    cuts = {"survey":SURVEY_CUT[n],"floor":isqrt(isqrt(y*y*y))}
    forms = {key:quadratic(n,primes,mid,D,P,census,counts) for key,D in cuts.items()}
    if n == 7:
        assert example["b"] == 31367009 and prof["bonf"]["4"] == prof["spill4"]+1
    neighbors = {}
    margin = P-prof["spill4"]
    if n <= 6:
        for j in (t-1,t+1):
            if fresh(n,j,primes):
                count,tr,_,_,_ = physical(n,j,primes)
                neighbors[str(j)] = count-sum(primes[bisect_right(primes,b)-1]==b for _,_,b,_ in tr)
    trough = (str(t-1) not in neighbors or margin<neighbors[str(t-1)]) and (
              str(t+1) not in neighbors or margin<=neighbors[str(t+1)])
    return dict(n=n,W=W,t=t,scanEnd=end,z=z,y=y,blockPure=P,cap2Card=len(rows),
                physical_fibers={str(i):j for i,j in fibers.items()}, max_mult_per_x=max(fibers),
                max_rank_example=example, large_mid_radical_unique_rows=protected, spill_profile=prof, margin=margin,
                adjacent_fresh_margins=neighbors if n<7 else None,marginTrough=trough if n<7 else None,
                EFT_ON=forms, EFT_OFF=dict(Cap1=cap1,Cap4=cap4,Cap4_double=2*cap4,
                Bonf6_terms=prof["unrestricted_Bonf6_terms"],naive_by_cut={k:v["naive_total"] for k,v in forms.items()}))


def main():
    assert __debug__
    base = seed(61)
    ps = extend_bank(isqrt((STARTS[7]+2)*stage(7,base)[0]-1))
    assert list(ps[:len(base)]) == base
    stages = [replay_stage(n,t,ps) for n,t in STARTS.items()]
    adjacent = replay_stage(6,STARTS[6]+1,ps)
    assert all(r['marginTrough'] for r in stages[:3]) and not stages[3]['marginTrough']
    assert adjacent['marginTrough'] and adjacent['margin'] < stages[3]['margin']
    total = sum(row["cap2Card"] for row in stages[1:])
    assert total == 373417 and all(row["max_mult_per_x"] <= 2 for row in stages)
    _,_,z,y = stage(8,ps)
    tail = [prod(ps[9:9+j]) for j in (5,6)]
    assert (z,y) == (4549705,27457) and tail[0] < (y+1)*(y+1) <= tail[1]
    witness = [(d,v) for d,v,_ in subsets((23,29,31)) if d <= 700]
    assert sorted(d for d,_ in witness) == [1,23,29,31,667] and sum(v for _,v in witness)==-1
    report = dict(mission=MISSION,all_checks_ok=True,bank_max=ps[-1],bank_card=len(ps),
                  native_operator_receipts=OPS,stages=stages,stage6_adjacent_trough=adjacent,physical_rows_n4_n7=total,
                  n3_exhaustive=exhaustive_three(ps),n8=dict(z=z,y=y,tail5=tail[0],tail6=tail[1],max_rank=5),
                  naive_witness=dict(b=20677,D_cut=700,filtered_terms=witness,value=-1))
    print(json.dumps(report,indent=2,sort_keys=True))


if __name__ == "__main__":
    main()

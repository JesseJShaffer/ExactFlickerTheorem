"""Integer replay of the dual scan, transposed candidate ranks and PARK-01 shells."""
from collections import Counter, defaultdict
from math import comb, isqrt
import json

LOCK_LIMIT = 100_000_000
SHELLS = 20_000
TOP = (SHELLS+1)*(SHELLS+1)-1
OPS = Counter()


def pulse(d, x):
    return x // d - (x - 1) // d


def cube(x):
    return x*x*x


def root(n, fn):
    lo, hi = 0, 1
    while fn(hi) <= n:
        lo, hi = hi, hi+hi
    while lo+1 < hi:
        m = (lo+hi)//2
        if fn(m) <= n:
            lo = m
        else:
            hi = m
    return lo


def lead_bank(limit):
    """#171 extendBankLead, frozen previous bank up to each square horizon."""
    ps, head = [2], 2
    while head < limit:
        end = min(head*head, limit)
        prior = tuple(p for p in ps if p*p <= end)
        for x in range(head+1, end+1):
            if not any(p*p <= x and pulse(p, x) for p in prior):
                ps.append(x)
        head = end
        OPS["extendBankLead"] += 1
    return ps


def unit6(x):
    return not (pulse(2, x) or pulse(3, x))


def squarefree(c, ps):
    for p in ps:
        if p*p > c:
            return True
        if pulse(p*p, c):
            return False
    raise ValueError("insufficient bank")


def reference(limit, ps):
    """Unstratified. Enumerate increasing prime sources with each depth >= 2."""
    rows = {}

    def grow(x, start):
        assert x not in rows
        rows[x] = True
        for i in range(start, len(ps)):
            p = ps[i]
            y = x*p*p
            if y > limit:
                break
            while y <= limit:
                grow(y, i+1)
                y *= p
    grow(1, 0)
    return rows.keys()


def skeletons(limit, ps):
    """Squarefree core followed by every allowable S. Core 1 supplies all squares."""
    rows = {}
    for c in range(1, root(limit, cube)+1):
        if squarefree(c, ps):
            d = cube(c)
            for s in range(1, isqrt(limit//d)+1):
                x = s*s*d
                assert x not in rows
                rows[x] = s, c
    OPS["powerful_iff_nestingDoll_r1"] += len(rows)
    return rows


def flicker(A, t, r, ps):
    """Physical grid to quotient zone, retaining the source depths and both cofactors."""
    assert 0 <= r < A
    x = u = A*t+r
    hits = []
    for p in ps:
        if p*p > u:
            break
        if pulse(p, u):
            power, e = p, 0
            while pulse(power, x):
                power *= p
                e += 1
                u //= p
            hits.append((p, e))
    else:
        raise ValueError("incomplete source bank")
    if u > 1:
        hits.append((u, 1))
    R = S = C = 1
    k = j = ell = shared = B = 0
    for p, e in hits:
        cb = min(e % 2, e//2)
        lin, sq = e % 2-cb, e//2-cb
        assert lin+2*sq+3*cb == e
        R *= p if lin else 1
        C *= p if cb else 1
        for _ in range(sq):
            S *= p
        k += lin
        j += int(sq > 0)
        ell += cb
        shared += int(sq > 0)*cb
        B += sq
    assert k+j+ell-shared == len(hits) and k+2*B+3*ell == sum(e for p,e in hits)
    assert x == R*S*S*cube(C)
    OPS["canonicalRSCOf"] += 1
    if hits:
        p, e = hits[-1]
        d = 1
        for _ in range(e):
            d *= p
        m = x//d
        assert x == m*d and not pulse(p, m) and x//p == m*(d//p)
        OPS["pulseGrid_to_quotientZone"] += 1
    return R, S, C, hits, [k,j,ell,shared,B]


def product(x, k):
    value = 1
    for _ in range(k):
        value *= x
    return value


def bonf(d, rank):
    return sum((-1 if j % 2 else 1)*comb(rank, j) for j in range(d+1))


def scan_end(w, q):
    return (9*q*q*w+3)//4


def stages(ps):
    """#171 primorial generation. Independently find the first clear address anew."""
    W = 1
    prior, marks, records, failed = [], [], [], []
    for n, p in enumerate(ps[:31]):
        W *= p
        marks.append(W)
        prior.append(p)
        q = next(x for x in range(2, W+2) if all(not pulse(d, x) for d in prior))
        assert q == ps[n+1] and p < q < 2*p
        if n < 2:
            continue
        end = scan_end(W, q)
        U = (end+2)*W-1
        z = root(U, cube)
        y = root(U//(z+1), cube)
        assert cube(z) <= U < cube(z+1)
        assert (z+1)*cube(y) <= U < (z+1)*cube(y+1)
        k = 3*isqrt(W)+1
        assert U < 3*q*q*W*W
        ninth = cube(cube(k))-U*U
        slack = (z+1)*cube(k)-U
        assert min(ninth, slack) > 0 and p <= y <= min(z, k-1)
        aux = 512*512*W - 81*product(q,8)
        if aux <= 0:
            failed.append(n)
        if n >= 16:
            ratio, rem = divmod(W, marks[n-8])
            assert not rem and marks[n-8] >= 223092870
            assert product(q, 8) < product(2, 36)*ratio and aux > 0
        # Search even degrees directly, then compare with the integer log schedule.
        bound = (y+1)*(y+1)
        degree = 0
        while bound > product(q, degree+1):
            degree += 2
        v, log_index = bound-1, 0
        while v >= q:
            v //= q
            log_index += 1
        assert degree == 2*((log_index+1)//2)
        assert bound <= product(q, degree+1)
        for r in range(degree+1):
            assert bonf(degree, r) == int(r == 0)
        records.append(dict(n=n, W=W, base=p, q=q, scanEnd=end, scanTop=U,
                            scanCut=z, scanY=y, proof='base' if n < 16 else 'eight_steps',
                            ninth_slack=ninth, head_cap_slack=slack, auxiliary_slack=aux,
                            degree4_slack=q*q*cube(q)-bound, least_even_degree_test=degree))
    assert failed == [2,3,4,5,6,7]
    assert [r["n"] for r in records if r["degree4_slack"] >= 0] == [2,3,4,5,6]
    assert records[5]["least_even_degree_test"] == 6
    OPS["genPrimeAt"] = len(marks)
    OPS["scan_scale_of_ninth"] = len(records)
    return dict(rows=records, auxiliary_failed=failed, first_degree4_depth_miss=7)


def fresh(t, st, old):
    w, base = st["W"], st["base"]
    s = isqrt(t*w)
    return (1 <= t <= st["scanEnd"] and old < t*base
            and s*s < t*w and (t+2)*w <= (s+1)*(s+1))


def small_block_replay(ps, st):
    """Check every fresh dual start at stage two against the actual wide leaks."""
    w, q, z, y = (st[k] for k in ("W", "q", "scanCut", "scanY"))
    assert w == 30
    old = scan_end(w//st["base"], st["base"])
    head = [d for d in ps if d <= y]
    mid = [d for d in head if d > st["base"]]
    units = [d for d in head if d <= st["base"]]
    source = [p for p in ps if z < p <= isqrt(st["scanTop"]) and q <= p]
    pool = set(ps)
    assert ps[-1] >= st["scanTop"]//(z+1)
    nblocks = cells = hits = 0
    ranks = Counter()
    for t in range(1,st["scanEnd"]+1):
        if not fresh(t,st,old):
            continue
        nblocks += 1
        lo, U = t*w, (t+2)*w-1
        score, indexed, direct = 0, [], []
        for p in source:
            if p*p > U:
                break
            # Direct shieldRows via wideLeaks on the physical cofactor band.
            for u in range(max((lo+p-1)//p,2*p), U//p+1):
                if u not in pool and all(not pulse(d, u) for d in head):
                    direct.append((p,u))
            if p*max(2*p,(y+1)*(y+1)) > U:
                continue
            # Cap2Set after quotient transposition, including the a=b diagonal.
            for a in ps:
                if p*a*a > U:
                    break
                if a <= y:
                    continue
                pa = p*a
                for b in range(max(a,(2*p+a-1)//a,(lo+pa-1)//pa),U//pa+1):
                    if any(pulse(d,b) for d in units):
                        continue
                    assert lo <= pa*b <= U and y < b < (y+1)*(y+1)
                    rank = sum(pulse(d,b) for d in mid)
                    ranks[rank] += 1
                    cells += 1
                    score += bonf(4,rank)
                    assert bonf(4,rank) == int(b in pool)
                    if not rank:
                        indexed.append((p,a*b))
        assert sorted(indexed) == sorted(direct) and score == len(direct)
        hits += score
    assert nblocks and cells and hits
    OPS["bonf4_score_exact_through_n6"] = nblocks
    return dict(n=2, fresh_dual_starts=nblocks, candidate_count=cells, ranks=ranks,
                exact_spill=hits, score4=hits, mismatches=0)


def stage_seven(ps, series):
    st = series[5]
    w, base, q, z, y = (st[k] for k in ("W","base","q","scanCut","scanY"))
    assert (w,base,q,z,y) == (9699690,19,23,482004,6147)
    a = next(i for i in ps if i > y)
    p = next(i for i in ps if i > z)
    first = [i for i in ps if i > base][:5]
    b = 1
    for d in first:
        b *= d
    x = p*a*b
    t, r = divmod(x,w)
    u, rem = divmod(x,p)
    L, U = t*w, (t+2)*w-1
    assert fresh(t,st,series[4]["scanEnd"])
    assert (t,a,p,b) == (9587896482,6151,482017,31367009)
    assert q <= p <= isqrt(U) and z < p and p*max(2*p,(y+1)*(y+1)) <= U
    assert y < a <= isqrt(U//(z+1)) and p <= U//(a*a)
    assert L <= x <= U and a <= b and 2*p <= a*b == u and rem == 0
    assert all(not pulse(d,b) for d in ps if d <= base)
    assert w*t+r == p*u+rem == x and U < (z+1)*cube(y+1)
    struck = [d for d in ps if base < d <= y and pulse(d,b)]
    R,S,C,hits,indexed = flicker(w,t,r,ps)
    assert hits == [(d,1) for d in first+[a,p]] and R == x and S == C == 1
    assert struck == first and indexed == [7,0,0,0,0]
    rank = len(struck)
    assert rank == 5 and b not in ps and bonf(4,rank) == 1 and bonf(6,rank) == 0
    assert bonf(4,rank) == comb(rank-1,4)
    OPS["stage_seven_cell_membership"] += 1
    OPS["midBankOmega"] += 1
    return dict(x=x, W=w, t_wave=t, r_slot=r, p=p, u_cof=u, rem=rem, a=a, b=b,
                inclusive_block=[L,U], shell=isqrt(L), hits=hits, indexed_RSC=indexed,
                distinct_mid_hits=struck, rank=rank, fresh=True, prime_indicator_b=0,
                EFT_OFF_fixed_four_cell=bonf(4,rank), EFT_ON_degree_six_cell=bonf(6,rank),
                guaranteed_block_excess_at_least=1, trough_status="unmeasured")


def locks(rows, ps):
    counts, examples = Counter(), {}
    for x, (s,c) in rows.items():
        if x > LOCK_LIMIT or not unit6(s):
            continue
        d = cube(c)
        A = 24*d
        t, r = divmod(x,A)
        u, rem = divmod(x,d)
        assert (t,r,u,rem) == ((s*s-1)//24,d,s*s,0)
        assert A*t+r == d*u+rem == x and pulse(d,x)
        R,S,C,hits,indexed = flicker(A,t,r,ps)
        assert (R,S,C) == (1,s,c)
        even = bool(pulse(2,c))
        tag = "even" if even else "odd"
        counts[tag] += 1
        counts["EFT_OFF_unscaled_failures"] += int(x%24 != c%24)
        scaled = 4*c if even else c
        assert x%24 == d%24 == scaled%24 and (x%24 != c%24) == even
        if (s,c) in ((5,2),(5,5)):
            examples[tag] = dict(x=x, S=s, C=c, A=A, t_wave=t, r_slot=r,
                                 d=d, u_cof=u, rem=rem, hits=hits, indexed_RSC=indexed,
                                 residue=x%24, scaled_slot=scaled)
    assert counts["odd"] == 5260 and counts["even"] == counts["EFT_OFF_unscaled_failures"] == 1847
    assert len(examples) == 2
    # Drop squarefreeness for the two positive identities only.
    for c in range(0,SHELLS+1):
        assert cube(c)%24 == (c if c%2 else 4*c)%24
    OPS["placed_cube_slot"] = counts["odd"]+counts["even"]
    return dict(canonical_address_ceiling=LOCK_LIMIT, S_unit_mod6=True, counts=counts,
                EFT_ON_scaled_failures=0, examples=examples, arbitrary_C=[0,SHELLS])


def shells(rows,ref):
    off = Counter(isqrt(x) for x in ref)
    all_hits = set()
    inner = defaultdict(list)
    max_core = root(TOP,cube)
    # Exhaustive for arbitrary C. A larger C has no possible S >= 1.
    for c in range(2,max_core+1):
        d = cube(c)
        for s in range(1,isqrt(TOP//d)+1):
            x = s*s*d
            n = isqrt(x)
            if n*n == x:
                continue
            assert 1 <= s <= n and n*n < x < (n+1)*(n+1)
            assert (n,c) not in all_hits
            all_hits.add((n,c))
    for x, (s,c) in rows.items():
        n = isqrt(x)
        if c == 1:
            assert n == s and n*n == x
        else:
            assert (n,c) in all_hits
            inner[n].append(c)
    hist = Counter()
    for n in range(1,SHELLS+1):
        h = 1+len(set(inner[n]))
        assert rows[n*n] == (n,1) and h == 1+len(inner[n]) == off[n]
        hist[h] += 1
    OPS["erdos942H_eq_one_add_hit_cores"] = SHELLS
    return dict(first=1, last=SHELLS, max_C=max_core, arbitrary_C_hits=len(all_hits),
                exclusive_violations=0, canonical_mismatches=0, H_histogram=hist,
                largest_H=max(hist), first_largest=next(n for n in range(1,SHELLS+1) if off[n]==max(hist)))


def check():
    ps = lead_bank(482017)
    # Independent finite check of the generating bank used for the shell enumeration.
    early = [p for p in ps if p <= isqrt(TOP)]
    assert early == [i for i in range(2,isqrt(TOP)+1)
                     if all(i % d for d in range(2,isqrt(i)+1))]
    assert ps[-1] == 482017 and all(ps[-1] % d for d in range(2,isqrt(ps[-1])+1))
    ref = reference(TOP, ps)
    rows = skeletons(TOP, ps)
    assert rows.keys() == ref
    scan = stages(ps)
    data = dict(mission="P4-LEG-V343B-HEADCAP-ADAPTIVE-GEODE", scan=scan,
                small=small_block_replay(ps,scan["rows"][0]), witness=stage_seven(ps,scan["rows"]),
                locks=locks(rows,ps), shells=shells(rows,ref), positive_powerful=len(ref),
                bank_horizon=ps[-1], native_operator_receipts=OPS, all_checks_ok=True)
    return data


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    print(json.dumps(check(),indent=2,sort_keys=True))

"""PARK-01. Integer identities on physical addresses. Run with Python 3, assertions enabled."""
from collections import Counter, defaultdict
from math import comb, isqrt
import json

TOP = 10_000_000_000
LOCK_LIMIT = 100_000_000
SHELLS = 10_000
AP_LIMIT = 1_000_000
OPS = Counter()


def pulse(d, x):
    return x // d - (x - 1) // d


def cube(x):
    return x*x*x


def fifth(x):
    return x*x*cube(x)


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


def locks(rows, ps):
    nr = Counter()
    for x, (s, c) in rows.items():
        if x > LOCK_LIMIT or not unit6(s):
            continue
        d = cube(c)
        A = 24*d
        t, r = divmod(x, A)
        u, rem = divmod(x, d)
        assert (t, r, u, rem) == ((s*s-1)//24, d, s*s, 0)
        assert A*t+r == d*u+rem == x
        assert pulse(d, x) and (x-d) % A == 0 and (2*x-2*d) % (2*A) == 0
        R, S, C, hits, indexed = flicker(A, t, r, ps)
        assert (R, S, C) == (1, s, c)
        nr["s_unit"] += 1
        nr["lock_24C3"] += 1
        eq = (d-c) % 24 == 0
        assert eq == bool(c % 2)
        nr["cube_congruent"] += eq
        nr["even_core_exceptions"] += not eq
        if unit6(c):
            assert eq
            nr["both_units"] += 1
        if x == 3125:
            pool = set(ps)
            left = next(p for p in ps if p < x and 2*x-p in pool)
            example = dict(x=x, S=s, C=c, A=A, t_wave=t, r_slot=r, d=d, u_cof=u, rem=rem,
                           sources=hits, indexed=indexed, symmetric_primes=[left, 2*x-left],
                           displacement_units=(2*x-2*d)//(2*A))
    assert nr["even_core_exceptions"] and rows[8] == (1,2)
    OPS["placed_doll_lock"] = nr["lock_24C3"]
    return dict(limit=LOCK_LIMIT, counts=nr, addressed=example,
                counterexample=dict(S=1, C=2, x=8, cube_residue=8, core_residue=2))


def all_presentations():
    """Also test noncanonical square-times-cube presentations, without deduplication."""
    tally = Counter()
    for c in range(1, root(LOCK_LIMIT, cube)+1):
        d = cube(c)
        for s in range(1, isqrt(LOCK_LIMIT//d)+1):
            if not unit6(s):
                continue
            x = s*s*d
            assert (x-d) % (24*d) == 0
            eq = (d-c) % 24 == 0
            assert eq == bool(c % 2 or pulse(8,c))
            tally["lock_24C3"] += 1
            tally["cube_congruent"] += eq
            tally["exceptions"] += not eq
    return tally


def consecutive(rows, ref):
    raw = [x for x in ref if x <= TOP and x+1 in ref and x+2 in ref]
    live = (7,27,35)
    allowed = sum((TOP-r)//36+1 for r in live)
    candidates = [x for x in rows if x <= TOP and x % 36 in live]
    narrowed = [x for x in candidates if rows[x][1] % 4 == 3]
    on = [x for x in narrowed if x+1 in rows and x+2 in rows]
    assert on == raw == []
    return dict(first_start=1, last_start=TOP, last_address=TOP+2,
                EFT_OFF=dict(powerful_starts=sum(x <= TOP for x in ref), triples=len(raw)),
                EFT_ON=dict(residues=live, allowed_starts=allowed,
                            powerful_starts=len(candidates), core_pass=len(narrowed), triples=len(on)))


def progressions(rows):
    xs = sorted(x for x in rows if x <= AP_LIMIT)
    count = Counter()
    sample = []
    for i, a in enumerate(xs):
        for j in range(i+1,len(xs)):
            b = xs[j]
            d = b-a
            c = b+d
            if c > AP_LIMIT:
                break
            if d % 2 and c in rows:
                assert b % 4 == 0 and (a % 4, d % 4) in ((1,3),(3,1))
                z = a if a % 4 == 3 else c
                assert z % 4 == rows[z][1] % 4 == 3
                count[str(d % 4)] += 1
                if len(sample) < 3:
                    sample.append([a,b,c])
    assert count
    return dict(max_endpoint=AP_LIMIT, odd_step_APs=sum(count.values()),
                by_step_mod4=count, examples=sample)


def fifth_axis(x, ps):
    """Both roles of d = min(S,C), with an integer perfect-power check on the other axis."""
    stop = root(x, fifth)
    found = set()
    for d in range(1, stop+1):
        if not pulse(d*d, x):
            continue
        u = x//(d*d)
        c = root(u, cube)
        if cube(c) == u and squarefree(c, ps):
            found.add((d, c))
        if pulse(d, u):
            s = isqrt(u//d)
            if s*s*d == u and squarefree(d, ps):
                found.add((s, d))
    assert len(found) <= 1
    OPS["powerful_iff_fifth_axis"] += stop
    return found


def neighbors(ps):
    detail, hits = [], []
    for family, start, end in (("factorial",4,30),("dyadic",3,60)):
        y = 1
        for n in range(1,end+1):
            y *= n if family == "factorial" else 2
            if n < start:
                continue
            for sign in (-1,1):
                x = y+sign
                lock = (23 if sign < 0 else 1) if family == "factorial" else (
                    7 if n % 2 and sign < 0 else 17 if n % 2 == 0 and sign > 0 else None)
                if lock is not None:
                    assert x % 24 == lock
                found = fifth_axis(x, ps)
                for s, c in found:
                    assert x == s*s*cube(c)
                    if lock is not None:
                        assert unit6(s) and (x-cube(c)) % (24*cube(c)) == 0
                        assert c % 24 == lock
                    if lock == 23:
                        assert not any(p <= n and pulse(p, c) for p in ps)
                    hits.append(dict(family=family,n=n,sign=sign,x=x,S=s,C=c))
                detail.append([family,n,sign,lock,len(found)])
    return dict(tests=len(detail), locks=sum(t[3] is not None for t in detail),
                powerful=hits, columns=["family","n","sign","core_mod24_if_forced","hits"],
                cases=detail)

def alignment(x):
    """Nearest square centre and exact check of 4*x between consecutive odd squares."""
    n = isqrt(x)
    q = n + int(4*x > (2*n+1)*(2*n+1))
    assert (2*q-1)*(2*q-1) < 4*x < (2*q+1)*(2*q+1)
    return [q, x-q*q]


def bucket(a, d):
    """Exact floor of twice the physical remainder for scale sqrt(d)."""
    s = isqrt(a*a//d)
    z = 4*s*s*d
    ceiling = 1+isqrt(z-1) if z else 0
    return 2*a-ceiling, s


def simultaneous(ps, K, N0):
    """Replay the pigeonhole argument itself with integer comparisons."""
    core = ps[:2*K]
    Q = 1+isqrt(4*cube(core[-1]))
    cells = 1
    for _ in core:
        cells *= Q
    seen = {}
    for i in range(cells+1):
        x = i*(N0+1)
        key = tuple(bucket(x,cube(p))[0] for p in core)
        assert all(0 <= v < Q for v in key)
        if key not in seen:
            seen[key] = i
            continue
        j = seen[key]
        y, q = j*(N0+1), (i-j)*(N0+1)
        assert q > N0
        marks = []
        for p in core:
            d = cube(p)
            s = bucket(x,d)[1]-bucket(y,d)[1]
            w = s*s*d
            assert s > 0 and alignment(w)[0] == q and (q-1)*(q-1) <= w < (q+1)*(q+1)
            marks.append([p, s, w, w-q*q])
        split = Counter(isqrt(w) for p,s,w,offset in marks)
        assert len({row[2] for row in marks}) == 2*K and max(split.values()) >= K
        OPS["dirichlet_simultaneous_cube_shell"] += 1
        return dict(K=K, N0=N0, Q=Q, cells=cells, indices=[j,i], grid=key,
                    q=q, columns=["C","S","address","relative_to_q_squared"],
                    witnesses=marks, shell_lower_counts=split)
    raise AssertionError("missing collision")


def pell():
    """q*q - 8*s*s = 1 gives a cube-core 2 mark at the last address of shell q-1."""
    out = []
    q, s = 3, 1
    for _ in range(8):
        x = 8*s*s
        assert q*q-x == 1 and isqrt(x) == q-1 and alignment(x) == [q,-1]
        out.append([q,s,x])
        q, s = 3*q+8*s, q+3*s
    return out


def average_comparison():
    """Bracket the reference zeta ratio by integer floors and telescoping tails."""
    m = 10000
    scale = 1_000_000_000_000
    numerator = sum(isqrt(scale*scale//cube(d)) for d in range(1,m+1))
    denominator = sum(scale//cube(d) for d in range(1,m+1))
    # After m, the 3/2 tail lies between 2/sqrt(m+1) and 2/sqrt(m).
    # For exponent 3 use 1/(2*(m+1)^2) and 1/(2*m^2). Each rounded term costs < 1.
    nlo = numerator + isqrt(4*scale*scale//(m+1))
    nhi = numerator + m + isqrt(4*scale*scale//m) + 1
    dlo = denominator + scale//(2*(m+1)*(m+1))
    dhi = denominator + m + scale//(2*m*m) + 1
    return dict(terms=m, lower=[nlo,dhi], upper=[nhi,dlo])


def shells(rows, ref, ps):
    off = Counter(isqrt(x) for x in ref)
    inner = defaultdict(list)
    for x, (s,c) in rows.items():
        n = isqrt(x)
        if c == 1:
            assert s == n and x == n*n
        else:
            assert n*n < x < (n+1)*(n+1) and 1 <= s <= n
            inner[n].append([s,c,x])
    # The last shell of the larger search may be clipped. Test only complete shells.
    last = isqrt(TOP+3)-1
    assert last >= SHELLS
    hist = Counter()
    spikes = {}
    for n in range(1,last+1):
        h = 1+len(inner[n])
        assert off[n] == h and rows[n*n] == (n,1)
        OPS["erdos942H_eq_one_add_cube_shells"] += 1
        if n <= SHELLS:
            hist[h] += 1
        for k in range(4,min(h,8)+1):
            if k in spikes:
                continue
            points = [[n,1,n*n]]+inner[n]
            points.sort(key=lambda v:v[2])
            spikes[k] = dict(n=n, h=h, shell=[n*n,(n+1)*(n+1)],
                             marks=[r+alignment(r[2]) for r in points])
    assert len(spikes) == 5 and sum(hist.values()) == SHELLS
    return dict(complete_shells=last, mismatches=0,
                EFT_OFF=dict(sample=SHELLS, histogram=hist, ratio_interval=average_comparison(),
                             mean_fraction=[sum(k*v for k,v in hist.items()), SHELLS]),
                EFT_ON=dict(first_at_least=spikes,
                            columns=["S","C","address","nearest_q","address_minus_q_squared"],
                            pell_q_s_x=pell(), simultaneous=[simultaneous(ps,k,SHELLS) for k in (1,2)]))


def check():
    ps = lead_bank(isqrt(TOP+2))
    assert ps == [x for x in range(2,isqrt(TOP+2)+1)
                  if all(x % d for d in range(2,isqrt(x)+1))]
    ref = reference(TOP+2,ps)
    rows = skeletons(TOP+2,ps)
    assert rows.keys() == ref
    # Independent check of the smaller-axis test, including both orientations.
    for x in range(1,SHELLS+1):
        assert fifth_axis(x,ps) == ({rows[x]} if x in rows else set())
    ranks = [sum((1 if j % 2 == 0 else -1)*comb(k,j) for j in range(5)) for k in range(9)]
    assert ranks[:5] == [1,0,0,0,0] and all(v >= 0 for v in ranks)
    result = dict(mission="P6-PARK01-LEGENDRE-942", positive_powerful=len(rows),
                  reference_mismatches=0, bank_top=isqrt(TOP+2), bank_size=len(ps),
                  locks=locks(rows,ps), all_presentations=all_presentations(),
                  consecutive_364=consecutive(rows,ref),
                  progression_938=progressions(rows), neighbors_936=neighbors(ps),
                  shells_942=shells(rows,ref,ps), bonf4_by_rank=ranks)
    result.update(native_operator_receipts=OPS, all_checks_ok=True)
    return result


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    print(json.dumps(check(),indent=2,sort_keys=True))

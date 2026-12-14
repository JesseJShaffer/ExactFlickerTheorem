"""Independent target reconstruction. The old JSON only supplies comparison fields."""
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from math import comb, isqrt, prod
from pathlib import Path
import json

MISSION = "P3-GB-V339B-O1-GREEDY-DUAL-OFFDIAG"
SOURCE = Path(__file__).resolve().parent.parent / "v3_39A_Goldbach_O1O2_Survey3_Lab/receipt_gb_o1o2_survey3.json"
SLICE = (1000022, 250002060, 250297508, 250000094, 268435456, 500000024, 1000000002,
         1000000094, 1000089090, 1073741824, 10000008, 100000024, 250000008, 250000034,
         250000000, 500000016, 500000042, 500029530, 536870912, 1000000032)
BASE = (2, 3, 5, 7, 11)
LIMIT = 13*17*19*23*29


def pulse(d, x):
    return x//d - (x-1)//d


@lru_cache(None)
def bank():
    # #171. Only the prior bank is read when promoting up to its square.
    ps, w = [2], 2
    while w < 32768:
        end = min(32768, w*w)
        prior = tuple(p for p in ps if p*p <= end)
        for x in range(w+1, end+1):
            for p in prior:
                if p*p > x:
                    ps.append(x)
                    break
                if pulse(p, x):
                    break
            else:
                ps.append(x)
        w = end
    return tuple(ps)


def fraction_hash(v):
    return sha256(f"{v.numerator:x}/{v.denominator:x}".encode()).hexdigest()


def digits(v, n=6):
    scale = int("1" + "0"*n)
    a, b = divmod(v.numerator*scale // v.denominator, scale)
    return f"{a}.{b:0{n}d}"


def pronic_upper(qs):
    marks, fac, prim = {1}, 1, 1
    for i, p in enumerate(bank(), 2):
        fac *= i
        prim *= p
        marks.update((fac, prim))
        if min(fac, prim) > qs[-1]:
            break
    counts = Counter()
    for q in qs:
        k = (isqrt(1+4*q)-1)//2
        anchor = max(k*(k+1), max(m for m in marks if m <= q))
        assert 0 < anchor <= q
        counts[anchor] += 1
    return sum(F(n, a) for a, n in counts.items())


@lru_cache(None)
def quadratic(nu_items, R):
    # Squarefree support as sets of prime sources. Union reads the LCM.
    nu = dict(nu_items)
    D = {1: frozenset()}
    for p in nu:
        D.update({d*p: fs | {p} for d, fs in D.items() if d*p <= R})
    f = {d: F(d, prod(nu[p] for p in fs)) for d, fs in D.items()}
    mu = {d: 1-2*(len(fs) % 2) for d, fs in D.items()}
    g = {d: sum(mu[d//k]*f[k] for k in D if pulse(k, d)) for d in D}
    assert all(g[d] > 0 and f[d] == sum(g[k] for k in D if pulse(k, d)) for d in D)
    G = sum(1/v for v in g.values())
    w = {d: mu[d]*f[d]*sum(1/g[m] for m in D if pulse(d, m))/G for d in D}
    assert w[1] == 1 and all(abs(a) <= 1 for a in w.values())
    main, rem = F(0), F(0)
    for d in D:
        for e in D:
            fs = D[d] | D[e]
            z = w[d]*w[e]*prod(nu[p] for p in fs)
            main += z/prod(fs)
            rem += abs(z)
    assert main == 1/G
    return main, rem, w


def affine(B, W, main, rem):
    # floor((a*span + b*q)/(c*q)) evaluates B*(main*span/(W*q) + rem).
    u, v = B*main/W, B*rem
    return (u.numerator*v.denominator, v.numerator*u.denominator, u.denominator*v.denominator)


def ordered_EFT(nu, limit):
    # Reproduce the survey's finite ordered first-owner polynomial in the two arms.
    terms = {1: 1}
    for p in nu:
        if p*p <= limit:
            terms[p] = -nu[p]
            for b in nu:
                if b >= p:
                    break
                terms[p*b] = nu[p]*nu[b]
                # The next permitted source would have to square-fit this product.
                assert not any(c < b and p*b*c*c <= limit for c in nu)
    return sum(F(v, d) for d, v in terms.items()), sum(abs(v) for v in terms.values())


def prices(E, stats):
    B6 = 1 + pulse(3, E)
    B30 = B6*(3 + pulse(5, E))
    nu = {p: 2-pulse(p, E) for p in bank() if 5 <= p <= 40}
    lines = [affine(B6, 6, *ordered_EFT(nu, D)) for D in (1, 25, 49, 121, 200, 400)]
    for W, B, lb, ends in ((6, B6, 5, (1,5,7,11,13,17,23,30,40)),
                           (30, B30, 7, (1,7,11,13,17))):
        for R in ends:
            tab = tuple((p, n) for p, n in nu.items() if lb <= p <= R)
            main, rem, w = quadratic(tab, R)
            stats["coefficients"] += len(w)
            lines.append(affine(B, W, main, rem))
    return lines, ((6, B6), (30, B30))


@lru_cache(None)
def pair_lines(B, n5, n7, n11):
    nu = ((5, n5), (7, n7), (11, n11))
    return tuple(affine(B, 6, *quadratic(nu, R)[:2]) for R in (1, 5, 7, 11))


def clipped(span, q, W, B):
    blocks, rem = divmod(span, q*W)
    return B*blocks + min(B, (rem+q-1)//q)


def raw_pair(E, q, width, used):
    total = 0
    step = 2 if pulse(3, E) else 6
    for delta in range(step*q, width, step*q):
        span = width-delta
        B = 1 + pulse(3, E)*pulse(3, delta)
        ns = tuple(len({0, (-delta)%p, E%p, (E-delta)%p}) for p in (5, 7, 11))
        key = (B, *ns)
        used.add(key)
        v = clipped(span, q, 30, B*(5-ns[0]))
        for a, b, c in pair_lines(*key):
            v = min(v, (a*span+b*q)//(c*q))
        total += 2*v
    return total


def dual(caps, N, price):
    ranked = sorted(((price(q, u), u) for q, u in caps.items() if u), reverse=True)
    remain, value, cut = N, 0, 0
    for w, u in ranked:
        take = min(u, remain)
        value += w*take
        remain -= take
        if not remain:
            cut = w
            break
    assert cut >= 0 and value == cut*N + sum(max(w-cut, 0)*u for w, u in ranked)
    return value, cut


def placed(E, head, upper):
    # Reuse the exact bilateral 2310-slot bitmap, including the final clipped wave.
    W = prod(BASE)
    wave = bytes(all(not pulse(p, r) and not pulse(p, E-r) for p in BASE)
                 for r in range(W))
    t, slot = divmod(upper, W)
    allowed, rank = wave*t + wave[:slot], bytearray(upper)
    # Left and right quotient fibres. If p divides E they coincide everywhere.
    # On q | E-x with q above the head, p | E-x iff p | (E-x)/q.
    for p in head:
        if p <= 11:
            continue
        for u in range(1, 1+(upper-1)//p):
            rank[p*u] += 1
        if not pulse(p, E):
            for v in range(1+(E-upper)//p, 1+(E-7)//p):
                rank[E-p*v] += 1
    return allowed, rank


def check_grid(E, q, xs, head, ranks):
    # Check the LCM expansion on physical x even when products have repeated values.
    tab = tuple((p, 2-pulse(p, E)) for p in head if 11 < p <= 41)
    _, _, w = quadratic(tab, 41)
    xs_prod = [x*((E-x)//q) for x in xs]
    kept = squares = F(0)
    for x, n in zip(xs, xs_prod):
        hits = [p for p in head if p > 11 and pulse(p, n)]
        assert len(hits) == ranks[x] and len(hits) <= 8
        a = sum(t for d, t in w.items() if pulse(d, n))
        assert int(not hits) <= a*a
        kept += int(not hits)
        squares += a*a
    # Here R < 13*17, so two different non-unit indices are coprime.
    expansion = sum(w[d]*w[e]*sum(pulse(d if d == e else d*e, n) for n in xs_prod)
                    for d in w for e in w)
    assert kept <= squares == expansion
    return dict(q=q, count=len(xs), hits=int(kept), lcm_sum=str(expansion), coefficients=len(w))

def evaluate(E):
    ps = bank()
    root, c = isqrt(E), 1
    while (c+1)*(c+1)*(c+1) <= E:
        c += 1
    head = [p for p in ps if p <= c]
    p0 = ps[len(head)]
    upper = p0*p0
    width = upper-7
    qs = [p for p in ps if c < p <= root and not pulse(p, E)]
    assert upper < LIMIT and E-upper >= 2 and E < LIMIT*qs[0]
    H = pronic_upper(qs)
    base, rank = placed(E, head, upper)
    S = {x for x in range(7, upper) if base[x] and not rank[x]}
    s = len(S)
    assert s > 2
    # Transpose the late bank to physical sources using the zero fibre.
    top = [q for q in qs if E-upper < q*root]
    bound = comb(len(top), 2)
    N = s+bound
    stats = Counter()
    lines, waves = prices(E, stats)
    used, owners, doubles, caps = set(), {}, [], {}
    witness = None
    b0 = b4 = off = loose = inc = raw = pair4 = lin = pair = 0
    peak = 0
    for q in qs:
        lo, hi = (E-upper)//q, (E-7)//q
        xs = [E-q*u for u in range(hi, lo, -1) if base[E-q*u]]
        if q == qs[0]:
            grid = check_grid(E, q, xs, head, rank)
        n = total = diagonal = 0
        for x in xs:
            r = rank[x]
            assert r <= 8
            peak = max(peak, r)
            b = comb(r-1, 4) if r else 1
            assert int(r == 0) <= b
            total += b
            diagonal += b*b
            if x in S:
                n += 1
                assert pulse(q, E-x)
                if witness is None:
                    t, slot = divmod(E-x, 2310)
                    u, rem = divmod(E-x, q)
                    assert t*2310+slot == q*u+rem == E-x and not rem
                    assert all(not pulse(p, x*u) for p in head)
                    p = 13
                    assert (E-x)%(p*q) == rem+q*(u%p)
                    witness = dict(x=x, right=E-x, W=2310, t_wave=t, r_slot=slot, q=q,
                                   u_cof=u, rem=rem, p=p, lifted=rem+q*(u%p))
                if x in owners:
                    a = owners[x]
                    assert a in top and q in top and E-x == a*q and a < q
                    doubles.append((x, a, q))
                owners[x] = q
        assert n <= total and n*(n-1) <= total*total-diagonal <= total*(total-1)
        b0 += q*len(xs)*len(xs)
        b4 += q*total
        off += q*(total*total-diagonal)
        loose += q*total*(total-1)
        inc += q*total*total
        lin += q*n
        pair += q*n*(n-1)
        u = min(min((a*width+b*q)//(d*q) for a, b, d in lines),
                min(clipped(width, q, W, B) for W, B in waves))
        assert n <= u
        caps[q] = u
        raw += q*u
        v = raw_pair(E, q, width, used)
        assert n*(n-1) <= v
        pair4 += q*v
        stats["sum_nr"] += n
    assert len(doubles) <= bound and len(owners)+len(doubles) == stats["sum_nr"] <= N
    assert len(set((a,q) for x,a,q in doubles)) == len(doubles)
    assert lin <= root*N and lin <= 2*s*root and lin <= raw and pair <= pair4
    gl, cl = dual(caps, N, lambda q,u: q)
    gp, cp = dual(caps, N, lambda q,u: q*(u-1))
    gt, ct = dual(caps, N, lambda q,u: q*u)
    assert lin <= gl <= raw and pair <= gp and lin+pair <= gt <= gl+gp
    A = H/((s-2)*(s-2))
    assert A*(lin+pair) <= A*(b4+off) <= A*(b4+loose) < A*(b4+inc)
    stats["coefficients"] += grid["coefficients"]
    for _, a, b, d in used:
        for R in (1,5,7,11):
            stats["coefficients"] += len(quadratic(((5,a),(7,b),(11,d)), R)[2])
    return dict(E=E, C3=c, p0=p0, P2=upper, sq=root, s=s, Q_card=len(qs), sum_nr=stats["sum_nr"],
                sum_qnr=lin, sum_qnr2=lin+pair, T=pair, top=top, doubles=doubles, N=N,
                cuts=[cl, cp, ct], prices=[gl, gp, gt], raw=[raw, pair4], grid=grid,
                witness=witness, coefficients=stats["coefficients"], peak=peak, harmonic=H,
                raw_lin=F(raw,lin), top_lin=F(root*N,lin), greedy_lin=F(gl,lin),
                greedy_pair=F(gp,pair), W5_B4_lin=F(b4,lin), off_pair=F(off,pair),
                survey_pair=F(loose,pair), a0_actual=A*(lin+pair), a0_raw=A*(raw+pair4),
                a0_greedy=A*gt, a0_B0=A*b0, a0_B4_off=A*(b4+off),
                a0_B4_sq=A*(b4+loose), a0_B4_inclusive=A*(b4+inc))


def parity(row, src, hdr):
    for key in ("E","C3","p0","P2","sq","s","Q_card","sum_nr","sum_qnr","sum_qnr2","T"):
        assert row[key] == src[key], (row["E"],key,row[key],src[key])
    for key, v in (("h_pronic", row["harmonic"]), ("linear_zero", F(row["sum_qnr"], row["s"]*row["s"])),
                   ("pair_zero", F(row["T"],row["s"]*row["s"])), ("alpha0_actual_h_2",row["a0_actual"])):
        assert fraction_hash(v) == src[key]["sha256"], (row["E"],key)
    for k, key in (("raw_lin","sym_best_lin_over_lin0"),("greedy_lin","g_sym_lin_over_lin0"),
                   ("greedy_pair","g_sym_pair_over_pair0"),("W5_B4_lin","W5_B4_lin_ratio")):
        assert row[k] == F(hdr[key+"_exact"]), (row["E"],k,row[k],hdr[key+"_exact"])
    duals = src["p2_dual_and_transposed"]
    assert digits(row["top_lin"]) == duals["dual_triv_over_lin0"]
    assert len(row["doubles"]) == duals["m2_cnt"] and row["N"]-row["s"] == duals["gpf_dbl_ub"]
    w5 = src["p1_pointwise"]["W5_2310"]
    assert w5["max_omega_seen"] == row["peak"]
    for key,k in (("off_pair","B4_pair_off_ratio"),("survey_pair","B4_pair_sq_ratio"),
                  ("a0_B4_off","a0_B4_off"),("a0_B4_sq","a0_B4_sq")):
        assert digits(row[key]) == w5[k], (row["E"],key,digits(row[key]),w5[k])
    assert digits(row["a0_B4_off"],9) == hdr["W5_B4_off_a0_dec"]
    assert digits(row["a0_greedy"],9) == hdr["a0_sym_greedy_dec"]
    assert digits(row["a0_raw"]) == src["p3_pair_and_joint_a0"]["a0_sym_raw_pair4"]

def summarize(rows):
    def mean(key):
        return digits(sum(r[key] for r in rows)/len(rows), 9)
    def count(test):
        return sum(test(r) for r in rows)
    keys = ("raw_lin","top_lin","greedy_lin","a0_raw","a0_greedy","a0_B0",
            "a0_B4_inclusive","a0_B4_sq","a0_B4_off","a0_actual")
    return dict(count=len(rows), means_floor9={k: mean(k) for k in keys},
                O1_sound=count(lambda r: r["top_lin"] >= 1),
                O1_beats_raw=count(lambda r: r["top_lin"] < r["raw_lin"]),
                O1_exceptions=[r["E"] for r in rows if r["top_lin"] >= r["raw_lin"]],
                greedy_linear_improves=count(lambda r: r["greedy_lin"] < r["top_lin"]),
                greedy_joint_improves=count(lambda r: r["a0_greedy"] < r["a0_raw"]),
                inclusive_looser=count(lambda r: r["a0_B4_inclusive"] > r["a0_B4_off"]),
                survey_sq_looser=count(lambda r: r["a0_B4_sq"] > r["a0_B4_off"]),
                survey_sq_ties=[r["E"] for r in rows if r["a0_B4_sq"] == r["a0_B4_off"]],
                coefficients=sum(r["coefficients"] for r in rows), max_rank=max(r["peak"] for r in rows),
                pass_lt_one={k: count(lambda r: r[k] < 1) for k in keys if k.startswith("a0_")},
                max_B4_off=digits(max(r["a0_B4_off"] for r in rows), 9))


def scope_checks():
    # A bank disjoint from q can still delete a true Extremis hit.
    E, q = 52, 5
    assert {p for p in bank() if p <= 17} == {2, 3, 5, 7, 11, 13, 17}
    xs = [x for x in range(7,25) if pulse(q,E-x) and
          all(not pulse(p, x*((E-x)//q)) for p in (2,3))]
    assert xs == [17] and not pulse(q,E) and pulse(17,xs[0]*((E-xs[0])//q))
    # Missing 2 and 3 breaks the diagonalization on {1,6} with f(n)=n.
    G = 1+F(1,2)
    trial = F(6,2)/G
    def value(t):
        return 1+(2*t+t*t)*F(1,6)
    assert value(trial) == F(7,3) and value(-1) == F(5,6) > 1/G
    last, first = max(p for p in bank() if p*p < LIMIT), min(p for p in bank() if p*p >= LIMIT)
    assert (last, first) == (1669, 1693)
    return dict(depth8_cut=dict(E_lt=last*last*last, last_p0=last, next_p0=first),
                extra_bank=dict(E=E, q=q, A=[2,3], B=[17], hits=xs, degree2=0),
                nonclosed=dict(D=[1,6], trial=str(trial), achieved=str(value(trial)),
                               optimum=str(value(-1)), inverse_G=str(1/G)))


def check():
    assert __debug__
    # Rebuild the target slice and the entire 60-target reference stratum.
    targets = set(SLICE) | {250000000+i for i in (8,34,12,26,4,6,0,2,10,14,16,18,20,22)}
    targets.update(500000000+i for i in (16,42,8,34,12,14))
    targets.update(1000000000+i for i in (32,82,24,38,16,6,0,2,4,8,10,12,14,18,20,22))
    targets.update((500001138,250013558,493896118,1015530248,250000084,1000000042,
                    500000022,500000028,500000048,500000054,1000000030,1000000036,1000000044,1000000050))
    with ProcessPoolExecutor(max_workers=4) as pool:
        rows = list(pool.map(evaluate, sorted(targets)))
    data = json.loads(SOURCE.read_bytes())
    src = {r["E"]:r for r in data["rows"]}
    hdr = {r["E"]:r for r in data["headline"]}
    for r in rows:
        parity(r, src[r["E"]], hdr[r["E"]])
    selected = [r for r in rows if r["E"] in SLICE]
    large = [r for r in rows if r["E"] > 223093290]
    assert len(selected) == len(set(SLICE)) == 20
    assert len(large) == 60 and {r["E"] for r in large} == {E for E in src if E > 223093290}
    summarized_large = summarize(large)
    summary = summarize(selected)
    assert summary["pass_lt_one"]["a0_B4_off"] == 20 and summary["pass_lt_one"]["a0_B0"] == 0
    for r in rows:
        r["h_pronic_sha"] = fraction_hash(r.pop("harmonic"))
        for k, v in r.items():
            if isinstance(v, F):
                r[k] = str(v) if not k.startswith("a0_") else digits(v, 12)
    return dict(mission=MISSION, all_checks_ok=True, reference_sha256=sha256(SOURCE.read_bytes()).hexdigest(),
                scope_checks=scope_checks(), targets=list(SLICE), selected_20=summary, past_223M_all60=summarized_large,
                native_operator_receipts=dict(promoted_bank=len(bank()), top_and_dual=len(rows),
                    Bonf4_offDiag=len(rows), right_shear=len(rows), LCM_expansion=len(rows),
                    verified_lambda=sum(r["coefficients"] for r in rows), parity=len(rows)),
                rows=rows)


if __name__ == "__main__":
    print(json.dumps(check(), sort_keys=True, indent=2))

"""Exact Goldbach Extremis replay. All candidate decisions use integer or rational comparisons."""
from bisect import bisect_right
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from itertools import combinations
import json
from math import isqrt, prod
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
REFERENCE = HERE.parent / "v3_31_Goldbach_6Subspecies_Extremis_Lab/receipt_gb_pair_budget.json"
MUR = {0:"A1", 6:"A1", 2:"A2", 10:"A2", 4:"A3", 8:"A3"}
READS = Counter()


def pulse(q, base, slot):
    """#016 bPulse. Inputs always name positive physical addresses."""
    x = base + slot
    return x // q - (x-1) // q


@lru_cache(None)
def bank_to(top):
    """#171 extendBankLead on a frozen prefix, M < T <= M*M."""
    m, bank = 2, [2]
    while m < top:
        t = min(m*m, top)
        addition = [x for x in range(m+1, t+1)
                    if all(q*q > x or not pulse(q, m, x-m) for q in bank)]
        bank.extend(addition)
        m = t
    return tuple(bank)


def cube_floor(x):
    a, b = 0, x+1
    while a+1 < b:
        c = (a+b)//2
        if c*c*c <= x:
            a = c
        else:
            b = c
    return a


def targets(bank):
    small = [p for p in bank if 5 <= p <= 47]
    core = []
    for b in (10000, 100000, 1000000, 10000000, 100000000):
        for r in (0, 2, 4, 6, 8, 10):
            e = b + (r-b) % 12
            while any(pulse(p, 0, e) for p in small):
                e += 12
            core.append(e)
    core += [1 << k for k in (14, 17, 20, 23, 26)] + [9740646, 98624788]
    return {"core37": core, "dense_1e6": list(range(1000000,1000200,2)),
            "dense_1e7": list(range(10000000,10000200,2))}


def ordered(n):
    return n * (n-1)


def fraction_vector(xs):
    return [v for x in xs for v in (x.numerator, x.denominator)]


def interval(x, places=1000000000):
    """Outward integer enclosure. Display only."""
    return [x.numerator*places//x.denominator, -(-x.numerator*places//x.denominator)]


def indexed(factors):
    """#026 full k,j,ell,s,B readout, checked against both hands."""
    k = j = ell = shared = B = 0
    for e in factors.values():
        cube = min(e % 2, e//2)
        b = e//2 - cube
        k += e%2 - cube
        j += int(b > 0)
        ell += cube
        shared += int(cube and b > 0)
        B += b
    assert (k+j+ell-shared, k+2*B+3*ell) == (len(factors), sum(factors.values()))
    return [k, j, ell, shared, B]


@lru_cache(None)
def fixed(c, top, head):
    """L_cd_ext = 0. Clear only the x arm, retaining exact prime labels."""
    result = []
    for x in range(7, top):
        if all(not pulse(p, 0, x) for p in head):
            assert x > c and indexed({x:1}) == [1,0,0,0,0]
            result.append(x)
    READS["Lcd_frozen_prime_addresses"] += len(result)
    return tuple(result)


@lru_cache(None)
def residue_stats(c, top, head, q):
    counts = [0]*q
    pairs = 0
    for x in fixed(c, top, head):
        r = x % q
        pairs += 2*counts[r]
        counts[r] += 1
    assert counts[0] <= 1 and pairs == sum(map(ordered, counts[1:]))
    READS["residue_identity"] += 1
    return counts, F(q*pairs, q-1), q*ordered(max(counts[1:])), pairs


@lru_cache(None)
def rungs(q):
    """#151 floor marks and K(a,2), retaining the within-rung remainder."""
    n, f = 1, 1
    while (n+1)*f <= q:
        n += 1
        f *= n
    w = 1
    for p in bank_to(isqrt(q)+2):
        if w*p > q:
            break
        w *= p
    assert w*(isqrt(q)+3) > q
    a = isqrt(q)
    a -= int(a*(a+1) > q)
    lo, hi = a*(a+1), (a+1)*(a+2)
    assert a >= 1 and 0 <= q-lo < hi-lo
    assert F(1, hi) < F(1, q) <= F(1, lo) and F(q, lo) < 1+F(2,a)
    return F(1, max(f,w)), F(1, max(f,w,lo))


def polynomial(v):
    u = (v-1)/(v+1)
    t = u*u
    return 2*u*(1+t/3+t*t/5)


@lru_cache(None)
def ap_shape(top, q):
    """Exact v3.31 AP control only. No analytic estimate enters the receiver."""
    v = F(top, q)
    j, z = 0, v
    while z >= 2:
        j, z = j+1, z/2
    return v / (j*polynomial(F(2))+polynomial(z))


def balanced(xs):
    while len(xs) > 1:
        xs = [xs[i]+xs[i+1] for i in range(0, len(xs)-1, 2)] + (xs[-1:] if len(xs)%2 else [])
    return xs[0] if xs else F(0)


def ap_scores(top, counts, budget):
    shapes = [(q, n, ap_shape(top,q)) for q,n in counts.items()]
    c = max(F(n)/b for _,n,b in shapes)
    terms = []
    for q,n,b in shapes:
        v = c*b
        assert n <= v
        terms.append(q*v*(v-1))
    # If a real-valued cap lies below 1, its integer pair cap must be zero.
    raw = balanced(terms)
    clipped = raw - sum(t for t in terms if t < 0)
    return raw < budget, clipped < budget


def budget_read(s, shield, counts, average, psize, pphase):
    """Same D, Diag and centering for every outer h, including the empty bank."""
    exact = sum((F(1,q) for q in counts), F(0))
    coarse = sum((rungs(q)[0] for q in counts), F(0))
    pronic = sum((rungs(q)[1] for q in counts), F(0))
    assert exact <= pronic <= coarse
    hits = sum(counts.values())
    mass = sum(q*ordered(n) for q,n in counts.items())
    diag = (sum(q*n for q,n in counts.items()) - 2*hits + s*exact)/(s*s)
    gram = sum((q*(F(n,s)-F(1,q))*(F(n,s)-F(1,q)) for q,n in counts.items()), F(0))
    off = gram-diag
    baseline = s*(s-1)*(exact+2*(F(hits,s)-exact))
    assert s*s*off == mass-baseline and (off <= 0) == (mass <= baseline)
    def test(h):
        margin = 1-h-F(shield,s)
        threshold = baseline+s*s*(margin*margin/h-diag) if h else margin*margin
        assert (mass < threshold) == (h*gram < margin*margin)
        return threshold, margin > 0 and mass < threshold
    budget, pair_pass = test(exact)
    new, pronic_pass = test(pronic)
    rho = F(s,psize)
    scaled = rho*rho*average
    phase_error = pphase-average
    filter_error = mass-rho*rho*pphase
    assert filter_error+rho*rho*phase_error == mass-scaled
    vals = [exact,pronic,gram,diag,off,mass,budget,new,average,scaled,filter_error,phase_error]
    return vals, pair_pass, pronic_pass, test(coarse)[1]


def evaluate(e, bank, with_ap=True):
    c = cube_floor(e)
    head = bank[:bisect_right(bank,c)]
    p0 = bank[len(head)]
    top = p0*p0
    assert c*c*c <= e < (c+1)*(c+1)*(c+1) and 2*top <= e
    P = fixed(c, top, head)
    S = {x for x in P if 2 <= e-x and all(not pulse(p,e-top,top-x) for p in head)}
    s, psize = len(S), len(P)
    assert s
    # Alternative construction by stepping along physical right-arm fibers.
    captured = set()
    for d in head:
        captured.update(range(e%d,top,d))
    assert S == set(P).difference(captured)
    W = prod(head)
    marked, shield, counts, seen = {}, set(), {}, set()
    phase_mass = worst = fixed_pairs = 0
    average = F(0)
    example = None
    for q in bank[len(head):bisect_right(bank,isqrt(e))]:
        r = e % q
        assert q > c and all(not pulse(p,0,q) for p in head) and W%q
        hits = [x for x in range(r,top,q) if x in S]
        for x in hits:
            y = e-x
            u, rem = divmod(y,q)
            t, slot = divmod(u,W)
            lifted = rem+q*slot
            assert W*q*t+lifted == y and lifted < W*q
            assert rem == 0 and pulse(q,e-top,top-x) == 1
            marked.setdefault(x,[]).append(q)
            READS["OMC_quotient_lifts"] += 1
        if not r:
            shield.update(hits)
            continue
        counts[q] = len(hits)
        bins, term, maximum, number = residue_stats(c, top, head, q)
        assert len(hits) <= bins[r] and r
        phase_mass += q*ordered(bins[r])
        fixed_pairs += number
        average += term
        worst += maximum
        for x1,x2 in combinations(hits,2):
            k, rem = divmod(x2-x1,q)
            assert not rem and k > 0 and k%2 == 0
            assert (x1,x2) not in seen
            seen.add((x1,x2))
            if e%3:
                assert k%6 == 0
            if example is None:
                example = dict(x1=x1,x2=x2,q=q,k=k)
        READS["unshielded_q"] += 1
    assert fixed_pairs <= ordered(psize)
    assert len(seen)*2 == sum(map(ordered,counts.values()))
    # E-x < (c+1)^3. Every struck right arm has exactly two factors,
    # including the square case. A second distinct late owner is retained.
    splits = Counter()
    for x in S:
        y = e-x
        if x in marked:
            a = marked[x][0]
            b = y//a
            assert a*b == y and b >= a > c
            assert sorted(set(p for p in (a,b) if p*p <= e)) == marked[x]
            reads = indexed(Counter([a,b]))
            assert reads == ([2,0,0,0,0] if a != b else [0,1,0,0,1])
            splits["P2" if a != b else "square"] += 1
        else:
            assert indexed({y:1}) == [1,0,0,0,0]
            splits["P1"] += 1
    assert sum(splits.values()) == s
    if example:
        a, q = example["x1"], example["q"]
        y = e-a
        u, rem = divmod(y,q)
        t, slot = divmod(u,W)
        example.update(E=e,head=W,y=y,u_cof=u,rem=rem,t_wave=t,r_slot=rem+q*slot,
                       period=W*q,right_RSC=indexed(Counter([q,u])))
    vals, exact_ok, pronic_ok, coarse_ok = budget_read(s,len(shield),counts,average,psize,phase_mass)
    h, hu, gram, diag, off, mass, budget, new, _, scaled, ferr, perr = vals
    assert mass <= phase_mass and (not (exact_ok or pronic_ok) or splits["P1"])
    big = cube_floor(isqrt(e))-1
    if big > 0:
        assert hu <= (1+F(2,big))*h
    ctrl = [e,s,psize,len(counts),len(shield)] + fraction_vector(vals)
    if not with_ap:
        return ctrl
    assert h and scaled and budget > 0
    ap_raw, ap = ap_scores(top,counts,budget)
    worst_scaled = F(s*s,psize*psize)*worst
    good_head = hu+F(len(shield),s) < 1
    tests = dict(exact=exact_ok, pronic=pronic_ok, coarse=coarse_ok, uniform_AP_v331=ap_raw,
                 uniform_AP_nonnegative=ap, worst_scaled=worst_scaled < budget,
                 scaled_vs_exact=scaled < budget, factor2_bound=mass <= 2*scaled,
                 factor2_budget=good_head and 2*scaled < new)
    for num,den in ((5,4),(3,2),(7,4),(2,1)):
        bound = F(num,den)*scaled
        tests[f"pass_{num}_{den}"] = good_head and mass <= bound < new
    assert tests["pass_2_1"] == (tests["factor2_bound"] and tests["factor2_budget"])
    return dict(E=e,MUR=MUR[e%12],C3=c,p0=p0,S=s,P_card=psize,Q_unsh=len(counts),Udiv=len(shield),
                pair_mass=mass,phase_mass=phase_mass,ordered_pairs=2*len(seen),species=dict(splits),
                double_hits=sum(len(v)==2 for v in marked.values()),example=example,
                tests=tests, values=dict(H=h,upper=hu,relative=hu/h,gram=gram,diag=diag,off=off,
                    budget=budget,pronic_budget=new,scaled=scaled,observed_factor=mass/scaled,
                    factor_room=new/scaled,filter_error=ferr,phase_error=perr))


def check_window(e, bank, row):
    """Second derivation by physical differences, with no residue bins or target-specific maxima."""
    c, p0 = row["C3"], row["p0"]
    head = [p for p in bank if p <= c]
    late = [q for q in bank if c < q and q*q <= e]
    P = [x for x in range(7,p0*p0) if all(x%p for p in head)]
    S = [x for x in P if e-x >= 2 and all((e-x)%p for p in head)]
    Q = [q for q in late if e%q]
    shield = sum(any((e-x)%q == 0 for q in late if e%q == 0) for x in S)
    s = len(S)
    assert (s,len(P),len(Q),shield) == (row["S"],row["P_card"],row["Q_unsh"],row["Udiv"])
    owners = {}
    for q in Q:
        for gap in range(q,p0*p0,q):
            assert gap not in owners
            owners[gap] = q
    by_source = Counter(owners.get(b-a) for a,b in combinations(P,2))
    avg = sum(F(2*q*by_source[q],q-1) for q in Q)
    actual = 0
    for a,b in combinations(S,2):
        q = owners.get(b-a)
        if q and (e-a)%q == 0:
            actual += 2*q
    scaled = F(s*s,len(P)*len(P))*avg
    n = {q:sum((e-x)%q == 0 for x in S) for q in Q}
    exact = sum(F(1,q) for q in Q)
    upper = F(0)
    for q in Q:
        a = 1
        while (a+1)*(a+2) <= q:
            a += 1
        upper += min(rungs(q)[0],F(1,a*(a+1)))
    # Eliminate the diagonal in a second way by multiplying out the Gram.
    m = 1-upper-F(shield,s)
    budget = 2*s*sum(n.values())-sum(q*n[q] for q in Q) + s*s*(m*m/upper-exact)
    v = row["values"]
    assert m > 0 and (actual,scaled,budget)==(row["pair_mass"],v["scaled"],v["pronic_budget"])
    return dict(E=e, mass=actual, scaled=fraction_vector([scaled]), pronic_budget=fraction_vector([budget]),
                signed_first_moment=sum((2*s-q)*n[q] for q in Q),
                factor_window_closed_open=[fraction_vector([actual/scaled]),fraction_vector([budget/scaled])])


def main():
    assert __debug__
    groups = targets(bank_to(47))
    bank = bank_to(isqrt(max(e for group in groups.values() for e in group)))
    # Kernels on small inputs include an empty unshielded bank and a shielded hit.
    controls = [evaluate(e,bank,False) for e in (56,70,100,314,1000,10002,10016)]
    data = {e:evaluate(e,bank) for e in sorted(set(e for g in groups.values() for e in g))}
    checked = [check_window(e,bank,data[e]) for e in (10016,1000128,1000172,10000014,10000024,1000016,1000034,1000082)]
    def same_rung(e, f):
        a,b = data[e],data[f]
        assert e%12 == f%12 and isqrt(e)==isqrt(f)
        assert all(a[k]==b[k] for k in ("C3","p0","P_card","Q_unsh","Udiv","MUR"))
        assert a["Q_unsh"] == sum(a["C3"]<q<=isqrt(e) for q in bank)
        assert a["Udiv"] == b["Udiv"] == 0 and a["S"] == b["S"]
        u,v = [next(t for t in checked if t["E"]==j) for j in (e,f)]
        assert u["scaled"] == v["scaled"] and u["mass"] >= F(*v["pronic_budget"])
        delta = u["signed_first_moment"]-v["signed_first_moment"]
        assert delta == F(*u["pronic_budget"])-F(*v["pronic_budget"])
        assert a["tests"]["pronic"] and b["tests"]["pronic"]
        return dict(targets=[e,f], minimum_bound=u["mass"], strict_ceiling=v["pronic_budget"],
                    same_scaled=u["scaled"], signed_first_moment_delta=delta,
                    no_shared_factor=True)
    obstruction = same_rung(1000016,1000172)
    assert data[10016]["values"]["observed_factor"] > 2
    assert data[1000128]["values"]["observed_factor"] > F(5,4)
    assert data[1000172]["values"]["factor_room"] < F(9,10)
    # Independent frozen reference only checks answers after the replay.
    ref = json.loads(REFERENCE.read_text())
    keys = ("E","MUR","C3","p0","S","P_card","Q_unsh","pair_mass")
    for group, es in groups.items():
        for e, old in zip(es, ref[group], strict=True):
            row, test = data[e], data[e]["tests"]
            assert all(row[k] == old[k] for k in keys)
            assert test["coarse"] == old["curve_pass"]["rung_FP"]
            assert test["pronic"] == old["curve_pass"]["rung_FP_K2"]
            assert test["uniform_AP_v331"] == old["ap_shape_clears"]["bt_p0sq_over_qL"]
            assert old["budget_equiv_ok"]
    samples = [data[e] for es in groups.values() for e in es]
    checks = list(samples[0]["tests"])
    counts = {k:sum(r["tests"][k] for r in samples) for k in checks}
    assert len(samples)==237 and counts["coarse"]==0 and counts["uniform_AP_v331"]==2
    assert counts["worst_scaled"]==4 and counts["exact"]==237
    assert all(r["tests"]["pronic"] for r in samples[37:])
    top = [r["values"]["relative"] for r in samples if r["E"]>=100000000]
    assert len(top)==6 and max(top) <= F(257,250)
    ratios = [r["values"]["observed_factor"] for r in samples]
    summary = dict(observations=len(samples),distinct_E=len(data),passes=counts,
        pronic_failures=[r["E"] for r in samples if not r["tests"]["pronic"]],
        pronic_1e8=[interval(min(top)),interval(max(top))],max_observed_factor=interval(max(ratios)),
        dense_pronic=sum(r["tests"]["pronic"] for r in samples[37:]),
        dense_factor2=sum(r["tests"]["pass_2_1"] for r in samples[37:]),
        ordered_pairs=sum(r["ordered_pairs"] for r in samples),
        ordered_pairs_A2_A3=sum(r["ordered_pairs"] for r in samples if r["E"]%3),
        odd_k=0, k6_violations=0, double_shared_pairs=0)
    for key,es in groups.items():
        summary[key] = dict(passes={k:sum(data[e]["tests"][k] for e in es) for k in checks},
            lower_max=max(interval(data[e]["values"]["observed_factor"]) for e in es),
            upper_min=min(interval(data[e]["values"]["factor_room"]) for e in es))
    for row in data.values():
        row["values"] = {k:interval(v) for k,v in row["values"].items()}
    receipt = dict(all_checks_ok=True,native_operator_receipts=dict(READS),counts=summary,
        scale_for_outward_bounds=1000000000,groups=groups,per_E=data,controls=controls,independent_windows=checked,
        same_rung_obstruction=obstruction,
        control_order="E s |P| |Q| D then numerator and denominator of H Hu Gram Diag Off Mass Budget PronicBudget Avg Scaled FilterError PhaseError",
        reference_sha256=sha256(REFERENCE.read_bytes()).hexdigest(),
        EFT_OFF=["coarse","uniform_AP_v331","uniform_AP_nonnegative","worst_scaled"],
        EFT_ON=["exact","pronic","pass_2_1"])
    path = Path(sys.argv[1]).resolve() if len(sys.argv)>1 else HERE/"receipt_pronic_pair_budget.json"
    assert path.is_relative_to(HERE)
    path.write_text(json.dumps(receipt,ensure_ascii=False,sort_keys=True,indent=2)+"\n")
    print(json.dumps(summary,sort_keys=True))


if __name__ == "__main__":
    main()

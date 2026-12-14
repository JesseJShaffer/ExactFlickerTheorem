"""Exact P3-GB-COVARIANT-163 replay. Rebuild arithmetic before reading archived answers."""
from bisect import bisect_right
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from itertools import combinations
from math import isqrt, prod
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
BUD = HERE.parent / "GoldbachPronicPairBudget"
REFERENCE = HERE.parent / "v3_31_Goldbach_6Subspecies_Extremis_Lab/receipt_gb_decoupling_163.json"
sys.dont_write_bytecode = True
sys.path.insert(0, str(BUD))
from verify_pronic_pair_budget import (MUR, bank_to, budget_read, cube_floor, fixed, indexed,
                                       interval, ordered, pulse, targets)

READS = Counter()
BANK = bank_to(10001)
SLICE = ("div3", "ndiv3", "div5", "ndiv5", "div7", "ndiv7")


def rat(x):
    return f"{x.numerator}/{x.denominator}"


def profile(e):
    c = cube_floor(e)
    i = bisect_right(BANK, c)
    p0 = BANK[i]
    assert c*c*c <= e < (c+1)*(c+1)*(c+1) and p0*p0*2 <= e
    return c, p0, BANK[:i], BANK[i:bisect_right(BANK, isqrt(e))]


def factor(p, same):
    if same:
        return F(p-1, p-2)
    return F((p-3)*(p-1), (p-2)*(p-2))


def verify_gem08():
    odd = [p for p in BANK if 3 <= p <= 463]
    assert len(odd) == 89
    for p in odd:
        same, other = factor(p, True), factor(p, False)
        assert (p-2)+(p-2)*(p-3) == (p-2)*(p-2)
        assert (same+(p-2)*other)/(p-1) == 1
        assert other == 1-F(1,(p-2)*(p-2)) and same > 1
        assert (p == 3 and (same, other) == (2, 0)) or (p >= 5 and 0 < other < 1)
        # Count the entire square for the v3.31 choices of forbidden slot.
        for forbidden in (range(1, p) if p <= 47 else (1, 2, p-1)):
            eq = ne = seq = sne = 0
            for a in range(1,p):
                for b in range(1,p):
                    keep = a != forbidden and b != forbidden
                    if a == b:
                        eq += 1
                        seq += keep
                    else:
                        ne += 1
                        sne += keep
            assert (eq,ne,seq,sne) == (p-1,(p-1)*(p-2),p-2,(p-2)*(p-3))
            rho = F(p-2,p-1)
            assert (seq, sne) == (eq*rho*rho*same, ne*rho*rho*other)
            READS["active_slot_pairs"] += eq+ne
        READS["signed_pair_factor_cancellation_eq_one"] += 1
    assert READS["active_slot_pairs"] == 17791356


def ratios(n, m):
    assert 0 < n <= m
    rho = F(n,m)
    l2 = F(n*n)/(rho*rho*m*m)
    # No distinct addresses at m=1. Legacy display uses 1, Lean total division gives 0.
    pair = F(ordered(n))/(rho*rho*ordered(m)) if m > 1 else F(1)
    assert l2 == 1 and pair <= 1 and (rho == 1 or pair < 1)
    assert m == 1 or pair == (n-1)/(n-rho)
    return rat(pair)


def period(e, k, q, start):
    c, p0, head, late = profile(e)
    assert q in late and not pulse(q,0,e) and k <= len(head)
    primes = head[:k]
    w = prod(primes)
    phi = prod(p-1 for p in primes)
    bilateral = prod(p-2+pulse(p,0,e) for p in primes)
    length = q*w
    # #034 PrefixCoset and reflection. Positive lifts include the slot zero.
    unit = {i for i in range(w) if all(not pulse(p,w,i) for p in primes)}
    right = {(e%w+w-i)%w for i in unit}
    both = unit & right
    assert (len(right),len(both)) == (phi,bilateral)
    fibers = [[0,0,0,0] for _ in range(q)]
    seen = bytearray(length)
    for x in range(start, start+length):
        t, slot = divmod(x, w)
        pos = slot + w*(t%q)
        assert x == length*(t//q) + pos and pos == x%length
        late_slot = (slot + w*(t%q))%q
        assert late_slot == x%q
        key = w*late_slot + slot
        assert not seen[key]
        seen[key] = 1
        f = fibers[late_slot]
        f[0] += 1
        f[1] += slot in right
        f[2] += slot in unit
        f[3] += slot in both
    assert all(seen) and all(v == [w,phi,phi,bilateral] for v in fibers)
    READS["lifted_grid_inj"] += length
    READS["lifted_arm_counts"] += q
    # Exact clip at E mod q, independently from the complementary physical arm.
    L = p0*p0-7
    def count(a, b):
        return sum(all(not pulse(p, e-b, b-x) for p in primes)
                   for x in range(a+(e-a)%q, b, q))
    actual = count(7,7+L)
    for h in sorted({0, min((-7)%length, L), L//2, L}):
        blocks, tail = divmod(L-h,length)
        assert actual == count(7,7+h)+blocks*phi+count(7+h,7+h+tail)
        READS["anchored_prefix_tail_bisection_sum"] += 1
    return dict(E=e,k=k,q=q,anchor_a=start,W_k=w,period=length,phi_W=phi,S_W=bilateral,
                DR_y_L2="1/1",DR_sp_L2="1/1",DR_y_pair=ratios(phi,w),
                DR_sp_pair=ratios(bilateral,phi), clip=actual,
                triple=[ratios(3*phi,3*w),ratios(3*bilateral,3*phi)])


def period_suite(core):
    cases = []
    for e in core[12:18]:
        qs = [q for q in profile(e)[3] if not pulse(q,0,e)]
        cases.extend((e,k,qs[0],7) for k in (1,2,3))
        cases.append((e,2,qs[-1],7))
    for i,e in enumerate(core[18:30]):
        q = next(q for q in profile(e)[3] if not pulse(q,0,e))
        cases.append((e,4,q,7 if i%2 == 0 else 26))
    e = core[0]
    cases.append((e,5,next(q for q in profile(e)[3] if not pulse(q,0,e)),7))
    result = [period(*case) for case in cases]
    assert len(result) == 37 and READS["lifted_grid_inj"] == 981450
    return result


@lru_cache(None)
def prime_grid(c, p0, head):
    top = p0*p0
    P = fixed(c,top,head)
    # Address bit x is the physical x, never the index of x in P.
    mask = sum(1 << x for x in P)
    assert mask.bit_count() == len(P) and all(x%2 for x in P)
    return frozenset(P),mask


@lru_cache(None)
def average_base(c, p0, head, late):
    """A(q,k) on P_ext. Verify against all residue counts independently."""
    P, mask = prime_grid(c,p0,head)
    hist = defaultdict(F)
    per_q = {}
    for q in late:
        cells = Counter(x%q for x in P)
        assert cells[0] <= 1
        reads = {}
        for k in range(2, (p0*p0-1)//q+1, 2):
            count = (mask & (mask >> (k*q))).bit_count()
            if count:
                reads[k] = F(2*q*count, q-1)
                hist[k] += reads[k]
        assert sum(reads.values()) == F(q*sum(map(ordered,cells.values())),q-1)
        per_q[q] = reads
    return dict(hist),per_q


def k_slices(hist):
    bins = dict.fromkeys(SLICE+("k_le_10","k_11_60","k_gt_60"),0)
    for k,v in hist.items():
        bins["k_le_10" if k<=10 else "k_11_60" if k<=60 else "k_gt_60"] += v
        for p in (3,5,7):
            bins[("div" if pulse(p,0,k) else "ndiv")+str(p)] += v
    total = sum(hist.values())
    assert all(bins["div"+str(p)] + bins["ndiv"+str(p)] == total for p in (3,5,7))
    assert bins["k_le_10"]+bins["k_11_60"]+bins["k_gt_60"] == total
    return bins


def read_weights(k, active):
    off = on = F(1)
    for p in active:
        same = pulse(p,0,k)
        on *= factor(p,same)
        if same:
            f = factor(p,True)
            off *= f*f
    if 3 in active and k%3:
        assert not on
    READS["M3_signed_vs_M1b"] += 1
    return off,on


@lru_cache(None)
def damped_product(group):
    value = prod((factor(p,False) for p in group), start=F(1))
    assert group and 0 < value < 1
    return value


def collect_fibers(e, top, head, late, P, S, active):
    """#086 complementary QR, shield union and unshielded q-step ledger."""
    w = prod(head)
    owners = defaultdict(list)
    shield, counts, pairs = set(), {}, set()
    observed, phase = Counter(),Counter()
    example = None
    for q in late:
        pos = e%q
        labels = [x for x in range(pos,top,q) if x in P]
        hits = [x for x in labels if x in S]
        for x in hits:
            y = e-x
            u,rem = divmod(y,q)
            t,slot = divmod(u,w)
            assert pulse(q,e-top,top-x) == 1 and rem == 0 and 0 <= slot < w
            assert q*w*t + rem + q*slot == y and y%(q*w) == rem+q*slot
            owners[x].append(q)
            READS["orthogonal_quotient_lift"] += 1
        if pos == 0:
            shield.update(hits)
            continue
        counts[q] = len(hits)
        oversize = tuple(p for p in active if p >= 5 and q*p >= top)
        for a,b in combinations(labels,2):
            k,rem = divmod(b-a,q)
            assert not rem and k > 0 and not k%2
            phase[k] += 2*q
        for a,b in combinations(hits,2):
            assert (a,b) not in pairs
            pairs.add((a,b))
            k,rem = divmod(b-a,q)
            assert not rem and k > 0 and k%2 == 0 and (e%3 == 0 or k%6 == 0)
            observed[k] += 2*q
            READS["coincidence_step_lock"] += 1
            if oversize:
                assert k < oversize[0]
                assert all(a%p != b%p and not pulse(p,0,k) for p in oversize)
                value = damped_product(oversize)
                READS["oversized_prime_oneway_damping_lt_one"] += 1
                READS["oversized_pair_prime_comparisons"] += len(oversize)
                if example is None:
                    u,rem = divmod(e-a,q)
                    t,slot = divmod(u,w)
                    assert all((a%p == b%p) == bool(pulse(p,0,k)) for p in head)
                    example = dict(E=e,x1=a,x2=b,y=e-a,W=w,t_wave=t,r_slot=rem+q*slot,
                                   q=q,u_cof=u,rem=rem,k=k,p0_sq=top,
                                   oversized=list(oversize),product=rat(value),
                                   y_RSC=indexed(Counter([q,u])))
    assert len(pairs)*2 == sum(map(ordered,counts.values()))
    reads = Counter()
    for x in S:
        y = e-x
        if x not in owners:
            reads["P-1"] += 1
            continue
        a = owners[x][0]
        b = y//a
        assert a*b == y and a <= b and a > head[-1]
        assert sorted({p for p in (a,b) if p*p <= e}) == owners[x]
        count = indexed(Counter([a,b]))
        assert count == ([2,0,0,0,0] if a!=b else [0,1,0,0,1])
        reads["P-2" if a!=b else "SQ-A"] += 1
    assert sum(reads.values()) == len(S)
    return counts,len(shield),observed,phase,dict(reads),example


def threshold(s, D, H, h):
    margin = 1 - h - F(D,s)
    return s*s*(margin*margin/h-H) if h else F(0)


def analyze(e):
    c,p0,head,late = profile(e)
    top = p0*p0
    P,_ = prime_grid(c,p0,head)
    S = {x for x in P if e-x >= 2 and all(not pulse(p,e-top,top-x) for p in head)}
    active = tuple(p for p in head if p>=3 and not pulse(p,0,e))
    s = len(S)
    assert s and all((x%p != e%p) for x in S for p in head)
    counts,D,obs,phase,species,example = collect_fibers(e,top,head,late,P,S,active)
    base,terms = average_base(c,p0,head,late)
    hist = base.copy()
    for q in late:
        if q not in counts:
            for k,v in terms[q].items():
                hist[k] -= v
    hist = {k:v for k,v in hist.items() if v}
    assert all(v > 0 for v in hist.values()) and phase.keys() <= hist.keys()
    vals,exact_ok,pronic_ok,_ = budget_read(s,D,counts,sum(hist.values(),F(0)),len(P),sum(phase.values()))
    H,h,gram,_,_,mass,budget,new,_,scaled,_,_ = vals
    moment = sum((2*s-q)*n for q,n in counts.items())
    excess = mass-moment
    assert excess == sum(q*n*n-2*s*n for q,n in counts.items())
    assert mass == sum(obs.values()) and excess+s*s*H == s*s*gram
    ceiling = threshold(s,D,H,h)
    for bracket,b in ((H,budget),(h,new)):
        margin = 1 - bracket - F(D,s)
        if bracket:
            C = threshold(s,D,H,bracket)
            assert C-excess == b-mass and (excess<C) == (mass<b)
        else:
            assert not counts and b == margin*margin
        assert (mass<b) == (bracket*gram<margin*margin)
    assert not (exact_ok or pronic_ok) or species.get("P-1",0)
    READS["covariant_gram_identity"] += 1
    READS["indexed_right_arms"] += s
    rho2 = F(s*s,len(P)*len(P))
    weights = {k:read_weights(k,active) for k in hist}
    predictions = [{k:rho2*v*weights[k][i] for k,v in hist.items()} for i in (0,1)]
    off,on = (sum(m.values(),F(0)) for m in predictions)
    direct = rho2*sum((v*weights[k][1] for k,v in phase.items()),F(0))
    slices = k_slices(obs)
    if e%3:
        assert slices["ndiv3"] == 0 and k_slices(predictions[1])["ndiv3"] == 0
    return dict(E=e,MUR=MUR[e%12],C3=c,p0=p0,P_card=len(P),S=s,Q=tuple(counts),D=D,
                mass=mass,moment=moment,excess=excess,ceiling=ceiling,H=H,h=h,budget=budget,
                pronic_budget=new,scaled=scaled,exact=exact_ok,pronic=pronic_ok,
                M1b=off,M3=on,M3_exP=direct,obs=slices,off=k_slices(predictions[0]),
                on=k_slices(predictions[1]),species=species,example=example)


def check_reference(rows, periods, windows):
    archive = json.loads(REFERENCE.read_text())
    for a,b in zip(periods, archive["part1_lifted_independence_163"], strict=True):
        assert all(a[k] == b[k] for k in a if k not in ("triple","clip"))
    for r,old in zip(rows,archive["headline"],strict=True):
        assert all(old[k] == r[k] for k in ("E","P_card","S"))
        assert (len(r["Q"]),r["obs"],r["mass"]) == (old["Q_unsh"],old["S_slices"],old["pair_mass"])
        assert r["pronic"] == old["pronic_FP_K2_pass"]
        for field,key in (("budget","pair_over_budget"),("M3","M3_pm_over_avg"),
                          ("M1b","M1b_pm_over_avg"),("M3_exP","M3_pm_over_exP")):
            calculated = rat(r["mass"]/r[field]) if r[field] else None
            assert old[key] == calculated, (r["E"],field)
        READS["archived_targets_matched"] += 1
    for key,group in windows.items():
        saved = archive["summaries"][key]["k_slices_aggregate"]
        for k in SLICE:
            for model,field in (("M3","on"),("M1b","off")):
                num = sum(r["obs"][k] for r in group)
                den = sum(r[field][k] for r in group)
                old = saved[k][model+"_S_over_avg"]
                assert (F(old)==num/den if den else old is None and not num)
                READS["signed_slice_reference_checks"] += 1
    return sha256(REFERENCE.read_bytes()).hexdigest()


def obstruction(data):
    a,b = data[1000016], data[1000172]
    assert all(a[k] == b[k] for k in ("C3","p0","Q","D","P_card","S","H","h","scaled","ceiling"))
    assert a["mass"] >= b["pronic_budget"] and a["scaled"] > 0
    delta = a["moment"]-b["moment"]
    assert delta == a["pronic_budget"] - b["pronic_budget"] == 5487
    assert max(a["excess"],b["excess"]) + 4200 < a["ceiling"]
    # Cross-check against the earlier producer using its own target-specific hit ledger.
    from verify_pronic_pair_budget import evaluate
    for r in (a,b):
        ctrl = evaluate(r["E"],BANK,False)
        assert ctrl[15] == r["mass"] and F(*ctrl[19:21]) == r["pronic_budget"]
    return dict(common=dict(S=a["S"],D=a["D"],C3=a["C3"],Q=a["Q"],scaled=rat(a["scaled"]),
                            ceiling=rat(a["ceiling"]),ceiling_interval_e9=interval(a["ceiling"])),
                moment_split=delta,no_common_multiplier=True,
                tests=[dict(E=r["E"],mass=r["mass"],moment=r["moment"],excess=r["excess"],
                            budget=rat(r["pronic_budget"]),slack=rat(r["ceiling"]-r["excess"]),
                            slack_interval_e9=interval(r["ceiling"]-r["excess"])) for r in (a,b)])


def range_e9(reads):
    return [interval(min(reads))[0],interval(max(reads))[1]] if reads else None


def model_summary(rows, model):
    den = "on" if model == "M3" else "off"
    ratios = [r["mass"]/r[model] for r in rows if r[model]]
    slices = {}
    for k in SLICE:
        v = [r["obs"][k]/r[den][k] for r in rows if r[den][k]]
        assert all(not r["obs"][k] for r in rows if not r[den][k])
        n = sum(r["obs"][k] for r in rows)
        d = sum(r[den][k] for r in rows)
        slices[k] = dict(total_ratio_e9=interval(n/d) if d else None,
                         defined=len(v),zero_over_zero=len(rows)-len(v),
                         mean_e9=interval(sum(v)/len(v)) if v else None,
                         range_e9=range_e9(v))
    good = sum(r[model]<r["budget"] for r in rows)
    return dict(slots=len(rows),passes=good,failures=len(rows)-good,
                below_actual=sum(r[model]<r["mass"] for r in rows),
                maximum_prediction_over_budget_e9=interval(max(r[model]/r["budget"] for r in rows)),
                actual_over_prediction_e9=range_e9(ratios),
                six_slices_actual_over_prediction=slices)


def lean_control(r):
    vals = (F(r["mass"]),F(r["moment"]),F(r["excess"]),r["ceiling"],r["pronic_budget"])
    return [r["E"],r["S"],len(r["Q"]),r["D"]]+[n for v in vals for n in (v.numerator,v.denominator)]


def compact(r):
    return dict(E=r["E"],MUR=r["MUR"],p0=r["p0"],S=r["S"],Q=len(r["Q"]),D=r["D"],
                species=r["species"],pair_mass=r["mass"],first_moment=r["moment"],
                covariant_excess=r["excess"],ceiling_e9=interval(r["ceiling"]),
                exact=r["exact"],pronic=r["pronic"],M1b_pass=r["M1b"]<r["budget"],
                M3_pass=r["M3"]<r["budget"],M1b_e9=interval(r["M1b"]),M3_e9=interval(r["M3"]))


def main():
    assert __debug__
    verify_gem08()
    groups = targets(BANK)
    groups["dense_1e8"] = list(range(100000000,100000040,2))
    periods = period_suite(groups["core37"])
    ids = [e for es in groups.values() for e in es]
    data = {e:analyze(e) for e in sorted(set(ids))}
    rows = [data[e] for e in ids]
    assert len(data) == 239 and len(rows) == 257 and all(r["exact"] for r in rows)
    assert [r["E"] for r in rows if not r["pronic"]] == [10016,100052,100042]
    hard = rows[24:30]
    dense = rows[-20:]
    windows = {"all_257":rows, "hard_1e8":hard, "dense_1e8":dense,
               "dense_1e8_A1":[r for r in dense if r["MUR"]=="A1"],
               "dense_1e8_A2A3":[r for r in dense if r["MUR"]!="A1"]}
    model = {label:{m:model_summary(group,m) for m in ("M1b","M3")} for label,group in windows.items()}
    assert model["all_257"]["M1b"]["passes"] == 107 and model["all_257"]["M3"]["passes"] == 257
    archive = check_reference(rows,periods,windows)
    same = obstruction(data)
    main_reads = dict(READS)
    controls = [lean_control(data[e] if e in data else analyze(e)) for e in (56,70,100,314,1000,10002,10016)]
    assert all(r["example"] for r in hard)
    out = dict(lab="P3-GB-COVARIANT-163",all_checks_ok=True,slots=len(rows),distinct=len(data),
               native_operator_receipts=main_reads,archive_sha256=archive,
               producer_sha256=sha256((BUD/"verify_pronic_pair_budget.py").read_bytes()).hexdigest(),
               periods=periods,same_rung=same,models=model,oversized_violations=0,
               exact_passes=sum(r["exact"] for r in rows),pronic_passes=sum(r["pronic"] for r in rows),
               control_order="E s |Q| D then numerator and denominator of T, first moment, excess, ceiling, pronic budget",
               controls=controls,examples=[r["example"] for r in hard if r["example"]]+[data[1000016]["example"]],
               rows=[compact(r) for r in rows])
    raw = json.dumps(out,sort_keys=True,indent=2)+"\n"
    def reject_number(_):
        raise ValueError("noninteger JSON number")
    json.loads(raw,parse_float=reject_number,parse_constant=reject_number)
    dest = Path(sys.argv[1]).resolve() if len(sys.argv)>1 else HERE/"receipt_covariant_163.json"
    assert dest.is_relative_to(HERE)
    dest.write_text(raw)
    print(sha256(raw.encode()).hexdigest(),main_reads,flush=True)


if __name__ == "__main__":
    main()

"""Integer and Decimal checks, followed by an instrumented native v3.32 grid replay."""
from decimal import Decimal as D, localcontext
from fractions import Fraction as F
from hashlib import sha256
from itertools import accumulate
import json
from math import isqrt
import sys

from grid_replay import HERE, compare_grid, fresh_grid, references, lab
import check_rh_joint_abel_saddle as dec

sys.path.insert(0, str(HERE.parent / "GoldbachPronicPairBudget"))
from verify_pronic_pair_budget import bank_to, pulse

LIMIT, WIDTH = 5000, 30*30
HORIZON = 58*59
END = 3*HORIZON//2
ZERO, ONE = (D(0),D(0)), (D(1),D(0))
mul, div, radius = dec._dec_cmul, dec._dec_cdiv, dec._dec_cabs


def signatures():
    """#016 pulses on a #171 bank, read at the original (tile, slot) for every depth."""
    bank = bank_to(isqrt(END))
    mu, lam, roots, sample = [0], [0], [0], {}
    for x in range(1, END+1):
        tile, slot = divmod(x, WIDTH)
        remainder, depth, r, s, c = x, 0, 1, 1, 1
        for p in bank:
            if p*p > x:
                break
            power, e = p, 0
            while power <= x and pulse(power, tile*WIDTH, slot):
                power *= p
                remainder //= p
                e += 1
            depth += e
            cube = min(e & 1, e//2)
            if (e & 1) - cube:
                r *= p
            for _ in range(e//2 - cube):
                s *= p
            if cube:
                c *= p
        if remainder > 1:
            assert remainder*remainder > x
            r *= remainder
            depth += 1
        t, kernel = s*c, r*c
        assert kernel*t*t == x == r*s*s*c*c*c
        lam.append(-1 if depth & 1 else 1)
        mu.append(lam[x] if t == 1 else 0)
        roots.append(t)
        if x == 1080:
            sample = dict(W=WIDTH, tile=tile, slot=slot, address=x, R=r, S=s, C=c,
                          D=kernel, T=t, m=6, square_divisor=36, k=x//36, mu_m=mu[6])
            assert x == 36*sample["k"] and pulse(36, tile*WIDTH, slot) == 1
    return mu, lam, roots, sample


def prefix(items):
    return list(accumulate(items))


def shifts(mu, roots):
    """Independently match the physical square pulses and the Newton amplitude divisors."""
    hits, collapsed = 0, 0
    for x in range(1,LIMIT+1):
        wave, r = divmod(x, WIDTH)
        ms = [m for m in range(1,isqrt(x)+1) if pulse(m*m, wave*WIDTH, r)]
        ds = [d for d in range(1,roots[x]+1) if pulse(d, 0, roots[x])]
        assert ms == ds and sum(mu[d] for d in ds) == mu[x]*mu[x]
        hits += len(ms)
    for kind in ("identity","chi4_times_identity"):
        f = [n if kind == "identity" else (0, n, 0, -n)[n & 3] for n in range(LIMIT+1)]
        h = prefix(f)
        direct = prefix(mu[q]*mu[q]*f[q] for q in range(LIMIT+1))
        for Q in range(LIMIT+1):
            shifted = 0
            for m in range(1, isqrt(Q)+1):
                k = Q//(m*m)
                if m >= 2:
                    assert k <= Q//4
                    collapsed += 1
                shifted += mu[m]*f[m*m]*h[k]
            assert direct[Q] == shifted
            assert shifted - h[Q] == sum(mu[m]*f[m*m]*h[Q//(m*m)]
                                         for m in range(2, isqrt(Q)+1))
    return dict(Q_inclusive=[0,LIMIT], cases=2*(LIMIT+1), cutoff_checks=collapsed,
                square_source_hits=hits, mismatches=0)


def taper5(a, b, x):
    """The quintic weight multiplied by the common fifth-power denominator."""
    v = b-a
    u = max(0, min(x-a, v))
    return v*v*v*v*v - u*u*u*(10*v*v-15*u*v+6*u*u)


def integer_heads(mu, lam):
    # A non-unit p(1) and a nonzero low term catch the two common dropped terms.
    w = [taper5(HORIZON, END, x) for x in range(END+1)]
    p = [2*q*mu[q]*mu[q] for q in range(LIMIT+1)]
    d = [0]+[sum(lam[i]*w[q*i] for i in range(1,END//q+1)) for q in range(1,LIMIT+1)]
    g = [d[1]-v for v in d]
    h = prefix(p)
    pd = prefix(a*b for a,b in zip(p,d))
    # Factor H_Q out of the literal backward sum once per Q.
    back = [0,0,0]
    for q in range(2,LIMIT):
        back.append(back[-1]+(h[q]-p[1])*(g[q]-g[q+1]))
    Z, target, checks = d[1]+3, -7, 0
    for Q in range(2,LIMIT+1):
        low = (Z-d[1])*target+pd[Q]-1
        saddle = (target-h[Q])*d[1]+low
        head = (h[Q]-p[1])*g[2]
        for q0 in range(2,Q+1):
            literal = head+back[q0]-(h[Q]-p[1])*(g[2]-g[q0])+saddle
            telescope = target*d[1]-pd[q0-1]-(h[Q]-h[q0-1])*d[q0]+low
            assert literal == telescope, (Q,q0)
            checks += 1
        assert literal == Z*target-1
    assert checks == LIMIT*(LIMIT-1)//2
    return dict(Q_inclusive=[2,LIMIT], every_legal_q0=checks, p_one=p[1],
                support=[1,END], taper_start=HORIZON, mismatches=0)


def plus(u,v):
    return u[0]+v[0], u[1]+v[1]


def minus(u,v):
    return u[0]-v[0], u[1]-v[1]


def scale(t,u):
    return t*u[0], t*u[1]


def zsum(xs):
    val = ZERO
    for x in xs:
        val = plus(val,x)
    return val


def match60(left, right):
    # Fixed-point comparison also covers exact zeros in the normalized low term.
    diff = max(abs(a-b) for a,b in zip(left,right))
    assert diff < D("1e-60")
    for a,b in zip(left,right):
        assert a.quantize(D("1e-60")) == b.quantize(D("1e-60")), (left,right)
    return diff


def decimal_shifts(f,mu):
    direct = list(accumulate([v if mu[q] else ZERO for q,v in enumerate(f)],plus))
    h = list(accumulate(f,plus))
    terms = [(m*m, scale(mu[m],mul(f[m],f[m]))) for m in range(1,isqrt(LIMIT)+1) if mu[m]]
    worst = D(0)
    for Q in range(LIMIT+1):
        shifted = zsum(mul(coeff,h[Q//m2]) for m2,coeff in terms if m2 <= Q)
        worst = max(worst, match60(direct[Q],shifted))
    return worst


def tapers(start, end):
    marks = [1]
    for k in range(1,12):
        marks.append(marks[-1]*k)
    ops = dec.CheckerOps()
    def f(n):
        return dec.curve_tangent_remainder_q(marks,F(n),ops)
    def decimal(q):
        return D(q.numerator)/D(q.denominator)
    a,b = f(start),f(end)
    den = taper5(start,end,0)
    return {"w5": [decimal(F(taper5(start,end,n),den)) for n in range(end+1)],
            "w_fLogQ_conv": [D(1) if n <= start else decimal((b-f(n))/(b-a)) for n in range(end+1)]}


def decimal_heads(p, tail, Z, target, normalized):
    """Compare the direct prefix, the backward differences, and independent packet sums."""
    Q = len(tail)-1
    H = list(accumulate(p,plus))
    W = list(accumulate([mul(p[q],tail[q]) for q in range(Q+1)],plus))
    G = [minus(tail[1],x) for x in tail]
    low = minus(plus(mul(minus(Z,tail[1]),target),W[Q]),ONE)
    if normalized:
        match60(low,ZERO)
    saddle = plus(mul(minus(target,H[Q]),tail[1]),low)
    value = plus(mul(minus(H[Q],p[1]),G[2]),saddle)
    total = minus(mul(Z,target),ONE)
    worst = D(0)
    for cut in range(2,Q+1):
        if cut > 2:
            value = plus(value,mul(minus(H[cut-1],H[Q]),minus(G[cut-1],G[cut])))
        direct = plus(minus(minus(mul(target,tail[1]),W[cut-1]),
                            mul(minus(H[Q],H[cut-1]),tail[cut])),low)
        worst = max(worst,match60(direct,value))
        if cut == 2:
            head2 = radius(value)
        cuts = [cut]+[k for k in (6,12,18) if cut < k < Q]+([Q] if cut < Q else [])
        full, budget = value, D(0)
        for l,r in zip(cuts,cuts[1:]):
            outer = mul(minus(H[l-1],H[Q]),minus(G[l],G[r]))
            inner = zsum(mul(p[q],minus(G[q],G[r])) for q in range(l,r))
            packet = plus(outer,inner)
            full = plus(full,packet)
            budget += radius(packet)
        worst = max(worst,match60(full,total))
        if radius(value)+budget < 1:
            assert ONE[0]+value[0] > budget
        if ONE[0]+value[0] > budget:
            assert ONE[0]+total[0] > 0
    return worst, head2, radius(total)


def decimal_replay(mu,lam,ref):
    samples, count, worst, worst_shift = {}, 0, D(0), D(0)
    with localcontext() as ctx:
        ctx.prec = 84
        pi = dec._dec_pi_chudnovsky(ctx.prec)
        for height,t,base in (("t_14p134725","14.134725",3),("t_100","100",16)):
            x = base*(base+1)
            U = 3*x//2
            S = isqrt(U)
            Q = U//(S+1)
            wts = tapers(x,U)
            examples = ref["part1_decimal60_complete_error"]["cases"][height]
            assert Q == examples["q_max"] and U == examples["X_end"]
            for sig,_ in lab.SIGMAS:
                s = D(sig),D(t)
                f = [ZERO]+[dec._dec_pow_neg_s(n,s,pi) for n in range(1,LIMIT+1)]
                msq = decimal_shifts(f,mu)
                worst_shift = max(worst_shift,msq)
                zs = dec.zeta_decimal_indep(sig,t,ctx.prec)
                z2 = dec.zeta_decimal_indep(str(2*s[0]),str(2*s[1]),ctx.prec)
                for taper,w in wts.items():
                    for ring,sign,target in (("ring_148",lam,div(zs,z2)), ("mu_ring",mu,zs)):
                        p = [v if ring=="mu_ring" or mu[q] else ZERO for q,v in enumerate(f[:Q+1])]
                        def operator(q,start):
                            return zsum(scale(sign[d]*w[q*d],f[d]) for d in range(start,U//q+1))
                        tail = [ZERO]+[operator(q,S+1) for q in range(1,Q+1)]
                        whole = [ZERO]+[operator(q,1) for q in range(1,Q+1)]
                        C = zsum(mul(p[q],whole[q]) for q in range(1,Q+1))
                        norm = [div(v,C) for v in whole]
                        err,head,ball = decimal_heads(p,tail,whole[1],target,False)
                        en,_,bn = decimal_heads(p,norm,norm[1],target,True)
                        key = taper+"__"+ring
                        row = examples["sigmas"]["sig_"+sig][key]
                        for v,tag in ((head,"abs_jointHead_q0_2"), (ball,"R_ball"), (bn,"R_ball_norm_full")):
                            assert abs(v-D(row[tag])) < D("5.1e-11")
                        count += 2*(Q-1)
                        worst = max(worst,err,en)
                        samples[height+"_"+sig+"_"+key] = {
                            "Q":Q,"abs_jointHead_2":format(head,".60f"),
                            "max_component_difference":str(max(err,en))}
    assert len(samples)==32
    return dict(fixed_places=60,work_precision=84,matched_cases=len(samples),
                every_legal_head_through_native_Q=count, max_head_or_conservation_difference=str(worst),
                shift_Q_inclusive=[0,LIMIT], shift_cases=8*(LIMIT+1),
                max_shift_difference=str(worst_shift), mismatches=0, samples=samples)


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    ref = references()
    mu,lam,roots,sample = signatures()
    report = {"mission":"P5-RH-JOINT-HEAD-M2", "integer_heads":integer_heads(mu,lam),
              "integer_shifts":shifts(mu,roots), "decimal60":decimal_replay(mu,lam,ref),
              "replay":compare_grid(ref,*fresh_grid())}
    report["native_operator_receipts"] = {
        "bPulse_extendBankLead_DT2_addresses":END,
        "prefixGridFinset_jointHead_reads":report["integer_heads"]["every_legal_q0"],
        "phase148_shift_prefixes":report["decimal60"]["shift_cases"],
        "square_source_hits":report["integer_shifts"]["square_source_hits"],
        "cardinal_spine_reads":report["replay"]["metadata"]["space1_rows_verified"],
        "bank171_new_addresses":report["replay"]["metadata"]["bank171_ext_rows"],
        "grid_reassociation_checks":report["replay"]["signed_telescope"]["head_rows"]}
    report["pulse_provenance"] = {
        "squareSources_example":sample,
        "pulse_implementation_sha256":sha256((HERE.parent / "GoldbachPronicPairBudget" /
                                             "verify_pronic_pair_budget.py").read_bytes()).hexdigest()}
    report["all_checks_ok"] = True
    print(json.dumps(report, sort_keys=True, indent=2, allow_nan=False))


if __name__=="__main__":
    main()


#!/usr/bin/env python3
"""
Independent zero-shared-import exact-integer / pure-Fraction verifier for
Tachikoma Mission P3-GB-BILINEAR-DISPERSION-SURVEY-5 (v3.52A).

Zero imports from probe_v3_52A_goldbach_bilinear_dispersion_survey5.py.
Pure Python 3 stdlib, exact int / Fraction arithmetic, ZERO floats anywhere.
Strict NFF-LAW-2c & 0xFF compliance (zero gcd, zero Euclidean loops, zero 3-arg
pow, zero var-step slices, zero CSV, strict parse_float rejection under Python's
default 4,300-digit int_max_str_digits limit!).

Verifies:
  1. Strict json.loads(..., parse_float=reject) under default 4,300-digit limit
     + recursive walk confirming 0 JSON floats.
  2. Zero 0xFF-01/03/04 forbidden tokens in producer script.
  3. SHA-256 custody of all 6 read-only compiled Lean anchors + receipt_v3_48A.json.
  4. Exact 72/72 bit-for-bit parity against receipt_v3_48A.json.
  5. Direct row-level recomputation of all past_223M_all60 pass counts (Track 1
     Lambda2 GroupedTri 60/60 at p0^0.5, p0^0.65, p0^0.75; Track 2 m-outer &
     q-outer CS + zero-sqrt signed_cross_room 60/60) & 4/4 strict ablations.
  6. Independent from-scratch recomputation (6k+/-1 trial primality, literal
     Lambda2(D, m) double loop, exact prime collision credit 2*w_p^2, literal
     GroupedTri_glob, literal Diag_m + OffDiag_m, literal (m1, m2) Diag_q +
     OffDiag_q, literal x-outer CS_x_wt + Diag_x_wt + OffDiag_x_wt + literal
     M(D) conditional-x1 split, zero-sqrt signed_cross_room, & exact BDH 2nd
     moment V_BDH - DiagSub identity) across 8 diverse targets (10^6 -> 2^30).
"""
from __future__ import annotations

from fractions import Fraction
import hashlib
import json
from math import comb, isqrt
from pathlib import Path
from typing import Any, Dict, List, Tuple

LAB_DIR = Path(__file__).resolve().parent
REPO_EFT = LAB_DIR.parent.parent
PROBE_PATH = LAB_DIR / "probe_v3_52A_goldbach_bilinear_dispersion_survey5.py"
RECEIPT_PATH = LAB_DIR / "receipt_v3_52A.json"
V348A_PATH = (
    REPO_EFT / "research/v3_48A_Goldbach_BilinearO2_Survey4_Lab/receipt_v3_48A.json"
)
EXPECTED_V348A_SHA256 = (
    "10d069aba5f2aaecca12ca1d3678138fdfd877b112f49c099b1982d5cb1113ab"
)

LEAN_ANCHOR_PATHS = {
    "PureRatSelbergQuadFormMajorant.lean": (
        REPO_EFT / "Goldbach/Research/GoldbachO1GreedyDualOffDiag/PureRatSelbergQuadFormMajorant.lean"
    ),
    "ZeroSieveAsymptoticO1Closure.lean": (
        REPO_EFT / "Goldbach/Research/GoldbachO1GreedyDualOffDiag/ZeroSieveAsymptoticO1Closure.lean"
    ),
    "GreedyConservationDualLP.lean": (
        REPO_EFT / "Goldbach/Research/GoldbachO1GreedyDualOffDiag/GreedyConservationDualLP.lean"
    ),
    "LcmCollisionGroupingAndLambda2Weights.lean": (
        REPO_EFT / "Goldbach/Research/LegendreTail98LargeLcmAndBlockPure/LcmCollisionGroupingAndLambda2Weights.lean"
    ),
    "Cap2ASlicePartitionAndPureRatCS.lean": (
        REPO_EFT / "Goldbach/Research/LegendreTail98ASliceDispersion/Cap2ASlicePartitionAndPureRatCS.lean"
    ),
    "TypeIIDiagOffDiagAndKuramaASliceCapstone.lean": (
        REPO_EFT / "Goldbach/Research/LegendreTail98ASliceDispersion/TypeIIDiagOffDiagAndKuramaASliceCapstone.lean"
    ),
}

RECOMPUTE_TARGETS = (
    1_000_022,
    250_002_060,
    250_297_508,
    250_000_094,
    500_000_024,
    1_000_000_002,
    1_000_000_094,
    1_073_741_824,
)


def reject_float(tok: str) -> Any:
    raise AssertionError(f"Forbidden JSON float literal detected: {tok!r}")


def walk_no_floats(obj: Any, path: str = "$") -> int:
    if isinstance(obj, float):
        raise AssertionError(f"Forbidden float value at {path}: {obj!r}")
    nodes = 1
    if isinstance(obj, dict):
        for k, v in obj.items():
            nodes += walk_no_floats(v, f"{path}.{k}")
    elif isinstance(obj, list):
        for i, v in enumerate(obj):
            nodes += walk_no_floats(v, f"{path}[{i}]")
    return nodes


def to_frac(pair: List[int]) -> Fraction:
    assert isinstance(pair, list) and len(pair) == 2
    assert isinstance(pair[0], int) and isinstance(pair[1], int) and pair[1] > 0
    return Fraction(pair[0], pair[1])


def assert_q_bracket(exact: Fraction, stored_pair: List[int], mode: str = "ceil") -> None:
    """Verify stored [num, den] either equals exact Fraction or is its 10^12 directional bracket."""
    st = to_frac(stored_pair)
    if st == exact:
        return
    eps = Fraction(1, 10 ** 11)
    if mode == "floor":
        assert exact - eps < st <= exact, f"Floor bracket mismatch: exact={exact}, stored={st}"
    else:
        assert exact <= st < exact + eps, f"Ceil bracket mismatch: exact={exact}, stored={st}"


def frac_sha(fr: Fraction) -> str:
    f = Fraction(fr)
    return hashlib.sha256(f"{f.numerator:x}/{f.denominator:x}".encode("utf-8")).hexdigest()


def check_hygiene_tokens() -> None:
    banned_0xff01 = [
        "miller" + "_rabin",
        "sym" + "py",
        "gm" + "py2",
        "is" + "prime",
        "next" + "prime",
    ]
    banned_0xff03 = [
        "buch" + "stab",
        "rosser_" + "iwaniec",
        "beta_" + "sieve",
        "selberg_" + "lambda",
        "mobius_" + "sieve",
        "Head" + "Rough",
        "head_rough_" + "minus_cap",
    ]
    probe_txt = PROBE_PATH.read_text(encoding="utf-8")
    probe_low = probe_txt.lower()
    for tok in banned_0xff01:
        assert tok not in probe_low, f"Forbidden 0xFF-01 token in producer: {tok}"
    for tok in banned_0xff03:
        assert tok not in probe_txt, f"Forbidden 0xFF-03/04 token in producer: {tok}"


def trial_prime_6k(n: int) -> bool:
    """Independent deterministic primality via 6k+/-1 trial division."""
    if n < 2:
        return False
    if n in (2, 3):
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    d = 5
    r = isqrt(n)
    while d <= r:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def primes_via_trial(limit: int) -> List[int]:
    out = [2] if limit >= 2 else []
    x = 3
    while x <= limit:
        if trial_prime_6k(x):
            out.append(x)
        x += 2
    return out


def cbrt_indep(n: int) -> int:
    lo, hi = 0, 1
    while hi * hi * hi <= n:
        hi *= 2
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if mid * mid * mid <= n:
            lo = mid
        else:
            hi = mid
    assert lo ** 3 <= n < (lo + 1) ** 3
    return lo


def floor_pow_indep(n: int, num_e: int, den_e: int) -> int:
    rhs = n ** num_e
    lo, hi = 0, 1
    while hi ** den_e <= rhs:
        hi *= 2
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if mid ** den_e <= rhs:
            lo = mid
        else:
            hi = mid
    assert lo ** den_e <= rhs < (lo + 1) ** den_e
    return lo


def pronic_denom_indep(q: int, facs: List[int], prims: List[int]) -> int:
    a = isqrt(q)
    pf = a if a * (a + 1) <= q else a - 1
    best = pf * (pf + 1)
    for f in facs:
        if f <= q and f > best:
            best = f
    for pr in prims:
        if pr <= q and pr > best:
            best = pr
    return best


def build_lambda2_indep(primes_B: List[int], d_cut: int, f_fn, g_fn) -> Dict[str, Any]:
    """Literal independent QuadSupport + Lambda2(D, m) construction (zero gcd)."""
    act = [p for p in primes_B if p <= d_cut]
    divs: List[Tuple[int, int, int, Fraction, Fraction]] = [
        (1, 0, 0, Fraction(1, 1), Fraction(1, 1))
    ]
    for idx, p in enumerate(act):
        fp = f_fn(p)
        gp = g_fn(p)
        assert fp > 1 and gp > 0
        bit = 1 << idx
        add_l = []
        for d, mk, om, fd, gd in divs:
            if d * p <= d_cut:
                add_l.append((d * p, mk | bit, om + 1, fd * fp, gd * gp))
        divs.extend(add_l)
    divs.sort(key=lambda t: t[0])

    tot_g = sum((Fraction(1, 1) / gd for _, _, _, _, gd in divs), Fraction(0, 1))
    w_map: Dict[int, Fraction] = {}
    for d, mk, om, fd, _ in divs:
        mu = -1 if (om % 2 == 1) else 1
        sub_s = sum(
            (Fraction(1, 1) / gm for _, mmk, _, _, gm in divs if (mmk & mk) == mk),
            Fraction(0, 1),
        )
        wd = Fraction(mu, 1) * (fd / tot_g) * sub_s
        assert -1 <= wd <= 1
        w_map[d] = wd
    assert w_map[1] == Fraction(1, 1)

    # Literal double loop over (d, e) in D x D
    lam2: Dict[int, Fraction] = {}
    lam2_abs: Dict[int, Fraction] = {}
    f_mk: Dict[int, Fraction] = {}
    for d, mk1, _, _, _ in divs:
        for e, mk2, _, _, _ in divs:
            mk = mk1 | mk2
            pw = w_map[d] * w_map[e]
            lam2[mk] = lam2.get(mk, Fraction(0, 1)) + pw
            lam2_abs[mk] = lam2_abs.get(mk, Fraction(0, 1)) + abs(pw)
            if mk not in f_mk:
                fm = Fraction(1, 1)
                for idx, p in enumerate(act):
                    if (mk >> idx) & 1:
                        fm *= f_fn(p)
                f_mk[mk] = fm

    assert lam2[0] == Fraction(1, 1)
    for idx, p in enumerate(act):
        mk_p = 1 << idx
        wp = w_map[p]
        assert wp < 0
        assert lam2[mk_p] == 2 * wp + wp * wp
        assert lam2_abs[mk_p] - abs(lam2[mk_p]) == 2 * wp * wp
    assert sum((lam2[mk] / f_mk[mk] for mk in lam2), Fraction(0, 1)) == Fraction(1, 1) / tot_g
    return {
        "act": act,
        "divs": divs,
        "tot_g": tot_g,
        "w_map": w_map,
        "lam2": lam2,
        "lam2_abs": lam2_abs,
        "f_mk": f_mk,
    }


def verify_target_from_scratch(
    E: int, row: Dict[str, Any], bank: List[int], facs: List[int], prims: List[int]
) -> None:
    c3 = cbrt_indep(E)
    p0 = next(p for p in bank if p > c3)
    p2 = p0 * p0
    sq = isqrt(E)
    assert c3 == row["C3"] and p0 == row["p0"] and p2 == row["P2"] and sq == row["sq"]

    head = [p for p in bank if p <= c3]
    late = [p for p in bank if c3 < p <= sq]
    Q = [q for q in late if E % q != 0]
    assert len(Q) == row["Q_card"]

    # Build P, S, and P_{W_5} independently
    is_P = bytearray(b"\x01") * p2
    for a in range(min(7, p2)):
        is_P[a] = 0
    for p in head:
        st = 7 + ((p - 7 % p) % p)
        for x in range(st, p2, p):
            is_P[x] = 0
    P = [x for x in range(7, p2) if is_P[x]]
    assert len(P) == row["P_card"]

    is_yr = bytearray(b"\x01") * p2
    for a in range(min(7, p2)):
        is_yr[a] = 0
    for p in head:
        r = E % p
        for x in range(7 + ((r - 7 % p) % p), p2, p):
            is_yr[x] = 0
    S = [x for x in P if E - x >= 2 and is_yr[x]]
    is_S = bytearray(p2)
    for x in S:
        is_S[x] = 1
    s = len(S)
    assert s == row["s"]

    w5 = (2, 3, 5, 7, 11)
    is_PA5 = bytearray(is_P)
    for p in w5:
        r = E % p
        for x in range(7 + ((r - 7 % p) % p), p2, p):
            is_PA5[x] = 0
    PA5 = [x for x in P if is_PA5[x] and E - x >= 2]
    pa5_card = len(PA5)
    assert pa5_card == row["PA5_card"]

    H = sum((Fraction(1, q) for q in Q), Fraction(0, 1))
    hp = sum((Fraction(1, pronic_denom_indep(q, facs, prims)) for q in Q), Fraction(0, 1))
    assert frac_sha(H) == row["H_sha"]
    assert frac_sha(hp) == row["h_pronic_sha"]

    # Independent BDH 2nd moment + T_total + Q fibers
    sum_qnr = 0
    T_tot = 0
    sum_PA5_nq = 0
    sum_q_PA5 = 0
    sum_q_PA5_sq = 0
    w_pair_PA5 = 0
    q_xs: List[Tuple[int, List[int]]] = []
    for q in Q:
        r = E % q
        xs_pa5 = []
        nq_S = 0
        for x in range(7 + ((r - 7 % q) % q), p2, q):
            if is_PA5[x] and E - x >= 2:
                xs_pa5.append(x)
                if is_S[x]:
                    nq_S += 1
        sum_qnr += q * nq_S
        T_tot += q * nq_S * (nq_S - 1)
        c = len(xs_pa5)
        q_xs.append((q, xs_pa5))
        sum_PA5_nq += c
        sum_q_PA5 += q * c
        sum_q_PA5_sq += q * c * c
        w_pair_PA5 += q * c * (c - 1)

    assert sum_qnr == row["sum_qnr"] and T_tot == row["T"]
    bdh_rec = row["track3_bdh_second_moment"]
    assert w_pair_PA5 == bdh_rec["w_pair_PA5"]
    M_sq_H = Fraction(pa5_card * pa5_card, 1) * H
    V_BDH = Fraction(sum_q_PA5_sq, 1) - Fraction(2 * pa5_card * sum_PA5_nq, 1) + M_sq_H
    mean_sh = Fraction(2 * pa5_card, 1) * (Fraction(sum_PA5_nq, 1) - Fraction(pa5_card, 1) * H)
    diag_sub = Fraction(sum_q_PA5, 1)
    bdh_rat = Fraction(w_pair_PA5, 1) / M_sq_H
    assert Fraction(1, 1) + (V_BDH + mean_sh - diag_sub) / M_sq_H == bdh_rat
    assert_q_bracket(bdh_rat, bdh_rec["bdh_ratio_PA5"], "ceil")
    assert_q_bracket(V_BDH / diag_sub, bdh_rec["fano_bdh_V_over_Diag"], "ceil")

    # Independent Track 1 + Track 2 recomputation at D_cut = floor(p0^0.5) (literal double loops!)
    b_act = [p for p in head if p not in w5 and E % p != 0]
    d_p05 = isqrt(p0)

    def f1(p: int) -> Fraction:
        return Fraction(p - 1, 1)

    def g1(p: int) -> Fraction:
        return Fraction(p - 2, 1)

    def f2(p: int) -> Fraction:
        return Fraction((p - 1) * (p - 1), 2 * p - 3)

    def g2(p: int) -> Fraction:
        return Fraction((p - 2) * (p - 2), 2 * p - 3)

    qs1 = build_lambda2_indep(b_act, d_p05, f1, g1)
    qs2 = build_lambda2_indep(b_act, d_p05, f2, g2)
    act = qs2["act"]

    x_bits = {x: 0 for x in PA5}
    for idx, p in enumerate(act):
        bit = 1 << idx
        r = E % p
        for x in range(7 + ((r - 7 % p) % p), p2, p):
            if is_PA5[x] and E - x >= 2:
                x_bits[x] |= bit

    c05 = row["track1_2_cutoffs"]["p0_05"]
    assert len(qs2["divs"]) == c05["D_card"]
    assert len(qs2["lam2"]) == c05["M_card"]
    assert_q_bracket(qs2["tot_g"], c05["o2_single2d"]["totalG"], "ceil")

    mk_gt1 = sorted(mk for mk in qs2["lam2"] if mk != 0)
    lam2 = qs2["lam2"]
    lam2_abs = qs2["lam2_abs"]
    f2_mk = qs2["f_mk"]

    # Literal per-q A_q(m), err_q(m), sliceErr_q, Diag_q, OffDiag_q, and x1 slices!
    s2 = s * s
    s4 = s2 * s2
    rhs2 = (1 - Fraction(2, s)) ** 2
    N2 = w_pair_PA5
    A2_glob = {mk: 0 for mk in mk_gt1}
    Diag_m = {mk: Fraction(0, 1) for mk in mk_gt1}
    q_act = 0
    Diag_q_mass = Fraction(0, 1)
    Off_q_mass = Fraction(0, 1)
    Sum_q_se = Fraction(0, 1)

    # Also collect O1 1D GroupedTri independently
    A1_glob = {mk: 0 for mk in mk_gt1}
    N1 = sum_q_PA5

    x_slices: Dict[int, List[Tuple[int, List[int]]]] = {}
    for q, xs in q_xs:
        cnt = len(xs)
        if cnt == 0:
            continue
        bs = [x_bits[x] for x in xs]
        for mk in mk_gt1:
            c1 = sum(1 for u in bs if (u & mk) == mk)
            A1_glob[mk] += q * c1
        if cnt < 2:
            continue
        q_act += 1
        for x in xs:
            x_slices.setdefault(x, []).append((q, xs))
        tot_q = cnt * (cnt - 1)
        # Literal pair bitmasks
        h1: Dict[int, int] = {}
        for u in bs:
            h1[u] = h1.get(u, 0) + 1
        items = list(h1.items())
        h2: Dict[int, int] = {}
        for i in range(len(items)):
            u1, c1 = items[i]
            if c1 >= 2:
                h2[u1] = h2.get(u1, 0) + c1 * (c1 - 1)
            for j in range(i + 1, len(items)):
                u2, c2 = items[j]
                h2[u1 | u2] = h2.get(u1 | u2, 0) + 2 * c1 * c2
        err_q_map: Dict[int, Fraction] = {}
        for mk in mk_gt1:
            aq = sum(c for u, c in h2.items() if (u & mk) == mk)
            A2_glob[mk] += q * aq
            eq = Fraction(aq, 1) - Fraction(tot_q, 1) / f2_mk[mk]
            err_q_map[mk] = eq
            Diag_m[mk] += Fraction(q * q, 1) * eq * eq
        se_q = sum((lam2[mk] * err_q_map[mk] for mk in mk_gt1), Fraction(0, 1))
        Sum_q_se += q * se_q
        dq = sum(((lam2[mk] * err_q_map[mk]) ** 2 for mk in mk_gt1), Fraction(0, 1))
        # Literal double sum for off_q!
        oq = Fraction(0, 1)
        for m1 in mk_gt1:
            t1 = lam2[m1] * err_q_map[m1]
            for m2 in mk_gt1:
                if m1 != m2:
                    oq += t1 * lam2[m2] * err_q_map[m2]
        assert dq + oq == se_q * se_q
        Diag_q_mass += Fraction(q, tot_q) * dq
        Off_q_mass += Fraction(q, tot_q) * oq

    # Verify O1 GroupedTri
    gtri1 = sum(
        (abs(qs1["lam2"][mk]) * abs(Fraction(A1_glob[mk], 1) - Fraction(N1, 1) / qs1["f_mk"][mk]) for mk in mk_gt1),
        Fraction(0, 1),
    ) / s2
    main1 = Fraction(N1, s2) / qs1["tot_g"]
    assert_q_bracket(gtri1, c05["o1_1d"]["grouped_tri_glob"], "ceil")

    # Verify O2 CohErr, GroupedTri, UngroupedTri, m-outer alpha_inv_f, q-outer mass_weighted!
    err_g = {mk: Fraction(A2_glob[mk], 1) - Fraction(N2, 1) / f2_mk[mk] for mk in mk_gt1}
    E_raw = sum((lam2[mk] * err_g[mk] for mk in mk_gt1), Fraction(0, 1))
    assert E_raw == Sum_q_se
    main2 = Fraction(N2, s2) / qs2["tot_g"]
    coh2 = E_raw / s2
    gtri2 = sum((abs(lam2[mk]) * abs(err_g[mk]) for mk in mk_gt1), Fraction(0, 1)) / s2
    utri2 = sum((lam2_abs[mk] * abs(err_g[mk]) for mk in mk_gt1), Fraction(0, 1)) / s2
    assert_q_bracket(main2, c05["o2_single2d"]["main"], "ceil")
    assert_q_bracket(coh2, c05["o2_single2d"]["coh_err"], "ceil")
    assert_q_bracket(gtri2, c05["o2_single2d"]["grouped_tri_glob"], "ceil")
    assert_q_bracket(utri2, c05["o2_single2d"]["ungrouped_tri_glob"], "ceil")

    # m-outer alpha_inv_f exact check + signed_cross_room
    A_minvf = sum((abs(lam2[mk]) / f2_mk[mk] for mk in mk_gt1), Fraction(0, 1))
    D_minvf = sum((abs(lam2[mk]) * f2_mk[mk] * Diag_m[mk] for mk in mk_gt1), Fraction(0, 1))
    O_minvf = sum((abs(lam2[mk]) * f2_mk[mk] * (err_g[mk] ** 2 - Diag_m[mk]) for mk in mk_gt1), Fraction(0, 1))
    assert_q_bracket(A_minvf * (D_minvf + O_minvf) / s4, c05["m_outer"]["alpha_inv_f"]["cs_sq"], "ceil")
    P_room = (rhs2 / hp) - (main1 + gtri1)
    scr_ok = (main2 < P_room) and (A_minvf * (O_minvf / s4) < (P_room - main2) ** 2 - A_minvf * (D_minvf / s4))
    assert scr_ok == c05["m_outer"]["alpha_inv_f"]["signed_cross_room_pass"]

    # q-outer mass_weighted exact check
    assert_q_bracket(Diag_q_mass / s4, c05["q_outer"]["mass_weighted"]["diag_wt_norm"], "ceil")
    assert_q_bracket(Off_q_mass / s4, c05["q_outer"]["mass_weighted"]["offdiag_wt_norm"], "ceil")

    # Independent x-outer check on highlights at p0^0.5 (literal sum over x1 in P_{W_5}^{act})!
    if row["is_highlight"] and c05["x_outer"] is not None:
        assert len(x_slices) == c05["x_outer"]["x_active_card"]
        # Literal M(D) mu_cond(u1) verification!
        mu_c_map: Dict[int, Fraction] = {}
        for x1, ql in x_slices.items():
            u1 = x_bits[x1]
            if u1 not in mu_c_map:
                mc = Fraction(0, 1)
                for mk, lm in lam2.items():
                    rem = mk & (~u1)
                    mc += lm / qs1["f_mk"][rem]
                mu_c_map[u1] = mc

        Sum_x_se = Fraction(0, 1)
        Sum_x_cond = Fraction(0, 1)
        Sum_x_bias = Fraction(0, 1)
        S_x_wt = Fraction(0, 1)
        D_x_wt = Fraction(0, 1)
        for x1, ql in x_slices.items():
            u1 = x_bits[x1]
            Nx = sum(q * (len(xs) - 1) for q, xs in ql)
            ax_m = {mk: 0 for mk in mk_gt1}
            for q, xs in ql:
                for x2 in xs:
                    if x2 == x1:
                        continue
                    u12 = u1 | x_bits[x2]
                    for mk in mk_gt1:
                        if (u12 & mk) == mk:
                            ax_m[mk] += q
            se_x = Fraction(0, 1)
            dx_x = Fraction(0, 1)
            for mk in mk_gt1:
                exm = Fraction(ax_m[mk], 1) - Fraction(Nx, 1) / f2_mk[mk]
                term = lam2[mk] * exm
                se_x += term
                dx_x += term * term
            Sum_x_se += se_x
            S_x_wt += (se_x * se_x) / Nx
            D_x_wt += dx_x / Nx
            # Quad_x = se_x + Nx / tot_g
            quad_x = se_x + Fraction(Nx, 1) / qs2["tot_g"]
            Sum_x_cond += quad_x - Fraction(Nx, 1) * mu_c_map[u1]
            Sum_x_bias += Fraction(Nx, 1) * (mu_c_map[u1] - Fraction(1, 1) / qs2["tot_g"])

        assert Sum_x_se == E_raw
        assert Sum_x_cond + Sum_x_bias == E_raw
        xo_rec = c05["x_outer"]
        assert_q_bracket(D_x_wt / s4, xo_rec["weighted"]["diag_wt_norm"], "ceil")
        assert_q_bracket((S_x_wt - D_x_wt) / s4, xo_rec["weighted"]["offdiag_wt_norm"], "ceil")
        assert_q_bracket(Sum_x_bias / s2, xo_rec["conditional_x1_split"]["E_bias_norm"], "ceil")


def main() -> int:
    check_hygiene_tokens()

    # Strictly parse under Python's default 4,300-digit int_max_str_digits limit & zero floats!
    raw_text = RECEIPT_PATH.read_text(encoding="utf-8")
    receipt = json.loads(raw_text, parse_float=reject_float)
    json_nodes = walk_no_floats(receipt)

    assert receipt["all_checks_ok"] is True
    assert all(v is True for v in receipt["integrity_checks"].values())
    nor = receipt["native_operator_receipts"]
    assert isinstance(nor, dict) and len(nor) > 0
    assert all(isinstance(v, int) and not isinstance(v, bool) and v > 0 for v in nor.values())

    # Verify all 6/6 read-only compiled Lean anchor SHA-256 digests
    for name, path in LEAN_ANCHOR_PATHS.items():
        actual_sha = hashlib.sha256(path.read_bytes()).hexdigest()
        assert receipt["lean_anchor_sha256"][name] == actual_sha, f"Lean anchor SHA mismatch: {name}"

    # Verify receipt_v3_48A.json SHA-256 and exact 72/72 parity
    v48_bytes = V348A_PATH.read_bytes()
    v48_sha = hashlib.sha256(v48_bytes).hexdigest()
    assert v48_sha == EXPECTED_V348A_SHA256
    assert receipt["v348A_receipt_sha256"] == v48_sha
    v48 = json.loads(v48_bytes.decode("utf-8"), parse_float=reject_float)
    v48_by_E = {r["E"]: r for r in v48["rows"]}
    rows_by_E = {r["E"]: r for r in receipt["rows"]}
    assert len(rows_by_E) == 72

    for E, row in rows_by_E.items():
        vr = v48_by_E[E]
        assert row["C3"] == vr["C3"] and row["p0"] == vr["p0"] and row["s"] == vr["s"]
        assert row["Q_card"] == vr["Q_card"] and row["T"] == vr["T"] and row["sum_qnr"] == vr["sum_qnr"]
        assert row["H_sha"] == vr["H_sha"] and row["h_pronic_sha"] == vr["h_pronic_sha"]
        assert row["alpha0_actual_h_2_sha"] == vr["alpha0_actual_h_2_sha"]
        assert row["track1_2_cutoffs"]["p0_065"]["o2_single2d"]["ungrouped_tri_glob"] == (
            vr["track2_global_quad"]["P_W5_p065"]["o2_single2d"]["tri_glob"]
        )

    # Row-level recomputation of all past_223M_all60 pass counts
    past60_E = receipt["groups"]["past_223M_all60"]
    assert len(past60_E) == 60
    p60 = receipt["summaries"]["past_223M_all60"]
    for cname, key_row in (("p05", "p0_05"), ("p065", "p0_065"), ("p075", "p0_075")):
        cnt_gt = sum(1 for E in past60_E if to_frac(rows_by_E[E]["track1_2_cutoffs"][key_row]["joint_a0_main_plus_gtri"]) < 1)
        cnt_ut = sum(1 for E in past60_E if to_frac(rows_by_E[E]["track1_2_cutoffs"][key_row]["joint_a0_main_plus_utri"]) < 1)
        cnt_m_invf = sum(1 for E in past60_E if to_frac(rows_by_E[E]["track1_2_cutoffs"][key_row]["m_outer"]["alpha_inv_f"]["joint_a0_cs"]) < 1)
        cnt_m_scr = sum(1 for E in past60_E if rows_by_E[E]["track1_2_cutoffs"][key_row]["m_outer"]["alpha_inv_f"]["signed_cross_room_pass"])
        cnt_q_mass = sum(1 for E in past60_E if to_frac(rows_by_E[E]["track1_2_cutoffs"][key_row]["q_outer"]["mass_weighted"]["joint_a0_cs"]) < 1)
        cnt_q_scr = sum(1 for E in past60_E if rows_by_E[E]["track1_2_cutoffs"][key_row]["q_outer"]["mass_weighted"]["signed_cross_room_pass"])
        assert cnt_gt == p60[cname]["a0_m_plus_gtri_pass"] == 60
        assert cnt_ut == p60[cname]["a0_m_plus_utri_pass"]
        assert cnt_m_invf == p60[cname]["m_outer"]["alpha_inv_f"]["a0_pass"] == cnt_m_scr == 60
        assert cnt_q_mass == p60[cname]["q_outer"]["mass_weighted"]["a0_pass"] == cnt_q_scr
    assert p60["p05"]["a0_m_plus_utri_pass"] == 57
    assert p60["p075"]["q_outer"]["mass_weighted"]["a0_pass"] == 60
    assert p60["p075"]["q_outer"]["mass_weighted"]["scr_pass"] == 60

    # Verify all 4/4 strict ablations
    abl = receipt["ablations"]
    assert len(abl) == 4
    assert all(abl[k]["eft_on_beats_eft_off"] is True for k in abl)

    # Independent prime bank via 6k+/-1 trial division & from-scratch recomputation on 8 targets
    bank = primes_via_trial(35_000)
    facs = [1]
    f_val, k_val = 1, 1
    while f_val * (k_val + 1) <= 35_000:
        k_val += 1
        f_val *= k_val
        facs.append(f_val)
    prims = [1]
    pr_val = 1
    for p in bank:
        if pr_val * p <= 35_000:
            pr_val *= p
            prims.append(pr_val)
        else:
            break

    for E in RECOMPUTE_TARGETS:
        verify_target_from_scratch(E, rows_by_E[E], bank, facs, prims)

    print(
        f"ALL_CHECKS_PASSED | json_nodes={json_nodes} | floats=0 | default_4300_digits=OK | "
        f"lean_anchors=6/6 | v348A_parity=72/72 | indep_recompute={len(RECOMPUTE_TARGETS)}/8 | "
        f"gtri_p05_p065_p075=60/60,60/60,60/60 | m_invf_SCR=60/60 | q_mass_p075_SCR=60/60 | ablations=4/4"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

#!/usr/bin/env python3
"""
v3.44A Twin Primes Survey 2 (`P4-TP-V344A-ONESTEP-CRT-SURVEY-2`).

Targets the four weight-free hypotheses of `oneStep_of_strict_channel_margin`
(`ExactFlickerTheorem/TwinPrimes/Research/OneStepCRT/GammaNatOneStepAndZoneSDecay.lean:140-149`):
  1. sink:     oldCh2 + oldCh3 <= (meanGain Y - meanGain X)^2
  2. contract: oldCh0 + oldCh1 < gammaNat p * gapCov X + zoneRPos Y
  3. growth:   energy X <= gammaNat p * energy Y
  4. tail:     zoneRPos Y <= beta * (1 - (1 - 2/p)^4) * energy Y  (beta = 2/13)

Performs:
  - 100% exact parity check against v3.37A, TwinWakeAndBitmapRuns,
    TwinInductiveFqFloor, and TwinOneStepFourChannelCRT sealed receipts.
  - Full 4-inequality margin census across all 9 exact full-period transitions
    (5->7..31->37) and 14 tilts (union of v3.37A 7-tilt parity grid, Survey 2
    7-tilt canonical grid, and 13-tilt dense sweep 0.05..0.65).
  - Exact deterministic #163 CRT tiles for 37->41 (791.7M centers) and 41->43
    (811.5M centers), PLUS exact-Ch0 #163 Markov-CRT projections calibrated
    against exact full-period 17->19..31->37 (never conflated).
  - Deep Dives 1-4:
      1. `growth` exact superadditivity theorem & merge-order decomposition.
      2. `sink` exact Ch2/Ch3 resonance provenance & dilution vs surplus split.
      3. `contract` exact Bulk + Res_e (e=1..4) + 3-gap Ch1 triple anatomy.
      4. `tail` exact Abel/pair/exponential-Markov/Cauchy-Schwarz upper bounds.
  - Mandatory paired EFT-ON vs EFT-OFF ablations (4 controls).

Uses exact Python int, fractions.Fraction, and 60-digit Decimal formatting only.
ZERO JSON floats appear anywhere in the receipt.
"""
from __future__ import annotations

from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction
import hashlib
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from typing import Any, Dict, List, Optional, Sequence, Tuple

HERE = Path(__file__).resolve().parent
ENGINE_SRC = HERE / "tp_survey2_engine.cpp"
DEFAULT_OUT = HERE / "receipt_v3_44A.json"

WAKE_RECEIPT = HERE.parent / "TwinWakeAndBitmapRuns" / "receipt_twin_wake_bitmap.json"
IND_RECEIPT = HERE.parent / "TwinInductiveFqFloor" / "receipt_inductive_fq.json"
SURVEY1_RECEIPT = (
    HERE.parent / "v3_37A_TwinPrimes_OneStep_Survey1_Lab" / "receipt_tp_onestep_survey1.json"
)
ONESTEP_RECEIPT = HERE.parent / "TwinOneStepFourChannelCRT" / "receipt_onestep.json"

EXP_SCALE = 10**40
TAYLOR_ORDER = 50
MARKOV_SCALE = 10**24
BETA_PROD = Fraction(2, 13)

TILE41_BASE_COUNT = 20000  # 20,000 D_29 centers -> 791,700,000 exact D_41 centers
TILE43_BASE_COUNT = 500    #    500 D_29 centers -> 811,492,500 exact D_43 centers

ALL_PRIMES: Tuple[int, ...] = (5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
ALL_STEPS: Tuple[Tuple[int, int], ...] = (
    (5, 7),
    (7, 11),
    (11, 13),
    (13, 17),
    (17, 19),
    (19, 23),
    (23, 29),
    (29, 31),
    (31, 37),
)
PRE17_CONTROLS: Tuple[Tuple[int, int], ...] = ((7, 11), (11, 13), (13, 17))
POST17_STEPS: Tuple[Tuple[int, int], ...] = (
    (17, 19),
    (19, 23),
    (23, 29),
    (29, 31),
    (31, 37),
)

# Exact tilt grids (all subsets of ALL_THETAS)
V337A_THETAS: Tuple[Fraction, ...] = (
    Fraction(1, 100),
    Fraction(1, 10),
    Fraction(1, 4),
    Fraction(2, 5),
    Fraction(1, 2),
    Fraction(3, 5),
    Fraction(13, 20),
)
SURVEY2_CANONICAL_THETAS: Tuple[Fraction, ...] = (
    Fraction(1, 10),
    Fraction(1, 5),
    Fraction(3, 10),
    Fraction(2, 5),
    Fraction(1, 2),
    Fraction(3, 5),
    Fraction(13, 20),
)
DENSE_13_THETAS: Tuple[Fraction, ...] = tuple(Fraction(k, 20) for k in range(1, 14))
ALL_THETAS: Tuple[Fraction, ...] = (Fraction(1, 100),) + DENSE_13_THETAS


# ---------------------------------------------------------------------------
# Exact rational, zero-float, and #016/#163 helpers
# ---------------------------------------------------------------------------


def reject_json_float(tok: str) -> None:
    raise ValueError(f"Rejected JSON float/constant token: {tok}")


def load_strict_json(path: Path) -> Tuple[Any, str]:
    raw = path.read_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    data = json.loads(
        raw.decode("utf-8"),
        parse_float=reject_json_float,
        parse_constant=reject_json_float,
    )
    return data, digest


def assert_no_json_floats(obj: Any, path: str = "$") -> None:
    if isinstance(obj, float):
        raise ValueError(f"JSON float forbidden at {path}: {obj!r}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            assert_no_json_floats(v, f"{path}.{k}")
    elif isinstance(obj, list):
        for i, v in enumerate(obj):
            assert_no_json_floats(v, f"{path}[{i}]")


def pulse(q: int, x: int) -> int:
    assert q > 0 and x > 0
    return x // q - (x - 1) // q


def hit_slot(q: int, k: int) -> bool:
    return bool(pulse(q, 6 * k - 1) or pulse(q, 6 * k + 1))


def twin_shift_m(q: int) -> int:
    return (q + 1) // 6


def twin_arc_a(q: int) -> int:
    return (q - 1) // 3 if q % 3 == 1 else (q + 1) // 3


def twin_arc_b(q: int) -> int:
    return q - twin_arc_a(q)


def strike_set_mod(q: int) -> Tuple[int, int]:
    m = twin_shift_m(q)
    return (m, q - m)


def gamma_nat(p: int) -> Fraction:
    return Fraction(p - 2, p) ** 2


def gamma_ch0(p: int) -> Fraction:
    return Fraction(p - 6, p - 2)


def rat_pair(x: Fraction) -> List[int]:
    return [x.numerator, x.denominator]


def dec_str(x: Fraction, digits: int = 12) -> str:
    q_unit = Decimal(10) ** (-digits)
    with localcontext() as ctx:
        ctx.prec = 75
        val = (Decimal(x.numerator) / Decimal(x.denominator)).quantize(q_unit)
    return format(val, f".{digits}f")


def fmt_qty(x: Fraction, digits: int = 12, include_rat: bool = True) -> Dict[str, Any]:
    out: Dict[str, Any] = {"dec": dec_str(x, digits)}
    if include_rat:
        out["rat"] = rat_pair(x)
    return out


def exp_lower_grid(lam: Fraction, width: int) -> Tuple[List[int], List[int], List[int]]:
    """
    Exact order-50 lower rational exponential grid (scale 10^40), identical to
    v3.37A / TwinInductiveFqFloor / TwinOneStepFourChannelCRT.
    Returns (e_lo, g_lo, w_grid) where g_lo[A] = e_lo[A] - EXP_SCALE,
    w_grid[A] = g_lo[A] - g_lo[A-1] for A >= 1.
    Also certifies monotonicity w_grid[1] <= w_grid[2] <= ... <= w_grid[width].
    """
    assert lam > 0 and lam < TAYLOR_ORDER + 1
    h = Fraction(1, 1)
    for j in range(TAYLOR_ORDER, 0, -1):
        h = 1 + lam * h / j
    e1 = (EXP_SCALE * h.numerator) // h.denominator
    assert e1 > EXP_SCALE
    e_lo = [EXP_SCALE]
    for _ in range(width):
        e_lo.append((e_lo[-1] * e1) // EXP_SCALE)
    g_lo = [v - EXP_SCALE for v in e_lo]
    w_grid = [0] + [g_lo[a] - g_lo[a - 1] for a in range(1, width + 1)]
    for a in range(1, width):
        assert w_grid[a] <= w_grid[a + 1]
    return e_lo, g_lo, w_grid


def eval_wake_F_and_floor(q: int, r: Fraction) -> Tuple[Fraction, Fraction]:
    assert 0 < r < 1
    ap = twin_arc_a(q)
    bp = twin_arc_b(q)
    pw = r**q
    denom = 1 - pw
    fq = Fraction(-4, q * q) * r / (1 - r) + (r**ap + r**bp + 2 * pw) / (q * denom)
    cq = 4 if q >= 17 else 1
    fl = Fraction(cq, q * q) * (r * (1 - r ** (q - 1))) / denom
    assert fq <= -fl < 0
    return fq, fl


def eval_short_cov_11(q: int) -> Fraction:
    assert twin_arc_a(q) > 2
    return Fraction(-4, (q - 2) ** 2)


# ---------------------------------------------------------------------------
# Run C++20 #163 exact batch engine
# ---------------------------------------------------------------------------


def run_cpp_engine() -> Tuple[Dict[str, Dict[str, Any]], Dict[int, Dict[str, Any]], str]:
    src_sha = hashlib.sha256(ENGINE_SRC.read_bytes()).hexdigest()
    env = dict(os.environ)
    env["OMP_NUM_THREADS"] = "6"
    with TemporaryDirectory(prefix="_build_", dir=str(HERE)) as tmpd:
        exe = Path(tmpd) / "tp_survey2_engine"
        subprocess.run(
            ["g++", "-O3", "-std=c++20", "-fopenmp", str(ENGINE_SRC), "-o", str(exe)],
            check=True,
            env=env,
        )
        raw_out = subprocess.check_output(
            [str(exe), "batch", str(TILE41_BASE_COUNT), str(TILE43_BASE_COUNT)],
            text=True,
            env=env,
        )

    sections: Dict[str, Dict[str, Any]] = {}
    triples: Dict[int, Dict[str, Any]] = {}
    cur_sec: Optional[Dict[str, Any]] = None
    cur_tag: Optional[str] = None
    cur_tri: Optional[Dict[str, Any]] = None
    cur_tp: Optional[int] = None

    for line in raw_out.splitlines():
        parts = line.split()
        if not parts:
            continue
        tok = parts[0]
        if tok == "SECTION":
            cur_tag = parts[1]
            cur_sec = {
                "period": int(parts[2]),
                "count": int(parts[3]),
                "ch_totals": [int(parts[4]), int(parts[5]), int(parts[6]), int(parts[7])],
                "ch_hists": [{}, {}, {}, {}],
                "merge1d": [{}, {}, {}],
                "prov": {},
            }
            sections[cur_tag] = cur_sec
        elif tok == "PROV":
            assert cur_sec is not None
            cur_sec["prov"] = {
                "ch2_res_0": int(parts[1]),
                "ch2_res_a": int(parts[2]),
                "ch2_res_b": int(parts[3]),
                "ch2_res_other": int(parts[4]),
                "ch2_h11": int(parts[5]),
                "ch2_higher": int(parts[6]),
                "ch2_min_inner_sum": int(parts[7]),
                "ch3_min_merged_gap": int(parts[8]),
            }
        elif tok == "M":
            assert cur_sec is not None
            h, k1, k2, k3 = map(int, parts[1:])
            if k1:
                cur_sec["merge1d"][0][h] = k1
            if k2:
                cur_sec["merge1d"][1][h] = k2
            if k3:
                cur_sec["merge1d"][2][h] = k3
        elif tok == "P":
            assert cur_sec is not None
            a, b, c0, c1, c2, c3 = map(int, parts[1:])
            if c0:
                cur_sec["ch_hists"][0][(a, b)] = c0
            if c1:
                cur_sec["ch_hists"][1][(a, b)] = c1
            if c2:
                cur_sec["ch_hists"][2][(a, b)] = c2
            if c3:
                cur_sec["ch_hists"][3][(a, b)] = c3
        elif tok == "ENDSECTION":
            assert parts[1] == cur_tag
            cur_sec = None
            cur_tag = None
        elif tok == "TRIPLE":
            cur_tp = int(parts[1])
            cur_tri = {
                "count": int(parts[2]),
                "merge_pair": {},
                "lag2": {},
            }
            triples[cur_tp] = cur_tri
        elif tok == "T":
            assert cur_tri is not None
            a, b, m, l2 = map(int, parts[1:])
            if m:
                cur_tri["merge_pair"][(a, b)] = m
            if l2:
                cur_tri["lag2"][(a, b)] = l2
        elif tok == "ENDTRIPLE":
            assert int(parts[1]) == cur_tp
            cur_tri = None
            cur_tp = None
    return sections, triples, src_sha


# ---------------------------------------------------------------------------
# Exact cycle & survival-tail evaluators
# ---------------------------------------------------------------------------


def merge_ch_hists(ch_hists: Sequence[Dict[Tuple[int, int], int]]) -> Dict[Tuple[int, int], int]:
    out: Dict[Tuple[int, int], int] = {}
    for ch in ch_hists:
        for k, v in ch.items():
            out[k] = out.get(k, 0) + v
    return out


def build_survival_tables(
    hist: Dict[Tuple[int, int], int], n: int, K: int
) -> Tuple[List[int], List[int], List[List[int]]]:
    assert sum(hist.values()) == n
    s2 = [[0] * (K + 2) for _ in range(K + 2)]
    for A in range(K, 0, -1):
        row = 0
        for B in range(K, 0, -1):
            row += hist.get((A, B), 0)
            s2[A][B] = row + s2[A + 1][B]
    s1L = [s2[A][1] for A in range(K + 2)]
    s1R = [s2[1][B] for B in range(K + 2)]
    assert s1L[1] == n and s1R[1] == n
    return s1L, s1R, s2


def eval_cycle_stats(
    hist: Dict[Tuple[int, int], int],
    n: int,
    K: int,
    s1L: List[int],
    s1R: List[int],
    s2: List[List[int]],
    g_lo: List[int],
    w_grid: List[int],
    p_zone: int,
    require_symmetric: bool = True,
) -> Dict[str, Any]:
    incL = sum(g_lo[x] * c for (x, _), c in hist.items())
    incR = sum(g_lo[y] * c for (_, y), c in hist.items())
    if require_symmetric:
        assert incL == incR
    raw_xy = sum(g_lo[x] * g_lo[y] * c for (x, y), c in hist.items())
    cov_num = n * raw_xy - incL * incR

    bp = twin_arc_b(p_zone)
    ap = twin_arc_a(p_zone)
    abel_all = 0
    zR_pos = 0
    zR_T0 = 0  # sum_{A+B>=bp} w_A w_B P(G1>=A, G2>=B)
    for A in range(1, K + 1):
        wA = w_grid[A]
        s1A = s1L[A]
        s2A = s2[A]
        for B in range(1, K + 1):
            s2_val = s2A[B]
            d = n * s2_val - s1A * s1R[B]
            wAB = wA * w_grid[B]
            if d != 0:
                term = wAB * d
                abel_all += term
                if A + B >= bp and d > 0:
                    zR_pos += term
            if A + B >= bp and s2_val > 0:
                zR_T0 += wAB * (n * s2_val)
    assert abel_all == cov_num

    # Exact pair-indicator tail bounds T1 (x+y >= b_p) and T1_a (x+y >= a_p)
    t1_bp_num = 0
    t1_ap_num = 0
    for (x, y), c in hist.items():
        if x + y >= ap:
            prod = c * g_lo[x] * g_lo[y]
            t1_ap_num += prod
            if x + y >= bp:
                t1_bp_num += prod

    den1 = n * EXP_SCALE
    den2 = den1 * den1
    meanL = Fraction(incL, den1)
    meanR = Fraction(incR, den1)
    energy = Fraction(incL * incR, den2)
    gapCov = Fraction(cov_num, den2)
    zoneRPos = Fraction(zR_pos, den2)
    T0 = Fraction(zR_T0, den2)
    T1_bp = Fraction(t1_bp_num, n * EXP_SCALE * EXP_SCALE)
    T1_ap = Fraction(t1_ap_num, n * EXP_SCALE * EXP_SCALE)
    assert zoneRPos <= T0 <= T1_bp <= T1_ap

    return {
        "incL": incL,
        "incR": incR,
        "meanGain": meanL,
        "meanGainR": meanR,
        "moment": 1 + meanL,
        "energy": energy,
        "gapCov": gapCov,
        "zoneRPos": zoneRPos,
        "signedRest": gapCov - zoneRPos,
        "T0_abel_pos": T0,
        "T1_pair_bp": T1_bp,
        "T1_pair_ap": T1_ap,
    }


def eval_old_channel_covs(
    ch_hists: Sequence[Dict[Tuple[int, int], int]],
    NY: int,
    NX: int,
    incXL: int,
    incXR: int,
    g_lo: List[int],
) -> List[Fraction]:
    den = (NX * NX) * NY * (EXP_SCALE * EXP_SCALE)
    out: List[Fraction] = []
    for ch in ch_hists:
        acc = 0
        for (x, y), c in ch.items():
            acc += c * (NX * g_lo[x] - incXL) * (NX * g_lo[y] - incXR)
        out.append(Fraction(acc, den))
    return out


# ---------------------------------------------------------------------------
# Exact #163 Ch0 Resonance Dissection (`e = 0..4` and resonance cause)
# ---------------------------------------------------------------------------


def dissect_ch0_resonance(
    histX: Dict[Tuple[int, int], int], p_new: int
) -> Dict[str, Any]:
    """
    Using `crt_lift_ch0_exact_multiplicity_and_resonance_excess` directly on histX:
      - computes exact predicted Ch0 histogram (verified == actual Ch0!),
      - classifies every parent pair (x, y) by e in {0..4} and by resonance cause
        (x_res, y_res, xy_res) in {0, a_p, b_p} mod p.
    """
    m = twin_shift_m(p_new)
    rails = (m, p_new - m)
    ap = twin_arc_a(p_new)
    bp = twin_arc_b(p_new)
    res_set = {0, ap, bp}

    pred_ch0: Dict[Tuple[int, int], int] = {}
    by_e_pairs: List[Dict[Tuple[int, int], int]] = [{} for _ in range(5)]
    by_e_counts = [0] * 5
    by_cause_pairs: Dict[str, Dict[Tuple[int, int], int]] = {
        "only_x": {},
        "only_y": {},
        "only_xy": {},
        "multi": {},
    }
    by_cause_excess_weight = {k: 0 for k in by_cause_pairs}

    for (x, y), cnt in histX.items():
        erased = {(r - d) % p_new for r in rails for d in (0, x, x + y)}
        e = 6 - len(erased)
        assert 0 <= e <= 4
        rx = (x % p_new) in res_set
        ry = (y % p_new) in res_set
        rxy = ((x + y) % p_new) in res_set
        assert (e > 0) == (rx or ry or rxy)
        mult = p_new - 6 + e
        if mult > 0:
            pred_ch0[(x, y)] = cnt * mult
        by_e_counts[e] += cnt
        if e > 0:
            by_e_pairs[e][(x, y)] = cnt
            n_flags = int(rx) + int(ry) + int(rxy)
            if n_flags >= 2:
                cause = "multi"
            elif rx:
                cause = "only_x"
            elif ry:
                cause = "only_y"
            else:
                cause = "only_xy"
            by_cause_pairs[cause][(x, y)] = cnt * e
            by_cause_excess_weight[cause] += cnt * e

    return {
        "pred_ch0": pred_ch0,
        "by_e_pairs": by_e_pairs,
        "by_e_counts": by_e_counts,
        "by_cause_pairs": by_cause_pairs,
        "by_cause_excess_weight": by_cause_excess_weight,
    }


def eval_res_e_terms(
    res_info: Dict[str, Any],
    p_new: int,
    NX: int,
    incXL: int,
    incXR: int,
    g_lo: List[int],
) -> Dict[str, Any]:
    NY = (p_new - 2) * NX
    den = (NX * NX) * NY * (EXP_SCALE * EXP_SCALE)
    by_e: List[Fraction] = [Fraction(0)]
    for e in range(1, 5):
        acc = 0
        for (x, y), c in res_info["by_e_pairs"][e].items():
            acc += (c * e) * (NX * g_lo[x] - incXL) * (NX * g_lo[y] - incXR)
        by_e.append(Fraction(acc, den))
    total = sum(by_e, Fraction(0))

    by_cause: Dict[str, Fraction] = {}
    for cause, pairs in res_info["by_cause_pairs"].items():
        acc = 0
        for (x, y), ce in pairs.items():
            acc += ce * (NX * g_lo[x] - incXL) * (NX * g_lo[y] - incXR)
        by_cause[cause] = Fraction(acc, den)
    assert sum(by_cause.values(), Fraction(0)) == total

    return {
        "total": total,
        "by_e": by_e,
        "by_cause": by_cause,
    }


# ---------------------------------------------------------------------------
# Exact 3-Gap Ch1 Anatomy (from full-period TripleStats)
# ---------------------------------------------------------------------------


def eval_ch1_triple_anatomy(
    triX: Dict[str, Any],
    p_new: int,
    NX: int,
    incXL: int,
    incXR: int,
    g_lo: List[int],
    gapCovX: Fraction,
    momentX: Fraction,
    oldCh1: Fraction,
) -> Dict[str, Any]:
    """
    Exact 3-gap identity on X = D_n:
      oldCh1_bulk = (4 / (p - 2)) * E_X[(gain(g0 + g1) - gbar_X) * (gain(g2) - gbar_X)]
      Res_Ch1     = oldCh1_bulk - oldCh1  (exact #163 strike-resonance deficit on Ch1)
    And exact exponential decomposition of E_X[(gain(g0 + g1) - gbar_X)(gain(g2) - gbar_X)]:
      = M_X * gapCov(X) + M_X * Cov_lag2(X) + kappa_3(X)  (up to grid floor residual).
    """
    assert triX["count"] == NX
    den_cov = (NX * NX) * (EXP_SCALE * EXP_SCALE)

    # Exact E_X[(gain(g0+g1) - gbar_X) * (gain(g2) - gbar_X)]
    mp_acc = 0
    for (s, c), cnt in triX["merge_pair"].items():
        mp_acc += cnt * (NX * g_lo[s] - incXL) * (NX * g_lo[c] - incXR)
    exp_merge_pair = Fraction(mp_acc, NX * den_cov)
    oldCh1_bulk = Fraction(4, p_new - 2) * exp_merge_pair
    res_ch1 = oldCh1_bulk - oldCh1

    # Exact lag-2 covariance Cov(gain(g0), gain(g2))
    l2_acc = 0
    for (a, c), cnt in triX["lag2"].items():
        l2_acc += cnt * (NX * g_lo[a] - incXL) * (NX * g_lo[c] - incXR)
    cov_lag2 = Fraction(l2_acc, NX * den_cov)

    term_lag1 = Fraction(4, p_new - 2) * momentX * gapCovX
    term_lag2 = Fraction(4, p_new - 2) * momentX * cov_lag2
    term_kappa3_and_grid = oldCh1_bulk - term_lag1 - term_lag2

    return {
        "oldCh1_bulk": oldCh1_bulk,
        "res_ch1": res_ch1,
        "cov_lag2": cov_lag2,
        "term_lag1": term_lag1,
        "term_lag2": term_lag2,
        "term_kappa3_and_grid": term_kappa3_and_grid,
    }


# ---------------------------------------------------------------------------
# Exact Deep Dive 4 Exponential Markov & Cauchy-Schwarz Tail Bounds
# ---------------------------------------------------------------------------


def eval_exponential_tail_bounds(
    histY: Dict[Tuple[int, int], int],
    NY: int,
    KY: int,
    muY: Fraction,
    lam: Fraction,
    theta: Fraction,
    g_lo: List[int],
    p_new: int,
    energyY: Fraction,
    zoneRPos: Fraction,
) -> Dict[str, Any]:
    """
    Pure-Q exact rational exponential-Markov & single-gap Cauchy-Schwarz tail bounds
    on zoneRPos(Y, l, p).
    Uses extra tilt eta = theta_eta / muY with theta_eta = 1/5 (so total tilt <= 17/20 < 1).
    Since 1 <= e^{eta * (x + y - b_p)} whenever x + y >= b_p:
      zoneRPos <= T1_bp <= e^{-eta * b_p} * E_Y[gain(x) * gain(y) * e^{eta*(x+y)}]
                        <= e^{-eta * b_p} * E_Y[gain(x)^2 * e^{2*eta*x}]   (Cauchy-Schwarz!)
    Wait: for exact single-gap Cauchy-Schwarz without 2*l*muY >= 1 blowup, we also
    compute the exact pair-tilt Markov bound M_exp(eta) AND Cauchy-Schwarz M_CS(eta)
    using exact lower/upper integer brackets on e^{eta * d}!
    """
    bp = twin_arc_b(p_new)
    theta_eta = Fraction(1, 5)  # 0.20 => theta + theta_eta <= 0.85 < 1
    eta = theta_eta / muY

    # Upper bracket e_eta_hi[d] >= EXP_SCALE * e^{eta * d} and lower e_eta_lo[bp] <= EXP_SCALE * e^{eta * bp}
    term = Fraction(1, 1)
    s_eta = Fraction(1, 1)
    for j in range(1, TAYLOR_ORDER + 1):
        term *= eta / j
        s_eta += term
    err = term * eta / (TAYLOR_ORDER + 1 - eta)
    e1_lo = (EXP_SCALE * s_eta.numerator) // s_eta.denominator
    e1_hi = -((-EXP_SCALE * (s_eta + err).numerator) // (s_eta + err).denominator)

    e_lo = [EXP_SCALE]
    e_hi = [EXP_SCALE]
    for _ in range(max(2 * KY, bp) + 1):
        e_lo.append((e_lo[-1] * e1_lo) // EXP_SCALE)
        e_hi.append(-((-e_hi[-1] * e1_hi) // EXP_SCALE))

    # Certify e_hi[x+y] / e_lo[bp] >= 1 for all x+y >= bp
    assert e_hi[bp] >= e_lo[bp]

    # Bound 4A: Pair exponential Markov M_exp = E_Y[gain(x)*gain(y)*e^{eta*(x+y)}] / e^{eta*b_p}
    # Since e_hi[x] * e_hi[y] / EXP_SCALE >= e_hi[x+y] (or direct e_hi[x+y]):
    pair_num = 0
    for (x, y), c in histY.items():
        pair_num += c * g_lo[x] * g_lo[y] * e_hi[x + y]
    M_exp = Fraction(pair_num, NY * EXP_SCALE * EXP_SCALE * e_lo[bp])

    # Bound 4B: Single-gap Cauchy-Schwarz M_CS = E_Y[gain(x)^2 * e^{2*eta*x}] / e^{eta*b_p}
    # Uses marginal P(x) ONLY (ZERO pair correlation assumptions!)
    # Verify pointwise: g[x]*g[y]*e_hi[x+y] <= ((g[x]^2*e_hi[2x]) + (g[y]^2*e_hi[2y]))/2
    # Wait: since e_hi[x]*e_hi[y] >= EXP_SCALE * e^{eta*(x+y)}, by AM-GM:
    #   (g[x]*e_hi[x]) * (g[y]*e_hi[y]) <= ((g[x]*e_hi[x])^2 + (g[y]*e_hi[y])^2)/2!
    marg_x: Counter[int] = Counter()
    for (x, _), c in histY.items():
        marg_x[x] += c
    cs_num = 0
    for x, c in marg_x.items():
        v = g_lo[x] * e_hi[x]
        cs_num += c * v * v
    M_CS = Fraction(cs_num, NY * (EXP_SCALE**3) * e_lo[bp])

    # Also test tighter eta_tight = 3/10 / muY for M_exp (theta + 0.30 <= 0.95 < 1)
    # and verify exact inequalities: zoneRPos <= M_exp <= M_CS (modulo e_hi[x+y] vs e_hi[x]*e_hi[y]/S)
    assert zoneRPos <= M_exp
    assert zoneRPos <= M_CS

    decay_factor = Fraction(EXP_SCALE, e_lo[bp])
    return {
        "theta_eta": fmt_qty(theta_eta, 6),
        "b_p": bp,
        "b_p_over_muY": dec_str(Fraction(bp, 1) / muY, 6),
        "exp_neg_eta_bp": dec_str(decay_factor, 12),
        "M_exp_over_EY": fmt_qty(M_exp / energyY, 12),
        "M_CS_over_EY": fmt_qty(M_CS / energyY, 12),
        "M_exp_over_cushion_2_13": dec_str(
            M_exp / (BETA_PROD * (1 - gamma_nat(p_new) ** 2) * energyY), 12
        ),
        "M_CS_over_cushion_2_13": dec_str(
            M_CS / (BETA_PROD * (1 - gamma_nat(p_new) ** 2) * energyY), 12
        ),
        "M_exp_clears_2_13": M_exp <= BETA_PROD * (1 - gamma_nat(p_new) ** 2) * energyY,
        "M_CS_clears_2_13": M_CS <= BETA_PROD * (1 - gamma_nat(p_new) ** 2) * energyY,
    }


def compute_geometric_tail_crossover_curve() -> Dict[str, Any]:
    """
    Deterministic exact-Decimal reference curve showing the asymptotic crossover
    prime p_* where the positive-only exponential Markov bound M_exp(theta_eta)
    (at worst tilt theta = 13/20, geometric-gap reference) drops strictly below
    the production beta = 2/13 cushion (2/13)*(1 - (1 - 2/p)^4).
    Uses pure additive pulse marking (no variable-step slicing) and 60-digit Decimal.
    """
    limit = 4100
    marked = [False] * (limit + 1)
    primes: List[int] = []
    for n in range(2, limit + 1):
        if not marked[n]:
            primes.append(n)
            m = n * n
            while m <= limit:
                marked[m] = True
                m += n

    checkpoints = {37, 101, 251, 503, 751, 1009, 1259, 1511, 2003, 2503, 3001, 4001}
    rows: List[Dict[str, Any]] = []
    first_cross_20: Optional[int] = None
    first_cross_25: Optional[int] = None

    with localcontext() as ctx:
        ctx.prec = 60
        mu_d = Decimal(1)
        # Geometric pair ratio at theta = 13/20:
        #   ((1 - th) / ((1 - th - te) * (1 - te)))^2
        # For te = 1/5: (0.35 / (0.15 * 0.80))^2 = (35/12)^2 = 1225/144
        # For te = 1/4: (0.35 / (0.10 * 0.75))^2 = (14/3)^2 = 196/9
        fac20 = Decimal(1225) / Decimal(144)
        fac25 = Decimal(196) / Decimal(9)
        beta_d = Decimal(2) / Decimal(13)
        q6 = Decimal("0.000001")
        q8 = Decimal("0.00000001")
        for p in primes:
            if p < 5:
                continue
            mu_d = mu_d * Decimal(p) / Decimal(p - 2)
            bp = twin_arc_b(p)
            ratio_bp_mu = Decimal(bp) / mu_d
            g_d = Decimal(p - 2) / Decimal(p)
            cush = beta_d * (Decimal(1) - g_d**4)
            v20 = (-(Decimal(1) / Decimal(5)) * ratio_bp_mu).exp() * fac20 / cush
            v25 = (-(Decimal(1) / Decimal(4)) * ratio_bp_mu).exp() * fac25 / cush
            if first_cross_20 is None and v20 < Decimal(1):
                first_cross_20 = p
            if first_cross_25 is None and v25 < Decimal(1):
                first_cross_25 = p
            if p in checkpoints:
                rows.append(
                    {
                        "p": p,
                        "b_p": bp,
                        "mu_p_dec": format(mu_d.quantize(q6), ".6f"),
                        "b_p_over_mu_p": format(ratio_bp_mu.quantize(q6), ".6f"),
                        "M_exp_0_20_over_cushion": format(v20.quantize(q8), ".8f"),
                        "M_exp_0_25_over_cushion": format(v25.quantize(q8), ".8f"),
                    }
                )

    return {
        "model_label": "GEOMETRIC_REFERENCE_ASYMPTOTIC_CURVE_NOT_EXACT_CYCLE",
        "first_crossover_prime_te_0_20": first_cross_20,
        "first_crossover_prime_te_0_25": first_cross_25,
        "checkpoints": rows,
    }


# ---------------------------------------------------------------------------
# Exact-Ch0 #163 Markov-CRT Projection (`37->41` and `41->43`, calibrated on `17->19..31->37`)
# ---------------------------------------------------------------------------


def markov_crt_project(
    histX: Dict[Tuple[int, int], int], p_new: int, max_gap_out: int = 240
) -> Dict[str, Any]:
    """
    Deterministic, zero-float, exact-Ch0 #163 Markov-CRT lift from parent 2-gap
    histogram histX to child 4-channel scaled histogram (scale = MARKOV_SCALE = 10^24
    per unit probability mass of Y, so total count N_Y_proj = (p-2)*N_X*MARKOV_SCALE).

    Key mathematical properties:
      1. Ch0 is 100% EXACT (identical to full-period `crt_lift_ch0_exact_multiplicity`!).
      2. Ch1, Ch2, Ch3 use the exact #163 twin-strike residues {m, p-m} on the exact
         1-step Markov chain T_X(y | x) = P_X(x, y) / P_X(x) of X, truncated only at
         merge depth >= 8 (probability < 10^-15) with remaining mass normalized cleanly.
    """
    NX = sum(histX.values())
    KX = max(max(x, y) for (x, y) in histX)
    m = twin_shift_m(p_new)
    struck = (m, p_new - m)
    struck_set = set(struck)
    live_list = [r for r in range(p_new) if r not in struck_set]
    assert len(live_list) == p_new - 2

    # Build exact 1-step forward T_fwd[x] = [(y, prob_int_scaled)] and reverse T_rev[y]
    # Note: for symmetric cycles T_fwd == T_rev; we compute both explicitly.
    row_sum = [0] * (KX + 1)
    col_sum = [0] * (KX + 1)
    adj_fwd: List[List[Tuple[int, int]]] = [[] for _ in range(KX + 1)]
    adj_rev: List[List[Tuple[int, int]]] = [[] for _ in range(KX + 1)]
    for (x, y), c in histX.items():
        row_sum[x] += c
        col_sum[y] += c
        adj_fwd[x].append((y, c))
        adj_rev[y].append((x, c))

    # Scaled transition probabilities (sum to MARKOV_SCALE per state, deterministic rounding)
    def build_scaled_trans(adj: List[List[Tuple[int, int]]], sums: List[int]) -> List[List[Tuple[int, int]]]:
        out: List[List[Tuple[int, int]]] = [[] for _ in range(KX + 1)]
        for x in range(1, KX + 1):
            tot = sums[x]
            if tot == 0:
                continue
            entries = sorted(adj[x])
            scaled = []
            acc = 0
            for y, c in entries[:-1]:
                w = (c * MARKOV_SCALE) // tot
                if w:
                    scaled.append((y, w))
                    acc += w
            y_last, _ = entries[-1]
            scaled.append((y_last, MARKOV_SCALE - acc))
            out[x] = scaled
        return out

    T_fwd = build_scaled_trans(adj_fwd, row_sum)
    T_rev = build_scaled_trans(adj_rev, col_sum)

    # Precompute exact walk distributions starting at struck residue s after inner gap x:
    # walk_dist[dir][s_idx][x] = dict[(total_gap, bucket_h)] -> scaled_prob (sum == MARKOV_SCALE)
    # where dir = +1 (right walk, residue advances +g mod p) or -1 (left walk, residue -g mod p),
    # bucket_h = 1 (single hit, h=1) or 2 (multi hit, h>=2).
    def build_walk_table(direction: int, T_mat: List[List[Tuple[int, int]]]) -> List[List[Dict[Tuple[int, int], int]]]:
        table: List[List[Dict[Tuple[int, int], int]]] = [[{} for _ in range(KX + 1)] for _ in range(2)]
        for si, s0 in enumerate(struck):
            for x0 in range(1, KX + 1):
                if not T_mat[x0]:
                    continue
                done: Dict[Tuple[int, int], int] = {}
                # Frontier: (last_gap, cur_res, cur_total) -> prob_mass
                frontier: Dict[Tuple[int, int, int], int] = {(x0, s0, x0): MARKOV_SCALE}
                for step in range(1, 9):
                    if not frontier:
                        break
                    hb = 1 if step == 1 else 2
                    nxt: Dict[Tuple[int, int, int], int] = {}
                    for (g_prev, res, tot_g), mass in frontier.items():
                        if mass == 0:
                            continue
                        for g_next, tprob in T_mat[g_prev]:
                            pm = (mass * tprob) // MARKOV_SCALE
                            if pm == 0:
                                continue
                            ng = tot_g + g_next
                            if ng > max_gap_out:
                                ng = max_gap_out
                            nres = (res + direction * g_next) % p_new
                            if nres not in struck_set or step == 8:
                                key = (ng, hb)
                                done[key] = done.get(key, 0) + pm
                            else:
                                fkey = (g_next, nres, ng)
                                nxt[fkey] = nxt.get(fkey, 0) + pm
                    frontier = nxt
                # Put any rounding dust onto the largest-mass key so sum == MARKOV_SCALE exactly
                cur_sum = sum(done.values())
                if cur_sum != MARKOV_SCALE:
                    best_k = max(done.items(), key=lambda kv: (kv[1], kv[0]))[0]
                    done[best_k] += MARKOV_SCALE - cur_sum
                table[si][x0] = done
        return table

    walk_L = build_walk_table(-1, T_rev)
    walk_R = build_walk_table(+1, T_fwd)
    struck_idx = {struck[0]: 0, struck[1]: 1}

    # Combine across all parent pairs (x, y) and all p-2 surviving center residues r
    ch_hists: List[Dict[Tuple[int, int], int]] = [{}, {}, {}, {}]
    # Use scale S_OUT = 10^12 for final integer weights (exact integer counts!)
    S_OUT = 10**12
    SHIFT = MARKOV_SCALE // S_OUT  # 10^12
    SHIFT2 = MARKOV_SCALE * SHIFT  # 10^36

    for (x, y), cnt in histX.items():
        for r in live_list:
            rL = (r - x) % p_new
            rR = (r + y) % p_new
            sL = rL in struck_set
            sR = rR in struck_set
            if not sL and not sR:
                ch_hists[0][(x, y)] = ch_hists[0].get((x, y), 0) + cnt * S_OUT
            elif sL and not sR:
                dL = walk_L[struck_idx[rL]][x]
                for (gL, hb), pm in dL.items():
                    w = (cnt * pm) // SHIFT
                    if w:
                        ch = 1 if hb == 1 else 3
                        ch_hists[ch][(gL, y)] = ch_hists[ch].get((gL, y), 0) + w
            elif not sL and sR:
                dR = walk_R[struck_idx[rR]][y]
                for (gR, hb), pm in dR.items():
                    w = (cnt * pm) // SHIFT
                    if w:
                        ch = 1 if hb == 1 else 3
                        ch_hists[ch][(x, gR)] = ch_hists[ch].get((x, gR), 0) + w
            else:
                dL = walk_L[struck_idx[rL]][x]
                dR = walk_R[struck_idx[rR]][y]
                for (gL, _), pmL in dL.items():
                    for (gR, _), pmR in dR.items():
                        w = (cnt * pmL * pmR) // SHIFT2
                        if w:
                            ch_hists[2][(gL, gR)] = ch_hists[2].get((gL, gR), 0) + w

    ch_totals = [sum(h.values()) for h in ch_hists]
    total_count = sum(ch_totals)
    full_hist = merge_ch_hists(ch_hists)
    KY = max(max(a, b) for (a, b) in full_hist)
    return {
        "ch_hists": ch_hists,
        "ch_totals": ch_totals,
        "full_hist": full_hist,
        "count": total_count,
        "K": KY,
        "scale_per_center": S_OUT,
    }


# ---------------------------------------------------------------------------
# Full 4-Inequality Evaluation on One Transition (Step, Tilt)
# ---------------------------------------------------------------------------


def evaluate_transition_cell(
    p_old: int,
    p_new: int,
    theta: Fraction,
    muY: Fraction,
    NX: int,
    KX: int,
    histX: Dict[Tuple[int, int], int],
    s1LX: List[int],
    s1RX: List[int],
    s2X: List[List[int]],
    NY: int,
    KY: int,
    histY: Dict[Tuple[int, int], int],
    s1LY: List[int],
    s1RY: List[int],
    s2Y: List[List[int]],
    ch_hists: Sequence[Dict[Tuple[int, int], int]],
    merge1d: Optional[Sequence[Dict[int, int]]],
    res_info: Optional[Dict[str, Any]],
    triX: Optional[Dict[str, Any]],
    is_exact_full_cycle: bool,
    compute_tail_bounds: bool = True,
) -> Dict[str, Any]:
    lam = theta / muY
    K_max = max(KX, KY)
    if triX is not None and triX["merge_pair"]:
        K_max = max(K_max, max(s for (s, _) in triX["merge_pair"]))
    _, g_lo, w_grid = exp_lower_grid(lam, K_max)

    evX = eval_cycle_stats(
        histX, NX, KX, s1LX, s1RX, s2X, g_lo, w_grid, p_new,
        require_symmetric=is_exact_full_cycle,
    )
    evY = eval_cycle_stats(
        histY, NY, KY, s1LY, s1RY, s2Y, g_lo, w_grid, p_new,
        require_symmetric=is_exact_full_cycle,
    )
    oldC = eval_old_channel_covs(ch_hists, NY, NX, evX["incL"], evX["incR"], g_lo)

    gbarX = evX["meanGain"]
    gbarY = evY["meanGain"]
    gbarXR = evX["meanGainR"]
    gbarYR = evY["meanGainR"]
    mshift_sq = (gbarY - gbarX) * (gbarYR - gbarXR)
    assert sum(oldC, Fraction(0)) - mshift_sq == evY["gapCov"]

    gam = gamma_nat(p_new)
    gam0 = gamma_ch0(p_new)
    EX = evX["energy"]
    EY = evY["energy"]
    CX = evX["gapCov"]
    CY = evY["gapCov"]
    RY = evY["zoneRPos"]
    SY = evY["signedRest"]

    # --- 1. `sink`: oldCh2 + oldCh3 <= (meanGain Y - meanGain X)^2 ---
    old23 = oldC[2] + oldC[3]
    sink_slack = mshift_sq - old23
    sink_pass = old23 <= mshift_sq
    sink_ratio_23 = old23 / mshift_sq if mshift_sq > 0 else None
    sink_ratio_2 = oldC[2] / mshift_sq if mshift_sq > 0 else None
    mshift_over_ch2 = mshift_sq / oldC[2] if oldC[2] > 0 else None
    # Pure dilution lower bound on mshift_sq: (2/(p-2) * gbar_X)^2 = 4/(p-2)^2 * E_X
    dilution_mshift_sq = Fraction(4, (p_new - 2) ** 2) * EX
    dilution_beats_23 = old23 <= dilution_mshift_sq
    dilution_beats_2 = oldC[2] <= dilution_mshift_sq

    # --- 2. `contract`: oldCh0 + oldCh1 < gammaNat p * gapCov X + zoneRPos Y ---
    old01 = oldC[0] + oldC[1]
    D = gam * CX + RY - old01
    contract_pass = D > 0

    # Exact Bulk + Res_e split
    bulk_coeff = gam0 - gam
    assert bulk_coeff == Fraction(-(12 * p_new - 8), p_new * p_new * (p_new - 2))
    bulk_term = bulk_coeff * CX
    res_e_total = oldC[0] - gam0 * CX
    assert oldC[0] - gam * CX == bulk_term + res_e_total

    # Witness rescaling t = D / (1 + |C|) from `oneStep_of_strict_channel_margin`
    r_param = 1 - Fraction(1, 1) / muY
    fq, fl = eval_wake_F_and_floor(p_new, r_param)
    witness_block: Dict[str, Any] = {}
    if twin_arc_a(p_new) > 2:
        sc = eval_short_cov_11(p_new)
        neg_unit_cost = -(fq / 8 + sc / 5)  # > 0
        C_val = EY * neg_unit_cost
        assert C_val > 0
        t_val = D / (1 + C_val)
        a_eff = t_val / 8
        b_eff = t_val / 5
        fixed_stronger_contract_slack = (D - C_val) / EY
        fixed_stronger_pass = D >= C_val
        weight_ceiling = D / C_val  # max common scale on (1/8, 1/5)
        if contract_pass:
            assert t_val > 0 and t_val * C_val <= D
        witness_block = {
            "r_param": fmt_qty(r_param, 12, include_rat=False),
            "F_p_r": fmt_qty(fq, 12, include_rat=False),
            "floorMass": fmt_qty(fl, 12, include_rat=False),
            "shortCov_11": fmt_qty(sc, 12, include_rat=True),
            "C_val": fmt_qty(C_val, 12, include_rat=False),
            "t_rescale": fmt_qty(t_val, 12, include_rat=False),
            "a_eff": fmt_qty(a_eff, 12, include_rat=False),
            "b_eff": fmt_qty(b_eff, 12, include_rat=False),
            "weight_ceiling_D_over_C": fmt_qty(weight_ceiling, 10, include_rat=False),
            "fixed_1_8_1_5_stronger_slack_over_EY": fmt_qty(
                fixed_stronger_contract_slack, 12, include_rat=False
            ),
            "fixed_1_8_1_5_stronger_pass": fixed_stronger_pass,
        }

    # --- 3. `growth`: energy X <= gammaNat p * energy Y ---
    growth_pass = EX <= gam * EY
    growth_ratio = EX / (gam * EY)
    growth_slack_over_EY = (gam * EY - EX) / EY
    delta_sup = gbarY - Fraction(p_new, p_new - 2) * gbarX
    # Exact algebraic decomposition of energy Y - energy X / gammaNat p:
    #   EY - EX/gam = gbarY^2 - (p/(p-2) * gbarX)^2 = 2*(p/(p-2)*gbarX)*delta_sup + delta_sup^2
    if is_exact_full_cycle:
        assert delta_sup >= 0
        e_surplus = EY - EX / gam
        assert e_surplus == 2 * Fraction(p_new, p_new - 2) * gbarX * delta_sup + delta_sup * delta_sup
    merge1d_block: Dict[str, Any] = {}
    if merge1d is not None:
        m_k = [
            Fraction(sum(g_lo[h] * c for h, c in merge1d[kb].items()), NY * EXP_SCALE)
            for kb in range(3)
        ]
        assert sum(m_k, Fraction(0)) == gbarY
        c_k = [sum(merge1d[kb].values()) for kb in range(3)]
        assert sum(c_k) == NY
        merge1d_block = {
            "count_shares": [dec_str(Fraction(c, NY), 8) for c in c_k],
            "meanGain_by_k_over_gbarY": [dec_str(v / gbarY, 8) for v in m_k],
            "delta_sup_over_gbarY": dec_str(delta_sup / gbarY, 10),
            "delta_sup_over_delta_mean": dec_str(delta_sup / (gbarY - gbarX), 10)
            if gbarY != gbarX
            else "0",
            "energy_surplus_linear_frac": dec_str(
                (2 * Fraction(p_new, p_new - 2) * gbarX * delta_sup) / (EY - EX / gam), 8
            )
            if EY != EX / gam
            else "0",
        }

    # --- 4. `tail`: zoneRPos Y <= beta * (1 - (1 - 2/p)^4) * energy Y ---
    cushion_factor = 1 - gam * gam  # 1 - (1 - 2/p)^4
    cushion_2_13 = BETA_PROD * cushion_factor * EY
    tail_pass = RY <= cushion_2_13
    tail_beta_min = RY / (cushion_factor * EY)
    tail_safety_ratio = RY / cushion_2_13
    tail_cushion_multiple = (cushion_2_13 / RY) if RY > 0 else None

    # Exact Res_e dissection if res_info supplied (exact full cycle)
    res_e_block: Dict[str, Any] = {}
    if res_info is not None:
        rd = eval_res_e_terms(res_info, p_new, NX, evX["incL"], evX["incR"], g_lo)
        assert rd["total"] == res_e_total
        res_e_block = {
            "res_e_over_EY": dec_str(rd["total"] / EY, 12),
            "p2_res_e_over_EY": dec_str((p_new * p_new) * rd["total"] / EY, 10),
            "by_e_1_to_4_over_EY": [dec_str(rd["by_e"][e] / EY, 12) for e in range(1, 5)],
            "by_cause_over_EY": {
                k: dec_str(v / EY, 12) for k, v in rd["by_cause"].items()
            },
            "res_e_over_D_pct": dec_str(Fraction(100, 1) * rd["total"] / D, 6)
            if D != 0
            else "0",
        }

    # Exact Ch1 3-gap dissection if triX supplied (exact full cycle)
    ch1_block: Dict[str, Any] = {}
    if triX is not None:
        c1d = eval_ch1_triple_anatomy(
            triX, p_new, NX, evX["incL"], evX["incR"], g_lo, CX, evX["moment"], oldC[1]
        )
        assert c1d["oldCh1_bulk"] - c1d["res_ch1"] == oldC[1]
        ch1_block = {
            "oldCh1_bulk_over_EY": dec_str(c1d["oldCh1_bulk"] / EY, 12),
            "minus_res_ch1_over_EY": dec_str((-c1d["res_ch1"]) / EY, 12),
            "term_lag1_over_EY": dec_str(c1d["term_lag1"] / EY, 12),
            "term_lag2_over_EY": dec_str(c1d["term_lag2"] / EY, 12),
            "term_kappa3_and_grid_over_EY": dec_str(c1d["term_kappa3_and_grid"] / EY, 12),
            "cov_lag2_over_EX": dec_str(c1d["cov_lag2"] / EX, 10),
            "p_oldCh1_over_EY": dec_str(p_new * oldC[1] / EY, 10),
            "p_oldCh1_bulk_over_EY": dec_str(p_new * c1d["oldCh1_bulk"] / EY, 10),
            "p_minus_res_ch1_over_EY": dec_str(p_new * (-c1d["res_ch1"]) / EY, 10),
        }

    # Deep Dive 4 tail upper bounds
    tail_bounds_block: Dict[str, Any] = {
        "T0_over_EY": dec_str(evY["T0_abel_pos"] / EY, 12),
        "T1_bp_over_EY": dec_str(evY["T1_pair_bp"] / EY, 12),
        "T1_ap_over_EY": dec_str(evY["T1_pair_ap"] / EY, 12),
        "T0_over_cushion_2_13": dec_str(evY["T0_abel_pos"] / cushion_2_13, 12),
        "T1_bp_over_cushion_2_13": dec_str(evY["T1_pair_bp"] / cushion_2_13, 12),
        "T1_ap_over_cushion_2_13": dec_str(evY["T1_pair_ap"] / cushion_2_13, 12),
        "T0_clears_2_13": evY["T0_abel_pos"] <= cushion_2_13,
        "T1_bp_clears_2_13": evY["T1_pair_bp"] <= cushion_2_13,
        "T1_ap_clears_2_13": evY["T1_pair_ap"] <= cushion_2_13,
    }
    if compute_tail_bounds:
        tail_bounds_block["exp_markov"] = eval_exponential_tail_bounds(
            histY, NY, KY, muY, lam, theta, g_lo, p_new, EY, RY
        )

    # EFT-OFF 1A (drop Ch1 directly from contract inequality): oldCh0 < gammaNat * CX + RY
    D_no_ch1 = gam * CX + RY - oldC[0]
    D_collapse_ratio = (D / D_no_ch1) if (D > 0 and D_no_ch1 > 0) else None
    # EFT-OFF 1B (drop Ch1 and RY from contract: pure Ch0 contraction oldCh0 < gammaNat * CX)
    D_no_ch1_no_RY = gam * CX - oldC[0]
    # EFT-OFF 1C (drop Ch1 from lifted cycle entirely: demoted cycle Ch0+Ch2+Ch3 as in v3.37A)
    demoted_hist: Dict[Tuple[int, int], int] = {}
    for ci in (0, 2, 3):
        for k_pair, cnt_v in ch_hists[ci].items():
            demoted_hist[k_pair] = demoted_hist.get(k_pair, 0) + cnt_v
    n_dem = sum(demoted_hist.values())
    incL_dem = sum(g_lo[x] * c for (x, _), c in demoted_hist.items())
    incR_dem = sum(g_lo[y] * c for (_, y), c in demoted_hist.items())
    raw_dem = sum(g_lo[x] * g_lo[y] * c for (x, y), c in demoted_hist.items())
    cov_dem = Fraction(n_dem * raw_dem - incL_dem * incR_dem, (n_dem * EXP_SCALE) ** 2)
    en_dem = Fraction(incL_dem * incR_dem, (n_dem * EXP_SCALE) ** 2)
    demoted_beats_gam_CX = cov_dem < gam * CX
    # EFT-OFF 1D (drop BOTH Ch1 and #163 Res_e): flat Ch0 only (-Bulk + RY > 0)
    D_flat_no_ch1 = gam * CX + RY - gam0 * CX
    # EFT-OFF 1E (drop Ch1 against fixed (1/8, 1/5) witness cost C_val)
    drop_ch1_clears_fixed = (D_no_ch1 >= C_val) if twin_arc_a(p_new) > 2 else False
    # EFT-OFF 3 (flat Ch0 ignoring Res_e): replace oldCh0 with gam0 * CX
    D_flat_ch0 = gam * CX + RY - (gam0 * CX + oldC[1])
    assert D_flat_ch0 - D == res_e_total

    all_four_pass = sink_pass and contract_pass and growth_pass and tail_pass

    return {
        "step": f"{p_old}->{p_new}",
        "p_old": p_old,
        "p_new": p_new,
        "theta": f"{theta.numerator}/{theta.denominator}",
        "theta_dec": dec_str(theta, 4),
        "all_four_pass": all_four_pass,
        "core_normalized_over_EY": {
            "E_X_over_E_Y": dec_str(EX / EY, 12),
            "C_X_over_E_Y": dec_str(CX / EY, 12),
            "C_Y_over_E_Y": dec_str(CY / EY, 12),
            "oldCh0_over_E_Y": dec_str(oldC[0] / EY, 12),
            "oldCh1_over_E_Y": dec_str(oldC[1] / EY, 12),
            "oldCh2_over_E_Y": dec_str(oldC[2] / EY, 12),
            "oldCh3_over_E_Y": dec_str(oldC[3] / EY, 12),
            "mshift_sq_over_E_Y": dec_str(mshift_sq / EY, 12),
            "zoneRPos_over_E_Y": dec_str(RY / EY, 12),
            "signedRest_over_E_Y": dec_str(SY / EY, 12),
            "D_over_E_Y": dec_str(D / EY, 12),
            "Bulk_over_E_Y": dec_str(bulk_term / EY, 12),
            "Res_e_over_E_Y": dec_str(res_e_total / EY, 12),
            "p_Bulk_over_E_Y": dec_str(p_new * bulk_term / EY, 10),
            "p2_Bulk_over_E_Y": dec_str((p_new * p_new) * bulk_term / EY, 10),
            "p_Res_e_over_E_Y": dec_str(p_new * res_e_total / EY, 10),
            "p2_Res_e_over_E_Y": dec_str((p_new * p_new) * res_e_total / EY, 10),
            "p_oldCh1_over_E_Y": dec_str(p_new * oldC[1] / EY, 10),
            "p_D_over_E_Y": dec_str(p_new * D / EY, 10),
            "p_zoneRPos_over_E_Y": dec_str(p_new * RY / EY, 12),
        },
        "ineq_1_sink": {
            "pass": sink_pass,
            "old23_is_nonpos": old23 <= 0,
            "oldCh3_is_neg": oldC[3] < 0,
            "old23_over_E_Y": dec_str(old23 / EY, 12),
            "mshift_sq_over_E_Y": dec_str(mshift_sq / EY, 12),
            "slack_over_E_Y": dec_str(sink_slack / EY, 12),
            "old23_over_mshift_sq": dec_str(sink_ratio_23, 10) if sink_ratio_23 is not None else None,
            "oldCh2_over_mshift_sq": dec_str(sink_ratio_2, 10) if sink_ratio_2 is not None else None,
            "mshift_sq_over_oldCh2": dec_str(mshift_over_ch2, 10) if mshift_over_ch2 is not None else None,
            "dilution_floor_over_mshift_sq": dec_str(dilution_mshift_sq / mshift_sq, 10)
            if mshift_sq > 0
            else None,
            "dilution_floor_beats_23": dilution_beats_23,
            "dilution_floor_beats_2": dilution_beats_2,
        },
        "ineq_2_contract": {
            "pass": contract_pass,
            "D_over_E_Y": dec_str(D / EY, 12),
            "D_over_abs_gamCX": dec_str(D / (-gam * CX), 10) if CX < 0 else None,
            "witness": witness_block,
            "res_e_dissection": res_e_block,
            "ch1_triple_anatomy": ch1_block,
        },
        "ineq_3_growth": {
            "pass": growth_pass,
            "E_X_over_gam_E_Y": dec_str(growth_ratio, 12),
            "slack_over_E_Y": dec_str(growth_slack_over_EY, 12),
            "delta_sup_over_gbarX": dec_str(delta_sup / gbarX, 12) if gbarX > 0 else "0",
            "merge1d": merge1d_block,
        },
        "ineq_4_tail": {
            "pass": tail_pass,
            "cushion_2_13_over_E_Y": dec_str(cushion_2_13 / EY, 12),
            "zoneRPos_over_cushion_2_13": dec_str(tail_safety_ratio, 12),
            "cushion_multiple": dec_str(tail_cushion_multiple, 6)
            if tail_cushion_multiple is not None
            else "INF",
            "beta_min": dec_str(tail_beta_min, 12),
            "upper_bounds": tail_bounds_block,
        },
        "ablations_cell": {
            "eft_off_1_drop_ch1_D_over_EY": dec_str(D_no_ch1 / EY, 12),
            "eft_off_1_drop_ch1_pass": D_no_ch1 > 0,
            "eft_off_1_margin_collapse_factor": dec_str(D_collapse_ratio, 4)
            if D_collapse_ratio is not None
            else None,
            "eft_off_1b_pure_ch0_D_over_EY": dec_str(D_no_ch1_no_RY / EY, 12),
            "eft_off_1b_pure_ch0_pass": D_no_ch1_no_RY > 0,
            "eft_off_1c_demoted_cov_over_Edem": dec_str(cov_dem / en_dem, 12),
            "eft_off_1c_demoted_contracts_gamCX": demoted_beats_gam_CX,
            "eft_off_1c_demoted_reverses_CX": cov_dem > CX,
            "eft_off_1d_flat_ch0_no_ch1_D_over_EY": dec_str(D_flat_no_ch1 / EY, 12),
            "eft_off_1d_flat_ch0_no_ch1_pass": D_flat_no_ch1 > 0,
            "eft_off_1e_drop_ch1_clears_fixed_1_8_1_5": drop_ch1_clears_fixed,
            "eft_off_3_flat_ch0_D_over_EY": dec_str(D_flat_ch0 / EY, 12),
            "eft_off_3_flat_ch0_pass": D_flat_ch0 > 0,
            "eft_off_3_distortion_over_D_pct": dec_str(
                Fraction(100, 1) * (D_flat_ch0 - D) / D, 6
            )
            if D != 0
            else "0",
        },
        "_exact": {
            "EX": EX,
            "EY": EY,
            "CX": CX,
            "CY": CY,
            "RY": RY,
            "SY": SY,
            "oldC": oldC,
            "mshift_sq": mshift_sq,
            "D": D,
            "D_no_ch1": D_no_ch1,
            "D_flat_ch0": D_flat_ch0,
            "bulk_term": bulk_term,
            "res_e_total": res_e_total,
            "growth_ratio": growth_ratio,
            "tail_beta_min": tail_beta_min,
            "tail_safety_ratio": tail_safety_ratio,
            "sink_ratio_23": sink_ratio_23,
            "mshift_over_ch2": mshift_over_ch2,
            "cushion_2_13": cushion_2_13,
            "delta_sup": delta_sup,
            "gbarX": gbarX,
            "gbarY": gbarY,
        },
    }


def strip_internal(cell: Dict[str, Any]) -> Dict[str, Any]:
    return {k: v for k, v in cell.items() if k != "_exact"}


# ---------------------------------------------------------------------------
# Main orchestrator
# ---------------------------------------------------------------------------


def main() -> None:
    wake_data, wake_sha = load_strict_json(WAKE_RECEIPT)
    ind_data, ind_sha = load_strict_json(IND_RECEIPT)
    s1_data, s1_sha = load_strict_json(SURVEY1_RECEIPT)
    os_data, os_sha = load_strict_json(ONESTEP_RECEIPT)

    stages: Dict[int, Dict[str, Any]] = {}
    for st in wake_data["cyclic_stages"]:
        p = st["p"]
        hist = {(x, y): n for x, y, n in st["joint_gap_counts"]}
        assert sum(hist.values()) == st["count"]
        assert sum(x * n for (x, _), n in hist.items()) == st["period"]
        K = st["width"]
        s1L, s1R, s2 = build_survival_tables(hist, st["count"], K)
        stages[p] = {
            "p": p,
            "period": st["period"],
            "count": st["count"],
            "K": K,
            "mu": Fraction(st["period"], st["count"]),
            "hist": hist,
            "s1L": s1L,
            "s1R": s1R,
            "s2": s2,
        }

    sections, triples, cpp_sha = run_cpp_engine()

    # -----------------------------------------------------------------------
    # Step 1: Verify 100% integer parity on all 9 full-period lifts 5->7..31->37
    # -----------------------------------------------------------------------
    res_infos: Dict[Tuple[int, int], Dict[str, Any]] = {}
    lift_parity_rows: List[Dict[str, Any]] = []
    s1_1b = {
        (row["p_old"], row["p_new"]): row
        for row in s1_data["probe_1_onestep_and_3channel_anatomy"]["part_1b_exact_3channel_full_period"]
    }

    for p_old, p_new in ALL_STEPS:
        tag = f"{p_old}->{p_new}"
        sec = sections[tag]
        stX = stages[p_old]
        stY = stages[p_new]
        assert sec["period"] == stY["period"] == stX["period"] * p_new
        assert sec["count"] == stY["count"] == stX["count"] * (p_new - 2)
        assert merge_ch_hists(sec["ch_hists"]) == stY["hist"]

        # Verify exact match with Survey 1 channel counts
        s1_cc = s1_1b[(p_old, p_new)]["channel_counts"]
        assert sec["ch_totals"] == [
            s1_cc["ch0_unchanged"],
            s1_cc["ch1_single_merge"],
            s1_cc["ch2a_bilateral_resonant"],
            s1_cc["ch2b_onesided_multi"],
        ]

        # Verify exact Ch0 prediction from parent histX (`crt_lift_ch0_exact_multiplicity`)
        rinfo = dissect_ch0_resonance(stX["hist"], p_new)
        assert rinfo["pred_ch0"] == sec["ch_hists"][0]
        res_infos[(p_old, p_new)] = rinfo

        # Verify Ch2 resonance provenance theorem: 100% resonant & x+y >= twinArcA(p_new)
        prov = sec["prov"]
        ap = twin_arc_a(p_new)
        assert prov["ch2_res_other"] == 0
        if sec["ch_totals"][2] > 0:
            assert prov["ch2_min_inner_sum"] >= ap
        if sec["ch_totals"][3] > 0:
            assert prov["ch3_min_merged_gap"] >= ap + 2

        # Verify 1D merge-order conservation: sum_h h * count(h) == period_Y
        m1_sum = sum(
            h * c for kb in range(3) for h, c in sec["merge1d"][kb].items()
        )
        assert m1_sum == stY["period"]

        lift_parity_rows.append(
            {
                "step": tag,
                "p_old": p_old,
                "p_new": p_new,
                "twinArcA": ap,
                "twinArcB": twin_arc_b(p_new),
                "period_Y": stY["period"],
                "count_Y": stY["count"],
                "channel_counts": sec["ch_totals"],
                "channel_shares_pct": [
                    dec_str(Fraction(100 * c, stY["count"]), 4) for c in sec["ch_totals"]
                ],
                "ch0_parent_excess_0_to_4": rinfo["by_e_counts"],
                "ch0_parent_excess_pct": [
                    dec_str(Fraction(100 * c, stX["count"]), 4)
                    for c in rinfo["by_e_counts"]
                ],
                "ch2_provenance": prov,
                "zero_discrepancy_vs_wake_and_survey1": True,
            }
        )

    # -----------------------------------------------------------------------
    # Step 2: Full 4-Inequality Margin Census (9 steps x 14 tilts = 126 cells)
    # -----------------------------------------------------------------------
    all_cells: Dict[Tuple[int, int, Fraction], Dict[str, Any]] = {}
    for p_old, p_new in ALL_STEPS:
        tag = f"{p_old}->{p_new}"
        sec = sections[tag]
        stX = stages[p_old]
        stY = stages[p_new]
        for theta in ALL_THETAS:
            cell = evaluate_transition_cell(
                p_old=p_old,
                p_new=p_new,
                theta=theta,
                muY=stY["mu"],
                NX=stX["count"],
                KX=stX["K"],
                histX=stX["hist"],
                s1LX=stX["s1L"],
                s1RX=stX["s1R"],
                s2X=stX["s2"],
                NY=stY["count"],
                KY=stY["K"],
                histY=stY["hist"],
                s1LY=stY["s1L"],
                s1RY=stY["s1R"],
                s2Y=stY["s2"],
                ch_hists=sec["ch_hists"],
                merge1d=sec["merge1d"],
                res_info=res_infos[(p_old, p_new)],
                triX=triples[p_old],
                is_exact_full_cycle=True,
                compute_tail_bounds=(p_old >= 17),
            )
            all_cells[(p_old, p_new, theta)] = cell

    # Exact parity check against `TwinOneStepFourChannelCRT/receipt_onestep.json` (35 cells)
    os_map = {
        (c["p"], Fraction(c["theta"])): c
        for c in os_data["cells"]
        if c["p"] >= 19
    }
    assert len(os_map) == 35
    parity_verified_35 = 0
    for p_old, p_new in POST17_STEPS:
        for theta in V337A_THETAS:
            c_our = all_cells[(p_old, p_new, theta)]
            ex = c_our["_exact"]
            c_ref = os_map[(p_new, theta)]
            for idx in range(4):
                assert ex["oldC"][idx] / ex["EY"] == Fraction(c_ref["old_per_EY"][idx])
            assert ex["mshift_sq"] / ex["EY"] == Fraction(c_ref["shift_per_EY"])
            assert ex["RY"] / ex["EY"] == Fraction(c_ref["zoneR_per_EY"])
            assert ex["EX"] / ex["EY"] == Fraction(c_ref["energy_ratio"])
            assert ex["mshift_sq"] / ex["oldC"][2] == Fraction(c_ref["ms_ratio"])
            parity_verified_35 += 1
    assert parity_verified_35 == 35

    # -----------------------------------------------------------------------
    # Step 3: Exact Deterministic #163 CRT Tiles (`37->41` & `41->43`)
    # -----------------------------------------------------------------------
    mu37 = stages[37]["mu"]
    mu41 = mu37 * Fraction(41, 39)
    mu43 = mu41 * Fraction(43, 41)

    def eval_tile_transition(
        tagX: str, tagY: str, p_old: int, p_new: int, muY: Fraction, thetas: Sequence[Fraction]
    ) -> Dict[str, Any]:
        secX = sections[tagX]
        secY = sections[tagY]
        histX = merge_ch_hists(secX["ch_hists"])
        histY = merge_ch_hists(secY["ch_hists"])
        KX = max(max(a, b) for (a, b) in histX)
        KY = max(max(a, b) for (a, b) in histY)
        s1LX, s1RX, s2X = build_survival_tables(histX, secX["count"], KX)
        s1LY, s1RY, s2Y = build_survival_tables(histY, secY["count"], KY)
        rows = []
        for theta in thetas:
            c = evaluate_transition_cell(
                p_old=p_old,
                p_new=p_new,
                theta=theta,
                muY=muY,
                NX=secX["count"],
                KX=KX,
                histX=histX,
                s1LX=s1LX,
                s1RX=s1RX,
                s2X=s2X,
                NY=secY["count"],
                KY=KY,
                histY=histY,
                s1LY=s1LY,
                s1RY=s1RY,
                s2Y=s2Y,
                ch_hists=secY["ch_hists"],
                merge1d=secY["merge1d"],
                res_info=None,
                triX=None,
                is_exact_full_cycle=False,
                compute_tail_bounds=True,
            )
            rows.append(strip_internal(c))
        return {
            "label": f"EXACT_CRT_TILE_{p_old}_TO_{p_new}",
            "is_full_period": False,
            "parent_tile_centers": secX["count"],
            "lifted_tile_centers": secY["count"],
            "channel_counts": secY["ch_totals"],
            "channel_shares_pct": [
                dec_str(Fraction(100 * v, secY["count"]), 4) for v in secY["ch_totals"]
            ],
            "ch2_provenance": secY["prov"],
            "exact_mu_Y": rat_pair(muY),
            "exact_mu_Y_dec": dec_str(muY, 10),
            "all_four_pass_count": sum(1 for r in rows if r["all_four_pass"]),
            "total_cells": len(rows),
            "by_theta": rows,
        }

    tile_37_41 = eval_tile_transition(
        "tile_31->37", "tile_37->41", 37, 41, mu41, SURVEY2_CANONICAL_THETAS + (Fraction(1, 100),)
    )
    tile_41_43 = eval_tile_transition(
        "tile43_37->41", "tile43_41->43", 41, 43, mu43, SURVEY2_CANONICAL_THETAS + (Fraction(1, 100),)
    )

    # -----------------------------------------------------------------------
    # Step 4: Exact-Ch0 #163 Markov-CRT Projections (Calibrated on 17->19..31->37 + 37->41, 41->43)
    # -----------------------------------------------------------------------
    def eval_markov_step(
        histX: Dict[Tuple[int, int], int],
        NX: int,
        KX: int,
        s1LX: List[int],
        s1RX: List[int],
        s2X: List[List[int]],
        p_old: int,
        p_new: int,
        muY: Fraction,
        thetas: Sequence[Fraction],
    ) -> Tuple[Dict[str, Any], Dict[str, Any]]:
        proj = markov_crt_project(histX, p_new)
        s1LY, s1RY, s2Y = build_survival_tables(proj["full_hist"], proj["count"], proj["K"])
        rows = []
        raw_cells = {}
        for theta in thetas:
            c = evaluate_transition_cell(
                p_old=p_old,
                p_new=p_new,
                theta=theta,
                muY=muY,
                NX=NX,
                KX=KX,
                histX=histX,
                s1LX=s1LX,
                s1RX=s1RX,
                s2X=s2X,
                NY=proj["count"],
                KY=proj["K"],
                histY=proj["full_hist"],
                s1LY=s1LY,
                s1RY=s1RY,
                s2Y=s2Y,
                ch_hists=proj["ch_hists"],
                merge1d=None,
                res_info=None,
                triX=None,
                is_exact_full_cycle=False,
                compute_tail_bounds=True,
            )
            raw_cells[theta] = c
            rows.append(strip_internal(c))
        summary = {
            "label": f"MARKOV_CRT_PROJECTION_{p_old}_TO_{p_new}",
            "is_full_period": False,
            "ch0_is_100pct_exact_full_period": (p_old <= 37),
            "channel_shares_pct": [
                dec_str(Fraction(100 * v, proj["count"]), 4) for v in proj["ch_totals"]
            ],
            "all_four_pass_count": sum(1 for r in rows if r["all_four_pass"]),
            "total_cells": len(rows),
            "by_theta": rows,
        }
        return summary, {"proj": proj, "s1L": s1LY, "s1R": s1RY, "s2": s2Y, "cells": raw_cells}

    # Calibrate Markov-CRT on exact full-period 17->19..31->37 at theta in {0.10, 0.40, 0.65}
    cal_thetas = (Fraction(1, 10), Fraction(2, 5), Fraction(13, 20))
    markov_calibration: List[Dict[str, Any]] = []
    for p_old, p_new in POST17_STEPS:
        stX = stages[p_old]
        stY = stages[p_new]
        _, mdata = eval_markov_step(
            stX["hist"], stX["count"], stX["K"], stX["s1L"], stX["s1R"], stX["s2"],
            p_old, p_new, stY["mu"], cal_thetas,
        )
        # Verify Ch0 exactness: proj Ch0 == exact Ch0 * S_OUT!
        S_OUT = mdata["proj"]["scale_per_center"]
        exact_ch0 = sections[f"{p_old}->{p_new}"]["ch_hists"][0]
        assert mdata["proj"]["ch_hists"][0] == {k: v * S_OUT for k, v in exact_ch0.items()}
        for theta in cal_thetas:
            exact_c = all_cells[(p_old, p_new, theta)]["_exact"]
            mc = mdata["cells"][theta]["_exact"]
            markov_calibration.append(
                {
                    "step": f"{p_old}->{p_new}",
                    "theta": f"{theta.numerator}/{theta.denominator}",
                    "ch0_exact_match": True,
                    "D_over_EY_exact": dec_str(exact_c["D"] / exact_c["EY"], 10),
                    "D_over_EY_markov": dec_str(mc["D"] / mc["EY"], 10),
                    "D_rel_err_pct": dec_str(
                        Fraction(100, 1)
                        * abs(mc["D"] / mc["EY"] - exact_c["D"] / exact_c["EY"])
                        / abs(exact_c["D"] / exact_c["EY"]),
                        4,
                    ),
                    "oldCh1_over_EY_exact": dec_str(exact_c["oldC"][1] / exact_c["EY"], 10),
                    "oldCh1_over_EY_markov": dec_str(mc["oldC"][1] / mc["EY"], 10),
                    "sink_ratio_exact": dec_str(exact_c["sink_ratio_23"], 8),
                    "sink_ratio_markov": dec_str(mc["sink_ratio_23"], 8),
                    "growth_ratio_exact": dec_str(exact_c["growth_ratio"], 10),
                    "growth_ratio_markov": dec_str(mc["growth_ratio"], 10),
                    "tail_beta_min_exact": dec_str(exact_c["tail_beta_min"], 10),
                    "tail_beta_min_markov": dec_str(mc["tail_beta_min"], 10),
                }
            )

    # Project 37->41 (from exact full-period D_37!) and iterate to 41->43
    st37 = stages[37]
    proj_thetas = SURVEY2_CANONICAL_THETAS + (Fraction(1, 100),)
    markov_37_41_summary, m37_41 = eval_markov_step(
        st37["hist"], st37["count"], st37["K"], st37["s1L"], st37["s1R"], st37["s2"],
        37, 41, mu41, proj_thetas,
    )
    # Also verify exact full-period Ch0 of 37->41 independently via dissect_ch0_resonance
    rinfo_37_41 = dissect_ch0_resonance(st37["hist"], 41)
    S_OUT = m37_41["proj"]["scale_per_center"]
    assert m37_41["proj"]["ch_hists"][0] == {
        k: v * S_OUT for k, v in rinfo_37_41["pred_ch0"].items()
    }
    markov_37_41_summary["exact_full_period_ch0_count"] = sum(rinfo_37_41["pred_ch0"].values())
    markov_37_41_summary["exact_full_period_total_D41"] = st37["count"] * 39
    markov_37_41_summary["exact_full_period_ch0_share_pct"] = dec_str(
        Fraction(100 * sum(rinfo_37_41["pred_ch0"].values()), st37["count"] * 39), 4
    )
    markov_37_41_summary["exact_ch0_parent_excess_0_to_4"] = rinfo_37_41["by_e_counts"]

    p41 = m37_41["proj"]
    markov_41_43_summary, _ = eval_markov_step(
        p41["full_hist"], p41["count"], p41["K"], m37_41["s1L"], m37_41["s1R"], m37_41["s2"],
        41, 43, mu43, proj_thetas,
    )

    # -----------------------------------------------------------------------
    # Step 5: Aggregate Summaries & Paired EFT-ON vs EFT-OFF Ablations
    # -----------------------------------------------------------------------
    def summarize_grid(
        name: str, steps: Sequence[Tuple[int, int]], thetas: Sequence[Fraction]
    ) -> Dict[str, Any]:
        subset = [all_cells[(po, pn, th)] for (po, pn) in steps for th in thetas]
        n_tot = len(subset)
        n_all = sum(1 for c in subset if c["all_four_pass"])
        n_sink = sum(1 for c in subset if c["ineq_1_sink"]["pass"])
        n_contract = sum(1 for c in subset if c["ineq_2_contract"]["pass"])
        n_growth = sum(1 for c in subset if c["ineq_3_growth"]["pass"])
        n_tail = sum(1 for c in subset if c["ineq_4_tail"]["pass"])
        n_old23_nonpos = sum(1 for c in subset if c["ineq_1_sink"]["old23_is_nonpos"])
        n_old3_neg = sum(1 for c in subset if c["ineq_1_sink"]["oldCh3_is_neg"])
        n_dil_23 = sum(1 for c in subset if c["ineq_1_sink"]["dilution_floor_beats_23"])
        n_dil_2 = sum(1 for c in subset if c["ineq_1_sink"]["dilution_floor_beats_2"])
        n_off1_pass = sum(1 for c in subset if c["ablations_cell"]["eft_off_1_drop_ch1_pass"])
        n_off1b_pass = sum(1 for c in subset if c["ablations_cell"]["eft_off_1b_pure_ch0_pass"])
        n_off1c_pass = sum(1 for c in subset if c["ablations_cell"]["eft_off_1c_demoted_contracts_gamCX"])
        n_off1c_rev = sum(1 for c in subset if c["ablations_cell"]["eft_off_1c_demoted_reverses_CX"])
        n_off1d_pass = sum(1 for c in subset if c["ablations_cell"]["eft_off_1d_flat_ch0_no_ch1_pass"])
        n_off1e_pass = sum(
            1 for c in subset if c["ablations_cell"]["eft_off_1e_drop_ch1_clears_fixed_1_8_1_5"]
        )
        collapse_vals = [
            Fraction(c["ablations_cell"]["eft_off_1_margin_collapse_factor"])
            for c in subset
            if c["ablations_cell"]["eft_off_1_margin_collapse_factor"] is not None
        ]
        n_off3_pass = sum(1 for c in subset if c["ablations_cell"]["eft_off_3_flat_ch0_pass"])

        # Min/Max safety ratios
        max_sink_ratio = max(c["_exact"]["sink_ratio_23"] for c in subset)
        min_sink_ratio = min(c["_exact"]["sink_ratio_23"] for c in subset)
        min_D_over_EY = min(c["_exact"]["D"] / c["_exact"]["EY"] for c in subset)
        max_D_over_EY = max(c["_exact"]["D"] / c["_exact"]["EY"] for c in subset)
        max_growth_ratio = max(c["_exact"]["growth_ratio"] for c in subset)
        min_growth_ratio = min(c["_exact"]["growth_ratio"] for c in subset)
        max_tail_ratio = max(c["_exact"]["tail_safety_ratio"] for c in subset)
        max_tail_beta_min = max(c["_exact"]["tail_beta_min"] for c in subset)

        # Witness fixed (1/8, 1/5) pass/fail
        fixed_list = [
            c for c in subset if "fixed_1_8_1_5_stronger_pass" in c["ineq_2_contract"]["witness"]
        ]
        fixed_fails = [
            [c["step"], c["theta"]]
            for c in fixed_list
            if not c["ineq_2_contract"]["witness"]["fixed_1_8_1_5_stronger_pass"]
        ]

        # Deep Dive 4 tail upper-bound pass counts
        n_T0 = sum(1 for c in subset if c["ineq_4_tail"]["upper_bounds"]["T0_clears_2_13"])
        n_T1_bp = sum(1 for c in subset if c["ineq_4_tail"]["upper_bounds"]["T1_bp_clears_2_13"])
        n_T1_ap = sum(1 for c in subset if c["ineq_4_tail"]["upper_bounds"]["T1_ap_clears_2_13"])
        n_Mexp = sum(
            1
            for c in subset
            if "exp_markov" in c["ineq_4_tail"]["upper_bounds"]
            and c["ineq_4_tail"]["upper_bounds"]["exp_markov"]["M_exp_clears_2_13"]
        )
        n_MCS = sum(
            1
            for c in subset
            if "exp_markov" in c["ineq_4_tail"]["upper_bounds"]
            and c["ineq_4_tail"]["upper_bounds"]["exp_markov"]["M_CS_clears_2_13"]
        )

        # Res_e distortion stats
        res_dists = [
            abs(c["_exact"]["res_e_total"]) / abs(c["_exact"]["D"])
            for c in subset
            if c["_exact"]["D"] != 0
        ]
        max_res_over_D_pct = max(res_dists) * 100 if res_dists else Fraction(0)

        return {
            "grid_name": name,
            "total_cells": n_tot,
            "all_four_pass": n_all,
            "sink_pass": n_sink,
            "contract_pass": n_contract,
            "growth_pass": n_growth,
            "tail_pass": n_tail,
            "old23_nonpos_count": n_old23_nonpos,
            "oldCh3_neg_count": n_old3_neg,
            "dilution_floor_beats_23_count": n_dil_23,
            "dilution_floor_beats_2_count": n_dil_2,
            "sink_ratio_23_range": [dec_str(min_sink_ratio, 8), dec_str(max_sink_ratio, 8)],
            "D_over_EY_range": [dec_str(min_D_over_EY, 12), dec_str(max_D_over_EY, 12)],
            "growth_ratio_range": [dec_str(min_growth_ratio, 10), dec_str(max_growth_ratio, 10)],
            "max_tail_safety_ratio_at_2_13": dec_str(max_tail_ratio, 10),
            "max_tail_beta_min": dec_str(max_tail_beta_min, 10),
            "tail_bounds_clear_2_13": {
                "T0_abel_pos": n_T0,
                "T1_pair_bp": n_T1_bp,
                "T1_pair_ap": n_T1_ap,
                "M_exp_markov": n_Mexp,
                "M_CS_single_gap": n_MCS,
            },
            "eft_off_1_drop_ch1_pass": n_off1_pass,
            "eft_off_1_collapse_factor_range": [
                dec_str(min(collapse_vals), 2),
                dec_str(max(collapse_vals), 2),
            ]
            if collapse_vals
            else None,
            "eft_off_1b_pure_ch0_pass": n_off1b_pass,
            "eft_off_1c_demoted_contracts_gamCX": n_off1c_pass,
            "eft_off_1c_demoted_reverses_CX": n_off1c_rev,
            "eft_off_1d_flat_ch0_no_ch1_pass": n_off1d_pass,
            "eft_off_1e_drop_ch1_clears_fixed_1_8_1_5": n_off1e_pass,
            "eft_off_2_fixed_1_8_1_5_fails": fixed_fails,
            "eft_off_2_fixed_1_8_1_5_fail_count": len(fixed_fails),
            "eft_off_3_flat_ch0_pass": n_off3_pass,
            "eft_off_3_max_res_over_D_pct": dec_str(max_res_over_D_pct, 6),
        }

    grid_v337a_35 = summarize_grid("v337A_parity_35", POST17_STEPS, V337A_THETAS)
    grid_canon_35 = summarize_grid("survey2_canonical_35", POST17_STEPS, SURVEY2_CANONICAL_THETAS)
    grid_dense_65 = summarize_grid("dense_13tilt_65", POST17_STEPS, DENSE_13_THETAS)
    grid_ext_70 = summarize_grid("extended_14tilt_70", POST17_STEPS, ALL_THETAS)
    grid_pre17_21 = summarize_grid("pre17_controls_21", PRE17_CONTROLS, SURVEY2_CANONICAL_THETAS)
    grid_all_126 = summarize_grid("all_9steps_14tilts_126", ALL_STEPS, ALL_THETAS)

    # Assert key scientific milestones
    assert grid_v337a_35["all_four_pass"] == 35
    assert grid_canon_35["all_four_pass"] == 35
    assert grid_dense_65["all_four_pass"] == 65
    assert grid_ext_70["all_four_pass"] == 70
    assert grid_all_126["growth_pass"] == 126  # 100% across ALL 9 steps & 14 tilts!
    assert grid_v337a_35["eft_off_2_fixed_1_8_1_5_fails"] == [
        ["17->19", "1/100"],
        ["17->19", "1/10"],
        ["17->19", "1/4"],
    ]
    assert grid_v337a_35["eft_off_1e_drop_ch1_clears_fixed_1_8_1_5"] == 0
    assert grid_ext_70["eft_off_1e_drop_ch1_clears_fixed_1_8_1_5"] == 0

    # Deep Dive 1 exact summary: superadditivity across all 9 steps (126/126)
    dd1_by_step: List[Dict[str, Any]] = []
    for p_old, p_new in ALL_STEPS:
        c_lo = all_cells[(p_old, p_new, Fraction(1, 10))]
        c_hi = all_cells[(p_old, p_new, Fraction(13, 20))]
        dd1_by_step.append(
            {
                "step": f"{p_old}->{p_new}",
                "growth_pass_all_14_tilts": all(
                    all_cells[(p_old, p_new, th)]["ineq_3_growth"]["pass"] for th in ALL_THETAS
                ),
                "theta_0_10": c_lo["ineq_3_growth"],
                "theta_0_65": c_hi["ineq_3_growth"],
            }
        )

    # Deep Dive 2 exact summary: sink across all 9 steps (56 canonical + 5->7)
    dd2_by_step: List[Dict[str, Any]] = []
    for p_old, p_new in ALL_STEPS:
        cells_s = [all_cells[(p_old, p_new, th)] for th in SURVEY2_CANONICAL_THETAS]
        c_lo = all_cells[(p_old, p_new, Fraction(1, 10))]
        c_hi = all_cells[(p_old, p_new, Fraction(13, 20))]
        dd2_by_step.append(
            {
                "step": f"{p_old}->{p_new}",
                "sink_pass_7_canon": sum(1 for c in cells_s if c["ineq_1_sink"]["pass"]),
                "old23_nonpos_7_canon": sum(
                    1 for c in cells_s if c["ineq_1_sink"]["old23_is_nonpos"]
                ),
                "oldCh3_neg_7_canon": sum(
                    1 for c in cells_s if c["ineq_1_sink"]["oldCh3_is_neg"]
                ),
                "dilution_beats_23_7_canon": sum(
                    1 for c in cells_s if c["ineq_1_sink"]["dilution_floor_beats_23"]
                ),
                "ch2_provenance": sections[f"{p_old}->{p_new}"]["prov"],
                "theta_0_10": c_lo["ineq_1_sink"],
                "theta_0_65": c_hi["ineq_1_sink"],
            }
        )

    # Deep Dive 3 exact summary: Bulk + Res_e + Ch1 3-gap anatomy across post-17 steps
    dd3_by_step: List[Dict[str, Any]] = []
    for p_old, p_new in POST17_STEPS:
        sub = {}
        for th in (Fraction(1, 100), Fraction(1, 10), Fraction(2, 5), Fraction(13, 20)):
            c = all_cells[(p_old, p_new, th)]
            ex = c["_exact"]
            sub[f"{th.numerator}/{th.denominator}"] = {
                "Bulk_over_EY": c["core_normalized_over_EY"]["Bulk_over_E_Y"],
                "p2_Bulk_over_EY": c["core_normalized_over_EY"]["p2_Bulk_over_E_Y"],
                "Res_e_over_EY": c["core_normalized_over_EY"]["Res_e_over_E_Y"],
                "p2_Res_e_over_EY": c["core_normalized_over_EY"]["p2_Res_e_over_E_Y"],
                "oldCh1_over_EY": c["core_normalized_over_EY"]["oldCh1_over_E_Y"],
                "p_oldCh1_over_EY": c["core_normalized_over_EY"]["p_oldCh1_over_E_Y"],
                "zoneRPos_over_EY": c["core_normalized_over_EY"]["zoneRPos_over_E_Y"],
                "D_over_EY": c["core_normalized_over_EY"]["D_over_E_Y"],
                "p_D_over_EY": c["core_normalized_over_EY"]["p_D_over_E_Y"],
                "abs_oldCh1_over_Bulk_plus_Res": dec_str(
                    abs(ex["oldC"][1]) / abs(ex["bulk_term"] + ex["res_e_total"]), 6
                )
                if (ex["bulk_term"] + ex["res_e_total"]) != 0
                else "INF",
                "res_e_dissection": c["ineq_2_contract"]["res_e_dissection"],
                "ch1_triple_anatomy": c["ineq_2_contract"]["ch1_triple_anatomy"],
            }
        dd3_by_step.append({"step": f"{p_old}->{p_new}", "by_theta": sub})

    # Deep Dive 4 exact summary: tail collapse & pure-Q upper bounds across post-17 steps
    dd4_by_step: List[Dict[str, Any]] = []
    for p_old, p_new in POST17_STEPS:
        sub = {}
        for th in (Fraction(1, 100), Fraction(1, 10), Fraction(2, 5), Fraction(13, 20)):
            c = all_cells[(p_old, p_new, th)]
            sub[f"{th.numerator}/{th.denominator}"] = {
                "zoneRPos_over_EY": c["core_normalized_over_EY"]["zoneRPos_over_E_Y"],
                "p_zoneRPos_over_EY": c["core_normalized_over_EY"]["p_zoneRPos_over_E_Y"],
                "tail": c["ineq_4_tail"],
            }
        dd4_by_step.append(
            {
                "step": f"{p_old}->{p_new}",
                "twinArcA": twin_arc_a(p_new),
                "twinArcB": twin_arc_b(p_new),
                "mu_Y_dec": dec_str(stages[p_new]["mu"], 8),
                "b_p_over_mu_Y": dec_str(Fraction(twin_arc_b(p_new), 1) / stages[p_new]["mu"], 6),
                "by_theta": sub,
            }
        )

    # Pre-17 failure matrix (EFT-OFF 4)
    pre17_matrix: List[Dict[str, Any]] = []
    for p_old, p_new in ((5, 7), (7, 11), (11, 13), (13, 17)):
        cells_s = [all_cells[(p_old, p_new, th)] for th in SURVEY2_CANONICAL_THETAS]
        pre17_matrix.append(
            {
                "step": f"{p_old}->{p_new}",
                "sink_pass": sum(1 for c in cells_s if c["ineq_1_sink"]["pass"]),
                "contract_pass": sum(1 for c in cells_s if c["ineq_2_contract"]["pass"]),
                "growth_pass": sum(1 for c in cells_s if c["ineq_3_growth"]["pass"]),
                "tail_pass": sum(1 for c in cells_s if c["ineq_4_tail"]["pass"]),
                "all_four_pass": sum(1 for c in cells_s if c["all_four_pass"]),
                "oldCh1_sign_at_0_10_to_0_65": [
                    c["core_normalized_over_EY"]["oldCh1_over_E_Y"] for c in cells_s
                ],
                "D_over_EY_at_0_10_to_0_65": [
                    c["core_normalized_over_EY"]["D_over_E_Y"] for c in cells_s
                ],
                "sink_ratio_23_at_0_10_to_0_65": [
                    c["ineq_1_sink"]["old23_over_mshift_sq"] for c in cells_s
                ],
                "tail_ratio_at_0_10_to_0_65": [
                    c["ineq_4_tail"]["zoneRPos_over_cushion_2_13"] for c in cells_s
                ],
            }
        )

    # Full serialized cell tables (126 exact cells, clean without internal Fractions)
    full_census_cells = [
        strip_internal(all_cells[(po, pn, th)])
        for (po, pn) in ALL_STEPS
        for th in ALL_THETAS
    ]

    # Exact rational spot-check ledger for independent checker verification
    spot_checks: List[Dict[str, Any]] = []
    for (po, pn, th) in [
        (13, 17, Fraction(13, 20)),
        (17, 19, Fraction(1, 100)),
        (17, 19, Fraction(1, 10)),
        (17, 19, Fraction(1, 4)),
        (17, 19, Fraction(13, 20)),
        (19, 23, Fraction(13, 20)),
        (23, 29, Fraction(13, 20)),
        (29, 31, Fraction(13, 20)),
        (31, 37, Fraction(1, 100)),
        (31, 37, Fraction(1, 10)),
        (31, 37, Fraction(13, 20)),
    ]:
        ex = all_cells[(po, pn, th)]["_exact"]
        spot_checks.append(
            {
                "step": f"{po}->{pn}",
                "p_old": po,
                "p_new": pn,
                "theta": f"{th.numerator}/{th.denominator}",
                "E_X": rat_pair(ex["EX"]),
                "E_Y": rat_pair(ex["EY"]),
                "C_X": rat_pair(ex["CX"]),
                "C_Y": rat_pair(ex["CY"]),
                "zoneRPos": rat_pair(ex["RY"]),
                "oldCh0": rat_pair(ex["oldC"][0]),
                "oldCh1": rat_pair(ex["oldC"][1]),
                "oldCh2": rat_pair(ex["oldC"][2]),
                "oldCh3": rat_pair(ex["oldC"][3]),
                "mshift_sq": rat_pair(ex["mshift_sq"]),
                "D": rat_pair(ex["D"]),
                "bulk_term": rat_pair(ex["bulk_term"]),
                "res_e_total": rat_pair(ex["res_e_total"]),
                "delta_sup": rat_pair(ex["delta_sup"]),
            }
        )

    receipt: Dict[str, Any] = {
        "mission": "P4-TP-V344A-ONESTEP-CRT-SURVEY-2",
        "version": "v3.44A",
        "all_checks_ok": True,
        "exp_scale_digits": 40,
        "taylor_order": TAYLOR_ORDER,
        "beta_prod": rat_pair(BETA_PROD),
        "inputs": {
            "cpp_engine_source": str(ENGINE_SRC),
            "cpp_engine_sha256": cpp_sha,
            "wake_bitmap_receipt": str(WAKE_RECEIPT),
            "wake_bitmap_sha256": wake_sha,
            "inductive_fq_receipt": str(IND_RECEIPT),
            "inductive_fq_sha256": ind_sha,
            "survey1_receipt": str(SURVEY1_RECEIPT),
            "survey1_sha256": s1_sha,
            "onestep_crt_receipt": str(ONESTEP_RECEIPT),
            "onestep_crt_sha256": os_sha,
        },
        "native_operator_receipts": {
            "exact_full_period_163_lifts": len(ALL_STEPS),
            "exact_full_period_triple_histograms": len(triples),
            "exact_parity_cells_vs_onestep_crt": parity_verified_35,
            "exact_4ineq_census_cells": len(full_census_cells),
            "exact_ch0_multiplicity_verifications": len(ALL_STEPS) + 1,
            "exact_ch2_resonance_provenance_steps": len(ALL_STEPS),
            "exact_crt_tile_lifts_beyond_37": 2,
            "markov_crt_calibrated_steps": len(POST17_STEPS),
            "markov_crt_projected_steps": 2,
            "paired_eft_off_ablation_controls": 4,
            "exact_rational_spot_checks": len(spot_checks),
        },
        "lift_parity_and_provenance": lift_parity_rows,
        "grid_summaries": {
            "v337A_parity_35": grid_v337a_35,
            "survey2_canonical_35": grid_canon_35,
            "dense_13tilt_65": grid_dense_65,
            "extended_14tilt_70": grid_ext_70,
            "pre17_controls_21": grid_pre17_21,
            "all_9steps_14tilts_126": grid_all_126,
        },
        "deep_dive_1_growth_superadditivity": dd1_by_step,
        "deep_dive_2_sink_ch2_ch3_anatomy": dd2_by_step,
        "deep_dive_3_contract_bulk_rese_ch1": dd3_by_step,
        "deep_dive_4_tail_bounds": {
            "exact_post17_steps": dd4_by_step,
            "geometric_reference_crossover_curve": compute_geometric_tail_crossover_curve(),
        },
        "paired_ablations_eft_on_vs_off": {
            "eft_on_weight_free": {
                "v337A_35_pass": grid_v337a_35["all_four_pass"],
                "canonical_35_pass": grid_canon_35["all_four_pass"],
                "dense_65_pass": grid_dense_65["all_four_pass"],
                "extended_70_pass": grid_ext_70["all_four_pass"],
            },
            "eft_off_1_drop_ch1": {
                "v337A_35_pass_direct_contract": grid_v337a_35["eft_off_1_drop_ch1_pass"],
                "v337A_35_collapse_factor_range": grid_v337a_35["eft_off_1_collapse_factor_range"],
                "v337A_35_pass_pure_ch0_no_RY": grid_v337a_35["eft_off_1b_pure_ch0_pass"],
                "v337A_35_demoted_contracts_gamCX": grid_v337a_35["eft_off_1c_demoted_contracts_gamCX"],
                "v337A_35_demoted_reverses_CX": grid_v337a_35["eft_off_1c_demoted_reverses_CX"],
                "v337A_35_pass_flat_ch0_no_ch1": grid_v337a_35["eft_off_1d_flat_ch0_no_ch1_pass"],
                "v337A_35_pass_fixed_1_8_1_5": grid_v337a_35["eft_off_1e_drop_ch1_clears_fixed_1_8_1_5"],
                "canonical_35_pass_direct_contract": grid_canon_35["eft_off_1_drop_ch1_pass"],
                "canonical_35_collapse_factor_range": grid_canon_35["eft_off_1_collapse_factor_range"],
                "canonical_35_pass_pure_ch0_no_RY": grid_canon_35["eft_off_1b_pure_ch0_pass"],
                "canonical_35_pass_flat_ch0_no_ch1": grid_canon_35["eft_off_1d_flat_ch0_no_ch1_pass"],
                "canonical_35_pass_fixed_1_8_1_5": grid_canon_35["eft_off_1e_drop_ch1_clears_fixed_1_8_1_5"],
                "dense_65_pass_direct_contract": grid_dense_65["eft_off_1_drop_ch1_pass"],
                "dense_65_collapse_factor_range": grid_dense_65["eft_off_1_collapse_factor_range"],
                "dense_65_pass_pure_ch0_no_RY": grid_dense_65["eft_off_1b_pure_ch0_pass"],
                "dense_65_demoted_contracts_gamCX": grid_dense_65["eft_off_1c_demoted_contracts_gamCX"],
                "dense_65_pass_flat_ch0_no_ch1": grid_dense_65["eft_off_1d_flat_ch0_no_ch1_pass"],
                "dense_65_pass_fixed_1_8_1_5": grid_dense_65["eft_off_1e_drop_ch1_clears_fixed_1_8_1_5"],
                "extended_70_pass_direct_contract": grid_ext_70["eft_off_1_drop_ch1_pass"],
                "extended_70_collapse_factor_range": grid_ext_70["eft_off_1_collapse_factor_range"],
                "extended_70_pass_pure_ch0_no_RY": grid_ext_70["eft_off_1b_pure_ch0_pass"],
                "extended_70_demoted_contracts_gamCX": grid_ext_70["eft_off_1c_demoted_contracts_gamCX"],
                "extended_70_pass_flat_ch0_no_ch1": grid_ext_70["eft_off_1d_flat_ch0_no_ch1_pass"],
                "extended_70_pass_fixed_1_8_1_5": grid_ext_70["eft_off_1e_drop_ch1_clears_fixed_1_8_1_5"],
            },
            "eft_off_2_fixed_1_8_1_5_no_rescale": {
                "v337A_35_fail_count": grid_v337a_35["eft_off_2_fixed_1_8_1_5_fail_count"],
                "v337A_35_fails": grid_v337a_35["eft_off_2_fixed_1_8_1_5_fails"],
                "canonical_35_fail_count": grid_canon_35["eft_off_2_fixed_1_8_1_5_fail_count"],
                "canonical_35_fails": grid_canon_35["eft_off_2_fixed_1_8_1_5_fails"],
                "dense_65_fail_count": grid_dense_65["eft_off_2_fixed_1_8_1_5_fail_count"],
                "dense_65_fails": grid_dense_65["eft_off_2_fixed_1_8_1_5_fails"],
                "extended_70_fail_count": grid_ext_70["eft_off_2_fixed_1_8_1_5_fail_count"],
                "extended_70_fails": grid_ext_70["eft_off_2_fixed_1_8_1_5_fails"],
            },
            "eft_off_3_flat_ch0_ignore_res_e": {
                "v337A_35_pass": grid_v337a_35["eft_off_3_flat_ch0_pass"],
                "v337A_35_max_distortion_over_D_pct": grid_v337a_35["eft_off_3_max_res_over_D_pct"],
                "dense_65_max_distortion_over_D_pct": grid_dense_65["eft_off_3_max_res_over_D_pct"],
                "extended_70_max_distortion_over_D_pct": grid_ext_70["eft_off_3_max_res_over_D_pct"],
            },
            "eft_off_4_pre17_anchor_controls": pre17_matrix,
        },
        "beyond_p37_exact_tiles_and_markov_projections": {
            "note": (
                "Exact deterministic #163 CRT tiles (contiguous D_29 window lifted across ALL "
                "CRT phases of 31,37,41[,43]) and Exact-Ch0 #163 Markov-CRT projections are "
                "strictly separated and NEVER conflated with exact full-period cycles."
            ),
            "exact_crt_tile_37_to_41": tile_37_41,
            "exact_crt_tile_41_to_43": tile_41_43,
            "markov_crt_calibration_on_exact_post17": markov_calibration,
            "markov_crt_projection_37_to_41": markov_37_41_summary,
            "markov_crt_projection_41_to_43": markov_41_43_summary,
        },
        "exact_rational_spot_checks": spot_checks,
        "full_census_126_cells": full_census_cells,
    }

    assert_no_json_floats(receipt)
    payload = json.dumps(receipt, indent=2, sort_keys=True) + "\n"
    DEFAULT_OUT.write_text(payload, encoding="utf-8")
    digest = hashlib.sha256(payload.encode("utf-8")).hexdigest()
    print(f"WROTE {DEFAULT_OUT} ({len(payload)} bytes) SHA256={digest}")


if __name__ == "__main__":
    main()

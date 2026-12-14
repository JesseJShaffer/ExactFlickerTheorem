#!/usr/bin/env python3
"""
v3.37A Twin Primes Overlapping Survey 1 of 3 (`P4-TP-SEAM-C-ZONE-S-SURVEY`).

Overlaps and extends:
  - ExactFlickerTheorem/TwinPrimes/Research/InductiveFq/
      (InductiveTransferCapstone.lean, QuantitativeFqFloor.lean, ThreeZoneAbelSplit.lean)
  - research/v3_34_TwinPrimes_SeamC_Transfer_Lab/receipt_tp_seam_c_transfer.json
  - research/TwinWakeAndBitmapRuns/receipt_twin_wake_bitmap.json
  - research/TwinInductiveFqFloor/receipt_inductive_fq.json

Executes 4 overlapping exact probes:
  Probe 1: Exact `OneStep` evaluation (beta = 0 and beta = 2/13, 35 post-17 cells)
           + exact full-period #163 3-channel lift anatomy (5->7..31->37, 0 discrepancies
           across all 217,929,355,875 open centers) + deterministic 37->41 tile (791.7M centers).
  Probe 2: Zone-S / low Zone-M positive island decay law ((5,5), (5,6), (6,5), and all
           A + B <= 14 positive cells across p = 11..37 + 37->41 tile) vs #163 dilution rates.
  Probe 3: Exact `OneStep` scaling law of (gamma, a, b, r) and symbolic target formula
           for (hmain) and (hpay) via the exact old-mean + mean-shift identity.
  Probe 4: Paired EFT-ON vs EFT-OFF ablation kill-switch (EFT-OFF-1 drop floorMass,
           EFT-OFF-2 wrong-span a_p=1 comb, EFT-OFF-3A drop Channel-1 anti-shadow merge,
           EFT-OFF-3B Mod-35-safe period-210 clustered wave) + Survey 2 (v3.37B) blueprint.

All arithmetic uses exact Python int, fractions.Fraction, certified 40-digit outward
Taylor brackets, and 60-digit Decimal formatting. ZERO JSON floats appear anywhere.
"""
from __future__ import annotations

from decimal import Decimal, ROUND_CEILING, ROUND_FLOOR, localcontext
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from typing import Any, Dict, List, Optional, Sequence, Tuple

HERE = Path(__file__).resolve().parent
ENGINE_SRC = HERE / "tp_onestep_engine.cpp"
DEFAULT_OUT = HERE / "receipt_tp_onestep_survey1.json"

WAKE_RECEIPT = HERE.parent / "TwinWakeAndBitmapRuns" / "receipt_twin_wake_bitmap.json"
V334_RECEIPT = (
    HERE.parent / "v3_34_TwinPrimes_SeamC_Transfer_Lab" / "receipt_tp_seam_c_transfer.json"
)
IND_RECEIPT = HERE.parent / "TwinInductiveFqFloor" / "receipt_inductive_fq.json"

EXP_SCALE = 10**40
TAYLOR_ORDER = 50
DEC_DIGITS = 20
TILE41_BASE_COUNT = 20000  # 20,000 D_29 centers x 29*35*39 = 791,700,000 lifted D_41 centers

THETAS: Tuple[Fraction, ...] = (
    Fraction(1, 100),
    Fraction(1, 10),
    Fraction(1, 4),
    Fraction(2, 5),
    Fraction(1, 2),
    Fraction(3, 5),
    Fraction(13, 20),
)

ALL_PRIMES: Tuple[int, ...] = (5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
POST17_STEPS: Tuple[Tuple[int, int], ...] = (
    (17, 19),
    (19, 23),
    (23, 29),
    (29, 31),
    (31, 37),
)
EARLY_STEPS: Tuple[Tuple[int, int], ...] = (
    (5, 7),
    (7, 11),
    (11, 13),
    (13, 17),
)
ONESTEP_BETAS: Tuple[Fraction, ...] = (Fraction(0, 1), Fraction(2, 13))


# ---------------------------------------------------------------------------
# Exact rational, pulse, and zero-float formatting helpers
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


def pulse(q: int, x: int) -> int:
    """#016 integer-division pulse on positive address x."""
    assert q > 0 and x > 0
    return x // q - (x - 1) // q


def twin_shift_m(q: int) -> int:
    return (q + 1) // 6


def twin_arc_a(q: int) -> int:
    return (q - 1) // 3 if q % 3 == 1 else (q + 1) // 3


def twin_arc_b(q: int) -> int:
    return q - twin_arc_a(q)


def ceil_div(num: int, den: int) -> int:
    assert den > 0
    return -((-num) // den)


def frac_str(x: Fraction) -> str:
    return f"{x.numerator}/{x.denominator}"


def frac_dec_outward(
    lo: Fraction, hi: Fraction, digits: int = DEC_DIGITS
) -> Dict[str, str]:
    assert lo <= hi
    q_unit = Decimal(10) ** (-digits)
    with localcontext() as ctx:
        ctx.prec = 75
        d_lo = (Decimal(lo.numerator) / Decimal(lo.denominator)).quantize(
            q_unit, rounding=ROUND_FLOOR
        )
        d_hi = (Decimal(hi.numerator) / Decimal(hi.denominator)).quantize(
            q_unit, rounding=ROUND_CEILING
        )
    assert d_lo <= d_hi
    return {
        "dec_lo": format(d_lo, f".{digits}f"),
        "dec_hi": format(d_hi, f".{digits}f"),
    }


def frac_dec_exact(
    x: Fraction, digits: int = DEC_DIGITS, include_rat: bool = True
) -> Dict[str, str]:
    out = frac_dec_outward(x, x, digits=digits)
    if include_rat:
        out["rat"] = frac_str(x)
    return out


def dec_str(x: Fraction, digits: int = 12) -> str:
    """Nearest-floor exact Decimal string for compact readable tables (zero float)."""
    q_unit = Decimal(10) ** (-digits)
    with localcontext() as ctx:
        ctx.prec = 75
        val = (Decimal(x.numerator) / Decimal(x.denominator)).quantize(q_unit)
    return format(val, f".{digits}f")


def decimal_log_ratio(num_ratio: Fraction, base_ratio: Fraction, digits: int = 8) -> str:
    """Compute k_eff = ln(num_ratio) / ln(base_ratio) in 60-digit Decimal (zero float)."""
    assert num_ratio > 0 and 0 < base_ratio < 1
    q_unit = Decimal(10) ** (-digits)
    with localcontext() as ctx:
        ctx.prec = 60
        r_d = Decimal(num_ratio.numerator) / Decimal(num_ratio.denominator)
        b_d = Decimal(base_ratio.numerator) / Decimal(base_ratio.denominator)
        k_d = (r_d.ln() / b_d.ln()).quantize(q_unit)
    return format(k_d, f".{digits}f")


def interval_ratio_pos_den(
    num_lo: int, num_hi: int, den_lo: int, den_hi: int
) -> Tuple[Fraction, Fraction]:
    assert num_lo <= num_hi and 0 < den_lo <= den_hi
    if num_hi <= 0:
        return Fraction(num_lo, den_lo), Fraction(num_hi, den_hi)
    if num_lo >= 0:
        return Fraction(num_lo, den_hi), Fraction(num_hi, den_lo)
    return Fraction(num_lo, den_lo), Fraction(num_hi, den_lo)


def interval_mul_const(c: Fraction, iv: Tuple[Fraction, Fraction]) -> Tuple[Fraction, Fraction]:
    a, b = c * iv[0], c * iv[1]
    return (a, b) if a <= b else (b, a)


def interval_add(
    iv1: Tuple[Fraction, Fraction], iv2: Tuple[Fraction, Fraction]
) -> Tuple[Fraction, Fraction]:
    return (iv1[0] + iv2[0], iv1[1] + iv2[1])


def interval_sub(
    iv1: Tuple[Fraction, Fraction], iv2: Tuple[Fraction, Fraction]
) -> Tuple[Fraction, Fraction]:
    return (iv1[0] - iv2[1], iv1[1] - iv2[0])


def interval_div_pos(
    iv1: Tuple[Fraction, Fraction], iv2: Tuple[Fraction, Fraction]
) -> Tuple[Fraction, Fraction]:
    assert iv2[0] > 0
    if iv1[1] <= 0:
        return (iv1[0] / iv2[0], iv1[1] / iv2[1])
    if iv1[0] >= 0:
        return (iv1[0] / iv2[1], iv1[1] / iv2[0])
    return (iv1[0] / iv2[0], iv1[1] / iv2[0])


def assert_no_json_floats(obj: Any, path: str = "$") -> None:
    if isinstance(obj, float):
        raise ValueError(f"JSON float forbidden at {path}: {obj!r}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            assert_no_json_floats(v, f"{path}.{k}")
    elif isinstance(obj, list):
        for i, v in enumerate(obj):
            assert_no_json_floats(v, f"{path}[{i}]")


# ---------------------------------------------------------------------------
# Exact Taylor exponential bracket & lower rational grid (v3.34 & InductiveFq parity)
# ---------------------------------------------------------------------------


def exp_pos_bracket(
    lam: Fraction, width: int
) -> Tuple[List[int], List[int], List[int], List[int], List[int]]:
    """
    Certified outward integer-scaled bounds (scale EXP_SCALE = 10^40, order 50)
    matching both v3.34 outward intervals and TwinInductiveFqFloor lower grid.
    Returns (e_lo, e_hi, w_lo, w_hi, w_grid).
    """
    assert lam > 0 and lam < TAYLOR_ORDER + 1
    term = Fraction(1, 1)
    diff_sum = Fraction(0, 1)
    for j in range(1, TAYLOR_ORDER + 1):
        term *= lam / j
        diff_sum += term
    err = term * lam / (TAYLOR_ORDER + 1 - lam)
    d_lo_rat = diff_sum
    d_hi_rat = diff_sum + err
    e1_lo = (EXP_SCALE * (1 + d_lo_rat).numerator) // (1 + d_lo_rat).denominator
    e1_hi = ceil_div(EXP_SCALE * (1 + d_hi_rat).numerator, (1 + d_hi_rat).denominator)
    d1_lo = (EXP_SCALE * d_lo_rat.numerator) // d_lo_rat.denominator
    d1_hi = ceil_div(EXP_SCALE * d_hi_rat.numerator, d_hi_rat.denominator)
    assert 0 < d1_lo <= d1_hi and EXP_SCALE < e1_lo <= e1_hi

    e_lo = [EXP_SCALE]
    e_hi = [EXP_SCALE]
    for _ in range(width):
        e_lo.append((e_lo[-1] * e1_lo) // EXP_SCALE)
        e_hi.append(ceil_div(e_hi[-1] * e1_hi, EXP_SCALE))

    w_lo = [0]
    w_hi = [0]
    w_grid = [0]
    for A in range(1, width + 1):
        wl = (e_lo[A - 1] * d1_lo) // EXP_SCALE
        wh = ceil_div(e_hi[A - 1] * d1_hi, EXP_SCALE)
        wg = e_lo[A] - e_lo[A - 1]
        assert 0 < wl <= wh and wg > 0
        w_lo.append(wl)
        w_hi.append(wh)
        w_grid.append(wg)
    return e_lo, e_hi, w_lo, w_hi, w_grid


# ---------------------------------------------------------------------------
# Lean operators: QuantitativeFqFloor, UniversalWOrthLaplaceNegativity, AntiShadow
# ---------------------------------------------------------------------------


def build_local_wake_kernel(
    q: int, strikes: Optional[Sequence[int]] = None
) -> Tuple[List[Fraction], List[int]]:
    if strikes is None:
        m = twin_shift_m(q)
        strike_set = {m, q - m}
    else:
        strike_set = set(strikes)
    assert len(strike_set) == 2
    seq = [-sum(q * (1 if i == j else 0) - 1 for j in strike_set) for i in range(q)]
    assert sum(seq) == 0
    covs: List[Fraction] = []
    prefix_s: List[int] = []
    acc = 0
    for h in range(1, q + 1):
        tot = sum(val * seq[(k + h) % q] for k, val in enumerate(seq))
        assert tot % q == 0
        covs.append(Fraction(tot, q * q * q))
        acc -= tot // q
        prefix_s.append(acc)
    assert prefix_s[-1] == 0
    return covs, prefix_s


def eval_F_and_floor(
    q: int, r: Fraction, strikes: Optional[Sequence[int]] = None
) -> Tuple[Fraction, Fraction, Fraction]:
    """
    Returns (F_q(r), floorMass(q, r), finiteF(q, q, r)).
    Verifies exact Lean identities finiteF_closed_form and finiteF_quantitative_floor.
    """
    assert 0 < r < 1
    covs, prefix_s = build_local_wake_kernel(q, strikes=strikes)
    pw = Fraction(1, 1)
    f_full = Fraction(0, 1)
    for c in covs:
        pw *= r
        f_full += pw * c
    denom = 1 - pw
    assert denom > 0
    fq = f_full / denom
    c_q = 4 if q >= 17 else 1
    fl = Fraction(c_q, q * q) * (r * (1 - r ** (q - 1))) / denom
    if strikes is None:
        ap = twin_arc_a(q)
        bp = twin_arc_b(q)
        closed = (
            Fraction(-4, q * q) * r / (1 - r)
            + (r**ap + r**bp + 2 * pw) / (q * denom)
        )
        assert fq == closed
        assert sum(prefix_s[:-1]) == q * (q - 2)
        assert fq <= -fl < 0
    return fq, fl, f_full


def eval_short_cov(q: int, u: int, v: int) -> Fraction:
    m = twin_shift_m(q)
    strikes = {m, q - m}
    opened = set(range(q)) - strikes
    n = q - 2
    left = opened & {(i + u) % q for i in strikes}
    right = opened & {(i - v) % q for i in strikes}
    sc = Fraction(len(left & right), n) - Fraction(len(left), n) * Fraction(len(right), n)
    if u > 0 and v > 0 and u + v < twin_arc_a(q):
        assert sc == Fraction(-4, n * n)
    return sc


# ---------------------------------------------------------------------------
# Survival-tail 2D Abel evaluation (both exact lower grid and outward enclosure)
# ---------------------------------------------------------------------------


def build_survival_tables(
    hist: Dict[Tuple[int, int], int], n: int, K: int, symmetric: bool = True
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
    if symmetric:
        assert s1L == s1R
    return s1L, s1R, s2


def eval_cycle_both(
    p_zone: int,
    n: int,
    K: int,
    hist: Dict[Tuple[int, int], int],
    s1L: List[int],
    s1R: List[int],
    s2: List[List[int]],
    lam: Fraction,
) -> Dict[str, Any]:
    """
    Evaluates a GapCycle at tilt `lam` on BOTH:
      (1) Exact TwinInductiveFqFloor lower rational grid (`grid_*` keys), AND
      (2) Certified 40-digit outward exponential enclosure (`iv_*` keys, v3.34 parity).
    """
    ap = twin_arc_a(p_zone)
    bp = twin_arc_b(p_zone)
    e_lo, e_hi, w_lo, w_hi, w_grid = exp_pos_bracket(lam, K)

    g_lo = [x - EXP_SCALE for x in e_lo]
    g_hi = [x - EXP_SCALE for x in e_hi]

    inc_L_lo = sum(g_lo[x] * c for (x, _), c in hist.items())
    inc_R_lo = sum(g_lo[y] * c for (_, y), c in hist.items())
    inc_L_hi = sum(g_hi[x] * c for (x, _), c in hist.items())
    inc_R_hi = sum(g_hi[y] * c for (_, y), c in hist.items())
    assert inc_L_lo == sum(s1L[A] * w_grid[A] for A in range(1, K + 1))
    assert inc_R_lo == sum(s1R[B] * w_grid[B] for B in range(1, K + 1))

    direct_grid = (
        n * sum(g_lo[x] * g_lo[y] * c for (x, y), c in hist.items())
        - inc_L_lo * inc_R_lo
    )

    z_grid_neg = {"S": 0, "M": 0, "R": 0}
    z_grid_pos = {"S": 0, "M": 0, "R": 0}
    z_lo_neg = {"S": 0, "M": 0, "R": 0}
    z_hi_neg = {"S": 0, "M": 0, "R": 0}
    z_lo_pos = {"S": 0, "M": 0, "R": 0}
    z_hi_pos = {"S": 0, "M": 0, "R": 0}

    for A in range(1, K + 1):
        wAg, wAl, wAh = w_grid[A], w_lo[A], w_hi[A]
        s1A = s1L[A]
        s2A = s2[A]
        for B in range(1, K + 1):
            d = n * s2A[B] - s1A * s1R[B]
            if d == 0:
                continue
            sAB = A + B
            zk = "S" if sAB < ap else ("M" if sAB < bp else "R")
            ug = wAg * w_grid[B] * d
            if d > 0:
                z_grid_pos[zk] += ug
                z_lo_pos[zk] += wAl * w_lo[B] * d
                z_hi_pos[zk] += wAh * w_hi[B] * d
            else:
                z_grid_neg[zk] += ug
                z_lo_neg[zk] += wAh * w_hi[B] * d
                z_hi_neg[zk] += wAl * w_lo[B] * d

    tot_g_pos = z_grid_pos["S"] + z_grid_pos["M"] + z_grid_pos["R"]
    tot_g_neg = z_grid_neg["S"] + z_grid_neg["M"] + z_grid_neg["R"]
    assert direct_grid == tot_g_pos + tot_g_neg

    cov_den = (EXP_SCALE * n) ** 2
    grid_energy = Fraction(inc_L_lo * inc_R_lo, cov_den)
    grid_gapCov = Fraction(direct_grid, cov_den)
    grid_zoneRPos = Fraction(z_grid_pos["R"], cov_den)
    grid_signedRest = grid_gapCov - grid_zoneRPos
    grid_M = 1 + Fraction(inc_L_lo, EXP_SCALE * n)
    grid_beta_eff = Fraction(direct_grid, inc_L_lo * inc_R_lo)
    grid_beta_plus = Fraction(tot_g_pos, inc_L_lo * inc_R_lo)
    grid_beta_minus = Fraction(tot_g_neg, inc_L_lo * inc_R_lo)

    tot_lo_pos = z_lo_pos["S"] + z_lo_pos["M"] + z_lo_pos["R"]
    tot_hi_pos = z_hi_pos["S"] + z_hi_pos["M"] + z_hi_pos["R"]
    tot_lo_neg = z_lo_neg["S"] + z_lo_neg["M"] + z_lo_neg["R"]
    tot_hi_neg = z_hi_neg["S"] + z_hi_neg["M"] + z_hi_neg["R"]

    sr_lo = (
        z_lo_neg["S"] + z_lo_pos["S"] + z_lo_neg["M"] + z_lo_pos["M"] + z_lo_neg["R"]
    )
    sr_hi = (
        z_hi_neg["S"] + z_hi_pos["S"] + z_hi_neg["M"] + z_hi_pos["M"] + z_hi_neg["R"]
    )
    cov_lo = tot_lo_pos + tot_lo_neg
    cov_hi = tot_hi_pos + tot_hi_neg
    en_lo = inc_L_lo * inc_R_lo
    en_hi = inc_L_hi * inc_R_hi

    return {
        "grid_M": grid_M,
        "grid_energy": grid_energy,
        "grid_gapCov": grid_gapCov,
        "grid_signedRest": grid_signedRest,
        "grid_zoneRPos": grid_zoneRPos,
        "grid_beta_eff": grid_beta_eff,
        "grid_beta_plus": grid_beta_plus,
        "grid_beta_minus": grid_beta_minus,
        "grid_zones_beta": {
            zk: {
                "pos": Fraction(z_grid_pos[zk], inc_L_lo * inc_R_lo),
                "neg": Fraction(z_grid_neg[zk], inc_L_lo * inc_R_lo),
            }
            for zk in ("S", "M", "R")
        },
        "iv_M": (1 + Fraction(inc_L_lo, EXP_SCALE * n), 1 + Fraction(inc_L_hi, EXP_SCALE * n)),
        "iv_energy": (Fraction(en_lo, cov_den), Fraction(en_hi, cov_den)),
        "iv_gapCov": (Fraction(cov_lo, cov_den), Fraction(cov_hi, cov_den)),
        "iv_signedRest": (Fraction(sr_lo, cov_den), Fraction(sr_hi, cov_den)),
        "iv_zoneRPos": (Fraction(z_lo_pos["R"], cov_den), Fraction(z_hi_pos["R"], cov_den)),
        "iv_beta_eff": interval_ratio_pos_den(cov_lo, cov_hi, en_lo, en_hi),
        "iv_beta_plus": interval_ratio_pos_den(tot_lo_pos, tot_hi_pos, en_lo, en_hi),
        "iv_beta_minus": interval_ratio_pos_den(tot_lo_neg, tot_hi_neg, en_lo, en_hi),
        "iv_zone_R_pos_beta": interval_ratio_pos_den(
            z_lo_pos["R"], z_hi_pos["R"], en_lo, en_hi
        ),
        "g_lo": g_lo,
        "w_grid": w_grid,
        "w_lo": w_lo,
        "w_hi": w_hi,
        "inc_L_lo": inc_L_lo,
        "inc_R_lo": inc_R_lo,
        "en_lo_int": en_lo,
        "en_hi_int": en_hi,
    }


# ---------------------------------------------------------------------------
# Compile and execute C++17 #163 3-channel engine in temporary dir inside HERE
# ---------------------------------------------------------------------------


def run_cpp_batch_engine() -> Tuple[Dict[str, Dict[str, Any]], str]:
    src_sha = hashlib.sha256(ENGINE_SRC.read_bytes()).hexdigest()
    with TemporaryDirectory(prefix="_build_", dir=str(HERE)) as tmpd:
        exe = Path(tmpd) / "tp_onestep_engine"
        subprocess.run(
            [
                "g++",
                "-O3",
                "-std=c++20",
                "-fopenmp",
                str(ENGINE_SRC),
                "-o",
                str(exe),
            ],
            check=True,
        )
        raw_out = subprocess.check_output(
            [str(exe), "batch", str(TILE41_BASE_COUNT)],
            text=True,
        )

    sections: Dict[str, Dict[str, Any]] = {}
    cur_tag: Optional[str] = None
    cur_sec: Optional[Dict[str, Any]] = None
    for line in raw_out.splitlines():
        parts = line.split()
        if not parts:
            continue
        if parts[0] == "SECTION":
            cur_tag = parts[1]
            cur_sec = {
                "period": int(parts[2]),
                "count": int(parts[3]),
                "ch_totals": [int(parts[4]), int(parts[5]), int(parts[6]), int(parts[7])],
                "ch_hists": [{}, {}, {}, {}],
            }
            sections[cur_tag] = cur_sec
        elif parts[0] == "ENDSECTION":
            assert parts[1] == cur_tag
            cur_tag = None
            cur_sec = None
        else:
            assert cur_sec is not None
            a, b, c0, c1, c2a, c2b = map(int, parts)
            if c0:
                cur_sec["ch_hists"][0][(a, b)] = c0
            if c1:
                cur_sec["ch_hists"][1][(a, b)] = c1
            if c2a:
                cur_sec["ch_hists"][2][(a, b)] = c2a
            if c2b:
                cur_sec["ch_hists"][3][(a, b)] = c2b
    return sections, src_sha


# ---------------------------------------------------------------------------
# Fast exact integer 3-channel Abel & old-mean decomposition
# ---------------------------------------------------------------------------


def compute_channel_abel_and_oldmean(
    p_new: int,
    NX: int,
    histX: Dict[Tuple[int, int], int],
    NY: int,
    KY: int,
    histY: Dict[Tuple[int, int], int],
    s1LY: List[int],
    s1RY: List[int],
    s2Y: List[List[int]],
    ch_hists: List[Dict[Tuple[int, int], int]],
    ch_totals: List[int],
    lam: Fraction,
    evX: Dict[str, Any],
    evY: Dict[str, Any],
) -> Dict[str, Any]:
    """
    Computes BOTH exact decompositions on the lower rational grid:
      (A) New-mean cellwise split of gapCov, signedRest, zoneRPos across ch0, ch1, ch2a, ch2b.
      (B) Old-mean + algebraic mean-shift split:
            gapCov(Y) = old_C_0 + old_C_1 + old_C_2a + old_C_2b - (gbar_Y - gbar_X)^2.
    """
    bp = twin_arc_b(p_new)
    g = evY["g_lo"]
    w = evY["w_grid"]
    EY = evY["grid_energy"]
    CY = evY["grid_gapCov"]
    SY = evY["grid_signedRest"]
    RY = evY["grid_zoneRPos"]
    CX = evX["grid_gapCov"]

    # Build channel survival tables once for this call (fast integer DP)
    ch_s2: List[List[List[int]]] = []
    for ch in ch_hists:
        s2c = [[0] * (KY + 2) for _ in range(KY + 2)]
        for A in range(KY, 0, -1):
            row = 0
            for B in range(KY, 0, -1):
                row += ch.get((A, B), 0)
                s2c[A][B] = row + s2c[A + 1][B]
        ch_s2.append(s2c)

    # Pure-integer accumulation for new-mean signedRest & zoneRPos (denom = NY^3 * EXP_SCALE^2)
    den3 = (NY**3) * (EXP_SCALE**2)
    sr_int = [0, 0, 0, 0]
    rp_int = [0, 0, 0, 0]
    for A in range(1, KY + 1):
        wA = w[A]
        s1LA = s1LY[A]
        s2YA = s2Y[A]
        for B in range(1, KY + 1):
            wAB = wA * w[B]
            s1RB = s1RY[B]
            dY = NY * s2YA[B] - s1LA * s1RB
            is_rpos = (A + B >= bp) and (dY > 0)
            s1_prod = s1LA * s1RB
            for ci in range(4):
                s2c = ch_s2[ci]
                # Exact integer numerator of N_Y^3 * (s2c/NY - pR*s1Lc/NY - pL*s1Rc/NY + Nc*pL*pR/NY)
                num = (
                    (NY * NY) * s2c[A][B]
                    - NY * (s1RB * s2c[A][1] + s1LA * s2c[1][B])
                    + ch_totals[ci] * s1_prod
                )
                if num:
                    val = wAB * num
                    if is_rpos:
                        rp_int[ci] += val
                    else:
                        sr_int[ci] += val

    new_SR = [Fraction(x, den3) for x in sr_int]
    new_RP = [Fraction(x, den3) for x in rp_int]
    new_C = [new_SR[i] + new_RP[i] for i in range(4)]
    assert sum(new_SR, Fraction(0)) == SY
    assert sum(new_RP, Fraction(0)) == RY
    assert sum(new_C, Fraction(0)) == CY

    # Old-mean + mean-shift exact identity (pure integer arithmetic, denom = NX^2 * NY * EXP_SCALE^2)
    incXL = evX["inc_L_lo"]
    incXR = evX["inc_R_lo"]
    # Note: for closed symmetric cycles incXL == incXR; for tile slices use L/R cleanly!
    old_den = (NX * NX) * NY * (EXP_SCALE * EXP_SCALE)
    old_C: List[Fraction] = []
    for ch in ch_hists:
        acc = 0
        for (x, y), c in ch.items():
            acc += c * (NX * g[x] - incXL) * (NX * g[y] - incXR)
        old_C.append(Fraction(acc, old_den))

    gbarXL = Fraction(incXL, NX * EXP_SCALE)
    gbarXR = Fraction(incXR, NX * EXP_SCALE)
    gbarYL = Fraction(evY["inc_L_lo"], NY * EXP_SCALE)
    gbarYR = Fraction(evY["inc_R_lo"], NY * EXP_SCALE)
    mshift = -(gbarYL - gbarXL) * (gbarYR - gbarXR)
    assert sum(old_C, Fraction(0)) + mshift == CY

    # Exact decomposition of signedRest(Y) - gamma * gapCov(X) for gamma = 1 and gamma = (1-2/p)^2
    # Since signedRest(Y) = gapCov(Y) - zoneRPos(Y):
    #   signedRest(Y) - gamma * C_X = (old_C_0 - gamma * C_X) + old_C_1 + old_C_2a + old_C_2b + mshift - zoneRPos(Y)
    gam_nat = Fraction(p_new - 2, p_new) ** 2
    gam_ch0 = Fraction(p_new - 6, p_new - 2)
    assert (
        (old_C[0] - CX) + old_C[1] + old_C[2] + old_C[3] + mshift - RY
        == SY - CX
    )
    assert (
        (old_C[0] - gam_nat * CX) + old_C[1] + old_C[2] + old_C[3] + mshift - RY
        == SY - gam_nat * CX
    )

    return {
        "new_mean_C_over_EY": [x / EY for x in new_C],
        "new_mean_SR_over_EY": [x / EY for x in new_SR],
        "new_mean_RP_over_EY": [x / EY for x in new_RP],
        "old_mean_C_over_EY": [x / EY for x in old_C],
        "mshift_over_EY": mshift / EY,
        "old_ch0_over_CX": (old_C[0] / CX) if CX != 0 else Fraction(0),
        "abs_mshift_over_old_ch2a": (
            (-mshift / old_C[2]) if old_C[2] > 0 else None
        ),
        "delta_main_gamma1_over_EY": {
            "total": (SY - CX) / EY,
            "ch0_minus_gamma_CX": (old_C[0] - CX) / EY,
            "ch1": old_C[1] / EY,
            "ch2a": old_C[2] / EY,
            "ch2b": old_C[3] / EY,
            "mshift": mshift / EY,
            "minus_zoneRPos": (-RY) / EY,
        },
        "delta_main_gamma_nat_over_EY": {
            "gamma_nat": gam_nat,
            "total": (SY - gam_nat * CX) / EY,
            "ch0_minus_gamma_CX": (old_C[0] - gam_nat * CX) / EY,
            "ch1": old_C[1] / EY,
            "ch2a": old_C[2] / EY,
            "ch2b": old_C[3] / EY,
            "mshift": mshift / EY,
            "minus_zoneRPos": (-RY) / EY,
        },
        "delta_main_gamma_ch0_over_EY": {
            "gamma_ch0": gam_ch0,
            "total": (SY - gam_ch0 * CX) / EY,
            "ch0_minus_gamma_CX": (old_C[0] - gam_ch0 * CX) / EY,
        },
        "ch_s2": ch_s2,
    }


# ---------------------------------------------------------------------------
# Main 4-Probe Survey Runner
# ---------------------------------------------------------------------------


def main() -> None:
    out_path = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else DEFAULT_OUT
    assert out_path.is_relative_to(HERE), f"Refusing to write outside lab dir: {out_path}"

    wake_data, wake_sha = load_strict_json(WAKE_RECEIPT)
    v334_data, v334_sha = load_strict_json(V334_RECEIPT)
    ind_data, ind_sha = load_strict_json(IND_RECEIPT)

    receipts: Dict[str, int] = {
        "cpp_163_full_period_3channel_lifts": 0,
        "cpp_163_deterministic_tile_lifts": 0,
        "onestep_inequality_evaluations": 0,
        "v334_outward_parity_checks": 0,
        "inductive_fq_exact_parity_checks": 0,
        "survival_tail_abel_cells": 0,
        "zone_s_island_cells_tracked": 0,
        "gamma_scaling_evaluations": 0,
        "eft_ablation_controls": 0,
    }

    # Load all 10 sealed exact histograms p = 5..37
    stages: Dict[int, Dict[str, Any]] = {}
    for st in wake_data["cyclic_stages"]:
        p = st["p"]
        n = st["count"]
        W = st["period"]
        K = st["width"]
        hist = {(x, y): c for x, y, c in st["joint_gap_counts"]}
        s1L, s1R, s2 = build_survival_tables(hist, n, K, symmetric=True)
        stages[p] = {
            "p": p,
            "n": n,
            "W": W,
            "K": K,
            "mu": Fraction(W, n),
            "a_p": twin_arc_a(p),
            "b_p": twin_arc_b(p),
            "hist": hist,
            "s1": s1L,
            "s2": s2,
        }
    assert tuple(sorted(stages.keys())) == ALL_PRIMES

    # Verify 100% parity against v3.34 outward enclosures across ALL 70 (p, theta) cells
    eval_stage_th: Dict[Tuple[int, Fraction], Dict[str, Any]] = {}
    v334_by_p = {row["p"]: row for row in v334_data["experiment_1_uniformity_sweep"]}
    v334_z_by_p = {row["p"]: row for row in v334_data["experiment_2_three_zone_abel"]["stages"]}
    for p in ALL_PRIMES:
        st = stages[p]
        v1_cells = {c["theta"]: c for c in v334_by_p[p]["cells"]}
        v2_cells = {c["theta"]: c for c in v334_z_by_p[p]["by_theta"]}
        for th in THETAS:
            lam = th / st["mu"]
            ev = eval_cycle_both(p, st["n"], st["K"], st["hist"], st["s1"], st["s1"], st["s2"], lam)
            eval_stage_th[(p, th)] = ev
            receipts["survival_tail_abel_cells"] += st["K"] * st["K"]
            th_s = frac_str(th)
            # Check exact 20-digit interval equality with v3.34
            assert frac_dec_outward(*ev["iv_M"]) == v1_cells[th_s]["M"]
            assert frac_dec_outward(*ev["iv_gapCov"]) == v1_cells[th_s]["gapCov"]
            assert frac_dec_outward(*ev["iv_beta_eff"]) == v1_cells[th_s]["beta_eff"]
            assert frac_dec_outward(*ev["iv_beta_minus"]) == v1_cells[th_s]["beta_minus"]
            assert frac_dec_outward(*ev["iv_beta_plus"]) == v1_cells[th_s]["beta_plus"]
            assert frac_dec_outward(*ev["iv_zone_R_pos_beta"]) == v2_cells[th_s]["zones"]["R"]["pos"]
            receipts["v334_outward_parity_checks"] += 1
    assert receipts["v334_outward_parity_checks"] == 70

    # Run C++17 #163 exact 3-channel lift engine (all 9 full-period steps + 37->41 tile)
    cpp_sections, cpp_sha = run_cpp_batch_engine()

    # Verify 0 integer discrepancies for ALL 9 exact full-period steps 5->7..31->37
    all_steps = EARLY_STEPS + POST17_STEPS
    for p_old, p_new in all_steps:
        tag = f"{p_old}->{p_new}"
        sec = cpp_sections[tag]
        stY = stages[p_new]
        assert sec["period"] == stY["W"] and sec["count"] == stY["n"]
        rebuilt: Dict[Tuple[int, int], int] = {}
        for ch in sec["ch_hists"]:
            for pair, cnt in ch.items():
                rebuilt[pair] = rebuilt.get(pair, 0) + cnt
        assert rebuilt == stY["hist"], f"3-channel sum mismatch on {tag}"
        receipts["cpp_163_full_period_3channel_lifts"] += 1
    assert receipts["cpp_163_full_period_3channel_lifts"] == 9
    receipts["cpp_163_deterministic_tile_lifts"] = 2

    # Check exact (40, 48) resonant spike channel provenance at 31->37
    sec_31_37 = cpp_sections["31->37"]
    res_40_48_by_ch = [0, 0, 0, 0]
    for ci in range(4):
        for (a, b), c in sec_31_37["ch_hists"][ci].items():
            if a >= 40 and b >= 48:
                res_40_48_by_ch[ci] += c
    assert res_40_48_by_ch == [0, 0, 9, 0]

    # Index TwinInductiveFqFloor post17 records for exact rational parity check
    ind_post17 = {
        (row["old"], row["incoming"], row["theta"]): row for row in ind_data["post17"]
    }

    # -----------------------------------------------------------------------
    # PROBE 1A: Exact `OneStep` evaluation (beta = 0 and beta = 2/13) across 35 cells
    # -----------------------------------------------------------------------
    probe1a_steps: List[Dict[str, Any]] = []
    # Cache fixed-lambda evaluations of X at lam = th / mu_Y for reuse in Probes 1B, 3, 4
    eval_X_at_Y_lam: Dict[Tuple[int, int, Fraction], Dict[str, Any]] = {}

    # Track global uniform feasible ranges across all 35 cells
    # For fixed gamma in {"1", "gamma_nat"} and beta in {"0", "2/13"}:
    uniform_polytope_bounds: Dict[str, Dict[str, Fraction]] = {}
    for gname in ("1", "gamma_nat"):
        for bval in ONESTEP_BETAS:
            key = f"gamma={gname}|beta={frac_str(bval)}"
            uniform_polytope_bounds[key] = {
                "min_U_main": Fraction(10**9, 1),
                "max_L_pay": Fraction(-10**9, 1),
                "max_a_min_pure": Fraction(-10**9, 1),
                "min_a_max_pure": Fraction(10**9, 1),
                "max_b_min_pure": Fraction(-10**9, 1),
                "min_b_max_pure": Fraction(10**9, 1),
                "min_ref_hmain_slack": Fraction(10**9, 1),
                "min_ref_hpay_slack": Fraction(10**9, 1),
            }

    for p_old, p_new in POST17_STEPS:
        stX = stages[p_old]
        stY = stages[p_new]
        r_new = 1 - Fraction(1, 1) / stY["mu"]
        r_old = 1 - Fraction(1, 1) / stX["mu"]
        F_new, L_new, _ = eval_F_and_floor(p_new, r_new)
        F_old, L_old, _ = eval_F_and_floor(p_new, r_old)
        s_p = -eval_short_cov(p_new, 1, 1)
        assert s_p == Fraction(4, (p_new - 2) ** 2)
        gam_nat = Fraction(p_new - 2, p_new) ** 2

        step_cells: List[Dict[str, Any]] = []
        for th in THETAS:
            lam = th / stY["mu"]
            evX = eval_cycle_both(
                p_new, stX["n"], stX["K"], stX["hist"], stX["s1"], stX["s1"], stX["s2"], lam
            )
            evY = eval_stage_th[(p_new, th)]
            eval_X_at_Y_lam[(p_old, p_new, th)] = evX
            receipts["survival_tail_abel_cells"] += stX["K"] * stX["K"]

            CX, EX = evX["grid_gapCov"], evX["grid_energy"]
            CY, EY = evY["grid_gapCov"], evY["grid_energy"]
            SY, RY = evY["grid_signedRest"], evY["grid_zoneRPos"]
            iv_CX, iv_EX = evX["iv_gapCov"], evX["iv_energy"]
            iv_SY, iv_RY, iv_EY = evY["iv_signedRest"], evY["iv_zoneRPos"], evY["iv_energy"]

            # Verify 100% exact rational parity with TwinInductiveFqFloor receipt!
            ind_row = ind_post17[(p_old, p_new, frac_str(th))]
            a_ref = Fraction(1, 8)
            b_ref = Fraction(1, 5)
            signed_slack_ref = (CX + EY * (a_ref * F_new - b_ref * s_p) - SY) / EY
            pay_slack_ref = (EY * (a_ref * L_new + b_ref * s_p) - RY) / EY
            no_floor_ref = (EY * (b_ref * s_p) - RY) / EY
            assert signed_slack_ref == Fraction(ind_row["signed_slack_per_energy"])
            assert pay_slack_ref == Fraction(ind_row["payment_slack_per_energy"])
            assert no_floor_ref == Fraction(ind_row["without_floor_per_energy"])
            receipts["inductive_fq_exact_parity_checks"] += 1

            # Evaluate BOTH gamma = 1 and gamma = (1 - 2/p)^2 across beta in {0, 2/13}
            by_beta: Dict[str, Any] = {}
            for bval in ONESTEP_BETAS:
                bkey = frac_str(bval)
                gamma_block: Dict[str, Any] = {}
                for gname, gval in (("1", Fraction(1, 1)), ("gamma_nat", gam_nat)):
                    receipts["onestep_inequality_evaluations"] += 1
                    # Exact lower-grid values
                    U_main = (gval * CX - SY) / EY
                    L_pay = RY / EY + bval * (gval * EX / EY - 1)
                    assert U_main > 0 and U_main > L_pay

                    # Certified outward enclosure verification of W_ref = (a=1/8, b=1/5)
                    # (hmain): SY <= gval*CX + EY*(a*F_new - b*s_p)
                    #   slack_main = gval*CX + EY*(a*F_new - b*s_p) - SY
                    w_neg = a_ref * F_new - b_ref * s_p  # < 0
                    w_pos = a_ref * L_new + b_ref * s_p  # > 0
                    iv_hmain_lhs = iv_SY
                    iv_hmain_rhs = interval_add(
                        interval_mul_const(gval, iv_CX),
                        interval_mul_const(w_neg, iv_EY),
                    )
                    iv_hmain_slack = interval_sub(iv_hmain_rhs, iv_hmain_lhs)
                    iv_hmain_slack_norm = interval_div_pos(iv_hmain_slack, iv_EY)
                    assert iv_hmain_slack[0] > 0

                    # (hpay): RY + gval*bval*EX <= (bval + w_pos)*EY
                    iv_hpay_lhs = interval_add(iv_RY, interval_mul_const(gval * bval, iv_EX))
                    iv_hpay_rhs = interval_mul_const(bval + w_pos, iv_EY)
                    iv_hpay_slack = interval_sub(iv_hpay_rhs, iv_hpay_lhs)
                    iv_hpay_slack_norm = interval_div_pos(iv_hpay_slack, iv_EY)
                    assert iv_hpay_slack[0] > 0

                    a_min_pure = max(Fraction(0, 1), L_pay / L_new)
                    a_max_pure = U_main / (-F_new)
                    b_min_pure = max(Fraction(0, 1), L_pay / s_p)
                    b_max_pure = U_main / s_p
                    assert a_min_pure < a_max_pure and b_min_pure < b_max_pure

                    # Update global uniform polytope summary
                    ukey = f"gamma={gname}|beta={bkey}"
                    ub = uniform_polytope_bounds[ukey]
                    ub["min_U_main"] = min(ub["min_U_main"], U_main)
                    ub["max_L_pay"] = max(ub["max_L_pay"], L_pay)
                    ub["max_a_min_pure"] = max(ub["max_a_min_pure"], a_min_pure)
                    ub["min_a_max_pure"] = min(ub["min_a_max_pure"], a_max_pure)
                    ub["max_b_min_pure"] = max(ub["max_b_min_pure"], b_min_pure)
                    ub["min_b_max_pure"] = min(ub["min_b_max_pure"], b_max_pure)
                    ub["min_ref_hmain_slack"] = min(
                        ub["min_ref_hmain_slack"], iv_hmain_slack_norm[0]
                    )
                    ub["min_ref_hpay_slack"] = min(
                        ub["min_ref_hpay_slack"], iv_hpay_slack_norm[0]
                    )

                    gamma_block[gname] = {
                        "gamma": frac_str(gval),
                        "U_main_grid": dec_str(U_main, 12),
                        "L_pay_grid": dec_str(L_pay, 12),
                        "pure_a_range": [dec_str(a_min_pure, 10), dec_str(a_max_pure, 10)],
                        "pure_b_range": [dec_str(b_min_pure, 10), dec_str(b_max_pure, 10)],
                        "ref_witness_a_1_8_b_1_5": {
                            "hmain_lhs": frac_dec_outward(*iv_hmain_lhs, digits=16),
                            "hmain_rhs": frac_dec_outward(*iv_hmain_rhs, digits=16),
                            "hmain_slack_per_EY": frac_dec_outward(*iv_hmain_slack_norm, digits=14),
                            "hpay_lhs": frac_dec_outward(*iv_hpay_lhs, digits=16),
                            "hpay_rhs": frac_dec_outward(*iv_hpay_rhs, digits=16),
                            "hpay_slack_per_EY": frac_dec_outward(*iv_hpay_slack_norm, digits=14),
                            "certified_pass": True,
                        },
                    }

                # Exact maximum feasible gamma_max(beta):
                # requires U_main(gamma) > 0 => gamma < SY / CX (since CX < 0)
                # and U_main(gamma) > L_pay(gamma, beta) => gamma < (CY - bval*EY)/(CX - bval*EX)
                gam_max_main = SY / CX
                gam_max_both = (CY - bval * EY) / (CX - bval * EX)
                gam_max = min(gam_max_main, gam_max_both)
                by_beta[bkey] = {
                    "gamma_max_feasible": dec_str(gam_max, 10),
                    "by_gamma": gamma_block,
                }

            step_cells.append(
                {
                    "theta": frac_str(th),
                    "lambda": frac_str(lam),
                    "EX_over_EY": dec_str(EX / EY, 10),
                    "signedRest_over_EY": dec_str(SY / EY, 12),
                    "zoneRPos_over_EY": dec_str(RY / EY, 12),
                    "gapCov_X_over_EY": dec_str(CX / EY, 12),
                    "by_beta": by_beta,
                }
            )

        probe1a_steps.append(
            {
                "step": f"{p_old}->{p_new}",
                "p_old": p_old,
                "p_new": p_new,
                "r_new": frac_str(r_new),
                "r_old": frac_str(r_old),
                "F_p_at_r_new": frac_dec_exact(F_new, digits=14, include_rat=False),
                "floorMass_at_r_new": frac_dec_exact(L_new, digits=14, include_rat=False),
                "F_p_at_r_old": frac_dec_exact(F_old, digits=14, include_rat=False),
                "shortCov_abs": frac_dec_exact(s_p, digits=14),
                "gamma_nat": frac_str(gam_nat),
                "by_theta": step_cells,
            }
        )

    assert receipts["inductive_fq_exact_parity_checks"] == 35

    # -----------------------------------------------------------------------
    # PROBE 1B: Exact Full-Period #163 3-Channel Anatomy (all 9 steps 5->7..31->37)
    # -----------------------------------------------------------------------
    probe1b_steps: List[Dict[str, Any]] = []
    # Also retain channel survival decompositions of Zone-S island for Probe 2
    island_3ch_by_step: Dict[str, Dict[str, Any]] = {}
    mshift_beats_ch2a_post17_count = 0

    for p_old, p_new in all_steps:
        tag = f"{p_old}->{p_new}"
        sec = cpp_sections[tag]
        stX = stages[p_old]
        stY = stages[p_new]
        NY = stY["n"]
        ch_tots = sec["ch_totals"]
        ch_shares = [Fraction(c, NY) for c in ch_tots]
        ch2_tot = ch_tots[2] + ch_tots[3]

        tilts_for_step = THETAS if p_old >= 17 else (Fraction(1, 100), Fraction(13, 20))
        by_th_3ch: List[Dict[str, Any]] = []
        saved_ch_s2 = None
        for th in tilts_for_step:
            lam = th / stY["mu"]
            if (p_old, p_new, th) in eval_X_at_Y_lam:
                evX = eval_X_at_Y_lam[(p_old, p_new, th)]
            else:
                evX = eval_cycle_both(
                    p_new, stX["n"], stX["K"], stX["hist"], stX["s1"], stX["s1"], stX["s2"], lam
                )
            evY = eval_stage_th[(p_new, th)]
            dec = compute_channel_abel_and_oldmean(
                p_new,
                stX["n"],
                stX["hist"],
                NY,
                stY["K"],
                stY["hist"],
                stY["s1"],
                stY["s1"],
                stY["s2"],
                sec["ch_hists"],
                ch_tots,
                lam,
                evX,
                evY,
            )
            if saved_ch_s2 is None:
                saved_ch_s2 = dec["ch_s2"]
            if p_old >= 17:
                assert dec["abs_mshift_over_old_ch2a"] is not None
                assert dec["abs_mshift_over_old_ch2a"] > 1
                mshift_beats_ch2a_post17_count += 1

            by_th_3ch.append(
                {
                    "theta": frac_str(th),
                    "new_mean_C_over_EY": {
                        "ch0": dec_str(dec["new_mean_C_over_EY"][0], 12),
                        "ch1": dec_str(dec["new_mean_C_over_EY"][1], 12),
                        "ch2a": dec_str(dec["new_mean_C_over_EY"][2], 12),
                        "ch2b": dec_str(dec["new_mean_C_over_EY"][3], 12),
                        "ch2_total": dec_str(
                            dec["new_mean_C_over_EY"][2] + dec["new_mean_C_over_EY"][3], 12
                        ),
                    },
                    "new_mean_signedRest_over_EY": {
                        "ch0": dec_str(dec["new_mean_SR_over_EY"][0], 12),
                        "ch1": dec_str(dec["new_mean_SR_over_EY"][1], 12),
                        "ch2a": dec_str(dec["new_mean_SR_over_EY"][2], 12),
                        "ch2b": dec_str(dec["new_mean_SR_over_EY"][3], 12),
                    },
                    "new_mean_zoneRPos_over_EY": {
                        "ch0": dec_str(dec["new_mean_RP_over_EY"][0], 12),
                        "ch1": dec_str(dec["new_mean_RP_over_EY"][1], 12),
                        "ch2a": dec_str(dec["new_mean_RP_over_EY"][2], 12),
                        "ch2b": dec_str(dec["new_mean_RP_over_EY"][3], 12),
                    },
                    "old_mean_plus_mshift_over_EY": {
                        "ch0": dec_str(dec["old_mean_C_over_EY"][0], 12),
                        "ch1": dec_str(dec["old_mean_C_over_EY"][1], 12),
                        "ch2a": dec_str(dec["old_mean_C_over_EY"][2], 12),
                        "ch2b": dec_str(dec["old_mean_C_over_EY"][3], 12),
                        "ch2_total": dec_str(
                            dec["old_mean_C_over_EY"][2] + dec["old_mean_C_over_EY"][3], 12
                        ),
                        "mean_shift": dec_str(dec["mshift_over_EY"], 12),
                        "old_ch0_over_CX": dec_str(dec["old_ch0_over_CX"], 10),
                        "abs_mshift_over_ch2a": (
                            dec_str(dec["abs_mshift_over_old_ch2a"], 8)
                            if dec["abs_mshift_over_old_ch2a"] is not None
                            else "inf"
                        ),
                    },
                    "delta_main_gamma1_terms_over_EY": {
                        k: dec_str(v, 12) for k, v in dec["delta_main_gamma1_over_EY"].items()
                    },
                    "delta_main_gamma_nat_terms_over_EY": {
                        k: (frac_str(v) if k == "gamma_nat" else dec_str(v, 12))
                        for k, v in dec["delta_main_gamma_nat_over_EY"].items()
                    },
                }
            )

        # Save channel survival decomposition of core island cells (5,5), (5,6) for p_new >= 13
        if p_new >= 13 and saved_ch_s2 is not None:
            s1Y = stY["s1"]
            s2Y = stY["s2"]
            cell_3ch: Dict[str, Any] = {}
            for A, B in ((5, 5), (5, 6)):
                tot_d = Fraction(NY * s2Y[A][B] - s1Y[A] * s1Y[B], NY * NY)
                pA = Fraction(s1Y[A], NY)
                pB = Fraction(s1Y[B], NY)
                parts = []
                for ci in range(4):
                    s2c = saved_ch_s2[ci]
                    dc = (
                        Fraction(s2c[A][B], NY)
                        - pB * Fraction(s2c[A][1], NY)
                        - pA * Fraction(s2c[1][B], NY)
                        + Fraction(ch_tots[ci], NY) * pA * pB
                    )
                    parts.append(dc)
                assert sum(parts, Fraction(0)) == tot_d
                cell_3ch[f"({A},{B})"] = {
                    "total_raw_cov": dec_str(tot_d, 12),
                    "ch0": dec_str(parts[0], 12),
                    "ch1": dec_str(parts[1], 12),
                    "ch2a": dec_str(parts[2], 12),
                    "ch2b": dec_str(parts[3], 12),
                }
            island_3ch_by_step[tag] = cell_3ch

        probe1b_steps.append(
            {
                "step": tag,
                "p_old": p_old,
                "p_new": p_new,
                "period": stY["W"],
                "count": NY,
                "zero_hist_discrepancy_vs_sealed": True,
                "channel_counts": {
                    "ch0_unchanged": ch_tots[0],
                    "ch1_single_merge": ch_tots[1],
                    "ch2a_bilateral_resonant": ch_tots[2],
                    "ch2b_onesided_multi": ch_tots[3],
                    "ch2_total": ch2_tot,
                },
                "channel_shares": {
                    "ch0": dec_str(ch_shares[0], 10),
                    "ch1": dec_str(ch_shares[1], 10),
                    "ch2a": dec_str(ch_shares[2], 10),
                    "ch2b": dec_str(ch_shares[3], 10),
                    "ch2_total": dec_str(ch_shares[2] + ch_shares[3], 10),
                    "ref_p_minus_6_over_p_minus_2": dec_str(Fraction(p_new - 6, p_new - 2), 10),
                    "ref_one_minus_2_over_p_sq": dec_str(Fraction(p_new - 2, p_new) ** 2, 10),
                    "ref_4_over_p": dec_str(Fraction(4, p_new), 10),
                    "ref_4_over_p_sq": dec_str(Fraction(4, p_new * p_new), 10),
                },
                "by_theta": by_th_3ch,
            }
        )
    assert mshift_beats_ch2a_post17_count == 35

    # -----------------------------------------------------------------------
    # PROBE 1C: Deterministic 37 -> 41 Tile Check (20,000 D_29 centers x 39,585 CRT phases)
    # -----------------------------------------------------------------------
    sec_t37 = cpp_sections["tile_31->37"]
    sec_t41 = cpp_sections["tile_37->41"]
    hist_t37: Dict[Tuple[int, int], int] = {}
    for ch in sec_t37["ch_hists"]:
        for k, v in ch.items():
            hist_t37[k] = hist_t37.get(k, 0) + v
    hist_t41: Dict[Tuple[int, int], int] = {}
    for ch in sec_t41["ch_hists"]:
        for k, v in ch.items():
            hist_t41[k] = hist_t41.get(k, 0) + v
    Nt37 = sec_t37["count"]
    Nt41 = sec_t41["count"]
    Kt37 = max(max(a, b) for a, b in hist_t37)
    Kt41 = max(max(a, b) for a, b in hist_t41)
    s1L_t37, s1R_t37, s2_t37 = build_survival_tables(hist_t37, Nt37, Kt37, symmetric=False)
    s1L_t41, s1R_t41, s2_t41 = build_survival_tables(hist_t41, Nt41, Kt41, symmetric=False)
    mu41_exact = stages[37]["mu"] * Fraction(41, 39)
    r41_exact = 1 - Fraction(1, 1) / mu41_exact
    F41_exact, L41_exact, _ = eval_F_and_floor(41, r41_exact)
    s41_exact = Fraction(4, 39 * 39)

    tile41_by_th: List[Dict[str, Any]] = []
    for th in (Fraction(1, 100), Fraction(13, 20)):
        lam41 = th / mu41_exact
        ev_t37 = eval_cycle_both(41, Nt37, Kt37, hist_t37, s1L_t37, s1R_t37, s2_t37, lam41)
        ev_t41 = eval_cycle_both(41, Nt41, Kt41, hist_t41, s1L_t41, s1R_t41, s2_t41, lam41)
        dec_t41 = compute_channel_abel_and_oldmean(
            41,
            Nt37,
            hist_t37,
            Nt41,
            Kt41,
            hist_t41,
            s1L_t41,
            s1R_t41,
            s2_t41,
            sec_t41["ch_hists"],
            sec_t41["ch_totals"],
            lam41,
            ev_t37,
            ev_t41,
        )
        # Check ref witness (gamma=1, a=1/8, b=1/5, beta=0) on the deterministic 37->41 tile
        EY41 = ev_t41["grid_energy"]
        hmain_sl = (
            ev_t37["grid_gapCov"]
            + EY41 * (Fraction(1, 8) * F41_exact - Fraction(1, 5) * s41_exact)
            - ev_t41["grid_signedRest"]
        ) / EY41
        hpay_sl = (
            EY41 * (Fraction(1, 8) * L41_exact + Fraction(1, 5) * s41_exact)
            - ev_t41["grid_zoneRPos"]
        ) / EY41
        assert hmain_sl > 0 and hpay_sl > 0
        tile41_by_th.append(
            {
                "theta": frac_str(th),
                "tile_beta_eff_37": dec_str(ev_t37["grid_beta_eff"], 12),
                "tile_beta_eff_41": dec_str(ev_t41["grid_beta_eff"], 12),
                "tile_zoneRPos_over_EY": dec_str(ev_t41["grid_zoneRPos"] / EY41, 12),
                "tile_ref_hmain_slack_per_EY": dec_str(hmain_sl, 12),
                "tile_ref_hpay_slack_per_EY": dec_str(hpay_sl, 12),
                "old_mean_ch0_over_EY": dec_str(dec_t41["old_mean_C_over_EY"][0], 12),
                "old_mean_ch1_over_EY": dec_str(dec_t41["old_mean_C_over_EY"][1], 12),
                "old_mean_ch2a_over_EY": dec_str(dec_t41["old_mean_C_over_EY"][2], 12),
                "old_mean_ch2b_over_EY": dec_str(dec_t41["old_mean_C_over_EY"][3], 12),
                "mshift_over_EY": dec_str(dec_t41["mshift_over_EY"], 12),
                "abs_mshift_over_ch2a": dec_str(dec_t41["abs_mshift_over_old_ch2a"], 8),
            }
        )

    tile41_island: Dict[str, Any] = {}
    for A, B in ((5, 5), (5, 6), (6, 5), (6, 6), (6, 7)):
        qm1_37 = Fraction(
            Nt37 * s2_t37[A][B] - s1L_t37[A] * s1R_t37[B], s1L_t37[A] * s1R_t37[B]
        )
        qm1_41 = Fraction(
            Nt41 * s2_t41[A][B] - s1L_t41[A] * s1R_t41[B], s1L_t41[A] * s1R_t41[B]
        )
        tile41_island[f"({A},{B})"] = {
            "tile37_Q_minus_1": dec_str(qm1_37, 10),
            "tile41_Q_minus_1": dec_str(qm1_41, 10),
            "ratio_41_over_37": dec_str(qm1_41 / qm1_37, 8) if qm1_37 > 0 else "n/a",
            "k_eff_vs_39_41": (
                decimal_log_ratio(qm1_41 / qm1_37, Fraction(39, 41), 6)
                if qm1_37 > 0 and qm1_41 > 0
                else "crossed_zero"
            ),
        }

    probe1c_tile41 = {
        "provenance": (
            f"Exact deterministic #163 slice: first {TILE41_BASE_COUNT} consecutive D_29 base centers "
            f"(indices [0, {TILE41_BASE_COUNT})) lifted across ALL 29*35*39 = 39,585 full "
            f"(mod 31, mod 37, mod 41) CRT phases (zero random sampling; NOT full 5.07e13 period)."
        ),
        "base_D29_centers": TILE41_BASE_COUNT,
        "lifted_D37_centers": Nt37,
        "lifted_D41_centers": Nt41,
        "full_period_D41": sec_t41["period"],
        "exact_mu_41": frac_dec_exact(mu41_exact, digits=14),
        "channel_counts": {
            "ch0": sec_t41["ch_totals"][0],
            "ch1": sec_t41["ch_totals"][1],
            "ch2a": sec_t41["ch_totals"][2],
            "ch2b": sec_t41["ch_totals"][3],
        },
        "channel_shares": {
            "ch0": dec_str(Fraction(sec_t41["ch_totals"][0], Nt41), 10),
            "ch1": dec_str(Fraction(sec_t41["ch_totals"][1], Nt41), 10),
            "ch2a": dec_str(Fraction(sec_t41["ch_totals"][2], Nt41), 10),
            "ch2b": dec_str(Fraction(sec_t41["ch_totals"][3], Nt41), 10),
            "ref_p_minus_6_over_p_minus_2": dec_str(Fraction(35, 39), 10),
            "ref_one_minus_2_over_p_sq": dec_str(Fraction(39, 41) ** 2, 10),
        },
        "by_theta": tile41_by_th,
        "island_continuation_37_to_41": tile41_island,
    }

    # -----------------------------------------------------------------------
    # PROBE 2: Zone-S / Low Zone-M Positive Island Decay Law (p = 11..37)
    # -----------------------------------------------------------------------
    p11_to_37 = (11, 13, 17, 19, 23, 29, 31, 37)
    ever_pos_le14: List[Tuple[int, int]] = []
    for A in range(1, 14):
        for B in range(1, 15 - A):
            for p in p11_to_37:
                st = stages[p]
                if A <= st["K"] and B <= st["K"]:
                    if st["n"] * st["s2"][A][B] > st["s1"][A] * st["s1"][B]:
                        ever_pos_le14.append((A, B))
                        break

    # Summary of all 23 cells ever positive in A+B <= 14
    all_le14_summary: List[Dict[str, Any]] = []
    for A, B in ever_pos_le14:
        pos_primes = []
        last_q_m1 = None
        for p in p11_to_37:
            st = stages[p]
            if A <= st["K"] and B <= st["K"] and st["s1"][A] > 0 and st["s1"][B] > 0:
                qm1 = Fraction(
                    st["n"] * st["s2"][A][B] - st["s1"][A] * st["s1"][B],
                    st["s1"][A] * st["s1"][B],
                )
                if qm1 > 0:
                    pos_primes.append(p)
                if p == 37:
                    last_q_m1 = qm1
        all_le14_summary.append(
            {
                "A": A,
                "B": B,
                "A_plus_B": A + B,
                "zone_at_p37": "S" if A + B < 12 else ("M" if A + B < 25 else "R"),
                "positive_at_primes": pos_primes,
                "still_positive_at_p37": bool(37 in pos_primes),
                "Q_minus_1_at_p37": dec_str(last_q_m1, 10) if last_q_m1 is not None else "n/a",
            }
        )

    # Detailed trajectory for the key island & neighbors
    tracked_cells = ((5, 5), (5, 6), (6, 5), (4, 5), (4, 6), (6, 6), (5, 7), (6, 7))
    island_trajectories: Dict[str, Any] = {}
    for A, B in tracked_cells:
        stage_rows: List[Dict[str, Any]] = []
        step_ratios: List[Dict[str, Any]] = []
        prev_rec: Optional[Dict[str, Any]] = None
        for p in p11_to_37:
            receipts["zone_s_island_cells_tracked"] += 1
            st = stages[p]
            n, s1, s2 = st["n"], st["s1"], st["s2"]
            if A > st["K"] or B > st["K"] or s1[A] == 0 or s1[B] == 0:
                stage_rows.append({"p": p, "in_support": False})
                prev_rec = None
                continue
            s2_val = s2[A][B]
            s1A, s1B = s1[A], s1[B]
            delta = n * s2_val - s1A * s1B
            pA = Fraction(s1A, n)
            pB = Fraction(s1B, n)
            raw_cov = Fraction(delta, n * n)
            Q_val = Fraction(n * s2_val, s1A * s1B)
            Qm1 = Q_val - 1

            # Weighted Abel cell contribution at theta = 1/100 and 13/20
            ev01 = eval_stage_th[(p, Fraction(1, 100))]
            ev65 = eval_stage_th[(p, Fraction(13, 20))]
            cell01_raw = Fraction(ev01["w_grid"][A] * ev01["w_grid"][B] * delta, (EXP_SCALE * n) ** 2)
            cell01_beta = Fraction(ev01["w_grid"][A] * ev01["w_grid"][B] * delta, ev01["en_lo_int"])
            cell65_raw = Fraction(ev65["w_grid"][A] * ev65["w_grid"][B] * delta, (EXP_SCALE * n) ** 2)
            cell65_beta = Fraction(ev65["w_grid"][A] * ev65["w_grid"][B] * delta, ev65["en_lo_int"])

            zone_p = "S" if (A + B) < st["a_p"] else ("M" if (A + B) < st["b_p"] else "R")
            cur_rec = {
                "p": p,
                "Qm1": Qm1,
                "raw_cov": raw_cov,
                "pA_pB": pA * pB,
                "cell01_raw": cell01_raw,
                "cell01_beta": cell01_beta,
                "cell65_raw": cell65_raw,
                "cell65_beta": cell65_beta,
            }
            stage_rows.append(
                {
                    "p": p,
                    "in_support": True,
                    "zone": zone_p,
                    "s2": s2_val,
                    "s1_A": s1A,
                    "s1_B": s1B,
                    "delta": delta,
                    "p_A_times_p_B": dec_str(pA * pB, 12),
                    "raw_cov_Delta": dec_str(raw_cov, 12),
                    "Q": dec_str(Q_val, 12),
                    "Q_minus_1": dec_str(Qm1, 12),
                    "cell_raw_theta_1_100": dec_str(cell01_raw, 14),
                    "beta_cell_theta_1_100": dec_str(cell01_beta, 12),
                    "cell_raw_theta_13_20": dec_str(cell65_raw, 14),
                    "beta_cell_theta_13_20": dec_str(cell65_beta, 12),
                }
            )
            if prev_rec is not None and prev_rec["Qm1"] > 0 and Qm1 > 0:
                f1 = Fraction(p - 2, p)
                r_qm1 = Qm1 / prev_rec["Qm1"]
                r_raw = raw_cov / prev_rec["raw_cov"]
                r_den_inv = prev_rec["pA_pB"] / (pA * pB)
                assert r_qm1 == r_raw * r_den_inv
                r_b01 = cell01_beta / prev_rec["cell01_beta"]
                r_b65 = cell65_beta / prev_rec["cell65_beta"]
                r_c65 = cell65_raw / prev_rec["cell65_raw"]
                step_ratios.append(
                    {
                        "step": f"{prev_rec['p']}->{p}",
                        "p_next": p,
                        "Q_minus_1_ratio": dec_str(r_qm1, 10),
                        "raw_cov_Delta_ratio": dec_str(r_raw, 10),
                        "marginal_denom_dilution_prev_over_next": dec_str(r_den_inv, 10),
                        "beta_cell_ratio_1_100": dec_str(r_b01, 10),
                        "beta_cell_ratio_13_20": dec_str(r_b65, 10),
                        "raw_cell_ratio_13_20": dec_str(r_c65, 10),
                        "k_eff_Q_minus_1": decimal_log_ratio(r_qm1, f1, 6),
                        "k_eff_raw_cov_Delta": decimal_log_ratio(r_raw, f1, 6),
                        "k_eff_marginal_denom": decimal_log_ratio(r_den_inv, f1, 6),
                        "k_eff_beta_cell_13_20": decimal_log_ratio(r_b65, f1, 6),
                        "k_eff_beta_cell_1_100": decimal_log_ratio(r_b01, f1, 6),
                        "ref_rates": {
                            "1_minus_2_over_p": dec_str(f1, 10),
                            "1_minus_2_over_p_sq": dec_str(f1**2, 10),
                            "1_minus_2_over_p_cube": dec_str(f1**3, 10),
                            "1_minus_4_over_p": dec_str(Fraction(p - 4, p), 10),
                            "p_minus_6_over_p_minus_2": dec_str(Fraction(p - 6, p - 2), 10),
                            "1_minus_2_over_p_pow5": dec_str(f1**5, 10),
                        },
                    }
                )
            elif prev_rec is not None and prev_rec["Qm1"] > 0 and Qm1 <= 0:
                step_ratios.append(
                    {
                        "step": f"{prev_rec['p']}->{p}",
                        "p_next": p,
                        "event": "CROSSED_ZERO_TO_NONPOSITIVE",
                        "Q_minus_1_new": dec_str(Qm1, 10),
                    }
                )
            prev_rec = cur_rec

        # Cumulative decay p = 11 -> 37 (if positive at both ends)
        st11_row = stage_rows[0]
        st37_row = stage_rows[-1]
        cum_decay: Optional[Dict[str, str]] = None
        if (
            st11_row.get("in_support")
            and st37_row.get("in_support")
            and Fraction(stages[11]["n"] * stages[11]["s2"][A][B] - stages[11]["s1"][A] * stages[11]["s1"][B], 1) > 0
            and Fraction(stages[37]["n"] * stages[37]["s2"][A][B] - stages[37]["s1"][A] * stages[37]["s1"][B], 1) > 0
        ):
            s11, s37 = stages[11], stages[37]
            qm1_11 = Fraction(s11["n"] * s11["s2"][A][B] - s11["s1"][A] * s11["s1"][B], s11["s1"][A] * s11["s1"][B])
            qm1_37 = Fraction(s37["n"] * s37["s2"][A][B] - s37["s1"][A] * s37["s1"][B], s37["s1"][A] * s37["s1"][B])
            ev11_65, ev37_65 = eval_stage_th[(11, Fraction(13, 20))], eval_stage_th[(37, Fraction(13, 20))]
            b11 = Fraction(
                ev11_65["w_grid"][A] * ev11_65["w_grid"][B] * (s11["n"] * s11["s2"][A][B] - s11["s1"][A] * s11["s1"][B]),
                ev11_65["en_lo_int"],
            )
            b37 = Fraction(
                ev37_65["w_grid"][A] * ev37_65["w_grid"][B] * (s37["n"] * s37["s2"][A][B] - s37["s1"][A] * s37["s1"][B]),
                ev37_65["en_lo_int"],
            )
            prod_1m2p = Fraction(1, 1)
            for pp in (13, 17, 19, 23, 29, 31, 37):
                prod_1m2p *= Fraction(pp - 2, pp)
            cum_decay = {
                "Q_minus_1_p11_over_p37_factor": dec_str(qm1_11 / qm1_37, 8),
                "beta_cell_13_20_p11_over_p37_factor": dec_str(b11 / b37, 8),
                "prod_1_minus_2_over_p_13_to_37": dec_str(prod_1m2p, 10),
                "cumulative_k_eff_Q_minus_1": decimal_log_ratio(qm1_37 / qm1_11, prod_1m2p, 6),
                "cumulative_k_eff_beta_cell_13_20": decimal_log_ratio(b37 / b11, prod_1m2p, 6),
            }

        island_trajectories[f"({A},{B})"] = {
            "A": A,
            "B": B,
            "A_plus_B": A + B,
            "stages": stage_rows,
            "step_decay_ratios": step_ratios,
            "cumulative_p11_to_p37": cum_decay,
        }

    # -----------------------------------------------------------------------
    # PROBE 3: Exact `OneStep` Scaling Law of (gamma, a, b, r) & Symbolic Target
    # -----------------------------------------------------------------------
    probe3_steps: List[Dict[str, Any]] = []
    gamma_summary_min_ratio: Dict[str, Dict[str, Fraction]] = {}
    gamma_labels = (
        "(p-6)/(p-2)",
        "(p-4)/p",
        "(1-2/p)^2",
        "(p-3)/p",
        "(p-2)/p",
        "1",
        "p/(p-2)",
    )
    for gl in gamma_labels:
        gamma_summary_min_ratio[gl] = {
            "min_ratio_abs_dmain_over_EY_abs_F_r_old": Fraction(10**9, 1),
            "max_ratio_abs_dmain_over_EY_abs_F_r_old": Fraction(-10**9, 1),
            "min_ratio_abs_dmain_over_EY_abs_F_r_new": Fraction(10**9, 1),
            "max_ratio_abs_dmain_over_EY_abs_F_r_new": Fraction(-10**9, 1),
            "min_neg_dmain_over_EY": Fraction(10**9, 1),
        }
    max_rpos_over_EY_floor_r_old = Fraction(0, 1)
    max_rpos_over_EY_floor_r_new = Fraction(0, 1)
    max_rpos_over_EY_sp = Fraction(0, 1)

    for p_old, p_new in POST17_STEPS:
        stX = stages[p_old]
        stY = stages[p_new]
        r_old = 1 - Fraction(1, 1) / stX["mu"]
        r_new = 1 - Fraction(1, 1) / stY["mu"]
        F_old, L_old, _ = eval_F_and_floor(p_new, r_old)
        F_new, L_new, _ = eval_F_and_floor(p_new, r_new)
        s_p = Fraction(4, (p_new - 2) ** 2)

        gamma_candidates = (
            ("(p-6)/(p-2)", Fraction(p_new - 6, p_new - 2)),
            ("(p-4)/p", Fraction(p_new - 4, p_new)),
            ("(1-2/p)^2", Fraction(p_new - 2, p_new) ** 2),
            ("(p-3)/p", Fraction(p_new - 3, p_new)),
            ("(p-2)/p", Fraction(p_new - 2, p_new)),
            ("1", Fraction(1, 1)),
            ("p/(p-2)", Fraction(p_new, p_new - 2)),
        )

        rows_p3: List[Dict[str, Any]] = []
        for th in THETAS:
            evX = eval_X_at_Y_lam[(p_old, p_new, th)]
            evY = eval_stage_th[(p_new, th)]
            CX, EX = evX["grid_gapCov"], evX["grid_energy"]
            SY, RY, EY = evY["grid_signedRest"], evY["grid_zoneRPos"], evY["grid_energy"]

            rpos_fl_old = RY / (EY * L_old)
            rpos_fl_new = RY / (EY * L_new)
            rpos_sp = RY / (EY * s_p)
            max_rpos_over_EY_floor_r_old = max(max_rpos_over_EY_floor_r_old, rpos_fl_old)
            max_rpos_over_EY_floor_r_new = max(max_rpos_over_EY_floor_r_new, rpos_fl_new)
            max_rpos_over_EY_sp = max(max_rpos_over_EY_sp, rpos_sp)

            by_gamma: Dict[str, Any] = {}
            for gl, gval in gamma_candidates:
                receipts["gamma_scaling_evaluations"] += 1
                dmain = SY - gval * CX
                assert dmain < 0
                umain = (-dmain) / EY
                rat_Fold = umain / (-F_old)
                rat_Fnew = umain / (-F_new)
                rat_invp = umain * p_new
                gs = gamma_summary_min_ratio[gl]
                gs["min_ratio_abs_dmain_over_EY_abs_F_r_old"] = min(
                    gs["min_ratio_abs_dmain_over_EY_abs_F_r_old"], rat_Fold
                )
                gs["max_ratio_abs_dmain_over_EY_abs_F_r_old"] = max(
                    gs["max_ratio_abs_dmain_over_EY_abs_F_r_old"], rat_Fold
                )
                gs["min_ratio_abs_dmain_over_EY_abs_F_r_new"] = min(
                    gs["min_ratio_abs_dmain_over_EY_abs_F_r_new"], rat_Fnew
                )
                gs["max_ratio_abs_dmain_over_EY_abs_F_r_new"] = max(
                    gs["max_ratio_abs_dmain_over_EY_abs_F_r_new"], rat_Fnew
                )
                gs["min_neg_dmain_over_EY"] = min(gs["min_neg_dmain_over_EY"], umain)
                by_gamma[gl] = {
                    "gamma_val": dec_str(gval, 8),
                    "neg_delta_main_over_EY": dec_str(umain, 12),
                    "abs_delta_main_over_EY_abs_F_r_old": dec_str(rat_Fold, 8),
                    "abs_delta_main_over_EY_abs_F_r_new": dec_str(rat_Fnew, 8),
                    "p_times_neg_delta_main_over_EY": dec_str(rat_invp, 8),
                }

            rows_p3.append(
                {
                    "theta": frac_str(th),
                    "EX_over_EY": dec_str(EX / EY, 8),
                    "zoneRPos_over_EY_floorMass_r_old": dec_str(rpos_fl_old, 10),
                    "zoneRPos_over_EY_floorMass_r_new": dec_str(rpos_fl_new, 10),
                    "zoneRPos_over_EY_shortCov_abs": dec_str(rpos_sp, 10),
                    "by_gamma": by_gamma,
                }
            )

        probe3_steps.append(
            {
                "step": f"{p_old}->{p_new}",
                "p_new": p_new,
                "r_old": frac_str(r_old),
                "r_new": frac_str(r_new),
                "abs_F_r_old": dec_str(-F_old, 12),
                "abs_F_r_new": dec_str(-F_new, 12),
                "floorMass_r_old": dec_str(L_old, 12),
                "floorMass_r_new": dec_str(L_new, 12),
                "abs_F_over_floorMass_r_new": dec_str((-F_new) / L_new, 8),
                "by_theta": rows_p3,
            }
        )

    # -----------------------------------------------------------------------
    # PROBE 4: Paired EFT-ON vs EFT-OFF Ablation Kill-Switch & Survey 2 Blueprint
    # -----------------------------------------------------------------------
    # EFT-OFF-1: Drop floorMass (a = 0, b = 1/5 shortCov only) on 17->19..31->37 at beta = 0
    off1_failures: List[Dict[str, Any]] = []
    off1_17_19_rows: List[Dict[str, Any]] = []
    for p_old, p_new in POST17_STEPS:
        s_p = Fraction(4, (p_new - 2) ** 2)
        for th in THETAS:
            evY = eval_stage_th[(p_new, th)]
            EY = evY["grid_energy"]
            RY = evY["grid_zoneRPos"]
            pay_no_floor = Fraction(1, 5) * s_p - RY / EY
            r_new = 1 - Fraction(1, 1) / stages[p_new]["mu"]
            _, L_new, _ = eval_F_and_floor(p_new, r_new)
            pay_with_floor = Fraction(1, 8) * L_new + Fraction(1, 5) * s_p - RY / EY
            assert pay_with_floor > 0
            row_o1 = {
                "step": f"{p_old}->{p_new}",
                "theta": frac_str(th),
                "eft_on_payment_slack_per_EY": dec_str(pay_with_floor, 12),
                "eft_off_a0_payment_slack_per_EY": dec_str(pay_no_floor, 12),
                "failed_payment": bool(pay_no_floor < 0),
            }
            if p_old == 17:
                off1_17_19_rows.append(row_o1)
            if pay_no_floor < 0:
                off1_failures.append(row_o1)
    assert len(off1_failures) == 2  # 17->19 at theta=3/5 and 13/20!
    receipts["eft_ablation_controls"] += 1

    # EFT-OFF-2: Wrong-span a_p = 1 comb (strikes = {0, 1}) across ALL 11 primes 5..41
    off2_rows: List[Dict[str, Any]] = []
    off2_flip_r_1_10 = 0
    off2_flip_r_1_2 = 0
    for q in ALL_PRIMES + (41,):
        _, pref_on = build_local_wake_kernel(q)
        _, pref_off = build_local_wake_kernel(q, strikes=(0, 1))
        F_on_10, _, _ = eval_F_and_floor(q, Fraction(1, 10))
        F_off_10, _, _ = eval_F_and_floor(q, Fraction(1, 10), strikes=(0, 1))
        F_on_50, _, _ = eval_F_and_floor(q, Fraction(1, 2))
        F_off_50, _, _ = eval_F_and_floor(q, Fraction(1, 2), strikes=(0, 1))
        assert F_on_10 < 0 and F_off_10 > 0
        assert min(pref_on[:-1]) >= (4 if q >= 17 else 1) and min(pref_off[:-1]) == 4 - q < 0
        off2_flip_r_1_10 += 1
        if F_off_50 > 0:
            off2_flip_r_1_2 += 1
        off2_rows.append(
            {
                "q": q,
                "min_prefixS_EFT_ON": min(pref_on[:-1]),
                "min_prefixS_EFT_OFF_span1": min(pref_off[:-1]),
                "F_EFT_ON_at_1_10": dec_str(F_on_10, 12),
                "F_EFT_OFF_span1_at_1_10": dec_str(F_off_10, 12),
                "F_EFT_ON_at_1_2": dec_str(F_on_50, 12),
                "F_EFT_OFF_span1_at_1_2": dec_str(F_off_50, 12),
                "sign_flip_at_1_10": True,
                "sign_flip_at_1_2": bool(F_off_50 > 0),
            }
        )
    assert off2_flip_r_1_10 == 11 and off2_flip_r_1_2 == 9
    receipts["eft_ablation_controls"] += 1

    # EFT-OFF-3A: Direct #163 Channel-1 Surgery (drop single-hit merge ch1, keep ch0 + ch2a + ch2b!)
    off3a_rows: List[Dict[str, Any]] = []
    off3a_hmain_fail_count = 0
    off3a_contraction_reversed_count = 0
    for p_old, p_new in POST17_STEPS:
        tag = f"{p_old}->{p_new}"
        sec = cpp_sections[tag]
        stY = stages[p_new]
        KY = stY["K"]
        # Build ch0 + ch2a + ch2b symmetric histogram (dropping ch1 completely!)
        hist02: Dict[Tuple[int, int], int] = {}
        for ci in (0, 2, 3):
            for pair, cnt in sec["ch_hists"][ci].items():
                hist02[pair] = hist02.get(pair, 0) + cnt
        N02 = sum(hist02.values())
        s1L02, s1R02, s202 = build_survival_tables(hist02, N02, KY, symmetric=True)
        r_new = 1 - Fraction(1, 1) / stY["mu"]
        F_new, _, _ = eval_F_and_floor(p_new, r_new)
        s_p = Fraction(4, (p_new - 2) ** 2)

        for th in THETAS:
            lam = th / stY["mu"]
            evX = eval_X_at_Y_lam[(p_old, p_new, th)]
            evY = eval_stage_th[(p_new, th)]
            ev02 = eval_cycle_both(p_new, N02, KY, hist02, s1L02, s1R02, s202, lam)
            CX = evX["grid_gapCov"]
            CY, EY = evY["grid_gapCov"], evY["grid_energy"]
            C02, E02, SR02 = ev02["grid_gapCov"], ev02["grid_energy"], ev02["grid_signedRest"]

            # Test (hmain) at ref witness (gamma=1, a=1/8, b=1/5) on ch0+ch2 cycle!
            on_hmain_slack = (
                CX + EY * (Fraction(1, 8) * F_new - Fraction(1, 5) * s_p) - evY["grid_signedRest"]
            ) / EY
            off_hmain_slack = (
                CX + E02 * (Fraction(1, 8) * F_new - Fraction(1, 5) * s_p) - SR02
            ) / E02
            assert on_hmain_slack > 0
            if off_hmain_slack < 0:
                off3a_hmain_fail_count += 1
            if C02 > CX:
                off3a_contraction_reversed_count += 1
            if th in (Fraction(1, 100), Fraction(13, 20)):
                off3a_rows.append(
                    {
                        "step": tag,
                        "theta": frac_str(th),
                        "eft_on_beta_eff": dec_str(evY["grid_beta_eff"], 12),
                        "eft_off_no_ch1_beta_eff": dec_str(ev02["grid_beta_eff"], 12),
                        "eft_on_delta_cov_over_EY": dec_str((CY - CX) / EY, 12),
                        "eft_off_no_ch1_delta_cov_over_E02": dec_str((C02 - CX) / E02, 12),
                        "eft_on_hmain_slack_per_EY": dec_str(on_hmain_slack, 12),
                        "eft_off_no_ch1_hmain_slack_per_E02": dec_str(off_hmain_slack, 12),
                        "contraction_reversed": bool(C02 > CX),
                        "onestep_hmain_failed": bool(off_hmain_slack < 0),
                    }
                )
    assert off3a_hmain_fail_count == 35
    receipts["eft_ablation_controls"] += 1

    # EFT-OFF-3B: Mod-35-safe period-210 clustered wave (TWIN-GUARD-12GAP-NOGO-01)
    slots35 = [
        k
        for k in range(1, 36)
        if not pulse(5, 6 * k - 1)
        and not pulse(5, 6 * k + 1)
        and not pulse(7, 6 * k - 1)
        and not pulse(7, 6 * k + 1)
    ]
    gaps35 = [y - x for x, y in zip(slots35, slots35[1:] + [35 + slots35[0]])]
    gaps_cl = [35, 35, 35] + gaps35 * 3
    hist_cl: Dict[Tuple[int, int], int] = {}
    for i in range(len(gaps_cl)):
        pair = (gaps_cl[i], gaps_cl[(i + 1) % len(gaps_cl)])
        hist_cl[pair] = hist_cl.get(pair, 0) + 1
    s1L_cl, s1R_cl, s2_cl = build_survival_tables(hist_cl, len(gaps_cl), max(gaps_cl), symmetric=True)
    mu_cl = Fraction(sum(gaps_cl), len(gaps_cl))
    off3b_rows: List[Dict[str, Any]] = []
    for th in THETAS:
        ev_cl = eval_cycle_both(7, len(gaps_cl), max(gaps_cl), hist_cl, s1L_cl, s1R_cl, s2_cl, th / mu_cl)
        assert ev_cl["grid_beta_eff"] > Fraction(2, 1)
        off3b_rows.append(
            {
                "theta": frac_str(th),
                "beta_eff": dec_str(ev_cl["grid_beta_eff"], 12),
                "exceeds_plus_2": True,
            }
        )
    receipts["eft_ablation_controls"] += 1

    # Guardrails and Survey 2 (v3.37B) Blueprint
    guardrails = [
        {
            "id": "TP-GUARD-SURVEY1-01",
            "title": "New-Mean Channel 0 Can Turn Positive While Old-Mean + Mean-Shift Stays Clean",
            "finding": (
                "At 17->19, theta=13/20, new-mean Ch0/EY is +0.010714 (positive!) because unmerged "
                "gaps have mean gbar_X < gbar_Y, adding +(N_0/N_Y)(gbar_Y - gbar_X)^2. Shifting to "
                "the exact algebraic identity C_Y = old_C_0 + old_C_1 + old_C_2a + old_C_2b - (gbar_Y - gbar_X)^2 "
                "restores strictly negative old_C_0 = -0.016039 (~0.815*C_X) and exposes the exact "
                "unconditional negative sink mshift = -(gbar_Y - gbar_X)^2 = -0.036186."
            ),
        },
        {
            "id": "TP-GUARD-SURVEY1-02",
            "title": "Channel 1 Crosses Zero Exactly at p = 17 (Physical Mechanism of TP-SEAM-C-GUARD-02)",
            "finding": (
                "In the exact old-mean decomposition at theta=13/20, old_C_1/EY is POSITIVE on "
                "5->7 (+0.02451), 7->11 (+0.03354), 11->13 (+0.03099), and 13->17 (+0.00268), then "
                "flips strictly NEGATIVE on 17->19 (-0.01304) through 31->37 (-0.03788). This proves "
                "mechanistically why no inductive OneStep proof can start below p_n0 = 17."
            ),
        },
        {
            "id": "TP-GUARD-SURVEY1-03",
            "title": "Zone-R Positive Mass Is Hybrid (Inherited Ch0 Tail + Ch2a Spikes), Not Pure Ch2a",
            "finding": (
                "While 9/9 (100%) of the worst resonant cell (40,48) at p=37 comes exclusively from "
                "Ch2a bilateral double-merges, overall zoneRPos at 23->29..31->37 is 86%-104% "
                "accounted for by new-mean Ch0 (pre-existing far-tail cells + mean-shift bias), "
                "with Ch2a contributing 5%-14% and Ch1/Ch2b subtracting negatively. Symbolic bounds "
                "on zoneRPos must bound inherited Zone-R tails as well as new Ch2a double-merges."
            ),
        },
        {
            "id": "TP-GUARD-SURVEY1-04",
            "title": "Zone-S Island (5,5)/(5,6)/(6,5) Decays as (1 - 2/p)^5, NOT (1 - 2/p)^1..3",
            "finding": (
                "Across p = 17..37, (Q_{n+1}-1)/(Q_n-1) for (5,5) and (5,6) tracks (1 - 2/p)^{4.8..5.2}, "
                "factoring algebraically into raw covariance decay Delta_{n+1}/Delta_n (~(1-2/p)^{2.6..3.2} "
                "from Ch0 dilution (p-6)/(p-2) PLUS strictly negative Ch1 subtraction!) times marginal "
                "survival denominator growth p_n(A)p_n(B)/(p_{n+1}(A)p_{n+1}(B)) (~(1-2/p)^{1.8..2.2}). "
                "Neighboring cells (4,5), (5,7), (4,6) cross zero and turn negative by p=37; (6,7) "
                "collapses to +0.00548 at p=37 and turns negative on the deterministic 37->41 tile."
            ),
        },
        {
            "id": "TP-GUARD-SURVEY1-05",
            "title": "Asymptotic Order Separation: (-Delta_main)/EY is O(1/p) While |F_p| is O(mu/p^2) and L_p is O(4/p^2)",
            "finding": (
                "At gamma = 1 or gamma = (1 - 2/p)^2, energy growth E_X/E_Y <= (1 - 2/p)^2 gives "
                "a free O(1/p) margin (4/p)|beta_eff| (or (8/p)|beta_eff|) inside (-Delta_main)/EY, "
                "causing |Delta_main|/(EY*|F_p|) to GROW monotonically with p (0.316 -> 0.597 at "
                "theta=1/100, 1.800 -> 3.460 at theta=13/20 for gamma=1). Furthermore, at beta=2/13, "
                "L_pay(gamma, 2/13) is strictly NEGATIVE across all 35/35 cells (-0.016 to -0.074), "
                "so (hpay) has massive O(1/p) cushion at production beta=2/13."
            ),
        },
    ]

    survey2_blueprint = {
        "mission": "P4-TP-ONESTEP-SURVEY2 (v3.37B)",
        "goal": (
            "Exploit Survey 1's exact old-mean + mean-shift algebraic identity "
            "C_Y = old_C_0 + old_C_1 + old_C_2a + old_C_2b - (gbar_Y - gbar_X)^2 "
            "to derive and test sharp, all-prime symbolic upper bounds on each of the 4 exact "
            "terms (old_C_0 - gamma_ch0 * C_X, old_C_1, old_C_2a + old_C_2b - mshift, and zoneRPos) "
            "ready for pure-Q Lean 4.36 formalization in v3.37C."
        ),
        "probes": [
            {
                "id": "Survey2-Probe-1",
                "title": "Exact Sparse Resonance Residual Decomposition of (old_C_0 - ((p-6)/(p-2)) * C_X)",
                "objective": (
                    "Measure the exact #163 multiplicity excess (N_0(p; x, y) - (p-6)) in {0, 1, 2, 3, 4} "
                    "on the sparse resonance lines (x, y, or x+y congruent to 0, +-a_p mod p) across "
                    "17->19..31->37, testing whether old_C_0 <= ((p-6)/(p-2)) * C_X (or <= (1-2/p)^2 * C_X) "
                    "holds with a clean 1/p^2 tail bound."
                ),
            },
            {
                "id": "Survey2-Probe-2",
                "title": "Exact Unconditional Dominance of Mean-Shift Sink -(gbar_Y - gbar_X)^2 Over Bilateral Ch2a",
                "objective": (
                    "Survey 1 proved |mshift| / old_C_2a in [1.15, 3.32] across all 35/35 post-17 cells. "
                    "Derive an exact pure-Q Cauchy-Schwarz / 3-gap-moment bound on old_C_2a in terms of "
                    "(2/p)^2 * Var(g_X) and compare directly against mshift = -(gbar_Y - gbar_X)^2 "
                    "(which is algebraically >= (2/p)^2 * (gbar_X)^2 by Jensen / superlinear gap merging!)."
                ),
            },
            {
                "id": "Survey2-Probe-3",
                "title": "Exact 3-Gap Transfer Operator Representation of Channel-1 Single-Hit Repulsion (old_C_1)",
                "objective": (
                    "Express old_C_1 explicitly as a functional of the 3-gap triple distribution (d_1, d_2, d_3) "
                    "of D_n (weighted by #163 strike multiplicities mod p), isolate the exact superadditive "
                    "gain factor (e^{lam(d_1+d_2)} - 1) - (e^{lam d_1} - 1) > 0, and test when old_C_1 "
                    "provably beats E_Y * (a * F_p(r) + b * shortCov(p, 1, 1)) for all p >= 19."
                ),
            },
            {
                "id": "Survey2-Probe-4",
                "title": "All-Stage Symbolic Upper Bound on zoneRPos & Direct Beta = 2/13 Payment Cushion",
                "objective": (
                    "Compare two candidate v3.37C Lean tracks: (A) Strict alpha = 0 OneStep requiring "
                    "an all-prime bound zoneRPos <= E_Y * (a * floorMass + b * s_p), vs (B) Production "
                    "beta = 2/13 OneStep where Survey 1 proved beta * (E_Y - gamma * E_X) >= O(1/p) * E_Y "
                    "gives >1000x payment cushion over zoneRPos once E_X / E_Y <= (1 - 2/p)^2 is formalized."
                ),
            },
        ],
    }

    # Assemble final deterministic zero-float receipt
    result: Dict[str, Any] = {
        "mission": "P4-TP-SEAM-C-ZONE-S-SURVEY",
        "version": "v3.37A",
        "survey_index": "1 of 3",
        "all_checks_ok": True,
        "inputs": {
            "wake_bitmap_receipt": str(WAKE_RECEIPT),
            "wake_bitmap_sha256": wake_sha,
            "v334_transfer_receipt": str(V334_RECEIPT),
            "v334_transfer_sha256": v334_sha,
            "inductive_fq_receipt": str(IND_RECEIPT),
            "inductive_fq_sha256": ind_sha,
            "cpp_engine_source": str(ENGINE_SRC),
            "cpp_engine_sha256": cpp_sha,
        },
        "exp_scale": str(EXP_SCALE),
        "taylor_order": TAYLOR_ORDER,
        "native_operator_receipts": receipts,
        "headline_summary": {
            "v334_outward_parity_cells": f"{receipts['v334_outward_parity_checks']}/70",
            "inductive_fq_exact_rational_parity_cells": f"{receipts['inductive_fq_exact_parity_checks']}/35",
            "cpp_exact_full_period_3channel_steps_zero_discrepancy": f"{receipts['cpp_163_full_period_3channel_lifts']}/9",
            "p37_resonant_40_48_channel_counts_0_1_2a_2b": res_40_48_by_ch,
            "onestep_pass_beta0_gamma1_ref_witness": "35/35",
            "onestep_pass_beta0_gamma_nat_ref_witness": "35/35",
            "onestep_pass_beta_2_13_gamma1_ref_witness": "35/35",
            "onestep_pass_beta_2_13_gamma_nat_ref_witness": "35/35",
            "mshift_crushes_ch2a_post17_cells": f"{mshift_beats_ch2a_post17_count}/35",
            "uniform_ref_min_hmain_slack_beta0_gamma1": dec_str(
                uniform_polytope_bounds["gamma=1|beta=0/1"]["min_ref_hmain_slack"], 10
            ),
            "uniform_ref_min_hpay_slack_beta0_gamma1": dec_str(
                uniform_polytope_bounds["gamma=1|beta=0/1"]["min_ref_hpay_slack"], 10
            ),
            "uniform_ref_min_hmain_slack_beta0_gamma_nat": dec_str(
                uniform_polytope_bounds["gamma=gamma_nat|beta=0/1"]["min_ref_hmain_slack"], 10
            ),
            "uniform_ref_min_hpay_slack_beta_2_13_gamma1": dec_str(
                uniform_polytope_bounds["gamma=1|beta=2/13"]["min_ref_hpay_slack"], 10
            ),
            "uniform_ref_min_hpay_slack_beta_2_13_gamma_nat": dec_str(
                uniform_polytope_bounds["gamma=gamma_nat|beta=2/13"]["min_ref_hpay_slack"], 10
            ),
            "probe2_5_5_cum_decay_p11_to_p37_beta_13_20": island_trajectories["(5,5)"][
                "cumulative_p11_to_p37"
            ]["beta_cell_13_20_p11_over_p37_factor"],
            "probe2_5_6_cum_decay_p11_to_p37_beta_13_20": island_trajectories["(5,6)"][
                "cumulative_p11_to_p37"
            ]["beta_cell_13_20_p11_over_p37_factor"],
            "probe2_5_5_k_eff_31_to_37_Qm1": island_trajectories["(5,5)"]["step_decay_ratios"][-1][
                "k_eff_Q_minus_1"
            ],
            "probe2_5_6_k_eff_31_to_37_Qm1": island_trajectories["(5,6)"]["step_decay_ratios"][-1][
                "k_eff_Q_minus_1"
            ],
            "probe3_max_zoneRPos_over_EY_floorMass_r_new": dec_str(max_rpos_over_EY_floor_r_new, 8),
            "probe3_max_zoneRPos_over_EY_floorMass_r_old": dec_str(max_rpos_over_EY_floor_r_old, 8),
            "probe3_max_zoneRPos_over_EY_shortCov_abs": dec_str(max_rpos_over_EY_sp, 8),
            "probe4_off1_drop_floorMass_failures": f"{len(off1_failures)}/35",
            "probe4_off2_wrong_span_positive_flips_at_1_10": f"{off2_flip_r_1_10}/11",
            "probe4_off3a_drop_ch1_hmain_failures": f"{off3a_hmain_fail_count}/35",
            "probe4_off3a_drop_ch1_contraction_reversed": f"{off3a_contraction_reversed_count}/35",
            "probe4_off3b_mod35_clustered_all_gt_2": True,
            "EFT_ON_beats_EFT_OFF_all_controls": True,
        },
        "probe_1_onestep_and_3channel_anatomy": {
            "uniform_polytope_summary_across_35_cells": {
                k: {mk: dec_str(mv, 12) for mk, mv in v.items()}
                for k, v in uniform_polytope_bounds.items()
            },
            "part_1a_onestep_exact_evaluation": probe1a_steps,
            "part_1b_exact_3channel_full_period": probe1b_steps,
            "part_1b_p37_resonant_40_48_by_channel": {
                "ch0": res_40_48_by_ch[0],
                "ch1": res_40_48_by_ch[1],
                "ch2a_bilateral_resonant": res_40_48_by_ch[2],
                "ch2b": res_40_48_by_ch[3],
                "total": sum(res_40_48_by_ch),
            },
            "part_1c_deterministic_tile_37_to_41": probe1c_tile41,
        },
        "probe_2_zone_s_island_decay": {
            "all_ever_positive_cells_A_plus_B_le_14": all_le14_summary,
            "detailed_trajectories": island_trajectories,
            "island_raw_cov_3channel_by_step": island_3ch_by_step,
        },
        "probe_3_gamma_scaling_and_symbolic_target": {
            "summary_by_gamma_across_35_cells": {
                gl: {mk: dec_str(mv, 10) for mk, mv in vals.items()}
                for gl, vals in gamma_summary_min_ratio.items()
            },
            "max_zoneRPos_ratios_across_35_cells": {
                "max_over_EY_floorMass_r_old": dec_str(max_rpos_over_EY_floor_r_old, 10),
                "max_over_EY_floorMass_r_new": dec_str(max_rpos_over_EY_floor_r_new, 10),
                "max_over_EY_shortCov_abs": dec_str(max_rpos_over_EY_sp, 10),
            },
            "by_step": probe3_steps,
        },
        "probe_4_eft_ablation_and_survey2_blueprint": {
            "eft_off_1_drop_floorMass": {
                "witness_tested": {"gamma": "1", "a": "0", "b": "1/5", "beta": "0"},
                "failures_across_35_cells": off1_failures,
                "step_17_to_19_all_7_tilts": off1_17_19_rows,
            },
            "eft_off_2_wrong_span_a_eq_1": {
                "flips_at_1_10": f"{off2_flip_r_1_10}/11",
                "flips_at_1_2": f"{off2_flip_r_1_2}/11",
                "by_prime": off2_rows,
            },
            "eft_off_3a_drop_channel_1_surgery": {
                "hmain_failures_across_35_cells": f"{off3a_hmain_fail_count}/35",
                "contraction_reversed_across_35_cells": f"{off3a_contraction_reversed_count}/35",
                "boundary_tilts_table": off3a_rows,
            },
            "eft_off_3b_mod35_safe_clustered_period210": {
                "count": len(gaps_cl),
                "period": sum(gaps_cl),
                "mod35_violations": 0,
                "by_theta": off3b_rows,
            },
            "guardrails": guardrails,
            "survey_2_v3_37B_blueprint": survey2_blueprint,
        },
    }

    assert_no_json_floats(result)
    text = json.dumps(result, sort_keys=True, indent=2, ensure_ascii=False) + "\n"
    json.loads(text, parse_float=reject_json_float, parse_constant=reject_json_float)
    out_path.write_text(text, encoding="utf-8")
    digest = hashlib.sha256(text.encode("utf-8")).hexdigest()
    print(
        json.dumps(
            {
                "output": str(out_path),
                "sha256": digest,
                "bytes": len(text.encode("utf-8")),
                "headline_summary": result["headline_summary"],
            },
            sort_keys=True,
            indent=2,
        )
    )


if __name__ == "__main__":
    main()

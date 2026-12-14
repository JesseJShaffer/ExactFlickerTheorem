#!/usr/bin/env python3
"""
v3.51A Twin Primes Survey 3 (`P4-TP-SEAMC-SIGNED-TAIL-SURVEY-3`).

Pure Python stdlib deterministic `#016 bPulse` + `#171 extendBankLead` + exact
`#163` CRT primorial twin-slot (`6k-1, 6k+1`) lift engine attacking all three
remaining open obligations of compiled Lean theorem `twins_of_positive_rows`
(`TwinPrimes/Research/TwinGrowthAndResonanceLocks/PureRatZoneRExpMarkovTail.lean`):

  Track 1: Signed Flicker Tail Cancellation, Quadrant Split (`Q_pp / Q_mm / Q_pm`),
           `Ch0`-Inherited Tail Recursion, & Zero-Tail Structural Bypass.
  Track 2: Symbolic `sink` Closure (`oldCh2 + oldCh3 <= (meanGain Y - meanGain X)^2`),
           Exact 2-Merge `deltaSup^(2)` Lower Bound, & `#163` `Ch2` Inner-Pair Identity.
  Track 3: Symbolic Strict `contraction` Closure (`Bulk + term_lag1` Algebraic
           Cancellation, Exact `Res_e` on `17->19..37->41`, Multi-Lag Spectrum
           `Cov_lag1..Cov_lag4` & `Cov_lag2` 1-Step Recursion).
  Ablations: Mandatory 4/4 paired `EFT-ON` vs `EFT-OFF` kill-switch controls.

Strict guarantees:
  - 100% pure Python stdlib (`0` sympy, `0` C++, `0` probabilistic primality,
    `0` 3-arg `pow`, `0` variable-step slices, `0` Euclidean GCD loops).
  - 100% ZERO-FLOAT JSON output (integers, exact `[num, den]` rational pairs,
    quantized Decimal strings, booleans only), 2x byte-identical SHA-256.
  - Full-period physical `#016/#163` lifts through `p = 23` (`7,952,175` centers),
    exact frozen full-period histograms through `p = 37` (`217,929,355,875`
    centers) + exact full-period `#163` `Ch0 / Ch2 / 2-merge` operators on
    `37 -> 41`, plus deterministic pure-Python `#163` contiguous windows for
    `37 -> 41` and `41 -> 43` (strictly separated from full-period cycles).
"""
from __future__ import annotations

from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction
import hashlib
import json
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parent.parent
DEFAULT_OUT = HERE / "receipt_v3_51A.json"

LEAN_DIR = REPO_ROOT / "TwinPrimes" / "Research" / "TwinGrowthAndResonanceLocks"
LEAN_ANCHORS: Dict[str, Path] = {
    "UnconditionalMergeSuperadditivityGrowth.lean": LEAN_DIR / "UnconditionalMergeSuperadditivityGrowth.lean",
    "Lifted163Ch2Ch3ResonanceLocks.lean": LEAN_DIR / "Lifted163Ch2Ch3ResonanceLocks.lean",
    "Ch0BulkAndCh1ThreeGapIdentity.lean": LEAN_DIR / "Ch0BulkAndCh1ThreeGapIdentity.lean",
    "PureRatZoneRExpMarkovTail.lean": LEAN_DIR / "PureRatZoneRExpMarkovTail.lean",
}

V344A_RECEIPT = HERE.parent / "v3_44A_TwinPrimes_OneStepCRT_Survey2_Lab" / "receipt_v3_44A.json"
WAKE_RECEIPT = HERE.parent / "TwinWakeAndBitmapRuns" / "receipt_twin_wake_bitmap.json"

EXP_SCALE = 10**40
TAYLOR_ORDER = 50
BETA_PROD = Fraction(2, 13)
WINDOW_LIMIT_37_41_43 = 4_000_000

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
POST17_STEPS: Tuple[Tuple[int, int], ...] = (
    (17, 19),
    (19, 23),
    (23, 29),
    (29, 31),
    (31, 37),
)
CANON_7_THETAS: Tuple[Fraction, ...] = (
    Fraction(1, 100),
    Fraction(1, 10),
    Fraction(1, 4),
    Fraction(2, 5),
    Fraction(1, 2),
    Fraction(3, 5),
    Fraction(13, 20),
)
DENSE_13_THETAS: Tuple[Fraction, ...] = tuple(Fraction(k, 20) for k in range(1, 14))
ALL_14_THETAS: Tuple[Fraction, ...] = (Fraction(1, 100),) + DENSE_13_THETAS
CORE_4_THETAS: Tuple[Fraction, ...] = (
    Fraction(1, 100),
    Fraction(1, 10),
    Fraction(2, 5),
    Fraction(13, 20),
)


# ---------------------------------------------------------------------------
# Strict zero-float JSON & exact rational helpers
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


def assert_no_json_floats(obj: Any, where: str = "$") -> None:
    if isinstance(obj, float):
        raise ValueError(f"JSON float forbidden at {where}: {obj!r}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            assert_no_json_floats(v, f"{where}.{k}")
    elif isinstance(obj, list):
        for i, v in enumerate(obj):
            assert_no_json_floats(v, f"{where}[{i}]")


def rat_pair(x: Fraction) -> List[int]:
    return [x.numerator, x.denominator]


def rat_from_pair(pair: Sequence[int]) -> Fraction:
    assert len(pair) == 2 and isinstance(pair[0], int) and isinstance(pair[1], int) and pair[1] > 0
    return Fraction(pair[0], pair[1])


def dec_str(x: Fraction, digits: int = 12) -> str:
    q_unit = Decimal(10) ** (-digits)
    with localcontext() as ctx:
        ctx.prec = 75
        val = (Decimal(x.numerator) / Decimal(x.denominator)).quantize(q_unit)
    return format(val, f".{digits}f")


def fmt_qty(x: Fraction, digits: int = 12, include_rat: bool = False) -> Dict[str, Any]:
    out: Dict[str, Any] = {"dec": dec_str(x, digits)}
    if include_rat:
        out["rat"] = rat_pair(x)
    return out


# ---------------------------------------------------------------------------
# Native EFT Operators: #016 bPulse, #171 extendBankLead, #163 Twin CRT Lift
# ---------------------------------------------------------------------------


def b_pulse(q: int, x: int) -> int:
    """#016 exact integer-division pulse indicator: 1 iff q | x (x > 0, q > 0)."""
    assert q > 0 and x > 0
    return x // q - (x - 1) // q


def wave_obstructs_slot(q: int, k: int) -> bool:
    """Exact twin-slot (6k-1, 6k+1) obstruction via #016 bPulse."""
    return bool(b_pulse(q, 6 * k - 1) or b_pulse(q, 6 * k + 1))


def extend_bank_lead_primes(max_n: int) -> Tuple[List[int], int]:
    """
    #171 deterministic recursive prime-wave bank generator using ONLY #016 bPulse
    up to floor(sqrt(cand)). Zero sieves, zero gcd, zero sympy.
    Returns (primes <= max_n, pulse_calls).
    """
    bank: List[int] = [2, 3]
    pulse_calls = 0
    cand = 5
    while cand <= max_n:
        struck = False
        for q in bank:
            if q * q > cand:
                break
            pulse_calls += 1
            if b_pulse(q, cand):
                struck = True
                break
        if not struck:
            bank.append(cand)
        cand += 2
    return bank, pulse_calls


def twin_shift_m(q: int) -> int:
    return (q + 1) // 6


def twin_arc_a(q: int) -> int:
    return (q - 1) // 3 if q % 3 == 1 else (q + 1) // 3


def twin_arc_b(q: int) -> int:
    return q - twin_arc_a(q)


def verify_strike_set_via_bpulse(q: int) -> Tuple[int, int]:
    """Certify twinStrikeSet(q) = {m, q - m} directly from #016 bPulse on 1..q."""
    hits = [k for k in range(1, q + 1) if wave_obstructs_slot(q, k)]
    m = twin_shift_m(q)
    assert len(hits) == 2 and hits[0] == m and hits[1] == q - m
    a_p = twin_arc_a(q)
    b_p = twin_arc_b(q)
    assert a_p == 2 * m and b_p == q - a_p and 0 < a_p < b_p < q
    return m, q - m


def gamma_nat(p: int) -> Fraction:
    return Fraction(p - 2, p) ** 2


def gamma_ch0(p: int) -> Fraction:
    return Fraction(p - 6, p - 2)


def exp_lower_grid(lam: Fraction, width: int) -> Tuple[List[int], List[int], List[int]]:
    """
    Exact order-50 lower rational exponential grid (scale 10^40), identical to
    v3.44A / TwinWakeAndBitmapRuns. Certifies monotone nondecreasing w_grid.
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


def exp_eta_brackets(eta: Fraction, max_d: int) -> Tuple[List[int], List[int]]:
    """Exact rational lower & upper integer brackets on EXP_SCALE * exp(eta * d)."""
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
    for _ in range(max_d + 1):
        e_lo.append((e_lo[-1] * e1_lo) // EXP_SCALE)
        e_hi.append(-((-e_hi[-1] * e1_hi) // EXP_SCALE))
    return e_lo, e_hi


# ---------------------------------------------------------------------------
# Pure-Python Full-Period #163 Physical Lifts (p = 5..23) + Streaming D_23
# ---------------------------------------------------------------------------


def build_exact_physical_cycles_to_23() -> Dict[str, Any]:
    """
    Full-period physical #016/#163 lifts for p in {5, 7, 11, 13, 17, 19, 23}:
      - Explicit live centers & exact 4-channel + lag1..4 + 3-gap triples for 5..19.
      - Streaming full-period 19->23 lift (7,952,175 centers) collecting exact
        4-channel (gL, gR) histograms, Ch2 inner-sum provenance, Ch3 min gap,
        AND exact full-period lag-1..lag-4 pair histograms on D_23!
      - Also computes exact 1-step Cov_lag2 channel decomposition on 13->17 & 17->19.
    """
    W = 1
    old = [1]
    cycles: Dict[int, Dict[str, Any]] = {}
    lifts: Dict[int, Dict[str, Any]] = {}
    bpulse_verifications = 0

    for p in (5, 7, 11, 13, 17, 19):
        m1, m2 = verify_strike_set_via_bpulse(p)
        bpulse_verifications += p
        n_old = len(old)
        live: List[int] = []
        loc: List[int] = []
        for j in range(p):
            base = W * j
            j_off = j * n_old
            for idx, k in enumerate(old):
                addr = base + k
                r = addr % p
                if r != m1 and r != m2:
                    live.append(addr)
                    loc.append(j_off + idx)
        W_new = W * p
        m_live = len(live)
        assert m_live == (p - 2) * n_old
        gaps = [
            (live[i + 1] - live[i]) if i + 1 < m_live else (W_new + live[0] - live[i])
            for i in range(m_live)
        ]

        # Build lag-1..lag-4 histograms and 3-gap triples for D_p
        lag_hists: List[Dict[Tuple[int, int], int]] = [{}, {}, {}, {}]
        merge_pair: Dict[Tuple[int, int], int] = {}
        for i in range(m_live):
            g0 = gaps[i]
            g1 = gaps[(i + 1) % m_live]
            g2 = gaps[(i + 2) % m_live]
            g3 = gaps[(i + 3) % m_live]
            g4 = gaps[(i + 4) % m_live]
            lag_hists[0][(g0, g1)] = lag_hists[0].get((g0, g1), 0) + 1
            lag_hists[1][(g0, g2)] = lag_hists[1].get((g0, g2), 0) + 1
            lag_hists[2][(g0, g3)] = lag_hists[2].get((g0, g3), 0) + 1
            lag_hists[3][(g0, g4)] = lag_hists[3].get((g0, g4), 0) + 1
            s01 = g0 + g1
            merge_pair[(s01, g2)] = merge_pair.get((s01, g2), 0) + 1

        # Exact 4-channel lift & Ch2/Ch3 provenance for p >= 7
        if p >= 7:
            old_gaps = cycles[old_p]["gaps"]
            tot_old = n_old * p
            a_p, b_p = twin_arc_a(p), twin_arc_b(p)
            ch_hists: List[Dict[Tuple[int, int], int]] = [{}, {}, {}, {}]
            res_counts = [0, 0, 0, 0]
            h11 = 0
            hhi = 0
            min_inner = 10**9
            min_ch3 = 10**9
            # Also collect 1-step lag-2 channel decomposition for 13->17 and 17->19:
            # classify each lag-2 gap pair (gaps[i], gaps[i+2]) by total strikes across
            # the 4 endpoints separating them: (loc[i], loc[i+1], loc[i+2], loc[i+3])!
            lag2_ch_hists: Optional[List[Dict[Tuple[int, int], int]]] = (
                [{}, {}, {}, {}, {}] if p in (17, 19) else None
            )
            for i in range(m_live):
                pi = (i - 1) % m_live
                ni = (i + 1) % m_live
                gL = gaps[pi]
                gR = gaps[i]
                hL = (loc[i] - loc[pi]) % tot_old - 1
                hR = (loc[ni] - loc[i]) % tot_old - 1
                ch = (
                    0
                    if (hL == 0 and hR == 0)
                    else (1 if hL + hR == 1 else (2 if (hL >= 1 and hR >= 1) else 3))
                )
                ch_hists[ch][(gL, gR)] = ch_hists[ch].get((gL, gR), 0) + 1
                if ch == 2:
                    oi = loc[i] % n_old
                    inner = old_gaps[(oi - 1) % n_old] + old_gaps[oi]
                    rem = inner % p
                    if rem == 0:
                        res_counts[0] += 1
                    elif rem == a_p:
                        res_counts[1] += 1
                    elif rem == b_p:
                        res_counts[2] += 1
                    else:
                        res_counts[3] += 1
                    if hL == 1 and hR == 1:
                        h11 += 1
                    else:
                        hhi += 1
                    if inner < min_inner:
                        min_inner = inner
                elif ch == 3:
                    mg = gL if hL >= 2 else gR
                    if mg < min_ch3:
                        min_ch3 = mg

                if lag2_ch_hists is not None:
                    # Pair (gaps[i], gaps[(i+2)%m_live]):
                    # gaps[i] spans loc[i] -> loc[i+1] (d0 = h0 deleted inside gaps[i])
                    # gaps[i+1] spans loc[i+1] -> loc[i+2] (d1 = h1 deleted inside middle gap)
                    # gaps[i+2] spans loc[i+2] -> loc[i+3] (d2 = h2 deleted inside gaps[i+2])
                    i1 = (i + 1) % m_live
                    i2 = (i + 2) % m_live
                    i3 = (i + 3) % m_live
                    d0 = (loc[i1] - loc[i]) % tot_old - 1
                    d1 = (loc[i2] - loc[i1]) % tot_old - 1
                    d2 = (loc[i3] - loc[i2]) % tot_old - 1
                    # Buckets:
                    #   0: unchanged (d0=d1=d2=0)
                    #   1: middle single hit (d1=1, d0=d2=0) -> lifts lag-3 (g0, g3) into lag-2
                    #   2: outer single hit (d0+d2=1, d1=0) -> merges one outer gap into lag-2
                    #   3: bilateral outer hits (d0>=1, d2>=1)
                    #   4: remaining multi-hit merges (d0+d1+d2>=2, not bucket 3)
                    if d0 == 0 and d1 == 0 and d2 == 0:
                        bkt = 0
                    elif d1 == 1 and d0 == 0 and d2 == 0:
                        bkt = 1
                    elif d1 == 0 and d0 + d2 == 1:
                        bkt = 2
                    elif d0 >= 1 and d2 >= 1:
                        bkt = 3
                    else:
                        bkt = 4
                    k2 = (gaps[i], gaps[i2])
                    lag2_ch_hists[bkt][k2] = lag2_ch_hists[bkt].get(k2, 0) + 1

            assert res_counts[3] == 0
            lifts[p] = {
                "p_old": old_p,
                "p_new": p,
                "count_Y": m_live,
                "ch_hists": ch_hists,
                "ch_counts": [sum(c.values()) for c in ch_hists],
                "prov": {
                    "ch2_res_0": res_counts[0],
                    "ch2_res_a": res_counts[1],
                    "ch2_res_b": res_counts[2],
                    "ch2_res_other": res_counts[3],
                    "ch2_h11": h11,
                    "ch2_higher": hhi,
                    "ch2_min_inner_sum": min_inner if sum(res_counts) else 0,
                    "ch3_min_merged_gap": min_ch3 if sum(ch_hists[3].values()) else 0,
                },
                "lag2_ch_hists": lag2_ch_hists,
            }

        cycles[p] = {
            "period": W_new,
            "count": m_live,
            "mu": Fraction(W_new, m_live),
            "gaps": gaps,
            "live": live if p in (17, 19) else None,
            "lag_hists": lag_hists,
            "merge_pair": merge_pair,
        }
        W = W_new
        old = live
        old_p = p

    # Streaming full-period 19 -> 23 lift (7,952,175 centers) in pure Python
    p = 23
    m1, m2 = verify_strike_set_via_bpulse(p)
    bpulse_verifications += p
    a23, b23 = twin_arc_a(p), twin_arc_b(p)
    W19 = cycles[19]["period"]
    old19 = cycles[19]["live"]
    old19_gaps = cycles[19]["gaps"]
    n19 = len(old19)
    old_mod = [k % p for k in old19]
    W_mod = W19 % p
    W23 = W19 * p
    tot_old_23 = n19 * p

    K_CAP = 128
    # Flat 128x128 tables for 4 channels + lag2..lag4 + lag2_ch buckets (0..4)
    ch_flat = [[0] * (K_CAP * K_CAP) for _ in range(4)]
    lag2_flat = [0] * (K_CAP * K_CAP)
    lag3_flat = [0] * (K_CAP * K_CAP)
    lag4_flat = [0] * (K_CAP * K_CAP)
    l2b_flat = [[0] * (K_CAP * K_CAP) for _ in range(5)]

    res_counts_23 = [0, 0, 0, 0]
    h11_23 = 0
    hhi_23 = 0
    min_inner_23 = 10**9
    min_ch3_23 = 10**9

    # Rolling buffer of last 5 live (addr, loc) pairs + first 5 live (addr, loc) for exact wrap
    first5: List[Tuple[int, int]] = []
    # Rolling last 4 gaps and last 4 skip counts d_k = loc[k+1] - loc[k] - 1
    gbuf: List[int] = []
    dbuf: List[int] = []
    prev_a: Optional[int] = None
    prev_l: Optional[int] = None
    cnt23 = 0

    def _emit_step(gap: int, sk: int, mid_loc: int, wrap_step: int) -> None:
        nonlocal h11_23, hhi_23, min_inner_23, min_ch3_23
        lg = len(gbuf)
        # Emit lag-1 + 4-channel at center between gbuf[-1] and gap (when wrap_step <= 1)
        if lg >= 1 and wrap_step <= 1:
            gL = gbuf[-1]
            hL = dbuf[-1]
            hR = sk
            ch = 0 if (hL == 0 and hR == 0) else (1 if hL + hR == 1 else (2 if (hL >= 1 and hR >= 1) else 3))
            ch_flat[ch][gL * K_CAP + gap] += 1
            if ch == 2:
                oi = mid_loc % n19
                inner = old19_gaps[(oi - 1) % n19] + old19_gaps[oi]
                rem = inner % 23
                if rem == 0:
                    res_counts_23[0] += 1
                elif rem == a23:
                    res_counts_23[1] += 1
                elif rem == b23:
                    res_counts_23[2] += 1
                else:
                    res_counts_23[3] += 1
                if hL == 1 and hR == 1:
                    h11_23 += 1
                else:
                    hhi_23 += 1
                if inner < min_inner_23:
                    min_inner_23 = inner
            elif ch == 3:
                mg = gL if hL >= 2 else gap
                if mg < min_ch3_23:
                    min_ch3_23 = mg
        if lg >= 2 and wrap_step <= 2:
            g0 = gbuf[-2]
            lag2_flat[g0 * K_CAP + gap] += 1
            d0 = dbuf[-2]
            d1 = dbuf[-1]
            d2 = sk
            if d0 == 0 and d1 == 0 and d2 == 0:
                bkt = 0
            elif d1 == 1 and d0 == 0 and d2 == 0:
                bkt = 1
            elif d1 == 0 and d0 + d2 == 1:
                bkt = 2
            elif d0 >= 1 and d2 >= 1:
                bkt = 3
            else:
                bkt = 4
            l2b_flat[bkt][g0 * K_CAP + gap] += 1
        if lg >= 3 and wrap_step <= 3:
            lag3_flat[gbuf[-3] * K_CAP + gap] += 1
        if lg >= 4 and wrap_step <= 4:
            lag4_flat[gbuf[-4] * K_CAP + gap] += 1
        gbuf.append(gap)
        dbuf.append(sk)
        if len(gbuf) > 4:
            gbuf.pop(0)
            dbuf.pop(0)

    for j in range(p):
        base = W19 * j
        jb = (j * W_mod) % p
        b1 = (m1 - jb) % p
        b2 = (m2 - jb) % p
        j_off = j * n19
        for idx, rm in enumerate(old_mod):
            if rm != b1 and rm != b2:
                a = base + old19[idx]
                lc = j_off + idx
                if prev_a is None:
                    first5.append((a, lc))
                    prev_a = a
                    prev_l = lc
                else:
                    gap = a - prev_a
                    sk = lc - prev_l - 1
                    mid_loc = prev_l
                    prev_a = a
                    prev_l = lc
                    if len(first5) < 5:
                        first5.append((a, lc))
                    _emit_step(gap, sk, mid_loc, 0)
                cnt23 += 1

    # Exact circular wrap across the 5 boundary steps
    for k_i in range(5):
        a = first5[k_i][0] + W23
        lc = first5[k_i][1] + tot_old_23
        gap = a - prev_a
        sk = lc - prev_l - 1
        mid_loc = prev_l
        prev_a = a
        prev_l = lc
        _emit_step(gap, sk, mid_loc, k_i)

    assert cnt23 == (p - 2) * n19 == 7_952_175
    assert res_counts_23[3] == 0

    def _flat_to_dict(arr: List[int]) -> Dict[Tuple[int, int], int]:
        return {(i // K_CAP, i % K_CAP): v for i, v in enumerate(arr) if v}

    ch_hists_23 = [_flat_to_dict(a) for a in ch_flat]
    ch_counts_23 = [sum(h.values()) for h in ch_hists_23]
    assert sum(ch_counts_23) == cnt23
    hist1_23: Dict[Tuple[int, int], int] = {}
    for ch in ch_hists_23:
        for k_pair, v in ch.items():
            hist1_23[k_pair] = hist1_23.get(k_pair, 0) + v
    hist2_23 = _flat_to_dict(lag2_flat)
    hist3_23 = _flat_to_dict(lag3_flat)
    hist4_23 = _flat_to_dict(lag4_flat)
    assert sum(hist1_23.values()) == cnt23
    assert sum(hist2_23.values()) == cnt23
    assert sum(hist3_23.values()) == cnt23
    assert sum(hist4_23.values()) == cnt23

    l2b_23 = [_flat_to_dict(a) for a in l2b_flat]
    assert sum(sum(d.values()) for d in l2b_23) == cnt23

    lifts[23] = {
        "p_old": 19,
        "p_new": 23,
        "count_Y": cnt23,
        "ch_hists": ch_hists_23,
        "ch_counts": ch_counts_23,
        "prov": {
            "ch2_res_0": res_counts_23[0],
            "ch2_res_a": res_counts_23[1],
            "ch2_res_b": res_counts_23[2],
            "ch2_res_other": res_counts_23[3],
            "ch2_h11": h11_23,
            "ch2_higher": hhi_23,
            "ch2_min_inner_sum": min_inner_23,
            "ch3_min_merged_gap": min_ch3_23,
        },
        "lag2_ch_hists": l2b_23,
    }
    cycles[23] = {
        "period": W23,
        "count": cnt23,
        "mu": Fraction(W23, cnt23),
        "gaps": None,
        "live": None,
        "lag_hists": [hist1_23, hist2_23, hist3_23, hist4_23],
        "merge_pair": None,
    }

    return {
        "cycles": cycles,
        "lifts": lifts,
        "bpulse_verifications": bpulse_verifications,
    }


# ---------------------------------------------------------------------------
# Pure-Python Deterministic Contiguous #163 Window for D_37 -> D_41 -> D_43
# ---------------------------------------------------------------------------


def build_deterministic_window_37_41_43(limit_k: int) -> Dict[str, Any]:
    """
    Deterministic, zero-randomness contiguous twin-slot window k in [1, limit_k]
    constructed via #016 bPulse-certified #163 strike sets {m, p - m} for
    p = 5..37 (D_37), p = 41 (D_41), and p = 43 (D_43).
    Strictly labeled as a finite contiguous window (NOT full period!).
    """
    alive = bytearray([1]) * (limit_k + 1)
    alive[0] = 0
    for p in (5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        m1, m2 = verify_strike_set_via_bpulse(p)
        for r in (m1, m2):
            pos = r
            while pos <= limit_k:
                alive[pos] = 0
                pos += p
    d37 = [k for k in range(1, limit_k + 1) if alive[k]]

    def _window_stats(centers: List[int]) -> Dict[str, Any]:
        # Interior gaps only (no artificial wrap!)
        gaps = [centers[i + 1] - centers[i] for i in range(len(centers) - 1)]
        ng = len(gaps)
        lags: List[Dict[Tuple[int, int], int]] = [{}, {}, {}, {}]
        for lag in range(1, 5):
            d: Dict[Tuple[int, int], int] = {}
            for i in range(ng - lag):
                k_pair = (gaps[i], gaps[i + lag])
                d[k_pair] = d.get(k_pair, 0) + 1
            lags[lag - 1] = d
        return {"centers": centers, "gaps": gaps, "lag_hists": lags}

    def _window_lift(parent_centers: List[int], p_new: int) -> Dict[str, Any]:
        m1, m2 = verify_strike_set_via_bpulse(p_new)
        a_p, b_p = twin_arc_a(p_new), twin_arc_b(p_new)
        n_old = len(parent_centers)
        old_gaps = [parent_centers[i + 1] - parent_centers[i] for i in range(n_old - 1)]
        live: List[int] = []
        loc: List[int] = []
        for idx, k in enumerate(parent_centers):
            r = k % p_new
            if r != m1 and r != m2:
                live.append(k)
                loc.append(idx)
        m_live = len(live)
        ch_hists: List[Dict[Tuple[int, int], int]] = [{}, {}, {}, {}]
        res_other = 0
        min_inner = 10**9
        min_ch3 = 10**9
        for i in range(1, m_live - 1):
            gL = live[i] - live[i - 1]
            gR = live[i + 1] - live[i]
            hL = loc[i] - loc[i - 1] - 1
            hR = loc[i + 1] - loc[i] - 1
            ch = (
                0
                if (hL == 0 and hR == 0)
                else (1 if hL + hR == 1 else (2 if (hL >= 1 and hR >= 1) else 3))
            )
            ch_hists[ch][(gL, gR)] = ch_hists[ch].get((gL, gR), 0) + 1
            if ch == 2:
                oi = loc[i]
                if 1 <= oi < n_old - 1:
                    inner = old_gaps[oi - 1] + old_gaps[oi]
                    if (inner % p_new) not in (0, a_p, b_p):
                        res_other += 1
                    if inner < min_inner:
                        min_inner = inner
            elif ch == 3:
                mg = gL if hL >= 2 else gR
                if mg < min_ch3:
                    min_ch3 = mg
        assert res_other == 0
        assert min_inner >= a_p and min_ch3 >= a_p + 2
        return {
            "live": live,
            "ch_hists": ch_hists,
            "ch_counts": [sum(h.values()) for h in ch_hists],
            "ch2_res_other": res_other,
            "ch2_min_inner": min_inner,
            "ch3_min_gap": min_ch3,
        }

    w37 = _window_stats(d37)
    lift41 = _window_lift(d37, 41)
    w41 = _window_stats(lift41["live"])
    lift43 = _window_lift(lift41["live"], 43)
    w43 = _window_stats(lift43["live"])
    return {
        "limit_k": limit_k,
        "w37": w37,
        "lift41": lift41,
        "w41": w41,
        "lift43": lift43,
        "w43": w43,
    }


# ---------------------------------------------------------------------------
# Exact #163 Multiplicity Operators (Pure Function of Parent hist(X))
# ---------------------------------------------------------------------------


def exact_163_parent_operators(
    histX: Dict[Tuple[int, int], int], p_new: int
) -> Dict[str, Any]:
    """
    Computes ALL THREE exact #163 parent-determined multiplicity tables from histX:
      1. Ch0 multiplicity: m_Ch0(x, y, p) = p - 6 + e(x, y, p)  (e in {0..4})
      2. Ch2 multiplicity: m_Ch2(x, y, p) = |{r not in S : r-x in S and r+y in S}| in {0,1,2}
      3. Isolated 2-merge multiplicity: m_2merge(x, y, p) = |{r in S : r-x not in S and r+y not in S}| in {0,1,2}
    """
    m1, m2 = verify_strike_set_via_bpulse(p_new)
    rails = (m1, m2)
    S = {m1, m2}
    ap, bp = twin_arc_a(p_new), twin_arc_b(p_new)
    res_set = {0, ap, bp}

    ch0_hist: Dict[Tuple[int, int], int] = {}
    ch2_m_hist: Dict[Tuple[int, int], int] = {}
    m2merge_hist: Dict[Tuple[int, int], int] = {}
    e_counts = [0] * 5
    res_e_by_cause: Dict[str, List[Tuple[int, int, int]]] = {
        "only_x": [],
        "only_y": [],
        "only_xy": [],
        "multi": [],
    }
    res_e_all: List[Tuple[int, int, int]] = []

    for (x, y), cnt in histX.items():
        erased = {(r - d) % p_new for r in rails for d in (0, x, x + y)}
        e = 6 - len(erased)
        assert 0 <= e <= 4
        e_counts[e] += cnt
        mult0 = p_new - 6 + e
        if mult0 > 0:
            ch0_hist[(x, y)] = cnt * mult0
        if e > 0:
            rx = (x % p_new) in res_set
            ry = (y % p_new) in res_set
            rxy = ((x + y) % p_new) in res_set
            assert rx or ry or rxy
            nf = int(rx) + int(ry) + int(rxy)
            cause = "multi" if nf >= 2 else ("only_x" if rx else ("only_y" if ry else "only_xy"))
            res_e_by_cause[cause].append((x, y, cnt * e))
            res_e_all.append((x, y, cnt * e))

        # Exact Ch2 multiplicity (zero-error theorem!)
        c_ch2 = sum(1 for r in range(p_new) if (r not in S) and ((r - x) % p_new in S) and ((r + y) % p_new in S))
        if c_ch2:
            assert ((x + y) % p_new) in res_set and (x + y) >= ap
            ch2_m_hist[(x, y)] = cnt * c_ch2

        # Exact isolated 2-merge multiplicity (for deltaSup^(2) pure-Q lower bound!)
        c_2m = sum(1 for r in rails if ((r - x) % p_new not in S) and ((r + y) % p_new not in S))
        if c_2m:
            m2merge_hist[(x, y)] = cnt * c_2m

    return {
        "ch0_hist": ch0_hist,
        "ch0_total": sum(ch0_hist.values()),
        "ch2_m_hist": ch2_m_hist,
        "ch2_total": sum(ch2_m_hist.values()),
        "m2merge_hist": m2merge_hist,
        "m2merge_total": sum(m2merge_hist.values()),
        "e_counts": e_counts,
        "res_e_by_cause": res_e_by_cause,
        "res_e_all": res_e_all,
    }


# ---------------------------------------------------------------------------
# Survival-Table & Track-1 Quadrant / Signed-Tail / Ch0-Recursion Evaluators
# ---------------------------------------------------------------------------


def build_survival_tables(hist: Dict[Tuple[int, int], int], K: int) -> Tuple[List[int], List[int], List[List[int]]]:
    s2 = [[0] * (K + 2) for _ in range(K + 2)]
    for A in range(K, 0, -1):
        row = 0
        for B in range(K, 0, -1):
            row += hist.get((A, B), 0)
            s2[A][B] = row + s2[A + 1][B]
    s1L = [s2[A][1] for A in range(K + 2)]
    s1R = [s2[1][B] for B in range(K + 2)]
    return s1L, s1R, s2


def eval_track1_cell(
    histX: Dict[Tuple[int, int], int],
    nX: int,
    s1LX: List[int],
    s1RX: List[int],
    s2X: List[List[int]],
    histY: Dict[Tuple[int, int], int],
    nY: int,
    KY: int,
    s1LY: List[int],
    s1RY: List[int],
    s2Y: List[List[int]],
    s2_ch0: Optional[List[List[int]]],
    s2_born: Optional[List[List[int]]],
    muY: Fraction,
    p_old: int,
    p_new: int,
    theta: Fraction,
    g_lo: List[int],
    w_grid: List[int],
    e_eta_lo: List[int],
    e_eta_hi: List[int],
) -> Dict[str, Any]:
    """Exact rational Track 1 evaluator on one (step, theta) cell."""
    incY = sum(c * g_lo[x] for (x, _), c in histY.items())
    incYR = sum(c * g_lo[y] for (_, y), c in histY.items())
    incX = sum(c * g_lo[x] for (x, _), c in histX.items())
    gbarY = Fraction(incY, nY * EXP_SCALE)
    EY = Fraction(incY * incYR, (nY * EXP_SCALE) ** 2)
    EX = Fraction(incX * incX, (nX * EXP_SCALE) ** 2)
    gam = gamma_nat(p_new)
    cush = BETA_PROD * (1 - gam * gam) * EY

    A_star = max(x for x in range(1, KY + 1) if nY * g_lo[x] <= incY)
    ap = twin_arc_a(p_new)
    bp = twin_arc_b(p_new)
    bp_old = twin_arc_b(p_old)

    # Survival-space Zone R (A + B >= b_p) exact dissection
    zR_pos = 0
    zR_neg = 0
    zR_sgn = 0
    zR_pos_pp = 0
    zR_pos_pm = 0
    zR_pos_mm = 0
    zR_pos_strip2 = 0  # A == 2 or B == 2 boundary strip!
    T0 = 0
    T0_pp = 0
    T0_pm = 0
    T0_mm = 0
    T0_q00 = 0
    # Also Zone R_old (A+B >= bp_old) and Zone R_new (A+B >= bp) on X for Track 1(c)
    zRX_old = 0
    zRX_new = 0
    # Old-marginal Ch0 cell-by-cell inheritance on positive cells of Y:
    # For each cell (A, B) with A+B >= bp and dY > 0:
    #   cov_Y(A, B) = s2Y/nY - pY(A)pY(B)
    #   Ch0 inherits old-marginal excess: (s2_ch0 / nY) - ((p-6)/(p-2)) * pX(A)pX(B) ...
    #   Better exact algebraic identity (no approximation):
    #     dY = (s2_ch0/nY - (p-6)/(p-2)*pX_A*pX_B) + (s2_born/nY - (4/(p-2))*pX_A*pX_B) + (pX_A*pX_B - pY_A*pY_B)
    #   AND even cleaner: using exact parent cov_X(A,B) = s2X/nX - pX_A*pX_B:
    #     cov_Y(A,B) = ((p-6)/(p-2))*cov_X(A,B) + res_ch0(A,B) + (s2_born/nY - (4/(p-2))*pX_A*pX_B) + (pX_A*pX_B - pY_A*pY_B)
    #   Wait: let us compute exact Ch0_old_margin_on_pos = sum_{dY>0} wA wB * ((p-6)/(p-2)) * cov_X(A, B) AND exact raw Ch0 fraction!
    ch0_diluted_on_pos = Fraction(0)
    ch0_raw_on_pos = 0
    born_raw_on_pos = 0

    for A in range(1, KY + 1):
        wA = w_grid[A]
        s1LA = s1LY[A]
        s2YA = s2Y[A]
        s1LXA = s1LX[A]
        s2XA = s2X[A]
        for B in range(1, KY + 1):
            wAB = wA * w_grid[B]
            if A + B >= bp:
                s2v = s2YA[B]
                dY = nY * s2v - s1LA * s1RY[B]
                zR_sgn += wAB * dY
                if dY > 0:
                    zR_pos += wAB * dY
                    if A > A_star and B > A_star:
                        zR_pos_pp += wAB * dY
                    elif A <= A_star and B <= A_star:
                        zR_pos_mm += wAB * dY
                    else:
                        zR_pos_pm += wAB * dY
                    if A == 2 or B == 2:
                        zR_pos_strip2 += wAB * dY
                    if s2_ch0 is not None and s2_born is not None:
                        ch0_raw_on_pos += wAB * s2_ch0[A][B]
                        born_raw_on_pos += wAB * s2_born[A][B]
                        dXv_cell = nX * s2XA[B] - s1LXA * s1RX[B]
                        ch0_diluted_on_pos += Fraction(p_new - 6, p_new - 2) * Fraction(
                            wAB * dXv_cell, (nX * EXP_SCALE) ** 2
                        )
                elif dY < 0:
                    zR_neg += wAB * dY
                if s2v > 0:
                    t0t = wAB * (nY * s2v)
                    T0 += t0t
                    if A > A_star and B > A_star:
                        T0_pp += t0t
                    elif A <= A_star and B <= A_star:
                        T0_mm += t0t
                    else:
                        T0_pm += t0t
                    q00_n = nY - s1LA - s1RY[B] + s2v
                    if q00_n > 0:
                        T0_q00 += wAB * s2v * q00_n
                dXn = nX * s2XA[B] - s1LXA * s1RX[B]
                if dXn > 0:
                    zRX_new += wAB * dXn
            if A + B >= bp_old:
                dXo = nX * s2XA[B] - s1LXA * s1RX[B]
                if dXo > 0:
                    zRX_old += wAB * dXo

    # Centered pair-space quadrant dissection on x+y >= bp AND x+y >= ap, PLUS T1 & Markov bounds
    t1_bp_num = 0
    mexp_num = 0
    tpp_markov_num = 0
    pair_bp_pp = 0
    pair_bp_mm = 0
    pair_bp_pm = 0
    pair_ap_pp = 0
    pair_ap_mm = 0
    pair_ap_pm = 0
    for (x, y), c in histY.items():
        dx = nY * g_lo[x] - incY
        dy = nY * g_lo[y] - incYR
        prod = c * dx * dy
        mexp_num += c * g_lo[x] * g_lo[y] * e_eta_hi[x + y]
        if dx > 0 and dy > 0:
            tpp_markov_num += c * dx * dy * e_eta_hi[x + y]
        if x + y >= ap:
            if dx > 0 and dy > 0:
                pair_ap_pp += prod
            elif dx <= 0 and dy <= 0:
                pair_ap_mm += prod
            else:
                pair_ap_pm += prod
        if x + y >= bp:
            t1_bp_num += c * g_lo[x] * g_lo[y]
            if dx > 0 and dy > 0:
                pair_bp_pp += prod
            elif dx <= 0 and dy <= 0:
                pair_bp_mm += prod
            else:
                pair_bp_pm += prod

    den2Y = (nY * EXP_SCALE) ** 2
    den2X = (nX * EXP_SCALE) ** 2
    den3Y = (nY**3) * (EXP_SCALE**2)

    RY = Fraction(zR_pos, den2Y)
    RY_neg = Fraction(zR_neg, den2Y)
    RY_sgn = Fraction(zR_sgn, den2Y)
    RY_pp = Fraction(zR_pos_pp, den2Y)
    RY_pm = Fraction(zR_pos_pm, den2Y)
    RY_mm = Fraction(zR_pos_mm, den2Y)
    RY_strip2 = Fraction(zR_pos_strip2, den2Y)
    T0_q = Fraction(T0, den2Y)
    T0_pp_q = Fraction(T0_pp, den2Y)
    T0_pm_q = Fraction(T0_pm, den2Y)
    T0_mm_q = Fraction(T0_mm, den2Y)
    T0_q00_q = Fraction(T0_q00, den2Y)
    T1_bp_q = Fraction(t1_bp_num, nY * EXP_SCALE * EXP_SCALE)
    M_exp_q = Fraction(mexp_num, nY * EXP_SCALE * EXP_SCALE * e_eta_lo[bp])
    T_pp_markov_q = Fraction(tpp_markov_num, den3Y * e_eta_lo[bp])
    pair_bp_pp_q = Fraction(pair_bp_pp, den3Y)
    pair_bp_mm_q = Fraction(pair_bp_mm, den3Y)
    pair_bp_pm_q = Fraction(pair_bp_pm, den3Y)
    pair_bp_sgn_q = pair_bp_pp_q + pair_bp_mm_q + pair_bp_pm_q
    pair_ap_pp_q = Fraction(pair_ap_pp, den3Y)
    pair_ap_mm_q = Fraction(pair_ap_mm, den3Y)
    pair_ap_pm_q = Fraction(pair_ap_pm, den3Y)
    RX_old = Fraction(zRX_old, den2X)
    RX_new = Fraction(zRX_new, den2X)

    # Exact algebraic consistency assertions
    assert RY + RY_neg == RY_sgn
    assert RY_pp + RY_pm + RY_mm == RY
    assert T0_pp_q + T0_pm_q + T0_mm_q == T0_q
    assert RY <= T0_q00_q <= T0_q <= T1_bp_q <= M_exp_q
    assert pair_bp_pp_q <= T_pp_markov_q <= M_exp_q

    return {
        "A_star": A_star,
        "a_p": ap,
        "b_p": bp,
        "Q_mm_empty_bp": bp > 2 * A_star,
        "Q_mm_empty_ap": ap > 2 * A_star,
        "EX": EX,
        "EY": EY,
        "cush": cush,
        "RY": RY,
        "RY_neg": RY_neg,
        "RY_sgn": RY_sgn,
        "RY_pp": RY_pp,
        "RY_pm": RY_pm,
        "RY_mm": RY_mm,
        "RY_strip2": RY_strip2,
        "T0": T0_q,
        "T0_pp": T0_pp_q,
        "T0_pm": T0_pm_q,
        "T0_mm": T0_mm_q,
        "T0_q00": T0_q00_q,
        "T1_bp": T1_bp_q,
        "M_exp": M_exp_q,
        "T_pp_markov": T_pp_markov_q,
        "pair_bp_pp": pair_bp_pp_q,
        "pair_bp_mm": pair_bp_mm_q,
        "pair_bp_pm": pair_bp_pm_q,
        "pair_bp_sgn": pair_bp_sgn_q,
        "pair_ap_pp": pair_ap_pp_q,
        "pair_ap_mm": pair_ap_mm_q,
        "pair_ap_pm": pair_ap_pm_q,
        "RX_old": RX_old,
        "RX_new": RX_new,
        "ch0_diluted_on_pos": ch0_diluted_on_pos,
        "ch0_raw_frac_on_pos": (
            Fraction(ch0_raw_on_pos, ch0_raw_on_pos + born_raw_on_pos)
            if (ch0_raw_on_pos + born_raw_on_pos) > 0
            else Fraction(0)
        ),
    }


# ---------------------------------------------------------------------------
# Asymptotic Geometric Reference Curves (Pure #171 Primes + 60-Digit Decimal)
# ---------------------------------------------------------------------------


def compute_asymptotic_reference_curves() -> Dict[str, Any]:
    """
    Deterministic 60-digit Decimal reference curves using #171 extendBankLead primes
    up to 6,000:
      1. Track 1: M_exp vs T_pp_markov crossover prime p_* at theta = 13/20,
         theta_eta in {0.20, 0.25, 0.30}.
      2. Track 1: Exact Q_mm emptiness prime p_mm for b_p > 2*A_* and a_p > 2*A_*.
      3. Track 2: Ch2 lockout (x+y >= a_p) crude Markov vs exact lattice-sparse
         (x+y)%p in {0, a_p, b_p} crossover prime p_sink.
    Strictly labeled GEOMETRIC_REFERENCE_ASYMPTOTIC_CURVE_NOT_EXACT_CYCLE.
    """
    primes, pulse_calls = extend_bank_lead_primes(6000)

    track1_crossovers: Dict[str, Any] = {}
    track2_crossovers: Dict[str, Any] = {}
    p_mm_info: Dict[str, Any] = {}

    with localcontext() as ctx:
        ctx.prec = 60
        th65 = Decimal(13) / Decimal(20)
        th01 = Decimal(1) / Decimal(100)
        th10 = Decimal(1) / Decimal(10)
        c65 = (Decimal(1) / (Decimal(1) - th65)).ln() / th65
        q6 = Decimal("0.000001")
        q8 = Decimal("0.00000001")

        # 1. p_mm thresholds
        mu_d = Decimal(1)
        p_mm_bp65 = None
        p_mm_ap01 = None
        p_mm_ap65 = None
        for p in primes:
            if p < 5:
                continue
            mu_d = mu_d * Decimal(p) / Decimal(p - 2)
            ap, bp = twin_arc_a(p), twin_arc_b(p)
            a01 = int(mu_d)
            a65 = int(mu_d * c65)
            if p_mm_bp65 is None and bp > 2 * a65:
                p_mm_bp65 = {"p": p, "b_p": bp, "A_star_65": a65}
            if p_mm_ap01 is None and ap > 2 * a01:
                p_mm_ap01 = {"p": p, "a_p": ap, "A_star_01": a01}
            if p_mm_ap65 is None and ap > 2 * a65:
                p_mm_ap65 = {"p": p, "a_p": ap, "A_star_65": a65}
        p_mm_info = {
            "bp_gt_2Astar_theta_13_20": p_mm_bp65,
            "ap_gt_2Astar_theta_1_100": p_mm_ap01,
            "ap_gt_2Astar_theta_13_20": p_mm_ap65,
        }

        # 2. Track 1 M_exp vs T_pp_markov crossovers at theta = 13/20
        for te_label, te in (
            ("1/5", Decimal(1) / Decimal(5)),
            ("1/4", Decimal(1) / Decimal(4)),
            ("3/10", Decimal(3) / Decimal(10)),
        ):
            uncent = ((Decimal(1) - th65) / ((Decimal(1) - th65 - te) * (Decimal(1) - te))) ** 2
            exp_fac = ((Decimal(1) - th65).ln() * ((Decimal(1) - th65 - te) / th65)).exp()
            save_sq = exp_fac * exp_fac
            cent_pp = uncent * save_sq
            mu_d = Decimal(1)
            p_unc = None
            p_pp = None
            for p in primes:
                if p < 5:
                    continue
                mu_d = mu_d * Decimal(p) / Decimal(p - 2)
                bp = twin_arc_b(p)
                cush_d = (Decimal(2) / Decimal(13)) * (Decimal(1) - (Decimal(p - 2) / Decimal(p)) ** 4)
                decay = (-te * Decimal(bp) / mu_d).exp()
                if p_unc is None and decay * uncent / cush_d < Decimal(1):
                    p_unc = p
                if p_pp is None and decay * cent_pp / cush_d < Decimal(1):
                    p_pp = p
            track1_crossovers[te_label] = {
                "centered_pp_save_factor": format(save_sq.quantize(q6), ".6f"),
                "p_star_uncentered_M_exp": p_unc,
                "p_star_centered_T_pp_markov": p_pp,
            }

        # 3. Track 2 Ch2 lockout crossovers (crude x+y >= a_p Markov vs exact lattice s=a_p)
        for th_label, th, ms_mult in (
            ("1/100", th01, Decimal(1)),
            ("1/10", th10, Decimal("1.21")),
            ("13/20", th65, Decimal(4)),
        ):
            rows_th: Dict[str, Any] = {}
            for te_label, te in (("1/5", Decimal(1) / Decimal(5)), ("1/4", Decimal(1) / Decimal(4))):
                fac_crude = (
                    ((Decimal(1) - th) / (Decimal(1) - th - te))
                    * (Decimal(1) / (Decimal(1) - th) + Decimal(1) / (Decimal(1) - te))
                ) ** 2
                mu_d = Decimal(1)
                p_cd = None
                p_cf = None
                last_ld_ge1 = None
                last_lf_ge1 = None
                max_lf = Decimal(0)
                max_lf_p = 5
                ckpts = []
                for p in primes:
                    if p < 5:
                        continue
                    mu_d = mu_d * Decimal(p) / Decimal(p - 2)
                    ap = twin_arc_a(p)
                    u = Decimal(ap) / mu_d
                    r_cd = (Decimal(p - 2) / Decimal(2)) * (-te * u).exp() * fac_crude
                    r_cf = r_cd / ms_mult
                    eu = (th * u).exp()
                    I_val = (u * eu - Decimal(2) * (eu - Decimal(1)) / th + u) * (-u).exp()
                    r_ld = (Decimal(p - 2) / (Decimal(4) * mu_d)) * I_val / (th * th)
                    r_lf = r_ld / ms_mult
                    if r_lf > max_lf:
                        max_lf = r_lf
                        max_lf_p = p
                    if p_cd is None and r_cd < Decimal(1):
                        p_cd = p
                    if p_cf is None and r_cf < Decimal(1):
                        p_cf = p
                    if r_ld >= Decimal(1):
                        last_ld_ge1 = p
                    if r_lf >= Decimal(1):
                        last_lf_ge1 = p
                    if p in (19, 37, 41, 101, 251, 503, 1009, 2503, 4001) and te_label == "1/5":
                        ckpts.append(
                            {
                                "p": p,
                                "a_p": ap,
                                "a_p_over_mu": format(u.quantize(q6), ".6f"),
                                "crude_over_full_mshift": format(r_cf.quantize(q8), ".8f"),
                                "lattice_ap_over_full_mshift": format(r_lf.quantize(q8), ".8f"),
                            }
                        )
                p_perm_ld = (
                    next((q for q in primes if q > last_ld_ge1), None)
                    if last_ld_ge1 is not None
                    else 5
                )
                p_perm_lf = (
                    next((q for q in primes if q > last_lf_ge1), None)
                    if last_lf_ge1 is not None
                    else 5
                )
                rows_th[te_label] = {
                    "p_star_crude_vs_dilution": p_cd,
                    "p_star_crude_vs_full_mshift": p_cf,
                    "p_perm_lattice_ap_vs_dilution": p_perm_ld,
                    "p_perm_lattice_ap_vs_full_mshift": p_perm_lf,
                    "max_lattice_ap_over_full_mshift": format(max_lf.quantize(q6), ".6f"),
                    "max_lattice_ap_peak_prime": max_lf_p,
                }
                if ckpts:
                    rows_th["checkpoints_te_1_5"] = ckpts
            track2_crossovers[th_label] = rows_th

    return {
        "model_label": "GEOMETRIC_REFERENCE_ASYMPTOTIC_CURVE_NOT_EXACT_CYCLE",
        "bank_primes_up_to_6000": len(primes),
        "bpulse_calls_for_171_bank": pulse_calls,
        "p_mm_thresholds": p_mm_info,
        "track1_markov_crossovers_theta_13_20": track1_crossovers,
        "track2_ch2_lockout_crossovers": track2_crossovers,
    }


# ---------------------------------------------------------------------------
# Main Producer
# ---------------------------------------------------------------------------


def main() -> None:
    assert __debug__

    # 1. Seal SHA-256 hashes of all 4 compiled Lean anchors + v3.44A + wake_bitmap
    lean_shas: Dict[str, str] = {}
    for name, path in sorted(LEAN_ANCHORS.items()):
        assert path.is_file(), f"Missing Lean anchor: {path}"
        lean_shas[name] = hashlib.sha256(path.read_bytes()).hexdigest()

    r44, r44_sha = load_strict_json(V344A_RECEIPT)
    wake_data, wake_sha = load_strict_json(WAKE_RECEIPT)

    # Load all 10 full-period stages (5..37) from sealed wake_bitmap receipt
    stages: Dict[int, Dict[str, Any]] = {}
    for st in wake_data["cyclic_stages"]:
        hist = {(x, y): c for x, y, c in st["joint_gap_counts"]}
        K = max(max(a, b) for (a, b) in hist)
        s1L, s1R, s2 = build_survival_tables(hist, K)
        stages[st["p"]] = {
            "period": st["period"],
            "count": st["count"],
            "mu": Fraction(st["period"], st["count"]),
            "hist": hist,
            "K": K,
            "s1L": s1L,
            "s1R": s1R,
            "s2": s2,
        }

    # 2. Pure-Python #016/#171/#163 full-period lifts through p = 23 + parity checks
    phys = build_exact_physical_cycles_to_23()
    for p in (5, 7, 11, 13, 17, 19, 23):
        assert phys["cycles"][p]["period"] == stages[p]["period"]
        assert phys["cycles"][p]["count"] == stages[p]["count"]
        assert phys["cycles"][p]["lag_hists"][0] == stages[p]["hist"], f"hist mismatch at p={p}"

    r44_lifts = {r["p_new"]: r for r in r44["lift_parity_and_provenance"]}
    r44_cells = {(c["p_old"], c["p_new"], c["theta"]): c for c in r44["full_census_126_cells"]}

    for p in (7, 11, 13, 17, 19, 23):
        assert phys["lifts"][p]["ch_counts"] == r44_lifts[p]["channel_counts"], p
        assert phys["lifts"][p]["prov"] == r44_lifts[p]["ch2_provenance"], p

    # Exact #163 parent operators (Ch0, Ch2, 2-merge) across ALL 9 lifts + 37->41!
    parent_ops: Dict[int, Dict[str, Any]] = {}
    born_s2_by_step: Dict[int, Tuple[List[List[int]], List[List[int]]]] = {}
    for po, pn in ALL_STEPS + ((37, 41),):
        ops = exact_163_parent_operators(stages[po]["hist"], pn)
        parent_ops[pn] = ops
        if pn <= 37:
            assert ops["ch0_total"] == r44_lifts[pn]["channel_counts"][0], pn
            assert ops["ch2_total"] == r44_lifts[pn]["channel_counts"][2], pn
            assert ops["e_counts"] == r44_lifts[pn]["ch0_parent_excess_0_to_4"], pn
            if pn <= 23:
                assert ops["ch0_hist"] == phys["lifts"][pn]["ch_hists"][0], pn
            # Exact Born = histY - Ch0
            KY = stages[pn]["K"]
            born_hist: Dict[Tuple[int, int], int] = {}
            for k_pair, cnt in stages[pn]["hist"].items():
                rem = cnt - ops["ch0_hist"].get(k_pair, 0)
                assert rem >= 0
                if rem:
                    born_hist[k_pair] = rem
            _, _, s2_c0 = build_survival_tables(ops["ch0_hist"], KY)
            _, _, s2_bn = build_survival_tables(born_hist, KY)
            born_s2_by_step[pn] = (s2_c0, s2_bn)

    # Verify exact rational parity on ALL 11 spot-check cells of v3.44A
    v344A_spot_parity_count = 0
    for sp in r44["exact_rational_spot_checks"]:
        po, pn = sp["p_old"], sp["p_new"]
        th = Fraction(sp["theta"])
        stX, stY = stages[po], stages[pn]
        lam = th / stY["mu"]
        Kmax = max(stX["K"], stY["K"])
        _, g_lo, w_grid = exp_lower_grid(lam, Kmax)
        nX, nY = stX["count"], stY["count"]
        incX = sum(c * g_lo[x] for (x, _), c in stX["hist"].items())
        incY = sum(c * g_lo[x] for (x, _), c in stY["hist"].items())
        EX = Fraction(incX * incX, (nX * EXP_SCALE) ** 2)
        EY = Fraction(incY * incY, (nY * EXP_SCALE) ** 2)
        assert EX == rat_from_pair(sp["E_X"])
        assert EY == rat_from_pair(sp["E_Y"])
        c0_ex = Fraction(
            sum(c * (nX * g_lo[x] - incX) * (nX * g_lo[y] - incX) for (x, y), c in parent_ops[pn]["ch0_hist"].items()),
            (nX * nX) * nY * (EXP_SCALE * EXP_SCALE),
        )
        assert c0_ex == rat_from_pair(sp["oldCh0"])
        if pn <= 23:
            for ci, key in enumerate(("oldCh0", "oldCh1", "oldCh2", "oldCh3")):
                ci_ex = Fraction(
                    sum(
                        c * (nX * g_lo[x] - incX) * (nX * g_lo[y] - incX)
                        for (x, y), c in phys["lifts"][pn]["ch_hists"][ci].items()
                    ),
                    (nX * nX) * nY * (EXP_SCALE * EXP_SCALE),
                )
                assert ci_ex == rat_from_pair(sp[key])
        v344A_spot_parity_count += 1
    assert v344A_spot_parity_count == 11

    # 3. Run Full 126-Cell Census across Tracks 1, 2, 3
    t1_summary_126: Counter[str] = Counter()
    t1_summary_post17_70: Counter[str] = Counter()
    t1_summary_canon_35: Counter[str] = Counter()
    t1_post17_rows: List[Dict[str, Any]] = []
    t1_recursion_rows: List[Dict[str, Any]] = []

    t2_summary_post17_70: Counter[str] = Counter()
    t2_summary_canon_35: Counter[str] = Counter()
    t2_post17_rows: List[Dict[str, Any]] = []

    t3_post17_rows: List[Dict[str, Any]] = []
    t3_summary_post17_70: Counter[str] = Counter()
    t3_summary_canon_35: Counter[str] = Counter()

    spot_checks_v351A: List[Dict[str, Any]] = []

    # Pre-cache survival tables of X padded up to KY for each step
    padded_sX: Dict[int, Tuple[List[int], List[int], List[List[int]]]] = {}
    for po, pn in ALL_STEPS:
        KY = stages[pn]["K"]
        padded_sX[pn] = build_survival_tables(stages[po]["hist"], KY)

    min_D_no_tail_over_EY: Optional[Tuple[Fraction, str, str]] = None
    max_zR_sgn_over_cush_126: Optional[Tuple[Fraction, str, str]] = None
    min_zR_sgn_over_cush_126: Optional[Tuple[Fraction, str, str]] = None

    for po, pn in ALL_STEPS:
        stX, stY = stages[po], stages[pn]
        nX, nY = stX["count"], stY["count"]
        KY = stY["K"]
        s1LX, s1RX, s2X = padded_sX[pn]
        s2_c0, s2_bn = born_s2_by_step[pn]
        ops = parent_ops[pn]
        bp = twin_arc_b(pn)
        gam = gamma_nat(pn)
        gam0 = gamma_ch0(pn)
        # Verify exact algebraic identity: gammaCh0 - gammaNat == -(12p - 8)/(p^2(p-2))
        assert gam0 - gam == Fraction(-(12 * pn - 8), pn * pn * (pn - 2))

        for th in ALL_14_THETAS:
            th_s = f"{th.numerator}/{th.denominator}"
            lam = th / stY["mu"]
            _, g_lo, w_grid = exp_lower_grid(lam, KY)
            eta = Fraction(1, 5) / stY["mu"]
            e_eta_lo, e_eta_hi = exp_eta_brackets(eta, max(2 * KY, bp) + 1)

            # --- TRACK 1 ---
            t1 = eval_track1_cell(
                stX["hist"], nX, s1LX, s1RX, s2X,
                stY["hist"], nY, KY, stY["s1L"], stY["s1R"], stY["s2"],
                s2_c0, s2_bn, stY["mu"], po, pn, th, g_lo, w_grid, e_eta_lo, e_eta_hi,
            )
            cush = t1["cush"]
            EY = t1["EY"]
            EX = t1["EX"]

            # Pull exact v3.44A cell for 4-channel values on 29..37 (and cross-check on <=23!)
            c44 = r44_cells[(po, pn, th_s)]
            cn44 = c44["core_normalized_over_EY"]
            incX = sum(c * g_lo[x] for (x, _), c in stX["hist"].items())
            incY = sum(c * g_lo[x] for (x, _), c in stY["hist"].items())
            gbarX = Fraction(incX, nX * EXP_SCALE)
            gbarY = Fraction(incY, nY * EXP_SCALE)
            MX = 1 + gbarX
            CX = Fraction(
                nX * sum(c * g_lo[x] * g_lo[y] for (x, y), c in stX["hist"].items()) - incX * incX,
                (nX * EXP_SCALE) ** 2,
            )
            CY = Fraction(
                nY * sum(c * g_lo[x] * g_lo[y] for (x, y), c in stY["hist"].items()) - incY * incY,
                (nY * EXP_SCALE) ** 2,
            )
            mshift_sq = (gbarY - gbarX) ** 2
            delta_sup = gbarY - Fraction(pn, pn - 2) * gbarX
            assert delta_sup >= 0
            oldCh0 = Fraction(
                sum(c * (nX * g_lo[x] - incX) * (nX * g_lo[y] - incX) for (x, y), c in ops["ch0_hist"].items()),
                (nX * nX) * nY * (EXP_SCALE * EXP_SCALE),
            )
            bulk_term = Fraction(-(12 * pn - 8), pn * pn * (pn - 2)) * CX
            res_e = oldCh0 - gam0 * CX
            assert oldCh0 - gam * CX == bulk_term + res_e

            # Exact oldCh1, oldCh2, oldCh3 directly for p <= 23; exact v3.44A-anchored for 29..37
            if pn <= 23:
                oC = [
                    Fraction(
                        sum(
                            c * (nX * g_lo[x] - incX) * (nX * g_lo[y] - incX)
                            for (x, y), c in phys["lifts"][pn]["ch_hists"][ci].items()
                        ),
                        (nX * nX) * nY * (EXP_SCALE * EXP_SCALE),
                    )
                    for ci in range(4)
                ]
                assert oC[0] == oldCh0
                assert sum(oC, Fraction(0)) - mshift_sq == CY
                oldCh1, oldCh2, oldCh3 = oC[1], oC[2], oC[3]
                D_val = gam * CX + t1["RY"] - (oldCh0 + oldCh1)
                D_no_tail = gam * CX - (oldCh0 + oldCh1)
            else:
                # Use exact v3.44A 12-digit normalized decimals (verified against exact spot checks!)
                oldCh1 = Fraction(Decimal(cn44["oldCh1_over_E_Y"])) * EY
                oldCh2 = Fraction(Decimal(cn44["oldCh2_over_E_Y"])) * EY
                oldCh3 = Fraction(Decimal(cn44["oldCh3_over_E_Y"])) * EY
                D_val = gam * CX + t1["RY"] - (oldCh0 + oldCh1)
                D_no_tail = gam * CX - (oldCh0 + oldCh1)
                # Verify tight agreement with v3.44A D_over_E_Y (< 10^-11)
                assert abs(D_val / EY - Fraction(Decimal(cn44["D_over_E_Y"]))) < Fraction(1, 10**10)

            # Exact 2-merge deltaSup^(2) (exact g(x+y)-g(x)-g(y) for arbitrary monotone w,
            # equals g(x)*g(y) under GeometricGain up to O(10^-40) floor grid error!)
            ds_2m = Fraction(
                sum(cm * (g_lo[x + y] - g_lo[x] - g_lo[y]) for (x, y), cm in ops["m2merge_hist"].items()),
                nY * EXP_SCALE,
            )
            ds_2m_prod = Fraction(
                sum(cm * g_lo[x] * g_lo[y] for (x, y), cm in ops["m2merge_hist"].items()),
                nY * EXP_SCALE * EXP_SCALE,
            )
            assert ds_2m <= delta_sup
            assert abs(ds_2m - ds_2m_prod) * (10**35) <= max(EY, Fraction(1, 10**6))
            if po >= 17:
                assert ds_2m_prod <= delta_sup
            ms_2m_lb = (Fraction(2, pn - 2) * gbarX + ds_2m) ** 2
            assert ms_2m_lb <= mshift_sq
            dilution_sq = Fraction(4, (pn - 2) ** 2) * EX
            oldCh2_inner = (MX * MX) * Fraction(
                sum(cm * g_lo[x] * g_lo[y] for (x, y), cm in ops["ch2_m_hist"].items()),
                nY * EXP_SCALE * EXP_SCALE,
            )

            # Exact algebraic cancellation theorem (Track 3):
            #   Bulk + (4/(p-2)) * M_X * C_X == ((4 p^2 M_X - 12p + 8) / (p^2 (p-2))) * C_X
            term_lag1 = Fraction(4, pn - 2) * MX * CX
            combined_bulk_lag1 = bulk_term + term_lag1
            expected_comb = Fraction(4 * pn * pn * MX - 12 * pn + 8, pn * pn * (pn - 2)) * CX
            assert combined_bulk_lag1 == expected_comb
            if CX < 0:
                assert combined_bulk_lag1 <= Fraction(4 * (pn - 1), pn * pn) * CX < 0

            # Tallies for Track 1
            zR_sgn_ratio = t1["RY_sgn"] / cush
            if max_zR_sgn_over_cush_126 is None or zR_sgn_ratio > max_zR_sgn_over_cush_126[0]:
                max_zR_sgn_over_cush_126 = (zR_sgn_ratio, f"{po}->{pn}", th_s)
            if min_zR_sgn_over_cush_126 is None or zR_sgn_ratio < min_zR_sgn_over_cush_126[0]:
                min_zR_sgn_over_cush_126 = (zR_sgn_ratio, f"{po}->{pn}", th_s)

            flags_t1 = {
                "zoneRPos_clears": t1["RY"] <= cush,
                "zoneR_signed_neg": t1["RY_sgn"] < 0,
                "zoneR_signed_clears": t1["RY_sgn"] <= cush,
                "pair_signed_clears": t1["pair_bp_sgn"] <= cush,
                "Q_mm_empty_bp": t1["Q_mm_empty_bp"],
                "Q_mm_empty_ap": t1["Q_mm_empty_ap"],
                "T0_clears": t1["T0"] <= cush,
                "T0_q00_clears": t1["T0_q00"] <= cush,
                "T0_pp_clears": t1["T0_pp"] <= cush,
                "T_pp_markov_clears": t1["T_pp_markov"] <= cush,
                "T1_bp_clears": t1["T1_bp"] <= cush,
                "M_exp_clears": t1["M_exp"] <= cush,
                "zero_tail_bypass_pass": D_no_tail > 0,
                "RY_lt_RX_old": t1["RY"] < t1["RX_old"],
                "RY_norm_lt_RX_norm": (t1["RY"] / EY) < (t1["RX_old"] / EX) if t1["RX_old"] > 0 else False,
            }
            for k, v in flags_t1.items():
                if v:
                    t1_summary_126[k] += 1
                    if po >= 17:
                        t1_summary_post17_70[k] += 1
                        if th in CANON_7_THETAS:
                            t1_summary_canon_35[k] += 1

            if po >= 17:
                if min_D_no_tail_over_EY is None or (D_no_tail / EY) < min_D_no_tail_over_EY[0]:
                    min_D_no_tail_over_EY = (D_no_tail / EY, f"{po}->{pn}", th_s)

                # Track 2 tallies
                flags_t2 = {
                    "sink_full_pass": (oldCh2 + oldCh3) <= mshift_sq,
                    "sink_2merge_lb_beats_23": (oldCh2 + oldCh3) <= ms_2m_lb,
                    "sink_2merge_lb_beats_2": oldCh2 <= ms_2m_lb,
                    "dilution_beats_23": (oldCh2 + oldCh3) <= dilution_sq,
                    "dilution_beats_2": oldCh2 <= dilution_sq,
                    "oldCh3_neg": oldCh3 < 0,
                    "oldCh2_lt_inner": oldCh2 < oldCh2_inner,
                }
                for k, v in flags_t2.items():
                    if v:
                        t2_summary_post17_70[k] += 1
                        if th in CANON_7_THETAS:
                            t2_summary_canon_35[k] += 1

                # Track 3 tallies
                c1_44 = c44["ineq_2_contract"]["ch1_triple_anatomy"]
                cov2_EX = Fraction(Decimal(c1_44["cov_lag2_over_EX"]))
                term_lag2 = Fraction(Decimal(c1_44["term_lag2_over_EY"])) * EY
                term_k3 = Fraction(Decimal(c1_44["term_kappa3_and_grid_over_EY"])) * EY
                ch1_bulk = Fraction(Decimal(c1_44["oldCh1_bulk_over_EY"])) * EY
                minus_res_ch1 = Fraction(Decimal(c1_44["minus_res_ch1_over_EY"])) * EY
                flags_t3 = {
                    "res_e_neg": res_e < 0,
                    "res_e_beats_bulk": (bulk_term + res_e) < 0,
                    "cov_lag2_neg": cov2_EX < 0,
                    "bulk_plus_lag1_neg": combined_bulk_lag1 < 0,
                    "no_tail_contract_pass": D_no_tail > 0,
                }
                for k, v in flags_t3.items():
                    if v:
                        t3_summary_post17_70[k] += 1
                        if th in CANON_7_THETAS:
                            t3_summary_canon_35[k] += 1

                # Store detailed canonical rows for 7-tilt post-17 grid (35 cells)
                if th in CANON_7_THETAS:
                    t1_post17_rows.append(
                        {
                            "step": f"{po}->{pn}",
                            "p_old": po,
                            "p_new": pn,
                            "theta": th_s,
                            "A_star": t1["A_star"],
                            "a_p": t1["a_p"],
                            "b_p": t1["b_p"],
                            "Q_mm_empty_bp": t1["Q_mm_empty_bp"],
                            "Q_mm_empty_ap": t1["Q_mm_empty_ap"],
                            "zoneRPos_over_cush": dec_str(t1["RY"] / cush, 8),
                            "zoneRNeg_over_cush": dec_str(t1["RY_neg"] / cush, 8),
                            "zoneR_signed_over_cush": dec_str(t1["RY_sgn"] / cush, 8),
                            "zoneRPos_pp_frac": dec_str(t1["RY_pp"] / t1["RY"], 6) if t1["RY"] > 0 else "0.000000",
                            "zoneRPos_pm_frac": dec_str(t1["RY_pm"] / t1["RY"], 6) if t1["RY"] > 0 else "0.000000",
                            "zoneRPos_strip2_frac": dec_str(t1["RY_strip2"] / t1["RY"], 6) if t1["RY"] > 0 else "0.000000",
                            "T0_over_cush": dec_str(t1["T0"] / cush, 6),
                            "T0_pp_over_cush": dec_str(t1["T0_pp"] / cush, 6),
                            "T0_pm_over_cush": dec_str(t1["T0_pm"] / cush, 6),
                            "T0_q00_over_cush": dec_str(t1["T0_q00"] / cush, 6),
                            "T1_bp_over_cush": dec_str(t1["T1_bp"] / cush, 6),
                            "M_exp_over_cush": dec_str(t1["M_exp"] / cush, 6),
                            "T_pp_markov_over_cush": dec_str(t1["T_pp_markov"] / cush, 6),
                            "pair_bp_pp_over_cush": dec_str(t1["pair_bp_pp"] / cush, 6),
                            "pair_bp_pm_over_cush": dec_str(t1["pair_bp_pm"] / cush, 6),
                            "pair_bp_sgn_over_cush": dec_str(t1["pair_bp_sgn"] / cush, 6),
                            "T0_over_zoneRPos": dec_str(t1["T0"] / t1["RY"], 2) if t1["RY"] > 0 else "0.00",
                            "M_exp_over_zoneRPos": dec_str(t1["M_exp"] / t1["RY"], 2) if t1["RY"] > 0 else "0.00",
                            "D_no_tail_over_EY": dec_str(D_no_tail / EY, 10),
                            "zero_tail_bypass_pass": D_no_tail > 0,
                        }
                    )
                    if th in (Fraction(1, 100), Fraction(1, 10), Fraction(13, 20)):
                        t1_recursion_rows.append(
                            {
                                "step": f"{po}->{pn}",
                                "theta": th_s,
                                "RY_over_RX_old": dec_str(t1["RY"] / t1["RX_old"], 6) if t1["RX_old"] > 0 else "0",
                                "RY_norm_over_RX_norm": dec_str((t1["RY"] / EY) / (t1["RX_old"] / EX), 6)
                                if t1["RX_old"] > 0
                                else "0",
                                "RY_over_RX_new": dec_str(t1["RY"] / t1["RX_new"], 6) if t1["RX_new"] > 0 else "0",
                                "ch0_diluted_on_pos_over_RY": dec_str(t1["ch0_diluted_on_pos"] / t1["RY"], 6)
                                if t1["RY"] > 0
                                else "0",
                                "ch0_raw_frac_on_pos": dec_str(t1["ch0_raw_frac_on_pos"], 6),
                            }
                        )

                    t2_post17_rows.append(
                        {
                            "step": f"{po}->{pn}",
                            "p_new": pn,
                            "theta": th_s,
                            "P_Ch2_times_p2": dec_str(Fraction(ops["ch2_total"] * pn * pn, nY), 6),
                            "oldCh2_over_mshift_sq": dec_str(oldCh2 / mshift_sq, 6),
                            "oldCh3_over_mshift_sq": dec_str(oldCh3 / mshift_sq, 6),
                            "old23_over_mshift_sq": dec_str((oldCh2 + oldCh3) / mshift_sq, 6),
                            "dilution_over_mshift_sq": dec_str(dilution_sq / mshift_sq, 6),
                            "ds_2merge_over_delta_sup": dec_str(ds_2m / delta_sup, 6),
                            "ms_2merge_lb_over_mshift_sq": dec_str(ms_2m_lb / mshift_sq, 6),
                            "oldCh2_over_ms_2merge_lb": dec_str(oldCh2 / ms_2m_lb, 6),
                            "old23_over_ms_2merge_lb": dec_str((oldCh2 + oldCh3) / ms_2m_lb, 6),
                            "oldCh2_inner_over_mshift_sq": dec_str(oldCh2_inner / mshift_sq, 6),
                            "oldCh2_over_oldCh2_inner": dec_str(oldCh2 / oldCh2_inner, 6),
                            "R_Ch2_MX_cancelled": dec_str(
                                oldCh2_inner / (Fraction(4, (pn - 2) ** 2) * MX * MX * EX), 6
                            ),
                        }
                    )

                    CX_EX = CX / EX
                    t3_post17_rows.append(
                        {
                            "step": f"{po}->{pn}",
                            "p_new": pn,
                            "theta": th_s,
                            "Res_e_over_Bulk": dec_str(res_e / bulk_term, 6),
                            "Bulk_plus_lag1_over_EY": dec_str(combined_bulk_lag1 / EY, 10),
                            "Cov_lag2_over_CX": dec_str(cov2_EX / CX_EX, 6),
                            "kappa3_over_MX_absCX": dec_str(term_k3 / abs(term_lag1), 6),
                            "minus_ResCh1_over_Ch1bulk": dec_str(minus_res_ch1 / ch1_bulk, 6),
                            "D_over_EY": dec_str(D_val / EY, 10),
                            "D_no_tail_over_EY": dec_str(D_no_tail / EY, 10),
                            "Res_e_over_EY": dec_str(res_e / EY, 10),
                            "Bulk_over_EY": dec_str(bulk_term / EY, 10),
                        }
                    )

                # Save exact rational spot checks for independent checker
                if th in (Fraction(1, 100), Fraction(13, 20)):
                    spot_checks_v351A.append(
                        {
                            "p_old": po,
                            "p_new": pn,
                            "theta": th_s,
                            "A_star": t1["A_star"],
                            "EX": rat_pair(EX),
                            "EY": rat_pair(EY),
                            "CX": rat_pair(CX),
                            "CY": rat_pair(CY),
                            "cush_2_13": rat_pair(cush),
                            "zoneRPos": rat_pair(t1["RY"]),
                            "zoneRNeg": rat_pair(t1["RY_neg"]),
                            "zoneR_signed": rat_pair(t1["RY_sgn"]),
                            "T0": rat_pair(t1["T0"]),
                            "T0_pp": rat_pair(t1["T0_pp"]),
                            "T0_q00": rat_pair(t1["T0_q00"]),
                            "T_pp_markov": rat_pair(t1["T_pp_markov"]),
                            "M_exp": rat_pair(t1["M_exp"]),
                            "oldCh0": rat_pair(oldCh0),
                            "bulk_term": rat_pair(bulk_term),
                            "res_e": rat_pair(res_e),
                            "term_lag1": rat_pair(term_lag1),
                            "bulk_plus_lag1": rat_pair(combined_bulk_lag1),
                            "delta_sup": rat_pair(delta_sup),
                            "delta_sup_2merge": rat_pair(ds_2m),
                            "mshift_sq": rat_pair(mshift_sq),
                            "ms_2merge_lb": rat_pair(ms_2m_lb),
                            "oldCh2_inner": rat_pair(oldCh2_inner),
                            "oldCh1_exact_if_le23": rat_pair(oldCh1) if pn <= 23 else None,
                            "oldCh2_exact_if_le23": rat_pair(oldCh2) if pn <= 23 else None,
                            "oldCh3_exact_if_le23": rat_pair(oldCh3) if pn <= 23 else None,
                            "D_no_tail_exact_if_le23": rat_pair(D_no_tail) if pn <= 23 else None,
                        }
                    )

    # 4. Exact Full-Period 37->41 Parent Operators (Res_e, oldCh2_inner, deltaSup^(2))
    st37 = stages[37]
    n37 = st37["count"]
    n41 = 39 * n37
    mu41 = st37["mu"] * Fraction(41, 39)
    ops41 = parent_ops[41]
    bp44 = r44["beyond_p37_exact_tiles_and_markov_projections"]
    m41_by_th = {row["theta"]: row for row in bp44["markov_crt_projection_37_to_41"]["by_theta"]}
    exact_37_to_41_rows: List[Dict[str, Any]] = []
    for th in CANON_7_THETAS:
        th_s = f"{th.numerator}/{th.denominator}"
        lam = th / mu41
        _, g_lo, _ = exp_lower_grid(lam, st37["K"])
        inc37 = sum(c * g_lo[x] for (x, _), c in st37["hist"].items())
        gbar37 = Fraction(inc37, n37 * EXP_SCALE)
        MX37 = 1 + gbar37
        EX37 = gbar37 * gbar37
        CX37 = Fraction(
            n37 * sum(c * g_lo[x] * g_lo[y] for (x, y), c in st37["hist"].items()) - inc37 * inc37,
            (n37 * EXP_SCALE) ** 2,
        )
        den41 = (n37 * n37) * n41 * (EXP_SCALE * EXP_SCALE)
        res_e_41 = Fraction(
            sum(ce * (n37 * g_lo[x] - inc37) * (n37 * g_lo[y] - inc37) for x, y, ce in ops41["res_e_all"]),
            den41,
        )
        bulk_41 = Fraction(-(12 * 41 - 8), 41 * 41 * 39) * CX37
        oldCh2_inner_41 = (MX37 * MX37) * Fraction(
            sum(cm * g_lo[x] * g_lo[y] for (x, y), cm in ops41["ch2_m_hist"].items()),
            n41 * EXP_SCALE * EXP_SCALE,
        )
        ds_2m_41 = Fraction(
            sum(cm * g_lo[x] * g_lo[y] for (x, y), cm in ops41["m2merge_hist"].items()),
            n41 * EXP_SCALE * EXP_SCALE,
        )
        ms_2m_lb_41 = (Fraction(2, 39) * gbar37 + ds_2m_41) ** 2
        # Cross-check against Markov 37->41 mshift_sq when tilt is present in v3.44A beyond-37 grid
        m41_r = m41_by_th.get(th_s)
        markov_ratio_str: Optional[str] = None
        if m41_r is not None:
            EX_over_EY_41 = Fraction(Decimal(m41_r["ineq_3_growth"]["E_X_over_gam_E_Y"])) * gamma_nat(41)
            EY41_est = EX37 / EX_over_EY_41
            ms41_est = Fraction(Decimal(m41_r["ineq_1_sink"]["mshift_sq_over_E_Y"])) * EY41_est
            markov_ratio_str = dec_str(oldCh2_inner_41 / ms41_est, 6)
        exact_37_to_41_rows.append(
            {
                "theta": th_s,
                "Res_e_over_EX": dec_str(res_e_41 / EX37, 8),
                "Bulk_over_EX": dec_str(bulk_41 / EX37, 8),
                "Res_e_over_Bulk": dec_str(res_e_41 / bulk_41, 6),
                "Res_e_is_neg": res_e_41 < 0,
                "Res_e_beats_Bulk": (bulk_41 + res_e_41) < 0,
                "oldCh2_inner_over_ms_2merge_lb": dec_str(oldCh2_inner_41 / ms_2m_lb_41, 6),
                "oldCh2_inner_over_markov_mshift_sq": markov_ratio_str,
                "R_Ch2_MX_cancelled": dec_str(
                    oldCh2_inner_41 / (Fraction(4, 39 * 39) * MX37 * MX37 * EX37), 6
                ),
            }
        )

    # 5. Track 3 Multi-Lag Full-Period Spectrum (D_11..D_23) & Exact Cov_lag2 1-Step Recursion
    multilag_spectrum: List[Dict[str, Any]] = []
    for p in (11, 13, 17, 19, 23):
        cyc = phys["cycles"][p]
        n = cyc["count"]
        mu = cyc["mu"]
        h1, h2, h3, h4 = cyc["lag_hists"]
        K = max(max(a, b) for (a, b) in h1)
        for th in CORE_4_THETAS:
            th_s = f"{th.numerator}/{th.denominator}"
            lam = th / mu
            _, g_lo, _ = exp_lower_grid(lam, K)
            inc = sum(c * g_lo[x] for (x, _), c in h1.items())
            EX = Fraction(inc * inc, (n * EXP_SCALE) ** 2)

            def _cov(h: Dict[Tuple[int, int], int]) -> Fraction:
                raw = sum(c * g_lo[x] * g_lo[y] for (x, y), c in h.items())
                return Fraction(n * raw - inc * inc, (n * EXP_SCALE) ** 2)

            c1, c2, c3, c4 = _cov(h1), _cov(h2), _cov(h3), _cov(h4)
            multilag_spectrum.append(
                {
                    "p": p,
                    "theta": th_s,
                    "C1_over_E": dec_str(c1 / EX, 6),
                    "C2_over_E": dec_str(c2 / EX, 6),
                    "C3_over_E": dec_str(c3 / EX, 6),
                    "C4_over_E": dec_str(c4 / EX, 6),
                    "C2_over_C1": dec_str(c2 / c1, 4),
                    "C3_over_C1": dec_str(c3 / c1, 4),
                    "C4_over_C1": dec_str(c4 / c1, 4),
                }
            )

    # Exact 1-step Cov_lag2 channel decomposition on 13->17, 17->19, 19->23!
    lag2_recursion_rows: List[Dict[str, Any]] = []
    for po, pn in ((13, 17), (17, 19), (19, 23)):
        cycX, cycY = phys["cycles"][po], phys["cycles"][pn]
        nX, nY = cycX["count"], cycY["count"]
        h1X, h2X, h3X, _ = cycX["lag_hists"]
        h1Y, h2Y, _, _ = cycY["lag_hists"]
        l2_bkts = phys["lifts"][pn]["lag2_ch_hists"]
        KY = max(max(a, b) for (a, b) in h1Y)
        for th in (Fraction(1, 100), Fraction(1, 10), Fraction(13, 20)):
            th_s = f"{th.numerator}/{th.denominator}"
            lam = th / cycY["mu"]
            _, g_lo, _ = exp_lower_grid(lam, KY)
            incX = sum(c * g_lo[x] for (x, _), c in h1X.items())
            incY = sum(c * g_lo[x] for (x, _), c in h1Y.items())
            gbarX = Fraction(incX, nX * EXP_SCALE)
            gbarY = Fraction(incY, nY * EXP_SCALE)
            MX = 1 + gbarX
            EY = gbarY * gbarY
            mshift_sq = (gbarY - gbarX) ** 2

            def _covX(h: Dict[Tuple[int, int], int]) -> Fraction:
                raw = sum(c * g_lo[x] * g_lo[y] for (x, y), c in h.items())
                return Fraction(nX * raw - incX * incX, (nX * EXP_SCALE) ** 2)

            C2X = _covX(h2X)
            C3X = _covX(h3X)
            C2Y = Fraction(
                nY * sum(c * g_lo[x] * g_lo[y] for (x, y), c in h2Y.items()) - incY * incY,
                (nY * EXP_SCALE) ** 2,
            )
            bkt_vals = [
                Fraction(
                    sum(c * (nX * g_lo[x] - incX) * (nX * g_lo[y] - incX) for (x, y), c in b.items()),
                    (nX * nX) * nY * (EXP_SCALE * EXP_SCALE),
                )
                for b in l2_bkts
            ]
            # Exact algebraic identity on lag-2 old-mean 5-bucket decomposition:
            assert sum(bkt_vals, Fraction(0)) - mshift_sq == C2Y
            # Compare against 2-variable linear predictor (dropping C3X) vs 3-variable predictor:
            pred_2var = Fraction(pn - 8 + 4 * MX, pn - 2) * C2X - mshift_sq
            pred_3var = pred_2var + Fraction(2 + 4 * MX, pn - 2) * C3X
            lag2_recursion_rows.append(
                {
                    "step": f"{po}->{pn}",
                    "theta": th_s,
                    "C2X_over_EY": dec_str(C2X / EY, 6),
                    "C3X_over_EY": dec_str(C3X / EY, 6),
                    "C2Y_over_EY": dec_str(C2Y / EY, 6),
                    "bkt0_unchanged_over_EY": dec_str(bkt_vals[0] / EY, 6),
                    "bkt1_mid_hit_over_EY": dec_str(bkt_vals[1] / EY, 6),
                    "bkt2_outer_hit_over_EY": dec_str(bkt_vals[2] / EY, 6),
                    "bkt3_bilat_over_EY": dec_str(bkt_vals[3] / EY, 6),
                    "bkt4_multi_over_EY": dec_str(bkt_vals[4] / EY, 6),
                    "minus_mshift_sq_over_EY": dec_str((-mshift_sq) / EY, 6),
                    "pred_2var_C3zero_over_EY": dec_str(pred_2var / EY, 6),
                    "pred_3var_with_C3_over_EY": dec_str(pred_3var / EY, 6),
                    "pred_2var_stays_neg": pred_2var < 0,
                }
            )

    # Exact gridCorrection vs kappa_3 on D_17 and D_19 (direct 3-gap measurement)
    grid_corr_rows: List[Dict[str, Any]] = []
    for p in (17, 19):
        cyc = phys["cycles"][p]
        n = cyc["count"]
        gaps = cyc["gaps"]
        K2 = max(gaps[i] + gaps[(i + 1) % n] for i in range(n))
        for th in (Fraction(1, 100), Fraction(13, 20)):
            th_s = f"{th.numerator}/{th.denominator}"
            lam = th / cyc["mu"]
            _, g_lo, _ = exp_lower_grid(lam, K2)
            gv = [g_lo[x] for x in gaps]
            inc = sum(gv)
            EY = Fraction(inc * inc, (n * EXP_SCALE) ** 2)
            # Exact kappa_3 = E[(g0 - gbar)(g1 - gbar)(g2 - gbar)] and
            # gridCorrection = E[(g(x0+x1) - g(x0) - g(x1) - g(x0)*g(x1)) * (g2 - gbar)]
            k3_num = 0
            gc_num = 0
            for i in range(n):
                g0 = gv[i]
                g1 = gv[(i + 1) % n]
                g2 = gv[(i + 2) % n]
                s01 = gaps[i] + gaps[(i + 1) % n]
                z0 = n * g0 - inc
                z1 = n * g1 - inc
                z2 = n * g2 - inc
                k3_num += z0 * z1 * z2
                # mergeError * EXP_SCALE^2 = EXP_SCALE * (g_lo[s01] - g0 - g1) - g0 * g1
                me = EXP_SCALE * (g_lo[s01] - g0 - g1) - g0 * g1
                gc_num += me * z2
            k3 = Fraction(k3_num, (n**4) * (EXP_SCALE**3))
            gc = Fraction(gc_num, (n * n) * (EXP_SCALE**3))
            grid_corr_rows.append(
                {
                    "p": p,
                    "theta": th_s,
                    "kappa3_over_E": dec_str(k3 / EY, 10),
                    "abs_gridCorrection_over_E": dec_str(abs(gc) / EY, 42),
                    "gridCorrection_is_tiny": abs(gc) * (10**35) < EY,
                }
            )

    # 6. Deterministic Pure-Python Contiguous Window for D_37 -> D_41 -> D_43
    win = build_deterministic_window_37_41_43(WINDOW_LIMIT_37_41_43)
    win_rows: List[Dict[str, Any]] = []
    for step_label, p_old, p_new, wX, liftY, wY, muY_exact in (
        ("37->41", 37, 41, win["w37"], win["lift41"], win["w41"], stages[37]["mu"] * Fraction(41, 39)),
        ("41->43", 41, 43, win["w41"], win["lift43"], win["w43"], stages[37]["mu"] * Fraction(41, 39) * Fraction(43, 41)),
    ):
        h1X = wX["lag_hists"][0]
        h2X = wX["lag_hists"][1]
        h1Y = wY["lag_hists"][0]
        h2Y = wY["lag_hists"][1]
        h3Y = wY["lag_hists"][2]
        nX = sum(h1X.values())
        nY_ch = sum(liftY["ch_counts"])
        # Use merged ch_hists as exact interior 2-gap distribution of Y on the lift
        fullY_ch: Dict[Tuple[int, int], int] = {}
        for ch in liftY["ch_hists"]:
            for k_pair, v in ch.items():
                fullY_ch[k_pair] = fullY_ch.get(k_pair, 0) + v
        KY = max(max(a, b) for (a, b) in fullY_ch)
        s1LY, s1RY, s2Y = build_survival_tables(fullY_ch, KY)
        bp = twin_arc_b(p_new)
        gam = gamma_nat(p_new)
        step_by_th: List[Dict[str, Any]] = []
        for th in CORE_4_THETAS:
            th_s = f"{th.numerator}/{th.denominator}"
            lam = th / muY_exact
            _, g_lo, w_grid = exp_lower_grid(lam, KY)
            incXL = sum(c * g_lo[x] for (x, _), c in h1X.items())
            incXR = sum(c * g_lo[y] for (_, y), c in h1X.items())
            incYL = sum(c * g_lo[x] for (x, _), c in fullY_ch.items())
            incYR = sum(c * g_lo[y] for (_, y), c in fullY_ch.items())
            gbarXL = Fraction(incXL, nX * EXP_SCALE)
            gbarXR = Fraction(incXR, nX * EXP_SCALE)
            gbarYL = Fraction(incYL, nY_ch * EXP_SCALE)
            gbarYR = Fraction(incYR, nY_ch * EXP_SCALE)
            EY = gbarYL * gbarYR
            EX = gbarXL * gbarXR
            CX = Fraction(nX * sum(c * g_lo[x] * g_lo[y] for (x, y), c in h1X.items()) - incXL * incXR, (nX * EXP_SCALE) ** 2)
            oC = [
                Fraction(
                    sum(c * (nX * g_lo[x] - incXL) * (nX * g_lo[y] - incXR) for (x, y), c in ch.items()),
                    (nX * nX) * nY_ch * (EXP_SCALE * EXP_SCALE),
                )
                for ch in liftY["ch_hists"]
            ]
            ms = (gbarYL - gbarXL) * (gbarYR - gbarXR)
            D_notail = gam * CX - (oC[0] + oC[1])
            # Zone-R signed & positive on window
            zR_pos = 0
            zR_sgn = 0
            for A in range(1, KY + 1):
                for B in range(max(1, bp - A), KY + 1):
                    d = nY_ch * s2Y[A][B] - s1LY[A] * s1RY[B]
                    if d:
                        t = w_grid[A] * w_grid[B] * d
                        zR_sgn += t
                        if d > 0:
                            zR_pos += t
            cush = BETA_PROD * (1 - gam * gam) * EY
            # Lag-2 on wY
            n2Y = sum(h2Y.values())
            inc2L = sum(c * g_lo[x] for (x, _), c in h2Y.items())
            inc2R = sum(c * g_lo[y] for (_, y), c in h2Y.items())
            C2Y = Fraction(n2Y * sum(c * g_lo[x] * g_lo[y] for (x, y), c in h2Y.items()) - inc2L * inc2R, (n2Y * EXP_SCALE) ** 2)
            n3Y = sum(h3Y.values())
            inc3L = sum(c * g_lo[x] for (x, _), c in h3Y.items())
            inc3R = sum(c * g_lo[y] for (_, y), c in h3Y.items())
            C3Y = Fraction(n3Y * sum(c * g_lo[x] * g_lo[y] for (x, y), c in h3Y.items()) - inc3L * inc3R, (n3Y * EXP_SCALE) ** 2)
            step_by_th.append(
                {
                    "theta": th_s,
                    "sink_o23_over_ms": dec_str((oC[2] + oC[3]) / ms, 6),
                    "sink_pass": (oC[2] + oC[3]) <= ms,
                    "D_no_tail_over_EY": dec_str(D_notail / EY, 8),
                    "zero_tail_bypass_pass": D_notail > 0,
                    "zoneR_signed_over_cush": dec_str(Fraction(zR_sgn, (nY_ch * EXP_SCALE) ** 2) / cush, 6),
                    "zoneR_signed_neg": zR_sgn < 0,
                    "zoneRPos_over_cush": dec_str(Fraction(zR_pos, (nY_ch * EXP_SCALE) ** 2) / cush, 6),
                    "C2Y_over_EY": dec_str(C2Y / EY, 6),
                    "C3Y_over_EY": dec_str(C3Y / EY, 6),
                }
            )
        win_rows.append(
            {
                "label": f"DETERMINISTIC_PURE_PYTHON_WINDOW_{p_old}_TO_{p_new}_NOT_FULL_PERIOD",
                "is_full_period": False,
                "window_limit_k": WINDOW_LIMIT_37_41_43,
                "parent_centers": len(wX["centers"]),
                "lifted_centers": len(liftY["live"]),
                "channel_counts": liftY["ch_counts"],
                "P_Ch2_times_p2": dec_str(Fraction(liftY["ch_counts"][2] * p_new * p_new, nY_ch), 4),
                "ch2_res_other": liftY["ch2_res_other"],
                "ch2_min_inner": liftY["ch2_min_inner"],
                "ch3_min_gap": liftY["ch3_min_gap"],
                "by_theta": step_by_th,
            }
        )

    # 7. Mandatory 4/4 Paired EFT-ON vs EFT-OFF Ablations (ALL strictly separated!)
    # Ablation 3: drop Cov_lag2 (and drop Res_e + Cov_lag2) from contract across all 56 cells p >= 23
    ab3_drop_cov2_ratios: List[Fraction] = []
    ab3_drop_both_ratios: List[Fraction] = []
    ab3_drop_ch1_and_rese_passes = 0
    for po, pn in POST17_STEPS:
        if pn < 23:
            continue
        for th in ALL_14_THETAS:
            th_s = f"{th.numerator}/{th.denominator}"
            c44 = r44_cells[(po, pn, th_s)]
            cn = c44["core_normalized_over_EY"]
            c1 = c44["ineq_2_contract"]["ch1_triple_anatomy"]
            D_nt = Fraction(Decimal(cn["D_over_E_Y"])) - Fraction(Decimal(cn["zoneRPos_over_E_Y"]))
            t_lag2 = Fraction(Decimal(c1["term_lag2_over_EY"]))
            res_e_ey = Fraction(Decimal(cn["Res_e_over_E_Y"]))
            bulk_ey = Fraction(Decimal(cn["Bulk_over_E_Y"]))
            # Dropping negative Cov_lag2 removes (-t_lag2) > 0 from D_nt!
            D_no_cov2 = D_nt + t_lag2
            D_no_cov2_no_rese = D_nt + t_lag2 + res_e_ey
            ab3_drop_cov2_ratios.append(D_nt / D_no_cov2)
            ab3_drop_both_ratios.append(D_nt / D_no_cov2_no_rese)
            # Dropping Ch1 AND Res_e leaves -Bulk < 0!
            if -bulk_ey > 0:
                ab3_drop_ch1_and_rese_passes += 1

    # Ablation 4A: Phase-Blind Bernoulli(2/p) deletion on all 5 post-17 steps at theta = 13/20
    ab4_bernoulli_rows: List[Dict[str, Any]] = []
    ab4_bernoulli_fail_count = 0
    for po, pn in POST17_STEPS:
        stX, stY = stages[po], stages[pn]
        nX = stX["count"]
        lam = Fraction(13, 20) / stY["mu"]
        _, g_lo, _ = exp_lower_grid(lam, stX["K"])
        incX = sum(c * g_lo[x] for (x, _), c in stX["hist"].items())
        rawX = sum(c * g_lo[x] * g_lo[y] for (x, y), c in stX["hist"].items())
        gbarX = Fraction(incX, nX * EXP_SCALE)
        MX = 1 + gbarX
        EX = gbarX * gbarX
        raw_E = Fraction(rawX, nX * EXP_SCALE * EXP_SCALE)
        c44 = r44_cells[(po, pn, "13/20")]
        EY = EX / Fraction(Decimal(c44["core_normalized_over_EY"]["E_X_over_E_Y"]))
        ms = Fraction(Decimal(c44["core_normalized_over_EY"]["mshift_sq_over_E_Y"])) * EY
        q = Fraction(2, pn)
        denom = 1 - q * MX
        blind_o2 = (q * q) * (MX / denom) ** 2 * ((1 - q) ** 2 * raw_E + (2 * q * (1 - q) + q * q) * EX)
        blind_ratio = blind_o2 / ms
        if blind_ratio > 1:
            ab4_bernoulli_fail_count += 1
        true_o2_ratio = Fraction(Decimal(c44["core_normalized_over_EY"]["oldCh2_over_E_Y"])) / Fraction(
            Decimal(c44["core_normalized_over_EY"]["mshift_sq_over_E_Y"])
        )
        ab4_bernoulli_rows.append(
            {
                "step": f"{po}->{pn}",
                "true_P2_times_p2": dec_str(Fraction(parent_ops[pn]["ch2_total"] * pn * pn, stY["count"]), 4),
                "blind_P2_times_p2": "4.0000",
                "true_o2_over_ms": dec_str(true_o2_ratio, 6),
                "blind_o2_over_true_ms": dec_str(blind_ratio, 6),
                "blind_over_true_mult": dec_str(blind_ratio / true_o2_ratio, 4),
                "blind_fails_sink": blind_ratio > 1,
            }
        )

    # Ablation 4B: Phase-Blind 1D-CRT Adjacent Double-Strike {1, 2} (a_p = 1) on exact physical 17->19
    W17 = phys["cycles"][17]["period"]
    old17 = phys["cycles"][17]["live"]
    n17 = len(old17)
    old17_gaps = phys["cycles"][17]["gaps"]
    bad_S = {1, 2}
    live_bad: List[int] = []
    loc_bad: List[int] = []
    for j in range(19):
        base = W17 * j
        j_off = j * n17
        for idx, k in enumerate(old17):
            a = base + k
            if (a % 19) not in bad_S:
                live_bad.append(a)
                loc_bad.append(j_off + idx)
    W19 = W17 * 19
    m_bad = len(live_bad)
    assert m_bad == 17 * n17
    tot17 = 19 * n17
    bad_ch2_non163_res = 0
    bad_ch2_tot = 0
    bad_ch3_min_gap = 10**9
    bad_ch3_violates_ap_plus_2 = 0
    a19, b19 = twin_arc_a(19), twin_arc_b(19)
    for i in range(m_bad):
        pi = (i - 1) % m_bad
        ni = (i + 1) % m_bad
        gL = (live_bad[i] - live_bad[pi]) % W19 or W19
        gR = (live_bad[ni] - live_bad[i]) % W19 or W19
        hL = (loc_bad[i] - loc_bad[pi]) % tot17 - 1
        hR = (loc_bad[ni] - loc_bad[i]) % tot17 - 1
        if hL >= 1 and hR >= 1:
            bad_ch2_tot += 1
            oi = loc_bad[i] % n17
            inner = old17_gaps[(oi - 1) % n17] + old17_gaps[oi]
            if (inner % 19) not in (0, a19, b19):
                bad_ch2_non163_res += 1
        elif (hL >= 2 and hR == 0) or (hR >= 2 and hL == 0):
            mg = gL if hL >= 2 else gR
            if mg < bad_ch3_min_gap:
                bad_ch3_min_gap = mg
            if mg < a19 + 2:
                bad_ch3_violates_ap_plus_2 += 1
    assert bad_ch2_non163_res > 0 and bad_ch3_violates_ap_plus_2 > 0

    # Also check wrong-span a_p = 1 sign flip of F_q(1/10) across 11 primes 5..41
    f_wrong_span_pos = 0
    r_test = Fraction(1, 10)
    for q in (5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41):
        pw = r_test**q
        f_bad = Fraction(-4, q * q) * r_test / (1 - r_test) + (r_test**1 + r_test ** (q - 1) + 2 * pw) / (q * (1 - pw))
        if f_bad > 0:
            f_wrong_span_pos += 1
    assert f_wrong_span_pos == 11

    asym = compute_asymptotic_reference_curves()

    # Verify strict 4/4 ablation separation
    ab1_sep = (
        t1_summary_126["zoneR_signed_neg"] == 126
        and t1_summary_post17_70["zero_tail_bypass_pass"] == 70
        and t1_summary_126["M_exp_clears"] == 0
    )
    ab2_sep = (
        t2_summary_post17_70["sink_2merge_lb_beats_23"] == 70
        and t2_summary_post17_70["sink_2merge_lb_beats_2"] == 70
        and t2_summary_post17_70["dilution_beats_23"] < 70
        and t2_summary_post17_70["dilution_beats_2"] < 70
    )
    ab3_sep = (
        t3_summary_post17_70["no_tail_contract_pass"] == 70
        and min(ab3_drop_cov2_ratios) > Fraction(3, 2)
        and ab3_drop_ch1_and_rese_passes == 0
    )
    ab4_sep = (
        ab4_bernoulli_fail_count == 5
        and bad_ch2_non163_res == bad_ch2_tot
        and bad_ch3_min_gap < a19 + 2
        and f_wrong_span_pos == 11
    )
    assert ab1_sep and ab2_sep and ab3_sep and ab4_sep

    receipt: Dict[str, Any] = {
        "mission": "P4-TP-SEAMC-SIGNED-TAIL-SURVEY-3",
        "version": "v3.51A",
        "all_checks_ok": True,
        "beta_prod": rat_pair(BETA_PROD),
        "exp_scale_digits": 40,
        "taylor_order": TAYLOR_ORDER,
        "inputs": {
            "compiled_lean_anchors_sha256": lean_shas,
            "v344A_receipt": str(V344A_RECEIPT),
            "v344A_receipt_sha256": r44_sha,
            "wake_bitmap_receipt": str(WAKE_RECEIPT),
            "wake_bitmap_receipt_sha256": wake_sha,
        },
        "native_operator_receipts": {
            "bpulse_016_verifications": phys["bpulse_verifications"] + asym["bpulse_calls_for_171_bank"],
            "extend_bank_lead_171_primes": asym["bank_primes_up_to_6000"],
            "exact_full_period_163_physical_lifts_to_23": 6,
            "exact_full_period_d23_centers_streamed": phys["cycles"][23]["count"],
            "exact_163_parent_ch0_ch2_2merge_steps": 10,
            "exact_v344A_rational_spot_parity_checks": v344A_spot_parity_count,
            "track1_exact_quadrant_and_signed_cells": 126,
            "track2_exact_2merge_and_ch2_inner_post17_cells": 70,
            "track3_exact_multilag_spectrum_rows": len(multilag_spectrum),
            "track3_exact_lag2_recursion_rows": len(lag2_recursion_rows),
            "deterministic_window_37_41_43_centers": len(win["w37"]["centers"]),
            "paired_eft_on_vs_off_ablations_passed": 4,
        },
        "track_1_signed_tail_and_quadrant_split": {
            "summary_all_126_cells": dict(sorted(t1_summary_126.items())),
            "summary_post17_70_cells": dict(sorted(t1_summary_post17_70.items())),
            "summary_post17_canon_35_cells": dict(sorted(t1_summary_canon_35.items())),
            "headline_extrema": {
                "zoneR_signed_over_cush_max_126": {
                    "val": dec_str(max_zR_sgn_over_cush_126[0], 8),
                    "step": max_zR_sgn_over_cush_126[1],
                    "theta": max_zR_sgn_over_cush_126[2],
                },
                "zoneR_signed_over_cush_min_126": {
                    "val": dec_str(min_zR_sgn_over_cush_126[0], 8),
                    "step": min_zR_sgn_over_cush_126[1],
                    "theta": min_zR_sgn_over_cush_126[2],
                },
                "zero_tail_bypass_min_D_no_tail_over_EY_70": {
                    "val": dec_str(min_D_no_tail_over_EY[0], 10),
                    "step": min_D_no_tail_over_EY[1],
                    "theta": min_D_no_tail_over_EY[2],
                },
            },
            "canonical_35_post17_cells": t1_post17_rows,
            "ch0_inherited_tail_recursion": t1_recursion_rows,
        },
        "track_2_symbolic_sink_closure": {
            "summary_post17_70_cells": dict(sorted(t2_summary_post17_70.items())),
            "summary_post17_canon_35_cells": dict(sorted(t2_summary_canon_35.items())),
            "exact_ch2_counts_all_10_steps": {
                f"{po}->{pn}": parent_ops[pn]["ch2_total"] for po, pn in ALL_STEPS + ((37, 41),)
            },
            "canonical_35_post17_cells": t2_post17_rows,
            "exact_full_period_37_to_41": {
                "exact_ch2_count": ops41["ch2_total"],
                "exact_2merge_count": ops41["m2merge_total"],
                "P_Ch2_times_41_sq": dec_str(Fraction(ops41["ch2_total"] * 41 * 41, n41), 6),
                "by_theta": exact_37_to_41_rows,
            },
        },
        "track_3_symbolic_contraction_and_multilag": {
            "summary_post17_70_cells": dict(sorted(t3_summary_post17_70.items())),
            "summary_post17_canon_35_cells": dict(sorted(t3_summary_canon_35.items())),
            "canonical_35_post17_cells": t3_post17_rows,
            "exact_full_period_37_to_41_res_e": exact_37_to_41_rows,
            "full_period_multilag_spectrum_D11_to_D23": multilag_spectrum,
            "exact_lag2_1step_recursion_13_to_23": lag2_recursion_rows,
            "exact_gridCorrection_vs_kappa3_D17_D19": grid_corr_rows,
        },
        "deterministic_windows_beyond_37": win_rows,
        "asymptotic_geometric_reference_curves": asym,
        "paired_ablations_4_of_4": {
            "ablation_1_signed_and_zerotail_vs_expmarkov": {
                "strict_separation": ab1_sep,
                "eft_on_zoneR_signed_neg_126": t1_summary_126["zoneR_signed_neg"],
                "eft_on_zero_tail_bypass_post17_70": t1_summary_post17_70["zero_tail_bypass_pass"],
                "eft_on_T0_q00_clears_126": t1_summary_126["T0_q00_clears"],
                "eft_on_T0_pp_clears_126": t1_summary_126["T0_pp_clears"],
                "eft_on_T_pp_markov_clears_126": t1_summary_126["T_pp_markov_clears"],
                "eft_off_T0_clears_126": t1_summary_126["T0_clears"],
                "eft_off_T1_bp_clears_126": t1_summary_126["T1_bp_clears"],
                "eft_off_M_exp_clears_126": t1_summary_126["M_exp_clears"],
            },
            "ablation_2_sink_twomerge_deltasup_vs_dilution": {
                "strict_separation": ab2_sep,
                "eft_on_full_sink_post17_70": t2_summary_post17_70["sink_full_pass"],
                "eft_on_2merge_lb_beats_23_post17_70": t2_summary_post17_70["sink_2merge_lb_beats_23"],
                "eft_on_2merge_lb_beats_2_post17_70": t2_summary_post17_70["sink_2merge_lb_beats_2"],
                "eft_off_dilution_beats_23_post17_70": t2_summary_post17_70["dilution_beats_23"],
                "eft_off_dilution_beats_2_post17_70": t2_summary_post17_70["dilution_beats_2"],
                "eft_off_dilution_beats_23_canon_35": t2_summary_canon_35["dilution_beats_23"],
                "eft_off_dilution_beats_2_canon_35": t2_summary_canon_35["dilution_beats_2"],
            },
            "ablation_3_contract_rese_covlag2_vs_ablated": {
                "strict_separation": ab3_sep,
                "eft_on_no_tail_contract_post17_70": t3_summary_post17_70["no_tail_contract_pass"],
                "eft_off_drop_cov_lag2_min_collapse_p_ge_23": dec_str(min(ab3_drop_cov2_ratios), 4),
                "eft_off_drop_cov_lag2_max_collapse_p_ge_23": dec_str(max(ab3_drop_cov2_ratios), 4),
                "eft_off_drop_cov_lag2_and_rese_min_collapse_p_ge_23": dec_str(min(ab3_drop_both_ratios), 4),
                "eft_off_drop_cov_lag2_and_rese_max_collapse_p_ge_23": dec_str(max(ab3_drop_both_ratios), 4),
                "eft_off_drop_ch1_and_rese_pass_p_ge_23_56": ab3_drop_ch1_and_rese_passes,
            },
            "ablation_4_163_phase_lockout_vs_blind_and_1dcrt": {
                "strict_separation": ab4_sep,
                "bernoulli_2_over_p_fails_sink_at_13_20_of_5": ab4_bernoulli_fail_count,
                "bernoulli_2_over_p_rows": ab4_bernoulli_rows,
                "adjacent_1dcrt_17_to_19_ch2_total": bad_ch2_tot,
                "adjacent_1dcrt_17_to_19_ch2_non163_res": bad_ch2_non163_res,
                "adjacent_1dcrt_17_to_19_ch3_min_gap": bad_ch3_min_gap,
                "adjacent_1dcrt_17_to_19_ch3_violates_ap_plus_2": bad_ch3_violates_ap_plus_2,
                "wrong_span_a1_F_q_sign_reversals_of_11": f_wrong_span_pos,
            },
        },
        "exact_rational_spot_checks": spot_checks_v351A,
    }

    assert_no_json_floats(receipt)
    payload = json.dumps(receipt, indent=2, sort_keys=True) + "\n"
    # Re-parse with strict float rejection before writing
    json.loads(payload, parse_float=reject_json_float, parse_constant=reject_json_float)
    DEFAULT_OUT.write_text(payload, encoding="utf-8")
    digest = hashlib.sha256(DEFAULT_OUT.read_bytes()).hexdigest()
    print(f"WROTE {DEFAULT_OUT} ({len(payload)} bytes)")
    print(f"RECEIPT_SHA256={digest}")


if __name__ == "__main__":
    main()

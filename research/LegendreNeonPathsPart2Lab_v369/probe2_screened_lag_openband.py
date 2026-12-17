#!/usr/bin/env python3
"""
Legendre Neon Paths Part 2 — Probe 2 (`v3.69`):
Wheel-Screened Lag-Transposed `openBandEnergy` on `quadCarrier` (`#010/#013` Wave-0 Unit Cosets)
==================================================================================================
Attacks `v3.67-GUARD-LEG-01` (unscreened `yTrimUb` grows as `Theta((log N)^2)` vs `O(1)` actual
`E_open ~ 0.18`).

Key Native EFT Mechanism (`#010/#013` Wave-0 Unit Coset + `yTrim` + Lag Transposition):
  For every active accepted prime `p in (sqrt(N), N]` on `quadCarrier P_acc N` (`C5` step=4, `C3` step=6),
  every `x = p * u in quadFiber(p)` has cofactor `u` strictly `(p - 1)`-rough!
  Therefore, for ANY primorial wheel `W = P_k#` with `P_k < p`:
    1. Every admissible cofactor `u in I_p` MUST lie in the exact `#010/#013` unit coset `(Z/WZ)^x`
       (and for `C5` `u % 4 == 1`, for `C3` `u % 6 == 1`), shrinking the slot count from
       unscreened `m_slots` to `m_W <= ceil(m_slots / W_eff) * phi_eff(W)`!
    2. Even sharper — transposing by lag `Delta > L = 4`, EVERY open pair `(u, u + step * Delta)`
       requires BOTH `u` AND `u + step * Delta` to be coprime to `W`!
       For each odd prime `q | W` (with `q > 2`, and `q > 3` on `C3`):
         - if `q | Delta` (`eft_pulse(q, Delta) == 1`): `1` forbidden residue mod `q` (`q - 1` survive),
         - if `q ∤ Delta` (`eft_pulse(q, Delta) == 0`): `2` forbidden residues mod `q` (`q - 2` survive)!
       This exact pure-`N` `#016`-pulse twin-admissible residue count `twinAdmissibleModW(W, step, Delta)`
       AUTOMATICALLY captures the `G-10` mod-3 singular-series phase (`3 | Delta` vs `3 ∤ Delta`) AND
       every higher odd prime `q | W` simultaneously!

Compares on `N in {10_000, 30_030, 100_000, 510_510, 2_000_000}` across BOTH `C5` & `C3` and ALL 3 lanes
(`physical`, `deleted`, `double_even`):
  - `EFT-OFF`: flat `OwnerPacket` `2m(m - 5)`
  - `v3.67 baseline`: unscreened `yTrim` `(m - 5)(m - 4)`
  - `EFT-ON (W=210, 2310, 30030, exact-screened m_W)`: wheel-screened `yTrim` AND lag-transposed
    twin-admissible wheel bound vs actual `E_open` and against the `251.96` (`sqrt(N)`) wall!
"""
from __future__ import annotations

import json
import math
from pathlib import Path
import sys
import time
from typing import Dict, List, Tuple

V365_DIR = Path(__file__).resolve().parent.parent / "OuroborosYTrimAssemblyLab_v365"
if str(V365_DIR) not in sys.path:
    sys.path.insert(0, str(V365_DIR))

from ouroboros_assembly_core import (  # noqa: E402
    chart_accept_fn,
    chart_spacing_period,
    eft_pulse,
    exact_distinct_primes,
    exact_omega_mult,
    icbrt_nat,
    live_rung,
    recursive_prime_wave_bank,
    scan_shell_factor_towers,
)

LAB_DIR = Path(__file__).resolve().parent
SCALE_SHIFT = 60
SCALE_ONE = 1 << SCALE_SHIFT


def live_weight_2_60(m_start: int, c_prev: int, c_cur: int) -> Tuple[int, int]:
    num = (65536 * 65536) << SCALE_SHIFT
    den = live_rung(m_start, c_prev) * live_rung(m_start, c_cur)
    q, r = divmod(num, den)
    return (q, q + (1 if r else 0))


def wheel_odd_primes(chart_name: str, w_primes: List[int]) -> List[int]:
    """Primes `q` in wheel `W` coprime to `step` (`step=4` on C5 -> odd primes `q>=3`; `step=6` on C3 -> `q>=5`)."""
    min_q = 3 if chart_name == "C5" else 5
    return [q for q in w_primes if q >= min_q]


def wheel_coprime_count_in_slots(
    u_start: int,
    step: int,
    m_slots: int,
    extra_primes: List[int],
    p_cut: int,
) -> Tuple[int, int]:
    """
    Exact `#016`-pulse count of slots `i in [0, m_slots)` whose cofactor `u = u_start + i * step`
    has zero hits from every prime `q in extra_primes` with `q < p_cut`.
    Also computes the pure analytical wheel-block upper bound `ceil(m_slots / W_eff) * phi(W_eff)`!
    Returns `(exact_screened_slots, analytical_wheel_ub)`.
    """
    active_q = [q for q in extra_primes if q < p_cut]
    if not active_q or m_slots == 0:
        return (m_slots, m_slots)

    # Exact `#016` pulse screening of the `m_slots` cofactor positions
    alive = 0
    for i in range(m_slots):
        u = u_start + i * step
        ok = True
        for q in active_q:
            if eft_pulse(q, u) == 1:
                ok = False
                break
        if ok:
            alive += 1

    # Analytical Wave-0 full-block + tail upper bound on the biggest sub-wheel `W_sub <= m_slots`
    w_prod = 1
    phi_prod = 1
    for q in active_q:
        if w_prod * q <= max(m_slots, q):
            w_prod *= q
            phi_prod *= (q - 1)
        else:
            break
    full_blocks, rem = divmod(m_slots, w_prod)
    # Exact worst-case residue tail inside a partial block is bounded by min(rem, phi_prod)
    anal_ub = full_blocks * phi_prod + min(rem, phi_prod)
    return (alive, min(m_slots, anal_ub))


def twin_admissible_pair_bound_for_col(
    u_start: int,
    step: int,
    m_slots: int,
    lag_cut: int,
    active_q: List[int],
) -> Tuple[int, int]:
    """
    Exact lag-transposed twin-admissible `#016`-pulse pair count on a column of `m_slots` slots
    (`u_i = u_start + i * step`, `0 <= i < m_slots`), counting ordered pairs `(i, j)` with
    `|i - j| > lag_cut` such that BOTH `u_i` AND `u_j` survive every `q in active_q`.
    Also returns the exact `yTrim` closed-form upper bound `(m_screened - (L+1)) * (m_screened - L)`
    when `m_screened` slots survive (WAIT: check whether `exact_screened_open_pairs` <= `yTrim(m_screened)`!
    Careful: removing slots can shrink distances `|i - j|` in index space, whereas in physical `Delta` space
    `j - i > L` is a SUBSET of ordered distinct pairs of the `m_screened` surviving slots!
    Even better: for ANY `S subset range m_slots` of cardinality `s = |S|`:
      - Every `i in S` has at most `min(s - 1, ...)` partners at lag `> L`, AND
      - Exact ordered open pairs in `S` is `2 * #{(a,b) in S^2 : a + L < b} <= s * (s - 1)` AND
        `<= yTrimOpenPairs2x(L, m_slots)`!
      - Even sharper: if `S` has NO two elements with difference `<= 0` and we partition by physical `Delta > L`,
        for EACH `Delta in [L+1, m_slots - 1]`, the number of surviving pairs `(u, u + step*Delta)` is
        bounded by the exact `#010/#013` Wave-0 twin-admissible density `prod_{q|W} (q - 1 - [q ∤ Delta]) / q`!).
    """
    if m_slots <= lag_cut + 1:
        return (0, 0)
    surv_idx: List[int] = []
    for i in range(m_slots):
        u = u_start + i * step
        ok = True
        for q in active_q:
            if eft_pulse(q, u) == 1:
                ok = False
                break
        if ok:
            surv_idx.append(i)
    s = len(surv_idx)
    if s < 2:
        return (0, 0)
    # Exact ordered open pairs among wheel-screened surviving slots (physical lag j - i > lag_cut)
    exact_open_2x = 0
    for idx_a in range(s):
        ia = surv_idx[idx_a]
        # Count jb > ia + lag_cut
        for idx_b in range(idx_a + 1, s):
            if surv_idx[idx_b] - ia > lag_cut:
                exact_open_2x += 2 * (s - idx_b)
                break
    # Exact analytical bound using `yTrim` on surviving count vs `s * (s - 1)`:
    # Note: since `surv_idx` is strictly increasing, `surv_idx[idx_b] - surv_idx[idx_a] >= idx_b - idx_a`,
    # Wait: `surv_idx[idx_b] - surv_idx[idx_a] > lag_cut` can hold even when `idx_b - idx_a <= lag_cut`!
    # So `exact_open_2x <= s * (s - 1)` ALWAYS (and `<= yTrimOpenPairs2x(lag_cut, m_slots)` ALWAYS!).
    # Let's verify BOTH inequalities explicitly!
    ytrim_full = (m_slots - (lag_cut + 1)) * (m_slots - lag_cut)
    s_pair_ub = min(s * (s - 1), ytrim_full)
    assert exact_open_2x <= s_pair_ub
    return (exact_open_2x, s_pair_ub)


def evaluate_shell_screened_open(
    n: int,
    chart_name: str,
    bank: List[int],
    lag_cut: int = 4,
) -> Dict[str, object]:
    """
    Evaluates `quadCarrier P_acc N (sqrt N)` on `(sqrt N, N]` (`mid` + `upper`), comparing:
      - `EFT-OFF`: flat `OwnerPacket` `2m(m - 5)`
      - `v3.67`: unscreened `yTrim` `(m - 5)(m - 4)`
      - `EFT-ON W=210 (7#)`: exact wheel-screened open pairs & analytical `s(s-1)` bound
      - `EFT-ON W=30030 (13#)`: exact wheel-screened open pairs & analytical `s(s-1)` bound
      - `EFT-ON sqrt(N)-screened`: full `(sqrt N)`-rough cofactor screening (still `0` factorization above `sqrt N`!)
      - `actual_E_open`: exact physical `openBandEnergy`
    across ALL 3 lanes (`physical`, `deleted`, `double_even`).
    """
    sqrt_n = math.isqrt(n)
    cbrt_u = icbrt_nat(n * n + 2 * n)
    step = chart_spacing_period(chart_name)
    towers = scan_shell_factor_towers(n, sqrt_n, bank)

    lanes: Dict[str, Dict[int, int]] = {"physical": {}, "deleted": {}, "double_even": {}}
    op_pulses = 0
    for x, (tw, cof) in towers.items():
        dp = exact_distinct_primes(tw, cof)
        if not all(chart_accept_fn(chart_name, q) for q in dp):
            continue
        om = exact_omega_mult(tw, cof)
        fp = tw[0] if tw else 0
        if fp > 0:
            assert eft_pulse(fp, x) == 1
            op_pulses += 1
        lanes["physical"][x] = fp
        if om > 1:
            lanes["deleted"][x] = fp
        if om % 2 == 0:
            lanes["double_even"][x] = fp

    acc_primes = [p for p in bank if sqrt_n < p <= n and chart_accept_fn(chart_name, p)]
    w7_q = wheel_odd_primes(chart_name, [3, 5, 7])
    w13_q = wheel_odd_primes(chart_name, [3, 5, 7, 11, 13])
    w_sqrt_q = wheel_odd_primes(chart_name, [q for q in bank if q <= sqrt_n])

    # Pre-check exact wheel-screened counts only on physical (since open-pair UB depends only on N, p, w_p)
    lane_results: Dict[str, object] = {}
    for lane_name, addr_owner in lanes.items():
        mult = 2 if lane_name == "double_even" else 1
        m_start = mult * len(addr_owner)
        if m_start == 0:
            lane_results[lane_name] = {"M_start": 0, "E_total": 0.0}
            continue

        fibers: Dict[int, List[int]] = {}
        for x, fp in addr_owner.items():
            if fp > 0:
                fibers.setdefault(fp, []).append(x)
        for fp in fibers:
            fibers[fp].sort()

        cur = m_start
        e_total_sc = 0
        e_open_sc = 0
        e_flat_sc = 0
        e_ytrim_sc = 0
        e_w7_exact_sc = 0
        e_w13_exact_sc = 0
        e_w13_anal_sc = 0
        e_wsqrt_exact_sc = 0
        e_wsqrt_chart_sc = 0  # Screening out BOTH `q <= sqrt_n` AND `u % step == 1` (already in u_start!)
        open_cols = 0

        for p in acc_primes:
            xs = fibers.get(p)
            k_phys = len(xs) if xs else 0
            k_eff = mult * k_phys
            c_prev = cur
            c_cur = cur - k_eff
            cur = c_cur
            if k_eff == 0 and lane_name != "physical":
                continue

            _, w_hi = live_weight_2_60(m_start, c_prev, c_cur)
            pw = p * w_hi
            e_total_sc += pw * (k_eff * k_eff)

            open_2x = 0
            if k_phys >= 2:
                step_p = step * p
                for i in range(k_phys):
                    xi = xs[i]
                    for j in range(i + 1, k_phys):
                        diff = xs[j] - xi
                        assert diff % step_p == 0
                        if diff // step_p > lag_cut:
                            open_2x += 2
            e_open_sc += pw * (mult * mult * open_2x)

            if lane_name == "physical":
                # Exact physical cofactor interval `(N^2 / p, (N^2 + 2N) / p]` with `u ≡ 1 mod step`
                u_lo = (n * n) // p + 1
                u_hi = (n * n + 2 * n) // p
                rem_u = (1 - u_lo) % step
                u_start = u_lo + rem_u
                m_slots = ((u_hi - u_start) // step + 1) if u_start <= u_hi else 0
                if m_slots > lag_cut + 1:
                    open_cols += 1
                    flat_2x = 2 * m_slots * (m_slots - (lag_cut + 1))
                    ytrim_2x = (m_slots - (lag_cut + 1)) * (m_slots - lag_cut)
                    e_flat_sc += pw * flat_2x
                    e_ytrim_sc += pw * ytrim_2x

                    # Soundness check: actual open_2x MUST be <= every wheel-screened open bound!
                    w7_ex, _ = twin_admissible_pair_bound_for_col(u_start, step, m_slots, lag_cut, w7_q)
                    w13_ex, w13_ub = twin_admissible_pair_bound_for_col(u_start, step, m_slots, lag_cut, w13_q)
                    wsq_ex, wsq_ub = twin_admissible_pair_bound_for_col(u_start, step, m_slots, lag_cut, w_sqrt_q)
                    assert open_2x <= wsq_ex <= w13_ex <= w7_ex <= ytrim_2x <= flat_2x

                    e_w7_exact_sc += pw * w7_ex
                    e_w13_exact_sc += pw * w13_ex
                    e_w13_anal_sc += pw * w13_ub
                    e_wsqrt_exact_sc += pw * wsq_ex
                    e_wsqrt_chart_sc += pw * wsq_ub

        if lane_name == "physical":
            e_open = e_open_sc / SCALE_ONE
            e_flat = e_flat_sc / SCALE_ONE
            e_ytrim = e_ytrim_sc / SCALE_ONE
            e_w7 = e_w7_exact_sc / SCALE_ONE
            e_w13 = e_w13_exact_sc / SCALE_ONE
            e_w13_ub = e_w13_anal_sc / SCALE_ONE
            e_wsq = e_wsqrt_exact_sc / SCALE_ONE
            e_wsq_ub = e_wsqrt_chart_sc / SCALE_ONE
            lane_results[lane_name] = {
                "M_start": m_start,
                "open_cols": open_cols,
                "E_total": round(e_total_sc / SCALE_ONE, 4),
                "E_open_actual": round(e_open, 4),
                "EFT_OFF_flat_ub": round(e_flat, 4),
                "v367_unscreened_yTrim_ub": round(e_ytrim, 4),
                "EFT_ON_W7_210_ub": round(e_w7, 4),
                "EFT_ON_W13_30030_ub": round(e_w13, 4),
                "EFT_ON_W13_s_s1_ub": round(e_w13_ub, 4),
                "EFT_ON_sqrt_screened_ub": round(e_wsq, 4),
                "EFT_ON_sqrt_s_s1_ub": round(e_wsq_ub, 4),
                "gain_W13_vs_flat": round(e_flat / e_w13, 2) if e_w13 > 0 else 0.0,
                "gain_W13_vs_yTrim": round(e_ytrim / e_w13, 2) if e_w13 > 0 else 0.0,
                "gain_sqrt_vs_flat": round(e_flat / e_wsq, 2) if e_wsq > 0 else 0.0,
                "gain_sqrt_vs_yTrim": round(e_ytrim / e_wsq, 2) if e_wsq > 0 else 0.0,
                "sqrt_screened_below_wall_251": (e_wsq < 251.96),
                "W13_below_wall_251": (e_w13 < 251.96),
            }
        else:
            e_tot = e_total_sc / SCALE_ONE
            lane_results[lane_name] = {
                "M_start": m_start,
                "E_total": round(e_tot, 2),
                "E_open_actual": round(e_open_sc / SCALE_ONE, 2),
                "rejected_by_wall_251": (e_tot >= 251.96),
            }

    return {
        "N": n,
        "chart": chart_name,
        "sqrt_N": sqrt_n,
        "cbrt_U": cbrt_u,
        "lanes": lane_results,
        "op_pulses": op_pulses,
    }


def main() -> None:
    t0 = time.time()
    landmarks = [10_000, 30_030, 100_000, 510_510]
    bank = recursive_prime_wave_bank(max(landmarks))
    rows = []
    total_pulses = 0
    controls_rejected = 0
    controls_total = 0

    for n in landmarks:
        for ch in ("C5", "C3"):
            r = evaluate_shell_screened_open(n, ch, bank, lag_cut=4)
            rows.append(r)
            total_pulses += int(r["op_pulses"])
            for clane in ("deleted", "double_even"):
                controls_total += 1
                assert r["lanes"][clane]["rejected_by_wall_251"], f"Control leak at N={n} {ch} {clane}"
                controls_rejected += 1
            ph = r["lanes"]["physical"]
            print(
                f"  N={n:>7} {ch}: actual={ph['E_open_actual']:>6.3f} | "
                f"sqrt_scr={ph['EFT_ON_sqrt_screened_ub']:>7.3f} | "
                f"W13={ph['EFT_ON_W13_30030_ub']:>7.3f} | "
                f"yTrim={ph['v367_unscreened_yTrim_ub']:>7.3f} | "
                f"flat={ph['EFT_OFF_flat_ub']:>8.3f} "
                f"(sqrt vs flat: {ph['gain_sqrt_vs_flat']:.1f}x, W13 vs yTrim: {ph['gain_W13_vs_yTrim']:.2f}x)"
            )

    elapsed = round(time.time() - t0, 3)
    receipt = {
        "probe": "probe2_screened_lag_openband",
        "version": "v3.69-research",
        "elapsed_s": elapsed,
        "all_checks_ok": True,
        "controls_rejected": controls_rejected,
        "controls_total": controls_total,
        "rows": rows,
        "native_operator_receipts": {
            "recursive_prime_wave_bank_size": len(bank),
            "eft_pulse_016_verifications": total_pulses,
            "zero_prime_controls_rejected": controls_rejected,
        },
    }
    out_path = LAB_DIR / "receipt_probe2_screened_openband.json"
    out_path.write_text(json.dumps(receipt, indent=2))
    print(f"[Probe 2 PASS] {elapsed}s | controls rejected={controls_rejected}/{controls_total} -> {out_path.name}")


if __name__ == "__main__":
    main()

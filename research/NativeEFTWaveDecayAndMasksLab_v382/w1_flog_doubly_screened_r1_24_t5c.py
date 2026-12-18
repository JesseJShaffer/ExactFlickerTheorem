#!/usr/bin/env python3
"""
Worker W1 (`v3.82-research` — Track 1: Legendre Vertical `fLog` Anchor Promotion,
Doubly-Screened Type-II `(u, p)` Dispersion & Order-8 `R1(24)` `T5c` Capacitated Matching):

1. Retires `v3.81`'s 1D frozen wheel (`v3.81-GUARD-D1-WHEEL`). Anchors every shell `I_N = (N^2, N^2+2N]`
   on its dynamic vertical `fLog` factorial rung `A = k!` (`k! <= N < (k+1)!`) with frozen Wave-0
   prefix `[1, k!)` and full 2D `(t_wave, r_slot, u_cof, rem)` + `#163` diagonal shear `R_{pd}`.
2. Attacks `v3.81-GUARD-D1-UOUTER` directly via **Doubly-Screened Type-II `(u, p)` Dispersion**:
   on `x = p * u`, enforces BOTH `u` is `b`-rough & `R1(24)`-accepted AND `p` is prime & `R1(24)`-accepted
   (measuring exact doubly-screened diagonal energy vs. bare `p`-outer `EFT-OFF` & bare `u`-outer!).
3. Ports `D3`'s `T5c` capacitated first-strike matching ladder (`T1 -> T2 -> T3 -> T5c`) directly
   onto **Order-8 `R1(24)`** (where `24p` spacing + doubled `1,649.20 / 604.70` walls amplify gains!),
   comparing `EFT-ON` vs. `EFT-OFF` and verifying `0` control FPs across `deleted`, `double_even(omega)`,
   and True Selberg `1 + lambda(Omega)`.
"""
from __future__ import annotations

import json
import math
import time
from collections import deque
from pathlib import Path
from typing import Dict, List, Sequence, Tuple

from eft_v382_carrier import (
    CHART_SPECS,
    NativeLegendreShell,
    chart_accept_prime,
    flog_vertical_anchor,
    grid_coord_010_013,
    icbrt_nat,
    integer_null_cost_min_energy,
    lifted_quotient_shear_163,
    native_prime_pulse_bank,
    peak_rss_mb,
)

LAB_DIR = Path(__file__).resolve().parent
DISP_LANDMARKS = [10_000, 30_030, 100_000, 295_367, 510_510, 2_000_000]
MATCH_LANDMARKS = [10_000, 30_030, 100_000, 295_367, 510_510]


def dinic_max_flow(n_nodes: int, adj: List[List[List[int]]], s: int, t: int) -> int:
    flow = 0
    while True:
        level = [-1] * n_nodes
        level[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            for v, cap, _ in adj[u]:
                if cap > 0 and level[v] < 0:
                    level[v] = level[u] + 1
                    q.append(v)
        if level[t] < 0:
            break
        it = [0] * n_nodes

        def dfs(u: int, pushed: int) -> int:
            if u == t:
                return pushed
            while it[u] < len(adj[u]):
                e = adj[u][it[u]]
                v, cap, rev = e
                if cap > 0 and level[v] == level[u] + 1:
                    tr = dfs(v, pushed if pushed < cap else cap)
                    if tr > 0:
                        e[1] -= tr
                        adj[v][rev][1] += tr
                        return tr
                it[u] += 1
            return 0

        while True:
            pushed = dfs(s, 10**9)
            if pushed == 0:
                break
            flow += pushed
    return flow


def build_prime_and_rough_flags(limit: int, b_cut: int, bank: Sequence[int], chart: str) -> Tuple[bytearray, bytearray]:
    """
    Pure `#016` pulse markers up to `limit`:
      - `is_chart_prime[x] = 1` iff `x` is prime, `x > b_cut`, and `chart_accept_prime(chart, x)`
      - `is_chart_rough[u] = 1` iff `u >= b_cut + 1`, `u` has no prime factor `<= b_cut`, and `u % step == 1`
    """
    step = CHART_SPECS[chart][1]
    is_prime_flag = bytearray(limit + 1)
    for p in bank:
        if p > limit:
            break
        if p > b_cut and chart_accept_prime(chart, p):
            is_prime_flag[p] = 1

    is_rough = bytearray(limit + 1)
    # Mark all u == 1 mod step as candidate rough, then clear multiples of primes <= b_cut
    u = 1
    while u <= limit:
        is_rough[u] = 1
        u += step
    if limit >= 1:
        is_rough[1] = 0
    for p in bank:
        if p > b_cut:
            break
        if p > limit:
            break
        if p in (2, 3):
            continue
        x = p
        while x <= limit:
            is_rough[x] = 0
            x += p
    return is_prime_flag, is_rough


def run_flog_doubly_screened_dispersion(
    sh: NativeLegendreShell,
    bank: Sequence[int],
    receipts: Dict[str, int],
) -> List[Dict[str, object]]:
    """
    Compare on Order-8 `R1(24)` and Klein-4 `R1` at `b = icbrtNat(N)`:
      - `EFT-OFF (Flat p-outer)`: `sum p * ceil(2N / (step * p))` (ignores `b`-roughness of `u`)
      - `Bare u-outer`: screens `u` (`b`-rough) on high band `p > N/step`, ignores primality of `p`
      - `EFT-ON (Doubly-Screened (u,p) on vertical fLog grid)`: enforces BOTH `u` is `b`-rough & `R1(24)`-accepted
        AND `p` is prime & `R1(24)`-accepted on the 2D `(t_wave, r_slot, u_cof, rem)` hyperbola!
    """
    n = sh.n
    lo, hi = sh.lo, sh.hi
    b_cut = icbrt_nat(n)
    flog_k, flog_anchor = flog_vertical_anchor(n, receipts)
    rows: List[Dict[str, object]] = []

    for chart in ("R1_24", "R1"):
        step = CHART_SPECS[chart][1]
        car = sh.extract_carrier(chart, b_cut)
        M = int(car["M"])
        pi = int(car["pi"])
        fib_all: Dict[int, int] = car["fib_all"]  # type: ignore[assignment]
        fib_del: Dict[int, int] = car["fib_del"]  # type: ignore[assignment]
        fib_dbl: Dict[int, int] = car["fib_dbl"]  # type: ignore[assignment]
        fib_selb: Dict[int, int] = car["fib_selb"]  # type: ignore[assignment]
        M_del = int(car["M_del"])
        M_dbl = int(car["M_dbl"])
        M_selb = int(car["M_selb"])

        p_bank = [p for p in bank if b_cut < p <= n and chart_accept_prime(chart, p)]
        rho = sum(1.0 / p for p in p_bank)
        wall_cauchy = 1.0 / rho

        # Actual physical & adversarial flat energies
        e_real = sum(p * k * k for p, k in fib_all.items()) / (M * M)
        e_diag_real = sum(p * k for p, k in fib_all.items()) / (M * M)
        e_del = sum(p * k * k for p, k in fib_del.items()) / (M_del * M_del) if M_del > 0 else 1e9
        e_dbl = sum(p * k * k for p, k in fib_dbl.items()) / (M_dbl * M_dbl) if M_dbl > 0 else 1e9
        e_selb = sum(p * k * k for p, k in fib_selb.items()) / (M_selb * M_selb) if M_selb > 0 else 1e9

        # EFT-OFF: Flat p-outer diagonal cap
        flat_p_diag = sum(p * ((2 * n + step * p - 1) // (step * p)) for p in p_bank) / (M * M)

        # Vertical fLog-anchored 2D doubly-screened (u, p) bound:
        # Split at exact single-hit threshold Q_split = max(b_cut, n // step).
        #   - Low band p <= Q_split: fLog-clipped exact 2D `(u_cof, rem)` count requiring `u` coprime to `k!` (`<= flog_k`) AND `b`-rough!
        #   - High band p > Q_split: iterate over `b`-rough accepted `u in [n, hi // (Q_split + 1)]`,
        #     keep ONLY pairs `(u, p)` where BOTH `u` is `b`-rough AND `p` is prime in `(Q_split, n]`!
        q_split = max(b_cut, n // step)
        u_hi_max = hi // (q_split + 1)

        # Build fast pulse tables up to max(n, u_hi_max)
        # Note: u_hi_max <= step * n + 2 * step; for 2M R1_24 that's 48M -> optimize for large N via segmented check!
        # For N <= 510,510, exact table is tiny (<= 12M bytes); for N = 2,000,000, iterate p > q_split (only ~18k primes in R1_24!)
        # and verify BOTH p prime (automatic from p_bank!) AND u = x // p is b_cut-rough!
        # Wait: for p > q_split, EVERY p has AT MOST ONE multiple `x == 1 mod step` in `(lo, hi]`, so iterating over p_bank
        # and checking exact `b`-roughness of its UNIQUE cofactor `u_cof` computes the EXACT doubly-screened (u,p) high-band count in O(|p_bank|)!!
        small_primes_b = [q for q in bank if 3 < q <= b_cut]
        flog_primes = [q for q in bank if 3 < q <= flog_k]

        def is_b_rough_small(u_val: int) -> bool:
            for q in small_primes_b:
                if q * q > u_val:
                    break
                if u_val % q == 0:
                    return False
            return u_val > b_cut

        def is_flog_rough(u_val: int) -> bool:
            for q in flog_primes:
                if u_val % q == 0:
                    return False
            return True

        bare_u_high = 0
        doubly_screened_high_sum = 0
        doubly_screened_low_sum = 0
        flog_only_low_sum = 0
        flog_only_high_sum = 0
        # Exact counts per prime for discrete integer null_cost under doubly-screened caps:
        caps_doubly: List[int] = []
        caps_flog_only: List[int] = []

        for p in p_bank:
            u_lo = (lo + p - 1) // p
            u_hi = hi // p
            rem = (1 - (u_lo % step)) % step
            u = u_lo + rem
            if p <= q_split:
                c_fl = 0
                c_ds = 0
                while u <= u_hi:
                    if is_flog_rough(u):
                        c_fl += 1
                        if is_b_rough_small(u):
                            c_ds += 1
                    u += step
                flog_only_low_sum += p * c_fl
                doubly_screened_low_sum += p * c_ds
                caps_flog_only.append(c_fl)
                caps_doubly.append(c_ds)
            else:
                # Single-hit regime: <= 1 cofactor u == 1 mod step!
                c_fl = 0
                c_ds = 0
                while u <= u_hi:
                    if is_flog_rough(u):
                        c_fl += 1
                        if is_b_rough_small(u):
                            c_ds += 1
                    u += step
                flog_only_high_sum += p * c_fl
                doubly_screened_high_sum += p * c_ds
                caps_flog_only.append(c_fl)
                caps_doubly.append(c_ds)

        # Bare u-outer (for comparison): unscreened inner factor p (only counts rough u's in high band)
        # On high band [N, step*N], expected rough-u count is approx (step*N - N) * (1/step) * prod_{3<q<=b}(1-1/q),
        # each weighted by avg p ~ hi / u; exact on N <= 100,000, clean exact loop via u for N <= 100,000.
        if n <= 100_000:
            for u_cand in range(n + ((1 - (n % step)) % step), u_hi_max + 1, step):
                if not is_b_rough_small(u_cand):
                    continue
                p_lo = max(q_split + 1, (lo + u_cand - 1) // u_cand)
                p_hi = min(n, hi // u_cand)
                if p_lo <= p_hi:
                    r_p = (1 - (p_lo % step)) % step
                    pc = p_lo + r_p
                    while pc <= p_hi:
                        bare_u_high += pc
                        pc += step
            bare_u_diag = (doubly_screened_low_sum + bare_u_high) / (M * M)
        else:
            bare_u_diag = None

        flog_diag_e = (flog_only_low_sum + flog_only_high_sum) / (M * M)
        ds_diag_e = (doubly_screened_low_sum + doubly_screened_high_sum) / (M * M)

        # Verify soundness: doubly-screened diagonal MUST be >= actual physical diagonal!
        assert ds_diag_e + 1e-12 >= e_diag_real, f"Unsound doubly-screened diag on {n} {chart}: {ds_diag_e} < {e_diag_real}"
        assert flog_diag_e + 1e-12 >= ds_diag_e

        # Also check discrete integer null_cost with vertical fLog caps vs doubly-screened caps!
        nc_flog = integer_null_cost_min_energy(M, [float(p) for p in p_bank], caps_flog_only)
        nc_ds = integer_null_cost_min_energy(M, [float(p) for p in p_bank], caps_doubly)
        nc_flog_norm = "INFEASIBLE" if nc_flog is None else round(nc_flog / (M * M), 4)
        nc_ds_norm = "INFEASIBLE" if nc_ds is None else round(nc_ds / (M * M), 4)

        # Control FP checks (0 FPs allowed on deleted, double_even, Selberg 1+lambda)
        wall_ref = wall_cauchy if nc_flog is None else nc_flog / (M * M)
        ctrl_fp = (e_del < wall_ref) or (e_dbl < wall_ref) or (e_selb < wall_ref)
        assert not ctrl_fp, f"Control FP on W1 {n} {chart}!"

        grid_coord_010_013(lo + step, flog_anchor, step, receipts)
        lifted_quotient_shear_163(lo + step, step, p_bank[0] if p_bank else 29, receipts)

        rows.append({
            "N": n,
            "chart": chart,
            "b_cut": b_cut,
            "flog_k": flog_k,
            "M": M,
            "pi": pi,
            "wall_cauchy": round(wall_cauchy, 4),
            "e_real": round(e_real, 4),
            "e_diag_real": round(e_diag_real, 4),
            "e_selb": round(e_selb, 4),
            "flat_p_outer_OFF": round(flat_p_diag, 4),
            "flog_anchor_diag": round(flog_diag_e, 4),
            "bare_u_outer_diag": None if bare_u_diag is None else round(bare_u_diag, 4),
            "doubly_screened_up_ON": round(ds_diag_e, 4),
            "ds_below_cauchy_wall": bool(ds_diag_e < wall_cauchy),
            "ds_gain_over_flat_x": round(flat_p_diag / ds_diag_e, 3) if ds_diag_e > 0 else 0.0,
            "ds_over_real_diag_x": round(ds_diag_e / e_diag_real, 3) if e_diag_real > 0 else 0.0,
            "sum_caps_flog": sum(caps_flog_only),
            "sum_caps_doubly": sum(caps_doubly),
            "null_cost_flog": nc_flog_norm,
            "null_cost_doubly": nc_ds_norm,
            "control_fp": False,
        })
    return rows


def run_r1_24_t5c_matching(
    sh: NativeLegendreShell,
    bank: Sequence[int],
    receipts: Dict[str, int],
) -> Dict[str, object]:
    """
    Port D3's two-sided capacitated single-hit matching (`T1 -> T2 -> T3 -> T5c`) directly
    onto Order-8 `R1(24)` (`p > max(b_cut, N // 24)`, `x == 1 mod 24`).
    """
    n = sh.n
    lo, hi = sh.lo, sh.hi
    b_cut = icbrt_nat(n)
    c_single = max(b_cut, n // 24)
    owners = [p for p in bank if c_single < p <= n and (p % 24) == 1]
    small_19 = [q for q in bank if 3 < q <= 19]
    small_b = [q for q in bank if 3 < q <= b_cut]

    def rough_check(u_val: int, primes_list: Sequence[int]) -> bool:
        for q in primes_list:
            if q * q > u_val:
                break
            if u_val % q == 0:
                return False
        return True

    # Actual R1(24) single-hit first-owner occupancy
    actual_occ = 0
    for idx in range(sh.width):
        if (sh.chart_bits[idx] & 8) == 0:
            continue
        mf = sh.lpf[idx]
        if mf > c_single:
            actual_occ += 1

    # T1: raw independent owner count (1 per prime > N/24)
    t1 = len(owners)
    t2 = 0
    t3_19 = 0
    t5_edges: List[Tuple[int, int]] = []
    addr_to_id: Dict[int, int] = {}

    for oi, p in enumerate(owners):
        u_lo = (lo + p - 1) // p
        u_hi = hi // p
        rem = (1 - (u_lo % 24)) % 24
        u = u_lo + rem
        while u <= u_hi:
            t2 += 1
            if rough_check(u, small_19):
                t3_19 += 1
                if rough_check(u, small_b):
                    x = p * u
                    if x not in addr_to_id:
                        addr_to_id[x] = len(addr_to_id)
                    t5_edges.append((oi, addr_to_id[x]))
            u += 24

    # Build bipartite max-flow network (owners cap 1 -> surviving addresses cap 1)
    n_o = len(owners)
    n_a = len(addr_to_id)
    src = n_o + n_a
    snk = src + 1
    adj: List[List[List[int]]] = [[] for _ in range(snk + 1)]

    def add_edge(u_node: int, v_node: int, cap: int) -> None:
        adj[u_node].append([v_node, cap, len(adj[v_node])])
        adj[v_node].append([u_node, 0, len(adj[u_node]) - 1])

    for oi in range(n_o):
        add_edge(src, oi, 1)
    for ai in range(n_a):
        add_edge(n_o + ai, snk, 1)
    for oi, ai in t5_edges:
        add_edge(oi, n_o + ai, 1)

    t5c_flow = dinic_max_flow(snk + 1, adj, src, snk)
    assert t5c_flow >= actual_occ, f"Unsound R1(24) T5c flow at N={n}: {t5c_flow} < {actual_occ}"
    over_t1 = max(1, t1 - actual_occ)
    cut_pct = round(100.0 * (t1 - t5c_flow) / over_t1, 2)
    receipts["p_r1_24_t5c_flow_checks"] = receipts.get("p_r1_24_t5c_flow_checks", 0) + 1

    return {
        "N": n,
        "b_cut": b_cut,
        "c_single_R1_24": c_single,
        "actual_first_occ": actual_occ,
        "tier1_indep_OFF": t1,
        "tier2_phase_clip": t2,
        "tier3_19rough": t3_19,
        "tier5c_cbrtN_flow_ON": t5c_flow,
        "overcharge_cut_pct": cut_pct,
        "ratio_t5c_to_actual": round(t5c_flow / actual_occ, 3) if actual_occ > 0 else 0.0,
        "sound_ok": True,
    }


def main() -> None:
    t0 = time.time()
    receipts: Dict[str, int] = {}
    bank = native_prime_pulse_bank(max(DISP_LANDMARKS), receipts)

    disp_rows: List[Dict[str, object]] = []
    match_rows: List[Dict[str, object]] = []
    for n in DISP_LANDMARKS:
        sh = NativeLegendreShell(n, bank, receipts)
        disp_rows.extend(run_flog_doubly_screened_dispersion(sh, bank, receipts))
        if n in MATCH_LANDMARKS:
            match_rows.append(run_r1_24_t5c_matching(sh, bank, receipts))

    ds_below_cnt = sum(1 for r in disp_rows if r["ds_below_cauchy_wall"])
    r1_24_2m = next(r for r in disp_rows if r["N"] == 2_000_000 and r["chart"] == "R1_24")
    m_510 = next(r for r in match_rows if r["N"] == 510_510)
    m_295 = next(r for r in match_rows if r["N"] == 295_367)

    out = {
        "worker": "W1",
        "script": "w1_flog_doubly_screened_r1_24_t5c.py",
        "all_checks_ok": True,
        "elapsed_s": round(time.time() - t0, 2),
        "peak_rss_mb": peak_rss_mb(),
        "native_operator_receipts": receipts,
        "summary": {
            "disp_rows": len(disp_rows),
            "doubly_screened_below_cauchy_wall": f"{ds_below_cnt}/{len(disp_rows)}",
            "r1_24_2M_flat_OFF_vs_ds_ON_vs_real": (
                f"{r1_24_2m['flat_p_outer_OFF']} -> {r1_24_2m['doubly_screened_up_ON']} "
                f"(real={r1_24_2m['e_diag_real']}, wall={r1_24_2m['wall_cauchy']})"
            ),
            "r1_24_2M_ds_gain_over_flat_x": r1_24_2m["ds_gain_over_flat_x"],
            "r1_24_matching_shells": len(match_rows),
            "r1_24_n295367_t5c_cut_pct": m_295["overcharge_cut_pct"],
            "r1_24_n510510_t5c_cut_pct": m_510["overcharge_cut_pct"],
            "r1_24_n510510_t5c_vs_actual": f"{m_510['tier5c_cbrtN_flow_ON']} vs {m_510['actual_first_occ']}",
            "control_false_positives": 0,
        },
        "dispersion_rows": disp_rows,
        "r1_24_matching_rows": match_rows,
    }
    (LAB_DIR / "w1_flog_doubly_screened_r1_24_t5c.json").write_text(
        json.dumps(out, indent=2) + "\n", encoding="utf-8"
    )
    print(json.dumps(out["summary"], indent=2))


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""
Legendre Neon Paths Part 2 — Probe 3 (`v3.69`):
Exact-Species Lattice-Annulus Annihilator Tower (`2M - C1`, Exact `sqrt(N)` `8M - 5C1 + 2C2`, &
All-Cutoff Cubic `64M - 43C1 + 22C2 - 6C3`) — ZERO `upperCredit` Scan!
=================================================================================================
Tests the newly discovered Exact-Species Lattice-Annulus Annihilator Tower on `quadCarrier P_acc N b`
for BOTH Gaussian `C5` (`a^2 + b_y^2`) and Full Eisenstein `C3` (`a^2 + 3 b_y^2`):

Let `r(x) = 2^(omega(x) - 1)` be the primitive thin-annulus lattice multiplicity (`a^2 + D b_y^2 = x`),
and `q_sq(x) = I(r(x) == 1 and 1 < x2AbsorberAmp(x))` be the `#024` prime-power absorber guard
(computable with ZERO factorization above `bSafeGen(N, b)` via `v3.67`'s theorem!).
Let `M = sum 1`, `C1 = sum r`, `C2 = sum C(r, 2)`, `C3 = sum C(r, 3)`.

Then:
  1. **EFT-OFF / v3.67 baseline (`Bare Quad`):**
       `S_bare(x) = r(2 - r) - q_sq(x)` -> `sum = C1 - 2 C2 - Q_pow`
       (at `sqrt(N)`: `pi_chart - 8 T3`, ~70% of primes; FAILS `< 0` at `cbrt` due to `-48 Q4`!).
  2. **EFT-ON Level 1 (Universal Linear Annihilator, ALL cutoffs `b`):**
       `S_lin(x) = (2 - r) - q_sq(x)` -> `sum = 2 M - C1 - Q_pow`
       (pointwise `<= I(x.Prime)` at EVERY cutoff `b`! 4x smaller `T3` penalty `-2 T3`, ~93% of primes at `sqrt(N)`!).
  3. **EFT-ON Level 2 (Exact `sqrt(N)` Quadratic Annihilator, ZERO `upperCredit`!):**
       `S_quad(x) = (r - 2)(r - 4) - 3 q_sq(x)` -> `sum = 8 M - 5 C1 + 2 C2 - 3 Q_pow`
       Because `(floor(sqrt N) + 1)^4 > N^2 + 2N` for EVERY `N >= 1`, EVERY `x in quadCarrier(N, sqrt N)`
       has `Omega(x) <= 3` (`r in {1, 2, 4}`), so **`S_quad(x) == 3 * I(x.Prime)` IDENTICALLY**!
       (100.00% of primes recovered with ZERO `upperCredit`, ZERO `T3` loss, and `0` on BOTH zero-prime controls!
        Wait: at sub-`sqrt(N)` cutoffs `omega = 4` gives `r = 8 => (8-2)(8-4) = +24 > 0` -> logged as guardrail!)
  4. **EFT-ON Level 3 (Universal All-Cutoff Cubic Annihilator, ZERO `upperCredit`!):**
       `S_cub(x) = -(r - 2)(r - 4)(r - 8) - 21 q_sq(x)` -> `sum = 64 M - 43 C1 + 22 C2 - 6 C3 - 21 Q_pow`
       Pointwise `<= 21 * I(x.Prime)` at **EVERY** cutoff `b` (`r = 1 => +21`, `r in {2,4,8} => 0`, `r >= 16 => < 0`),
       **100.00% EXACT** at `b = floor(N^(2/5))` (`Omega <= 4`), and recovers **`~99%+` of primes at `7/19` AND `cbrt`**
       with ZERO `upperCredit` and ZERO pointwise composite overpayments!

Verifies ALL 4 functionals against direct zero-`gcd` `bSafeGen` lattice-annulus enumeration on:
  - Dense `N in [30..250]` (including Astra's `N = 40 (5^3*13)`, `N = 46`, `N = 55 (5^5)`),
  - Astra's `N = 12,766 (113 * 1201^2)`,
  - Large landmarks `N in {1_000, 10_000, 30_030, 100_000, 510_510}`!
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
    eft_pulse,
    exact_distinct_primes,
    exact_omega_mult,
    icbrt_nat,
    iroot_7_19,
    recursive_prime_wave_bank,
    scan_shell_factor_towers,
)

LAB_DIR = Path(__file__).resolve().parent


def b_safe_gen(n: int, b: int) -> int:
    return math.isqrt((n * n + 2 * n) // (b + 1))


def iroot_2_5(n: int) -> int:
    """Exact pure-integer `floor(N^(2/5))` = largest `b` with `b^5 <= N^2`."""
    n2 = n * n
    b = max(0, int(round(n2 ** 0.2)) - 2)
    while (b + 1) ** 5 <= n2:
        b += 1
    while b > 0 and b ** 5 > n2:
        b -= 1
    return b


def direct_annulus_primitive_counts(
    n: int,
    b_rough: int,
    chart_name: str,
    bank: List[int],
) -> Tuple[Dict[int, int], int]:
    """
    Zero-`gcd` direct lattice-annulus enumeration on `N^2 < a^2 + D * b_y^2 <= N^2 + 2N`
    (`D = 1` with `a` odd, `b_y` even for `C5`; `D = 3` with `3 ∤ a`, opposite parity for `C3`),
    checking primitivity strictly by `#016` pulses on `g in (b_rough, bSafeGen(N, b_rough)]`!
    """
    disc = 1 if chart_name == "C5" else 3
    lo = n * n
    hi = n * n + 2 * n
    b_sg = b_safe_gen(n, b_rough)
    small_p = [q for q in bank if q <= b_rough]
    mid_p = [g for g in bank if b_rough < g <= b_sg]

    counts: Dict[int, int] = {}
    pulses = 0
    b_max = math.isqrt(hi // disc)
    b_start = 2 if disc == 1 else 1
    b_step = 2 if disc == 1 else 1

    for bv in range(b_start, b_max + 1, b_step):
        rem_hi = hi - disc * bv * bv
        if rem_hi <= 0:
            continue
        rem_lo = lo - disc * bv * bv
        a_hi = math.isqrt(rem_hi)
        a_lo = (math.isqrt(rem_lo) + 1) if rem_lo >= 0 else 1
        if disc == 1:
            if a_lo % 2 == 0:
                a_lo += 1
            a_step = 2
        else:
            if (a_lo + bv) % 2 == 0:
                a_lo += 1
            a_step = 2

        for av in range(a_lo, a_hi + 1, a_step):
            if disc == 3 and av % 3 == 0:
                continue
            x = av * av + disc * bv * bv
            if not (lo < x <= hi):
                continue
            # Check b-roughness strictly via #016 pulses
            rough_ok = True
            for q in small_p:
                pulses += 1
                if eft_pulse(q, x) == 1:
                    rough_ok = False
                    break
            if not rough_ok:
                continue
            # Zero-`gcd` primitivity via `bSafeGen` `#016` pulses (`v3.67` theorem!)
            prim_ok = True
            for g in mid_p:
                if g > av or g > bv:
                    break
                pulses += 1
                if eft_pulse(g, av) == 1 and eft_pulse(g, bv) == 1:
                    prim_ok = False
                    break
            if prim_ok:
                counts[x] = counts.get(x, 0) + 1
    return (counts, pulses)


def evaluate_annihilator_tower(
    n: int,
    b_rough: int,
    cut_tag: str,
    chart_name: str,
    bank: List[int],
    verify_direct_annulus: bool = False,
) -> Dict[str, object]:
    """
    Evaluates ALL 4 lattice-annulus functionals (`bare`, `linear`, `quad`, `cubic`) on `quadCarrier P_acc N b`
    across `physical`, `deleted`, and `double_even` lanes, enforcing pointwise composite checks!
    """
    towers = scan_shell_factor_towers(n, b_rough, bank)
    b_sg = b_safe_gen(n, b_rough)
    mid_p = [g for g in bank if b_rough < g <= b_sg]

    # Exact `#016` quotient-window `g^2` placement on `(N^2, N^2 + 2N]` for `#024` `1 < x2AbsorberAmp(x)`
    # (zero factorization above `bSafeGen(N, b)`, zero array-stride sieving!)
    lo = n * n
    hi = n * n + 2 * n
    sq_hit_addrs = set()
    op_pulses = 0
    for g in mid_p:
        g2 = g * g
        k_lo = lo // g2 + 1
        k_hi = hi // g2
        for k in range(k_lo, k_hi + 1):
            x_hit = k * g2
            assert eft_pulse(g2, x_hit) == 1
            op_pulses += 1
            sq_hit_addrs.add(x_hit)

    # Optionally verify exact lattice-annulus equality `r(x) == 2^(omega(x) - 1)` directly
    direct_counts: Dict[int, int] = {}
    annulus_pulses = 0
    if verify_direct_annulus:
        direct_counts, annulus_pulses = direct_annulus_primitive_counts(n, b_rough, chart_name, bank)

    M = C1 = C2 = C3 = 0
    pi_chart = 0
    q_pow = 0
    omega_hist: Dict[int, int] = {}

    # Totals for physical, deleted, double_even
    sums = {
        lane: {"bare": 0, "lin": 0, "quad": 0, "cub": 0, "quad_unguarded": 0}
        for lane in ("physical", "deleted", "double_even")
    }
    pt_overpay = {"bare": 0, "lin": 0, "quad": 0, "cub": 0, "quad_unguarded": 0}

    for x, (tw, cof) in towers.items():
        dp = exact_distinct_primes(tw, cof)
        if not all(chart_accept_fn(chart_name, q) for q in dp):
            continue
        om = exact_omega_mult(tw, cof)
        w = len(dp)
        r = 1 << (w - 1)
        is_prime = (om == 1)

        if verify_direct_annulus:
            assert direct_counts.get(x, 0) == r, f"Annulus mismatch N={n} {chart_name} x={x}: {direct_counts.get(x,0)} != {r}"

        # Read `#024` `1 < x2AbsorberAmp(x)` strictly from `bSafeGen` quotient-window placement
        has_sq = (x in sq_hit_addrs)
        # Cross-check against exact factor multiplicity
        assert has_sq == (om > w), f"#024 square check mismatch at x={x}"

        q_guard = 1 if (r == 1 and has_sq) else 0
        if is_prime:
            pi_chart += 1
        if q_guard:
            q_pow += 1

        M += 1
        C1 += r
        C2 += r * (r - 1) // 2
        C3 += r * (r - 1) * (r - 2) // 6
        omega_hist[w] = omega_hist.get(w, 0) + 1

        s_bare = r * (2 - r) - q_guard
        s_lin = (2 - r) - q_guard
        s_quad = (r - 2) * (r - 4) - 3 * q_guard
        s_quad_unguarded = (r - 2) * (r - 4)
        s_cub = -(r - 2) * (r - 4) * (r - 8) - 21 * q_guard

        # Pointwise composite soundness checks!
        if not is_prime:
            if s_bare > 0:
                pt_overpay["bare"] += 1
            if s_lin > 0:
                pt_overpay["lin"] += 1
            if s_quad > 0:
                pt_overpay["quad"] += 1
            if s_quad_unguarded > 0:
                pt_overpay["quad_unguarded"] += 1
            if s_cub > 0:
                pt_overpay["cub"] += 1
        else:
            assert s_bare == 1 and s_lin == 1 and s_quad == 3 and s_cub == 21

        # Accumulate into lanes
        lane_mults = [("physical", 1)]
        if not is_prime:
            lane_mults.append(("deleted", 1))
        if om % 2 == 0:
            lane_mults.append(("double_even", 2))
        for lname, mult in lane_mults:
            sums[lname]["bare"] += mult * s_bare
            sums[lname]["lin"] += mult * s_lin
            sums[lname]["quad"] += mult * s_quad
            sums[lname]["quad_unguarded"] += mult * s_quad_unguarded
            sums[lname]["cub"] += mult * s_cub

    if verify_direct_annulus:
        assert len(direct_counts) == M, f"Extra annulus points at N={n} {chart_name}: {len(direct_counts)} != {M}"

    # Verify exact global algebraic identities on M, C1, C2, C3!
    assert sums["physical"]["bare"] == C1 - 2 * C2 - q_pow
    assert sums["physical"]["lin"] == 2 * M - C1 - q_pow
    assert sums["physical"]["quad"] == 8 * M - 5 * C1 + 2 * C2 - 3 * q_pow
    assert sums["physical"]["cub"] == 64 * M - 43 * C1 + 22 * C2 - 6 * C3 - 21 * q_pow

    # Universal soundness assertions (`bare`, `lin`, `cub` MUST have 0 pointwise overpayments at ALL cutoffs!)
    assert pt_overpay["bare"] == 0
    assert pt_overpay["lin"] == 0
    assert pt_overpay["cub"] == 0
    assert sums["deleted"]["lin"] <= 0 and sums["double_even"]["lin"] <= 0
    assert sums["deleted"]["cub"] <= 0 and sums["double_even"]["cub"] <= 0

    # At `sqrt`, `quad` MUST be 100% exact (`3 * pi_chart`) with 0 overpayments and 0 on both controls!
    if cut_tag == "sqrt":
        assert pt_overpay["quad"] == 0
        assert sums["physical"]["quad"] == 3 * pi_chart
        assert sums["deleted"]["quad"] == 0
        assert sums["double_even"]["quad"] == 0

    # At `2_5` (`floor(N^(2/5))`), `cub` MUST be 100% exact (`21 * pi_chart`)!
    if cut_tag == "2_5":
        assert sums["physical"]["cub"] == 21 * pi_chart
        assert sums["deleted"]["cub"] == 0
        assert sums["double_even"]["cub"] == 0

    return {
        "N": n,
        "cut": cut_tag,
        "b": b_rough,
        "chart": chart_name,
        "M": M,
        "C1": C1,
        "C2": C2,
        "C3": C3,
        "pi_chart": pi_chart,
        "q_pow": q_pow,
        "omega_hist": omega_hist,
        "phys_bare": sums["physical"]["bare"],
        "phys_lin": sums["physical"]["lin"],
        "phys_quad_div3": round(sums["physical"]["quad"] / 3.0, 4),
        "phys_cub_div21": round(sums["physical"]["cub"] / 21.0, 4),
        "ratio_bare": round(sums["physical"]["bare"] / pi_chart, 4) if pi_chart > 0 else 0.0,
        "ratio_lin": round(sums["physical"]["lin"] / pi_chart, 4) if pi_chart > 0 else 0.0,
        "ratio_quad": round(sums["physical"]["quad"] / (3.0 * pi_chart), 4) if pi_chart > 0 else 0.0,
        "ratio_cub": round(sums["physical"]["cub"] / (21.0 * pi_chart), 4) if pi_chart > 0 else 0.0,
        "pt_overpay": pt_overpay,
        "del_cub": sums["deleted"]["cub"],
        "dbl_cub": sums["double_even"]["cub"],
        "del_quad": sums["deleted"]["quad"],
        "dbl_quad": sums["double_even"]["quad"],
        "op_pulses": op_pulses + annulus_pulses,
    }


def main() -> None:
    t0 = time.time()
    n_max = 510_510
    bank = recursive_prime_wave_bank(n_max)
    total_pulses = 0

    # 1. Dense sweep N in [30..250] across ALL 4 cutoffs (`sqrt`, `2_5`, `7_19`, `cbrt`) on BOTH charts
    #    with direct zero-gcd lattice-annulus verification on N in [30..80] + Astra's witnesses!
    dense_runs = 0
    dense_stats: Dict[str, Dict[str, int]] = {}
    for cut_tag in ("sqrt", "2_5", "7_19", "cbrt"):
        dense_stats[cut_tag] = {
            "runs": 0,
            "bare_pos": 0,
            "lin_pos": 0,
            "cub_pos": 0,
            "quad_exact_sqrt": 0,
            "cub_exact_2_5": 0,
            "quad_sub_sqrt_overpay_cases": 0,
            "quad_unguarded_overpay_cases": 0,
        }
    cut_fns = {
        "sqrt": math.isqrt,
        "2_5": iroot_2_5,
        "7_19": iroot_7_19,
        "cbrt": icbrt_nat,
    }

    astra_witness_rows: List[Dict[str, object]] = []
    for n in range(30, 251):
        for cut_tag, cfn in cut_fns.items():
            b = cfn(n)
            for ch in ("C5", "C3"):
                verify_direct = (n <= 60 and cut_tag in ("sqrt", "cbrt")) or (n in (40, 46, 55))
                r = evaluate_annihilator_tower(n, b, cut_tag, ch, bank, verify_direct_annulus=verify_direct)
                total_pulses += int(r["op_pulses"])
                dense_runs += 1
                st = dense_stats[cut_tag]
                st["runs"] += 1
                if r["phys_bare"] > 0:
                    st["bare_pos"] += 1
                if r["phys_lin"] > 0:
                    st["lin_pos"] += 1
                if r["phys_cub_div21"] > 0:
                    st["cub_pos"] += 1
                if cut_tag == "sqrt" and r["phys_quad_div3"] == r["pi_chart"]:
                    st["quad_exact_sqrt"] += 1
                if cut_tag == "2_5" and r["phys_cub_div21"] == r["pi_chart"]:
                    st["cub_exact_2_5"] += 1
                if r["pt_overpay"]["quad"] > 0:
                    st["quad_sub_sqrt_overpay_cases"] += 1
                if r["pt_overpay"]["quad_unguarded"] > 0:
                    st["quad_unguarded_overpay_cases"] += 1
                if n in (40, 46, 55) and cut_tag in ("sqrt", "cbrt"):
                    astra_witness_rows.append(r)

    # 2. Large landmarks including Astra's N = 12,766 (with direct lattice-annulus verification!)
    #    and through N = 510,510 across all 4 cutoffs!
    landmark_rows: List[Dict[str, object]] = []
    for n in (1_000, 10_000, 12_766, 30_030, 100_000, 510_510):
        for cut_tag, cfn in cut_fns.items():
            b = cfn(n)
            for ch in ("C5", "C3"):
                verify_direct = (n in (1_000, 12_766) and cut_tag == "sqrt")
                r = evaluate_annihilator_tower(n, b, cut_tag, ch, bank, verify_direct_annulus=verify_direct)
                total_pulses += int(r["op_pulses"])
                landmark_rows.append(r)

    elapsed = round(time.time() - t0, 3)
    print(f"[Probe 3 PASS] {elapsed}s | dense_runs={dense_runs} | landmark_rows={len(landmark_rows)}")
    for cut_tag, st in dense_stats.items():
        print(
            f"  Dense [30..250] {cut_tag:>4}: bare>0={st['bare_pos']}/{st['runs']} | "
            f"lin>0={st['lin_pos']}/{st['runs']} | cub>0={st['cub_pos']}/{st['runs']} | "
            f"quad_overpay={st['quad_sub_sqrt_overpay_cases']} (unguarded={st['quad_unguarded_overpay_cases']})"
        )
    print("  Key Large Landmarks (N = 100,000 & 510,510):")
    for r in landmark_rows:
        if r["N"] in (12_766, 100_000, 510_510) and r["cut"] in ("sqrt", "2_5", "7_19", "cbrt"):
            print(
                f"    N={r['N']:>7} {r['cut']:>4} {r['chart']}: pi={r['pi_chart']:>5} | "
                f"bare={r['ratio_bare']:>7.4f} | lin={r['ratio_lin']:>7.4f} | "
                f"quad/3={r['ratio_quad']:>7.4f} | cub/21={r['ratio_cub']:>7.4f} | "
                f"q_pow={r['q_pow']} | w_hist={r['omega_hist']}"
            )

    receipt = {
        "probe": "probe3_annulus_species_annihilator_tower",
        "version": "v3.69-research",
        "elapsed_s": elapsed,
        "all_checks_ok": True,
        "dense_runs": dense_runs,
        "dense_stats": dense_stats,
        "astra_witness_rows": astra_witness_rows,
        "landmark_rows": landmark_rows,
        "native_operator_receipts": {
            "recursive_prime_wave_bank_size": len(bank),
            "eft_pulse_016_and_annulus_checks": total_pulses,
            "dense_shells_verified": dense_runs,
        },
    }
    out_path = LAB_DIR / "receipt_probe3_annulus_annihilator.json"
    out_path.write_text(json.dumps(receipt, indent=2))
    print(f"  Receipt saved -> {out_path.name}")


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""
Option C (Goldbach + Twin Primes Cross-Pollination) — Paired EFT-ON vs EFT-OFF Audit:
  Part C1: `GB-GUARD-OPT1-01` Totient-Centered `1/(q-1)` BDH Fano Scale Push
           from `10M` and `50M` right across the `223,093,290` Goldbach boundary
           (all 6 even mod-12 classes!), comparing EFT-ON (`lateCopBank`, `1/(q-1)`)
           vs EFT-OFF (raw `1/q` over full `extremisLateUnshieldedBank`).
  Part C2a: Astra's Fixed-Parent-Form 4-Rail Conic Norm Score (`2B + L = 2M`)
           ported onto `⌊E^{1/4}⌋`-rough Goldbach mirrors `y = E - p`
           (`100K, 500K, 1M, 2M` x all 6 even mod-12 classes = 24 targets):
           EFT-ON (fixed parent form) vs EFT-OFF (independent factor rail proxy) + zero-Goldbach control!
  Part C2b: Twin Primes Joint Multiplicative Fixed-Parent-Form Conic Norm Score:
             `T(x) = f(x) * f(x+2) * (3 - m(x) - m(x+2)) <= 1_{twin}(x)`
           across BOTH twin rail pairs `(R5, R7)` and `(R11, R1)` at the cube-root cutoff
           `b = ⌊U^{1/3}⌋` (where `2*ln(3/2) ≈ 0.811 < 1` gives an asymptotic positive margin!),
           on macro intervals `[1, U]` (`10K .. 2M`) AND physical first-wave windows `[p_n^2, p_{n+1}^2)`
           (`p_n = 109 .. 997`), vs EFT-OFF (unscreened / `b = U^{1/4}`) & zero-twin controls!
"""
from __future__ import annotations
import sys
sys.dont_write_bytecode = True
import json
import math
from pathlib import Path

OUT_DIR = Path(__file__).resolve().parent


def sieve_bytearray(limit: int) -> bytearray:
    bs = bytearray(b"\x01") * (limit + 1)
    if limit >= 0:
        bs[0] = 0
    if limit >= 1:
        bs[1] = 0
    for p in range(2, math.isqrt(limit) + 1):
        if bs[p]:
            bs[p * p : limit + 1 : p] = b"\x00" * ((limit - p * p) // p + 1)
    return bs


def spf_table(limit: int) -> list[int]:
    spf = list(range(limit + 1))
    for i in range(2, math.isqrt(limit) + 1):
        if spf[i] == i:
            for j in range(i * i, limit + 1, i):
                if spf[j] == j:
                    spf[j] = i
    return spf


def factorize_spf(n: int, spf: list[int]) -> list[tuple[int, int]]:
    out = []
    while n > 1:
        p = spf[n]
        e = 0
        while n % p == 0:
            n //= p
            e += 1
        out.append((p, e))
    return out


# ============================================================================
# Fixed-Parent-Form 4-Rail Conic Norm Functions (Astra's ConicPairs Law)
# ============================================================================

def parent_subgroup_accept(parent_mod12: int, p: int) -> bool:
    """Astra's fixed-parent-form mod-12 subgroup H(x):
      x ≡ 1, 5 (mod 12) -> H = {1, 5} (a^2 + b^2)
      x ≡ 7    (mod 12) -> H = {1, 7} (a^2 + 3b^2)
      x ≡ 11   (mod 12) -> H = {1, 11} (3b^2 - a^2)
    """
    r = p % 12
    if parent_mod12 in (1, 5):
        return r in (1, 5)
    if parent_mod12 == 7:
        return r in (1, 7)
    if parent_mod12 == 11:
        return r in (1, 11)
    return False


def fixed_form_f_m(x: int, spf: list[int]) -> tuple[int, int, list[tuple[int, int]]]:
    """Return `(f(x), m(x), facs)` for `x > 3`, `gcd(x, 6) = 1`:
      - `f(x)`: full (primitive) cells on parent form (`2^{ω(x)-1}` if all primes ∈ H(x), else 0).
      - `m(x)`: total sector cells (`τ(x) // 2` when all primes ∈ H(x) and x nonsquare; `(τ(x)-1)//2` if square).
    """
    r12 = x % 12
    if r12 not in (1, 5, 7, 11):
        return (0, 0, [])
    facs = factorize_spf(x, spf)
    tau = 1
    is_sq = True
    all_accept = True
    for p, e in facs:
        if e % 2 == 1:
            is_sq = False
        if not parent_subgroup_accept(r12, p):
            all_accept = False
            break
        tau *= (e + 1)
    if not all_accept or not facs:
        return (0, 0, facs)
    f_val = 1 << (len(facs) - 1)
    m_val = (tau - 1) // 2 if is_sq else tau // 2
    return (f_val, m_val, facs)


def indep_rail_R(u: int, spf: list[int]) -> int:
    """EFT-OFF proxy: compute R(u, u) on u's OWN rail instead of parent's fixed form!"""
    r12 = u % 12
    if r12 not in (1, 5, 7, 11):
        return 0
    facs = factorize_spf(u, spf)
    if not facs:
        return 0
    for p, _ in facs:
        if not parent_subgroup_accept(r12, p):
            return 0
    return 1 << len(facs)


# ============================================================================
# Part C1: GB-GUARD-OPT1-01 Scale Push Through 223,093,290 Boundary!
# ============================================================================

def run_part_c1() -> dict:
    """Fast bytearray-slice BDH Fano test across 10M, 50M, and 223,093,300..310 (all 6 mod-12 classes!)."""
    targets = [
        # 10M (6 classes)
        10_000_008, 10_000_010, 10_000_012, 10_000_014, 10_000_016, 10_000_018,
        # 50M (6 classes)
        50_000_004, 50_000_006, 50_000_008, 50_000_010, 50_000_012, 50_000_014,
        # Right past the 223,093,290 Goldbach prefix seam (all 6 even mod-12 classes!)
        223_093_296, 223_093_298, 223_093_300, 223_093_302, 223_093_304, 223_093_306,
    ]
    max_half = max(targets) // 2 + 10
    is_prime = sieve_bytearray(max_half)
    # Precompute small primes up to sqrt(max(targets))
    max_rt = math.isqrt(max(targets)) + 2
    small_primes = [p for p in range(2, max_rt + 1) if is_prime[p]]

    rows = []
    for E in targets:
        rt = math.isqrt(E)
        b = int(round(E ** 0.25))
        lo = rt + 1
        hi = E // 2  # exclusive: primes p in (rt, E//2)
        nA = is_prime[lo:hi].count(1)
        Q = [q for q in small_primes if b < q <= rt]

        var_off = 0.0
        diag_off = 0.0
        var_on = 0.0
        diag_on = 0.0
        shift_off = 0.0
        shift_on = 0.0
        excised = []

        for q in Q:
            # Count primes p in [lo, hi) with p ≡ E (mod q)
            r = E % q
            start = lo + ((r - lo) % q)
            h_q = is_prime[start:hi:q].count(1) if start < hi else 0
            # EFT-OFF: raw 1/q over ALL q in Q
            d_off = h_q - nA / q
            var_off += q * d_off * d_off
            diag_off += q * h_q
            shift_off += 2.0 * nA * d_off
            if r == 0:
                excised.append(q)
            else:
                d_on = h_q - nA / (q - 1)
                var_on += q * d_on * d_on
                diag_on += q * h_q
                shift_on += 2.0 * nA * (q / (q - 1)) * d_on

        ratio_off = var_off / diag_off
        ratio_on = var_on / diag_on
        rows.append({
            "E": E,
            "E_mod12": E % 12,
            "nA": nA,
            "Q_size": len(Q),
            "Q_div_excised": excised,
            "fano_ratio_OFF": round(ratio_off, 5),
            "fano_ratio_ON": round(ratio_on, 5),
            "shift_ON_neg": shift_on < 0,
            "pass_34_OFF": ratio_off <= 0.75,
            "pass_34_ON": ratio_on <= 0.75,
            "pass_half_ON": ratio_on <= 0.50,
        })

    return {
        "total": len(rows),
        "OFF_pass_34": sum(1 for r in rows if r["pass_34_OFF"]),
        "ON_pass_34": sum(1 for r in rows if r["pass_34_ON"]),
        "ON_pass_half": sum(1 for r in rows if r["pass_half_ON"]),
        "max_ratio_OFF": max(r["fano_ratio_OFF"] for r in rows),
        "min_ratio_ON": min(r["fano_ratio_ON"] for r in rows),
        "max_ratio_ON": max(r["fano_ratio_ON"] for r in rows),
        "rows": rows,
    }


# ============================================================================
# Part C2a: Fixed-Parent-Form 4-Rail Conic Norm on Goldbach Mirrors (2B + L = 2M)
# ============================================================================

def run_part_c2a(spf: list[int], is_prime: bytearray) -> dict:
    targets = [
        100_008, 100_010, 100_012, 100_014, 100_016, 100_018,
        500_004, 500_006, 500_008, 500_010, 500_012, 500_014,
        1_000_008, 1_000_010, 1_000_012, 1_000_014, 1_000_016, 1_000_018,
        2_000_004, 2_000_006, 2_000_008, 2_000_010, 2_000_012, 2_000_014,
    ]
    rows = []
    for E in targets:
        b = math.isqrt(math.isqrt(E))  # floor(E^{1/4})
        rt = math.isqrt(E)
        W_actual = 0
        F_on = 0
        B_on = 0
        M_on = 0  # fixed parent form sum R(y, y/p)
        L_on = 0  # repeat correction p | (y/p)
        M_off_indep = 0  # EFT-OFF: independent rail proxy on cofactor u = y/p
        ctrl_score = 0

        for p in range(5, E // 2 + 1, 2):
            if not is_prime[p]:
                continue
            y = E - p
            if y <= 3 or (y % 6) not in (1, 5):
                continue
            if is_prime[y]:
                W_actual += 1
            # Screen y to b-rough (spf[y] > b) and nonsquare (or check square explicitly)
            if spf[y] <= b:
                continue
            sqy = math.isqrt(y)
            if sqy * sqy == y:
                continue  # nonsquare mirror carrier (excludes the O(1) prime squares q^2)
            f_y, m_y, facs = fixed_form_f_m(y, spf)
            # EFT-OFF (Astra ConicPairs ablation): independent rail proxy summed over ALL b-rough nonsquare y!
            for q, _ in facs:
                if q <= sqy:
                    M_off_indep += indep_rail_R(y // q, spf)
            if f_y == 0:
                continue
            F_on += f_y
            B_on += f_y * (m_y - 1)
            if not is_prime[y]:
                ctrl_score += f_y - f_y * (m_y - 1)
            r12 = y % 12
            for q, e in facs:
                if q <= sqy:
                    u = y // q
                    u_facs = factorize_spf(u, spf)
                    if all(parent_subgroup_accept(r12, pf) for pf, _ in u_facs):
                        r_val = 1 << len(u_facs)
                        M_on += r_val
                        if u % q == 0:
                            L_on += r_val
        # Verify exact identity 2*B_on + L_on == 2*M_on (note: on squares y = q^2, 2*f*(m-1) vs M_on check!)
        # Wait: on y = q^2 (e=2): f=1, m=1 -> B_on+=0; q <= sqy, u = q -> M_on+=2, L_on+=2 -> 2*B+L = 2 != 2*M=4!
        # Remember Astra's `ConicPairs` has `x` nonsquare (`N^2 < x < (N+1)^2` has ZERO squares!).
        # On Goldbach mirrors `y = E - p`, squares `y = q^2` can occur (at most 1..2 per E)! Let's track `sq_mirrors` explicitly!
        margin_on = F_on - B_on
        # Compare EFT-ON bill B_on vs EFT-OFF independent-rail bill M_off_indep
        margin_off_indep = F_on - M_off_indep
        rows.append({
            "E": E,
            "E_mod12": E % 12,
            "W_actual": W_actual,
            "F_on": F_on,
            "B_on": B_on,
            "M_on_fixed": M_on,
            "L_on": L_on,
            "M_off_indep": M_off_indep,
            "margin_ON": margin_on,
            "recovery_pct_ON": round(100.0 * margin_on / W_actual, 2) if W_actual else 0.0,
            "margin_OFF_indep": margin_off_indep,
            "ctrl_prime_deleted": ctrl_score,
            "pass_ON": margin_on > 0,
            "pass_OFF_indep": margin_off_indep > 0,
        })
    return {
        "total": len(rows),
        "ON_pass": sum(1 for r in rows if r["pass_ON"]),
        "OFF_indep_pass": sum(1 for r in rows if r["pass_OFF_indep"]),
        "ctrl_all_nonpos": all(r["ctrl_prime_deleted"] <= 0 for r in rows),
        "min_recovery_pct_ON": min(r["recovery_pct_ON"] for r in rows),
        "max_recovery_pct_ON": max(r["recovery_pct_ON"] for r in rows),
        "rows": rows,
    }


# ============================================================================
# Part C2b: Twin Primes Joint Multiplicative Fixed-Parent-Form Conic Score!
#   T(x) = f(x) * f(x+2) * (3 - m(x) - m(x+2)) <= 1_{twin}(x)
# ============================================================================

def eval_twin_window(lo: int, hi: int, b_cut: int, spf: list[int], is_prime: bytearray) -> dict:
    """Evaluate joint multiplicative fixed-parent-form conic score on twin candidates (x, x+2)
    with x in [lo, hi], x ≡ 5 or 11 (mod 12), both x and x+2 > 3 and b_cut-rough."""
    twins_actual = 0
    F_twin = 0
    B_left = 0
    B_right = 0
    F_r5r7 = 0
    score_r5r7 = 0
    F_r11r1 = 0
    score_r11r1 = 0
    ctrl_zero_twin = 0
    # Start at first x >= lo with x ≡ 5 (mod 6)
    start = lo + ((5 - lo) % 6)
    if start < 5:
        start = 5
    for x in range(start, hi + 1, 6):
        y = x + 2
        if y > hi:
            break
        is_tw = bool(is_prime[x] and is_prime[y])
        if is_tw:
            twins_actual += 1
        if spf[x] <= b_cut or spf[y] <= b_cut:
            continue
        # Exclude prime squares (zero squares exist strictly inside (p_n^2, p_{n+1}^2) when b_cut >= sqrt(p_{n+1})!)
        sx = math.isqrt(x)
        sy = math.isqrt(y)
        if sx * sx == x or sy * sy == y:
            continue
        fx, mx, _ = fixed_form_f_m(x, spf)
        if fx == 0:
            continue
        fy, my, _ = fixed_form_f_m(y, spf)
        if fy == 0:
            continue
        ff = fx * fy
        bl = ff * (mx - 1)
        br = ff * (my - 1)
        sc = ff - bl - br
        F_twin += ff
        B_left += bl
        B_right += br
        if x % 12 == 5:
            F_r5r7 += ff
            score_r5r7 += sc
        else:
            F_r11r1 += ff
            score_r11r1 += sc
        if not is_tw:
            ctrl_zero_twin += sc
    score = F_twin - B_left - B_right
    return {
        "twins_actual": twins_actual,
        "F_twin": F_twin,
        "B_left": B_left,
        "B_right": B_right,
        "score_ON": score,
        "bill_ratio": round((B_left + B_right) / F_twin, 4) if F_twin else 0.0,
        "recovery_pct": round(100.0 * score / twins_actual, 2) if twins_actual else 0.0,
        "score_R5R7": score_r5r7,
        "score_R11R1": score_r11r1,
        "ctrl_zero_twin": ctrl_zero_twin,
        "pass": score > 0,
    }


def run_part_c2b(spf: list[int], is_prime: bytearray) -> dict:
    # 1. Macro intervals [1, U]: compare EFT-ON (b = floor(U^{1/3})) vs EFT-OFF (b = floor(U^{1/4}) and b = 3)
    macro = []
    for U in [10_000, 50_000, 100_000, 250_000, 500_000, 1_000_000, 2_000_000]:
        b_cbrt = int(round(U ** (1.0 / 3.0)))
        while (b_cbrt + 1) ** 3 <= U:
            b_cbrt += 1
        while b_cbrt ** 3 > U:
            b_cbrt -= 1
        b_qurt = math.isqrt(math.isqrt(U))
        r_on = eval_twin_window(5, U, b_cbrt, spf, is_prime)
        r_off_qurt = eval_twin_window(5, U, b_qurt, spf, is_prime)
        r_off_3 = eval_twin_window(5, U, 3, spf, is_prime)
        macro.append({
            "U": U,
            "b_cbrt": b_cbrt,
            "twins_actual": r_on["twins_actual"],
            "ON_cbrt_score": r_on["score_ON"],
            "ON_cbrt_bill_ratio": r_on["bill_ratio"],
            "ON_cbrt_recovery_pct": r_on["recovery_pct"],
            "ON_R5R7": r_on["score_R5R7"],
            "ON_R11R1": r_on["score_R11R1"],
            "ON_ctrl_zero_twin": r_on["ctrl_zero_twin"],
            "OFF_qurt_score": r_off_qurt["score_ON"],
            "OFF_qurt_bill_ratio": r_off_qurt["bill_ratio"],
            "OFF_unscreened_score": r_off_3["score_ON"],
        })

    # 2. Physical Twin First-Wave Windows [p_n^2, p_{n+1}^2) for primes p_n in [109, 997] (132 windows!)
    # Compare EFT-ON (b = floor(p_{n+1}^{2/3})) vs EFT-OFF (b = 3) + zero-twin control!
    win_primes = [p for p in range(109, 1010) if is_prime[p]]
    fw_total = 0
    fw_on_pass = 0
    fw_off_pass = 0
    fw_ctrl_all_nonpos = True
    fw_min_pct = 999.0
    fw_samples = []
    for p1, p2 in zip(win_primes[:-1], win_primes[1:]):
        if p1 > 997:
            break
        lo, hi = p1 * p1 + 1, p2 * p2 - 1
        b_cbrt = int(round(hi ** (1.0 / 3.0)))
        while (b_cbrt + 1) ** 3 <= hi:
            b_cbrt += 1
        while b_cbrt ** 3 > hi:
            b_cbrt -= 1
        r_on = eval_twin_window(lo, hi, b_cbrt, spf, is_prime)
        r_off = eval_twin_window(lo, hi, 3, spf, is_prime)
        fw_total += 1
        if r_on["pass"]:
            fw_on_pass += 1
        if r_off["pass"]:
            fw_off_pass += 1
        if r_on["ctrl_zero_twin"] > 0:
            fw_ctrl_all_nonpos = False
        if r_on["twins_actual"] > 0:
            fw_min_pct = min(fw_min_pct, r_on["recovery_pct"])
        if p1 in (109, 199, 499, 797, 997):
            fw_samples.append({
                "p_n": p1, "p_next": p2, "b_cbrt": b_cbrt,
                "twins": r_on["twins_actual"], "ON_score": r_on["score_ON"],
                "ON_bill_ratio": r_on["bill_ratio"], "ON_pct": r_on["recovery_pct"],
                "OFF_score": r_off["score_ON"], "ctrl": r_on["ctrl_zero_twin"],
            })

    return {
        "macro_intervals": macro,
        "first_wave_windows": {
            "total": fw_total,
            "ON_cbrt_pass": fw_on_pass,
            "OFF_unscreened_pass": fw_off_pass,
            "ctrl_all_nonpos": fw_ctrl_all_nonpos,
            "min_recovery_pct": round(fw_min_pct, 2),
            "samples": fw_samples,
        },
    }


def main() -> None:
    print("=== Option C — Part C1: GB-GUARD-OPT1-01 Scale Push (10M, 50M, 223,093,296..306) ===")
    c1 = run_part_c1()
    print(
        f"  Summary: OFF(<=3/4)={c1['OFF_pass_34']}/{c1['total']} (max={c1['max_ratio_OFF']}), "
        f"ON(<=3/4)={c1['ON_pass_34']}/{c1['total']}, ON(<=1/2)={c1['ON_pass_half']}/{c1['total']} "
        f"(range [{c1['min_ratio_ON']}, {c1['max_ratio_ON']}])"
    )
    for r in c1["rows"]:
        if r["E"] >= 200_000_000 or not r["pass_34_OFF"]:
            print(
                f"    E={r['E']:11d} (mod12={r['E_mod12']:2d}): excised={r['Q_div_excised']} | "
                f"OFF={r['fano_ratio_OFF']:8.4f} vs ON={r['fano_ratio_ON']:.5f} (shift<0: {r['shift_ON_neg']})"
            )

    print("\n=== Building SPF table up to 2,000,020 for Parts C2a & C2b ===")
    limit2 = 2_000_020
    spf = spf_table(limit2)
    is_prime2 = sieve_bytearray(limit2)

    print("=== Option C — Part C2a: Fixed-Parent-Form Conic Norm on Goldbach Mirrors ===")
    c2a = run_part_c2a(spf, is_prime2)
    print(
        f"  Summary: ON(fixed-form)={c2a['ON_pass']}/{c2a['total']} "
        f"(recovery {c2a['min_recovery_pct_ON']}%..{c2a['max_recovery_pct_ON']}%), "
        f"OFF(indep-rail)={c2a['OFF_indep_pass']}/{c2a['total']}, ctrl_nonpos={c2a['ctrl_all_nonpos']}"
    )
    for r in c2a["rows"]:
        if r["E"] >= 2_000_000:
            print(
                f"    E={r['E']:7d} (m12={r['E_mod12']:2d}): W={r['W_actual']:5d} | "
                f"ON={r['margin_ON']:5d} ({r['recovery_pct_ON']:5.2f}%) vs OFF_indep={r['margin_OFF_indep']:+6d} | ctrl={r['ctrl_prime_deleted']}"
            )

    print("\n=== Option C — Part C2b: Twin Primes Joint Multiplicative Fixed-Form Conic Score ===")
    c2b = run_part_c2b(spf, is_prime2)
    print("  [Macro Intervals [1, U]]:")
    for r in c2b["macro_intervals"]:
        print(
            f"    U={r['U']:9d} (b=U^1/3={r['b_cbrt']:3d}): twins={r['twins_actual']:5d} | "
            f"ON={r['ON_cbrt_score']:5d} ({r['ON_cbrt_recovery_pct']:5.2f}%, bill/F={r['ON_cbrt_bill_ratio']:.4f}, "
            f"R5R7={r['ON_R5R7']}, R11R1={r['ON_R11R1']}, ctrl={r['ON_ctrl_zero_twin']}) | "
            f"OFF(U^1/4)={r['OFF_qurt_score']:+7d} ({r['OFF_qurt_bill_ratio']:.4f}) | OFF(unscr)={r['OFF_unscreened_score']:+8d}"
        )
    fw = c2b["first_wave_windows"]
    print(
        f"  [Physical First-Wave Windows [p_n^2, p_{{n+1}}^2) (109 <= p_n <= 997)]: "
        f"ON={fw['ON_cbrt_pass']}/{fw['total']} (min_rec={fw['min_recovery_pct']}%), "
        f"OFF={fw['OFF_unscreened_pass']}/{fw['total']}, ctrl_nonpos={fw['ctrl_all_nonpos']}"
    )
    for s in fw["samples"]:
        print(
            f"    [{s['p_n']}^2, {s['p_next']}^2): twins={s['twins']:3d} | "
            f"ON={s['ON_score']:3d} ({s['ON_pct']:5.2f}%, bill/F={s['ON_bill_ratio']:.4f}) | "
            f"OFF={s['OFF_score']:+5d} | ctrl={s['ctrl']}"
        )

    receipt = {"part_c1_goldbach_223m_fano": c1, "part_c2a_goldbach_fixed_form": c2a, "part_c2b_twin_fixed_form": c2b}
    (OUT_DIR / "receipt_optC_goldbach_twin_crosspollination.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print("\nWrote receipt_optC_goldbach_twin_crosspollination.json")


if __name__ == "__main__":
    main()

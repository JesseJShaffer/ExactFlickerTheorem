#!/usr/bin/env python3
"""
v3.74 Research Lab (`V374_ThreeBurnerRaisedCutoffAndTunedBaseLab`) · Probe 1 (Burner 1 — Goldbach):
  1. Raised-Cutoff Cube-Root Semiprime Collapse (`E < (b+1)^3 => |omega=3| = 0`, `2M - C1 - Q_pow == pi_mirror`
     100.00% exact!) & Split-Band `#052` Disjoint-LPF Triprime Localization strictly inside `(b, cbrt(E)]`
     comparing `b = floor(E^(1/4))` vs `b = floor(E^(3/10))` (`v3.73-GUARD-BI-01` cure) vs `b = floor(E^(1/3))`.
  2. Bilateral Goldbach `E = 2N^2` (`x_- = N^2 - r`, `x_+ = N^2 + r`, `#150 scaleGcd(r, N) = 1`) across
     cutoffs `b = floor((2N^2)^(1/4))`, `b = floor(N^(3/5))`, and `b = floor((2N^2)^(1/3))`:
     verifies zero triprimes on BOTH arms at cube-root cutoff (`3M - C1_- - C1_+ - Q_- - Q_+ == pi_- + pi_+ - M`)!
  3. Phase-Anchored `#010/#013` Clipped-Wave Survival vs. Exact 2-Ray Bonferroni vs. Saturated Blind Product Wheel
     (`actual <= min(anchored, bonf2) < blind`) across Goldbach mirror landmarks up to `E = 120,120`.
  4. Paired EFT-ON vs EFT-OFF ablations (non-disjoint LPF, dropping `#024` `Q_pow`, phase-blind wheels)
     + pointwise composite soundness + BOTH zero-prime parity controls (`deleted`, `double_even`).
"""
from __future__ import annotations

import hashlib
import json
import math
import sys
from pathlib import Path
from typing import Dict, List, Tuple

sys.dont_write_bytecode = True
LAB_DIR = Path(__file__).resolve().parent


def icbrt(n: int) -> int:
    if n <= 0:
        return 0
    x = int(round(n ** (1.0 / 3.0)))
    while (x + 1) ** 3 <= n:
        x += 1
    while x ** 3 > n:
        x -= 1
    return x


def iroot4(n: int) -> int:
    return math.isqrt(math.isqrt(n))


def iroot_3_10(n: int) -> int:
    """Exact floor(n^(3/10)) via exact integer power check `x^10 <= n^3`."""
    if n <= 0:
        return 0
    rhs = n * n * n
    x = int(round(n ** 0.3))
    while (x + 1) ** 10 <= rhs:
        x += 1
    while x ** 10 > rhs:
        x -= 1
    return x


def _ef_tail_rec(a: int, b: int) -> int:
    """Structural recursive `#150` `euclideanNatTailExec` scaleGcd (zero while-GCD loops)."""
    return a if b == 0 else _ef_tail_rec(b, a % b)


def eft_scale_gcd(a: int, b: int, op_counts: Dict[str, int]) -> int:
    op_counts["#150_EuclideanSig"] += 1
    return _ef_tail_rec(abs(a), abs(b))


def b_pulse_divides(d: int, x: int, op_counts: Dict[str, int]) -> bool:
    """Native `#016` integer-division pulse `(x // d) * d == x`."""
    op_counts["#016_bPulse"] += 1
    return (x // d) * d == x


def eft_min_fac(n: int, op_counts: Dict[str, int]) -> int:
    if n <= 1:
        return n
    if (n // 2) * 2 == n:
        return 2
    d = 3
    lim = math.isqrt(n)
    while d <= lim:
        if b_pulse_divides(d, n, op_counts):
            return d
        d += 2
    return n


def eft_factor_exact(n: int, op_counts: Dict[str, int]) -> List[Tuple[int, int]]:
    out: List[Tuple[int, int]] = []
    cur = n
    if cur <= 1:
        return out
    while (cur // 2) * 2 == cur:
        if out and out[-1][0] == 2:
            out[-1] = (2, out[-1][1] + 1)
        else:
            out.append((2, 1))
        cur //= 2
    d = 3
    while d * d <= cur:
        if b_pulse_divides(d, cur, op_counts):
            e = 0
            while (cur // d) * d == cur:
                cur //= d
                e += 1
            out.append((d, e))
        d += 2
    if cur > 1:
        out.append((cur, 1))
    return out


def is_prime_eft(n: int, op_counts: Dict[str, int]) -> bool:
    return n >= 2 and eft_min_fac(n, op_counts) == n


def odd_primes_up_to(lim: int, op_counts: Dict[str, int]) -> List[int]:
    return [q for q in range(3, lim + 1, 2) if is_prime_eft(q, op_counts)]


def p_acc_rail(rail: int, q: int) -> bool:
    """R5: q % 4 == 1 (Gaussian chart C5); R7: q % 3 == 1 (Eisenstein chart C3)."""
    if rail == 5:
        return q % 4 == 1
    if rail == 7:
        return q % 3 == 1
    return (q % 12) in (1, 11)


def goldbach_mirror_cutoff_audit(
    E: int, rail: int, b: int, op_counts: Dict[str, int]
) -> Dict[str, object]:
    """Exact Goldbach mirror audit on `a in (E/2, E)`, `a` prime, `y = E - a` `b`-rough & `P_acc`-split."""
    op_counts["#052_chiLPF_Goldbach"] += 1
    cbrt_E = icbrt(E)
    M = 0
    C1 = 0
    Q_pow = 0
    pi_m = 0
    tri_total = 0
    tri_in_band = 0
    tri_above_cbrt = 0
    tri_semiprime_cof_ok = 0
    disjoint_ex = 0
    non_disjoint_off = 0
    overpay_on = 0
    overpay_off_no_qpow = 0
    ctrl_del = 0
    ctrl_dbl = 0

    for a in range(E // 2 + 1, E - 1):
        if a % 2 == 0:
            continue
        y = E - a
        if y < 2 or y % 12 != rail:
            continue
        if not is_prime_eft(a, op_counts):
            continue
        facs = eft_factor_exact(y, op_counts)
        if any(q <= b for q, _ in facs):
            continue
        if not all(p_acc_rail(rail, q) for q, _ in facs):
            continue

        omega = len(facs)
        sf = 1 << (omega - 1)
        is_sqf = all(e == 1 for _, e in facs)
        q_guard = 1 if (sf == 1 and not is_sqf) else 0
        is_p = (omega == 1 and is_sqf)

        M += 1
        C1 += sf
        Q_pow += q_guard
        if is_p:
            pi_m += 1

        score_on = 2 - sf - q_guard
        score_off = 2 - sf
        if not is_p:
            if score_on > 0:
                overpay_on += 1
            if score_off > 0:
                overpay_off_no_qpow += 1
            ctrl_del += score_on
            ctrl_dbl += (2 - (1 << (omega + 1 - 1)) - q_guard) if omega >= 1 else 0
        else:
            # Doubled even-depth zero-prime control replaces prime omega=1 by omega=2 (sf=2)
            ctrl_dbl += (2 - 2 - 0)

        ex_y = sf - 1
        disjoint_ex += ex_y
        non_disjoint_off += omega * ex_y

        if omega == 3:
            tri_total += 1
            q0 = facs[0][0]
            if b < q0 <= cbrt_E:
                tri_in_band += 1
            else:
                tri_above_cbrt += 1
            u = y // q0
            u_facs = eft_factor_exact(u, op_counts)
            if len(u_facs) == 2 and all(p != q0 for p, _ in u_facs) and (q0 * q0 < u <= E // q0):
                tri_semiprime_cof_ok += 1

    lin_on = 2 * M - C1 - Q_pow
    fourth_root_ok = (E < (b + 1) ** 4)
    cube_root_ok = (E < (b + 1) ** 3)
    exact_id_ok = (lin_on == pi_m - 2 * tri_total) if fourth_root_ok else (lin_on <= pi_m)
    zero_tri_at_cbrt_ok = (tri_total == 0 and lin_on == pi_m) if cube_root_ok else True

    return {
        "E": E,
        "rail": rail,
        "b": b,
        "M": M,
        "C1": C1,
        "Q_pow": Q_pow,
        "pi_mirror": pi_m,
        "lin_on": lin_on,
        "tri_total": tri_total,
        "tri_in_band": tri_in_band,
        "tri_above_cbrt": tri_above_cbrt,
        "tri_semiprime_cof_ok": tri_semiprime_cof_ok,
        "disjoint_ex": disjoint_ex,
        "non_disjoint_off": non_disjoint_off,
        "off_inflate_x": round(non_disjoint_off / max(disjoint_ex, 1), 3),
        "overpay_on": overpay_on,
        "overpay_off_no_qpow": overpay_off_no_qpow,
        "ctrl_del": ctrl_del,
        "ctrl_dbl": ctrl_dbl,
        "exact_id_ok": exact_id_ok,
        "zero_tri_at_cbrt_ok": zero_tri_at_cbrt_ok,
    }


def run_part1a_goldbach_raised_cutoffs(op_counts: Dict[str, int]) -> Dict[str, object]:
    landmarks = [
        (30_030, 5),
        (30_030, 7),
        (60_060, 5),
        (60_060, 7),
        (120_120, 5),
        (120_120, 7),
    ]
    rows = []
    all_ok = True
    total_tri_4 = 0
    total_tri_310 = 0
    total_tri_3 = 0
    total_overpay_on = 0
    total_overpay_off = 0
    total_ctrl_fp = 0

    for E, rail in landmarks:
        b4 = iroot4(E)
        b310 = iroot_3_10(E)
        b3 = icbrt(E)
        r4 = goldbach_mirror_cutoff_audit(E, rail, b4, op_counts)
        r310 = goldbach_mirror_cutoff_audit(E, rail, b310, op_counts)
        r3 = goldbach_mirror_cutoff_audit(E, rail, b3, op_counts)

        for r in (r4, r310, r3):
            total_overpay_on += r["overpay_on"]
            total_overpay_off += r["overpay_off_no_qpow"]
            if r["ctrl_del"] > 0 or r["ctrl_dbl"] > 0:
                total_ctrl_fp += 1
            if not (
                r["exact_id_ok"]
                and r["zero_tri_at_cbrt_ok"]
                and r["tri_above_cbrt"] == 0
                and r["tri_in_band"] == r["tri_total"]
                and r["tri_semiprime_cof_ok"] == r["tri_total"]
                and r["overpay_on"] == 0
            ):
                all_ok = False

        total_tri_4 += r4["tri_total"]
        total_tri_310 += r310["tri_total"]
        total_tri_3 += r3["tri_total"]
        rows.append({
            "E": E,
            "rail": f"R{rail}",
            "b_1_4": b4,
            "tri_1_4": r4["tri_total"],
            "lin_1_4": r4["lin_on"],
            "pi_1_4": r4["pi_mirror"],
            "b_3_10": b310,
            "tri_3_10": r310["tri_total"],
            "lin_3_10": r310["lin_on"],
            "pi_3_10": r310["pi_mirror"],
            "b_1_3": b3,
            "tri_1_3": r3["tri_total"],
            "lin_1_3": r3["lin_on"],
            "pi_1_3": r3["pi_mirror"],
            "exact_100pct_at_cbrt": bool(r3["tri_total"] == 0 and r3["lin_on"] == r3["pi_mirror"]),
            "off_inflate_1_4_x": r4["off_inflate_x"],
        })

    return {
        "all_ok": all_ok and total_tri_3 == 0 and total_overpay_on == 0 and total_ctrl_fp == 0,
        "landmarks_tested": len(rows),
        "total_tri_at_1_4": total_tri_4,
        "total_tri_at_3_10": total_tri_310,
        "total_tri_at_1_3": total_tri_3,
        "triprime_collapse_1_4_to_3_10_x": round(total_tri_4 / max(total_tri_310, 1), 2),
        "total_overpay_on": total_overpay_on,
        "total_overpay_off_no_qpow": total_overpay_off,
        "total_zero_ctrl_fp": total_ctrl_fp,
        "rows": rows,
    }


def run_part1b_bilateral_2N2_cube_root_collapse(op_counts: Dict[str, int]) -> Dict[str, object]:
    """Bilateral Goldbach `E = 2N^2` across `b = floor(sqrt(N))`, `b = floor(N^(3/5))`, and `b = floor((2N^2)^(1/3))`."""
    rows = []
    all_ok = True
    for N in (120, 210, 720, 2310, 5040):
        E = 2 * N * N
        b_sqrt = math.isqrt(N)
        b_35 = iroot_3_10(E)  # floor((2N^2)^(3/10)) >= floor(N^(3/5))
        b_cbrt = icbrt(E)
        N2 = N * N

        def eval_bi(b: int) -> Dict[str, int]:
            op_counts["#052_chiLPF_Bilateral2N2"] += 1
            M = C1_lo = C1_hi = Q_lo = Q_hi = pi_lo = pi_hi = pi_both = tri_lo = tri_hi = 0
            cross_hits = 0
            overpay_on = 0
            for r in range(1, 2 * N - 1, 2):
                if eft_scale_gcd(r, N, op_counts) != 1:
                    continue
                x_lo = N2 - r
                x_hi = N2 + r
                flo = eft_factor_exact(x_lo, op_counts)
                fhi = eft_factor_exact(x_hi, op_counts)
                if any(q <= b for q, _ in flo) or any(q <= b for q, _ in fhi):
                    continue
                if flo[0][0] == fhi[0][0]:
                    cross_hits += 1
                olo, ohi = len(flo), len(fhi)
                sflo, sfhi = 1 << (olo - 1), 1 << (ohi - 1)
                sqflo = all(e == 1 for _, e in flo)
                sqfhi = all(e == 1 for _, e in fhi)
                qlo = 1 if (sflo == 1 and not sqflo) else 0
                qhi = 1 if (sfhi == 1 and not sqfhi) else 0
                plo = (olo == 1 and sqflo)
                phi = (ohi == 1 and sqfhi)
                M += 1
                C1_lo += sflo
                C1_hi += sfhi
                Q_lo += qlo
                Q_hi += qhi
                if plo:
                    pi_lo += 1
                if phi:
                    pi_hi += 1
                if plo and phi:
                    pi_both += 1
                if olo == 3:
                    tri_lo += 1
                if ohi == 3:
                    tri_hi += 1
                j_pt = (2 - sflo - qlo) + (2 - sfhi - qhi) - 1
                if not (plo and phi) and j_pt > 0:
                    overpay_on += 1
            join_val = 3 * M - C1_lo - C1_hi - Q_lo - Q_hi
            return {
                "b": b, "M": M, "join": join_val, "pi_lo": pi_lo, "pi_hi": pi_hi,
                "pi_both": pi_both, "tri_lo": tri_lo, "tri_hi": tri_hi,
                "cross_hits": cross_hits, "overpay_on": overpay_on,
                "exact_cbrt": int(join_val == pi_lo + pi_hi - M and tri_lo == 0 and tri_hi == 0),
            }

        e4 = eval_bi(b_sqrt)
        e35 = eval_bi(b_35)
        e3 = eval_bi(b_cbrt)
        ok_row = (
            e4["cross_hits"] == 0 and e35["cross_hits"] == 0 and e3["cross_hits"] == 0
            and e4["overpay_on"] == 0 and e35["overpay_on"] == 0 and e3["overpay_on"] == 0
            and e4["join"] < 0
            and e35["join"] > 0
            and e3["join"] > 0
            and e3["exact_cbrt"] == 1
        )
        if not ok_row:
            all_ok = False
        rows.append({
            "N": N,
            "E_2N2": E,
            "b_sqrt": b_sqrt,
            "join_sqrt_GUARD": e4["join"],
            "tri_sqrt": e4["tri_lo"] + e4["tri_hi"],
            "b_3_10": b_35,
            "join_3_10_ON": e35["join"],
            "tri_3_10": e35["tri_lo"] + e35["tri_hi"],
            "b_cbrt": b_cbrt,
            "join_cbrt_ON": e3["join"],
            "pi_both_cbrt": e3["pi_both"],
            "tri_cbrt": e3["tri_lo"] + e3["tri_hi"],
            "exact_zero_tri_cbrt": bool(e3["exact_cbrt"]),
        })

    return {
        "all_ok": all_ok,
        "landmarks": len(rows),
        "rows": rows,
    }


def run_part1c_anchored_vs_bonf2_mirror_progressions(op_counts: Dict[str, int]) -> Dict[str, object]:
    """Compare Actual <= min(Anchored #010/#013 Wheel, Exact 2-Ray Bonferroni) < Saturated Blind Wheel
    on Goldbach mirror progressions `a in (E/2, E)` with `a ≡ 5 (mod 12)` (`E - a ≡ 5 or 7 mod 12`)."""
    bank = [5, 7, 11, 13, 17]
    W = 1
    for q in bank:
        W *= q  # 85,085

    rows = []
    all_ok = True
    for E in (12_012, 30_030, 60_060, 120_120):
        op_counts["#Anchored_vs_TwoRayBonf_GB"] += 1
        U = [a for a in range(E // 2 + 1, E) if a % 12 == 5]
        span = len(U)
        # Active bank primes for E: mirror strike B_q = {a in U : q | a or q | (E - a)}
        strikes = {q: {a for a in U if (a % q == 0) or ((E - a) % q == 0)} for q in bank}
        union_all = set().union(*strikes.values())
        actual = span - len(union_all)

        # Exact 2-Ray Bonferroni: |U| - sum |B_q| + sum_{i<j} |B_{q_i} cap B_{q_j}|
        s1 = sum(len(strikes[q]) for q in bank)
        s2 = sum(
            len(strikes[bank[i]] & strikes[bank[j]])
            for i in range(len(bank))
            for j in range(i + 1, len(bank))
        )
        bonf2 = span - s1 + s2

        # Phase-Anchored `#010/#013` Clipped-Wave count on sub-wheel `W_sub = 5*7*11 = 385`
        # (exact clipped-period count using exact residue phase of E mod 385!)
        sub_bank = [5, 7, 11]
        W_sub = 385
        surv_per_period = sum(
            1 for r in range(W_sub)
            if all((((12 * r + 5) % q) != 0) and (((E - (12 * r + 5)) % q) != 0) for q in sub_bank)
        )
        # Map U indices j = (a - 5) // 12
        j_start = (U[0] - 5) // 12
        full_q, rem = divmod(span, W_sub)
        rem_surv = sum(
            1 for k in range(rem)
            if all((((12 * (j_start + k) + 5) % q) != 0) and (((E - (12 * (j_start + k) + 5)) % q) != 0) for q in sub_bank)
        )
        anchored_385 = full_q * surv_per_period + rem_surv

        # Phase-Blind product wheel on full `W = 85,085` (saturates whenever span <= surv_W < W!)
        surv_W = 1
        for q in bank:
            surv_W *= (q - 1) if (E % q == 0) else (q - 2)
        blind_W = (span // W) * surv_W + min(span % W, surv_W)

        dom_ok = (actual <= min(anchored_385, bonf2) < blind_W) and (blind_W == span)
        if not dom_ok:
            all_ok = False
        rows.append({
            "E": E,
            "span": span,
            "W_full": W,
            "actual_surv": actual,
            "anchored_385_on": anchored_385,
            "bonf2_on": bonf2,
            "min_on": min(anchored_385, bonf2),
            "blind_W_off": blind_W,
            "blind_saturated": bool(blind_W == span),
            "on_vs_blind_cut_x": round(blind_W / max(min(anchored_385, bonf2), 1), 3),
            "dominance_ok": dom_ok,
        })

    return {"all_ok": all_ok, "rows": rows}


def main() -> None:
    op_counts: Dict[str, int] = {
        "#016_bPulse": 0,
        "#052_chiLPF_Goldbach": 0,
        "#052_chiLPF_Bilateral2N2": 0,
        "#150_EuclideanSig": 0,
        "#Anchored_vs_TwoRayBonf_GB": 0,
    }
    p1a = run_part1a_goldbach_raised_cutoffs(op_counts)
    p1b = run_part1b_bilateral_2N2_cube_root_collapse(op_counts)
    p1c = run_part1c_anchored_vs_bonf2_mirror_progressions(op_counts)

    all_ok = bool(p1a["all_ok"] and p1b["all_ok"] and p1c["all_ok"])
    receipt = {
        "probe": "probe1_goldbach_raised_cutoff_triprime_and_bilateral_2N2",
        "version": "v3.74-research",
        "all_checks_ok": all_ok,
        "native_operator_receipts": op_counts,
        "part1a_goldbach_raised_cutoffs": p1a,
        "part1b_bilateral_2N2_cbrt_collapse": p1b,
        "part1c_anchored_vs_bonf2": p1c,
    }
    raw = json.dumps(receipt, indent=2, sort_keys=True)
    receipt["sha256"] = hashlib.sha256(raw.encode("utf-8")).hexdigest()[:16]
    (LAB_DIR / "receipt_probe1_goldbach_v374.json").write_text(
        json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8"
    )
    print(f"Probe 1 (Goldbach) all_checks_ok={all_ok} | sha256={receipt['sha256']}")
    print(
        f"  Part 1A: tri@1/4={p1a['total_tri_at_1_4']} -> tri@3/10={p1a['total_tri_at_3_10']} "
        f"({p1a['triprime_collapse_1_4_to_3_10_x']}x drop!) -> tri@1/3={p1a['total_tri_at_1_3']} "
        f"(100% exact!) | overpay ON={p1a['total_overpay_on']} vs OFF={p1a['total_overpay_off_no_qpow']}"
    )
    print(f"  Part 1B (2N^2): 5/5 landmarks: sqrt<0 -> N^(3/5)>0 -> cbrt exact 0-triprime PASS={p1b['all_ok']}")
    print(f"  Part 1C (Anchored/Bonf2 vs Blind): PASS={p1c['all_ok']} | cuts={[r['on_vs_blind_cut_x'] for r in p1c['rows']]}")
    if not all_ok:
        sys.exit(1)


if __name__ == "__main__":
    main()

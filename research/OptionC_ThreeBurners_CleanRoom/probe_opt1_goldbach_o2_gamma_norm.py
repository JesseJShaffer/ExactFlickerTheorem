#!/usr/bin/env python3
"""
Option 1 (Goldbach Deep Push) — Paired EFT-ON vs EFT-OFF Audit of:
  1. Exact Totient-Centered `1/(q-1)` BDH Second-Moment & Montgomery-Fano Ratio
     across all 6 even mod-12 classes (with `q | E` zero-hit excision + 4-rail Gamma split).
  2. Mirrored Goldbach 4-Rail Quadratic Norm-Collision Score `∑ r_full(E-p)·(2 - r_all(E-p))`
     on the `⌊E^{1/4}⌋`-rough mirror carrier vs unscreened EFT-OFF & prime-deleted controls!
"""
from __future__ import annotations
import sys
sys.dont_write_bytecode = True
import json
import math
from pathlib import Path

OUT_DIR = Path(__file__).resolve().parent


def sieve_primes(limit: int) -> list[int]:
    if limit < 2:
        return []
    bs = bytearray(b"\x01") * (limit + 1)
    bs[0] = bs[1] = 0
    for p in range(2, int(limit**0.5) + 1):
        if bs[p]:
            bs[p * p : limit + 1 : p] = b"\x00" * ((limit - p * p) // p + 1)
    return [i for i, v in enumerate(bs) if v]


def spf_table(limit: int) -> list[int]:
    spf = list(range(limit + 1))
    for i in range(2, int(limit**0.5) + 1):
        if spf[i] == i:
            for j in range(i * i, limit + 1, i):
                if spf[j] == j:
                    spf[j] = i
    return spf


def prime_factors_with_exp(n: int, spf: list[int]) -> list[tuple[int, int]]:
    out = []
    while n > 1:
        p = spf[n]
        e = 0
        while n % p == 0:
            n //= p
            e += 1
        out.append((p, e))
    return out


def unit_rail_cell_counts(y: int, spf: list[int]) -> tuple[int, int]:
    """Return exact `(r_full(y), r_all(y))` on the 3-form 4-rail fundamental sector
    (`y ≡ 1,5 mod 12: a²+b²`, `y ≡ 7: a²+3b²`, `y ≡ 11: 3b²-a²`) for `y > 3`, `gcd(y, 6) = 1`.
    Uses exact quadratic-field splitting:
      - Rail 1, 5 (Z[i]):   split iff p ≡ 1 (mod 4)
      - Rail 7    (Z[ω]):   split iff p ≡ 1 (mod 3)
      - Rail 11   (Z[√3]):  split iff p ≡ 1 or 11 (mod 12)
    For non-square y:
      - If any inert prime divides y to an odd exponent -> (0, 0).
      - If any inert prime divides y to an even exponent -> r_full = 0; r_all = tau(split_part)/2 (or (tau+1)/2 if split part is a square).
      - If all primes are split -> r_full = 2^{ω(y) - 1} (for squarefree or general: primitive reps = 2^{ω(y)-1} if ω≥1); r_all = tau(y) // 2!
    """
    r12 = y % 12
    if r12 not in (1, 5, 7, 11):
        return (0, 0)
    facs = prime_factors_with_exp(y, spf)
    has_inert = False
    tau_split = 1
    omega_split = 0
    is_sq = True
    for p, e in facs:
        if e % 2 == 1:
            is_sq = False
        if r12 in (1, 5):
            split = (p % 4 == 1)
        elif r12 == 7:
            split = (p % 3 == 1)
        else:  # r12 == 11
            split = (p % 12 in (1, 11))
        if not split:
            if e % 2 == 1:
                return (0, 0)
            has_inert = True
        else:
            tau_split *= (e + 1)
            omega_split += 1
    if is_sq:
        # Squares on unit rails: skip or exact sector count (primitive: 2^{ω-1} if no inert & ω>=1)
        r_all = (tau_split - 1) // 2
        r_full = (1 << (omega_split - 1)) if (not has_inert and omega_split >= 1) else 0
        return (r_full, r_all)
    # Non-square: total sector reps = tau_split // 2 (exact Astra theorem: 2*m(x) = tau(x) when all split!)
    r_all = tau_split // 2
    r_full = (1 << (omega_split - 1)) if (not has_inert and omega_split >= 1) else 0
    return (r_full, r_all)


def test_1a_totient_bdh_and_fano() -> dict:
    """Test 1A: Exact BDH second-moment Fano ratio (`1/q` EFT-OFF vs `1/(q-1)` + `q|E` excision EFT-ON)
    across all 6 even mod-12 classes at E ~ 1,000,000 and E ~ 2,000,000."""
    limit = 2_000_020
    primes = sieve_primes(limit)
    prime_set = set(primes)
    results = []
    targets = [
        1_000_008, 1_000_010, 1_000_012, 1_000_014, 1_000_016, 1_000_018,
        2_000_004, 2_000_006, 2_000_008, 2_000_010, 2_000_012, 2_000_014,
    ]
    for E in targets:
        rt = int(math.isqrt(E))
        b = int(round(E ** 0.25))
        # Prime block A = primes p in (rt, E//2) whose mirror E-p clears primes <= b (or full prime block (rt, E//2))
        A = [p for p in primes if rt < p < E // 2]
        nA = len(A)
        # Late unshielded bank Q = primes q in (b, rt]
        Q = [q for q in primes if b < q <= rt]

        # Count hits h_q = #{p in A : q | (E - p)}
        # Fast computation via residue counts of p mod q? Better: iterate q in Q and count directly via sieve?
        # Even faster: for each p in A, factor E-p? No, |Q| ~ 200, |A| ~ 75,000 -> ~15M ops, or build residue table:
        # Actually |Q| at E=2M is pi(1414) - pi(37) = 222 - 12 = 210! 210 * 75,000 = 15M mod ops (0.6s in Python, or 0.05s via byte-array!).
        # Use fast divisor lookup: mark A in bytearray of size E//2+1, then for each q step by q from E%q!
        isA = bytearray(E // 2 + 1)
        for p in A:
            isA[p] = 1
        hits = {}
        for q in Q:
            r = E % q
            start = r if r > rt else r + ((rt - r) // q + 1) * q
            hits[q] = sum(isA[start : E // 2 : q])

        # EFT-OFF (current BDHSubPoissonFanoAndZeroSieveBridge.lean: raw 1/q over ALL q in Q)
        global_N2 = sum(q * h * (h - 1) for q, h in hits.items())
        bdh_main_off = (nA * nA) * sum(1.0 / q for q in Q)
        bdh_var_off = sum(q * (hits[q] - nA / q) ** 2 for q in Q)
        bdh_shift_off = sum(2.0 * nA * (hits[q] - nA / q) for q in Q)
        bdh_diag = sum(q * hits[q] for q in Q)
        fano_ratio_off = bdh_var_off / bdh_diag if bdh_diag > 0 else 0.0
        fano_cap_34_off = bdh_main_off + bdh_shift_off - 0.25 * bdh_diag

        # EFT-ON (exact orbit-centered: excise q | E where hits[q]=0 identically, center q ∤ E at 1/(q-1))
        Q_div = [q for q in Q if E % q == 0]
        Q_cop = [q for q in Q if E % q != 0]
        assert all(hits[q] == 0 for q in Q_div), "q | E must have 0 hits for p > sqrt(E)!"
        bdh_main_on = (nA * nA) * sum(q / ((q - 1) ** 2) for q in Q_cop)
        bdh_var_on = sum(q * (hits[q] - nA / (q - 1)) ** 2 for q in Q_cop)
        bdh_shift_on = sum(2.0 * nA * (q / (q - 1)) * (hits[q] - nA / (q - 1)) for q in Q_cop)
        # Verify exact algebraic identity: global_N2 == bdh_main_on + bdh_var_on + bdh_shift_on - bdh_diag!
        recomp = bdh_main_on + bdh_var_on + bdh_shift_on - bdh_diag
        assert abs(recomp - global_N2) < 1e-3, f"Totient BDH identity mismatch: {recomp} vs {global_N2}"
        fano_ratio_on = bdh_var_on / bdh_diag if bdh_diag > 0 else 0.0

        # 4-rail split of Q_cop variance
        rail_var = {r: sum(q * (hits[q] - nA / (q - 1)) ** 2 for q in Q_cop if q % 12 == r) for r in (1, 5, 7, 11)}
        rail_diag = {r: sum(q * hits[q] for q in Q_cop if q % 12 == r) for r in (1, 5, 7, 11)}

        row = {
            "E": E,
            "E_mod12": E % 12,
            "nA": nA,
            "Q_total": len(Q),
            "Q_div_excised": Q_div,
            "global_N2": global_N2,
            "fano_ratio_OFF_1_div_q": round(fano_ratio_off, 5),
            "fano_ratio_ON_totient": round(fano_ratio_on, 5),
            "shift_OFF": round(bdh_shift_off, 2),
            "shift_ON_totient": round(bdh_shift_on, 2),
            "fano_34_PASS_OFF": bool(fano_ratio_off <= 0.75),
            "fano_34_PASS_ON": bool(fano_ratio_on <= 0.75),
            "rail_fano_ratios": {str(r): round(rail_var[r] / rail_diag[r], 4) if rail_diag[r] > 0 else 0.0 for r in (1, 5, 7, 11)},
        }
        results.append(row)
        print(
            f"  E={E:9d} (E{E%12:02d}): |A|={nA:5d}, Q_div={Q_div} | "
            f"Fano OFF={row['fano_ratio_OFF_1_div_q']:.4f} -> ON={row['fano_ratio_ON_totient']:.4f} | "
            f"shift OFF={row['shift_OFF']:+.1e} -> ON={row['shift_ON_totient']:+.1e}"
        )
    return {"targets": results}


def test_1b_mirrored_goldbach_norm_collision() -> dict:
    """Test 1B: Transfer Astra's `r_full(y)·(2 - r_all(y)) ≤ 1_prime(y)` directly onto
    Goldbach mirrors `y = E - p` (`p ∈ (3, E/2)` prime) across ALL 6 even mod-12 classes!
    Paired EFT-ON (`⌊E^{1/4}⌋`-rough mirrors) vs EFT-OFF (unscreened mirrors) + prime-deleted control!"""
    limit = 1_000_020
    spf = spf_table(limit)
    primes = [i for i in range(5, limit + 1) if spf[i] == i]
    targets = [
        100_008, 100_010, 100_012, 100_014, 100_016, 100_018,
        500_004, 500_006, 500_008, 500_010, 500_012, 500_014,
        1_000_008, 1_000_010, 1_000_012, 1_000_014, 1_000_016, 1_000_018,
    ]
    rows = []
    for E in targets:
        b = int(E ** 0.25)  # fourth-root cutoff -> (b+1)^4 > E, so rough mirrors have Omega(E-p) <= 3!
        W_actual = 0
        # EFT-OFF: unscreened unit-rail mirrors y = E - p
        c1_off = 0
        c2_off = 0
        # EFT-ON: b-rough unit-rail mirrors y = E - p (spf[y] > b)
        c1_on = 0
        c2_on = 0
        # Zero-Goldbach-pair control (suppress mirror primes y = E-p that are prime!)
        ctrl_del_on = 0
        for p in primes:
            if p >= E // 2:
                break
            y = E - p
            if y % 12 not in (1, 5, 7, 11):
                continue
            is_pr = (spf[y] == y)
            if is_pr:
                W_actual += 1
            rf, ra = unit_rail_cell_counts(y, spf)
            score = rf * (2 - ra)
            c1_off += rf
            c2_off += rf * (ra - 1) if ra > 0 else 0
            if spf[y] > b:
                c1_on += rf
                c2_on += rf * (ra - 1) if ra > 0 else 0
                if not is_pr:
                    ctrl_del_on += score

        m_off = c1_off - c2_off
        m_on = c1_on - c2_on
        assert m_on <= W_actual, f"Mixed score exceeded actual Goldbach count: {m_on} > {W_actual}"
        assert ctrl_del_on <= 0, f"Prime-deleted control MUST be <= 0, got {ctrl_del_on}"
        row = {
            "E": E,
            "E_mod12": E % 12,
            "b_fourth_root": b,
            "W_actual_gt3": W_actual,
            "EFT_OFF_unscreened_score": m_off,
            "EFT_ON_c1": c1_on,
            "EFT_ON_2c2": c2_on,
            "EFT_ON_score": m_on,
            "EFT_ON_recovery_pct": round(100.0 * m_on / W_actual, 2) if W_actual > 0 else 0.0,
            "EFT_ON_ratio_2c2_div_c1": round(c2_on / c1_on, 4) if c1_on > 0 else 0.0,
            "ctrl_prime_deleted_score": ctrl_del_on,
            "EFT_OFF_pass": bool(m_off > 0),
            "EFT_ON_pass": bool(m_on > 0),
        }
        rows.append(row)
        print(
            f"  E={E:9d} (E{E%12:02d}, b={b:2d}): W={W_actual:5d} | "
            f"EFT-OFF={m_off:+7d} ({'PASS' if m_off>0 else 'FAIL'}) | "
            f"EFT-ON={c1_on:5d}-{c2_on:5d}={m_on:+6d} ({row['EFT_ON_recovery_pct']:5.2f}%, ratio={row['EFT_ON_ratio_2c2_div_c1']:.3f}) | "
            f"del_ctrl={ctrl_del_on:+6d}"
        )
    return {
        "targets": rows,
        "summary": {
            "total": len(rows),
            "EFT_OFF_pass": sum(1 for r in rows if r["EFT_OFF_pass"]),
            "EFT_ON_pass": sum(1 for r in rows if r["EFT_ON_pass"]),
            "ctrl_all_nonpositive": all(r["ctrl_prime_deleted_score"] <= 0 for r in rows),
            "min_EFT_ON_recovery_pct": min(r["EFT_ON_recovery_pct"] for r in rows),
            "max_EFT_ON_recovery_pct": max(r["EFT_ON_recovery_pct"] for r in rows),
        },
    }


def main() -> None:
    print("=== Option 1 (Goldbach Deep Push) — Test 1A: Totient-Centered BDH & Fano Audit ===")
    res1a = test_1a_totient_bdh_and_fano()
    print("\n=== Option 1 (Goldbach Deep Push) — Test 1B: Mirrored 4-Rail Norm-Collision Goldbach Score ===")
    res1b = test_1b_mirrored_goldbach_norm_collision()
    out = {"test_1a_totient_bdh_fano": res1a, "test_1b_mirrored_norm_goldbach": res1b}
    out_path = OUT_DIR / "receipt_opt1_goldbach_o2_gamma_norm.json"
    out_path.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(f"\n[OK] Wrote Option 1 Goldbach receipt -> {out_path}")


if __name__ == "__main__":
    main()

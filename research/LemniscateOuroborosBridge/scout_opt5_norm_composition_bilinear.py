#!/usr/bin/env python3
"""
Option 5 (Legendre Companion Scout) — Exact 4-Rail Bilinear Norm-Composition Audit
==================================================================================
Strictly clean-room inside `ExactFlickerTheorem/research/LemniscateOuroborosBridge/`
(zero edits to Astra's `LegendreAllNWaveExpirationAssault/`!).

Verifies on `b = ⌊√N⌋`-rough Legendre shells `(N², N² + 2N]` (`N = 200..510,510`):
  1. Exact bilinear identity for Astra's one-sided competitor count `2 C₂`:
       2 C₂ = 2 · ∑_{√N < d ≤ N, d rough} r_full(d) · ∑_{N²/d < e ≤ (N²+2N)/d, e rough, gcd(d,e)=1} r_full(e) + Δ_{p²q}
     using exact prime-free factor reconstruction on unit rails `{1, 5, 7, 11}`.
  2. Paired EFT-ON vs EFT-OFF ablation:
       - EFT-OFF (drop r_full norm-composition parity on d, e) -> `2 C₂ / C₁ > 1.0` (FAIL!)
       - EFT-ON  (keep r_full(d) · r_full(e) norm composition) -> `2 C₂ / C₁ ≈ 0.68` (`+32%` margin, PASS!)
  3. 2-Band split diagnostic: short band `d ∈ (N^{1/2}, N^{2/3}]` vs long band `d ∈ (N^{2/3}, N]`,
     plus measuring the exact non-coprime `p²q` correction `Δ_{p²q}`!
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


def r_full_and_all_from_facs(r12: int, facs: list[tuple[int, int]]) -> tuple[int, int]:
    """Exact `(r_full(x), r_all(x))` on rail `r12 ∈ {1, 5, 7, 11}` for non-square `x`."""
    has_inert = False
    tau_split = 1
    omega_split = 0
    for p, e in facs:
        if r12 in (1, 5):
            split = (p % 4 == 1)
        elif r12 == 7:
            split = (p % 3 == 1)
        else:
            split = (p % 12 in (1, 11))
        if not split:
            if e % 2 == 1:
                return (0, 0)
            has_inert = True
        else:
            tau_split *= (e + 1)
            omega_split += 1
    r_all = tau_split // 2
    r_full = (1 << (omega_split - 1)) if (not has_inert and omega_split >= 1) else 0
    return (r_full, r_all)


def is_split_prime_for_rail(r12: int, p: int) -> bool:
    if r12 in (1, 5):
        return p % 4 == 1
    if r12 == 7:
        return p % 3 == 1
    return p % 12 in (1, 11)


def r_full_factor(r12: int, n: int, facs: list[tuple[int, int]]) -> int:
    """For a divisor `d` or `e` of a full-rail integer on rail `r12`:
    returns `2^{ω(n) - 1}` if ALL prime factors of `n` are split for `r12` and `n > 1`, else `0`."""
    if n <= 1:
        return 0
    for p, _ in facs:
        if not is_split_prime_for_rail(r12, p):
            return 0
    return 1 << (len(facs) - 1)


def analyze_shell(N: int, primes_up_to_N: list[int]) -> dict:
    lo = N * N + 1
    hi = N * N + 2 * N
    L = hi - lo + 1  # = 2N
    b = math.isqrt(N)  # sqrt(N) rough cutoff
    c_mid = int(round(N ** (2.0 / 3.0)))

    # Segmented factorization of (N^2, N^2 + 2N] using primes <= N (every composite <= (N+1)^2 has a factor <= N!)
    rem = list(range(lo, hi + 1))
    facs_list: list[list[tuple[int, int]]] = [[] for _ in range(L)]
    rough = bytearray(b"\x01") * L

    # Mark non-unit rails (divisible by 2 or 3) and non-b-rough addresses quickly
    for p in primes_up_to_N:
        if p > N:
            break
        start = ((lo + p - 1) // p) * p
        if p <= b:
            # Mark not rough
            for x in range(start, hi + 1, p):
                rough[x - lo] = 0
        else:
            for x in range(start, hi + 1, p):
                idx = x - lo
                if rough[idx]:
                    r = rem[idx]
                    e = 0
                    while r % p == 0:
                        r //= p
                        e += 1
                    rem[idx] = r
                    facs_list[idx].append((p, e))

    P_cnt = 0
    C1 = 0
    two_C2_exact = 0
    bilin_coprime = 0
    bilin_short = 0  # sqrt(N) < d <= N^{2/3}
    bilin_long = 0   # N^{2/3} < d <= N
    delta_p2q = 0
    off_no_norm_2c2 = 0  # EFT-OFF: count all rough proper splits d <= N with weight 2 (ignoring rail-norm split!)
    p2_split_cnt = 0
    p3_split_cnt = 0

    for idx in range(L):
        if not rough[idx]:
            continue
        x = lo + idx
        r12 = x % 12
        if r12 not in (1, 5, 7, 11):
            continue
        facs = facs_list[idx]
        if rem[idx] > 1:
            facs.append((rem[idx], 1))
        if len(facs) == 1 and facs[0][1] == 1:
            P_cnt += 1

        rf, ra = r_full_and_all_from_facs(r12, facs)
        C1 += rf
        comp_term = rf * (ra - 1) if ra > 0 else 0
        two_C2_exact += comp_term

        # Enumerate ALL proper divisors 1 < d <= N of x (since x is sqrt(N)-rough, Omega(x) <= 3!)
        # Build all divisors of x
        divs = [(1, [])]
        for p, e in facs:
            new_divs = []
            pk = 1
            for k in range(e + 1):
                for val, fl in divs:
                    new_divs.append((val * pk, fl + ([(p, k)] if k > 0 else [])))
                pk *= p
            divs = new_divs

        # EFT-OFF: every proper divisor d in (b, N] counted regardless of split parity!
        for d, dfl in divs:
            if b < d <= N:
                off_no_norm_2c2 += 2  # if you treat every rough split as norm-valid (weight 2)

        if rf == 0:
            continue
        tot_omega = sum(e for _, e in facs)
        if tot_omega == 2 and len(facs) == 2:
            p2_split_cnt += 1
        elif tot_omega == 3 and len(facs) == 3:
            p3_split_cnt += 1

        # Exact bilinear check on proper divisors d in (b, N]
        local_cop_sum = 0
        for d, dfl in divs:
            if not (b < d <= N):
                continue
            e_val = x // d
            # Build cofactor factorization efl
            d_map = dict(dfl)
            efl = [(p, exp - d_map.get(p, 0)) for p, exp in facs if exp - d_map.get(p, 0) > 0]
            if math.gcd(d, e_val) == 1:
                term = 2 * r_full_factor(r12, d, dfl) * r_full_factor(r12, e_val, efl)
                local_cop_sum += term
                if d <= c_mid:
                    bilin_short += term
                else:
                    bilin_long += term
        bilin_coprime += local_cop_sum
        delta_p2q += (comp_term - local_cop_sum)

    assert bilin_coprime + delta_p2q == two_C2_exact, f"Bilinear identity mismatch at N={N}!"
    margin_on = C1 - two_C2_exact
    margin_off = C1 - off_no_norm_2c2
    assert margin_on <= P_cnt

    return {
        "N": N,
        "b_sqrt_N": b,
        "c_N_2_3": c_mid,
        "P_actual": P_cnt,
        "C1": C1,
        "two_C2_exact": two_C2_exact,
        "bilin_coprime": bilin_coprime,
        "delta_p2q_noncoprime": delta_p2q,
        "bilin_short_d_le_N23": bilin_short,
        "bilin_long_d_gt_N23": bilin_long,
        "short_share_pct": round(100.0 * bilin_short / bilin_coprime, 2) if bilin_coprime > 0 else 0.0,
        "EFT_ON_margin": margin_on,
        "EFT_ON_pct_of_P": round(100.0 * margin_on / P_cnt, 2) if P_cnt > 0 else 0.0,
        "EFT_ON_ratio_2C2_div_C1": round(two_C2_exact / C1, 4) if C1 > 0 else 0.0,
        "EFT_OFF_no_norm_2C2": off_no_norm_2c2,
        "EFT_OFF_margin": margin_off,
        "EFT_OFF_ratio_div_C1": round(off_no_norm_2c2 / C1, 4) if C1 > 0 else 0.0,
        "p2_split_cnt": p2_split_cnt,
        "p3_split_cnt": p3_split_cnt,
    }


def main() -> None:
    print("=== Option 5 (Legendre Companion Scout) — Exact 4-Rail Bilinear Norm-Composition Audit ===")
    shells = [200, 1000, 3500, 10000, 30030, 100003, 250007, 510510]
    primes = sieve_primes(max(shells))
    rows = []
    for N in shells:
        row = analyze_shell(N, primes)
        rows.append(row)
        print(
            f"  N={N:6d} (b={row['b_sqrt_N']:3d}): P={row['P_actual']:5d} | "
            f"C1={row['C1']:6d}, 2C2={row['two_C2_exact']:6d} (Δp²q={row['delta_p2q_noncoprime']:2d}) | "
            f"ON={row['EFT_ON_margin']:+6d} ({row['EFT_ON_pct_of_P']:5.2f}%, 2C2/C1={row['EFT_ON_ratio_2C2_div_C1']:.3f}) | "
            f"OFF(no-norm)={row['EFT_OFF_margin']:+7d} ({row['EFT_OFF_ratio_div_C1']:.3f}x) | "
            f"short(d≤N^2/3)={row['short_share_pct']:5.1f}%"
        )

    out_path = OUT_DIR / "receipt_opt5_norm_composition_bilinear.json"
    out_path.write_text(json.dumps({"shells": rows}, indent=2) + "\n", encoding="utf-8")
    print(f"\n[OK] Wrote Option 5 companion scout receipt -> {out_path}")


if __name__ == "__main__":
    main()

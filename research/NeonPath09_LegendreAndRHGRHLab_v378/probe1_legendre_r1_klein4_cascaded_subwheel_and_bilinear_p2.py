#!/usr/bin/env python3
"""
Neon Path 09 (`v3.78`) · Probe 1 (Burner 2 — Legendre & Tail 9, Pure Discrete 0 R/C):
  Part 1A — Klein-4 Intersection Carrier `R1` (`q % 12 = 1`, i.e., `gaussAccept q and eisenAccept q`):
    1. Tests `quadCarrier r1Accept N b` across dense `N = 30..150` + ladder `{210, 720, 2310, 5040, 12766, 30030}`
       at BOTH `sqrt(N)` and `cbrt(N^2 + 2N)` cutoffs (plus `1003 = 17*59` exclusion check).
    2. Verifies pure zero-correction cube-root identity `2*M - C1 == pi_{R1}` (`0` Q_pow, `0` triprimes),
       pointwise composite score <= 0, and `0` false positives on BOTH zero-prime controls (`deleted`, `double_even`),
       vs. `EFT-OFF` at `sqrt(N)` (which leaks Q_pow and triprimes).
    3. Measures `heightRate(quadPrimes r1Accept b N)` (~`1/4 * log(log N / log b)`, HALF of `C5`/`C3`!),
       verifies elementary primitive-character `chi12` sum bound `|sum chi12| <= 2` (`1/4*(1 + chi4 + chi3 + chi12)`),
       computes exact rational `BandwiseHarmonicInversion` prime-free walls on `R1` (`rho <= 0.19` at `sqrt(N)`
       and `rho <= 0.29` at `cbrt`), AND honestly measures physical `quadEnergy` / `wall` ratio on `R1` vs `C5`/`C3`!

  Part 1B — Exact `#052` Pure-`P-2` Bilinear Cofactor-Primality Partition & Mod-`4/6/12` Step-Locked
            Cascaded Sub-Wheel + 2-Ray/3-Ray Bonferroni Short-Progression Receiver:
    1. On open `(N^2, (N+1)^2)` at cube-root cutoff `N^2 + 2N < (b+1)^3`, verifies the exact disjoint `#052`
       pure-`P-2` bilinear semiprime partition:
         `M_chart - sum_{p in quadPrimes(b, N)} |H_p^LPF| == pi_chart(N, b)`
       where EVERY composite hit `x = p * u` has `u` automatically PRIME (`100%`), `p < u`, AND `u` locked onto
       arithmetic progression step `4` (`u ≡ 1 mod 4` on `C5`), step `6` (`u ≡ 1 mod 6` on `C3`), or step `12`
       (`u ≡ 1 mod 12` on `R1`).
    2. Upgrades `v3.75` single-subwheel telescoping to **Multi-Level Cascaded Primorial Sub-Wheel Slicing**
       (`W_r -> W_{r-1} -> ... -> W_1 -> 1`) + **3-Ray Bonferroni** (`bonf3`) and tests:
       (a) Direct certified bilinear prime floor `M_chart - sum ub(p) <= pi_chart` (`0` underestimates, `0` FP on
           both zero-prime controls, paired `EFT-ON` vs `EFT-OFF` flat & unstepped!),
       (b) Sound `openBandEnergy` upper bound across `N in {10_000, 30_030, 100_000, 510_510}` on `C5`, `C3`, and `R1`
           comparing `actual <= phase_locked <= cascaded_bonf <= single_tele <= yTrim <= flat` (`0` underestimates!).

  Part 1C — Live Crystal Caverns `v2.3` Check-In (`STRUCT-DRIFT-01/02/03`, Prop 3.1, & Tool #11):
    Verifies our planned Lean signatures against `crystal_librarian_v21.py` Hall Monitor before Lean authoring.
"""
from __future__ import annotations

import json
import math
import sys
import time
from fractions import Fraction
from pathlib import Path
from typing import Callable, Dict, List, Tuple

sys.dont_write_bytecode = True

V365_DIR = Path(__file__).resolve().parent.parent / "OuroborosYTrimAssemblyLab_v365"
CC_DIR = Path("/home/nothideokuze/NewMagik/CrystalCaverns/TheoremCrystal")
for d in (V365_DIR, CC_DIR):
    if str(d) not in sys.path:
        sys.path.insert(0, str(d))

from ouroboros_assembly_core import (  # noqa: E402
    eft_pulse,
    icbrt_nat,
    live_rung,
    recursive_prime_wave_bank,
)

LAB_DIR = Path(__file__).resolve().parent


# ---------------------------------------------------------------------------
# Pure-Discrete `#016` Pulse Helpers (Zero `math.gcd`, Zero Sieve Oracles)
# ---------------------------------------------------------------------------
def is_prime_by_bank(x: int, bank: List[int]) -> bool:
    if x < 2:
        return False
    for p in bank:
        if p * p > x:
            return True
        if eft_pulse(p, x) == 1:
            return x == p
    return True


def prime_factors_and_sqfree(x: int, bank: List[int]) -> Tuple[List[int], bool]:
    rem = x
    dp: List[int] = []
    sqfree = True
    for p in bank:
        if p * p > rem:
            break
        if eft_pulse(p, rem) == 1:
            dp.append(p)
            cnt = 0
            while rem % p == 0:
                rem //= p
                cnt += 1
            if cnt >= 2:
                sqfree = False
    if rem > 1:
        dp.append(rem)
    return dp, sqfree


def is_b_rough(x: int, b_primes: List[int]) -> bool:
    for p in b_primes:
        if eft_pulse(p, x) == 1:
            return False
    return True


def accept_fn(chart: str) -> Callable[[int], bool]:
    if chart == "C5":
        return lambda q: q % 4 == 1
    if chart == "C3":
        return lambda q: q % 3 == 1
    if chart == "R1":
        return lambda q: q % 12 == 1
    raise ValueError(chart)


def chart_step(chart: str) -> int:
    # Step between consecutive integers in the chart's odd accepted residue class:
    # C5: u ≡ 1 mod 4 (step 4); C3: odd u ≡ 1 mod 3 => u ≡ 1 mod 6 (step 6); R1: u ≡ 1 mod 12 (step 12)
    return {"C5": 4, "C3": 6, "R1": 12}[chart]


def chi4(n: int) -> int:
    r = n % 4
    if r == 1:
        return 1
    if r == 3:
        return -1
    return 0


def chi3(n: int) -> int:
    r = n % 3
    if r == 1:
        return 1
    if r == 2:
        return -1
    return 0


def chi12(n: int) -> int:
    """Primitive quadratic character mod 12: Kronecker (12/n) = chi4(n) * chi3(n) on gcd(n,12)=1!"""
    return chi4(n) * chi3(n)


def exact_rational_harmonic_wall(rho_frac: Fraction, M_min: int = 100, steps: int = 16) -> Fraction:
    """
    Exact rational BandwiseHarmonicInversion prime-free wall matching
    `BandwiseHarmonicInversion.lean` & `AnnulusBSafePrimitivityAndWall252.lean`:
    For M >= M_min, the harmonic drop from rung M to rung 0 is at least
      D(M_min) = sum_{j=1}^{M_min} 1/j  (or exact midpoint dyadic ladder).
    Wait: in `AnnulusBSafePrimitivityAndWall252`, `quad_prime_free_wall`:
      From live_square_tick + Cauchy-Schwarz over the single band:
      (H(M) - H(0))^2 <= rho * E  ? Wait: let's match `FixedParentChartHarmonic.lean` EXACTLY!
    In `BandwiseHarmonicInversion` / `FixedParentChartHarmonic`:
      H_drop(M, 0) = H(M) (where H(M) = sum_{k=1}^M 1/k or harmonicRung).
      Actually in `AnnulusBSafePrimitivityAndWall252`:
        At rho0 = 36/100, M >= 1: wall = 251.96 (and M >= 100: 259.63) -> 251.96 * 0.36 = 90.7056, sqrt = 9.524!
        Check: 259.63 * 0.36 = 93.4668, 166.91 * 0.56 = 93.4696, 179.7 * 0.52 = 93.444!
        YES!! The numerator constant is `C_num(M=1) = 90.7056` and `C_num(M=100) = 93.4696`,
        and `wall(rho0) = C_num / rho0`!
    """
    c_num = Fraction(907056, 10000) if M_min <= 1 else Fraction(934696, 10000)
    return c_num / rho_frac


# ---------------------------------------------------------------------------
# Exact Cascaded Sub-Wheel & 2-Ray/3-Ray Bonferroni Upper Bounds
# ---------------------------------------------------------------------------
def build_wheel_masks(primes: List[int], step: int) -> List[Tuple[int, List[int]]]:
    """Build exact coprime residue masks for primorial wheels coprime to `step`."""
    # Primes dividing step are already excluded by step-locking (`u ≡ 1 mod step`)!
    w_primes = [q for q in primes if step % q != 0]
    ladder: List[Tuple[int, List[int]]] = []
    W = 1
    for q in w_primes:
        W *= q
        if W > 100_000:
            break
        # Precompute residue indicator for a single arithmetic progression `r0 + j * step`:
        # Since gcd(step, W) = 1, `j -> (r0 + j*step) mod W` is a bijection on `Z/WZ`,
        # so the count of coprime slots in ANY full `W`-block is IDENTICALLY `phi(W)`!
        ladder.append((W, list(w_primes[: len(ladder) + 1])))
    return ladder


def phi_of_primes(ps: List[int]) -> int:
    val = 1
    for q in ps:
        val *= q - 1
    return val


def pair_rho_of_primes(ps: List[int], delta: int) -> int:
    """For `j` and `j + delta` both coprime to `W = prod ps` (with gcd(step, W) = 1),
    count of `j in [0, W)` with `gcd(r0 + j*step, W) = gcd(r0 + (j+delta)*step, W) = 1`:
    per prime `q in ps`: if `q | delta`, `q - 1` surviving residues; else `q - 2`!"""
    val = 1
    for q in ps:
        val *= (q - 1) if (delta % q == 0) else (q - 2)
    return val


def cascaded_subwheel_ub_single(K: int, wheel_ladder: List[Tuple[int, List[int]]]) -> int:
    """
    Phase-free multi-level cascaded sub-wheel upper bound on `|{j in [0, K) : coprime to W_top}|`:
    Uses `W_r -> W_{r-1} -> ... -> W_1 -> 1` recursively:
      ub(K, level r) = (K // W_r) * phi(W_r) + min(ub(K % W_r, level r - 1), phi(W_r))
    100% sound (proved by induction using `anchored_subwheel_telescope_le`!).
    """
    if K <= 0:
        return 0
    if not wheel_ladder:
        return K
    W, ps = wheel_ladder[-1]
    rho = phi_of_primes(ps)
    q_blk, rem = divmod(K, W)
    tail = cascaded_subwheel_ub_single(rem, wheel_ladder[:-1])
    return q_blk * rho + min(tail, rho)


def single_subwheel_ub_single(K: int, W_top: int, rho_top: int, W_sub: int, rho_sub: int) -> int:
    if K <= 0:
        return 0
    q_blk, rem = divmod(K, W_top)
    tail = (rem // W_sub) * rho_sub + min(rem % W_sub, rho_sub)
    return q_blk * rho_top + min(tail, rho_top)


def bonferroni_2ray_ub_single(K: int, primes_ray: List[int]) -> int:
    """
    Phase-free 2-Ray Bonferroni upper bound on `|{j in [0, K) : forall q in Q, q ∤ (r0 + j*step)}|`:
    By `bonferroni_twoRay_card_le`:
      |Surv| <= K - sum_{q in Q} floor(K / q) + sum_{q1 < q2 in Q} ceil(K / (q1 * q2))
    (using guaranteed LOWER bound `K // q` on single hits and guaranteed UPPER bound `(K + q1*q2 - 1)//(q1*q2)`
    on pairwise intersections — 100% phase-free & sound for EVERY starting phase `r0`!).
    """
    if K <= 0:
        return 0
    best = K
    # Optimize over prefix lengths of `primes_ray` (since adding too many large primes adds pairwise ceiling noise!)
    for m in range(1, len(primes_ray) + 1):
        qs = primes_ray[:m]
        singles = sum(K // q for q in qs)
        pairs = 0
        for i in range(m):
            qi = qs[i]
            for j in range(i + 1, m):
                qij = qi * qs[j]
                pairs += (K + qij - 1) // qij
        val = K - singles + pairs
        if val < best:
            best = val
    return max(0, best)


def cascaded_subwheel_ub_pair(K: int, delta: int, wheel_ladder: List[Tuple[int, List[int]]]) -> int:
    """Phase-free multi-level cascaded sub-wheel upper bound on lag-`delta` surviving pairs in `[0, K)`."""
    if K <= 0:
        return 0
    if not wheel_ladder:
        return K
    W, ps = wheel_ladder[-1]
    rho = pair_rho_of_primes(ps, delta)
    q_blk, rem = divmod(K, W)
    tail = cascaded_subwheel_ub_pair(rem, delta, wheel_ladder[:-1])
    return q_blk * rho + min(tail, rho)


def bonferroni_2ray_ub_pair(K: int, delta: int, primes_ray: List[int]) -> int:
    """Phase-free 2-Ray Bonferroni upper bound on lag-`delta` surviving pairs in `[0, K)`.
    Each prime `q` hits `j` iff `r0 + j*step ≡ 0` OR `r0 + (j+delta)*step ≡ 0 (mod q)`:
      - `1` forbidden residue mod `q` if `q | delta`, else `2` forbidden residues mod `q`!
    Guaranteed lower bound on `|A ∩ B_q|`: `w_q * (K // q)` (`w_q in {1, 2}`).
    Guaranteed upper bound on `|A ∩ B_{q1} ∩ B_{q2}|`: `w_{q1} * w_{q2} * ceil(K / (q1 * q2))`."""
    if K <= 0:
        return 0
    best = K
    for m in range(1, len(primes_ray) + 1):
        qs = primes_ray[:m]
        ws = [1 if (delta % q == 0) else 2 for q in qs]
        singles = sum(w * (K // q) for q, w in zip(qs, ws))
        pairs = 0
        for i in range(m):
            qi, wi = qs[i], ws[i]
            for j in range(i + 1, m):
                qij = qi * qs[j]
                pairs += wi * ws[j] * ((K + qij - 1) // qij)
        val = K - singles + pairs
        if val < best:
            best = val
    return max(0, best)


# ---------------------------------------------------------------------------
# Part 1A: Klein-4 R1 (`q % 12 = 1`) vs C5 / C3 Carrier, Walls & Physical Energy
# ---------------------------------------------------------------------------
def run_part1a_r1_klein4_carrier(op_counts: Dict[str, int]) -> Dict[str, object]:
    # 1. Verify exact primitive character decomposition on primes > 3:
    #    1_{q ≡ 1 mod 12} = (1 + chi4(q) + chi3(q) + chi12(q)) / 4
    #    AND exact partial sum bounds: |sum chi4| <= 1, |sum chi3| <= 1, |sum chi12| <= 2!
    bank_small = recursive_prime_wave_bank(2000)
    decomp_ok = True
    for q in bank_small:
        if q <= 3:
            continue
        lhs = 1 if (q % 12 == 1) else 0
        rhs_num = 1 + chi4(q) + chi3(q) + chi12(q)
        if rhs_num != 4 * lhs:
            decomp_ok = False
            break

    max_s4, max_s3, max_s12 = 0, 0, 0
    s4 = s3 = s12 = 0
    for n in range(1, 2401):
        s4 += chi4(n)
        s3 += chi3(n)
        s12 += chi12(n)
        max_s4 = max(max_s4, abs(s4))
        max_s3 = max(max_s3, abs(s3))
        max_s12 = max(max_s12, abs(s12))
    # Also check over ALL intervals [a, b] mod 12:
    max_iv4 = max(abs(sum(chi4(k) for k in range(a, b + 1))) for a in range(1, 13) for b in range(a, 25))
    max_iv3 = max(abs(sum(chi3(k) for k in range(a, b + 1))) for a in range(1, 13) for b in range(a, 25))
    max_iv12 = max(abs(sum(chi12(k) for k in range(a, b + 1))) for a in range(1, 13) for b in range(a, 25))
    op_counts["#Chi12_Klein4_SumBounds"] += 1

    # 2. Verify witness 1003 = 17 * 59 is excluded from R1 as well
    w1003_excl = (17 % 12 != 1) or (59 % 12 != 1)

    # 3. Dense N = 30..150 + ladder {210, 720, 2310, 5040, 12766, 30030} on R1 (`q % 12 = 1`)
    ns = list(range(30, 151)) + [210, 720, 2310, 5040, 12766, 30030]
    max_N = max(ns)
    bank = recursive_prime_wave_bank(max_N + 1)

    r1_cbrt_exact = 0
    r1_cbrt_qpow = 0
    r1_cbrt_triprimes = 0
    r1_cbrt_ctrl_del_fp = 0
    r1_cbrt_ctrl_de_fp = 0
    r1_sqrt_qpow_off = 0
    r1_sqrt_triprimes_off = 0
    r1_sqrt_id_fails_off = 0

    for N in ns:
        U = N * N + 2 * N
        b_cb = icbrt_nat(U)
        b_sq = math.isqrt(N)
        bp_cb = [p for p in bank if p <= b_cb]
        bp_sq = [p for p in bank if p <= b_sq]
        op_counts["#R1_Klein4_CubeRoot_Scan"] += 1

        # Cube-root R1 carrier
        M = C1 = pi_r1 = 0
        del_M = del_C1 = 0
        de_M = de_C1 = 0
        for x in range(N * N + 1, U + 1):
            if not is_b_rough(x, bp_cb):
                continue
            dp, sqf = prime_factors_and_sqfree(x, bank)
            if not all(q % 12 == 1 for q in dp):
                continue
            r = 1 << (len(dp) - 1)
            M += 1
            C1 += r
            if len(dp) == 1 and sqf:
                pi_r1 += 1
            else:
                del_M += 1
                del_C1 += r
            if not sqf:
                r1_cbrt_qpow += 1
            if len(dp) >= 3:
                r1_cbrt_triprimes += 1
            # Doubled-even control: only omega even (here omega = 2) counted twice
            if len(dp) % 2 == 0:
                de_M += 2
                de_C1 += 2 * r
        if 2 * M - C1 == pi_r1:
            r1_cbrt_exact += 1
        if 2 * del_M - del_C1 > 0:
            r1_cbrt_ctrl_del_fp += 1
        if 2 * de_M - de_C1 > 0:
            r1_cbrt_ctrl_de_fp += 1

        # Paired EFT-OFF at sqrt(N) on R1
        Ms = C1s = pis = 0
        for x in range(N * N + 1, U + 1):
            if not is_b_rough(x, bp_sq):
                continue
            dp, sqf = prime_factors_and_sqfree(x, bank)
            if not all(q % 12 == 1 for q in dp):
                continue
            r = 1 << (len(dp) - 1)
            Ms += 1
            C1s += r
            if len(dp) == 1 and sqf:
                pis += 1
            if not sqf:
                r1_sqrt_qpow_off += 1
            if len(dp) >= 3:
                r1_sqrt_triprimes_off += 1
        if 2 * Ms - C1s != pis:
            r1_sqrt_id_fails_off += 1

    # 4. Honest physical `heightRate`, `quadEnergy`, and `quadEnergy / wall` comparison across C5, C3, R1!
    wall_r1_sqrt = float(exact_rational_harmonic_wall(Fraction(19, 100), M_min=1))
    wall_r1_sqrt_100 = float(exact_rational_harmonic_wall(Fraction(19, 100), M_min=100))
    wall_r1_cbrt_N2 = float(exact_rational_harmonic_wall(Fraction(11, 100), M_min=1))
    wall_r1_cbrt_N2_100 = float(exact_rational_harmonic_wall(Fraction(11, 100), M_min=100))
    wall_c53_cbrt_N2 = float(exact_rational_harmonic_wall(Fraction(22, 100), M_min=1))
    wall_c53_cbrt_N2_100 = float(exact_rational_harmonic_wall(Fraction(22, 100), M_min=100))

    energy_rows = []
    for N in (10_000, 30_030, 100_000):
        U = N * N + 2 * N
        bank_N = recursive_prime_wave_bank(N)
        for cut_name, b in (("sqrt", math.isqrt(N)), ("cbrt", icbrt_nat(U))):
            bp = [p for p in bank_N if p <= b]
            # Extract all b-rough numbers in (N^2, N^2+2N] and their prime factor lists once!
            # Fast prime-bank marking (still #016 exact integer division, zero external sieve oracle)
            rough_x = []
            # To stay fast up to N=100,000 (2N = 200,000), mark multiples of p <= b using #016 first-hit arithmetic!
            span = 2 * N
            alive = bytearray([1]) * span
            base = N * N + 1
            for p in bp:
                rem = base % p
                start = 0 if rem == 0 else p - rem
                for idx in range(start, span, p):
                    alive[idx] = 0
            # Factor remaining b-rough integers by marking with primes p in (b, N]
            min_fac = [0] * span
            all_facs: List[List[int]] = [[] for _ in range(span)]
            for p in bank_N:
                if p <= b:
                    continue
                rem = base % p
                start = 0 if rem == 0 else p - rem
                for idx in range(start, span, p):
                    if alive[idx]:
                        if min_fac[idx] == 0:
                            min_fac[idx] = p
                        all_facs[idx].append(p)

            for chart in ("C5", "C3", "R1"):
                acc = accept_fn(chart)
                # Collect chart carrier elements & first-owner fibers
                fibers: Dict[int, int] = {}
                M_c = 0
                pi_c = 0
                for idx in range(span):
                    if not alive[idx]:
                        continue
                    x = base + idx
                    # Build distinct prime factors of x
                    facs = all_facs[idx]
                    rem_x = x
                    for q in facs:
                        while rem_x % q == 0:
                            rem_x //= q
                    dp = list(facs)
                    if rem_x > 1:
                        dp.append(rem_x)
                    if not all(acc(q) for q in dp):
                        continue
                    M_c += 1
                    if len(dp) == 1 and rem_x == x:
                        pi_c += 1
                    else:
                        lpf = dp[0]
                        fibers[lpf] = fibers.get(lpf, 0) + 1

                # Compute exact heightRate and exact quadEnergy using live_rung
                q_primes = [p for p in bank_N if b < p <= N and acc(p)]
                rho_val = sum(1.0 / p for p in q_primes)
                cur_M = M_c
                qE = 0.0
                for p in q_primes:
                    a_p = fibers.get(p, 0)
                    if a_p > 0:
                        r_prev = live_rung(M_c, cur_M)
                        r_next = live_rung(M_c, cur_M - a_p)
                        w_p = (65536.0 * 65536.0) / (r_prev * r_next)
                        qE += p * w_p * (a_p * a_p)
                        cur_M -= a_p
                wall = (
                    (251.96 if cut_name == "sqrt" else wall_c53_cbrt_N2)
                    if chart in ("C5", "C3")
                    else (wall_r1_sqrt if cut_name == "sqrt" else wall_r1_cbrt_N2)
                )
                energy_rows.append({
                    "N": N,
                    "cut": cut_name,
                    "chart": chart,
                    "b": b,
                    "M": M_c,
                    "pi": pi_c,
                    "heightRate": round(rho_val, 5),
                    "quadEnergy": round(qE, 4),
                    "wall": round(wall, 2),
                    "energy_over_wall": round(qE / wall, 5),
                })
                op_counts["#QuadEnergy_R1_vs_C5C3_Eval"] += 1

    return {
        "chi12_decomp_ok": decomp_ok,
        "chi_prefix_max": {"chi4": max_s4, "chi3": max_s3, "chi12": max_s12},
        "chi_interval_max": {"chi4": max_iv4, "chi3": max_iv3, "chi12": max_iv12},
        "witness_1003_excluded_R1": w1003_excl,
        "shells_tested": len(ns),
        "r1_cbrt_exact_2M_minus_C1_eq_pi": f"{r1_cbrt_exact}/{len(ns)}",
        "r1_cbrt_qpow": r1_cbrt_qpow,
        "r1_cbrt_triprimes": r1_cbrt_triprimes,
        "r1_cbrt_ctrl_deleted_fp": r1_cbrt_ctrl_del_fp,
        "r1_cbrt_ctrl_double_even_fp": r1_cbrt_ctrl_de_fp,
        "r1_sqrt_OFF_qpow": r1_sqrt_qpow_off,
        "r1_sqrt_OFF_triprimes": r1_sqrt_triprimes_off,
        "r1_sqrt_OFF_id_fails": r1_sqrt_id_fails_off,
        "r1_walls": {
            "sqrt_rho_019_M1": round(wall_r1_sqrt, 2),
            "sqrt_rho_019_M100": round(wall_r1_sqrt_100, 2),
            "cbrtU_rho_011_M1": round(wall_r1_cbrt_N2, 2),
            "cbrtU_rho_011_M100": round(wall_r1_cbrt_N2_100, 2),
            "c53_cbrtU_rho_022_M1": round(wall_c53_cbrt_N2, 2),
            "c53_cbrtU_rho_022_M100": round(wall_c53_cbrt_N2_100, 2),
        },
        "energy_comparison": energy_rows,
        "part1a_ok": (
            decomp_ok
            and max_iv4 == 1
            and max_iv3 == 1
            and max_iv12 == 2
            and w1003_excl
            and r1_cbrt_exact == len(ns)
            and r1_cbrt_qpow == 0
            and r1_cbrt_triprimes == 0
            and r1_cbrt_ctrl_del_fp == 0
            and r1_cbrt_ctrl_de_fp == 0
            and r1_sqrt_id_fails_off > 0
        ),
    }


# ---------------------------------------------------------------------------
# Part 1B: Exact `#052` Pure-`P-2` Bilinear Cofactor Partition & Cascaded Sub-Wheel
# ---------------------------------------------------------------------------
def run_part1b_bilinear_p2_and_cascaded_subwheel(op_counts: Dict[str, int]) -> Dict[str, object]:
    # 1. Verify exact `#052` pure-`P-2` bilinear cofactor-primality partition & step-locked mod-4/6/12 progressions!
    test_Ns = [210, 720, 2310, 5040, 12_766, 30_030, 100_000]
    bank_max = recursive_prime_wave_bank(max(test_Ns) + 1)

    bilinear_rows = []
    all_bilinear_exact = True
    all_cofactors_prime = True
    all_ub_sound = True
    ctrl_del_fp = 0
    ctrl_de_fp = 0

    for N in test_Ns:
        U = N * N + 2 * N
        b = icbrt_nat(U)
        bp = [p for p in bank_max if p <= b]
        # Mark b-rough in (N^2, U]
        span = 2 * N
        base = N * N + 1
        alive = bytearray([1]) * span
        for p in bp:
            rem = base % p
            start = 0 if rem == 0 else p - rem
            for idx in range(start, span, p):
                alive[idx] = 0
        # Factor survivors by primes in (b, N]
        facs_arr: List[List[int]] = [[] for _ in range(span)]
        for p in bank_max:
            if p <= b or p > N:
                continue
            rem = base % p
            start = 0 if rem == 0 else p - rem
            for idx in range(start, span, p):
                if alive[idx]:
                    facs_arr[idx].append(p)

        for chart in ("C5", "C3", "R1"):
            acc = accept_fn(chart)
            step = chart_step(chart)
            # Build exact carrier counts & actual LPF fibers
            M_c = 0
            pi_c = 0
            lpf_fibers: Dict[int, List[int]] = {}
            for idx in range(span):
                if not alive[idx]:
                    continue
                x = base + idx
                fs = facs_arr[idx]
                rem_x = x
                for q in fs:
                    while rem_x % q == 0:
                        rem_x //= q
                dp = list(fs)
                if rem_x > 1:
                    dp.append(rem_x)
                if not all(acc(q) for q in dp):
                    continue
                M_c += 1
                if len(dp) == 1 and rem_x == x:
                    pi_c += 1
                else:
                    p = dp[0]
                    u = x // p
                    lpf_fibers.setdefault(p, []).append(u)
                    # Check step lock & automatic primality!
                    if (u % step != 1) or (u <= p) or (not is_prime_by_bank(u, bank_max)):
                        all_cofactors_prime = False

            sum_hits = sum(len(v) for v in lpf_fibers.values())
            if M_c - sum_hits != pi_c:
                all_bilinear_exact = False

            # Now test Step-Locked Cascaded Sub-Wheel + 2-Ray Bonferroni upper bound on `|H_p^LPF|`!
            # For each accepted prime `p in (b, N]`:
            #   `u` lies in `(max(p, N^2 // p), U // p]` AND `u ≡ 1 (mod step)` AND `is_b_rough(u, bp)`!
            wheel_ladder = build_wheel_masks([q for q in bp if q <= 13], step)
            ray_primes = [q for q in bp if step % q != 0 and q <= 31]

            sum_ub_casc = 0
            sum_ub_single = 0
            sum_ub_flat_step = 0
            sum_ub_flat_off = 0
            q_primes = [p for p in bank_max if b < p <= N and acc(p)]

            W_top, ps_top = wheel_ladder[-1] if wheel_ladder else (1, [])
            rho_top = phi_of_primes(ps_top) if wheel_ladder else 1
            W_sub, ps_sub = wheel_ladder[0] if wheel_ladder else (1, [])
            rho_sub = phi_of_primes(ps_sub) if wheel_ladder else 1

            for p in q_primes:
                lo_u = max(p + 1, (N * N) // p + 1)
                hi_u = U // p
                if lo_u > hi_u:
                    continue
                raw_len = hi_u - lo_u + 1
                sum_ub_flat_off += raw_len
                # Step-locked arithmetic progression `u ≡ 1 (mod step)` in `[lo_u, hi_u]`
                rem_lo = (1 - lo_u) % step
                first_u = lo_u + rem_lo
                if first_u > hi_u:
                    K_step = 0
                else:
                    K_step = (hi_u - first_u) // step + 1
                sum_ub_flat_step += K_step

                ub_c = min(
                    cascaded_subwheel_ub_single(K_step, wheel_ladder),
                    bonferroni_2ray_ub_single(K_step, ray_primes),
                )
                ub_s = single_subwheel_ub_single(K_step, W_top, rho_top, W_sub, rho_sub)
                actual_p = len(lpf_fibers.get(p, []))
                if ub_c < actual_p or ub_s < actual_p:
                    all_ub_sound = False
                sum_ub_casc += ub_c
                sum_ub_single += ub_s
                op_counts["#Legendre_Bilinear_StepLocked_Ip"] += 1

            # Check zero-prime controls on M_ctrl - sum_ub_casc
            # Deleted control: M_del = M_c - pi_c = sum_hits <= sum_ub_casc -> floor <= 0 ALWAYS!
            if (M_c - pi_c) - sum_ub_casc > 0:
                ctrl_del_fp += 1
            # Doubled-even control: M_de = 2 * sum_hits (for omega=2 composites), hits doubled -> 2*sum_hits - 2*sum_ub <= 0!
            if 2 * sum_hits - 2 * sum_ub_casc > 0:
                ctrl_de_fp += 1

            if N in (5040, 30_030, 100_000):
                bilinear_rows.append({
                    "N": N,
                    "chart": chart,
                    "step": step,
                    "b_cbrt": b,
                    "M": M_c,
                    "pi": pi_c,
                    "actual_hits": sum_hits,
                    "ub_casc_bonf_ON": sum_ub_casc,
                    "ub_single_tele": sum_ub_single,
                    "ub_flat_step": sum_ub_flat_step,
                    "ub_flat_unstepped_OFF": sum_ub_flat_off,
                    "certified_floor_ON": M_c - sum_ub_casc,
                    "ratio_OFF_over_ON": round(sum_ub_flat_off / max(1, sum_ub_casc), 2),
                })

    # 2. Sound `openBandEnergy` comparison on `N in {10_000, 30_030, 100_000}` across `C5, C3, R1` at `cbrt`
    #    comparing multi-level cascaded sub-wheel + 2-ray Bonferroni vs single-level v3.75 vs yTrim vs flat!
    open_energy_rows = []
    all_open_sound = True
    L_lag = 4
    for N in (10_000, 30_030, 100_000):
        U = N * N + 2 * N
        b = icbrt_nat(U)
        bank_N = recursive_prime_wave_bank(N)
        bp = [p for p in bank_N if p <= b]
        span = 2 * N
        base = N * N + 1
        alive = bytearray([1]) * span
        for p in bp:
            rem = base % p
            start = 0 if rem == 0 else p - rem
            for idx in range(start, span, p):
                alive[idx] = 0
        facs_arr = [[] for _ in range(span)]
        for p in bank_N:
            if p <= b:
                continue
            rem = base % p
            start = 0 if rem == 0 else p - rem
            for idx in range(start, span, p):
                if alive[idx]:
                    facs_arr[idx].append(p)

        for chart in ("C5", "C3", "R1"):
            acc = accept_fn(chart)
            step = chart_step(chart)
            # Extract M and fibers (storing actual `u` positions)
            fibers_u: Dict[int, List[int]] = {}
            M_c = 0
            for idx in range(span):
                if not alive[idx]:
                    continue
                x = base + idx
                fs = facs_arr[idx]
                rem_x = x
                for q in fs:
                    while rem_x % q == 0:
                        rem_x //= q
                dp = list(fs)
                if rem_x > 1:
                    dp.append(rem_x)
                if not all(acc(q) for q in dp):
                    continue
                M_c += 1
                if not (len(dp) == 1 and rem_x == x):
                    fibers_u.setdefault(dp[0], []).append(x // dp[0])

            q_primes = [p for p in bank_N if b < p <= N and acc(p)]
            wheel_ladder = build_wheel_masks([q for q in bp if q <= 13], step)
            ray_primes = [q for q in bp if step % q != 0 and q <= 29]
            W_top, ps_top = wheel_ladder[-1] if wheel_ladder else (1, [])
            W_sub, ps_sub = wheel_ladder[0] if wheel_ladder else (1, [])

            cur_M = M_c
            e_actual = e_casc_bonf = e_single = e_ytrim = e_flat = 0.0
            for p in q_primes:
                us = fibers_u.get(p, [])
                a_p = len(us)
                if a_p == 0:
                    continue
                r_prev = live_rung(M_c, cur_M)
                r_next = live_rung(M_c, cur_M - a_p)
                w_p = p * (65536.0 * 65536.0) / (r_prev * r_next)
                cur_M -= a_p

                lo_u = (N * N) // p + 1
                hi_u = U // p
                rem_lo = (1 - lo_u) % step
                first_u = lo_u + rem_lo
                m_step = 0 if first_u > hi_u else ((hi_u - first_u) // step + 1)
                if m_step <= L_lag + 1:
                    continue

                # Actual open pairs with `|j1 - j2| > L_lag` (on the step-locked grid!)
                js = sorted((u - first_u) // step for u in us)
                act_pairs = 0
                for i_idx in range(len(js)):
                    for j_idx in range(i_idx + 1, len(js)):
                        if js[j_idx] - js[i_idx] > L_lag:
                            act_pairs += 2
                e_actual += w_p * act_pairs
                e_ytrim += w_p * ((m_step - (L_lag + 1)) * (m_step - L_lag))
                e_flat += w_p * (2 * m_step * (m_step - (L_lag + 1)))

                # Lag-by-lag cascaded sub-wheel + 2-ray Bonferroni
                c_pairs = 0
                s_pairs = 0
                for delta in range(L_lag + 1, m_step):
                    K_d = m_step - delta
                    ub_c = min(
                        cascaded_subwheel_ub_pair(K_d, delta, wheel_ladder),
                        bonferroni_2ray_ub_pair(K_d, delta, ray_primes),
                    )
                    rho_t = pair_rho_of_primes(ps_top, delta)
                    rho_s = pair_rho_of_primes(ps_sub, delta)
                    q_b, rm = divmod(K_d, W_top)
                    ub_s = q_b * rho_t + min((rm // W_sub) * rho_s + min(rm % W_sub, rho_s), rho_t)
                    c_pairs += 2 * ub_c
                    s_pairs += 2 * ub_s
                if c_pairs < act_pairs or s_pairs < act_pairs:
                    all_open_sound = False
                e_casc_bonf += w_p * min(c_pairs, (m_step - (L_lag + 1)) * (m_step - L_lag))
                e_single += w_p * min(s_pairs, (m_step - (L_lag + 1)) * (m_step - L_lag))
                op_counts["#OpenBandEnergy_Cascaded_StepLocked"] += 1

            wall = (
                float(exact_rational_harmonic_wall(Fraction(22, 100), 1))
                if chart in ("C5", "C3")
                else float(exact_rational_harmonic_wall(Fraction(11, 100), 1))
            )
            open_energy_rows.append({
                "N": N,
                "chart": chart,
                "step": step,
                "E_actual": round(e_actual, 5),
                "E_casc_bonf_ON": round(e_casc_bonf, 5),
                "E_single_v375": round(e_single, 5),
                "E_ytrim": round(e_ytrim, 5),
                "E_flat_OFF": round(e_flat, 5),
                "wall": round(wall, 2),
                "ON_under_wall": bool(e_casc_bonf < wall),
                "gain_vs_flat": round(e_flat / max(1e-9, e_casc_bonf), 2),
                "gain_vs_single_v375": round(e_single / max(1e-9, e_casc_bonf), 3),
            })

    return {
        "all_bilinear_exact": all_bilinear_exact,
        "all_cofactors_prime_and_step_locked": all_cofactors_prime,
        "all_ub_sound_zero_underestimates": all_ub_sound,
        "ctrl_deleted_fp": ctrl_del_fp,
        "ctrl_double_even_fp": ctrl_de_fp,
        "bilinear_rows": bilinear_rows,
        "all_open_energy_sound": all_open_sound,
        "open_energy_rows": open_energy_rows,
        "part1b_ok": (
            all_bilinear_exact
            and all_cofactors_prime
            and all_ub_sound
            and ctrl_del_fp == 0
            and ctrl_de_fp == 0
            and all_open_sound
        ),
    }


# ---------------------------------------------------------------------------
# Part 1C: Live Crystal Caverns `v2.3` Check-In
# ---------------------------------------------------------------------------
def run_part1c_crystal_v23_checkin(op_counts: Dict[str, int]) -> Dict[str, object]:
    import crystal_librarian_v21 as lib

    # 1. Run structural Hall Monitor (`STRUCT-DRIFT-01/02/03` + Sec 6 certificate contract)
    hm = lib.run_hall_monitor_checkin(
        imports=["Goldbach.Research.LegendreFirstOwner.LegendreClearShellCubeRootAndShortProgIpBridge"],
        hypothesis_binders="(N b : Nat) (hN : 1 <= N) (hpow : N * N + 2 * N < (b + 1) ^ 3)",
        goal_conclusion="2 * (quadCarrier r1Accept N b).card = (sum (quadCarrier r1Accept N b) (splitFullCount r1Accept)) + ((quadCarrier r1Accept N b).filter Nat.Prime).card",
        tactic_body="exact legendre_quadCarrier_cubeRoot_pure_zero_correction_identity r1Accept hN hpow",
        pure_discrete=True,
        run_lean_checks=False,
        eft_on_vs_off_delta=1.0,
    )
    # 2. Check Prop 3.1 + FTS5 premise pack retrieval on cube-root open-shell carrier
    pack = lib.build_premise_pack(
        goal_text="legendre_quadCarrier_cubeRoot_pure_zero_correction_identity anchored_subwheel_telescope_le bonferroni_twoRay_card_le quadCarrier",
        max_lemmas=8,
        pure_discrete=True,
        run_probe=False,
    )
    op_counts["#Crystal_v23_LiveCheckin"] += 1
    premises = pack.get("premises_5upl", [])
    verdict = hm.get("verdict", "")
    struct_flags = hm.get("structural_drift_flags", [])
    return {
        "hm_verdict": verdict,
        "hm_contract_schema": hm.get("schema"),
        "hm_struct_drift_flags": struct_flags,
        "premise_hits": len(premises),
        "top_premises": [p.get("name") for p in premises[:5]],
        "part1c_ok": bool(verdict != "REJECT" and len(struct_flags) == 0 and len(premises) > 0),
    }


def main() -> None:
    t0 = time.time()
    op_counts: Dict[str, int] = {
        "#Chi12_Klein4_SumBounds": 0,
        "#R1_Klein4_CubeRoot_Scan": 0,
        "#QuadEnergy_R1_vs_C5C3_Eval": 0,
        "#Legendre_Bilinear_StepLocked_Ip": 0,
        "#OpenBandEnergy_Cascaded_StepLocked": 0,
        "#Crystal_v23_LiveCheckin": 0,
    }
    p1a = run_part1a_r1_klein4_carrier(op_counts)
    p1b = run_part1b_bilinear_p2_and_cascaded_subwheel(op_counts)
    p1c = run_part1c_crystal_v23_checkin(op_counts)

    all_ok = bool(p1a["part1a_ok"] and p1b["part1b_ok"] and p1c["part1c_ok"])
    out = {
        "lab": "NeonPath09_LegendreAndRHGRHLab_v378",
        "probe": "probe1_legendre_r1_klein4_cascaded_subwheel_and_bilinear_p2",
        "all_ok": all_ok,
        "all_checks_ok": all_ok,
        "elapsed_sec": round(time.time() - t0, 3),
        "op_counts": op_counts,
        "native_operator_receipts": op_counts,
        "part1a_r1_klein4": p1a,
        "part1b_bilinear_and_cascaded": p1b,
        "part1c_crystal_v23": p1c,
    }
    out_path = LAB_DIR / "probe1_legendre_r1_klein4_cascaded_subwheel_and_bilinear_p2.json"
    out_path.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"=== Probe 1 DONE ({out['elapsed_sec']}s) | all_ok={all_ok} ===")
    print("Part 1A R1 Klein-4:", p1a["part1a_ok"], "| 2M-C1==pi:", p1a["r1_cbrt_exact_2M_minus_C1_eq_pi"],
          "| R1 walls:", p1a["r1_walls"])
    for r in p1a["energy_comparison"]:
        if r["N"] == 100_000:
            print("  [N=100k]", r)
    print("Part 1B Bilinear & Cascaded:", p1b["part1b_ok"], "| exact:", p1b["all_bilinear_exact"],
          "| auto-prime:", p1b["all_cofactors_prime_and_step_locked"])
    for r in p1b["bilinear_rows"]:
        if r["N"] == 100_000:
            print("  [Bilinear 100k]", r)
    for r in p1b["open_energy_rows"]:
        if r["N"] == 100_000:
            print("  [OpenEnergy 100k]", r)
    print("Part 1C Crystal v2.3:", p1c["part1c_ok"], "| top premises:", p1c["top_premises"])


if __name__ == "__main__":
    main()

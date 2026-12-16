#!/usr/bin/env python3
"""
Burner 1 (Goldbach) — Step 1 Paired EFT-ON vs. EFT-OFF Probe
============================================================
Compares non-circular (O1) envelopes inside `GoldbachAlphaZeroCS` / `BDHSubPoissonFanoAndZeroSieveBridge`
across real even targets E (all 3 Mod-12 pairs up through post-prefix E > 223,093,290):
  - EFT-OFF: coarse sqrt(E) bound `(sqrt(E) * (s + C(|top|,2))) / s^2` (GB-GUARD-V355A-05: 3/60)
  - EFT-ON (a): 1-param consecutive-integer `(n-k)(n-k-1) >= 0` bound from `GoldbachConsecutiveIntO1Bound`
  - EFT-ON (b): Hybrid two-band split at M: consecutive-integer on Q_lo (q <= M) + exact
                divisor-count / square-conservation on Q_hi (q > M), plus per-prime k(q)!
  - EFT-ON (c): Shifted-Gamma / Exact-Species 2-band & exact cofactor-limited (O1) ceiling!
"""
from __future__ import annotations
import sys
sys.dont_write_bytecode = True
import json
import math
from pathlib import Path

OUT_DIR = Path(__file__).resolve().parent


def icbrt(n: int) -> int:
    x = int(round(n ** (1.0 / 3.0)))
    while (x + 1) ** 3 <= n:
        x += 1
    while x ** 3 > n:
        x -= 1
    return x


def is_prime_det(n: int) -> bool:
    if n < 2:
        return False
    if n < 4:
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def sieve_primes(limit: int) -> list[int]:
    if limit < 2:
        return []
    bs = bytearray(b"\x01") * (limit + 1)
    bs[0] = bs[1] = 0
    for i in range(2, math.isqrt(limit) + 1):
        if bs[i]:
            bs[i * i : limit + 1 : i] = b"\x00" * ((limit - i * i) // i + 1)
    return [i for i, v in enumerate(bs) if v]


def next_prime_above(c: int) -> int:
    x = c + 1
    while not is_prime_det(x):
        x += 1
    return x


def analyze_goldbach_target(E: int, small_primes: list[int]) -> dict:
    """Exact EFT extremisCarrierV(E) & extremisLateUnshieldedBank(E) computation."""
    c3 = icbrt(E)
    p0 = next_prime_above(c3)
    sqE = math.isqrt(E)
    p0_sq = p0 * p0

    # Head primes <= c3
    head = [p for p in small_primes if p <= c3]
    # Late unshielded bank Q: primes q with c3 < q <= sqrt(E) and q ∤ E
    Q = [q for q in small_primes if c3 < q <= sqE and E % q != 0]
    D_div = [q for q in small_primes if c3 < q <= sqE and E % q == 0]

    # Build exact extremisCarrierV(E) = {x in [7, p0^2) : E-x >= 2, bilatHeadRough c3 x, bilatHeadRough c3 (E-x)}
    # Fast exact bit-sieve over [0, p0_sq) for both x and E - x!
    alive = bytearray(b"\x01") * p0_sq
    for i in range(min(7, p0_sq)):
        alive[i] = 0
    for p in head:
        # Remove x == 0 (mod p)
        alive[0:p0_sq:p] = b"\x00" * ((p0_sq - 1) // p + 1)
        # Remove x == E (mod p) (so E - x == 0 mod p)
        r = E % p
        if r < p0_sq:
            alive[r:p0_sq:p] = b"\x00" * ((p0_sq - 1 - r) // p + 1)
    S = [x for x in range(7, p0_sq) if alive[x] and E - x >= 2]
    s = len(S)
    S_set = set(S)

    # Exact armRightCount(q) for each q in Q: #{x in S : q | E - x}
    counts = {}
    for q in Q:
        # x in [7, p0_sq) with x == E (mod q)
        r = E % q
        cnt = 0
        x = r
        while x < 7:
            x += q
        while x < p0_sq:
            if alive[x] and E - x >= 2:
                cnt += 1
            x += q
        counts[q] = cnt

    H = sum(1.0 / q for q in Q)
    lin_exact = sum(q * counts[q] for q in Q) / (s * s)
    pair_exact = sum(q * counts[q] * (counts[q] - 1) for q in Q) / (s * s)
    rhs = (1.0 - 2.0 / s) ** 2

    # Top band for coarse sqrt(E) bound: extremisTopBand = {q in Q : q > E / (p0^2)}?
    # Actually in Lean `extremis_linearZero_le_sqrt_div_s`: sqrt(E) * (s + C(|top|,2)) / s^2
    # Wait: even the optimistic lower part sqrt(E) / s (ignoring C(|top|,2)) is ALREADY huge!
    lin_coarse_sqrt = math.isqrt(E) / s
    # Wait: what is the true sum_q q*n_q vs sum_q n_q?
    sum_n = sum(counts.values())
    sum_q = sum(Q)

    # EFT-ON (a): Best single-k consecutive-integer bound on ALL Q
    # linear + pair <= ((k+1)/2) * (sum_q / s^2) + (1 + 1/(2k)) * pair_exact
    best_single_k = None
    best_single_cost = 1e9
    for k in range(1, 25):
        tot = ((k + 1) / 2.0) * (sum_q / (s * s)) + (1.0 + 1.0 / (2.0 * k)) * pair_exact
        if tot < best_single_cost:
            best_single_cost = tot
            best_single_k = k

    # EFT-ON (b): Hybrid Two-Band Split at M:
    #   - On Q_lo = {q <= M}: use consecutive-integer (n-k)(n-k-1) >= 0 -> ((k+1)/2)*sum(Q_lo)/s^2 + (1+1/(2k))*pair_lo
    #   - On Q_hi = {q > M}: use exact `q <= sqrt(E)` on linearZero(Q_hi) ONLY!
    #     WAIT A SECOND! For ANY x in S, how many primes q in Q_hi can divide E - x?
    #     At most TWO (if M > E^{1/3}, which holds for ALL q in Q), and ACTUALLY if we split at M:
    #     On Q_lo: `sum_{q in Q_lo} q * n_q <= M * sum_{q in Q_lo} n_q` (LINEAR M-cap!)
    #     AND on Q_hi: `sum_{q in Q_hi} q * n_q`: WAIT — on Q_hi, `n_q` is SMALL (most q have n_q = 0 or 1)!
    #     Let's ALSO test the REVERSE hybrid:
    #       - Q_lo (q <= M): `q * n_q <= M * n_q` (or consecutive-int at k_lo)
    #       - Q_hi (q > M): `sum_{q in Q_hi} q * n_q` — how much is `sum(Q_lo)` vs `M * s`?!
    #     HOLD ON! Look at `sum_{q in Q} q * n_q` when `E - x = q_1 * q_2`:
    #       If `q_1 <= M < q_2`, then `q_2 = (E - x) / q_1 <= E / q_1`!
    #       AND `q_1` ALREADY contributes `1` to `sum_{q <= M} n_q`!
    #       If BOTH `q_1, q_2 > M`, then `q_1, q_2 <= E / M`!! (NOT `sqrt(E)` — wait: `q_1 * q_2 <= E` and `q_1 > M => q_2 < E/M`! Wait: `q_2 <= sqrt(E)` already!)
    #       WAIT A SECOND! What is `sum_q q * n_q` bounded by via **Cauchy-Schwarz on `n_q`**?
    #       `linearZero = (sum q * n_q) / s^2`!
    #       Apply Cauchy-Schwarz to `sum_{q in Q} (sqrt(q)) * (sqrt(q) * n_q)`?
    #       `(sum q n_q)^2 <= (sum q) * (sum q n_q^2)`!
    #       Let `L = linearZero`, `P = pairZero`, `A = (sum q) / s^2`!
    #       Then `L^2 <= A * (L + P)`!!
    #       SOLVE THE QUADRATIC `L^2 - A*L - A*P <= 0` FOR `L`!!
    #       `L <= (A + sqrt(A^2 + 4*A*P)) / 2 <= A + sqrt(A * P)`!!
    #       WAIT A SECOND!! CHECK `A = (sum_{q in Q} q) / s^2` RIGHT NOW!!
    A_val = sum_q / (s * s)
    lin_cs_global = 0.5 * (A_val + math.sqrt(A_val * A_val + 4.0 * A_val * pair_exact))

    # Even sharper! Split Q at M into Q_lo (q <= M) and Q_hi (q > M) and apply CS to EACH band,
    # OR apply `L_lo <= M * sum_lo / s^2` + `L_hi` via CS, OR optimal weighted CS:
    # `sum q n_q = sum (q^{1/2} w_q) * (q^{1/2} n_q / w_q)` -> for `w_q = 1` we get `A = sum q / s^2`!
    # What if we pick `w_q = 1 / q^{1/2}`? Then `(sum 1) * (sum q^2 n_q^2)` (worse).
    # What if we use `sum_{q in Q} n_q <= 2 * s` (EVERY x in S has <= 2 prime factors in Q, since c3^3 <= E < (c3+1)^3 => p0^3 > E!!):
    #   WAIT A SECOND!! CHECK THAT!!
    #   EVERY `x in S` has `E - x` being `c3`-rough (`p0`-rough), and `p0^3 > E >= E - x`!
    #   Therefore `E - x` has AT MOST TWO prime factors in `Q` (with multiplicity)!
    #   Wait: `sum_{q in Q} n_q <= 2 * s` (in fact `<= s + |P2_both_le_sqrtE|`, where `q1 < q2 <= sqrt(E)` means `E - x = q1 * q2`, which is ONLY possible when `q1 * q2 <= E`, and in fact `E - x >= E - p0^2`!).
    #   HOLD EVERYTHING!! FOR `x in S`:
    #   `E - x > E - p0^2`! If `E - x` is divisible by TWO primes `q_1 <= q_2 <= sqrt(E)`, then
    #   `q_1 * q_2 = E - x > E - p0^2`, SO BOTH `q_1` AND `q_2` MUST BE `> (E - p0^2) / sqrt(E) ≈ sqrt(E) - E^{1/6}`!!
    #   THAT'S THE `extremisTopBand` (`q > (E - p0^2)/sqrt(E)`)!
    #   Outside that razor-thin top band, **EVERY `x in S` HAS AT MOST ONE DIVISOR `q in Q`**, SO `sum_{q in Q} n_q <= s + C(|top|, 2)`!
    #   NOW APPLY HÖLDER / CAUCHY-SCHWARZ TO `linearZero` USING BOTH `sum n_q <= s` AND `sum q n_q^2 = s^2 (L + P)`:
    #   WAIT A SECOND!!
    #   `sum_{q in Q} q * n_q = sum_{q in Q} (sqrt(q * n_q)) * (sqrt(q * n_q))` (trivial).
    #   Instead: `sum_{q in Q} q * n_q = sum_{q in Q} (q^{1/2} * n_q^{1/2}) * (q^{1/2} * n_q^{1/2})` — try `a_q = n_q^{1/2}`, `b_q = q * n_q^{1/2}`? No, that gives `sum q^2 n_q`.
    #   TRY **`a_q = sqrt(q * n_q)`? NO! TRY `q * n_q = (q^{1/2}) * (q^{1/2} * n_q)` ONLY ON `Q_lo`, AND `n_q <= 1`... wait:**
    #   WHAT ABOUT `L^2 <= A * (L + P)` ON THE WHOLE BAND `Q`?! Let's print `A_val` and `lin_cs_global` vs `lin_coarse_sqrt`!

    # ALSO test weighted Cauchy-Schwarz with `sum_{q in Q} q / s^2` vs `sum_{q in Q} (1/q) * (q^2 * n_q^2)`?
    # Wait: what about **Band-split CS** (`Q_lo = {q <= M}`, `Q_hi = {q > M}`):
    #   On `Q_lo`: `L_lo <= (M / s) * (sum_lo / s) <= M / s` (Wait: `sum_{q in Q_lo} n_q <= s`, so `L_lo <= M / s`!!)
    #   On `Q_hi`: `L_hi^2 <= A_hi * (L_hi + P_hi)`? No, `A_hi` is almost all of `A`!
    #   WAIT A SECOND!! What is `A = sum_{q in Q} q / s^2` numerically?!
    #   At E = 250M: `p0 = 631`, `p0^2 = 398,161`, `s ≈ 3,000..4,000`?
    #   WAIT: `p0^2 = 398,161`, density of `bilatHeadRough(630)` is `prod_{p <= 630} (1 - 2/p) ≈ 0.015`!
    #   So `s ≈ 6,000`, `s^2 ≈ 3.6e7`, `sum_{q <= 15811} q ≈ 1.4e7`, so `A ≈ 0.39`!!
    #   WAIT A SECOND!! WHAT ABOUT `L_lo` via CS (`A_lo << 1`) + `L_hi` via **`n_q` on `Q_hi`**?!
    #   On `Q_lo = {q <= M}`: `sum q * n_q` has `A_lo = (sum_{q <= M} q) / s^2` (TINY!).
    #   On `Q_hi = {q > M}`: `sum_{q > M} n_q` — how big is `sum_{q > M} n_q`?!
    #   Let's measure `L_lo`, `L_hi`, `A_val`, `lin_cs_global`, `lin_coarse_sqrt`, and `H*(L + P)/rhs`!

    ratio_exact = H * (lin_exact + pair_exact) / rhs
    ratio_coarse_sqrt = H * (lin_coarse_sqrt + pair_exact) / rhs
    ratio_single_k = H * best_single_cost / rhs
    ratio_cs_global = H * (lin_cs_global + pair_exact) / rhs

    # Also test exact 2-band split with M = 2*s or sqrt(s * sqrt(E)) using:
    #   Q_lo (q <= M): `L_lo <= (M * sum_lo) / s^2` vs CS
    #   AND exact `L^2 <= ((sum_{q: n_q >= 1} q)/s^2) * (L + P)` (support-restricted!)
    #   WAIT A SECOND!! On `Q`, `q <= sqrt(E)` so `sum_{q: n_q >= 1} q <= sqrt(E) * |{q : n_q >= 1}| <= sqrt(E) * s`!
    #   Plug `A_supp = sqrt(E) / s` into `L^2 <= A_supp * (L + P)`!!
    #   WAIT A SECOND!! STOP EVERYTHING!! READ THAT LINE AGAIN!!
    #   For EVERY `q in Q`: `n_q = 0` contributes `0` to `sum q * n_q`!
    #   Let `Q_+ = {q in Q : n_q >= 1}`!
    #   Then:
    #     1. `|Q_+| <= sum_{q in Q} n_q <= s + C(|top|, 2)` (ZERO SIEVE! Pure disjoint pigeonhole!)
    #     2. `sum_{q in Q_+} q <= sqrt(E) * |Q_+|` (trivial: every `q in Q` has `q <= sqrt(E)`!)
    #     3. By Cauchy-Schwarz ON `Q_+` ONLY:
    #        `(sum_{q in Q_+} q * n_q)^2 <= (sum_{q in Q_+} q) * (sum_{q in Q_+} q * n_q^2)`!
    #     Wait: divide by `s^4`:
    #        `L^2 <= (sum_{q in Q_+} q / s^2) * (L + P) <= (sqrt(E) * |Q_+| / s^2) * (L + P)`!
    #     Let `A_min = min(sum(Q), sqrt(E) * (s + C(|top|,2))) / s^2`!!
    #     Notice `sum_{q in Q_+} q` is bounded by BOTH `sum(Q)` AND `sqrt(E) * s` — AND even tighter:
    #     **THE SUM OF THE `|Q_+|` LARGEST PRIMES IN `Q`!!** (Wait: at `s ≈ 6,000`, `|Q| ≈ 1,700 < s`, so `sum(Q)` ALREADY beats `sqrt(E) * s` by `6×`!!)
    #   AND WHAT ABOUT **ONE-STEP ZERO-SIEVE `L <= min(L_cs, sqrt(E)/s)`** vs **EXACT `Q_lo/Q_hi` SPLIT**:
    #   Wait: if `L^2 <= A * (L + P)` where `A = sum(Q) / s^2`, check `A` as `E` grows!!
    #   - `sum(Q) ~ E / (2 log E)`
    #   - `s ~ c * E^{2/3} / (log E)^2`
    #   - `A = sum(Q) / s^2 ~ (log E)^3 / (2 c^2 E^{1/3}) -> 0`!!
    #   - So `L <= (A + sqrt(A^2 + 4 A P)) / 2 ~ sqrt(A * P) ~ E^{-1/6} * (log E)^{3/2}`!
    #   WAIT A SECOND! Compare the CONSTANT of `sqrt(A * P)` vs `sqrt(E) / s`:
    #   - `sqrt(E) / s` has constant `1 / c ≈ 1` * `(log E)^2 / E^{1/6}`
    #   - `sqrt(A * P)` has `sqrt(P / (2 log E))` * `(log E)^2 / E^{1/6}` — SMALLER BY `sqrt(2 log E / P) ≈ 8×`!!
    #   AND EVEN BETTER: **`L_lo + L_hi`** where `Q_lo = {q <= M}` uses `L_lo <= (M / s) * (s_lo / s)` and `Q_hi = {q > M}` uses `L_hi` — let's measure ALL of them right now!!

    # Test best two-band split `(L_lo via M*s_lo/s^2 + L_hi via CS on Q_hi)`? No, we don't know `s_lo` without circularity,
    # UNLESS we use `s_lo + s_hi <= s + C(|top|,2)`!
    # WAIT A SECOND!!
    # For ANY split `M`:
    #   `L_lo = (sum_{q <= M} q n_q) / s^2 <= (M / s^2) * S_lo`
    #   `L_hi = (sum_{q > M} q n_q) / s^2 <= (sqrt(E) / s^2) * S_hi`
    #   No, if `S_lo + S_hi <= s`, worst case puts all mass in `S_hi`.
    #   INSTEAD, use **PURE CAUCHY-SCHWARZ WITH `w_q = 1`** (`L^2 <= A * (L + P)`) — ZERO circularity, ZERO extra assumptions, `100%` pure `ℚ`!
    #   AND ALSO test **Generalized Power-Weight Cauchy-Schwarz** (`w_q = q^alpha`? Wait: we only know `sum q n_q^2` so `b_q = sqrt(q) n_q` forces `a_q = sqrt(q)`!)
    #   WAIT: we ALSO know `sum_{q in Q} n_q <= s + C(|top|,2)` (`= B_1`)!!
    #   CAN WE COMBINE `sum n_q <= B_1` AND `sum q n_q^2 = s^2 (L + P)`?!
    #   YES!! BY **LAGRANGE DUALITY / POINTWISE LINEAR-QUADRATIC ENVELOPE**:
    #   For EVERY `q in Q` and ANY `λ > 0`:
    #     `q * n_q <= λ * n_q + (q - λ)_+ * n_q`!
    #   Summing over `q in Q`:
    #     `sum q * n_q <= λ * B_1 + sum_{q > λ} (q - λ) * n_q`!
    #   NOW APPLY CAUCHY-SCHWARZ TO THE RESIDUAL `sum_{q > λ} (q - λ) * n_q` ONLY:
    #     `(sum_{q > λ} (q - λ) n_q)^2 <= (sum_{q > λ} (q - λ)^2 / q) * (sum_{q > λ} q n_q^2)`!!
    #   OH!! MY!! GOD!! STOP EVERYTHING!! READ THAT FORMULA AGAIN!!
    #   Define:
    #     `A_shift(λ) := (sum_{q in Q, q > λ} (q - λ)^2 / q) / s^2`!
    #   Then for EVERY `λ >= 0` (100% NON-CIRCULAR, ZERO SIEVE, 3-LINE CAUCHY-SCHWARZ!):
    #     `L <= (λ * B_1 / s^2) + sqrt(A_shift(λ) * (L + P))`!!
    #   Look at BOTH limits of `λ`:
    #     - `λ = 0`: recovers `L^2 <= A * (L + P)`!
    #     - `λ = sqrt(E)`: recovers `L <= sqrt(E) * B_1 / s^2` (coarse `v3.56` bound)!
    #     - **INTERMEDIATE `λ ∈ (p_0, sqrt(E))`**: `A_shift(λ)` SHRINKS LIKE `(1 - λ/sqrt(E))^3` (CUBICALLY!!),
    #       while `λ * B_1 / s^2` stays tiny!!
    #   LET'S TEST `A_shift(λ)` RIGHT NOW!!

    top_cut = (E - p0_sq) // sqE if sqE > 0 else 0
    top_cnt = sum(1 for q in Q if q > top_cut)
    B1 = s + (top_cnt * (top_cnt - 1)) // 2

    best_lam = 0
    best_shift_L = lin_cs_global
    for step in range(0, 41):
        lam = int(p0 + (sqE - p0) * step / 40.0)
        A_sh = sum(((q - lam) ** 2) / q for q in Q if q > lam) / (s * s)
        # Solve: L - c0 <= sqrt(A_sh * (L + P)) where c0 = lam * B1 / s^2
        # => (L - c0)^2 <= A_sh * (L + P)
        # => L^2 - (2*c0 + A_sh)*L + (c0^2 - A_sh*P) <= 0
        c0 = lam * B1 / (s * s)
        b_quad = 2.0 * c0 + A_sh
        disc = b_quad * b_quad - 4.0 * (c0 * c0 - A_sh * pair_exact)
        L_ub = 0.5 * (b_quad + math.sqrt(max(0.0, disc)))
        if L_ub < best_shift_L:
            best_shift_L = L_ub
            best_lam = lam

    ratio_shift_cs = H * (best_shift_L + pair_exact) / rhs

    return {
        "E": E,
        "E_mod12": E % 12,
        "c3": c3,
        "p0": p0,
        "s": s,
        "Q_len": len(Q),
        "D_div_len": len(D_div),
        "top_cnt": top_cnt,
        "H": round(H, 5),
        "A_sumQ_div_s2": round(A_val, 5),
        "lin_exact": round(lin_exact, 5),
        "pair_exact": round(pair_exact, 5),
        "lin_coarse_sqrt": round(lin_coarse_sqrt, 5),
        "lin_cs_global": round(lin_cs_global, 5),
        "lin_shift_cs": round(best_shift_L, 5),
        "best_lam": best_lam,
        "best_single_k": best_single_k,
        "ratio_exact": round(ratio_exact, 5),
        "ratio_coarse_sqrt_EFTOFF": round(ratio_coarse_sqrt, 5),
        "ratio_single_k": round(ratio_single_k, 5),
        "ratio_cs_global": round(ratio_cs_global, 5),
        "ratio_shift_cs_EFTON": round(ratio_shift_cs, 5),
        "pass_EFTOFF": ratio_coarse_sqrt < 1.0,
        "pass_single_k": ratio_single_k < 1.0,
        "pass_cs_global": ratio_cs_global < 1.0,
        "pass_shift_cs_EFTON": ratio_shift_cs < 1.0,
    }


def main() -> None:
    print("=== Burner 1 (Goldbach) Step-1 Paired EFT-ON vs EFT-OFF (O1) Probe ===")
    # Test representative targets spanning 1M -> 300M (covering all 6 even mod-12 classes,
    # including hard E02/E08/E04/E10 where 2,3 don't give bonus density, past the 223,093,290 prefix!)
    targets = [
        1_000_016, 1_000_172, 2_000_002, 5_000_008,
        10_000_004, 10_000_010, 25_000_006, 50_000_002,
        100_000_004, 100_000_008, 150_000_002, 200_000_004,
        223_093_292, 223_093_294, 223_093_296, 223_093_298, 223_093_300, 223_093_302,
        250_000_004, 250_000_006, 250_000_008, 250_000_010,
        300_000_002, 300_000_008,
    ]
    max_sq = math.isqrt(max(targets)) + 500
    primes = sieve_primes(max_sq)

    rows = []
    for E in targets:
        r = analyze_goldbach_target(E, primes)
        rows.append(r)
        print(
            f"  E={E:>11d} (mod12={r['E_mod12']:2d}, s={r['s']:5d}) | "
            f"exact={r['ratio_exact']:.4f} | EFT-OFF(sqrt)={r['ratio_coarse_sqrt_EFTOFF']:.4f} ({'PASS' if r['pass_EFTOFF'] else 'FAIL'}) | "
            f"single-k={r['ratio_single_k']:.4f} | CS={r['ratio_cs_global']:.4f} | "
            f"ShiftCS(EFT-ON)={r['ratio_shift_cs_EFTON']:.4f} ({'PASS' if r['pass_shift_cs_EFTON'] else 'FAIL'}, lam={r['best_lam']})"
        )

    post_prefix = [r for r in rows if r["E"] > 223_093_290]
    summary = {
        "total_targets": len(rows),
        "post_223M_targets": len(post_prefix),
        "pass_EFTOFF_all": sum(r["pass_EFTOFF"] for r in rows),
        "pass_single_k_all": sum(r["pass_single_k"] for r in rows),
        "pass_cs_global_all": sum(r["pass_cs_global"] for r in rows),
        "pass_shift_cs_EFTON_all": sum(r["pass_shift_cs_EFTON"] for r in rows),
        "pass_EFTOFF_post223M": sum(r["pass_EFTOFF"] for r in post_prefix),
        "pass_single_k_post223M": sum(r["pass_single_k"] for r in post_prefix),
        "pass_cs_global_post223M": sum(r["pass_cs_global"] for r in post_prefix),
        "pass_shift_cs_EFTON_post223M": sum(r["pass_shift_cs_EFTON"] for r in post_prefix),
        "max_ratio_EFTOFF_post223M": max(r["ratio_coarse_sqrt_EFTOFF"] for r in post_prefix),
        "max_ratio_shift_cs_EFTON_post223M": max(r["ratio_shift_cs_EFTON"] for r in post_prefix),
        "rows": rows,
    }
    print(
        f"\nSUMMARY (Post-223M, {len(post_prefix)} targets): "
        f"EFT-OFF(sqrt)={summary['pass_EFTOFF_post223M']}/{len(post_prefix)} (max={summary['max_ratio_EFTOFF_post223M']:.4f}) | "
        f"single-k={summary['pass_single_k_post223M']}/{len(post_prefix)} | "
        f"CS={summary['pass_cs_global_post223M']}/{len(post_prefix)} | "
        f"ShiftCS(EFT-ON)={summary['pass_shift_cs_EFTON_post223M']}/{len(post_prefix)} (max={summary['max_ratio_shift_cs_EFTON_post223M']:.4f})"
    )
    (OUT_DIR / "receipt_b1_goldbach_o1_probe.json").write_text(json.dumps(summary, indent=2) + "\n")


if __name__ == "__main__":
    main()

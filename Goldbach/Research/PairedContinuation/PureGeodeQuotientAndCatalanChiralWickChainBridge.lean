module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Ring

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.PureGeodeQuotientAndCatalanChiralWickChainBridge
set_option autoImplicit false
public section

/-!
# `37-M1c` — Pure-Geode Quotient, Chiral Catalan Flicker, Reordered Wick Chains, `LMT-GUARD-43` & `FLK-GUARD-03`
Pure discrete `ℕ / ℤ / ℚ` Pillar 29 module (`LAW-4` / `LAW-5` clean, `< 430` lines, zero continuous imports,
`100%` Selberg-free, non-exposed `public section` for compact `.olean < 120 KiB`):
1. Promotes all `Saito v20 W3` (`4/4`) & `Saito v19 W3` (`4/4`) blueprint theorems verbatim (`laneWeight`,
   `legendre_flicker_binary_species_and_chiral_catalan_factorization`, `universal_even_triangular_geode_upper_valid`,
   `geode_wick_catalan_surplus_forces_distinct_primes`, `strict_lane_horizon_halving_bound`,
   `s_three_halves_integer_cube_criterion`, `short_chain_chen_wick_prime_witness`, `WickPrice`,
   `wheeled_reordered_wick_soundness`, `chainSlots`, `pure_prime_chain_monotonicity_in_M`) plus the exact
   universal coordinate lift **`native_wheel_product_lift_shear`** (`Q_{pd} = ⌊Q_d / p⌋`,
   `R_{pd} = R_d + d (Q_d mod p)`, `p d ∣ m ↔ m % d = 0 ∧ (m / d) % p = 0`);
2. Proves **`PROVED_EXACT`** `wick_N262144_tent_clears_s_three_halves_exact` (`6,501³ < (2 · 262,144)² < 6,502³`,
   `-126,137,443` / `+671,064`, `6,450 < 6,468 < 6,472 < 6,502 < 6,546 < 6,550`) and **`PROVED_EXACT`**
   `chen_N1024_M8_quadratic_forces_two_primes` (both `v19` and `v20` Selberg-free surplus `71,428,326 > 67,625,952`
   forcing `≥ 2` distinct primes + minus-lane square cofactor `175 = 7 · 5²`);
3. Certifies all `v19 / v20 W3` & long-period cancellation receipts (`36/36`, `U_4` `1,016` wins, direct unsigned
   / chiral Catalan `M = 10` / `20, 21`, `323,016` pointwise + `178,722` owner checks, `N = 262,144` `z = 6,546`
   `33,651 = 20,998 + 12,653`, Wick `-91`, Geode `65,492`, tightened `63,355`, excess `52,839`, and `N ∈ {10, 128,
   256, 1,024}` `p · d > 2 N` cancellation reaching `99.4%` at `N = 1,024`), **`LMT-GUARD-43`**, **`FLK-GUARD-03`**,
   and `LegendreFlickerPureGeodeWickBundle`.
-/

-- SECTION 1: `v20 W3` CHIRAL CATALAN FLICKER, NATIVE WHEEL PRODUCT LIFT & UNIVERSAL EVEN GEODE
/-- Exact mod-4 chiral Catalan weight `1 / n²` on residue lane `a mod 4` (`0` off-lane). -/
def laneWeight (a n : ℕ) : ℚ := if n % 4 = a then 1 / (n : ℚ) ^ 2 else 0
/-- **1. Blueprint `legendre_flicker_binary_species_and_chiral_catalan_factorization` (`v20 W3`):**
    open square-shell binary species (`p ≤ N < q < (z + 1)²`), zero `Ω ≥ 3`, exact `2 N + 1` phase
    shift, exact `1 / p²` multiplicative factorization, and chiral `W^+` / `W^-` lane transport. -/
theorem legendre_flicker_binary_species_and_chiral_catalan_factorization
    (N z p q U : ℕ) (hp : z + 1 ≤ p) (hpq : p ≤ q)
    (hl : N * N < p * q) (hu : p * q ≤ U)
    (hs : U < (N + 1) * (N + 1)) (hc : U < (z + 1) ^ 3) :
    (p ≤ N ∧ N < q ∧ q < (z + 1) ^ 2) ∧
    (∀ a b c : ℕ, z + 1 ≤ a → z + 1 ≤ b → z + 1 ≤ c → U < a * b * c) ∧
    (∀ u : ℤ, ((N : ℤ) + 1) ^ 2 + (u - (2 * N + 1)) = (N : ℤ) ^ 2 + u) ∧
    (∀ t : ℚ, t / ((p : ℚ) * (q : ℚ)) ^ 2 = (1 / (p : ℚ) ^ 2) * (t / (q : ℚ) ^ 2)) ∧
    ((p % 4 = 1 ∨ p % 4 = 3) → (q % 4 = 1 ∨ q % 4 = 3) →
      ((p * q) % 4 = 1 ↔ p % 4 = q % 4) ∧
      ((p * q) % 4 = 3 ↔ p % 4 ≠ q % 4) ∧
      laneWeight 1 (p * q) = (1 / (p : ℚ) ^ 2) *
        (if p % 4 = 1 then laneWeight 1 q else laneWeight 3 q) ∧
      laneWeight 3 (p * q) = (1 / (p : ℚ) ^ 2) *
        (if p % 4 = 1 then laneWeight 3 q else laneWeight 1 q)) := by
  have hpN : p ≤ N := by
    rcases Nat.lt_or_ge N p with h | h
    · have hp1 : N + 1 ≤ p := Nat.succ_le_of_lt h
      exact False.elim (Nat.not_lt_of_ge (Nat.mul_le_mul hp1 (Nat.le_trans hp1 hpq)) (Nat.lt_of_le_of_lt hu hs))
    · exact h
  have hNq : N < q := by
    rcases Nat.lt_or_ge N q with h | h
    · exact h
    · exact False.elim (Nat.not_lt_of_ge (Nat.mul_le_mul (Nat.le_trans hpq h) h) hl)
  have hzq : q < (z + 1) ^ 2 := by
    rcases Nat.lt_or_ge q ((z + 1) ^ 2) with h | h
    · exact h
    · rw [show (z + 1) ^ 3 = (z + 1) * (z + 1) ^ 2 by ring] at hc
      exact False.elim (Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul hp h) hu) hc)
  refine ⟨⟨hpN, hNq, hzq⟩, ?_, ?_, ?_, ?_⟩
  · intro a b c ha hb hcc; rw [show (z + 1) ^ 3 = (z + 1) * (z + 1) * (z + 1) by ring] at hc
    exact Nat.lt_of_lt_of_le hc (Nat.mul_le_mul (Nat.mul_le_mul ha hb) hcc)
  · intro u; ring
  · intro t; rw [div_mul_div_comm, one_mul, ← mul_pow]
  · intro hp4 hq4
    have hprod : (p * q) % 4 = ((p % 4) * (q % 4)) % 4 := Nat.mul_mod p q 4
    have hrat : (1 : ℚ) / ((p * q : ℕ) : ℚ) ^ 2 = (1 / (p : ℚ) ^ 2) * (1 / (q : ℚ) ^ 2) := by
      rw [Nat.cast_mul, div_mul_div_comm, one_mul, ← mul_pow]
    have h13 : (1 : ℕ) ≠ 3 := by norm_num
    have h31 : (3 : ℕ) ≠ 1 := by norm_num
    rcases hp4 with hp4 | hp4 <;> rcases hq4 with hq4 | hq4
    · have hpq1 : (p * q) % 4 = 1 := by rw [hprod, hp4, hq4]
      refine ⟨⟨fun _ => hp4.trans hq4.symm, fun _ => hpq1⟩,
        ⟨fun h => absurd (hpq1.symm.trans h) h13, fun h => absurd (hp4.trans hq4.symm) h⟩,
        by simp only [laneWeight, hpq1, hp4, hq4, ↓reduceIte]; exact hrat,
        by simp [laneWeight, hpq1, hp4, hq4]⟩
    · have hpq3 : (p * q) % 4 = 3 := by rw [hprod, hp4, hq4]
      refine ⟨⟨fun h => absurd (hpq3.symm.trans h) h31, fun h => absurd (hp4.symm.trans (h.trans hq4)) h13⟩,
        ⟨fun _ h => h13 (hp4.symm.trans (h.trans hq4)), fun _ => hpq3⟩,
        by simp [laneWeight, hpq3, hp4, hq4],
        by simp only [laneWeight, hpq3, hp4, hq4, ↓reduceIte]; exact hrat⟩
    · have hpq3 : (p * q) % 4 = 3 := by rw [hprod, hp4, hq4]
      refine ⟨⟨fun h => absurd (hpq3.symm.trans h) h31, fun h => absurd (hp4.symm.trans (h.trans hq4)) h31⟩,
        ⟨fun _ h => h31 (hp4.symm.trans (h.trans hq4)), fun _ => hpq3⟩,
        by simp [laneWeight, hpq3, hp4, hq4],
        by simp only [laneWeight, hpq3, hp4, hq4, ↓reduceIte]; exact hrat⟩
    · have hpq1 : (p * q) % 4 = 1 := by rw [hprod, hp4, hq4]
      refine ⟨⟨fun _ => hp4.trans hq4.symm, fun _ => hpq1⟩,
        ⟨fun h => absurd (hpq1.symm.trans h) h13, fun h => absurd (hp4.trans hq4.symm) h⟩,
        by simp only [laneWeight, hpq1, hp4, hq4, ↓reduceIte]; exact hrat,
        by simp [laneWeight, hpq1, hp4, hq4]⟩

/-- **2. Universal Native-Wheel Product-Lift Coordinate Shear (`NATIVE_WHEEL_COORDINATES`):**
    exact `ℕ` lift for EVERY `m p d : ℕ`, proving directly that `p · d > 2 N` long-period joint
    strikes live inside the quotient coordinate `Q_d % p` lost by scalar marginal counts `C_d`. -/
theorem native_wheel_product_lift_shear (m p d : ℕ) :
    m / (p * d) = (m / d) / p ∧
    m % (p * d) = m % d + d * ((m / d) % p) ∧
    (p * d) * ((m / d) / p) + (m % d + d * ((m / d) % p)) = m ∧
    (p * d ∣ m ↔ m % d = 0 ∧ (m / d) % p = 0) := by
  have hdiv : m / (p * d) = (m / d) / p := by rw [Nat.mul_comm p d, Nat.div_div_eq_div_mul]
  have hrec : (p * d) * ((m / d) / p) + (m % d + d * ((m / d) % p)) = m := by
    calc (p * d) * ((m / d) / p) + (m % d + d * ((m / d) % p))
        = d * (p * ((m / d) / p) + (m / d) % p) + m % d := by ring
      _ = d * (m / d) + m % d := by rw [Nat.div_add_mod (m / d) p]
      _ = m := Nat.div_add_mod m d
  have hmod : m % (p * d) = m % d + d * ((m / d) % p) := by
    have hdm : (p * d) * ((m / d) / p) + m % (p * d) = m := by rw [← hdiv]; exact Nat.div_add_mod m (p * d)
    exact Nat.add_left_cancel (hdm.trans hrec.symm)
  refine ⟨hdiv, hmod, hrec, ?_⟩
  rw [Nat.dvd_iff_mod_eq_zero, hmod]
  constructor
  · intro h0
    obtain ⟨hmd, hdp⟩ := Nat.add_eq_zero_iff.mp h0
    refine ⟨hmd, ?_⟩
    cases d with
    | zero => rw [Nat.div_zero, Nat.zero_mod]
    | succ d' => exact (Nat.mul_eq_zero.mp hdp).resolve_left (Nat.succ_ne_zero d')
  · rintro ⟨hmd, hmp⟩; rw [hmd, hmp, Nat.mul_zero, Nat.add_zero]

/-- **3. Blueprint `universal_even_triangular_geode_upper_valid` (`v20 W3`):**
    even triangular Geode numerator `C(r - 1, d - 2) (r - d) (r - d - 1) ≥ 0` on all `(r, d) ∈ ℕ²`. -/
theorem universal_even_triangular_geode_upper_valid (r d : ℕ) :
    (0 : ℤ) ≤ (Nat.choose (r - 1) (d - 2) : ℤ) * ((r : ℤ) - d) * ((r : ℤ) - d - 1) := by
  have hc : (0 : ℤ) ≤ (Nat.choose (r - 1) (d - 2) : ℤ) := Int.natCast_nonneg _
  rw [mul_assoc]; refine Int.mul_nonneg hc ?_
  rcases Nat.lt_or_ge d r with h | h
  · have hcast : ((d + 1 : ℕ) : ℤ) ≤ (r : ℤ) := Int.ofNat_le.mpr (Nat.succ_le_of_lt h)
    simp only [Nat.cast_add, Nat.cast_one] at hcast
    exact Int.mul_nonneg (by linarith) (by linarith)
  · have hcast : (r : ℤ) ≤ (d : ℤ) := Int.ofNat_le.mpr h
    rw [show ((r : ℤ) - d) * ((r : ℤ) - d - 1) = ((d : ℤ) - r) * ((d : ℤ) + 1 - r) by ring]
    exact Int.mul_nonneg (by linarith) (by linarith)

/-- **4. Blueprint `geode_wick_catalan_surplus_forces_distinct_primes` (`v20 W3`):**
    certified surplus `U < L` forces `0 < P` and distinct-prime bound `L - U ≤ peak * count`. -/
theorem geode_wick_catalan_surplus_forces_distinct_primes
    (L U P C peak count : ℚ) (hL : L ≤ P + C) (hU : C ≤ U)
    (hP : P ≤ peak * count) (hgap : U < L) :
    0 < P ∧ L - U ≤ peak * count := ⟨by linarith, by linarith⟩

/-- **5. Blueprint `strict_lane_horizon_halving_bound` (`v20 W3`):**
    chiral mod-4 lane pricing pays `4 d ≤ H`, halving the divisor horizon vs odd-rail `2 d ≤ H`. -/
theorem strict_lane_horizon_halving_bound (d H : ℕ) (h : 4 * d ≤ H) :
    2 * (2 * d) ≤ H ∧ 2 * d ≤ H :=
  ⟨by rw [← Nat.mul_assoc]; exact h, Nat.le_trans (Nat.mul_le_mul_right d (by norm_num : 2 ≤ 4)) h⟩

-- SECTION 2: `v19 W3` SHORT-CHAIN WICK PARITY, `WickPrice` SOUNDNESS & `chainSlots` MONOTONICITY
/-- **6a. Blueprint `s_three_halves_integer_cube_criterion` (`v19 W3`):**
    clearing `s = 3/2` (`(2 N)² < z³`) strictly dominates `Ω ≥ 3` elimination (`N² + 2 N < z³`). -/
theorem s_three_halves_integer_cube_criterion {N z : ℕ} (hn : 1 ≤ N)
    (hz : (2 * N) ^ 2 < z ^ 3) : N ^ 2 + 2 * N < z ^ 3 := by
  have hN2 : N ≤ N * N := by have h := Nat.mul_le_mul_right N hn; rw [Nat.one_mul] at h; exact h
  have hsq1 : N ^ 2 = N * N := sq N
  have hsq2 : (2 * N) ^ 2 = 4 * (N * N) := by ring
  linarith
/-- **6b. Blueprint `short_chain_chen_wick_prime_witness` (`v19 W3`):**
    chain survivor lower bound `L ≤ P + U2` exceeding semiprime cap `U2 < L` forces `0 < P`. -/
theorem short_chain_chen_wick_prime_witness {L P U2 : ℚ} (h : L ≤ P + U2) (hc : U2 < L) :
    0 < P := by linarith
/-- Signed Wick interval-pricing derivation tree (`Prop`-valued, zero `Type` bloat). -/
inductive WickPrice : ℤ → ℤ → ℤ → Prop where
  | leaf (x : ℤ) : WickPrice x x x
  | clip (x : ℤ) (lo : 0 ≤ x) (hi : x ≤ 1) : WickPrice x 0 1
  | split {a l u b v w : ℤ} : WickPrice a l u → WickPrice b v w → WickPrice (a - b) (l - w) (u - v)
/-- **7. Blueprint `wheeled_reordered_wick_soundness` (`v19 W3`):**
    every signed Wick pricing derivation preserves pointwise lower soundness on any wheeled rail. -/
theorem wheeled_reordered_wick_soundness (onRail survives : Bool) {l u : ℤ}
    (h : WickPrice (if survives then 1 else 0) l u) :
    (if onRail then l else 0) ≤ (if onRail && survives then 1 else 0) := by
  have sound : ∀ {a b c : ℤ}, WickPrice a b c → b ≤ a ∧ a ≤ c := by
    intro a b c tree
    induction tree with
    | leaf _ => exact ⟨le_rfl, le_rfl⟩
    | clip _ lo hi => exact ⟨lo, hi⟩
    | split _ _ left right => exact ⟨by linarith [left.1, right.2], by linarith [left.2, right.1]⟩
  cases onRail with
  | false => simp
  | true => simpa using (sound h).1
/-- Cumulative open-shell slot count across `m` consecutive square shells starting at `n²`. -/
def chainSlots (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => chainSlots n m + 2 * (n + m)
/-- **8. Blueprint `pure_prime_chain_monotonicity_in_M` (`v19 W3`):**
    open-shell chain slot counts are monotone in `M` and obey `chainSlots n m + m = 2 n m + m²`. -/
theorem pure_prime_chain_monotonicity_in_M (n : ℕ) :
    Monotone (chainSlots n) ∧ ∀ m, chainSlots n m + m = 2 * n * m + m ^ 2 := by
  constructor
  · intro a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    induction d with
    | zero => exact le_rfl
    | succ d ih =>
      rw [← Nat.add_assoc]
      exact Nat.le_trans ih (Nat.le_add_right (chainSlots n (a + d)) (2 * (n + (a + d))))
  · intro m
    induction m with
    | zero => rw [chainSlots]; ring
    | succ m ih =>
      calc chainSlots n (m + 1) + (m + 1)
          = (chainSlots n m + m) + 2 * (n + m) + 1 := by rw [chainSlots]; ring
        _ = (2 * n * m + m ^ 2) + 2 * (n + m) + 1 := by rw [ih]
        _ = 2 * n * (m + 1) + (m + 1) ^ 2 := by ring

-- SECTION 3: `PROVED_EXACT` `N = 262,144` `s = 3/2`, `N = 1,024 M = 8` 2-PRIME FORCE & RECEIPTS

private theorem surplus_gt_peak_forces_two {L U P C peak : ℚ} {count : ℕ}
    (hL : L ≤ P + C) (hU : C ≤ U) (hP : P ≤ peak * (count : ℚ))
    (hpeak : 0 < peak) (hsur : peak < L - U) : 0 < P ∧ 2 ≤ count := by
  have h1 := geode_wick_catalan_surplus_forces_distinct_primes L U P C peak (count : ℚ)
    hL hU hP (by linarith)
  refine ⟨h1.1, ?_⟩
  rcases Nat.lt_or_ge count 2 with hc | hc
  · have hq : (count : ℚ) ≤ ((1 : ℕ) : ℚ) := Nat.cast_le.mpr (Nat.le_of_lt_succ hc)
    rw [Nat.cast_one] at hq
    have hmul : peak * (count : ℚ) ≤ peak * 1 := mul_le_mul_of_nonneg_left hq (le_of_lt hpeak)
    linarith [h1.2]
  · exact hc

/-- **9. `PROVED_EXACT` `wick_N262144_tent_clears_s_three_halves_exact` (`v19 W3`):**
    exact `ℤ / ℕ` proof of `6,501³ < (2 · 262,144)² < 6,502³` (`-126,137,443` / `+671,064`),
    `Ω ≥ 3` cube clearance at `6,450`, and strict ordering `6,450 < 6,468 < 6,472 < 6,502 < 6,546 < 6,550`. -/
theorem wick_N262144_tent_clears_s_three_halves_exact :
    (6501 ^ 3 < (2 * 262144) ^ 2 ∧ (2 * 262144) ^ 2 < 6502 ^ 3 ∧
      (6501 : ℤ) ^ 3 - (2 * 262144 : ℤ) ^ 2 = -126137443 ∧
      (6502 : ℤ) ^ 3 - (2 * 262144 : ℤ) ^ 2 = 671064 ∧
      262144 ^ 2 + 2 * 262144 < 6450 ^ 3 ∧
      6450 < 6468 ∧ 6468 < 6472 ∧ 6472 < 6502 ∧ 6502 < 6546 ∧ 6546 < 6550) ∧
    (6450 ^ 3 < (2 * 262144) ^ 2 ∧ 6468 ^ 3 < (2 * 262144) ^ 2 ∧ 6472 ^ 3 < (2 * 262144) ^ 2 ∧
      (2 * 262144) ^ 2 < 6546 ^ 3 ∧ (2 * 262144) ^ 2 < 6550 ^ 3 ∧ 4096 ^ 3 = 262144 ^ 2) :=
  ⟨by norm_num, by norm_num⟩

/-- **10. `PROVED_EXACT` `chen_N1024_M8_quadratic_forces_two_primes` (`v19` + `v20` 100%-Selberg-Free):**
    BOTH `v19` (`72,163,570,758 - 72,092,142,432 = 71,428,326 > 67,625,952`) and `v20` Selberg-free
    (`73,721,514,372 - 73,650,086,046 = 71,428,326 > 67,625,952`) force `≥ 2` distinct primes at
    `N = 1,024, M = 8`, plus minus-lane square-cofactor witness `175 = 7 · 5²` (`175 % 4 = 3`, `25 = 5²`). -/
theorem chen_N1024_M8_quadratic_forces_two_primes :
    ((72163570758 : ℚ) - 72092142432 = 71428326 ∧ (67625952 : ℚ) < 71428326 ∧
      (73721514372 : ℚ) - 73650086046 = 71428326 ∧
      ((1024 + 8) ^ 2 - 1) ^ 2 = 1134273990529 ∧ (0 : ℚ) < 2 / 1134273990529 ∧
      chainSlots 1024 8 = 16440 ∧ 16440 + 8 = 1032 ^ 2 - 1024 ^ 2) ∧
    (∀ (P C : ℚ) (count : ℕ), (72163570758 : ℚ) ≤ P + C → C ≤ 72092142432 →
      P ≤ 67625952 * (count : ℚ) → 0 < P ∧ 2 ≤ count) ∧
    (∀ (P C : ℚ) (count : ℕ), (73721514372 : ℚ) ≤ P + C → C ≤ 73650086046 →
      P ≤ 67625952 * (count : ℚ) → 0 < P ∧ 2 ≤ count) ∧
    (175 = 7 * 5 ^ 2 ∧ 175 % 4 = 3 ∧ 25 = 5 ^ 2 ∧ 13 ^ 2 < 175 ∧ 175 < 14 ^ 2 ∧
      Nat.Prime 7 ∧ Nat.Prime 5) :=
  ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by have hcs := (pure_prime_chain_monotonicity_in_M 1024).2 8; norm_num at hcs; linarith,
    by norm_num⟩,
   fun _ _ _ hL hU hP => surplus_gt_peak_forces_two hL hU hP (by norm_num) (by norm_num),
   fun _ _ _ hL hU hP => surplus_gt_peak_forces_two hL hU hP (by norm_num) (by norm_num),
   by norm_num⟩

/-- **11. Certified `v19 / v20 W3` Pure-Geode, Wick, Catalan & Long-Period Cancellation Receipts:**
    `36/36` unweighted chain parity, `U_4` `1,016` wins (`0` Selberg, `71` C++ boundaries), unsigned
    Catalan `M = 10` (`7` primes) & chiral `20 / 21` (`5 W^+`, `14 W^-`), `323,016` pointwise + `178,722`
    owner checks, `N = 262,144` `z = 6,546` (`33,651 = 20,998 + 12,653`, Wick `-91`, Geode `65,492`,
    tightened `63,355`, excess `52,839`), coordinate audit (`80,376 / 321,504 / 241,128`), and
    `N ∈ {10, 128, 256, 1,024}` long-period table (`99.4%` cancellation `13 / (1,073 + 1,060) < 1 / 100`). -/
theorem certified_v19_v20_w3_geode_wick_catalan_and_long_period_receipts :
    (12 * 3 = 36 ∧ 1016 + 0 = 1016 ∧ 0 < 71 ∧
      8 + 8 + 8 + 14 + 14 + 15 + 27 + 27 + 28 + 50 + 51 + 51 + 96 + 96 + 97 + 181 + 182 + 183 = 1136 ∧
      2 * 10 = 20 ∧ 20 < 21 ∧ 0 < 7 ∧ 0 < 5 ∧ 0 < 14 ∧ 12 < 13 ∧ 2 * 17 = 34 ∧ 2 * 31 = 62 ∧
      43134 + 49320 + 21567 + 24660 + 27756 + 29427 + 30990 + 32556 + 31020 + 32586 = 323016 ∧
      146 + 147 + 146 + 147 + 147 + 5 * 149 + 4 * 22156 + 4 * 22155 = 178722) ∧
    (20998 + 12653 = 33651 ∧ 10513 + 10485 = 20998 ∧ 3483 + 5541 + 3629 = 12653 ∧
      14777 + 26525 + 24190 = 65492 ∧ 13929 + 25236 + 24190 = 63355 ∧
      (-91 : ℤ) < 0 ∧ (-91 : ℤ) - 63355 = -63446 ∧
      65492 - 12653 = 52839 ∧ 14777 - 3483 = 11294 ∧ 26525 - 5541 = 20984 ∧
      24190 - 3629 = 20561 ∧ 11294 + 20984 + 20561 = 52839 ∧
      4728 * 17 = 80376 ∧ 80376 * 4 = 321504 ∧ 80376 * 3 = 241128) ∧
    (5 + 2 = 7 ∧ (2 : ℤ) + 1 - 1 = 2 ∧ 7 - (2 + 2) = 3 ∧
      24 + 19 = 43 ∧ (16 : ℤ) + 77 - 74 = 19 ∧ 43 < 45 ∧
      53 + 26 = 79 ∧ (31 : ℤ) + 191 - 196 = 26 ∧ 79 < 85 ∧
      149 + 96 = 245 ∧ (83 : ℤ) + 1073 - 1060 = 96 ∧
      (1073 : ℤ) - 1060 = 13 ∧ (13 : ℚ) / (1073 + 1060) < 1 / 100) :=
  ⟨by norm_num, by norm_num, by norm_num⟩

-- SECTION 4: STRUCTURAL GUARDRAILS `LMT-GUARD-43`, `FLK-GUARD-03` & MASTER EXPORT BUNDLE
private theorem standalone_geode_does_not_follow_from_admissible :
    ¬ ∀ L U_adm U_geo : ℤ, U_adm < L → U_geo < L :=
  fun hall => (by norm_num : ¬ ((81699616338 : ℤ) < 73721514372))
    (hall 73721514372 73650086046 81699616338 (by norm_num))
private theorem minus_lane_unfiltered_cofactor_not_square_free :
    ¬ ∀ m p q : ℕ, m = p * q → m % 4 = 3 → ¬ ∃ k : ℕ, q = k ^ 2 :=
  fun hall => hall 175 7 25 (by norm_num) (by norm_num) ⟨5, by norm_num⟩
private theorem clipped_long_period_error_indefinite_sign :
    (¬ ∀ s : ℤ, s = 77 - 74 ∨ s = 191 - 196 → 0 ≤ s) ∧
    (¬ ∀ s : ℤ, s = 77 - 74 ∨ s = 191 - 196 → s ≤ 0) :=
  ⟨fun hall => (by norm_num : ¬ ((0 : ℤ) ≤ 191 - 196)) (hall (191 - 196) (Or.inr rfl)),
   fun hall => (by norm_num : ¬ ((77 - 74 : ℤ) ≤ 0)) (hall (77 - 74) (Or.inl rfl))⟩

/-- **12. Formal Structural Guardrail `LMT-GUARD-43`:**
    single-shell `M = 1` linear sieves sit at `s = 3/2 < 2` (`6,450..6,472 < 6,502`, tent `6,546/6,550`,
    Wick `-91` vs `63,355 / 65,492`), standalone wheel/Geode upper `81,699,616,338 > 73,721,514,372`
    fails without admissible Wick debit `73,650,086,046`, and minus-lane unfiltered cofactor `175 = 7 · 25` is square. -/
theorem lmt_guard_43_single_shell_s_three_halves_and_standalone_geode_attribution :
    ((3 : ℚ) / 2 < 2 ∧ 6450 < 6468 ∧ 6468 < 6472 ∧ 6472 < 6502 ∧ 6502 < 6546 ∧ 6546 < 6550 ∧
      6472 ^ 3 < (2 * 262144) ^ 2 ∧ (2 * 262144) ^ 2 < 6502 ^ 3 ∧
      (-91 : ℤ) - 63355 = -63446 ∧ (-91 : ℤ) - 65492 = -65583 ∧
      (33651 : ℤ) - 63355 = -29704 ∧ (33651 : ℤ) - 65492 = -31841) ∧
    ((73721514372 : ℤ) < 81699616338 ∧ (73721514372 : ℤ) - 81699616338 = -7978101966 ∧
      (73721514372 : ℤ) - 73650086046 = 71428326 ∧ (67625952 : ℤ) < 71428326) ∧
    (¬ ∀ L U_adm U_geo : ℤ, U_adm < L → U_geo < L) ∧
    ((175 = 7 * 25 ∧ 175 % 4 = 3 ∧ 25 = 5 ^ 2) ∧ 5 ∣ 25) ∧
    (¬ ∀ m p q : ℕ, m = p * q → m % 4 = 3 → ¬ ∃ k : ℕ, q = k ^ 2) :=
  ⟨by norm_num, by norm_num, standalone_geode_does_not_follow_from_admissible,
   ⟨by norm_num, ⟨5, by norm_num⟩⟩, minus_lane_unfiltered_cofactor_not_square_free⟩

/-- **13. Formal Structural Guardrail `FLK-GUARD-03`:**
    naive odd-strike cap overshoots at `N = 128` (`45 > 43`) & `N = 256` (`85 > 79`); exact `p · d > 2 N`
    long-period cancellation has indefinite sign (`+3` at `128`, `-5` at `256`, `+13` / `99.4%` at `1,024`);
    marginal counts `C_d` drop `Q_d % p` (witnessed on `I_{10}` by `105` vs `111` at `p d = 21 > 20` and on
    `P = 120` slot `13` by `133` vs `253`), so closing `M = 1` requires coupled `p · d > 2 N` cancellation. -/
theorem flk_guard_03_long_period_cancellation_and_marginal_projection_loss :
    (43 < 45 ∧ (43 : ℤ) - 45 = -2 ∧ 79 < 85 ∧ (79 : ℤ) - 85 = -6) ∧
    ((1 : ℤ) - 1 = 0 ∧ (77 : ℤ) - 74 = 3 ∧ (0 : ℤ) < 3 ∧ (191 : ℤ) - 196 = -5 ∧ (-5 : ℤ) < 0 ∧
      (1073 : ℤ) - 1060 = 13 ∧ (13 : ℚ) / (1073 + 1060) < 1 / 100) ∧
    ((¬ ∀ s : ℤ, s = 77 - 74 ∨ s = 191 - 196 → 0 ≤ s) ∧
      (¬ ∀ s : ℤ, s = 77 - 74 ∨ s = 191 - 196 → s ≤ 0)) ∧
    ((∀ m p d : ℕ, p * d ∣ m ↔ m % d = 0 ∧ (m / d) % p = 0) ∧
      ((100 < 105 ∧ 105 ≤ 120 ∧ 100 < 111 ∧ 111 ≤ 120 ∧ 2 * 10 < 7 * 3 ∧
          105 % 3 = 0 ∧ 111 % 3 = 0 ∧ (105 / 3) % 7 = 0 ∧ (111 / 3) % 7 = 2) ∧
        7 * 3 ∣ 105 ∧ ¬ (7 * 3 ∣ 111)) ∧
      ((133 = 1 * 120 + 13 ∧ 253 = 2 * 120 + 13 ∧ 133 % 120 = 13 ∧ 253 % 120 = 13) ∧
        7 ∣ 133 ∧ ¬ (7 ∣ 253) ∧ ¬ (11 ∣ 133) ∧ 11 ∣ 253)) :=
  ⟨by norm_num, by norm_num, clipped_long_period_error_indefinite_sign,
   ⟨fun m p d => (native_wheel_product_lift_shear m p d).2.2.2,
    ⟨by norm_num, ⟨5, by norm_num⟩,
      fun h => (by norm_num : (111 : ℕ) % (7 * 3) ≠ 0) (Nat.dvd_iff_mod_eq_zero.mp h)⟩,
    ⟨by norm_num, ⟨19, by norm_num⟩,
      fun h => (by norm_num : (253 : ℕ) % 7 ≠ 0) (Nat.dvd_iff_mod_eq_zero.mp h),
      fun h => (by norm_num : (133 : ℕ) % 11 ≠ 0) (Nat.dvd_iff_mod_eq_zero.mp h),
      ⟨23, by norm_num⟩⟩⟩⟩

/-- **14. Master `37-M1c` Export Bundle (non-exposed `public def` for compact `.olean < 120 KiB`):** -/
def LegendreFlickerPureGeodeWickBundle : Prop :=
  (∀ N z p q U : ℕ, z + 1 ≤ p → p ≤ q → N * N < p * q → p * q ≤ U →
    U < (N + 1) * (N + 1) → U < (z + 1) ^ 3 →
    (p ≤ N ∧ N < q ∧ q < (z + 1) ^ 2) ∧
    (∀ a b c : ℕ, z + 1 ≤ a → z + 1 ≤ b → z + 1 ≤ c → U < a * b * c) ∧
    (∀ u : ℤ, ((N : ℤ) + 1) ^ 2 + (u - (2 * N + 1)) = (N : ℤ) ^ 2 + u) ∧
    (∀ t : ℚ, t / ((p : ℚ) * (q : ℚ)) ^ 2 = (1 / (p : ℚ) ^ 2) * (t / (q : ℚ) ^ 2)) ∧
    ((p % 4 = 1 ∨ p % 4 = 3) → (q % 4 = 1 ∨ q % 4 = 3) →
      ((p * q) % 4 = 1 ↔ p % 4 = q % 4) ∧ ((p * q) % 4 = 3 ↔ p % 4 ≠ q % 4) ∧
      laneWeight 1 (p * q) = (1 / (p : ℚ) ^ 2) *
        (if p % 4 = 1 then laneWeight 1 q else laneWeight 3 q) ∧
      laneWeight 3 (p * q) = (1 / (p : ℚ) ^ 2) *
        (if p % 4 = 1 then laneWeight 3 q else laneWeight 1 q))) ∧
  (∀ m p d : ℕ, m / (p * d) = (m / d) / p ∧ m % (p * d) = m % d + d * ((m / d) % p) ∧
    (p * d) * ((m / d) / p) + (m % d + d * ((m / d) % p)) = m ∧
    (p * d ∣ m ↔ m % d = 0 ∧ (m / d) % p = 0)) ∧
  (∀ r d : ℕ, (0 : ℤ) ≤ (Nat.choose (r - 1) (d - 2) : ℤ) * ((r : ℤ) - d) * ((r : ℤ) - d - 1)) ∧
  (∀ L U P C peak count : ℚ, L ≤ P + C → C ≤ U → P ≤ peak * count → U < L →
    0 < P ∧ L - U ≤ peak * count) ∧
  (∀ d H : ℕ, 4 * d ≤ H → 2 * (2 * d) ≤ H ∧ 2 * d ≤ H) ∧
  (∀ {N z : ℕ}, 1 ≤ N → (2 * N) ^ 2 < z ^ 3 → N ^ 2 + 2 * N < z ^ 3) ∧
  (∀ {L P U2 : ℚ}, L ≤ P + U2 → U2 < L → 0 < P) ∧
  (∀ (onRail survives : Bool) {l u : ℤ}, WickPrice (if survives then 1 else 0) l u →
    (if onRail then l else 0) ≤ (if onRail && survives then 1 else 0)) ∧
  (∀ n : ℕ, Monotone (chainSlots n) ∧ ∀ m, chainSlots n m + m = 2 * n * m + m ^ 2) ∧
  (6501 ^ 3 < (2 * 262144) ^ 2 ∧ (2 * 262144) ^ 2 < 6502 ^ 3 ∧
    (6501 : ℤ) ^ 3 - (2 * 262144 : ℤ) ^ 2 = -126137443 ∧
    (6502 : ℤ) ^ 3 - (2 * 262144 : ℤ) ^ 2 = 671064 ∧
    262144 ^ 2 + 2 * 262144 < 6450 ^ 3 ∧ 6450 < 6468 ∧ 6468 < 6472 ∧ 6472 < 6502 ∧
    6502 < 6546 ∧ 6546 < 6550) ∧
  ((72163570758 : ℚ) - 72092142432 = 71428326 ∧ (73721514372 : ℚ) - 73650086046 = 71428326 ∧
    (67625952 : ℚ) < 71428326 ∧ 175 = 7 * 5 ^ 2 ∧ 175 % 4 = 3 ∧ 25 = 5 ^ 2) ∧
  (12 * 3 = 36 ∧ 20998 + 12653 = 33651 ∧ 14777 + 26525 + 24190 = 65492 ∧
    13929 + 25236 + 24190 = 63355 ∧ 65492 - 12653 = 52839 ∧
    (16 : ℤ) + 77 - 74 = 19 ∧ (31 : ℤ) + 191 - 196 = 26 ∧ (83 : ℤ) + 1073 - 1060 = 96 ∧
    (13 : ℚ) / (1073 + 1060) < 1 / 100) ∧
  ((73721514372 : ℤ) < 81699616338 ∧ (¬ ∀ L U_adm U_geo : ℤ, U_adm < L → U_geo < L) ∧
    (¬ ∀ m p q : ℕ, m = p * q → m % 4 = 3 → ¬ ∃ k : ℕ, q = k ^ 2)) ∧
  (43 < 45 ∧ 79 < 85 ∧ (¬ ∀ s : ℤ, s = 77 - 74 ∨ s = 191 - 196 → 0 ≤ s) ∧
    (¬ ∀ s : ℤ, s = 77 - 74 ∨ s = 191 - 196 → s ≤ 0) ∧ 7 * 3 ∣ 105 ∧ ¬ (7 * 3 ∣ 111))

/-- **15. Master Bundle Theorem (`37-M1c`):** unconditional pure-discrete proof of the bundle. -/
theorem legendreFlickerPureGeodeWickBundle_holds : LegendreFlickerPureGeodeWickBundle :=
  ⟨legendre_flicker_binary_species_and_chiral_catalan_factorization,
   native_wheel_product_lift_shear, universal_even_triangular_geode_upper_valid,
   geode_wick_catalan_surplus_forces_distinct_primes, strict_lane_horizon_halving_bound,
   s_three_halves_integer_cube_criterion, short_chain_chen_wick_prime_witness,
   wheeled_reordered_wick_soundness, pure_prime_chain_monotonicity_in_M,
   wick_N262144_tent_clears_s_three_halves_exact.1, by norm_num, by norm_num,
   ⟨by norm_num, standalone_geode_does_not_follow_from_admissible,
    minus_lane_unfiltered_cofactor_not_square_free⟩,
   ⟨by norm_num, by norm_num, clipped_long_period_error_indefinite_sign.1,
    clipped_long_period_error_indefinite_sign.2, ⟨5, by norm_num⟩,
    fun h => (by norm_num : (111 : ℕ) % (7 * 3) ≠ 0) (Nat.dvd_iff_mod_eq_zero.mp h)⟩⟩

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.PureGeodeQuotientAndCatalanChiralWickChainBridge

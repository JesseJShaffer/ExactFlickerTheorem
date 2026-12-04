module

public import Goldbach.Research.PairedContinuation.HigherDegreeTwoBandPolynomialBypassBridge
public import Goldbach.Research.PairedContinuation.KFlexpCrossoversAndKlein4Mod12Bridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.SixSevenEightBandBypassAndRationalScalingBridge

@[expose] public section

open scoped BigOperators
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.OperationalWaveSumCommRingAndWalkBridge (sHat)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.HigherDegreeTwoBandPolynomialBypassBridge
  (halfSumRing two_mul_halfSumRing_add_self sHat_twoTerm_absorb_ring evalBandList monicBandList
    monicBandConst monicBandList_length_eq monicBandList_eval_eq)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.KFlexpCrossoversAndKlein4Mod12Bridge
  (kFlexp kFlexp_one_div_sq_eq_u085)

/-!
# `20-M3` — Degree-6/7/8 Multi-Band Collapse, `2 P(x) ± 1` Parity Exclusion, `L_rat(N)` Scaling & `S1` Odd-Species Identity

Pure discrete `ℕ / ℤ / ℚ` + `[CommRing R]` constructive bridge (`LAW-4` & `LAW-5` clean):
1. Exact `[CommRing R]` and `sHat` multi-band polynomial collapse for degree-6 (`B_5 + B_3 + B_1`, Run 22),
   degree-7 (`B_6 + B_4 + B_2`, Run 23), and degree-8 (`B_7 + B_5 + B_3 + B_1`, Run 24), plus `19-M2`
   `monicBandList` specialization and pure-`ℤ`/`ℚ` Gauss-content mod-2/mod-4 exclusion of rational roots
   for every `2 * P(x) + s` (`d ≥ 2`, `s` odd, covering `2 * P(x) ± 1`);
2. Pure-rational 3rd-order `Lrat N piN` scaling identity and positivity (`Run 24 A2/A3`), denominator
   positivity for `R1_Lrat` and `C_rat`, exact `19#` vs. `17#` vs. `13#` wheel density ratios, and
   `kFlexp` Euler-step link (`17-M2`);
3. Finite `S1` odd-species parity sum identities over `ℤ` (`F = E - O = Q - 2 * O` and `k`-factor parity
   split) plus compact `def Pillar12HigherBandAndRationalScalingBundle`.
-/

-- Private Constructive Helpers

private theorem eq_zero_iff_add_eq_sub {R : Type*} [CommRing R] (P K e : R) :
    P + e = 0 ↔ P + K = K - e :=
  ⟨fun h => by
      calc P + K = (P + e) + (K - e) := by ring
        _ = K - e := by rw [h, zero_add],
   fun h => by
      calc P + e = (P + K) - (K - e) := by ring
        _ = 0 := by rw [h, sub_self]⟩

private theorem sHat_sq_peel_ring {R : Type*} [CommRing R] (x y : R) :
    sHat y (x - y) + (2 * y - 1) * x = x ^ 2 := by
  unfold sHat; ring

-- Section 1: Degree-6, Degree-7 & Degree-8 Multi-Band Collapse (`Runs 22–24`) & `2 P(x) ± 1` Exclusion

/-- Run 22 degree-6 three-band (`B_5 + B_3 + B_1`) polynomial identity in any `[CommRing R]`. -/
theorem sextic_threeBand_ring {R : Type*} [CommRing R] (x b c d e f g : R) :
    (x + b) * (x ^ 5 + f) + (c * x + d) * x ^ 3 + e * x ^ 2 + (g - b * f) =
      x ^ 6 + b * x ^ 5 + c * x ^ 4 + d * x ^ 3 + e * x ^ 2 + f * x + g := by
  ring

/-- Run 22 degree-6 three-band root equivalence in any `[CommRing R]`. -/
theorem sextic_threeBand_eq_zero_iff {R : Type*} [CommRing R] (x b c d e f g : R) :
    x ^ 6 + b * x ^ 5 + c * x ^ 4 + d * x ^ 3 + e * x ^ 2 + f * x + g = 0 ↔
      (x + b) * (x ^ 5 + f) + (c * x + d) * x ^ 3 + e * x ^ 2 = b * f - g := by
  have h := eq_zero_iff_add_eq_sub
    (x ^ 6 + b * x ^ 5 + c * x ^ 4 + d * x ^ 3 + e * x ^ 2 + f * x) (b * f) g
  have hsum : (x + b) * (x ^ 5 + f) + (c * x + d) * x ^ 3 + e * x ^ 2 =
      (x ^ 6 + b * x ^ 5 + c * x ^ 4 + d * x ^ 3 + e * x ^ 2 + f * x) + b * f := by ring
  rw [hsum]; exact h

/-- Division-free `[CommRing R]` master `sHat` three-band (`B_5 + B_3 + B_1`) sextic identity. -/
theorem sextic_threeBand_sHat_ring {R : Type*} [CommRing R] {half : R} (hhalf : 2 * half = 1)
    (x b c d e f g y : R) :
    let B5 := halfSumRing half 5 x
    let B3 := halfSumRing half 3 x
    sHat (B5 + (1 - b) * half + f * half) (B5 + x - (1 - b) * half + f * half) +
      (c * x + d) * (2 * B3 + x) + e * (sHat y (x - y) + (2 * y - 1) * x) + (g - b * f) =
      x ^ 6 + b * x ^ 5 + c * x ^ 4 + d * x ^ 3 + e * x ^ 2 + f * x + g := by
  dsimp only
  have h1 := (sHat_twoTerm_absorb_ring hhalf (two_mul_halfSumRing_add_self hhalf 5 x) b f).1
  have h2 := two_mul_halfSumRing_add_self hhalf 3 x
  rw [h1, h2, sHat_sq_peel_ring x y]
  exact sextic_threeBand_ring x b c d e f g

/-- Run 23 degree-7 three-band (`B_6 + B_4 + B_2`) polynomial identity in any `[CommRing R]`. -/
theorem septic_threeBand_ring {R : Type*} [CommRing R] (x b c d e f g h : R) :
    (x + b) * (x ^ 6 + g) + (c * x + d) * x ^ 4 + (e * x + f) * x ^ 2 + (h - b * g) =
      x ^ 7 + b * x ^ 6 + c * x ^ 5 + d * x ^ 4 + e * x ^ 3 + f * x ^ 2 + g * x + h := by
  ring

/-- Run 23 degree-7 three-band root equivalence in any `[CommRing R]`. -/
theorem septic_threeBand_eq_zero_iff {R : Type*} [CommRing R] (x b c d e f g h : R) :
    x ^ 7 + b * x ^ 6 + c * x ^ 5 + d * x ^ 4 + e * x ^ 3 + f * x ^ 2 + g * x + h = 0 ↔
      (x + b) * (x ^ 6 + g) + (c * x + d) * x ^ 4 + (e * x + f) * x ^ 2 = b * g - h := by
  have heq := eq_zero_iff_add_eq_sub
    (x ^ 7 + b * x ^ 6 + c * x ^ 5 + d * x ^ 4 + e * x ^ 3 + f * x ^ 2 + g * x) (b * g) h
  have hsum : (x + b) * (x ^ 6 + g) + (c * x + d) * x ^ 4 + (e * x + f) * x ^ 2 =
      (x ^ 7 + b * x ^ 6 + c * x ^ 5 + d * x ^ 4 + e * x ^ 3 + f * x ^ 2 + g * x) + b * g := by
    ring
  rw [hsum]; exact heq

/-- Division-free `[CommRing R]` master `sHat` three-band (`B_6 + B_4 + B_2`) septic identity. -/
theorem septic_threeBand_sHat_ring {R : Type*} [CommRing R] {half : R} (hhalf : 2 * half = 1)
    (x b c d e f g h : R) :
    let B6 := halfSumRing half 6 x
    let B4 := halfSumRing half 4 x
    let B2 := halfSumRing half 2 x
    sHat (B6 + (1 - b) * half + g * half) (B6 + x - (1 - b) * half + g * half) +
      (c * x + d) * (2 * B4 + x) + (e * x + f) * (2 * B2 + x) + (h - b * g) =
      x ^ 7 + b * x ^ 6 + c * x ^ 5 + d * x ^ 4 + e * x ^ 3 + f * x ^ 2 + g * x + h := by
  dsimp only
  have h1 := (sHat_twoTerm_absorb_ring hhalf (two_mul_halfSumRing_add_self hhalf 6 x) b g).1
  have h2 := two_mul_halfSumRing_add_self hhalf 4 x
  have h3 := two_mul_halfSumRing_add_self hhalf 2 x
  rw [h1, h2, h3]
  exact septic_threeBand_ring x b c d e f g h

/-- Run 24 degree-8 four-band (`B_7 + B_5 + B_3 + B_1`) polynomial identity in any `[CommRing R]`. -/
theorem octic_fourBand_ring {R : Type*} [CommRing R] (x a b c d e f g h : R) :
    (x + a) * (x ^ 7 + g) + (b * x + c) * x ^ 5 + (d * x + e) * x ^ 3 + f * x ^ 2 + (h - a * g) =
      x ^ 8 + a * x ^ 7 + b * x ^ 6 + c * x ^ 5 + d * x ^ 4 + e * x ^ 3 + f * x ^ 2 + g * x + h := by
  ring

/-- Run 24 degree-8 four-band root equivalence in any `[CommRing R]`. -/
theorem octic_fourBand_eq_zero_iff {R : Type*} [CommRing R] (x a b c d e f g h : R) :
    x ^ 8 + a * x ^ 7 + b * x ^ 6 + c * x ^ 5 + d * x ^ 4 + e * x ^ 3 + f * x ^ 2 + g * x + h = 0 ↔
      (x + a) * (x ^ 7 + g) + (b * x + c) * x ^ 5 + (d * x + e) * x ^ 3 + f * x ^ 2 = a * g - h := by
  have heq := eq_zero_iff_add_eq_sub
    (x ^ 8 + a * x ^ 7 + b * x ^ 6 + c * x ^ 5 + d * x ^ 4 + e * x ^ 3 + f * x ^ 2 + g * x) (a * g) h
  have hsum : (x + a) * (x ^ 7 + g) + (b * x + c) * x ^ 5 + (d * x + e) * x ^ 3 + f * x ^ 2 =
      (x ^ 8 + a * x ^ 7 + b * x ^ 6 + c * x ^ 5 + d * x ^ 4 + e * x ^ 3 + f * x ^ 2 + g * x) +
        a * g := by ring
  rw [hsum]; exact heq

/-- Division-free `[CommRing R]` master `sHat` four-band (`B_7 + B_5 + B_3 + B_1`) octic identity. -/
theorem octic_fourBand_sHat_ring {R : Type*} [CommRing R] {half : R} (hhalf : 2 * half = 1)
    (x a b c d e f g h y : R) :
    let B7 := halfSumRing half 7 x
    let B5 := halfSumRing half 5 x
    let B3 := halfSumRing half 3 x
    sHat (B7 + (1 - a) * half + g * half) (B7 + x - (1 - a) * half + g * half) +
      (b * x + c) * (2 * B5 + x) + (d * x + e) * (2 * B3 + x) +
      f * (sHat y (x - y) + (2 * y - 1) * x) + (h - a * g) =
      x ^ 8 + a * x ^ 7 + b * x ^ 6 + c * x ^ 5 + d * x ^ 4 + e * x ^ 3 + f * x ^ 2 + g * x + h := by
  dsimp only
  have h1 := (sHat_twoTerm_absorb_ring hhalf (two_mul_halfSumRing_add_self hhalf 7 x) a g).1
  have h2 := two_mul_halfSumRing_add_self hhalf 5 x
  have h3 := two_mul_halfSumRing_add_self hhalf 3 x
  rw [h1, h2, h3, sHat_sq_peel_ring x y]
  exact octic_fourBand_ring x a b c d e f g h

/-- Exact `19-M2` `monicBandList` band counts (`3, 3, 4`) and evaluations for degrees `6, 7, 8` over `ℚ`. -/
theorem sextic_septic_octic_monicBandList_eval (a : ℕ → ℚ) (x : ℚ) :
    ((monicBandList 6 a x).length = 3 ∧
      x ^ 6 + ∑ j ∈ Finset.range 6, a j * x ^ j = evalBandList (monicBandList 6 a x) + monicBandConst 6 a) ∧
    ((monicBandList 7 a x).length = 3 ∧
      x ^ 7 + ∑ j ∈ Finset.range 7, a j * x ^ j = evalBandList (monicBandList 7 a x) + monicBandConst 7 a) ∧
    ((monicBandList 8 a x).length = 4 ∧
      x ^ 8 + ∑ j ∈ Finset.range 8, a j * x ^ j = evalBandList (monicBandList 8 a x) + monicBandConst 8 a) :=
  ⟨⟨monicBandList_length_eq (by norm_num) a x, monicBandList_eval_eq (by norm_num) a x⟩,
   ⟨monicBandList_length_eq (by norm_num) a x, monicBandList_eval_eq (by norm_num) a x⟩,
   ⟨monicBandList_length_eq (by norm_num) a x, monicBandList_eval_eq (by norm_num) a x⟩⟩

/-- Pure-`ℤ`/`ℚ` Gauss-content mod-2/mod-4 proof: for every degree `d ≥ 2`, every integer coefficient
    sequence `c`, and every odd integer `s`, the control polynomial `2 * P(x) + s` has zero rational roots. -/
theorem two_mul_poly_pm_one_no_rat_root {d : ℕ} (hd : 2 ≤ d) (c : ℕ → ℤ)
    {s : ℤ} (hs : ¬ (2 : ℤ) ∣ s) (q : ℚ) :
    2 * (q ^ d + ∑ i ∈ Finset.range d, (c i : ℚ) * q ^ i) + (s : ℚ) ≠ 0 := by
  intro h0
  set u : ℤ := q.num
  set v : ℕ := q.den
  have hvQ : (v : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hq : q = (u : ℚ) / (v : ℚ) := (Rat.num_div_den q).symm
  have hq_d : q ^ d * (v : ℚ) ^ d = (u : ℚ) ^ d := by
    rw [hq, div_pow, div_mul_cancel₀ _ (pow_ne_zero d hvQ)]
  have hsum_d :
      ∑ i ∈ Finset.range d, (c i : ℚ) * q ^ i * (v : ℚ) ^ d =
        ∑ i ∈ Finset.range d, (c i : ℚ) * (u : ℚ) ^ i * (v : ℚ) ^ (d - i) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_le : i ≤ d := le_of_lt (Finset.mem_range.mp hi)
    have hvd : (v : ℚ) ^ d = (v : ℚ) ^ i * (v : ℚ) ^ (d - i) := by
      rw [← pow_add, Nat.add_sub_cancel' hi_le]
    have hvi : (v : ℚ) ^ i ≠ 0 := pow_ne_zero i hvQ
    rw [hq, div_pow, hvd]
    calc (c i : ℚ) * ((u : ℚ) ^ i / (v : ℚ) ^ i) * ((v : ℚ) ^ i * (v : ℚ) ^ (d - i))
        = (c i : ℚ) * (((u : ℚ) ^ i / (v : ℚ) ^ i) * (v : ℚ) ^ i) * (v : ℚ) ^ (d - i) := by ring
      _ = (c i : ℚ) * (u : ℚ) ^ i * (v : ℚ) ^ (d - i) := by rw [div_mul_cancel₀ _ hvi]
  have hmulQ :
      ((2 * u ^ d + 2 * (∑ i ∈ Finset.range d, c i * u ^ i * (v : ℤ) ^ (d - i)) +
          s * (v : ℤ) ^ d : ℤ) : ℚ) = 0 := by
    push_cast
    calc 2 * (u : ℚ) ^ d + 2 * (∑ i ∈ Finset.range d, (c i : ℚ) * (u : ℚ) ^ i * (v : ℚ) ^ (d - i)) +
            (s : ℚ) * (v : ℚ) ^ d
        = (2 * (q ^ d + ∑ i ∈ Finset.range d, (c i : ℚ) * q ^ i) + (s : ℚ)) * (v : ℚ) ^ d := by
            rw [add_mul, mul_assoc, add_mul, Finset.sum_mul, hq_d, hsum_d]; ring
      _ = 0 := by rw [h0, zero_mul]
  have hint :
      2 * u ^ d + 2 * (∑ i ∈ Finset.range d, c i * u ^ i * (v : ℤ) ^ (d - i)) +
        s * (v : ℤ) ^ d = 0 :=
    Int.cast_eq_zero.mp hmulQ
  have h2_mul : ∀ {a b : ℤ}, (2 : ℤ) ∣ a * b → (2 : ℤ) ∣ a ∨ (2 : ℤ) ∣ b := fun {a b} h => by
    have hN : 2 ∣ a.natAbs * b.natAbs := by
      simpa [Int.natAbs_mul] using Int.natCast_dvd.mp h
    exact (Nat.prime_two.dvd_mul.mp hN).imp Int.natCast_dvd.mpr Int.natCast_dvd.mpr
  have h2_pow : ∀ {a : ℤ} {n : ℕ}, (2 : ℤ) ∣ a ^ n → (2 : ℤ) ∣ a := fun {a n} h =>
    Int.natCast_dvd.mpr (Nat.prime_two.dvd_of_dvd_pow
      (by simpa [Int.natAbs_pow] using Int.natCast_dvd.mp h))
  have h2_sv : (2 : ℤ) ∣ s * (v : ℤ) ^ d :=
    ⟨-(u ^ d + ∑ i ∈ Finset.range d, c i * u ^ i * (v : ℤ) ^ (d - i)), by linear_combination hint⟩
  have h2v : (2 : ℤ) ∣ (v : ℤ) := h2_pow ((h2_mul h2_sv).resolve_left hs)
  have hnu : ¬ (2 : ℤ) ∣ u := fun h2u => by
    have h2vN : 2 ∣ v := Int.natCast_dvd_natCast.mp h2v
    have h2uN : 2 ∣ u.natAbs := Int.natCast_dvd.mp h2u
    have h21 : 2 ∣ 1 := q.reduced.gcd_eq_one ▸ Nat.dvd_gcd h2uN h2vN
    exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos 0) (Nat.lt_succ_self 1) h21
  have hn4 : ¬ (4 : ℤ) ∣ 2 * u ^ d := fun ⟨k, hk⟩ => hnu (h2_pow ⟨k, by linarith⟩)
  obtain ⟨kv, hkv⟩ := h2v
  have h4_sv : (4 : ℤ) ∣ s * (v : ℤ) ^ d := by
    have hvpow : (v : ℤ) ^ d = (2 * kv) ^ (d - 2) * (2 * kv) ^ 2 := by
      conv_lhs => rw [← Nat.sub_add_cancel hd, pow_add, hkv]
    exact ⟨s * (2 * kv) ^ (d - 2) * kv ^ 2, by rw [hvpow]; ring⟩
  have h2_sum : (2 : ℤ) ∣ ∑ i ∈ Finset.range d, c i * u ^ i * (v : ℤ) ^ (d - i) := by
    refine Finset.dvd_sum fun i hi => ?_
    have hpos : 1 ≤ d - i := Nat.sub_pos_of_lt (Finset.mem_range.mp hi)
    have h2pow : (2 : ℤ) ∣ (v : ℤ) ^ (d - i) := by
      rw [← Nat.sub_add_cancel hpos, pow_succ]
      exact dvd_mul_of_dvd_right ⟨kv, hkv⟩ _
    exact dvd_mul_of_dvd_right h2pow _
  obtain ⟨ks, hks⟩ := h2_sum
  obtain ⟨ka, hka⟩ := h4_sv
  exact hn4 ⟨-(ks + ka), by linear_combination hint - 2 * hks - hka⟩

/-- Corollary (`s = 1`): `2 * P(x) + 1` has zero rational roots for every monic integer `P` of degree `d ≥ 2`. -/
theorem two_mul_poly_add_one_no_rat_root {d : ℕ} (hd : 2 ≤ d) (c : ℕ → ℤ) (q : ℚ) :
    2 * (q ^ d + ∑ i ∈ Finset.range d, (c i : ℚ) * q ^ i) + 1 ≠ 0 :=
  two_mul_poly_pm_one_no_rat_root hd c (s := 1) (by norm_num) q

/-- Corollary (`s = -1`): `2 * P(x) - 1` has zero rational roots for every monic integer `P` of degree `d ≥ 2`. -/
theorem two_mul_poly_sub_one_no_rat_root {d : ℕ} (hd : 2 ≤ d) (c : ℕ → ℤ) (q : ℚ) :
    2 * (q ^ d + ∑ i ∈ Finset.range d, (c i : ℚ) * q ^ i) - 1 ≠ 0 := by
  have h := two_mul_poly_pm_one_no_rat_root hd c (s := -1) (by norm_num) q
  simpa [sub_eq_add_neg] using h

-- Section 2: Pure-Rational 3rd-Order `L_rat(N)` Scaling & Wheel Density Ratio (`Run 24 A2/A3`)

/-- Pure-rational 3rd-order prime-density scaling denominator `L_rat(N) = N / piN + 1 + piN / (N + piN)`. -/
def Lrat (N piN : ℚ) : ℚ := N / piN + 1 + piN / (N + piN)

/-- Exact single-fraction algebraic form of `Lrat N piN`. -/
theorem Lrat_eq_div {N piN : ℚ} (hpi : piN ≠ 0) (hsum : N + piN ≠ 0) :
    Lrat N piN = (N ^ 2 + 2 * N * piN + 2 * piN ^ 2) / (piN * (N + piN)) := by
  unfold Lrat; field_simp; ring

/-- `Lrat N piN` strictly exceeds `1` whenever `N > 0` and `piN > 0`. -/
theorem one_lt_Lrat {N piN : ℚ} (hN : 0 < N) (hpi : 0 < piN) : 1 < Lrat N piN := by
  unfold Lrat
  have h1 : 0 < N / piN := div_pos hN hpi
  have h2 : 0 < piN / (N + piN) := div_pos hpi (add_pos hN hpi)
  linarith

/-- Strict positivity of `Lrat N piN` for `N > 0`, `piN > 0`. -/
theorem Lrat_pos {N piN : ℚ} (hN : 0 < N) (hpi : 0 < piN) : 0 < Lrat N piN :=
  lt_trans zero_lt_one (one_lt_Lrat hN hpi)

/-- Strict positivity of the `R1_Lrat` rational scaling factor `Lrat N piN * (2 - vq)` for `vq < 2`. -/
theorem r1Lrat_denom_pos {N piN vq : ℚ} (hN : 0 < N) (hpi : 0 < piN) (hvq : vq < 2) :
    0 < Lrat N piN * (2 - vq) :=
  mul_pos (Lrat_pos hN hpi) (sub_pos.mpr hvq)

/-- Full per-source `R1_Lrat` denominator positivity `0 < q * Lrat N piN * (2 - vq)`. -/
theorem r1Lrat_source_denom_pos {N piN q vq : ℚ} (hN : 0 < N) (hpi : 0 < piN)
    (hq : 0 < q) (hvq : vq < 2) : 0 < q * Lrat N piN * (2 - vq) := by
  rw [mul_assoc]; exact mul_pos hq (r1Lrat_denom_pos hN hpi hvq)

/-- Strict positivity of the `C_rat` / `DiscSemi_Lrat` scaling factor `Lrat N piN * (2 - vp - vq)`. -/
theorem cRat_denom_pos {N piN vp vq : ℚ} (hN : 0 < N) (hpi : 0 < piN) (hsum : vp + vq < 2) :
    0 < Lrat N piN * (2 - vp - vq) :=
  mul_pos (Lrat_pos hN hpi) (by linarith)

/-- Full ordered-pair `C_rat` denominator positivity for `vp < 1`, `vq ≤ 1` (`p < q ≤ N`). -/
theorem cRat_pair_denom_pos {N piN p q vp vq : ℚ} (hN : 0 < N) (hpi : 0 < piN)
    (hp : 0 < p) (hq : 0 < q) (hvp : vp < 1) (hvq : vq ≤ 1) :
    0 < p * q * Lrat N piN * (2 - vp - vq) := by
  rw [mul_assoc (p * q)]; exact mul_pos (mul_pos hp hq) (cRat_denom_pos hN hpi (by linarith))

/-- Exact `19#` vs. `17#` wheel density ratio (`Run 24 A2`): `φ(19#)/19# = (18/19) * (φ(17#)/17#)`. -/
theorem wheel19_density_eq_18_19_wheel17 :
    (1658880 : ℚ) / 9699690 = (18 / 19 : ℚ) * ((92160 : ℚ) / 510510) := by norm_num

/-- Exact `17#` vs. `13#` wheel density ratio and strict `19# < 17#` wheel-density drop. -/
theorem wheel17_density_eq_16_17_wheel13_and_drop :
    (92160 : ℚ) / 510510 = (16 / 17 : ℚ) * ((5760 : ℚ) / 30030) ∧
    (1658880 : ℚ) / 9699690 < (92160 : ℚ) / 510510 := by norm_num

/-- Link to `17-M2`: every prime Euler-step density factor `(p - 1) / p` equals `kFlexp p 1 / p ^ 2`. -/
theorem euler_step_factor_eq_kFlexp_ratio {p : ℕ} (hp : 1 ≤ p) :
    ((p - 1 : ℕ) : ℚ) / (p : ℚ) = (kFlexp p 1 : ℚ) / (p : ℚ) ^ 2 := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hp))
  rw [kFlexp_one_div_sq_eq_u085 hp, Nat.cast_sub hp, Nat.cast_one]; field_simp

-- Section 3: Finite `S1` Odd-Species Parity Sum Identities (`ℤ`) & Compact Pillar-12 Bundle

/-- Finite `S1` odd-species parity sum identity over `ℤ`: for any signed indicator `μ : α → ℤ`
    valued in `{0, 1, -1}` on `S`, `Q = E + O`, `F = E - O`, and `F = Q - 2 * O`. -/
theorem s1_oddSpecies_floor_identity_int {α : Type*} (S : Finset α) (w μ : α → ℤ)
    (hμ : ∀ a ∈ S, μ a = 0 ∨ μ a = 1 ∨ μ a = -1) :
    (∑ a ∈ S, μ a ^ 2 * w a =
      (∑ a ∈ S.filter (fun a => μ a = 1), w a) +
        ∑ a ∈ S.filter (fun a => μ a = -1), w a) ∧
    (∑ a ∈ S, μ a * w a =
      (∑ a ∈ S.filter (fun a => μ a = 1), w a) -
        ∑ a ∈ S.filter (fun a => μ a = -1), w a) ∧
    (∑ a ∈ S, μ a * w a =
      (∑ a ∈ S, μ a ^ 2 * w a) -
        2 * ∑ a ∈ S.filter (fun a => μ a = -1), w a) := by
  have hQ : ∑ a ∈ S, μ a ^ 2 * w a =
      (∑ a ∈ S.filter (fun a => μ a = 1), w a) +
        ∑ a ∈ S.filter (fun a => μ a = -1), w a := by
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    rcases hμ a ha with h | h | h <;> simp [h]
  have hF : ∑ a ∈ S, μ a * w a =
      (∑ a ∈ S.filter (fun a => μ a = 1), w a) -
        ∑ a ∈ S.filter (fun a => μ a = -1), w a := by
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    rcases hμ a ha with h | h | h <;> simp [h]
  refine ⟨hQ, hF, ?_⟩
  rw [hQ, hF]; ring

private theorem neg_one_pow_eq_one_of_mod_two_eq_zero {k : ℕ} (hk : k % 2 = 0) :
    (-1 : ℤ) ^ k = 1 := by
  have hk2 : k = 2 * (k / 2) := by have hdm := Nat.div_add_mod k 2; rw [hk, add_zero] at hdm; exact hdm.symm
  rw [hk2, pow_mul]; norm_num

private theorem neg_one_pow_eq_neg_one_of_mod_two_eq_one {k : ℕ} (hk : k % 2 = 1) :
    (-1 : ℤ) ^ k = -1 := by
  have hk2 : k = 2 * (k / 2) + 1 := by have hdm := Nat.div_add_mod k 2; rw [hk] at hdm; exact hdm.symm
  rw [hk2, pow_succ, pow_mul]; norm_num

/-- Finite `k`-factor odd-species parity sum identity over `ℤ`:
    `∑_{k < K} (-1)^k c(k) = S_even - S_odd = S_total - 2 * S_odd`. -/
theorem s1_kFactor_parity_sum_int (K : ℕ) (c : ℕ → ℤ) :
    (∑ k ∈ Finset.range K, (-1 : ℤ) ^ k * c k =
      (∑ k ∈ (Finset.range K).filter (fun k => k % 2 = 0), c k) -
        ∑ k ∈ (Finset.range K).filter (fun k => k % 2 = 1), c k) ∧
    (∑ k ∈ Finset.range K, (-1 : ℤ) ^ k * c k =
      (∑ k ∈ Finset.range K, c k) -
        2 * ∑ k ∈ (Finset.range K).filter (fun k => k % 2 = 1), c k) := by
  have hμ : ∀ k ∈ Finset.range K, (-1 : ℤ) ^ k = 0 ∨ (-1 : ℤ) ^ k = 1 ∨ (-1 : ℤ) ^ k = -1 := by
    intro k _
    rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
    · exact Or.inr (Or.inl (neg_one_pow_eq_one_of_mod_two_eq_zero h0))
    · exact Or.inr (Or.inr (neg_one_pow_eq_neg_one_of_mod_two_eq_one h1))
  have hid := s1_oddSpecies_floor_identity_int (Finset.range K) c (fun k => (-1 : ℤ) ^ k) hμ
  have hfe : (Finset.range K).filter (fun k => (-1 : ℤ) ^ k = 1) =
      (Finset.range K).filter (fun k => k % 2 = 0) := by
    ext k; simp only [Finset.mem_filter, and_congr_right_iff]; intro _
    rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
    · simp [h0, neg_one_pow_eq_one_of_mod_two_eq_zero h0]
    · simp [h1, neg_one_pow_eq_neg_one_of_mod_two_eq_one h1]
  have hfo : (Finset.range K).filter (fun k => (-1 : ℤ) ^ k = -1) =
      (Finset.range K).filter (fun k => k % 2 = 1) := by
    ext k; simp only [Finset.mem_filter, and_congr_right_iff]; intro _
    rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
    · simp [h0, neg_one_pow_eq_one_of_mod_two_eq_zero h0]
    · simp [h1, neg_one_pow_eq_neg_one_of_mod_two_eq_one h1]
  have hsq : ∑ k ∈ Finset.range K, ((-1 : ℤ) ^ k) ^ 2 * c k = ∑ k ∈ Finset.range K, c k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
    · rw [neg_one_pow_eq_one_of_mod_two_eq_zero h0]; ring
    · rw [neg_one_pow_eq_neg_one_of_mod_two_eq_one h1]; ring
  rw [hfe, hfo, hsq] at hid
  exact ⟨hid.2.1, hid.2.2⟩

/-- Exact `S1` one-sided floor equivalence: under `F = Q - 2 * O`, `F ≤ B ↔ Q - B ≤ 2 * O`. -/
theorem s1_two_mul_oddSpecies_ge_iff {Q O F B : ℤ} (hF : F = Q - 2 * O) :
    F ≤ B ↔ Q - B ≤ 2 * O := by
  rw [hF]
  constructor <;> intro h <;> linarith

/-- Compact Pillar-12 export bundle for `20-M3` (kept as plain `def`, not `abbrev`, for `.olean` budget). -/
def Pillar12HigherBandAndRationalScalingBundle : Prop :=
  (∀ (R : Type) [CommRing R] (x b c d e f g : R),
      (x + b) * (x ^ 5 + f) + (c * x + d) * x ^ 3 + e * x ^ 2 + (g - b * f) =
        x ^ 6 + b * x ^ 5 + c * x ^ 4 + d * x ^ 3 + e * x ^ 2 + f * x + g) ∧
  (∀ (R : Type) [CommRing R] (x b c d e f g h : R),
      (x + b) * (x ^ 6 + g) + (c * x + d) * x ^ 4 + (e * x + f) * x ^ 2 + (h - b * g) =
        x ^ 7 + b * x ^ 6 + c * x ^ 5 + d * x ^ 4 + e * x ^ 3 + f * x ^ 2 + g * x + h) ∧
  (∀ (R : Type) [CommRing R] (x a b c d e f g h : R),
      (x + a) * (x ^ 7 + g) + (b * x + c) * x ^ 5 + (d * x + e) * x ^ 3 + f * x ^ 2 + (h - a * g) =
        x ^ 8 + a * x ^ 7 + b * x ^ 6 + c * x ^ 5 + d * x ^ 4 + e * x ^ 3 + f * x ^ 2 + g * x + h) ∧
  (∀ {d : ℕ}, 2 ≤ d → ∀ (c : ℕ → ℤ) {s : ℤ}, ¬ (2 : ℤ) ∣ s → ∀ q : ℚ,
      2 * (q ^ d + ∑ i ∈ Finset.range d, (c i : ℚ) * q ^ i) + (s : ℚ) ≠ 0) ∧
  (∀ {N piN : ℚ}, piN ≠ 0 → N + piN ≠ 0 →
      Lrat N piN = (N ^ 2 + 2 * N * piN + 2 * piN ^ 2) / (piN * (N + piN))) ∧
  (∀ {N piN : ℚ}, 0 < N → 0 < piN → 0 < Lrat N piN) ∧
  (∀ {N piN vq : ℚ}, 0 < N → 0 < piN → vq < 2 → 0 < Lrat N piN * (2 - vq)) ∧
  (∀ {N piN vp vq : ℚ}, 0 < N → 0 < piN → vp + vq < 2 → 0 < Lrat N piN * (2 - vp - vq)) ∧
  ((1658880 : ℚ) / 9699690 = (18 / 19 : ℚ) * ((92160 : ℚ) / 510510)) ∧
  (∀ (S : Finset ℕ) (w μ : ℕ → ℤ), (∀ a ∈ S, μ a = 0 ∨ μ a = 1 ∨ μ a = -1) →
      ∑ a ∈ S, μ a * w a =
        (∑ a ∈ S, μ a ^ 2 * w a) - 2 * ∑ a ∈ S.filter (fun a => μ a = -1), w a) ∧
  (∀ (K : ℕ) (c : ℕ → ℤ),
      ∑ k ∈ Finset.range K, (-1 : ℤ) ^ k * c k =
        (∑ k ∈ Finset.range K, c k) -
          2 * ∑ k ∈ (Finset.range K).filter (fun k => k % 2 = 1), c k)

/-- Unconditional proof of `Pillar12HigherBandAndRationalScalingBundle`. -/
theorem pillar12HigherBandAndRationalScalingBundle_holds :
    Pillar12HigherBandAndRationalScalingBundle :=
  ⟨fun _ _ => sextic_threeBand_ring,
   fun _ _ => septic_threeBand_ring,
   fun _ _ => octic_fourBand_ring,
   two_mul_poly_pm_one_no_rat_root,
   Lrat_eq_div,
   Lrat_pos,
   r1Lrat_denom_pos,
   cRat_denom_pos,
   wheel19_density_eq_18_19_wheel17,
   fun S w μ hμ => (s1_oddSpecies_floor_identity_int S w μ hμ).2.2,
   fun K c => (s1_kFactor_parity_sum_int K c).2⟩

end

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.SixSevenEightBandBypassAndRationalScalingBridge

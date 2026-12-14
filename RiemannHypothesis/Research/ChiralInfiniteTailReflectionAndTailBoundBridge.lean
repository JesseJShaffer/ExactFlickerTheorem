module

public import FlickerWaveform.PrefixCoset_Definition
public import ExactSpecies.Catalan.CatalanWeightingFunctions
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Order

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.ChiralInfiniteTailReflectionAndTailBoundBridge

@[expose] public section

open scoped BigOperators
open Topologies.ModularSignatures

/-!
# Run 18 `B2` — Chiral Infinite-Tail Reflection & Zero-Integral Taylor Remainder Bounds

Pure-`ℝ` bridge reusing canonical `chi4Nat`, `symm_prefixCoset_reflect`, and `catalanWeightQ`:
1. Zero-integral `HasDerivAt` induction for `taylorRem` and `w ↦ w * taylorRem k h w`.
2. Exact opposite-sign reflection pairing bound (`1 ≤ a < b`, `1 ≤ h`).
3. Run 18 `B2` unconditional Catalan infinite-tail reflection theorem (`∀ 4 ∣ A`, `∀ 1 ≤ h`).
4. `h = 0` extension under `4 * k ≤ (stop + 1) ^ 2` and `A = 4` corollary.
-/

/-! ## Section 1: Zero-Integral `HasDerivAt` Induction for `taylorRem` -/

/-- Signed order-`h` Taylor remainder of `(1 - z) ^ k` at `z = 0`. -/
noncomputable def taylorRem (k h : ℕ) (z : ℝ) : ℝ :=
  (-1 : ℝ) ^ h * ((1 - z) ^ k - ∑ j ∈ Finset.range h, (-1 : ℝ) ^ j * (k.choose j : ℝ) * z ^ j)

/-- Explicit derivative of `w ↦ w * taylorRem k h w`. -/
noncomputable def mulTaylorRemDeriv (k h : ℕ) (z : ℝ) : ℝ :=
  match k, h with
  | 0, _ + 1 => 0
  | k' + 1, h' + 1 => taylorRem (k' + 1) (h' + 1) z + z * ((k' + 1 : ℝ) * taylorRem k' h' z)
  | k', 0 => (1 - z) ^ k' - (k' : ℝ) * z * (1 - z) ^ (k' - 1)

theorem taylorRem_zero_right (k : ℕ) (z : ℝ) : taylorRem k 0 z = (1 - z) ^ k := by simp [taylorRem]

theorem taylorRem_zero_left_succ (h : ℕ) (z : ℝ) : taylorRem 0 (h + 1) z = 0 := by
  unfold taylorRem
  rw [Finset.sum_range_succ', Finset.sum_eq_zero fun _ _ => by simp [Nat.choose_zero_succ]]; simp

theorem taylorRem_succ_at_zero (k h : ℕ) : taylorRem k (h + 1) 0 = 0 := by
  unfold taylorRem
  rw [Finset.sum_range_succ', Finset.sum_eq_zero fun j _ => by simp [zero_pow (Nat.succ_ne_zero j)]]; simp

private theorem choose_succ_mul_succ_cast (k j : ℕ) :
    ((k + 1).choose (j + 1) : ℝ) * (j + 1 : ℝ) = (k + 1 : ℝ) * (k.choose j : ℝ) := by
  exact_mod_cast (Nat.add_one_mul_choose_eq k j).symm
private theorem hasDerivAt_one_sub (z : ℝ) : HasDerivAt (fun w : ℝ => (1 : ℝ) - w) (-1 : ℝ) z := by
  simpa using (hasDerivAt_const z (1 : ℝ)).fun_sub (hasDerivAt_id' z)
private theorem hasDerivAt_fun_pow {f : ℝ → ℝ} {f' z : ℝ} (hf : HasDerivAt f f' z) :
    ∀ n : ℕ, HasDerivAt (fun w => f w ^ n) ((n : ℝ) * f z ^ (n - 1) * f') z
  | 0 => by simpa using hasDerivAt_const z (1 : ℝ)
  | n + 1 => by
      refine (((hasDerivAt_fun_pow hf n).fun_mul hf).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun w => (pow_succ (f w) n).symm)).congr_deriv ?_
      cases n with
      | zero => simp
      | succ m => rw [Nat.add_sub_cancel, Nat.add_sub_cancel, pow_succ (f z) m]; push_cast; ring
private theorem sub_le_sub_of_hasDerivAt_le {f f' B B' : ℝ → ℝ} {a b x y : ℝ}
    (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) (hxy : x ≤ y)
    (hf : ∀ z ∈ Set.Icc a b, HasDerivAt f (f' z) z)
    (hB : ∀ z ∈ Set.Icc a b, HasDerivAt B (B' z) z)
    (hle : ∀ z ∈ Set.Icc a b, f' z ≤ B' z) : f y - f x ≤ B y - B x := by
  have hsub : ∀ z ∈ Set.Icc x y, z ∈ Set.Icc a b := fun _ hz => ⟨hx.1.trans hz.1, hz.2.trans hy.2⟩
  have hBs : ∀ z ∈ Set.Icc x y, HasDerivAt (fun w => B w + (f x - B x)) (B' z) z := fun z hz => by
    simpa using (hB z (hsub z hz)).fun_add (hasDerivAt_const z (f x - B x))
  linarith [image_le_of_deriv_right_le_deriv_boundary
    (f := f) (f' := f') (B := fun w => B w + (f x - B x)) (B' := B')
    (fun z hz => (hf z (hsub z hz)).continuousAt.continuousWithinAt)
    (fun z hz => (hf z (hsub z (Set.Ico_subset_Icc_self hz))).hasDerivWithinAt) (by linarith)
    (fun z hz => (hBs z hz).continuousAt.continuousWithinAt)
    (fun z hz => (hBs z (Set.Ico_subset_Icc_self hz)).hasDerivWithinAt)
    (fun z hz => hle z (hsub z (Set.Ico_subset_Icc_self hz))) ⟨hxy, le_rfl⟩]
private theorem pair_diff_bounds {f f' B B' : ℝ → ℝ} {a b x y : ℝ}
    (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) (hxy : x ≤ y)
    (hf : ∀ z ∈ Set.Icc a b, HasDerivAt f (f' z) z)
    (hB : ∀ z ∈ Set.Icc a b, HasDerivAt B (B' z) z)
    (hnn : ∀ z ∈ Set.Icc a b, 0 ≤ f' z) (hle : ∀ z ∈ Set.Icc a b, f' z ≤ B' z) :
    0 ≤ f y - f x ∧ f y - f x ≤ B y - B x :=
  ⟨by linarith [sub_le_sub_of_hasDerivAt_le hx hy hxy (fun w _ => hasDerivAt_const w (0 : ℝ)) hf hnn],
    sub_le_sub_of_hasDerivAt_le hx hy hxy hf hB hle⟩

theorem hasDerivAt_taylorRem_succ (k h : ℕ) (z : ℝ) :
    HasDerivAt (taylorRem (k + 1) (h + 1)) ((k + 1 : ℝ) * taylorRem k h z) z := by
  have hpow := (hasDerivAt_fun_pow (hasDerivAt_one_sub z) (k + 1)).congr_deriv
    (show ((k + 1 : ℕ) : ℝ) * (1 - z) ^ (k + 1 - 1) * (-1) = -((k + 1 : ℝ) * (1 - z) ^ k) by
      rw [Nat.add_sub_cancel]; push_cast; ring)
  have hbody : HasDerivAt
      (fun w : ℝ => ∑ j ∈ Finset.range h, (-1 : ℝ) ^ (j + 1) * ((k + 1).choose (j + 1) : ℝ) * w ^ (j + 1))
      (∑ j ∈ Finset.range h, -((k + 1 : ℝ) * ((-1 : ℝ) ^ j * (k.choose j : ℝ) * z ^ j))) z :=
    HasDerivAt.fun_sum fun j _ => ((hasDerivAt_fun_pow (hasDerivAt_id' z) (j + 1)).const_mul
      ((-1 : ℝ) ^ (j + 1) * ((k + 1).choose (j + 1) : ℝ))).congr_deriv (by
        rw [Nat.add_sub_cancel, pow_succ (-1 : ℝ) j]; push_cast
        linear_combination (-1 : ℝ) ^ j * (-1 : ℝ) * z ^ j * choose_succ_mul_succ_cast k j)
  have hsum : HasDerivAt
      (fun w : ℝ => ∑ j ∈ Finset.range (h + 1), (-1 : ℝ) ^ j * ((k + 1).choose j : ℝ) * w ^ j)
      (∑ j ∈ Finset.range h, -((k + 1 : ℝ) * ((-1 : ℝ) ^ j * (k.choose j : ℝ) * z ^ j))) z :=
    ((hbody.fun_add (hasDerivAt_const z (1 : ℝ))).congr_deriv (add_zero _)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w => by dsimp only; rw [Finset.sum_range_succ']; simp)
  refine ((hpow.fun_sub hsum).const_mul ((-1 : ℝ) ^ (h + 1))).congr_deriv ?_
  unfold taylorRem; rw [Finset.sum_neg_distrib, ← Finset.mul_sum, pow_succ (-1 : ℝ) h]; ring

theorem taylorRem_nonneg_and_le (k h : ℕ) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ taylorRem k h z ∧ taylorRem k h z ≤ (k.choose h : ℝ) * z ^ h := by
  induction h generalizing k z with
  | zero =>
    rw [taylorRem_zero_right, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one]
    exact ⟨pow_nonneg (by linarith [hz.2]) k, pow_le_one₀ (by linarith [hz.2]) (by linarith [hz.1])⟩
  | succ h ih =>
    cases k with
    | zero => rw [taylorRem_zero_left_succ, Nat.choose_zero_succ, Nat.cast_zero, zero_mul]; exact ⟨le_rfl, le_rfl⟩
    | succ k =>
      have hbd := pair_diff_bounds (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1) hz hz.1
        (fun w _ => hasDerivAt_taylorRem_succ k h w)
        (fun w _ => ((hasDerivAt_fun_pow (hasDerivAt_id' w) (h + 1)).const_mul
          (((k + 1).choose (h + 1) : ℝ))).congr_deriv (by
            rw [Nat.add_sub_cancel]; push_cast; linear_combination w ^ h * choose_succ_mul_succ_cast k h))
        (fun _ hw => mul_nonneg (by positivity) (ih k hw).1)
        (fun _ hw => mul_le_mul_of_nonneg_left (ih k hw).2 (by positivity))
      rw [taylorRem_succ_at_zero, zero_pow (Nat.succ_ne_zero h), mul_zero, sub_zero, sub_zero] at hbd
      exact hbd

theorem hasDerivAt_mul_taylorRem_bounds (k : ℕ) {h : ℕ} (hh : 1 ≤ h)
    {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun w => w * taylorRem k h w) (mulTaylorRemDeriv k h z) z ∧
      0 ≤ mulTaylorRemDeriv k h z ∧
      mulTaylorRemDeriv k h z ≤ (h + 1 : ℝ) * (k.choose h : ℝ) * z ^ h := by
  obtain ⟨h', rfl⟩ := Nat.exists_eq_add_of_le' hh
  cases k with
  | zero =>
    rw [show (fun w : ℝ => w * taylorRem 0 (h' + 1) w) = fun _ => 0 from
      funext fun w => by rw [taylorRem_zero_left_succ, mul_zero]]
    simp [mulTaylorRemDeriv, hasDerivAt_const, Nat.choose_zero_succ]
  | succ k' =>
    have hb1 := taylorRem_nonneg_and_le (k' + 1) (h' + 1) hz
    have hb0 := taylorRem_nonneg_and_le k' h' hz
    have hs := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hb0.2 (by positivity : (0 : ℝ) ≤ (k' + 1 : ℝ))) hz.1
    have heq : z * ((k' + 1 : ℝ) * ((k'.choose h' : ℝ) * z ^ h')) =
        (h' + 1 : ℝ) * ((k' + 1).choose (h' + 1) : ℝ) * z ^ (h' + 1) := by
      rw [pow_succ']; linear_combination -(z * z ^ h') * choose_succ_mul_succ_cast k' h'
    refine ⟨((hasDerivAt_id' z).fun_mul (hasDerivAt_taylorRem_succ k' h' z)).congr_deriv
      (by unfold mulTaylorRemDeriv; ring),
      by unfold mulTaylorRemDeriv; exact add_nonneg hb1.1 (mul_nonneg hz.1 (mul_nonneg (by positivity) hb0.1)),
      by unfold mulTaylorRemDeriv; push_cast; linarith [hb1.2]⟩

/-! ## Section 2: Exact Opposite-Sign Reflection Pairing Bound -/

private theorem inv_sq_mem_Icc_and_le {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) :
    (b : ℝ)⁻¹ ^ 2 ∈ Set.Icc (0 : ℝ) 1 ∧ (a : ℝ)⁻¹ ^ 2 ∈ Set.Icc (0 : ℝ) 1 ∧
      (b : ℝ)⁻¹ ^ 2 ≤ (a : ℝ)⁻¹ ^ 2 := by
  have hsq_le : (b : ℝ)⁻¹ ^ 2 ≤ (a : ℝ)⁻¹ ^ 2 := pow_le_pow_left₀ (inv_nonneg.mpr (by positivity))
    (inv_anti₀ (by exact_mod_cast ha) (by exact_mod_cast le_of_lt hab)) 2
  have hsq_a_le1 : (a : ℝ)⁻¹ ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (inv_nonneg.mpr (by positivity))
      (inv_le_one_of_one_le₀ (by exact_mod_cast ha : (1 : ℝ) ≤ (a : ℝ))) 2
  exact ⟨⟨sq_nonneg _, hsq_le.trans hsq_a_le1⟩, ⟨sq_nonneg _, hsq_a_le1⟩, hsq_le⟩
private theorem abs_opposite_sign_pair_le {x y s_a s_b U : ℝ}
    (hsa : |s_a| ≤ 1) (hsb : s_b = -s_a) (hlo : 0 ≤ x - y) (hhi : x - y ≤ U) :
    |s_a * x + s_b * y| ≤ U := by
  rw [hsb, show s_a * x + -s_a * y = s_a * (x - y) by ring, abs_mul, abs_of_nonneg hlo]
  exact ((mul_le_mul_of_nonneg_right hsa hlo).trans_eq (one_mul _)).trans hhi

theorem taylorRem_monotone_pair_diff (k : ℕ) {h a b : ℕ} (hh : 1 ≤ h) (ha : 1 ≤ a) (hab : a < b) :
    0 ≤ (a : ℝ)⁻¹ ^ 2 * taylorRem k h ((a : ℝ)⁻¹ ^ 2) - (b : ℝ)⁻¹ ^ 2 * taylorRem k h ((b : ℝ)⁻¹ ^ 2) ∧
      (a : ℝ)⁻¹ ^ 2 * taylorRem k h ((a : ℝ)⁻¹ ^ 2) - (b : ℝ)⁻¹ ^ 2 * taylorRem k h ((b : ℝ)⁻¹ ^ 2) ≤
        (k.choose h : ℝ) * ((a : ℝ)⁻¹ ^ (2 * h + 2) - (b : ℝ)⁻¹ ^ (2 * h + 2)) := by
  obtain ⟨hb_mem, ha_mem, hba_le⟩ := inv_sq_mem_Icc_and_le ha hab
  have hbd := pair_diff_bounds hb_mem ha_mem hba_le
    (fun _ hw => (hasDerivAt_mul_taylorRem_bounds k hh hw).1)
    (fun w _ => ((hasDerivAt_fun_pow (hasDerivAt_id' w) (h + 1)).const_mul
      ((k.choose h : ℝ))).congr_deriv (by rw [Nat.add_sub_cancel]; push_cast; ring))
    (fun _ hw => (hasDerivAt_mul_taylorRem_bounds k hh hw).2.1)
    (fun _ hw => (hasDerivAt_mul_taylorRem_bounds k hh hw).2.2)
  have hpow : ∀ x : ℝ, (x ^ 2) ^ (h + 1) = x ^ (2 * h + 2) := fun x => by rw [← pow_mul, mul_add, mul_one]
  rw [hpow, hpow] at hbd; exact ⟨hbd.1, by linarith [hbd.2]⟩

theorem opposite_sign_taylorRem_pair_bound (k : ℕ) {h a b : ℕ}
    (hh : 1 ≤ h) (ha : 1 ≤ a) (hab : a < b) {s_a s_b : ℝ} (hsa : |s_a| ≤ 1) (hsb : s_b = -s_a) :
    |s_a * (a : ℝ)⁻¹ ^ 2 * taylorRem k h ((a : ℝ)⁻¹ ^ 2) +
        s_b * (b : ℝ)⁻¹ ^ 2 * taylorRem k h ((b : ℝ)⁻¹ ^ 2)| ≤
      (k.choose h : ℝ) * ((a : ℝ)⁻¹ ^ (2 * h + 2) - (b : ℝ)⁻¹ ^ (2 * h + 2)) := by
  obtain ⟨hlo, hhi⟩ := taylorRem_monotone_pair_diff k hh ha hab
  simpa [mul_assoc] using abs_opposite_sign_pair_le hsa hsb hlo hhi

/-! ## Section 3: Run 18 `B2` Unconditional Catalan Infinite-Tail Reflection Theorem -/

/-- Lower and upper reflected odd slots in wave `t`. -/
def waveSlotLow (A i t : ℕ) : ℕ := t * A + (2 * i + 1)
def waveSlotHigh (A i t : ℕ) : ℕ := t * A + (A - (2 * i + 1))

/-- Signed reflected odd-slot pair and full wave sum using canonical `chi4Nat`. -/
noncomputable def waveSignedRemPair (k h A i t : ℕ) : ℝ :=
  (chi4Nat (waveSlotLow A i t) : ℝ) * (waveSlotLow A i t : ℝ)⁻¹ ^ 2 * taylorRem k h ((waveSlotLow A i t : ℝ)⁻¹ ^ 2) +
  (chi4Nat (waveSlotHigh A i t) : ℝ) * (waveSlotHigh A i t : ℝ)⁻¹ ^ 2 * taylorRem k h ((waveSlotHigh A i t : ℝ)⁻¹ ^ 2)
noncomputable def waveSignedRem (k h A t : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (A / 4), waveSignedRemPair k h A i t

/-- Canonical prefix-coset reflection link via `symm_prefixCoset_reflect`. -/
theorem waveSlot_unitResidue_reflect {A i : ℕ} (h4 : 4 ∣ A) (hA : 1 ≤ A)
    (hr : 2 * i + 1 ∈ Topologies.ModularTopologies.unitResidueFinset A) :
    A - (2 * i + 1) ∈ Topologies.ModularTopologies.unitResidueFinset A :=
  FlickerWaveform.PrefixCoset_Definition.symm_prefixCoset_reflect (by linarith [Nat.le_of_dvd hA h4]) hr

/-- Canonical `catalanWeightQ` identification at `(k, h) = (0, 0)`. -/
theorem waveSignedRemPair_zero_eq_catalanWeightQ (A i t : ℕ) :
    waveSignedRemPair 0 0 A i t =
      (ExactSpecies.Catalan.CatalanWeightingFunctions.catalanWeightQ (waveSlotLow A i t) : ℝ) +
      (ExactSpecies.Catalan.CatalanWeightingFunctions.catalanWeightQ (waveSlotHigh A i t) : ℝ) := by
  unfold waveSignedRemPair ExactSpecies.Catalan.CatalanWeightingFunctions.catalanWeightQ
  rw [taylorRem_zero_right, taylorRem_zero_right, pow_zero, pow_zero, mul_one, mul_one]
  push_cast; rw [div_eq_mul_inv, div_eq_mul_inv, inv_pow, inv_pow]

private theorem chi4Nat_abs_le_one (n : ℕ) : |(chi4Nat n : ℝ)| ≤ 1 := by
  unfold chi4Nat; split_ifs <;> norm_num
private theorem chi4Nat_mod4 (n : ℕ) : chi4Nat n = chi4Nat (n % 4) := by
  unfold chi4Nat
  have h2 : n % 2 = (n % 4) % 2 := by
    conv_lhs => rw [← Nat.div_add_mod n 4]
    rw [show 4 * (n / 4) + n % 4 = n % 4 + (2 * (n / 4)) * 2 by ring, Nat.add_mul_mod_self_right]
  rw [h2, Nat.mod_mod]

theorem chi4Nat_waveSlotHigh_eq_neg {A i t : ℕ} (h4 : 4 ∣ A) (hi : i < A / 4) :
    chi4Nat (waveSlotHigh A i t) = -chi4Nat (waveSlotLow A i t) := by
  rcases h4 with ⟨m, rfl⟩; rw [Nat.mul_div_cancel_left m (by norm_num : 0 < 4)] at hi
  set a := waveSlotLow (4 * m) i t; set b := waveSlotHigh (4 * m) i t
  have hab : a + b = (2 * t * m + m) * 4 := by
    dsimp only [a, b]; unfold waveSlotLow waveSlotHigh
    linarith [Nat.sub_add_cancel (show 2 * i + 1 ≤ 4 * m by linarith)]
  have hsum4 : (a % 4 + b % 4) % 4 = 0 := by rw [← Nat.add_mod, hab, Nat.mul_mod_left]
  obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hsum4
  have ha4 := Nat.mod_lt a (by norm_num : 0 < 4); have hb4 := Nat.mod_lt b (by norm_num : 0 < 4)
  have hsum_eq4 : 0 < a % 4 → a % 4 + b % 4 = 4 := fun hpos => by
    rcases eq_or_lt_of_le (Nat.zero_le q) with rfl | hqp
    · exfalso; linarith [Nat.zero_le (b % 4)]
    · have hq1 : q = 1 := le_antisymm (Nat.lt_succ_iff.mp (by linarith : q < 2)) (Nat.succ_le_of_lt hqp)
      linarith
  rw [chi4Nat_mod4 b, chi4Nat_mod4 a]
  match hr : a % 4, ha4 with
  | 0, _ => rw [show b % 4 = 0 by rw [hr, zero_add, Nat.mod_eq_of_lt hb4] at hsum4; exact hsum4]; unfold chi4Nat; norm_num
  | 1, _ => rw [show b % 4 = 3 by linarith [hsum_eq4 (by rw [hr]; norm_num)]]; unfold chi4Nat; norm_num
  | 2, _ => rw [show b % 4 = 2 by linarith [hsum_eq4 (by rw [hr]; norm_num)]]; unfold chi4Nat; norm_num
  | 3, _ => rw [show b % 4 = 1 by linarith [hsum_eq4 (by rw [hr]; norm_num)]]; unfold chi4Nat; norm_num
  | _ + 4, hlt => exact False.elim (by linarith)

private theorem sum_range_two_mul (g : ℕ → ℝ) (n : ℕ) :
    (∑ r ∈ Finset.range (2 * n), g r) = ∑ j ∈ Finset.range n, (g (2 * j) + g (2 * j + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by ring,
      Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]; ring

theorem waveSignedRem_eq_sum_odd_slots (k h : ℕ) {A : ℕ} (h4 : 4 ∣ A) (t : ℕ) :
    waveSignedRem k h A t = ∑ r ∈ Finset.range A, (chi4Nat (t * A + r) : ℝ) *
        (t * A + r : ℝ)⁻¹ ^ 2 * taylorRem k h ((t * A + r : ℝ)⁻¹ ^ 2) := by
  rcases h4 with ⟨m, rfl⟩
  let g : ℕ → ℝ := fun r => (chi4Nat (t * (4 * m) + r) : ℝ) *
    ((t * (4 * m) + r : ℕ) : ℝ)⁻¹ ^ 2 * taylorRem k h (((t * (4 * m) + r : ℕ) : ℝ)⁻¹ ^ 2)
  have heven : ∀ j : ℕ, g (2 * j) = 0 := fun j => by
    have hm2 : (t * (4 * m) + 2 * j) % 2 = 0 := by
      rw [show t * (4 * m) + 2 * j = 0 + (2 * t * m + j) * 2 by ring, Nat.add_mul_mod_self_right]
    simp [g, chi4Nat, hm2]
  have h1 : waveSignedRem k h (4 * m) t = ∑ r ∈ Finset.range (4 * m), g r := calc
    waveSignedRem k h (4 * m) t
        = ∑ i ∈ Finset.range m, (g (2 * i + 1) + g (4 * m - (2 * i + 1))) := by
            unfold waveSignedRem waveSignedRemPair waveSlotLow waveSlotHigh
            rw [Nat.mul_div_cancel_left m (by norm_num : 0 < 4)]
    _ = (∑ i ∈ Finset.range m, g (2 * i + 1)) + (∑ i ∈ Finset.range m, g (2 * (m + (m - 1 - i)) + 1)) := by
            rw [Finset.sum_add_distrib]; congr 1; refine Finset.sum_congr rfl fun i hi => congrArg g ?_
            have him := Finset.mem_range.mp hi
            have h1 := Nat.sub_add_cancel (Nat.le_sub_of_add_le (show i + 1 ≤ m by linarith))
            exact (Nat.eq_sub_of_add_eq (by linarith [Nat.sub_add_cancel (show 1 ≤ m by linarith)])).symm
    _ = (∑ i ∈ Finset.range m, g (2 * i + 1)) + (∑ i ∈ Finset.range m, g (2 * (m + i) + 1)) := by
            congr 1; exact Finset.sum_range_reflect (fun j => g (2 * (m + j) + 1)) m
    _ = ∑ j ∈ Finset.range (2 * m), (g (2 * j) + g (2 * j + 1)) := by
            rw [← Finset.sum_range_add (fun j => g (2 * j + 1)) m m, show m + m = 2 * m by ring]
            exact Finset.sum_congr rfl fun j _ => by rw [heven j, zero_add]
    _ = ∑ r ∈ Finset.range (4 * m), g r := by
            rw [← sum_range_two_mul g (2 * m), show 2 * (2 * m) = 4 * m by ring]
  rw [h1]; exact Finset.sum_congr rfl fun _ _ => by dsimp only [g]; push_cast; rfl

private theorem waveSlotLow_pos (A i t : ℕ) : 1 ≤ waveSlotLow A i t := by
  unfold waveSlotLow; exact Nat.le_add_left 1 _
private theorem waveSlotLow_lt_waveSlotHigh {A i t : ℕ} (h4 : 4 ∣ A) (hi : i < A / 4) :
    waveSlotLow A i t < waveSlotHigh A i t := by
  rcases h4 with ⟨m, rfl⟩; rw [Nat.mul_div_cancel_left m (by norm_num : 0 < 4)] at hi
  unfold waveSlotLow waveSlotHigh; linarith [Nat.sub_add_cancel (show 2 * i + 1 ≤ 4 * m by linarith)]

theorem waveSlotHigh_lt_next_waveSlotLow {A i t : ℕ} (h4 : 4 ∣ A) (hi : i < A / 4) :
    waveSlotHigh A i t < waveSlotLow A i (t + 1) := by
  rcases h4 with ⟨m, rfl⟩; rw [Nat.mul_div_cancel_left m (by norm_num : 0 < 4)] at hi
  unfold waveSlotLow waveSlotHigh
  linarith [Nat.sub_lt (show 0 < 4 * m by linarith) (show 0 < 2 * i + 1 by linarith)]

private theorem sum_range_waveSlot_inv_pow_diff_le {A i t₀ d : ℕ} (h4 : 4 ∣ A) (hi : i < A / 4) (N : ℕ) :
    (∑ t ∈ Finset.range N, ((waveSlotLow A i (t₀ + t) : ℝ)⁻¹ ^ d - (waveSlotHigh A i (t₀ + t) : ℝ)⁻¹ ^ d)) ≤
      (waveSlotLow A i t₀ : ℝ)⁻¹ ^ d := by
  have hstep := Finset.sum_le_sum (s := Finset.range N) fun t _ => by
    have hlt : waveSlotHigh A i (t₀ + t) < waveSlotLow A i (t₀ + (t + 1)) := by
      simpa [Nat.add_assoc] using waveSlotHigh_lt_next_waveSlotLow (t := t₀ + t) h4 hi
    have hpos : (0 : ℝ) < (waveSlotHigh A i (t₀ + t) : ℝ) := by
      exact_mod_cast (waveSlotLow_pos A i (t₀ + t)).trans (le_of_lt (waveSlotLow_lt_waveSlotHigh h4 hi))
    have hinv := inv_anti₀ hpos (by exact_mod_cast le_of_lt hlt :
      (waveSlotHigh A i (t₀ + t) : ℝ) ≤ (waveSlotLow A i (t₀ + (t + 1)) : ℝ))
    show (waveSlotLow A i (t₀ + t) : ℝ)⁻¹ ^ d - (waveSlotHigh A i (t₀ + t) : ℝ)⁻¹ ^ d ≤
      (waveSlotLow A i (t₀ + t) : ℝ)⁻¹ ^ d - (waveSlotLow A i (t₀ + (t + 1)) : ℝ)⁻¹ ^ d
    linarith [pow_le_pow_left₀ (inv_nonneg.mpr (by positivity)) hinv d]
  rw [Finset.sum_range_sub' (fun t => (waveSlotLow A i (t₀ + t) : ℝ)⁻¹ ^ d) N, add_zero] at hstep
  linarith [pow_nonneg (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ (waveSlotLow A i (t₀ + N) : ℝ))) d]
private theorem waveSlotLow_inv_pow_le_stop {A i t₀ stop d : ℕ} (hstop : stop ≤ t₀ * A) :
    (waveSlotLow A i t₀ : ℝ)⁻¹ ^ d ≤ 1 / ((stop + 1 : ℝ) ^ d) := by
  rw [one_div, ← inv_pow]
  exact pow_le_pow_left₀ (inv_nonneg.mpr (by positivity))
    (inv_anti₀ (by positivity : (0 : ℝ) < (stop + 1 : ℝ))
      (by exact_mod_cast (show stop + 1 ≤ waveSlotLow A i t₀ by unfold waveSlotLow; linarith))) d
private theorem waveSignedRem_norm_sum_range_le_of_pair {k h A t₀ stop d : ℕ} {C : ℝ}
    (h4 : 4 ∣ A) (hC : 0 ≤ C) (hstop : stop ≤ t₀ * A)
    (hpair : ∀ i < A / 4, ∀ t : ℕ, |waveSignedRemPair k h A i (t₀ + t)| ≤
      C * ((waveSlotLow A i (t₀ + t) : ℝ)⁻¹ ^ d - (waveSlotHigh A i (t₀ + t) : ℝ)⁻¹ ^ d)) (N : ℕ) :
    (∑ t ∈ Finset.range N, ‖waveSignedRem k h A (t₀ + t)‖) ≤ C * ((A : ℝ) / 4) / ((stop + 1 : ℝ) ^ d) := by
  have hcast : ((A / 4 : ℕ) : ℝ) = (A : ℝ) / 4 := by
    rcases h4 with ⟨m, rfl⟩; rw [Nat.mul_div_cancel_left m (by norm_num : 0 < 4)]; push_cast; ring
  calc
    (∑ t ∈ Finset.range N, ‖waveSignedRem k h A (t₀ + t)‖)
        ≤ ∑ t ∈ Finset.range N, ∑ i ∈ Finset.range (A / 4), |waveSignedRemPair k h A i (t₀ + t)| :=
          Finset.sum_le_sum fun t _ => (norm_sum_le (Finset.range (A / 4))
            (fun i => waveSignedRemPair k h A i (t₀ + t))).trans_eq
            (Finset.sum_congr rfl fun _ _ => Real.norm_eq_abs _)
    _ = ∑ i ∈ Finset.range (A / 4), ∑ t ∈ Finset.range N, |waveSignedRemPair k h A i (t₀ + t)| := Finset.sum_comm
    _ ≤ ∑ _ ∈ Finset.range (A / 4), C * (1 / ((stop + 1 : ℝ) ^ d)) :=
          Finset.sum_le_sum fun i hi => (Finset.sum_le_sum fun t _ => hpair i (Finset.mem_range.mp hi) t).trans <| by
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left
              ((sum_range_waveSlot_inv_pow_diff_le h4 (Finset.mem_range.mp hi) N).trans
                (waveSlotLow_inv_pow_le_stop hstop)) hC
    _ = C * ((A : ℝ) / 4) / ((stop + 1 : ℝ) ^ d) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hcast]; ring
private theorem waveSignedRemPair_abs_le (k : ℕ) {h A i t : ℕ} (h4 : 4 ∣ A) (hi : i < A / 4) (hh : 1 ≤ h) :
    |waveSignedRemPair k h A i t| ≤
      (k.choose h : ℝ) * ((waveSlotLow A i t : ℝ)⁻¹ ^ (2 * h + 2) - (waveSlotHigh A i t : ℝ)⁻¹ ^ (2 * h + 2)) :=
  opposite_sign_taylorRem_pair_bound k hh (waveSlotLow_pos A i t) (waveSlotLow_lt_waveSlotHigh h4 hi)
    (chi4Nat_abs_le_one _) (by exact_mod_cast chi4Nat_waveSlotHigh_eq_neg (t := t) h4 hi)

theorem waveSignedRemPair_abs_sum_range_le (k : ℕ) {h A i t₀ stop : ℕ}
    (h4 : 4 ∣ A) (hi : i < A / 4) (hh : 1 ≤ h) (hstop : stop ≤ t₀ * A) (N : ℕ) :
    (∑ t ∈ Finset.range N, |waveSignedRemPair k h A i (t₀ + t)|) ≤
        (k.choose h : ℝ) * (waveSlotLow A i t₀ : ℝ)⁻¹ ^ (2 * h + 2) ∧
      (k.choose h : ℝ) * (waveSlotLow A i t₀ : ℝ)⁻¹ ^ (2 * h + 2) ≤
        (k.choose h : ℝ) / ((stop + 1 : ℝ) ^ (2 * h + 2)) :=
  ⟨(Finset.sum_le_sum fun _ _ => waveSignedRemPair_abs_le k h4 hi hh).trans <| by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_range_waveSlot_inv_pow_diff_le h4 hi N) (by positivity),
    by rw [← mul_one_div]; exact mul_le_mul_of_nonneg_left (waveSlotLow_inv_pow_le_stop hstop) (Nat.cast_nonneg _)⟩

theorem summable_norm_waveSignedRem (k : ℕ) {h A t₀ : ℕ} (h4 : 4 ∣ A) (hh : 1 ≤ h) :
    Summable (fun t : ℕ => ‖waveSignedRem k h A (t₀ + t)‖) :=
  summable_of_sum_range_le (fun _ => norm_nonneg _)
    (waveSignedRem_norm_sum_range_le_of_pair h4 (Nat.cast_nonneg _) (le_refl (t₀ * A))
      (fun _ hi _ => waveSignedRemPair_abs_le k h4 hi hh))

theorem run18_B2_catalan_infinite_tail_reflection_bound (k : ℕ) {h A t₀ stop : ℕ}
    (h4 : 4 ∣ A) (_ : 1 ≤ A) (hh : 1 ≤ h) (hstop : stop ≤ t₀ * A) :
    ‖∑' t : ℕ, waveSignedRem k h A (t₀ + t)‖ ≤
      (k.choose h : ℝ) * ((A : ℝ) / 4) / ((stop + 1 : ℝ) ^ (2 * h + 2)) :=
  (norm_tsum_le_tsum_norm (summable_norm_waveSignedRem k h4 hh)).trans
    (Real.tsum_le_of_sum_range_le (fun _ => norm_nonneg _)
      (waveSignedRem_norm_sum_range_le_of_pair h4 (Nat.cast_nonneg _) hstop
        (fun _ hi _ => waveSignedRemPair_abs_le k h4 hi hh)))

/-! ## Section 4: `h = 0` Extension (`4 * k ≤ (stop + 1) ^ 2`) -/

theorem hasDerivAt_mul_one_sub_pow_bounds {k : ℕ} (hk : 1 ≤ k)
    {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) ((4 * k : ℝ)⁻¹)) :
    HasDerivAt (fun w : ℝ => w * (1 - w) ^ k) ((1 - z) ^ (k - 1) * (1 - (k + 1 : ℝ) * z)) z ∧
      0 ≤ (1 - z) ^ (k - 1) * (1 - (k + 1 : ℝ) * z) ∧
      (1 - z) ^ (k - 1) * (1 - (k + 1 : ℝ) * z) ≤ 1 := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hk_pos : (0 : ℝ) < 4 * ((k' + 1 : ℕ) : ℝ) := by positivity
  have h4kz : 4 * ((k' + 1 : ℕ) : ℝ) * z ≤ 1 := by
    have hs := mul_le_mul_of_nonneg_left hz.2 (le_of_lt hk_pos); rwa [mul_inv_cancel₀ (ne_of_gt hk_pos)] at hs
  have hkz_le1 : (((k' + 1 : ℕ) + 1 : ℝ)) * z ≤ 1 :=
    (mul_le_mul_of_nonneg_right (by push_cast; linarith) hz.1).trans h4kz
  have hz_le1 : z ≤ 1 := by
    linarith [mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 4 * ((k' + 1 : ℕ) : ℝ) by push_cast; linarith) hz.1]
  have hlin_nn : 0 ≤ 1 - (((k' + 1 : ℕ) + 1 : ℝ)) * z := by linarith
  exact ⟨((hasDerivAt_id' z).fun_mul (hasDerivAt_fun_pow (hasDerivAt_one_sub z) (k' + 1))).congr_deriv
      (by rw [Nat.add_sub_cancel, pow_succ (1 - z) k']; push_cast; ring),
    mul_nonneg (pow_nonneg (by linarith) _) hlin_nn,
    (mul_le_mul_of_nonneg_right (pow_le_one₀ (by linarith) (by linarith [hz.1])) hlin_nn).trans
      (by linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ ((k' + 1 : ℕ) + 1 : ℝ)) hz.1])⟩

theorem opposite_sign_h0_pair_bound {k a b : ℕ} (hk : 1 ≤ k) (ha : 1 ≤ a) (hab : a < b)
    (hka : 4 * k ≤ a ^ 2) {s_a s_b : ℝ} (hsa : |s_a| ≤ 1) (hsb : s_b = -s_a) :
    |s_a * (a : ℝ)⁻¹ ^ 2 * (1 - (a : ℝ)⁻¹ ^ 2) ^ k +
        s_b * (b : ℝ)⁻¹ ^ 2 * (1 - (b : ℝ)⁻¹ ^ 2) ^ k| ≤ (a : ℝ)⁻¹ ^ 2 - (b : ℝ)⁻¹ ^ 2 := by
  obtain ⟨_, _, hba_le⟩ := inv_sq_mem_Icc_and_le ha hab
  have ha_ub : (a : ℝ)⁻¹ ^ 2 ≤ (4 * k : ℝ)⁻¹ := by
    rw [inv_pow]; exact inv_anti₀ (by exact_mod_cast (show 0 < 4 * k by linarith)) (by exact_mod_cast hka)
  have hbd := pair_diff_bounds
    (⟨sq_nonneg _, hba_le.trans ha_ub⟩ : (b : ℝ)⁻¹ ^ 2 ∈ Set.Icc (0 : ℝ) ((4 * k : ℝ)⁻¹))
    ⟨sq_nonneg _, ha_ub⟩ hba_le
    (fun _ hw => (hasDerivAt_mul_one_sub_pow_bounds hk hw).1) (fun w _ => hasDerivAt_id' w)
    (fun _ hw => (hasDerivAt_mul_one_sub_pow_bounds hk hw).2.1)
    (fun _ hw => (hasDerivAt_mul_one_sub_pow_bounds hk hw).2.2)
  simpa [mul_assoc] using abs_opposite_sign_pair_le hsa hsb hbd.1 hbd.2

private theorem waveSignedRemPair_h0_abs_le {k A t₀ stop : ℕ}
    (h4 : 4 ∣ A) (hk : 1 ≤ k) (hstop : stop ≤ t₀ * A) (hks : 4 * k ≤ (stop + 1) ^ 2)
    (i : ℕ) (hi : i < A / 4) (t : ℕ) :
    |waveSignedRemPair k 0 A i (t₀ + t)| ≤
      1 * ((waveSlotLow A i (t₀ + t) : ℝ)⁻¹ ^ 2 - (waveSlotHigh A i (t₀ + t) : ℝ)⁻¹ ^ 2) := by
  have hlow_ge : stop + 1 ≤ waveSlotLow A i (t₀ + t) := by
    unfold waveSlotLow; linarith [Nat.mul_le_mul_right A (Nat.le_add_right t₀ t)]
  unfold waveSignedRemPair; rw [taylorRem_zero_right, taylorRem_zero_right, one_mul]
  exact opposite_sign_h0_pair_bound hk (waveSlotLow_pos A i (t₀ + t))
    (waveSlotLow_lt_waveSlotHigh h4 hi) (hks.trans (Nat.pow_le_pow_left hlow_ge 2))
    (chi4Nat_abs_le_one _) (by exact_mod_cast chi4Nat_waveSlotHigh_eq_neg (t := t₀ + t) h4 hi)

theorem summable_norm_waveSignedRem_h0 {k A t₀ stop : ℕ}
    (h4 : 4 ∣ A) (hk : 1 ≤ k) (hstop : stop ≤ t₀ * A) (hks : 4 * k ≤ (stop + 1) ^ 2) :
    Summable (fun t : ℕ => ‖waveSignedRem k 0 A (t₀ + t)‖) :=
  summable_of_sum_range_le (fun _ => norm_nonneg _)
    (waveSignedRem_norm_sum_range_le_of_pair h4 zero_le_one hstop
      (waveSignedRemPair_h0_abs_le h4 hk hstop hks))

theorem run18_B2_h0_infinite_tail_reflection_bound {k A t₀ stop : ℕ}
    (h4 : 4 ∣ A) (_ : 1 ≤ A) (hk : 1 ≤ k) (hstop : stop ≤ t₀ * A) (hks : 4 * k ≤ (stop + 1) ^ 2) :
    ‖∑' t : ℕ, waveSignedRem k 0 A (t₀ + t)‖ ≤ ((A : ℝ) / 4) / ((stop + 1 : ℝ) ^ 2) := by
  simpa only [one_mul] using (norm_tsum_le_tsum_norm (summable_norm_waveSignedRem_h0 h4 hk hstop hks)).trans
    (Real.tsum_le_of_sum_range_le (fun _ => norm_nonneg _)
      (waveSignedRem_norm_sum_range_le_of_pair h4 zero_le_one hstop
        (waveSignedRemPair_h0_abs_le h4 hk hstop hks)))

theorem run18_B2_h0_infinite_tail_reflection_bound_mod4 {k t₀ stop : ℕ}
    (hk : 1 ≤ k) (hstop : stop ≤ t₀ * 4) (hks : 4 * k ≤ (stop + 1) ^ 2) :
    ‖∑' t : ℕ, waveSignedRem k 0 4 (t₀ + t)‖ ≤ 1 / ((stop + 1 : ℝ) ^ 2) := by
  simpa using run18_B2_h0_infinite_tail_reflection_bound (A := 4) (dvd_refl 4) (by norm_num) hk hstop hks

end

end ExactFlickerTheorem.RiemannHypothesis.Research.ChiralInfiniteTailReflectionAndTailBoundBridge

module

public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.GoldbachAnchoredCosetBisectionAndPeeledMiddleBridge

@[expose] public section

open scoped BigOperators

/-!
# `28-M3a` — Anchored Coset Bisection, Binary Head-Mask `R^2`, Local Variance & Peeled Middle Closure
Pure discrete `ℕ / ℤ / ℚ` `LAW-4` / `LAW-5` bridge (`0` continuous imports):
(1) `Run 38` `V3.3-GB-01` anchored prefix/tail phase-retention count, `4 ∣ D` chiral lock & nested-tile total variance (`6! → 13# → 17#` collapse `118.26×` on `W`, `639.22×` on `A_miss/P_low`);
(2) `Saito v6` binary head-mask exact `R^2 = W(S - C)/[C(S - W)] ∈ (0, 1]`, shrinkage monotonicity & Finset realization;
(3) `Saito v6–v8` `1 + (p - 1)^{-3}` local variance, `-(p - 1)^{-4}` adjacent cross-cov & `-(p - 1)^{-2}` unit paired-slot cov;
(4) `Saito v9` disjoint 3-way peeled first-owner partition & cubic middle-group 3-class closure (`470336 + 7572 + 723 = 478631`).
-/

-- SECTION 1: JESSE'S ANCHORED COSET BISECTION, CHIRAL LOCK & NESTED-TILE TOTAL VARIANCE

/-- Half-open window sums, period mass/balance, canonical mod-4 chirality sign, and nested-tile variance statistics. -/
def windowCount (f : ℕ → ℕ) (a L : ℕ) : ℕ := ∑ x ∈ Finset.Ico a (a + L), f x
def windowSigned (g : ℕ → ℤ) (a L : ℕ) : ℤ := ∑ x ∈ Finset.Ico a (a + L), g x
def periodMass (f : ℕ → ℕ) (A : ℕ) : ℕ := ∑ r ∈ Finset.range A, f r
def periodBalance (g : ℕ → ℤ) (D : ℕ) : ℤ := ∑ r ∈ Finset.range D, g r
def mod4ChiralSign (x : ℕ) : ℤ := if x % 4 = 1 then 1 else if x % 4 = 3 then -1 else 0
def coarseTileMean {ι κ : Type*} (J : Finset κ) (x : ι → κ → ℚ) (i : ι) : ℚ := (∑ j ∈ J, x i j) / (J.card : ℚ)
def nestedGlobalMean {ι κ : Type*} (I : Finset ι) (J : Finset κ) (x : ι → κ → ℚ) : ℚ := (∑ i ∈ I, ∑ j ∈ J, x i j) / ((I.card : ℚ) * (J.card : ℚ))
def nestedVarTotal {ι κ : Type*} (I : Finset ι) (J : Finset κ) (x : ι → κ → ℚ) : ℚ := (∑ i ∈ I, ∑ j ∈ J, (x i j - nestedGlobalMean I J x) ^ 2) / ((I.card : ℚ) * (J.card : ℚ))
def nestedVarBetween {ι κ : Type*} (I : Finset ι) (J : Finset κ) (x : ι → κ → ℚ) : ℚ := (∑ i ∈ I, (coarseTileMean J x i - nestedGlobalMean I J x) ^ 2) / (I.card : ℚ)
def nestedMeanVarWithin {ι κ : Type*} (I : Finset ι) (J : Finset κ) (x : ι → κ → ℚ) : ℚ := (∑ i ∈ I, (∑ j ∈ J, (x i j - coarseTileMean J x i) ^ 2) / (J.card : ℚ)) / (I.card : ℚ)

private theorem periodic_add_mul {M : Type*} {f : ℕ → M} {A : ℕ} (hper : ∀ x, f (x + A) = f x) (x k : ℕ) : f (x + k * A) = f x := by
  induction k with
  | zero => simp
  | succ k ih => rw [show x + (k + 1) * A = (x + k * A) + A by ring, hper, ih]

private theorem sum_Ico_mul_period {M : Type*} [AddCommMonoid M] {f : ℕ → M} {A : ℕ}
    (hper : ∀ x, f (x + A) = f x) (b t : ℕ) : ∑ x ∈ Finset.Ico b (b + t * A), f x = t • ∑ r ∈ Finset.range A, f r := by
  have hmod : ∀ x, f x = f (x % A) := fun x => by
    have hx : x % A + (x / A) * A = x := by simpa only [Nat.mul_comm] using Nat.mod_add_div x A
    have hstep := periodic_add_mul hper (x % A) (x / A); rw [hx] at hstep; exact hstep
  have hfull : ∀ c, ∑ x ∈ Finset.Ico c (c + A), f x = ∑ r ∈ Finset.range A, f r := fun c =>
    calc ∑ x ∈ Finset.Ico c (c + A), f x = ∑ x ∈ Finset.Ico c (c + A), f (x % A) := Finset.sum_congr rfl fun x _ => hmod x
      _ = ∑ r ∈ (Finset.Ico c (c + A)).image (· % A), f r := (Finset.sum_image (f := f) (Nat.mod_injOn_Ico c A)).symm
      _ = ∑ r ∈ Finset.range A, f r := by rw [Nat.image_Ico_mod c A]
  induction t with
  | zero => simp
  | succ t ih =>
    have hle1 : b ≤ b + t * A := Nat.le_add_right b (t * A)
    have hle2 : b + t * A ≤ b + (t + 1) * A := by rw [show b + (t + 1) * A = b + t * A + A by ring]; exact Nat.le_add_right _ _
    rw [← Finset.sum_Ico_consecutive f hle1 hle2, ih, show b + (t + 1) * A = b + t * A + A by ring, hfull (b + t * A), succ_nsmul]

private theorem anchored_phase_retention_addMonoid {M : Type*} [AddCommMonoid M] {f : ℕ → M} {A : ℕ}
    (hper : ∀ x, f (x + A) = f x) (a H t r : ℕ) :
    ∑ x ∈ Finset.Ico a (a + (H + t * A + r)), f x =
      (∑ x ∈ Finset.Ico a (a + H), f x) + t • (∑ s ∈ Finset.range A, f s) + (∑ x ∈ Finset.Ico (a + H) (a + H + r), f x) := by
  have hle1 : a ≤ a + H := Nat.le_add_right a H; have hle2 : a + H ≤ a + H + t * A := Nat.le_add_right _ _; have hle3 : a + H + t * A ≤ a + H + t * A + r := Nat.le_add_right _ _
  have hshift : ∑ x ∈ Finset.Ico (a + H + t * A) (a + H + t * A + r), f x = ∑ x ∈ Finset.Ico (a + H) (a + H + r), f x :=
    calc ∑ x ∈ Finset.Ico (a + H + t * A) (a + H + t * A + r), f x
        = ∑ x ∈ Finset.Ico (a + H + t * A) ((a + H + r) + t * A), f x := by rw [show a + H + t * A + r = (a + H + r) + t * A by ring]
      _ = ∑ x ∈ Finset.Ico (a + H) (a + H + r), f (x + t * A) := (Finset.sum_Ico_add' f (a + H) (a + H + r) (t * A)).symm
      _ = ∑ x ∈ Finset.Ico (a + H) (a + H + r), f x := Finset.sum_congr rfl fun x _ => periodic_add_mul hper x t
  rw [show a + (H + t * A + r) = a + H + t * A + r by ring, ← Finset.sum_Ico_consecutive f (le_trans hle1 hle2) hle3,
    ← Finset.sum_Ico_consecutive f hle1 hle2, sum_Ico_mul_period hper (a + H) t, hshift]

private theorem sum_sq_orthogonal_split {κ R : Type*} [CommRing R] (J : Finset κ) (f : κ → R) (c μ : R) (hz : ∑ j ∈ J, (f j - c) = 0) :
    ∑ j ∈ J, (f j - μ) ^ 2 = (J.card : R) * (c - μ) ^ 2 + ∑ j ∈ J, (f j - c) ^ 2 := by
  have hexp : ∑ j ∈ J, (f j - μ) ^ 2 = ∑ j ∈ J, (((f j - c) ^ 2 + 2 * (c - μ) * (f j - c)) + (c - μ) ^ 2) := Finset.sum_congr rfl fun _ _ => by ring
  rw [hexp, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hz, mul_zero, add_zero, Finset.sum_const, nsmul_eq_mul, add_comm]

/-- **1. Jesse's Anchored Coset Bisection Exact Phase-Retention Count (`Run 38` `V3.3-GB-01`):** -/
theorem anchored_phase_retention_count {f : ℕ → ℕ} {A : ℕ} (hper : ∀ x, f (x + A) = f x) (a H t r : ℕ) :
    windowCount f a (H + t * A + r) = windowCount f a H + t * periodMass f A + windowCount f (a + H) r := by
  have h := anchored_phase_retention_addMonoid hper a H t r; rw [Nat.nsmul_eq_mul] at h; exact h

/-- **2. Anchored Coset Bisection Euclidean Form (`0 < A`, `H ≤ L`):** -/
theorem anchored_phase_retention_count_of_ge {f : ℕ → ℕ} {A : ℕ} (hA : 0 < A) (hper : ∀ x, f (x + A) = f x) {a H L : ℕ} (hHL : H ≤ L) :
    windowCount f a L = windowCount f a H + ((L - H) / A) * periodMass f A + windowCount f (a + H) ((L - H) % A) ∧ (L - H) % A < A := by
  have hL : H + ((L - H) / A) * A + (L - H) % A = L := by have := Nat.div_add_mod (L - H) A; have := Nat.add_sub_of_le hHL; linarith [mul_comm A ((L - H) / A)]
  have hret := anchored_phase_retention_count hper a H ((L - H) / A) ((L - H) % A); rw [hL] at hret; exact ⟨hret, Nat.mod_lt (L - H) hA⟩

/-- **3. Anchored Chiral-Locked Balance Retention (`Run 38` `V3.3-GB-01`):** -/
theorem anchored_chiral_balance_retention {g : ℕ → ℤ} {D : ℕ} (hper : ∀ x, g (x + D) = g x) (hbal : periodBalance g D = 0) (a H t r : ℕ) :
    windowSigned g a (H + t * D + r) = windowSigned g a H + windowSigned g (a + H) r := by
  have h := anchored_phase_retention_addMonoid hper a H t r
  change windowSigned g a (H + t * D + r) = windowSigned g a H + t • periodBalance g D + windowSigned g (a + H) r at h
  rw [hbal, nsmul_eq_mul, mul_zero, add_zero] at h; exact h

/-- **4. Mod-4 Chirality Lock for `4 ∣ D` (`6! = 720`, `2·13# = 60,060`, `2·17# = 1,021,020`):** -/
theorem mod4ChiralSign_periodic_and_balanced {D : ℕ} (h4 : 4 ∣ D) :
    (∀ x, mod4ChiralSign (x + D) = mod4ChiralSign x) ∧ periodBalance mod4ChiralSign D = 0 ∧
      (∀ a H t r, windowSigned mod4ChiralSign a (H + t * D + r) = windowSigned mod4ChiralSign a H + windowSigned mod4ChiralSign (a + H) r) := by
  rcases h4 with ⟨m, rfl⟩
  have hper4 : ∀ x, mod4ChiralSign (x + 4) = mod4ChiralSign x := fun x => by unfold mod4ChiralSign; rw [Nat.add_mod_right]
  have hperD : ∀ x, mod4ChiralSign (x + 4 * m) = mod4ChiralSign x := fun x => by rw [mul_comm 4 m]; exact periodic_add_mul hper4 x m
  have hbal4 : ∑ r ∈ Finset.range 4, mod4ChiralSign r = 0 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    simp only [Finset.range_zero, Finset.sum_empty, mod4ChiralSign]; norm_num
  have hbalD : periodBalance mod4ChiralSign (4 * m) = 0 := by
    have hmul := sum_Ico_mul_period hper4 0 m; rw [zero_add, Nat.Ico_zero_eq_range, mul_comm m 4, hbal4, nsmul_eq_mul, mul_zero] at hmul; exact hmul
  exact ⟨hperD, hbalD, anchored_chiral_balance_retention hperD hbalD⟩

/-- **5. Pure-`ℤ` Denominator-Free Nested-Tile Law of Total Variance:** -/
theorem nested_tile_total_variance_int {ι κ : Type*} (I : Finset ι) (J : Finset κ) (x : ι → κ → ℤ) :
    let k : ℤ := (I.card : ℤ); let m : ℤ := (J.card : ℤ); let S : ι → ℤ := fun i => ∑ j ∈ J, x i j; let Stot : ℤ := ∑ i ∈ I, S i
    ∑ i ∈ I, ∑ j ∈ J, (k * m * x i j - Stot) ^ 2 = m * (∑ i ∈ I, (k * S i - Stot) ^ 2) + k ^ 2 * (∑ i ∈ I, ∑ j ∈ J, (m * x i j - S i) ^ 2) := by
  dsimp only
  have hinner : ∀ i : ι, ∑ j ∈ J, ((I.card : ℤ) * (J.card : ℤ) * x i j - ∑ a ∈ I, ∑ b ∈ J, x a b) ^ 2 =
      (J.card : ℤ) * ((I.card : ℤ) * (∑ b ∈ J, x i b) - ∑ a ∈ I, ∑ b ∈ J, x a b) ^ 2 + (I.card : ℤ) ^ 2 * ∑ j ∈ J, ((J.card : ℤ) * x i j - ∑ b ∈ J, x i b) ^ 2 := fun i => by
    have hz : ∑ j ∈ J, ((I.card : ℤ) * (J.card : ℤ) * x i j - (I.card : ℤ) * ∑ b ∈ J, x i b) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
    rw [sum_sq_orthogonal_split J (fun j => (I.card : ℤ) * (J.card : ℤ) * x i j) ((I.card : ℤ) * ∑ b ∈ J, x i b) _ hz,
      Finset.sum_congr rfl fun j _ => (show ((I.card : ℤ) * (J.card : ℤ) * x i j - (I.card : ℤ) * ∑ b ∈ J, x i b) ^ 2 = (I.card : ℤ) ^ 2 * ((J.card : ℤ) * x i j - ∑ b ∈ J, x i b) ^ 2 by ring), ← Finset.mul_sum]
  rw [Finset.sum_congr rfl fun i _ => hinner i, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

/-- **6. Pure-`ℚ` Nested-Tile Law of Total Variance & `CV^2` Contraction (`Run 38` `V3.3-GB-01`):** -/
theorem nested_tile_law_of_total_variance {ι κ : Type*} (I : Finset ι) (J : Finset κ) (hI : I.Nonempty) (hJ : J.Nonempty) (x : ι → κ → ℚ) :
    nestedVarTotal I J x = nestedVarBetween I J x + nestedMeanVarWithin I J x ∧
    (0 ≤ nestedVarBetween I J x ∧ 0 ≤ nestedMeanVarWithin I J x ∧ nestedVarBetween I J x ≤ nestedVarTotal I J x) ∧
    (nestedGlobalMean I J x ≠ 0 →
      nestedVarTotal I J x / (nestedGlobalMean I J x) ^ 2 = nestedVarBetween I J x / (nestedGlobalMean I J x) ^ 2 + nestedMeanVarWithin I J x / (nestedGlobalMean I J x) ^ 2 ∧
      nestedVarBetween I J x / (nestedGlobalMean I J x) ^ 2 ≤ nestedVarTotal I J x / (nestedGlobalMean I J x) ^ 2) := by
  have hIpos : (0 : ℚ) < (I.card : ℚ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hI); have hJpos : (0 : ℚ) < (J.card : ℚ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hJ)
  have hIne : (I.card : ℚ) ≠ 0 := ne_of_gt hIpos; have hJne : (J.card : ℚ) ≠ 0 := ne_of_gt hJpos
  have hsum_sq : ∑ i ∈ I, ∑ j ∈ J, (x i j - nestedGlobalMean I J x) ^ 2 =
      (J.card : ℚ) * (∑ i ∈ I, (coarseTileMean J x i - nestedGlobalMean I J x) ^ 2) + ∑ i ∈ I, ∑ j ∈ J, (x i j - coarseTileMean J x i) ^ 2 := by
    rw [Finset.sum_congr rfl fun i _ => sum_sq_orthogonal_split J (x i) (coarseTileMean J x i) (nestedGlobalMean I J x)
      (by rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; unfold coarseTileMean; field_simp [hJne]; ring), Finset.sum_add_distrib, ← Finset.mul_sum]
  have hvar : nestedVarTotal I J x = nestedVarBetween I J x + nestedMeanVarWithin I J x := by
    unfold nestedVarTotal nestedVarBetween nestedMeanVarWithin; rw [← Finset.sum_div, hsum_sq]; field_simp [hIne, hJne]
  have hbet_nn : 0 ≤ nestedVarBetween I J x := div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hIpos.le
  have hwin_nn : 0 ≤ nestedMeanVarWithin I J x := div_nonneg (Finset.sum_nonneg fun _ _ => div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hJpos.le) hIpos.le
  refine ⟨hvar, ⟨hbet_nn, hwin_nn, by linarith⟩, fun hμ => ?_⟩
  have hμ2 : 0 < (nestedGlobalMean I J x) ^ 2 := by rcases lt_or_gt_of_ne hμ with h | h <;> nlinarith
  have hdiv_nn : 0 ≤ nestedMeanVarWithin I J x / (nestedGlobalMean I J x) ^ 2 := div_nonneg hwin_nn hμ2.le
  exact ⟨by rw [hvar, add_div], by rw [hvar, add_div]; linarith⟩

-- SECTION 2: BINARY HEAD-MASK EXACT `R^2` IDENTITY (`Saito v6` `COSET_VARIANCE.md`)

/-- Binary head-mask variance-explained fraction `R^2 = W(S - C)/[C(S - W)]`, binary indicator & mask predictor. -/
def binaryHeadMaskR2 (S C W : ℚ) : ℚ := W * (S - C) / (C * (S - W))
def binaryIndQ {α : Type*} [DecidableEq α] (P : Finset α) (x : α) : ℚ := if x ∈ P then 1 else 0
def headMaskPredQ {α : Type*} [DecidableEq α] (M P : Finset α) (x : α) : ℚ := if x ∈ M then (P.card : ℚ) / (M.card : ℚ) else 0

private theorem sum_split_const {α : Type*} [DecidableEq α] {A B : Finset α} (hAB : A ⊆ B) (f : α → ℚ) (c₁ c₂ : ℚ)
    (h1 : ∀ x ∈ A, f x = c₁) (h2 : ∀ x ∈ B \ A, f x = c₂) : ∑ x ∈ B, f x = (A.card : ℚ) * c₁ + ((B.card : ℚ) - (A.card : ℚ)) * c₂ :=
  calc ∑ x ∈ B, f x = ∑ x ∈ A ∪ B \ A, f x := by rw [Finset.union_sdiff_of_subset hAB]
    _ = (∑ x ∈ A, f x) + ∑ x ∈ B \ A, f x := Finset.sum_union Finset.disjoint_sdiff
    _ = (A.card : ℚ) * c₁ + ((B.card : ℚ) - (A.card : ℚ)) * c₂ := by
      rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_const, Finset.sum_const,
        nsmul_eq_mul, nsmul_eq_mul, Finset.card_sdiff_of_subset hAB, Nat.cast_sub (Finset.card_le_card hAB)]

/-- **7. Pure-`ℚ` Binary Head-Mask Exact `R^2` Identity, Bounds & Shrinkage Monotonicity (`Saito v6`):** -/
theorem binary_head_mask_r2_exact_and_monotone {S C W : ℚ} (hW : 0 < W) (hWC : W ≤ C) (hCS : C < S) :
    let SST := W * (1 - W / S) ^ 2 + (S - W) * (W / S) ^ 2; let SSR := C * (W / C - W / S) ^ 2 + (S - C) * (W / S) ^ 2
    let SSE := W * (1 - W / C) ^ 2 + (C - W) * (W / C) ^ 2
    (SST = W * (S - W) / S ∧ SSR = W ^ 2 * (S - C) / (C * S) ∧ SSE = W * (C - W) / C) ∧
    (SST = SSR + SSE ∧ SSR / SST = binaryHeadMaskR2 S C W ∧ 1 - SSE / SST = binaryHeadMaskR2 S C W) ∧
    (0 < binaryHeadMaskR2 S C W ∧ binaryHeadMaskR2 S C W ≤ 1 ∧ 1 - binaryHeadMaskR2 S C W = S * (C - W) / (C * (S - W))) ∧
    (∀ C₂ : ℚ, W ≤ C₂ → C₂ < C → binaryHeadMaskR2 S C₂ W - binaryHeadMaskR2 S C W = W * S * (C - C₂) / (C * C₂ * (S - W)) ∧ binaryHeadMaskR2 S C W < binaryHeadMaskR2 S C₂ W) := by
  dsimp only
  have hS : 0 < S := (by linarith); have hC : 0 < C := (by linarith); have hSW : 0 < S - W := (by linarith)
  have hSne : S ≠ 0 := ne_of_gt hS; have hCne : C ≠ 0 := ne_of_gt hC; have hWne : W ≠ 0 := ne_of_gt hW; have hSWne : S - W ≠ 0 := ne_of_gt hSW
  have hSST : W * (1 - W / S) ^ 2 + (S - W) * (W / S) ^ 2 = W * (S - W) / S := by field_simp [hSne]; ring
  have hSSR : C * (W / C - W / S) ^ 2 + (S - C) * (W / S) ^ 2 = W ^ 2 * (S - C) / (C * S) := by field_simp [hCne, hSne]; ring
  have hSSE : W * (1 - W / C) ^ 2 + (C - W) * (W / C) ^ 2 = W * (C - W) / C := by field_simp [hCne]; ring
  have h1sub : 1 - binaryHeadMaskR2 S C W = S * (C - W) / (C * (S - W)) := by unfold binaryHeadMaskR2; field_simp [hCne, hSWne]; ring
  have hR2_le1 : binaryHeadMaskR2 S C W ≤ 1 := by
    have : 0 ≤ 1 - binaryHeadMaskR2 S C W := by rw [h1sub]; exact div_nonneg (mul_nonneg hS.le (by linarith : 0 ≤ C - W)) (mul_pos hC hSW).le
    linarith
  refine ⟨⟨hSST, hSSR, hSSE⟩, ⟨by rw [hSST, hSSR, hSSE]; field_simp [hCne, hSne]; ring,
    by rw [hSST, hSSR]; unfold binaryHeadMaskR2; field_simp [hCne, hSne, hWne, hSWne],
    by rw [hSST, hSSE]; unfold binaryHeadMaskR2; field_simp [hCne, hSne, hWne, hSWne]; ring⟩,
    ⟨div_pos (mul_pos hW (by linarith : 0 < S - C)) (mul_pos hC hSW), hR2_le1, h1sub⟩, fun C₂ hWC₂ hC₂C => ?_⟩
  have hC₂ : 0 < C₂ := (by linarith); have hC₂ne : C₂ ≠ 0 := ne_of_gt hC₂
  have hdiff : binaryHeadMaskR2 S C₂ W - binaryHeadMaskR2 S C W = W * S * (C - C₂) / (C * C₂ * (S - W)) := by unfold binaryHeadMaskR2; field_simp [hCne, hC₂ne, hSWne]; ring
  have hpos : 0 < W * S * (C - C₂) / (C * C₂ * (S - W)) := div_pos (mul_pos (mul_pos hW hS) (by linarith : 0 < C - C₂)) (mul_pos (mul_pos hC hC₂) hSW)
  exact ⟨hdiff, by linarith⟩

/-- **8. Finset Carrier Realization of Binary Head-Mask `R^2` (`P ⊆ M ⊆ Ω`):** -/
theorem binary_head_mask_finset_r2_identity {α : Type*} [DecidableEq α] {Ω M P : Finset α}
    (hP : P ⊆ M) (hM : M ⊆ Ω) (hW : 0 < P.card) (hCS : M.card < Ω.card) :
    let S : ℚ := (Ω.card : ℚ); let C : ℚ := (M.card : ℚ); let W : ℚ := (P.card : ℚ); let μ : ℚ := W / S
    let SST := ∑ x ∈ Ω, (binaryIndQ P x - μ) ^ 2; let SSR := ∑ x ∈ Ω, (headMaskPredQ M P x - μ) ^ 2; let SSE := ∑ x ∈ Ω, (binaryIndQ P x - headMaskPredQ M P x) ^ 2
    SST = W * (S - W) / S ∧ SSR = W ^ 2 * (S - C) / (C * S) ∧ SSE = W * (C - W) / C ∧ SSR / SST = binaryHeadMaskR2 S C W ∧ 1 - SSE / SST = binaryHeadMaskR2 S C W := by
  dsimp only
  have halg := binary_head_mask_r2_exact_and_monotone (Nat.cast_pos.mpr hW) (Nat.cast_le.mpr (Finset.card_le_card hP)) (Nat.cast_lt.mpr hCS)
  have hSST : ∑ x ∈ Ω, (binaryIndQ P x - (P.card : ℚ) / (Ω.card : ℚ)) ^ 2 = (P.card : ℚ) * (1 - (P.card : ℚ) / (Ω.card : ℚ)) ^ 2 + ((Ω.card : ℚ) - (P.card : ℚ)) * ((P.card : ℚ) / (Ω.card : ℚ)) ^ 2 :=
    sum_split_const (hP.trans hM) _ _ _ (fun x hx => by simp only [binaryIndQ, hx, ↓reduceIte]) (fun x hx => by have hnp := (Finset.mem_sdiff.mp hx).2; simp only [binaryIndQ, hnp, ↓reduceIte]; ring)
  have hSSR : ∑ x ∈ Ω, (headMaskPredQ M P x - (P.card : ℚ) / (Ω.card : ℚ)) ^ 2 = (M.card : ℚ) * ((P.card : ℚ) / (M.card : ℚ) - (P.card : ℚ) / (Ω.card : ℚ)) ^ 2 + ((Ω.card : ℚ) - (M.card : ℚ)) * ((P.card : ℚ) / (Ω.card : ℚ)) ^ 2 :=
    sum_split_const hM _ _ _ (fun x hx => by simp only [headMaskPredQ, hx, ↓reduceIte]) (fun x hx => by have hnm := (Finset.mem_sdiff.mp hx).2; simp only [headMaskPredQ, hnm, ↓reduceIte]; ring)
  have hSSE : ∑ x ∈ Ω, (binaryIndQ P x - headMaskPredQ M P x) ^ 2 = (P.card : ℚ) * (1 - (P.card : ℚ) / (M.card : ℚ)) ^ 2 + ((M.card : ℚ) - (P.card : ℚ)) * ((P.card : ℚ) / (M.card : ℚ)) ^ 2 := by
    have h0 : ∑ x ∈ Ω \ M, (binaryIndQ P x - headMaskPredQ M P x) ^ 2 = 0 :=
      Finset.sum_eq_zero fun x hx => by have hnm := (Finset.mem_sdiff.mp hx).2; have hnp : x ∉ P := fun hp => hnm (hP hp); simp only [binaryIndQ, headMaskPredQ, hnm, hnp, ↓reduceIte]; ring
    rw [← Finset.union_sdiff_of_subset hM, Finset.sum_union Finset.disjoint_sdiff, h0, add_zero]
    exact sum_split_const hP _ _ _ (fun x hx => by have hm := hP hx; simp only [binaryIndQ, headMaskPredQ, hx, hm, ↓reduceIte])
      (fun x hx => by have hm := (Finset.mem_sdiff.mp hx).1; have hnp := (Finset.mem_sdiff.mp hx).2; simp only [binaryIndQ, headMaskPredQ, hm, hnp, ↓reduceIte]; ring)
  rw [hSST, hSSR, hSSE]
  exact ⟨halg.1.1, halg.1.2.1, halg.1.2.2, halg.2.1.2.1, halg.2.1.2.2⟩

-- SECTION 3: SAITO `v6–v8` `1 + (p - 1)^{-3}` LOCAL VARIANCE & NEGATIVE CROSS-COVARIANCE

/-- Saito `v6–v8` local singular multipliers, variance/adjacent factors, and singleton unit hit indicator. -/
def localSingularHitQ (p : ℚ) : ℚ := p / (p - 1)
def localSingularMissQ (p : ℚ) : ℚ := p * (p - 2) / (p - 1) ^ 2
def localPrimeVarFactorQ (p : ℚ) : ℚ := 1 + 1 / (p - 1) ^ 3
def localAdjacentCrossFactorQ (p : ℚ) : ℚ := 1 - 1 / (p - 1) ^ 4
def unitHitInd {α : Type*} [DecidableEq α] (c u : α) : ℚ := if u = c then 1 else 0

/-- **9. Saito `v6–v8` Local Prime-`p` `1 + (p - 1)^{-3}` Variance & `-(p - 1)^{-4}` Cross-Covariance:** -/
theorem saito_local_prime_variance_and_adjacent_cov {p : ℚ} (hp : 3 ≤ p) :
    let zh := localSingularHitQ p; let zm := localSingularMissQ p
    let m1 := (1 / p) * zh + ((p - 1) / p) * zm; let m2 := (1 / p) * zh ^ 2 + ((p - 1) / p) * zm ^ 2
    let m12 := (1 / p) * (zh * zm) + (1 / p) * (zm * zh) + ((p - 2) / p) * zm ^ 2
    m1 = 1 ∧ m2 = localPrimeVarFactorQ p ∧ 1 < localPrimeVarFactorQ p ∧ m2 - m1 ^ 2 = 1 / (p - 1) ^ 3 ∧
    0 < m2 - m1 ^ 2 ∧ m12 = localAdjacentCrossFactorQ p ∧ m12 - m1 * m1 = -(1 / (p - 1) ^ 4) ∧ m12 - m1 * m1 < 0 := by
  dsimp only
  have hp0 : p ≠ 0 := (by linarith); have hp1_pos : (0 : ℚ) < p - 1 := (by linarith); have hp1 : p - 1 ≠ 0 := ne_of_gt hp1_pos
  have hvar_pos : (0 : ℚ) < 1 / (p - 1) ^ 3 := div_pos zero_lt_one (pow_pos hp1_pos 3); have hcov_pos : (0 : ℚ) < 1 / (p - 1) ^ 4 := div_pos zero_lt_one (pow_pos hp1_pos 4)
  have hm1 : (1 / p) * localSingularHitQ p + ((p - 1) / p) * localSingularMissQ p = 1 := by unfold localSingularHitQ localSingularMissQ; field_simp [hp0, hp1]; ring
  have hm2 : (1 / p) * (localSingularHitQ p) ^ 2 + ((p - 1) / p) * (localSingularMissQ p) ^ 2 = localPrimeVarFactorQ p := by unfold localSingularHitQ localSingularMissQ localPrimeVarFactorQ; field_simp [hp0, hp1]; ring
  have hm12 : (1 / p) * (localSingularHitQ p * localSingularMissQ p) + (1 / p) * (localSingularMissQ p * localSingularHitQ p) + ((p - 2) / p) * (localSingularMissQ p) ^ 2 = localAdjacentCrossFactorQ p := by unfold localSingularHitQ localSingularMissQ localAdjacentCrossFactorQ; field_simp [hp0, hp1]; ring
  refine ⟨hm1, hm2, by unfold localPrimeVarFactorQ; linarith, by rw [hm1, hm2]; unfold localPrimeVarFactorQ; ring,
    by rw [hm1, hm2]; unfold localPrimeVarFactorQ; linarith, hm12, by rw [hm1, hm12]; unfold localAdjacentCrossFactorQ; ring, by rw [hm1, hm12]; unfold localAdjacentCrossFactorQ; linarith⟩

private theorem unit_indicator_var {α : Type*} [DecidableEq α] {U : Finset α} {p : ℕ} (hp : 3 ≤ p) (hU : U.card = p - 1) {c : α} (hc : c ∈ U) :
    (∑ u ∈ U, (unitHitInd c u - 1 / ((p : ℚ) - 1)) ^ 2) / ((p : ℚ) - 1) = ((p : ℚ) - 2) / ((p : ℚ) - 1) ^ 2 := by
  have hpQ : (3 : ℚ) ≤ (p : ℚ) := (by exact_mod_cast hp)
  set d : ℚ := (p : ℚ) - 1
  have hd_ne : d ≠ 0 := (by dsimp only [d]; linarith)
  have hUcard : (U.card : ℚ) = d := by dsimp only [d]; rw [hU, Nat.cast_sub (by linarith : 1 ≤ p), Nat.cast_one]
  have hS : ∑ u ∈ U, unitHitInd c u = 1 := by unfold unitHitInd; exact Finset.sum_ite_eq_of_mem' U c (fun _ => (1 : ℚ)) hc
  have hSq : ∑ u ∈ U, unitHitInd c u ^ 2 = 1 := (Finset.sum_congr rfl fun u _ => show unitHitInd c u ^ 2 = unitHitInd c u by unfold unitHitInd; by_cases h : u = c <;> simp [h]).trans hS
  have hexp : ∑ u ∈ U, (unitHitInd c u - 1 / d) ^ 2 = ∑ u ∈ U, ((unitHitInd c u ^ 2 - (2 / d) * unitHitInd c u) + (1 / d) ^ 2) := Finset.sum_congr rfl fun _ _ => by ring
  rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, hSq, ← Finset.mul_sum, hS, Finset.sum_const, nsmul_eq_mul, hUcard]
  field_simp [hd_ne]; ring

/-- **10. Bilateral Paired-Slot Negative Cross-Covariance on `(p - 1)` Units (`Saito v6–v8`):** -/
theorem bilateral_paired_slot_negative_cross_covariance {α : Type*} [DecidableEq α] {U : Finset α} {p : ℕ}
    (hp : 3 ≤ p) (hU : U.card = p - 1) {c₁ c₂ : α} (hc1 : c₁ ∈ U) (hc2 : c₂ ∈ U) (hne : c₁ ≠ c₂) :
    let d : ℚ := (p : ℚ) - 1; let μ₁ : ℚ := (∑ u ∈ U, unitHitInd c₁ u) / d; let μ₂ : ℚ := (∑ u ∈ U, unitHitInd c₂ u) / d
    let cov12 : ℚ := (∑ u ∈ U, (unitHitInd c₁ u - μ₁) * (unitHitInd c₂ u - μ₂)) / d
    let var1 : ℚ := (∑ u ∈ U, (unitHitInd c₁ u - μ₁) ^ 2) / d; let var2 : ℚ := (∑ u ∈ U, (unitHitInd c₂ u - μ₂) ^ 2) / d
    let varSum : ℚ := (∑ u ∈ U, ((unitHitInd c₁ u + unitHitInd c₂ u) - (μ₁ + μ₂)) ^ 2) / d
    μ₁ = 1 / d ∧ μ₂ = 1 / d ∧ cov12 = -(1 / d ^ 2) ∧ cov12 < 0 ∧ var1 = ((p : ℚ) - 2) / d ^ 2 ∧ var2 = ((p : ℚ) - 2) / d ^ 2 ∧
    varSum = var1 + var2 + 2 * cov12 ∧ varSum < var1 + var2 ∧
    (∀ a b v c : ℚ, 0 < a → 0 < b → c < v → v - (v * (a ^ 2 + b ^ 2) + 2 * a * b * c) / (a + b) ^ 2 = 2 * a * b * (v - c) / (a + b) ^ 2 ∧ (v * (a ^ 2 + b ^ 2) + 2 * a * b * c) / (a + b) ^ 2 < v) := by
  dsimp only
  have hpQ : (3 : ℚ) ≤ (p : ℚ) := (by exact_mod_cast hp)
  set d : ℚ := (p : ℚ) - 1
  have hd_pos : (0 : ℚ) < d := (by dsimp only [d]; linarith); have hd_ne : d ≠ 0 := ne_of_gt hd_pos
  have hUcard : (U.card : ℚ) = d := by dsimp only [d]; rw [hU, Nat.cast_sub (by linarith : 1 ≤ p), Nat.cast_one]
  have hS1 : ∑ u ∈ U, unitHitInd c₁ u = 1 := by unfold unitHitInd; exact Finset.sum_ite_eq_of_mem' U c₁ (fun _ => (1 : ℚ)) hc1
  have hS2 : ∑ u ∈ U, unitHitInd c₂ u = 1 := by unfold unitHitInd; exact Finset.sum_ite_eq_of_mem' U c₂ (fun _ => (1 : ℚ)) hc2
  have hS12 : ∑ u ∈ U, unitHitInd c₁ u * unitHitInd c₂ u = 0 :=
    Finset.sum_eq_zero fun u _ => by unfold unitHitInd; exact if h1 : u = c₁ then (by subst h1; simp [hne]) else (by simp [h1])
  have hcov : (∑ u ∈ U, (unitHitInd c₁ u - 1 / d) * (unitHitInd c₂ u - 1 / d)) / d = -(1 / d ^ 2) := by
    have hexp : ∑ u ∈ U, (unitHitInd c₁ u - 1 / d) * (unitHitInd c₂ u - 1 / d) = ∑ u ∈ U, ((unitHitInd c₁ u * unitHitInd c₂ u - (1 / d) * unitHitInd c₁ u) - (1 / d) * unitHitInd c₂ u + (1 / d) ^ 2) := Finset.sum_congr rfl fun _ _ => by ring
    rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hS12, ← Finset.mul_sum, ← Finset.mul_sum, hS1, hS2, Finset.sum_const, nsmul_eq_mul, hUcard]
    field_simp [hd_ne]; ring
  have hcov_neg : -(1 / d ^ 2) < 0 := by have := div_pos zero_lt_one (pow_pos hd_pos 2); linarith
  have hsum : (∑ u ∈ U, ((unitHitInd c₁ u + unitHitInd c₂ u) - (1 / d + 1 / d)) ^ 2) / d = (∑ u ∈ U, (unitHitInd c₁ u - 1 / d) ^ 2) / d + (∑ u ∈ U, (unitHitInd c₂ u - 1 / d) ^ 2) / d + 2 * ((∑ u ∈ U, (unitHitInd c₁ u - 1 / d) * (unitHitInd c₂ u - 1 / d)) / d) := by
    have hexp : ∑ u ∈ U, ((unitHitInd c₁ u + unitHitInd c₂ u) - (1 / d + 1 / d)) ^ 2 =
        (∑ u ∈ U, (unitHitInd c₁ u - 1 / d) ^ 2) + (∑ u ∈ U, (unitHitInd c₂ u - 1 / d) ^ 2) + 2 * ∑ u ∈ U, (unitHitInd c₁ u - 1 / d) * (unitHitInd c₂ u - 1 / d) := by
      rw [Finset.sum_congr rfl fun u _ => (show ((unitHitInd c₁ u + unitHitInd c₂ u) - (1 / d + 1 / d)) ^ 2 = ((unitHitInd c₁ u - 1 / d) ^ 2 + (unitHitInd c₂ u - 1 / d) ^ 2) + 2 * ((unitHitInd c₁ u - 1 / d) * (unitHitInd c₂ u - 1 / d)) by ring),
        Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hexp, add_div, add_div, mul_div_assoc]
  rw [hS1, hS2]
  refine ⟨rfl, rfl, hcov, by rw [hcov]; exact hcov_neg, unit_indicator_var hp hU hc1, unit_indicator_var hp hU hc2, hsum, by rw [hsum, hcov]; linarith, fun a b v c ha hb hcv => ?_⟩
  have hab : a + b ≠ 0 := by linarith
  have hdiff : v - (v * (a ^ 2 + b ^ 2) + 2 * a * b * c) / (a + b) ^ 2 = 2 * a * b * (v - c) / (a + b) ^ 2 := by field_simp [hab]; ring
  have hpos : 0 < 2 * a * b * (v - c) / (a + b) ^ 2 :=
    div_pos (mul_pos (mul_pos (mul_pos (by norm_num : (0 : ℚ) < 2) ha) hb) (by linarith : 0 < v - c)) (pow_pos (by linarith : 0 < a + b) 2)
  exact ⟨hdiff, by linarith⟩

-- SECTION 4: 3-WAY PEELED FIRST-OWNER PARTITION & CUBIC MIDDLE-GROUP 3-CLASS CLOSURE (`Saito v9`)

/-- Disjoint 3-way peeled first-owner slices (`EarlierOwner`, `CompositeCofactor`, `PrimeCofactor`) & cubic species. -/
def earlierOwnerSlice {α : Type*} (Hits : Finset α) (q g : α → ℕ) : Finset α := Hits.filter (fun x => (g x).minFac < q x)
def compositeCofactorSlice {α : Type*} (Hits : Finset α) (q g : α → ℕ) : Finset α := Hits.filter (fun x => q x ≤ (g x).minFac ∧ ¬ (g x).Prime)
def primeCofactorSlice {α : Type*} (Hits : Finset α) (q g : α → ℕ) : Finset α := Hits.filter (fun x => q x ≤ (g x).minFac ∧ (g x).Prime)
def cubicThreeDistinctSlice {α : Type*} (M : Finset α) (q g : α → ℕ) : Finset α := M.filter (fun x => q x < (g x).minFac ∧ (g x).minFac < g x / (g x).minFac)
def cubicRepeatSmallestSlice {α : Type*} (M : Finset α) (q g : α → ℕ) : Finset α := M.filter (fun x => q x = (g x).minFac ∧ (g x).minFac < g x / (g x).minFac)
def cubicRepeatLargestSlice {α : Type*} (M : Finset α) (q g : α → ℕ) : Finset α := M.filter (fun x => q x < (g x).minFac ∧ (g x).minFac = g x / (g x).minFac)
def cubicPureCubeSlice {α : Type*} (M : Finset α) (q g : α → ℕ) : Finset α := M.filter (fun x => q x = (g x).minFac ∧ (g x).minFac = g x / (g x).minFac)

/-- **11. General Disjoint 3-Class Finset Partition Conservation:** -/
theorem disjoint_three_class_partition_conservation {α : Type*} [DecidableEq α] (S : Finset α) (P₁ P₂ P₃ : α → Prop)
    [DecidablePred P₁] [DecidablePred P₂] [DecidablePred P₃] (h12 : ∀ x ∈ S, ¬ (P₁ x ∧ P₂ x))
    (h13 : ∀ x ∈ S, ¬ (P₁ x ∧ P₃ x)) (h23 : ∀ x ∈ S, ¬ (P₂ x ∧ P₃ x)) (hcov : ∀ x ∈ S, P₁ x ∨ P₂ x ∨ P₃ x) :
    Disjoint (S.filter P₁) (S.filter P₂) ∧ Disjoint (S.filter P₁) (S.filter P₃) ∧ Disjoint (S.filter P₂) (S.filter P₃) ∧
    ((S.filter P₁) ∪ (S.filter P₂) ∪ (S.filter P₃) = S) ∧ S.card = (S.filter P₁).card + (S.filter P₂).card + (S.filter P₃).card := by
  have hd12 : Disjoint (S.filter P₁) (S.filter P₂) := Finset.disjoint_left.mpr fun x h1 h2 => h12 x (Finset.mem_filter.mp h1).1 ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩
  have hd13 : Disjoint (S.filter P₁) (S.filter P₃) := Finset.disjoint_left.mpr fun x h1 h3 => h13 x (Finset.mem_filter.mp h1).1 ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h3).2⟩
  have hd23 : Disjoint (S.filter P₂) (S.filter P₃) := Finset.disjoint_left.mpr fun x h2 h3 => h23 x (Finset.mem_filter.mp h2).1 ⟨(Finset.mem_filter.mp h2).2, (Finset.mem_filter.mp h3).2⟩
  have hd12_3 : Disjoint ((S.filter P₁) ∪ (S.filter P₂)) (S.filter P₃) := Finset.disjoint_left.mpr fun x h12x h3x => (Finset.mem_union.mp h12x).elim (fun h1 => Finset.disjoint_left.mp hd13 h1 h3x) (fun h2 => Finset.disjoint_left.mp hd23 h2 h3x)
  have hunion : (S.filter P₁) ∪ (S.filter P₂) ∪ (S.filter P₃) = S := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h => by rcases h with ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx,
      fun hx => (hcov x hx).elim (fun h1 => Or.inl (Or.inl ⟨hx, h1⟩)) (fun h23 => h23.elim (fun h2 => Or.inl (Or.inr ⟨hx, h2⟩)) (fun h3 => Or.inr ⟨hx, h3⟩))⟩
  have hcard : S.card = (S.filter P₁).card + (S.filter P₂).card + (S.filter P₃).card :=
    calc S.card = ((S.filter P₁) ∪ (S.filter P₂) ∪ (S.filter P₃)).card := by rw [hunion]
      _ = ((S.filter P₁) ∪ (S.filter P₂)).card + (S.filter P₃).card := Finset.card_union_of_disjoint hd12_3
      _ = (S.filter P₁).card + (S.filter P₂).card + (S.filter P₃).card := by rw [Finset.card_union_of_disjoint hd12]
  exact ⟨hd12, hd13, hd23, hunion, hcard⟩

/-- **12. Disjoint 3-Way Peeled First-Owner Partition & Constructive LPF Equivalence (`Saito v9`):** -/
theorem peeled_first_owner_three_way_partition {α : Type*} [DecidableEq α] (Hits : Finset α) (q g : α → ℕ) :
    Disjoint (earlierOwnerSlice Hits q g) (compositeCofactorSlice Hits q g) ∧ Disjoint (earlierOwnerSlice Hits q g) (primeCofactorSlice Hits q g) ∧
    Disjoint (compositeCofactorSlice Hits q g) (primeCofactorSlice Hits q g) ∧
    (earlierOwnerSlice Hits q g ∪ compositeCofactorSlice Hits q g ∪ primeCofactorSlice Hits q g = Hits) ∧
    Hits.card = (earlierOwnerSlice Hits q g).card + (compositeCofactorSlice Hits q g).card + (primeCofactorSlice Hits q g).card ∧
    (∀ q₀ g₀ : ℕ, q₀.Prime → 2 ≤ g₀ → ((∃ r : ℕ, r.Prime ∧ r < q₀ ∧ r ∣ g₀) ↔ g₀.minFac < q₀) ∧ (q₀ ≤ g₀.minFac ↔ (q₀ * g₀).minFac = q₀)) := by
  have hpart := disjoint_three_class_partition_conservation Hits (fun x => (g x).minFac < q x)
    (fun x => q x ≤ (g x).minFac ∧ ¬ (g x).Prime) (fun x => q x ≤ (g x).minFac ∧ (g x).Prime)
    (fun _ _ ⟨h1, h2, _⟩ => by linarith) (fun _ _ ⟨h1, h2, _⟩ => by linarith) (fun _ _ ⟨⟨_, hnp⟩, ⟨_, hp⟩⟩ => hnp hp)
    (fun x _ => (lt_or_ge (g x).minFac (q x)).elim Or.inl fun hge => (Decidable.em (g x).Prime).elim (fun hp => Or.inr (Or.inr ⟨hge, hp⟩)) (fun hnp => Or.inr (Or.inl ⟨hge, hnp⟩)))
  refine ⟨hpart.1, hpart.2.1, hpart.2.2.1, hpart.2.2.2.1, hpart.2.2.2.2, fun q₀ g₀ hq₀ hg₀ => ⟨⟨fun ⟨r, hr, hrq, hrg⟩ => lt_of_le_of_lt (Nat.minFac_le_of_dvd hr.two_le hrg) hrq, fun hlt => ⟨g₀.minFac, Nat.minFac_prime (by linarith), hlt, Nat.minFac_dvd g₀⟩⟩, ?_⟩⟩
  refine ⟨fun hle => le_antisymm (Nat.minFac_le_of_dvd hq₀.two_le (dvd_mul_right q₀ g₀)) ?_, fun heq => by rw [← heq]; exact Nat.minFac_le_of_dvd (Nat.minFac_prime (by linarith)).two_le (dvd_mul_of_dvd_right (Nat.minFac_dvd g₀) q₀)⟩
  have hmp : (q₀ * g₀).minFac.Prime := Nat.minFac_prime (by nlinarith [hq₀.two_le])
  exact (hmp.dvd_mul.mp (Nat.minFac_dvd (q₀ * g₀))).elim (fun hdq => by rw [(Nat.prime_dvd_prime_iff_eq hmp hq₀).mp hdq]) (fun hdg => le_trans hle (Nat.minFac_le_of_dvd hmp.two_le hdg))

/-- **13. Cubic Middle-Group Semiprime Cofactor & 3-Class Closure (`Saito v9` `MIDDLE.md`):** -/
theorem cubic_middle_group_three_class_closure {α : Type*} [DecidableEq α] (M : Finset α) (q g : α → ℕ)
    (hM : ∀ x ∈ M, 2 ≤ g x ∧ q x ≤ (g x).minFac ∧ ¬ (g x).Prime ∧ (q x) ^ 2 < g x ∧ g x < (q x) ^ 3) :
    (∀ x ∈ M, (g x).minFac.Prime ∧ (g x / (g x).minFac).Prime ∧ g x = (g x).minFac * (g x / (g x).minFac) ∧ q x ≤ (g x).minFac ∧ (g x).minFac ≤ g x / (g x).minFac) ∧
    (cubicPureCubeSlice M q g = ∅ ∧ (cubicPureCubeSlice M q g).card = 0) ∧
    Disjoint (cubicThreeDistinctSlice M q g) (cubicRepeatSmallestSlice M q g) ∧ Disjoint (cubicThreeDistinctSlice M q g) (cubicRepeatLargestSlice M q g) ∧
    Disjoint (cubicRepeatSmallestSlice M q g) (cubicRepeatLargestSlice M q g) ∧
    (cubicThreeDistinctSlice M q g ∪ cubicRepeatSmallestSlice M q g ∪ cubicRepeatLargestSlice M q g = M) ∧
    M.card = (cubicThreeDistinctSlice M q g).card + (cubicRepeatSmallestSlice M q g).card + (cubicRepeatLargestSlice M q g).card := by
  have hsemi : ∀ x ∈ M, (g x).minFac.Prime ∧ (g x / (g x).minFac).Prime ∧ g x = (g x).minFac * (g x / (g x).minFac) ∧ q x ≤ (g x).minFac ∧ (g x).minFac ≤ g x / (g x).minFac := by
    intro x hx; obtain ⟨hg2, hqg, hcomp, _, hcub⟩ := hM x hx
    have hr : (g x).minFac.Prime := Nat.minFac_prime (by linarith); have hmul : g x = (g x).minFac * (g x / (g x).minFac) := (Nat.mul_div_cancel' (Nat.minFac_dvd (g x))).symm
    have hs_ne0 : g x / (g x).minFac ≠ 0 := fun h0 => by rw [h0, mul_zero] at hmul; linarith
    have hs_ne1 : g x / (g x).minFac ≠ 1 := fun h1 => by rw [h1, mul_one] at hmul; exact hcomp (hmul ▸ hr)
    have hs2 : 2 ≤ g x / (g x).minFac := Nat.succ_le_of_lt (lt_of_le_of_ne (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hs_ne0)) hs_ne1.symm)
    have hdiv : g x / (g x).minFac ∣ g x := ⟨(g x).minFac, by rw [mul_comm]; exact hmul⟩
    have hs_min_ge : (g x).minFac ≤ (g x / (g x).minFac).minFac := Nat.minFac_le_of_dvd (Nat.minFac_prime (by linarith)).two_le (dvd_trans (Nat.minFac_dvd _) hdiv)
    have hrs : (g x).minFac ≤ g x / (g x).minFac := le_trans hs_min_ge (Nat.minFac_le (by linarith))
    have hs_prime : (g x / (g x).minFac).Prime := by
      rcases Decidable.em (g x / (g x).minFac).Prime with hp | hns
      · exact hp
      · exfalso
        have hsq : (g x / (g x).minFac).minFac ^ 2 ≤ g x / (g x).minFac := Nat.minFac_sq_le_self (by linarith) hns
        have hq_le_sm : q x ≤ (g x / (g x).minFac).minFac := le_trans hqg hs_min_ge
        have hq2_le : q x * q x ≤ g x / (g x).minFac := by rw [pow_two] at hsq; nlinarith
        have hq3_le : (q x) ^ 3 ≤ g x := by rw [hmul, show (q x) ^ 3 = q x * (q x * q x) by ring]; nlinarith
        linarith
    exact ⟨hr, hs_prime, hmul, hqg, hrs⟩
  have hnocube : ∀ x ∈ M, ¬ (q x = (g x).minFac ∧ (g x).minFac = g x / (g x).minFac) := fun x hx ⟨h1, h2⟩ => by
    have hmul := (hsemi x hx).2.2.1; have hsq_lt := (hM x hx).2.2.2.1
    have hge : g x = (q x) ^ 2 := by rw [hmul, ← h2, ← h1]; ring
    linarith
  have hcube_empty : cubicPureCubeSlice M q g = ∅ := Finset.filter_eq_empty_iff.mpr hnocube
  have hpart := disjoint_three_class_partition_conservation M
    (fun x => q x < (g x).minFac ∧ (g x).minFac < g x / (g x).minFac) (fun x => q x = (g x).minFac ∧ (g x).minFac < g x / (g x).minFac) (fun x => q x < (g x).minFac ∧ (g x).minFac = g x / (g x).minFac)
    (fun _ _ ⟨⟨h1, _⟩, ⟨h2, _⟩⟩ => by linarith) (fun _ _ ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ => by linarith) (fun _ _ ⟨⟨h1, _⟩, ⟨h2, _⟩⟩ => by linarith)
    (fun x hx => match hsemi x hx with
      | ⟨_, _, _, hqr, hrs⟩ => (lt_or_eq_of_le hqr).elim (fun hqr_lt => (lt_or_eq_of_le hrs).elim (fun hrs_lt => Or.inl ⟨hqr_lt, hrs_lt⟩) (fun hrs_eq => Or.inr (Or.inr ⟨hqr_lt, hrs_eq⟩)))
        (fun hqr_eq => (lt_or_eq_of_le hrs).elim (fun hrs_lt => Or.inr (Or.inl ⟨hqr_eq, hrs_lt⟩)) (fun hrs_eq => False.elim (hnocube x hx ⟨hqr_eq, hrs_eq⟩))))
  exact ⟨hsemi, ⟨hcube_empty, by rw [hcube_empty, Finset.card_empty]⟩, hpart.1, hpart.2.1, hpart.2.2.1, hpart.2.2.2.1, hpart.2.2.2.2⟩

/-- **14. Concrete `Saito v9` `19#` Peak Closure Witness (`470336 + 7572 + 723 = 478631`):** -/
theorem saito_v9_peak_middle_group_witness :
    470336 + 7572 + 723 = 478631 ∧ 7572 + 723 = 8295 ∧ 4113695 + 478631 + 914743 = 5507069 ∧
    4113695 + 478631 = 4592326 ∧ 478631 + 914743 = 1393374 ∧ (∀ q g : ℕ, 151 ≤ q → q ≤ 293 → 1291712 < g → g ≤ 2583424 → q ^ 2 < g ∧ g < q ^ 3) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, fun q g hq1 hq2 hg1 hg2 => ?_⟩
  have h1 : 151 * 151 ≤ q * q := (by nlinarith); have h2 : 151 * (151 * 151) ≤ q * (q * q) := (by nlinarith); have h3 : q * q ≤ 293 * 293 := (by nlinarith)
  rw [show q ^ 2 = q * q by ring, show q ^ 3 = q * (q * q) by ring]; exact ⟨by linarith, by linarith⟩

-- SECTION 5: COMPACT MASTER SUMMARY BUNDLE (`def`, NOT `abbrev`)

/-- Compact `v3.3.0` `28-M3a` master summary bundle (`def`, not `abbrev`, for Capstone `.olean` budget). -/
def GoldbachAnchoredCosetAndPeeledMiddleBundle : Prop :=
  (∀ {f : ℕ → ℕ} {A : ℕ}, (∀ x, f (x + A) = f x) → ∀ a H t r, windowCount f a (H + t * A + r) = windowCount f a H + t * periodMass f A + windowCount f (a + H) r) ∧
  (∀ {g : ℕ → ℤ} {D : ℕ}, (∀ x, g (x + D) = g x) → periodBalance g D = 0 → ∀ a H t r, windowSigned g a (H + t * D + r) = windowSigned g a H + windowSigned g (a + H) r) ∧
  (∀ {I J : Finset ℕ}, I.Nonempty → J.Nonempty → ∀ x : ℕ → ℕ → ℚ, nestedVarTotal I J x = nestedVarBetween I J x + nestedMeanVarWithin I J x ∧ nestedVarBetween I J x ≤ nestedVarTotal I J x) ∧
  (∀ {S C W : ℚ}, 0 < W → W ≤ C → C < S → 0 < binaryHeadMaskR2 S C W ∧ binaryHeadMaskR2 S C W ≤ 1 ∧ ∀ C₂ : ℚ, W ≤ C₂ → C₂ < C → binaryHeadMaskR2 S C W < binaryHeadMaskR2 S C₂ W) ∧
  (∀ {p : ℚ}, 3 ≤ p → 1 < localPrimeVarFactorQ p ∧ (1 / p) * (localSingularHitQ p) ^ 2 + ((p - 1) / p) * (localSingularMissQ p) ^ 2 = localPrimeVarFactorQ p ∧
    (1 / p) * (localSingularHitQ p * localSingularMissQ p) + (1 / p) * (localSingularMissQ p * localSingularHitQ p) + ((p - 2) / p) * (localSingularMissQ p) ^ 2 - 1 = -(1 / (p - 1) ^ 4)) ∧
  (∀ {U : Finset ℕ} {p c₁ c₂ : ℕ}, 3 ≤ p → U.card = p - 1 → c₁ ∈ U → c₂ ∈ U → c₁ ≠ c₂ →
    (∑ u ∈ U, (unitHitInd c₁ u - 1 / ((p : ℚ) - 1)) * (unitHitInd c₂ u - 1 / ((p : ℚ) - 1))) / ((p : ℚ) - 1) = -(1 / ((p : ℚ) - 1) ^ 2)) ∧
  (∀ (Hits : Finset ℕ) (q g : ℕ → ℕ), Hits.card = (earlierOwnerSlice Hits q g).card + (compositeCofactorSlice Hits q g).card + (primeCofactorSlice Hits q g).card) ∧
  (470336 + 7572 + 723 = 478631 ∧ 4113695 + 478631 + 914743 = 5507069)

/-- **15. Master Summary Theorem:** unconditional proof of `GoldbachAnchoredCosetAndPeeledMiddleBundle`. -/
theorem goldbach_anchored_coset_and_peeled_middle_bundle : GoldbachAnchoredCosetAndPeeledMiddleBundle := by
  refine ⟨fun hper a H t r => anchored_phase_retention_count hper a H t r, fun hper hbal a H t r => anchored_chiral_balance_retention hper hbal a H t r,
    fun hI hJ x => let h := nested_tile_law_of_total_variance _ _ hI hJ x; ⟨h.1, h.2.1.2.2⟩,
    fun hW hWC hCS => let h := binary_head_mask_r2_exact_and_monotone hW hWC hCS; ⟨h.2.2.1.1, h.2.2.1.2.1, fun C₂ h1 h2 => (h.2.2.2 C₂ h1 h2).2⟩,
    fun hp => ?_, fun hp hU hc1 hc2 hne => ?_, fun Hits q g => (peeled_first_owner_three_way_partition Hits q g).2.2.2.2.1,
    ⟨saito_v9_peak_middle_group_witness.1, saito_v9_peak_middle_group_witness.2.2.1⟩⟩
  · have h := saito_local_prime_variance_and_adjacent_cov hp; have h1 := h.1; have hcov := h.2.2.2.2.2.2.1; rw [h1, mul_one] at hcov; exact ⟨h.2.2.1, h.2.1, hcov⟩
  · have h := bilateral_paired_slot_negative_cross_covariance hp hU hc1 hc2 hne; have hm1 := h.1; have hm2 := h.2.1; have hcov := h.2.2.1; rw [hm1, hm2] at hcov; exact hcov

end

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.GoldbachAnchoredCosetBisectionAndPeeledMiddleBridge

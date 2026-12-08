module

public import FlickerWaveform.EuclideanAnchorBridge
public import FTDM_Orthogonal_WaveModulator.BurauGapRepresentation
public import LimitsAndBounds.PrimeGaps.PhysicalSupportAndPointwiseFlicker
public import LimitsAndBounds.PrimeGaps.FAPAPrimorialContinuationAndValuationBridge
public import LimitsAndBounds.PrimeGaps.MinimalAnchorValuationLockAndMirroredGramBridge
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.PromotedConditionalResidualAndAllDegreeBonferroniBridge
open FlickerWaveform.EuclideanAnchorBridge
open FTDM_Orthogonal_WaveModulator.BurauGapRepresentation
open LimitsAndBounds.PrimeGaps.PhysicalSupportAndPointwiseFlicker
open LimitsAndBounds.PrimeGaps.FAPAPrimorialContinuationAndValuationBridge
open LimitsAndBounds.PrimeGaps.MinimalAnchorValuationLockAndMirroredGramBridge
open scoped BigOperators
@[expose] public section

/-! # Promoted Conditional Residual & All-Degree Bonferroni Bridge (`#168`, Pillar 34)
Pure discrete `ℕ / ℤ` canonical Stage-6 spine module (`LAW-4` & `LAW-5` clean):
1. Universal all-degree factorial-scaled Bonferroni polynomial `bonfPoly d r`, Pascal
   telescoping, degree continuation law, `kFlex` exact rank-bounded selector, even/odd
   dominance & bilateral nonnegativity, and degree-4 specialization `gb4Scaled`;
2. Promoted conditional residual cardinality, prefix-difference overlap conservation,
   disjoint owner-pair partial credit receiver, and clamped interval credit lower bound;
3. Explicit separation of bank-relative LPF survival vs. physical `PA–PA` completeness,
   disjoint owner-slice conservation, credit/raw lower bounds, and the `x = 35` control;
4. Promoted multi-primorial prefix sufficiency & residual primality, inherited valuation
   depth on `minimalLockAnchor`, three-branch mirrored joint pulse collapse, and
   K-orial vs. power-primorial (`squareorialAnchor` / `cuborialAnchor`) disambiguation. -/

/-! ## Section 1: Universal All-Degree Factorial-Scaled Bonferroni & `kFlex` Selector -/

/-- Degree-`d` truncated alternating binomial Bonferroni indicator in pure `ℤ`. -/
def bonfPoly (d r : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (d + 1), (-1 : ℤ) ^ j * (Nat.choose r j : ℤ)

private theorem icc_one_zero : Finset.Icc 1 0 = ∅ := by
  ext j; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]
  exact fun ⟨h1, h0⟩ => Nat.not_le_of_gt h1 h0

private theorem icc_one_succ (n : ℕ) : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
  ext j; simp only [Finset.mem_Icc, Finset.mem_insert]
  exact ⟨fun ⟨h1, h2⟩ => (eq_or_lt_of_le h2).elim Or.inl
      (fun hlt => Or.inr ⟨h1, Nat.le_of_lt_succ hlt⟩),
    fun h => h.elim (fun e => ⟨e.symm ▸ Nat.succ_pos n, le_of_eq e⟩)
      (fun ⟨h1, h2⟩ => ⟨h1, Nat.le_succ_of_le h2⟩)⟩

private theorem not_mem_icc_one (n : ℕ) : n + 1 ∉ Finset.Icc 1 n :=
  fun h => Nat.not_le_of_gt (Nat.lt_succ_self n) (Finset.mem_Icc.mp h).2

/-- At `r = 0`, every degree-`d` Bonferroni polynomial evaluates identically to `1`. -/
theorem bonfPoly_zero_right (d : ℕ) : bonfPoly d 0 = 1 := by
  induction d with
  | zero => unfold bonfPoly; rw [Finset.sum_range_one]; norm_num
  | succ d ih => unfold bonfPoly at ih ⊢; rw [Finset.sum_range_succ, ih, Nat.choose_zero_succ]; norm_num

/-- Master Pascal telescoping law: for `r ≥ 1`, `bonfPoly d r = (-1)^d * C(r - 1, d)`. -/
theorem bonfPoly_eq_signed_choose_pred (d r : ℕ) (hr : 1 ≤ r) :
    bonfPoly d r = (-1 : ℤ) ^ d * (Nat.choose (r - 1) d : ℤ) := by
  rcases r with _ | m
  · exact False.elim (Nat.not_le_of_gt (Nat.succ_pos 0) hr)
  · simp only [Nat.add_sub_cancel]
    induction d with
    | zero =>
        unfold bonfPoly; rw [Finset.sum_range_one]
        simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
    | succ d ih =>
        unfold bonfPoly at ih ⊢
        rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ m d, Nat.cast_add, pow_succ]; ring

/-- Exact division-free degree continuation law `(d + 1) * bonfPoly (d + 1) r = (d + 1 - r) * bonfPoly d r`. -/
theorem bonfPoly_succ_mul (d r : ℕ) :
    ((d + 1 : ℕ) : ℤ) * bonfPoly (d + 1) r = ((d + 1 : ℤ) - (r : ℤ)) * bonfPoly d r := by
  rcases r with _ | m
  · rw [bonfPoly_zero_right (d + 1), bonfPoly_zero_right d, Nat.cast_succ, Nat.cast_zero]; ring
  · rw [bonfPoly_eq_signed_choose_pred (d + 1) (m + 1) (Nat.succ_pos m),
        bonfPoly_eq_signed_choose_pred d (m + 1) (Nat.succ_pos m)]
    simp only [Nat.add_sub_cancel]
    have hch : ((d + 1 : ℕ) : ℤ) * (Nat.choose m (d + 1) : ℤ) =
        ((m : ℤ) - (d : ℤ)) * (Nat.choose m d : ℤ) := by
      rcases Nat.lt_or_ge m d with hlt | hle
      · rw [Nat.choose_eq_zero_of_lt hlt, Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_lt hlt)]; norm_num
      · have hnat : (d + 1) * Nat.choose m (d + 1) = (m - d) * Nat.choose m d := by
          rw [Nat.mul_comm (d + 1), Nat.choose_succ_right_eq m d, Nat.mul_comm]
        have hint : (((d + 1) * Nat.choose m (d + 1) : ℕ) : ℤ) =
            (((m - d) * Nat.choose m d : ℕ) : ℤ) := congrArg (fun n : ℕ => (n : ℤ)) hnat
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hle] at hint; exact hint
    calc
      ((d + 1 : ℕ) : ℤ) * ((-1 : ℤ) ^ (d + 1) * (Nat.choose m (d + 1) : ℤ))
          = (-1 : ℤ) ^ (d + 1) * (((d + 1 : ℕ) : ℤ) * (Nat.choose m (d + 1) : ℤ)) := by ring
      _ = (-1 : ℤ) ^ (d + 1) * (((m : ℤ) - (d : ℤ)) * (Nat.choose m d : ℤ)) := by rw [hch]
      _ = ((d + 1 : ℤ) - ((m + 1 : ℕ) : ℤ)) * ((-1 : ℤ) ^ d * (Nat.choose m d : ℤ)) := by
          rw [pow_succ, Nat.cast_succ]; ring

/-- Universal division-free factorial-scaled factorization `d! * bonfPoly d r = ∏_{j=1}^d (j - r)`. -/
theorem factorial_mul_bonfPoly_eq_prod (d r : ℕ) :
    (Nat.factorial d : ℤ) * bonfPoly d r = ∏ j ∈ Finset.Icc 1 d, ((j : ℤ) - (r : ℤ)) := by
  induction d with
  | zero =>
      unfold bonfPoly
      rw [Nat.factorial_zero, Nat.cast_one, Finset.sum_range_one, icc_one_zero, Finset.prod_empty]
      simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
  | succ d ih =>
      rw [Nat.factorial_succ, Nat.cast_mul, icc_one_succ, Finset.prod_insert (not_mem_icc_one d)]
      calc
        ((d + 1 : ℕ) : ℤ) * (Nat.factorial d : ℤ) * bonfPoly (d + 1) r
            = (Nat.factorial d : ℤ) * (((d + 1 : ℕ) : ℤ) * bonfPoly (d + 1) r) := by ring
        _ = (Nat.factorial d : ℤ) * (((d + 1 : ℤ) - (r : ℤ)) * bonfPoly d r) := by rw [bonfPoly_succ_mul]
        _ = (((d + 1 : ℕ) : ℤ) - (r : ℤ)) * ((Nat.factorial d : ℤ) * bonfPoly d r) := by rw [Nat.cast_succ]; ring
        _ = (((d + 1 : ℕ) : ℤ) - (r : ℤ)) * ∏ j ∈ Finset.Icc 1 d, ((j : ℤ) - (r : ℤ)) := by rw [ih]

/-- `kFlex` exact rank-bounded selector: for any `r ≤ d` (even or odd `d`), `bonfPoly d r = [r = 0]`. -/
theorem bonfPoly_eq_zero_ind_of_le {d r : ℕ} (hr : r ≤ d) :
    bonfPoly d r = if r = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos r with rfl | hpos
  · simp only [bonfPoly_zero_right, ↓reduceIte]
  · have hlt : r - 1 < d := Nat.lt_of_lt_of_le (Nat.sub_lt hpos (Nat.succ_pos 0)) hr
    rw [bonfPoly_eq_signed_choose_pred d r hpos, Nat.choose_eq_zero_of_lt hlt]
    simp only [Nat.ne_of_gt hpos, ↓reduceIte, Nat.cast_zero, mul_zero]

/-- Even-degree Bonferroni majorants are nonnegative and dominate `[r = 0]`. -/
theorem bonfPoly_even_nonneg_and_ge_ind (m r : ℕ) :
    0 ≤ bonfPoly (2 * m) r ∧ (if r = 0 then (1 : ℤ) else 0) ≤ bonfPoly (2 * m) r := by
  rcases Nat.eq_zero_or_pos r with rfl | hpos
  · rw [bonfPoly_zero_right]; simp only [↓reduceIte, le_rfl, and_true]; exact zero_le_one
  · rw [bonfPoly_eq_signed_choose_pred (2 * m) r hpos, pow_mul,
        show (-1 : ℤ) ^ 2 = 1 by norm_num, one_pow, one_mul]
    simp only [Nat.ne_of_gt hpos, ↓reduceIte]; exact ⟨Nat.cast_nonneg _, Nat.cast_nonneg _⟩

/-- Bilateral product of even-degree Bonferroni majorants is nonnegative and dominates `[a = 0 ∧ b = 0]`. -/
theorem bonfPoly_even_bilateral_nonneg (m k a b : ℕ) :
    0 ≤ bonfPoly (2 * m) a * bonfPoly (2 * k) b ∧
    (if a = 0 ∧ b = 0 then (1 : ℤ) else 0) ≤ bonfPoly (2 * m) a * bonfPoly (2 * k) b := by
  have hnn : 0 ≤ bonfPoly (2 * m) a * bonfPoly (2 * k) b :=
    mul_nonneg (bonfPoly_even_nonneg_and_ge_ind m a).1 (bonfPoly_even_nonneg_and_ge_ind k b).1
  refine ⟨hnn, ?_⟩
  rcases Nat.eq_zero_or_pos a with rfl | hap
  · rcases Nat.eq_zero_or_pos b with rfl | hbp
    · rw [bonfPoly_zero_right, bonfPoly_zero_right]; simp only [and_self, ↓reduceIte, mul_one, le_rfl]
    · simp only [Nat.ne_of_gt hbp, and_false, ↓reduceIte, hnn]
  · simp only [Nat.ne_of_gt hap, false_and, ↓reduceIte, hnn]

/-- Odd-degree Bonferroni minorants are bounded above by `[r = 0]`. -/
theorem bonfPoly_odd_le_ind (m r : ℕ) :
    bonfPoly (2 * m + 1) r ≤ if r = 0 then (1 : ℤ) else 0 := by
  rcases Nat.eq_zero_or_pos r with rfl | hpos
  · rw [bonfPoly_zero_right]; simp only [↓reduceIte, le_rfl]
  · rw [bonfPoly_eq_signed_choose_pred (2 * m + 1) r hpos, pow_succ, pow_mul,
        show (-1 : ℤ) ^ 2 = 1 by norm_num, one_pow, one_mul]
    simp only [Nat.ne_of_gt hpos, ↓reduceIte, neg_one_mul]
    exact Int.neg_nonpos_of_nonneg (Nat.cast_nonneg _)

/-- Division-free scaled degree-4 Bonferroni polynomial (`24 * bonfPoly 4 r`). -/
def gb4Scaled (r : ℕ) : ℤ :=
  24 - 24 * (r : ℤ) + 12 * (r : ℤ) * ((r : ℤ) - 1) -
    4 * (r : ℤ) * ((r : ℤ) - 1) * ((r : ℤ) - 2) +
    (r : ℤ) * ((r : ℤ) - 1) * ((r : ℤ) - 2) * ((r : ℤ) - 3)

/-- Exact quartic factorization of `gb4Scaled`. -/
theorem gb4Scaled_eq_factored (r : ℕ) :
    gb4Scaled r = (((r : ℤ) - 1) * ((r : ℤ) - 2)) * (((r : ℤ) - 3) * ((r : ℤ) - 4)) := by
  unfold gb4Scaled; ring

/-- Division-free clearing identity `24 * bonfPoly 4 r = gb4Scaled r`. -/
theorem twentyfour_mul_bonfPoly_four (r : ℕ) : 24 * bonfPoly 4 r = gb4Scaled r := by
  have h := factorial_mul_bonfPoly_eq_prod 4 r
  have hfac : (Nat.factorial 4 : ℤ) = 24 := rfl
  rw [hfac] at h
  rw [h, icc_one_succ 3, Finset.prod_insert (not_mem_icc_one 3),
      icc_one_succ 2, Finset.prod_insert (not_mem_icc_one 2),
      icc_one_succ 1, Finset.prod_insert (not_mem_icc_one 1),
      icc_one_succ 0, Finset.prod_insert (not_mem_icc_one 0),
      icc_one_zero, Finset.prod_empty, gb4Scaled_eq_factored]
  norm_num; ring

/-- Unconditional nonnegativity of `gb4Scaled r` (pure `ℤ`, zero choice). -/
theorem gb4Scaled_nonneg (r : ℕ) : 0 ≤ gb4Scaled r := by
  rw [gb4Scaled_eq_factored]
  rcases r with _ | _ | _ | _ | k
  · exact Int.natCast_nonneg 24
  · exact Int.natCast_nonneg 0
  · exact Int.natCast_nonneg 0
  · exact Int.natCast_nonneg 0
  · have h : ((((k + 4 : ℕ) : ℤ) - 1) * (((k + 4 : ℕ) : ℤ) - 2)) *
        ((((k + 4 : ℕ) : ℤ) - 3) * (((k + 4 : ℕ) : ℤ) - 4)) =
        (((k + 3 : ℕ) : ℤ) * ((k + 2 : ℕ) : ℤ)) * (((k + 1 : ℕ) : ℤ) * (k : ℤ)) := by
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add]; ring
    rw [h]
    exact Int.mul_nonneg
      (Int.mul_nonneg (Int.natCast_nonneg (k + 3)) (Int.natCast_nonneg (k + 2)))
      (Int.mul_nonneg (Int.natCast_nonneg (k + 1)) (Int.natCast_nonneg k))

/-- Bilateral nonnegativity of the `4 × 4` scaled Bonferroni product (pure `ℤ`, zero choice). -/
theorem gb4_bilateral_nonneg (a b : ℕ) : 0 ≤ gb4Scaled a * gb4Scaled b :=
  Int.mul_nonneg (gb4Scaled_nonneg a) (gb4Scaled_nonneg b)

/-! ## Section 2: Promoted Conditional Residual, Overlap Receiver & Interval Credit Bounds -/

private theorem sdiff_sdiff_eq_sdiff_union {α : Type} [DecidableEq α] (S B O : Finset α) :
    (S \ B) \ (O \ B) = S \ (B ∪ O) := by
  ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
  exact ⟨fun ⟨⟨hxS, hxB⟩, hnot⟩ => ⟨hxS, fun h => h.elim hxB (fun hxO => hnot ⟨hxO, hxB⟩)⟩,
    fun ⟨hxS, hnot⟩ => ⟨⟨hxS, fun hxB => hnot (Or.inl hxB)⟩, fun ⟨hxO, _⟩ => hnot (Or.inr hxO)⟩⟩

private theorem sdiff_subset_sdiff_of_subset {α : Type} [DecidableEq α] {S B O : Finset α}
    (hO : O ⊆ S) : O \ B ⊆ S \ B := fun _ hx => by
  obtain ⟨hxO, hxB⟩ := Finset.mem_sdiff.mp hx; exact Finset.mem_sdiff.mpr ⟨hO hxO, hxB⟩

/-- Exact conditional residual cardinality: removing `O \ B` from `S \ B` leaves `S \ (B ∪ O)`. -/
theorem conditional_residual_card {α : Type} [DecidableEq α] (S B O : Finset α) (hO : O ⊆ S) :
    (S \ B).card - (O \ B).card = (S \ (B ∪ O)).card := by
  rw [← sdiff_sdiff_eq_sdiff_union S B O, Finset.card_sdiff_of_subset (sdiff_subset_sdiff_of_subset hO)]

/-- Additive companion of `conditional_residual_card` avoiding truncated `ℕ` subtraction. -/
theorem conditional_residual_card_add {α : Type} [DecidableEq α] (S B O : Finset α) (hO : O ⊆ S) :
    (S \ (B ∪ O)).card + (O \ B).card = (S \ B).card := by
  rw [← sdiff_sdiff_eq_sdiff_union S B O]
  exact Finset.card_sdiff_add_card_eq_card (sdiff_subset_sdiff_of_subset hO)

/-- Exact signed `ℤ` prefix-difference overlap conservation identity on a promoted block `S_c`. -/
theorem promoted_prefix_block_overlap_conservation {α : Type} [DecidableEq α]
    (S_c L_cd U_cd : Finset α) (hL : L_cd ⊆ S_c) (hU : U_cd ⊆ S_c) :
    ((L_cd ∩ U_cd).card : ℤ) =
      ((L_cd.card + U_cd.card : ℕ) : ℤ) - (S_c.card : ℤ) + ((S_c \ (L_cd ∪ U_cd)).card : ℤ) := by
  have h1 : (((S_c \ (L_cd ∪ U_cd)).card + (L_cd ∪ U_cd).card : ℕ) : ℤ) = (S_c.card : ℤ) :=
    congrArg (fun n : ℕ => (n : ℤ)) (Finset.card_sdiff_add_card_eq_card (Finset.union_subset hL hU))
  have h2 : (((L_cd ∪ U_cd).card + (L_cd ∩ U_cd).card : ℕ) : ℤ) = ((L_cd.card + U_cd.card : ℕ) : ℤ) :=
    congrArg (fun n : ℕ => (n : ℤ)) (Finset.card_union_add_card_inter L_cd U_cd)
  rw [Nat.cast_add] at h1 h2; rw [← h2, ← h1]; ring

/-- Disjoint owner-pair fibers inside `L_cd ∩ U_cd` yield a sound partial credit lower bound. -/
theorem owner_pair_partial_credit_lower_bound {α : Type} [DecidableEq α]
    (L_cd U_cd : Finset α) (F : Finset (ℕ × ℕ)) (fiber : ℕ × ℕ → Finset α)
    (hsub : ∀ pq ∈ F, fiber pq ⊆ L_cd ∩ U_cd)
    (hdisj : ∀ pq₁ ∈ F, ∀ pq₂ ∈ F, pq₁ ≠ pq₂ → Disjoint (fiber pq₁) (fiber pq₂)) :
    ∑ pq ∈ F, (fiber pq).card ≤ (L_cd ∩ U_cd).card := by
  have hpd : Set.PairwiseDisjoint (F : Set (ℕ × ℕ)) fiber :=
    fun pq₁ h₁ pq₂ h₂ hne => hdisj pq₁ h₁ pq₂ h₂ hne
  rw [← Finset.card_biUnion hpd]
  exact Finset.card_le_card (Finset.biUnion_subset.mpr hsub)

/-- Final clamped interval credit lower bound from signed overlap conservation. -/
theorem promoted_prefix_interval_credit_lower_bound {α : Type} [DecidableEq α]
    (S_c L_cd U_cd : Finset α) (hL : L_cd ⊆ S_c) (hU : U_cd ⊆ S_c)
    (D_lo S_c_hi S_d_lo : ℤ)
    (hD : D_lo ≤ ((L_cd.card + U_cd.card : ℕ) : ℤ))
    (hSc : (S_c.card : ℤ) ≤ S_c_hi)
    (hSd : S_d_lo ≤ ((S_c \ (L_cd ∪ U_cd)).card : ℤ)) :
    max 0 (D_lo - S_c_hi + S_d_lo) ≤ ((L_cd ∩ U_cd).card : ℤ) := by
  refine max_le (Nat.cast_nonneg _) ?_
  rw [promoted_prefix_block_overlap_conservation S_c L_cd U_cd hL hU]
  exact add_le_add (sub_le_sub hD hSc) hSd

/-! ## Section 3: Bank-Relative LPF Survival vs. Physical `PA–PA` Completeness -/

def sameArmLPFSlice (S P_late : Finset ℕ) (p : ℕ) : Finset ℕ :=
  S.filter (fun x => p ∣ x ∧ p * p ≤ x ∧ ∀ q ∈ P_late, q < p → ¬ (q ∣ x))
def upperArmLPFSlice (S : Finset ℕ) (E : ℕ) (P_late : Finset ℕ) (p : ℕ) : Finset ℕ :=
  S.filter (fun x => x < E ∧ p ∣ (E - x) ∧ p * p ≤ E - x ∧ ∀ q ∈ P_late, q < p → ¬ (q ∣ (E - x)))
def rawLowerHit (S : Finset ℕ) (p : ℕ) : Finset ℕ :=
  S.filter (fun x => p ∣ x ∧ p * p ≤ x)
def rawUpperHit (S : Finset ℕ) (E : ℕ) (p : ℕ) : Finset ℕ :=
  S.filter (fun x => x < E ∧ p ∣ (E - x) ∧ p * p ≤ E - x)
def lateCompL (S P_late : Finset ℕ) : Finset ℕ := P_late.biUnion (sameArmLPFSlice S P_late)
def lateCompU (S : Finset ℕ) (E : ℕ) (P_late : Finset ℕ) : Finset ℕ :=
  P_late.biUnion (upperArmLPFSlice S E P_late)
def bankRelativeSurv (S : Finset ℕ) (E : ℕ) (P_late : Finset ℕ) : Finset ℕ :=
  S \ (lateCompL S P_late ∪ lateCompU S E P_late)

theorem lateCompL_subset (S P_late : Finset ℕ) : lateCompL S P_late ⊆ S :=
  Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ S
theorem lateCompU_subset (S : Finset ℕ) (E : ℕ) (P_late : Finset ℕ) : lateCompU S E P_late ⊆ S :=
  Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ S

/-- Distinct bank elements own disjoint lower-arm LPF slices. -/
theorem sameArmLPFSlice_pairwiseDisjoint (S P_late : Finset ℕ) :
    ∀ p₁ ∈ P_late, ∀ p₂ ∈ P_late, p₁ ≠ p₂ →
      Disjoint (sameArmLPFSlice S P_late p₁) (sameArmLPFSlice S P_late p₂) := by
  intro p₁ hp₁ p₂ hp₂ hne; refine Finset.disjoint_left.mpr fun _ hx₁ hx₂ => ?_
  obtain ⟨_, hd₁, _, hmin₁⟩ := Finset.mem_filter.mp hx₁
  obtain ⟨_, hd₂, _, hmin₂⟩ := Finset.mem_filter.mp hx₂
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact hmin₂ p₁ hp₁ hlt hd₁
  · exact hmin₁ p₂ hp₂ hgt hd₂

/-- Distinct bank elements own disjoint upper-arm LPF slices. -/
theorem upperArmLPFSlice_pairwiseDisjoint (S : Finset ℕ) (E : ℕ) (P_late : Finset ℕ) :
    ∀ p₁ ∈ P_late, ∀ p₂ ∈ P_late, p₁ ≠ p₂ →
      Disjoint (upperArmLPFSlice S E P_late p₁) (upperArmLPFSlice S E P_late p₂) := by
  intro p₁ hp₁ p₂ hp₂ hne; refine Finset.disjoint_left.mpr fun _ hx₁ hx₂ => ?_
  obtain ⟨_, _, hd₁, _, hmin₁⟩ := Finset.mem_filter.mp hx₁
  obtain ⟨_, _, hd₂, _, hmin₂⟩ := Finset.mem_filter.mp hx₂
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact hmin₂ p₁ hp₁ hlt hd₁
  · exact hmin₁ p₂ hp₂ hgt hd₂

theorem lateCompL_card_eq_sum (S P_late : Finset ℕ) :
    (lateCompL S P_late).card = ∑ p ∈ P_late, (sameArmLPFSlice S P_late p).card :=
  Finset.card_biUnion fun p₁ h₁ p₂ h₂ hne => sameArmLPFSlice_pairwiseDisjoint S P_late p₁ h₁ p₂ h₂ hne

theorem lateCompU_card_eq_sum (S : Finset ℕ) (E : ℕ) (P_late : Finset ℕ) :
    (lateCompU S E P_late).card = ∑ p ∈ P_late, (upperArmLPFSlice S E P_late p).card :=
  Finset.card_biUnion fun p₁ h₁ p₂ h₂ hne => upperArmLPFSlice_pairwiseDisjoint S E P_late p₁ h₁ p₂ h₂ hne

theorem sameArmLPFSlice_card_le_raw (S P_late : Finset ℕ) (p : ℕ) :
    (sameArmLPFSlice S P_late p).card ≤ (rawLowerHit S p).card := by
  refine Finset.card_le_card fun _ hx => ?_
  obtain ⟨hxS, hd, hsq, _⟩ := Finset.mem_filter.mp hx; exact Finset.mem_filter.mpr ⟨hxS, hd, hsq⟩

theorem upperArmLPFSlice_card_le_raw (S : Finset ℕ) (E : ℕ) (P_late : Finset ℕ) (p : ℕ) :
    (upperArmLPFSlice S E P_late p).card ≤ (rawUpperHit S E p).card := by
  refine Finset.card_le_card fun _ hx => ?_
  obtain ⟨hxS, hxE, hd, hsq, _⟩ := Finset.mem_filter.mp hx; exact Finset.mem_filter.mpr ⟨hxS, hxE, hd, hsq⟩

/-- Exact OMC bank-relative overlap conservation uniting survivors, disjoint arms, and bilateral overlap. -/
theorem bankRelativeSurv_omc_overlap_conservation (S : Finset ℕ) (E : ℕ) (P_late : Finset ℕ) :
    (bankRelativeSurv S E P_late).card +
      (∑ p ∈ P_late, (sameArmLPFSlice S P_late p).card) +
      (∑ p ∈ P_late, (upperArmLPFSlice S E P_late p).card) =
    S.card + (lateCompL S P_late ∩ lateCompU S E P_late).card := by
  have hunion : lateCompL S P_late ∪ lateCompU S E P_late ⊆ S :=
    Finset.union_subset (lateCompL_subset S P_late) (lateCompU_subset S E P_late)
  have h1 : (bankRelativeSurv S E P_late).card + (lateCompL S P_late ∪ lateCompU S E P_late).card = S.card :=
    Finset.card_sdiff_add_card_eq_card hunion
  have h2 : (lateCompL S P_late ∪ lateCompU S E P_late).card +
      (lateCompL S P_late ∩ lateCompU S E P_late).card =
      (lateCompL S P_late).card + (lateCompU S E P_late).card :=
    Finset.card_union_add_card_inter _ _
  rw [← lateCompL_card_eq_sum S P_late, ← lateCompU_card_eq_sum S E P_late]
  calc
    (bankRelativeSurv S E P_late).card + (lateCompL S P_late).card + (lateCompU S E P_late).card
        = (bankRelativeSurv S E P_late).card + ((lateCompL S P_late).card + (lateCompU S E P_late).card) := by ring
    _ = (bankRelativeSurv S E P_late).card +
          ((lateCompL S P_late ∪ lateCompU S E P_late).card +
            (lateCompL S P_late ∩ lateCompU S E P_late).card) := by rw [← h2]
    _ = ((bankRelativeSurv S E P_late).card + (lateCompL S P_late ∪ lateCompU S E P_late).card) +
          (lateCompL S P_late ∩ lateCompU S E P_late).card := by ring
    _ = S.card + (lateCompL S P_late ∩ lateCompU S E P_late).card := by rw [h1]

/-- Bank-relative survivor lower bound incorporating any certified overlap credit `credit ≤ |L ∩ U|`. -/
theorem bankRelativeSurv_owner_plus_credit_lower_bound (S : Finset ℕ) (E : ℕ) (P_late : Finset ℕ)
    (credit : ℕ) (hcr : credit ≤ (lateCompL S P_late ∩ lateCompU S E P_late).card) :
    S.card + credit -
      ((∑ p ∈ P_late, (sameArmLPFSlice S P_late p).card) +
       (∑ p ∈ P_late, (upperArmLPFSlice S E P_late p).card)) ≤
      (bankRelativeSurv S E P_late).card := by
  refine Nat.sub_le_of_le_add ?_
  have hcons := bankRelativeSurv_omc_overlap_conservation S E P_late
  calc
    S.card + credit ≤ S.card + (lateCompL S P_late ∩ lateCompU S E P_late).card := Nat.add_le_add_left hcr S.card
    _ = (bankRelativeSurv S E P_late).card + (∑ p ∈ P_late, (sameArmLPFSlice S P_late p).card) +
          (∑ p ∈ P_late, (upperArmLPFSlice S E P_late p).card) := hcons.symm
    _ = (bankRelativeSurv S E P_late).card + ((∑ p ∈ P_late, (sameArmLPFSlice S P_late p).card) +
          (∑ p ∈ P_late, (upperArmLPFSlice S E P_late p).card)) := by ring

/-- Zero-credit bank-relative survivor lower bound from disjoint LPF owner slices. -/
theorem bankRelativeSurv_owner_lower_bound (S : Finset ℕ) (E : ℕ) (P_late : Finset ℕ) :
    S.card - ((∑ p ∈ P_late, (sameArmLPFSlice S P_late p).card) +
      (∑ p ∈ P_late, (upperArmLPFSlice S E P_late p).card)) ≤ (bankRelativeSurv S E P_late).card := by
  have h := bankRelativeSurv_owner_plus_credit_lower_bound S E P_late 0 (Nat.zero_le _); rwa [Nat.add_zero] at h

/-- Coarse raw-hit survivor lower bound following from disjoint owner-slice dominance. -/
theorem bankRelativeSurv_raw_lower_bound (S : Finset ℕ) (E : ℕ) (P_late : Finset ℕ) :
    S.card - ((∑ p ∈ P_late, (rawLowerHit S p).card) + (∑ p ∈ P_late, (rawUpperHit S E p).card)) ≤
      (bankRelativeSurv S E P_late).card := by
  have hL : (∑ p ∈ P_late, (sameArmLPFSlice S P_late p).card) ≤ ∑ p ∈ P_late, (rawLowerHit S p).card :=
    Finset.sum_le_sum fun p _ => sameArmLPFSlice_card_le_raw S P_late p
  have hU : (∑ p ∈ P_late, (upperArmLPFSlice S E P_late p).card) ≤ ∑ p ∈ P_late, (rawUpperHit S E p).card :=
    Finset.sum_le_sum fun p _ => upperArmLPFSlice_card_le_raw S E P_late p
  exact le_trans (Nat.sub_le_sub_left (Nat.add_le_add hL hU) S.card) (bankRelativeSurv_owner_lower_bound S E P_late)

/-- Physical bank completeness predicate: every composite arm in `S` has its true `minFac` in `P_late`. -/
def PhysicalCompleteBank (S : Finset ℕ) (E : ℕ) (P_late : Finset ℕ) : Prop :=
  ∀ x ∈ S, 2 ≤ x ∧ 2 ≤ E - x ∧ x < E ∧
    (¬ x.Prime → x.minFac ∈ P_late) ∧ (¬ (E - x).Prime → (E - x).minFac ∈ P_late)

/-- Physical `PA–PA` prime-pair subset of `S` relative to target `E`. -/
def physicalPAPASet (S : Finset ℕ) (E : ℕ) : Finset ℕ := S.filter (fun x => x.Prime ∧ (E - x).Prime)

private theorem not_prime_of_ge2_dvd_sq {p n : ℕ} (hp2 : 2 ≤ p) (hd : p ∣ n) (hsq : p * p ≤ n) :
    ¬ n.Prime := by
  intro hn; rcases hn.eq_one_or_self_of_dvd p hd with hp1 | rfl
  · rw [hp1] at hp2; exact Nat.not_le_of_gt (Nat.lt_succ_self 1) hp2
  · have hlt : p < p * p := by
      calc p = p * 1 := (Nat.mul_one p).symm
        _ < p * 2 := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self 1) (lt_of_lt_of_le (Nat.succ_pos 1) hp2)
        _ ≤ p * p := Nat.mul_le_mul_left p hp2
    exact Nat.not_le_of_gt hlt hsq

/-- Under bank completeness (with `∀ p ∈ P_late, 2 ≤ p`), bank-relative survival coincides with physical `PA–PA`. -/
theorem bankRelativeSurv_eq_physical_PA_PA_of_complete (S : Finset ℕ) (E : ℕ) (P_late : Finset ℕ)
    (hP2 : ∀ p ∈ P_late, 2 ≤ p) (hcomp : PhysicalCompleteBank S E P_late) :
    bankRelativeSurv S E P_late = physicalPAPASet S E := by
  ext x; simp only [bankRelativeSurv, physicalPAPASet, Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro ⟨hxS, hnot⟩; obtain ⟨hx2, hEx2, hxE, hmfL, hmfU⟩ := hcomp x hxS
    refine ⟨hxS, ?_, ?_⟩
    · match Nat.decidablePrime x with
      | Decidable.isTrue hpx => exact hpx
      | Decidable.isFalse hnx =>
          exfalso
          have hmf_sq : x.minFac * x.minFac ≤ x := by
            have h := Nat.minFac_sq_le_self (lt_of_lt_of_le (Nat.succ_pos 1) hx2) hnx; rwa [pow_two] at h
          exact hnot (Or.inl (Finset.mem_biUnion.mpr ⟨x.minFac, hmfL hnx,
            Finset.mem_filter.mpr ⟨hxS, Nat.minFac_dvd x, hmf_sq, fun q hq hlt hdq =>
              Nat.not_le_of_gt hlt (Nat.minFac_le_of_dvd (hP2 q hq) hdq)⟩⟩))
    · match Nat.decidablePrime (E - x) with
      | Decidable.isTrue hpEx => exact hpEx
      | Decidable.isFalse hnEx =>
          exfalso
          have hmf_sq : (E - x).minFac * (E - x).minFac ≤ E - x := by
            have h := Nat.minFac_sq_le_self (lt_of_lt_of_le (Nat.succ_pos 1) hEx2) hnEx; rwa [pow_two] at h
          exact hnot (Or.inr (Finset.mem_biUnion.mpr ⟨(E - x).minFac, hmfU hnEx,
            Finset.mem_filter.mpr ⟨hxS, hxE, Nat.minFac_dvd (E - x), hmf_sq, fun q hq hlt hdq =>
              Nat.not_le_of_gt hlt (Nat.minFac_le_of_dvd (hP2 q hq) hdq)⟩⟩))
  · rintro ⟨hxS, hpx, hpEx⟩; refine ⟨hxS, fun h => h.elim ?_ ?_⟩
    · intro hL; obtain ⟨p, hp, hxs⟩ := Finset.mem_biUnion.mp hL
      obtain ⟨_, hd, hsq, _⟩ := Finset.mem_filter.mp hxs; exact not_prime_of_ge2_dvd_sq (hP2 p hp) hd hsq hpx
    · intro hU; obtain ⟨p, hp, hxs⟩ := Finset.mem_biUnion.mp hU
      obtain ⟨_, _, hd, hsq, _⟩ := Finset.mem_filter.mp hxs; exact not_prime_of_ge2_dvd_sq (hP2 p hp) hd hsq hpEx

/-- Explicit `x = 35` control separating bank-relative survival from physical `PA–PA` when `5 ∉ P_late`. -/
theorem bank_incompleteness_counterexample_35 :
    7 ∣ 35 ∧ ¬ (7 * 7 ≤ 35) ∧ ¬ Nat.Prime 35 ∧ Nat.minFac 35 = 5 ∧ Nat.minFac 35 ∉ ({7} : Finset ℕ) := by
  have hmf5 : Nat.minFac 35 = 5 := by
    have hpr : (Nat.minFac 35).Prime := Nat.minFac_prime (by norm_num)
    have hd : Nat.minFac 35 ∣ 35 := Nat.minFac_dvd 35
    have hle : Nat.minFac 35 ≤ 5 := Nat.minFac_le_of_dvd (by norm_num) ⟨7, by norm_num⟩
    rcases eq_or_lt_of_le hpr.two_le with h2 | hgt2
    · exfalso; rw [← h2] at hd; exact (by norm_num : ¬ (2 ∣ 35)) hd
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt2) with h3 | hgt3
      · exfalso; rw [← h3] at hd; exact (by norm_num : ¬ (3 ∣ 35)) hd
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt3) with h4 | hgt4
        · exfalso; rw [← h4] at hd; exact (by norm_num : ¬ (4 ∣ 35)) hd
        · exact le_antisymm hle (Nat.succ_le_of_lt hgt4)
  refine ⟨⟨5, by norm_num⟩, by norm_num, ?_, hmf5, ?_⟩
  · intro hpr; exact (hpr.eq_one_or_self_of_dvd 5 ⟨7, by norm_num⟩).elim (by norm_num) (by norm_num)
  · rw [hmf5, Finset.mem_singleton]; norm_num

/-! ## Section 4: Promoted Prefix Inheritance, 3-Branch Joint Pulse & K-orial Disambiguation -/

/-- Promoted multi-primorial frame source sufficiency: for `P ≤ A` and `x < A * P`, composite `x` has `x.minFac < A`. -/
theorem promoted_frame_source {A P x : ℕ} (hP : P ≤ A) (hx : x < A * P)
    (hx2 : 2 ≤ x) (hn : ¬ x.Prime) : x.minFac < A :=
  recursive_prefix_minFac_lt hx2 (lt_of_lt_of_le hx (multi_primorial_self_contained_horizon hP)) hn

/-- Promoted multi-primorial frame residual: any `A`-rough divisor `m ≤ x < A * P` (`P ≤ A`) is `1` or prime. -/
theorem promoted_frame_residual {A P x m : ℕ} (hP : P ≤ A) (hx : x < A * P)
    (hm : 1 ≤ m) (hmx : m ≤ x) (hrough : ∀ p : ℕ, p.Prime → p ∣ m → A ≤ p) : m = 1 ∨ m.Prime :=
  strip_below_anchor_leaves_one_or_prime hm hmx
    (lt_of_lt_of_le hx (multi_primorial_self_contained_horizon hP)) hrough

/-- Inherited valuation depth on `minimalLockAnchor H B` for every `p ≤ H` and `1 ≤ r ≤ B`. -/
theorem inherited_depth {H B p r t : ℕ} (hp : p.Prime) (hpH : p ≤ H) (hr1 : 1 ≤ r) (hrB : r ≤ B) :
    vpNat p (t * minimalLockAnchor H B + r) = vpNat p r ∧
    (r < t * minimalLockAnchor H B → vpNat p (t * minimalLockAnchor H B - r) = vpNat p r) :=
  minimalLockAnchor_valuation_lock hp hpH hr1 hrB

/-- Complete three-branch collapse of `mirroredJointPulse S E p i j`. -/
theorem joint_pulse_three_branches (S : Finset ℤ) (E : ℤ) (p i j : ℕ) :
    mirroredJointPulse S E p i j =
      if (p : ℤ) ^ min i j ∣ E then
        if j ≤ i then maskedDepthCount S p i else ∑ x ∈ S, depthPulse p j (E - x)
      else 0 := by
  match (inferInstance : Decidable ((p : ℤ) ^ min i j ∣ E)) with
  | Decidable.isFalse hnd =>
      simp only [hnd, ↓reduceIte]; exact mirroredJointPulse_eq_zero_of_not_dvd S E p i j hnd
  | Decidable.isTrue hd =>
      simp only [hd, ↓reduceIte]
      rcases Nat.lt_or_ge i j with hij | hji
      · simp only [Nat.not_le_of_gt hij, ↓reduceIte]; rw [min_eq_left (Nat.le_of_lt hij)] at hd
        exact mirroredJointPulse_eq_right_of_lt S E p i j hij hd
      · simp only [hji, ↓reduceIte]; rw [min_eq_right hji] at hd
        exact mirroredJointPulse_eq_left_of_le S E p i j hji hd

/-- Exact disambiguation between K-orial (`korialProd`) and power-primorial (`squareorialAnchor`, `cuborialAnchor`) carriers. -/
theorem korial_vs_powerPrimorial_disambiguation :
    korialProd 1 5 = 120 ∧ squareorialAnchor.prod 2 = 36 ∧ cuborialAnchor.prod 2 = 216 ∧
    korialProd 1 5 ≠ squareorialAnchor.prod 2 ∧
    (∀ m : ℕ, squareorialAnchor.prod m = (primorialAnchor.prod m) ^ 2 ∧
      cuborialAnchor.prod m = (primorialAnchor.prod m) ^ 3) ∧
    (∀ a L B p r t : ℕ, 1 ≤ a → 2 * B ≤ L → p.Prime → p ≤ L → 1 ≤ r → r ≤ B →
      vpNat p (t * korialProd a L + r) = vpNat p r) := by
  have hk : korialProd 1 5 = 120 := rfl
  have hs : squareorialAnchor.prod 2 = 36 := rfl
  have hc : cuborialAnchor.prod 2 = 216 := rfl
  refine ⟨hk, hs, hc, ?_, sc_ef02_squareorial_cuborial_pow_identities,
    fun _ _ _ _ _ _ ha hL hp hpL hr1 hrB => (korialProd_uniform_valuation_lock ha hL hp hpL hr1 hrB).2.2.1⟩
  rw [hk, hs]; norm_num

end
end ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.PromotedConditionalResidualAndAllDegreeBonferroniBridge

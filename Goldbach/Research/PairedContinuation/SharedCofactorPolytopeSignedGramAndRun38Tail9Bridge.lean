module
public import Goldbach.Research.PairedContinuation.OrthogonalPulseBandIncompleteGramAndClippedPhaseBridge
public import Goldbach.Research.PairedContinuation.SingleFibreRamanujanEnergyAndMultiGroupResetBridge
public import Mathlib.Data.Nat.Sqrt

set_option autoImplicit false
namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.SharedCofactorPolytopeSignedGramAndRun38Tail9Bridge
open scoped BigOperators
open OrthogonalPulseBandIncompleteGramAndClippedPhaseBridge
  (orthPulseBandZ frameDivCountZ clippedPhaseCount_bounds incompleteFrame_gram_diag
   incompleteFrame_gram_offDiag_and_orthogonality frameDivCountZ_Ico_and_fullPeriod_orthogonality)
@[expose] public section

/-!
# `28-M2c` — Shared-Cofactor Polytope, Signed-Gram PSD & Run 38 Tail 9 Bridge
Pure discrete `ℕ / ℤ / ℚ` bridge (`LAW-4` / `LAW-5`, log-free): (1) Phase 4 shared-cofactor affine
`D = D₀ + ∑ 1_{b prime} V_b`, five-way tightening, sharp `N_- ≤ M ≤ N_- + N_0` vertex polytope,
chiral `W^±` (`mod 4`) transfer `D = D_+ + D_-`, & rational Gram PSD / Schur bound; (2) `Run 38`
`V3.3-LEG-01` head-tail covariance (`LMT-GUARD-11`) & clipped vs. complete-period Gram; (3) `Run 38`
`V3.3-LEG-02` `50`th-power Järviniemi `X^{7/50}` & prime-pronic shell-skip census; (4) `LMT-GUARD-13` & bundle.
-/

-- PRIVATE PURE-DISCRETE HELPERS (ZERO CONTINUOUS IMPORTS)
private theorem finset_cauchy_schwarz_rat {α : Type*} (A : Finset α) (f g : α → ℚ) :
    (∑ i ∈ A, f i * g i) ^ 2 ≤ (∑ i ∈ A, f i ^ 2) * (∑ i ∈ A, g i ^ 2) := by
  have hnn : (0 : ℚ) ≤ ∑ i ∈ A, ∑ j ∈ A, (f i * g j - f j * g i) ^ 2 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hrow : ∀ i ∈ A, ∑ j ∈ A, (f i * g j - f j * g i) ^ 2 = f i ^ 2 * (∑ j ∈ A, g j ^ 2) - 2 * (f i * g i) * (∑ j ∈ A, f j * g j) + g i ^ 2 * (∑ j ∈ A, f j ^ 2) := fun i _ => by
    rw [Finset.sum_congr rfl fun j _ => show (f i * g j - f j * g i) ^ 2 = f i ^ 2 * g j ^ 2 - 2 * (f i * g i) * (f j * g j) + g i ^ 2 * f j ^ 2 by ring, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  have hid : ∑ i ∈ A, ∑ j ∈ A, (f i * g j - f j * g i) ^ 2 = 2 * ((∑ i ∈ A, f i ^ 2) * (∑ j ∈ A, g j ^ 2) - (∑ i ∈ A, f i * g i) ^ 2) := by
    rw [Finset.sum_congr rfl hrow]; simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]; rw [show (∑ i ∈ A, 2 * (f i * g i)) = 2 * ∑ i ∈ A, f i * g i by rw [Finset.mul_sum]]; ring
  linarith
private theorem box_mul_bounds {v s : ℚ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : min 0 v ≤ s * v ∧ s * v ≤ max 0 v := by
  by_cases h : 0 ≤ v
  · rw [min_eq_left h, max_eq_right h]; exact ⟨mul_nonneg hs0 h, by nlinarith [mul_nonneg (sub_nonneg.mpr hs1) h]⟩
  · have hv : v ≤ 0 := le_of_lt (lt_of_not_ge h); rw [min_eq_right hv, max_eq_left hv]
    exact ⟨by nlinarith [mul_nonneg (sub_nonneg.mpr hs1) (neg_nonneg.mpr hv)], by nlinarith [mul_nonneg hs0 (neg_nonneg.mpr hv)]⟩
private theorem finset_three_way_sum {β M : Type*} [AddCommMonoid M] (B : Finset β) (P Q R : β → Prop)
    [DecidablePred P] [DecidablePred Q] [DecidablePred R] (g : β → M) (hPQ : ∀ b, Q b → ¬ P b) (hR : ∀ b, (¬ P b ∧ ¬ Q b) ↔ R b) :
    ∑ b ∈ B, g b = (∑ b ∈ B.filter P, g b) + (∑ b ∈ B.filter Q, g b) + (∑ b ∈ B.filter R, g b) := by
  have hfQ : (B.filter (fun b => ¬ P b)).filter Q = B.filter Q := by ext b; simp only [Finset.mem_filter]; exact ⟨fun ⟨⟨hb, _⟩, h⟩ => ⟨hb, h⟩, fun ⟨hb, h⟩ => ⟨⟨hb, hPQ b h⟩, h⟩⟩
  have hfR : (B.filter (fun b => ¬ P b)).filter (fun b => ¬ Q b) = B.filter R := by
    ext b; simp only [Finset.mem_filter]; exact ⟨fun ⟨⟨hb, h1⟩, h2⟩ => ⟨hb, (hR b).mp ⟨h1, h2⟩⟩, fun ⟨hb, hr⟩ => let ⟨h1, h2⟩ := (hR b).mpr hr; ⟨⟨hb, h1⟩, h2⟩⟩
  have h2 := Finset.sum_filter_add_sum_filter_not (B.filter (fun b => ¬ P b)) Q g; rw [hfQ, hfR] at h2
  rw [← Finset.sum_filter_add_sum_filter_not B P g, ← h2, add_assoc]
private theorem sign_split_sum {β M : Type*} [AddCommMonoid M] (B : Finset β) (V : β → ℚ) (g : β → M) :
    ∑ b ∈ B, g b = (∑ b ∈ B.filter (fun b => V b < 0), g b) + (∑ b ∈ B.filter (fun b => V b = 0), g b) + (∑ b ∈ B.filter (fun b => 0 < V b), g b) :=
  finset_three_way_sum B _ _ _ g (fun _ h0 hlt => by linarith) fun _ => ⟨fun ⟨h1, h2⟩ => lt_of_le_of_ne (le_of_not_gt h1) (Ne.symm h2), fun hgt => ⟨fun hlt => by linarith, fun h0 => by linarith⟩⟩

-- SECTION 1: SHARED-COFACTOR POLYTOPE, `N_- ≤ M ≤ N_- + N_0`, CHIRAL `W^±` & RATIONAL GRAM PSD
/-- Computable prime indicator `1_{b prime}`, free-relaxation vertices, chiral mod-`4` & rational Gram. -/
def sharedPrimeStatus (b : ℕ) : ℚ := if b.Prime then 1 else 0
def lowerVertexIndicator {β : Type*} (V : β → ℚ) (b : β) : ℚ := if V b < 0 then 1 else 0
def upperVertexIndicator {β : Type*} (V : β → ℚ) (b : β) : ℚ := if 0 < V b then 1 else 0
def chiralFour (n : ℕ) : ℤ := if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0
def finiteGramEntry {α β : Type*} (A : Finset α) (F : β → α → ℚ) (j k : β) : ℚ := ∑ i ∈ A, F j i * F k i
def finiteGramHead {α β : Type*} (A : Finset α) (F : β → α → ℚ) (j : β) : ℚ := ∑ i ∈ A, F j i

/-- **1. Shared-Cofactor Affine Displacement & Five-Way Coupled Containment (Phase 4):** -/
theorem shared_cofactor_affine_displacement_and_five_way {α β : Type*} (A : Finset α) (B : Finset β) (D₀ : ℚ) (status : β → ℚ) (hit : α → β → ℚ) :
    (D₀ + (∑ a ∈ A, ∑ b ∈ B, status b * hit a b) = D₀ + ∑ b ∈ B, status b * (∑ a ∈ A, hit a b)) ∧
    (∀ b : ℕ, (sharedPrimeStatus b = 0 ∨ sharedPrimeStatus b = 1) ∧ 0 ≤ sharedPrimeStatus b ∧ sharedPrimeStatus b ≤ 1) ∧
    (∀ (Bnat : Finset ℕ) (hitNat : α → ℕ → ℚ), D₀ + (∑ a ∈ A, ∑ b ∈ Bnat, sharedPrimeStatus b * hitNat a b) = D₀ + ∑ b ∈ Bnat, sharedPrimeStatus b * (∑ a ∈ A, hitNat a b)) ∧
    (∀ (p t : β → ℚ) (lam : ℚ), 0 ≤ lam → (∀ b ∈ B, 0 ≤ status b ∧ status b ≤ 1) →
      (∑ b ∈ B, (min 0 (p b) + lam * min 0 (t b))) ≤ (∑ b ∈ B, min 0 (p b + lam * t b)) ∧ (∑ b ∈ B, min 0 (p b + lam * t b)) ≤ (∑ b ∈ B, status b * (p b + lam * t b)) ∧
      (∑ b ∈ B, status b * (p b + lam * t b)) ≤ (∑ b ∈ B, max 0 (p b + lam * t b)) ∧ (∑ b ∈ B, max 0 (p b + lam * t b)) ≤ (∑ b ∈ B, (max 0 (p b) + lam * max 0 (t b)))) := by
  exact ⟨by apply congrArg (D₀ + ·); rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum],
    fun b => by unfold sharedPrimeStatus; by_cases h : b.Prime <;> simp [h],
    fun Bnat hitNat => by apply congrArg (D₀ + ·); rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum], fun p t lam hlam hs =>
    ⟨Finset.sum_le_sum fun b _ => le_min (by have := min_le_left 0 (p b); have ht := min_le_left 0 (t b); nlinarith [mul_nonneg hlam (neg_nonneg.mpr ht)]) (by have := min_le_right 0 (p b); have ht := min_le_right 0 (t b); nlinarith [mul_nonneg hlam (sub_nonneg.mpr ht)]),
      Finset.sum_le_sum fun b hb => (box_mul_bounds (hs b hb).1 (hs b hb).2).1, Finset.sum_le_sum fun b hb => (box_mul_bounds (hs b hb).1 (hs b hb).2).2,
      Finset.sum_le_sum fun b _ => max_le (by have := le_max_left 0 (p b); have ht := le_max_left 0 (t b); nlinarith [mul_nonneg hlam ht]) (by have := le_max_right 0 (p b); have ht := le_max_right 0 (t b); nlinarith [mul_nonneg hlam (sub_nonneg.mpr ht)])⟩⟩

/-- **2. Sharp Shared-Cofactor Vertex Polytope (`N_- ≤ M ≤ N_- + N_0`):** -/
theorem sharedCofactor_vertex_polytope_bracket_and_sharp_minimum {β : Type*} (B : Finset β) (V : β → ℚ) :
    let N_neg : ℕ := (B.filter (fun b => V b < 0)).card; let N_zero : ℕ := (B.filter (fun b => V b = 0)).card; let N_pos : ℕ := (B.filter (fun b => 0 < V b)).card
    (B.card = N_neg + N_zero + N_pos) ∧ (∑ b ∈ B, lowerVertexIndicator V b * V b = ∑ b ∈ B, min 0 (V b)) ∧ (∑ b ∈ B, upperVertexIndicator V b * V b = ∑ b ∈ B, max 0 (V b)) ∧
    (∀ x : β → ℚ, (∀ b ∈ B, 0 ≤ x b ∧ x b ≤ 1) →
      (∑ b ∈ B, min 0 (V b) ≤ ∑ b ∈ B, x b * V b ∧ ∑ b ∈ B, x b * V b ≤ ∑ b ∈ B, max 0 (V b)) ∧
      ((∑ b ∈ B, x b * V b = ∑ b ∈ B, min 0 (V b)) ↔ (∀ b ∈ B, V b < 0 → x b = 1) ∧ (∀ b ∈ B, 0 < V b → x b = 0)) ∧
      ((∑ b ∈ B, x b * V b = ∑ b ∈ B, min 0 (V b)) → (N_neg : ℚ) ≤ ∑ b ∈ B, x b ∧ ∑ b ∈ B, x b ≤ (N_neg : ℚ) + (N_zero : ℚ)) ∧
      ((∑ b ∈ B, x b < (N_neg : ℚ) ∨ (N_neg : ℚ) + (N_zero : ℚ) < ∑ b ∈ B, x b) → ∑ b ∈ B, min 0 (V b) < ∑ b ∈ B, x b * V b) ∧
      ((∑ b ∈ B, x b * V b = ∑ b ∈ B, max 0 (V b)) → (N_pos : ℚ) ≤ ∑ b ∈ B, x b ∧ ∑ b ∈ B, x b ≤ (N_pos : ℚ) + (N_zero : ℚ))) ∧
    (∀ M : ℚ, (N_neg : ℚ) ≤ M → M ≤ (N_neg : ℚ) + (N_zero : ℚ) →
      ∃ x : β → ℚ, (∀ b ∈ B, 0 ≤ x b ∧ x b ≤ 1) ∧ ∑ b ∈ B, x b = M ∧ ∑ b ∈ B, x b * V b = ∑ b ∈ B, min 0 (V b)) := by
  dsimp only; set N_neg : ℕ := (B.filter (fun b => V b < 0)).card; set N_zero : ℕ := (B.filter (fun b => V b = 0)).card; set N_pos : ℕ := (B.filter (fun b => 0 < V b)).card
  have hcard : B.card = N_neg + N_zero + N_pos := by simpa only [← Finset.card_eq_sum_ones] using sign_split_sum B V (fun _ => (1 : ℕ))
  have hlo_att : ∑ b ∈ B, lowerVertexIndicator V b * V b = ∑ b ∈ B, min 0 (V b) := Finset.sum_congr rfl fun b _ => by
    unfold lowerVertexIndicator
    by_cases h : V b < 0
    · rw [ite_eq_left h, one_mul, min_eq_right (le_of_lt h)]
    · rw [ite_eq_right h, zero_mul, min_eq_left (le_of_not_gt h)]
  have hhi_att : ∑ b ∈ B, upperVertexIndicator V b * V b = ∑ b ∈ B, max 0 (V b) := Finset.sum_congr rfl fun b _ => by
    unfold upperVertexIndicator
    by_cases h : 0 < V b
    · rw [ite_eq_left h, one_mul, max_eq_right (le_of_lt h)]
    · rw [ite_eq_right h, zero_mul, max_eq_left (le_of_not_gt h)]
  refine ⟨hcard, hlo_att, hhi_att, fun x hx => ?_, fun M hMl hMu => ?_⟩
  · have hlo : ∑ b ∈ B, min 0 (V b) ≤ ∑ b ∈ B, x b * V b := Finset.sum_le_sum fun b hb => (box_mul_bounds (hx b hb).1 (hx b hb).2).1
    have hhi : ∑ b ∈ B, x b * V b ≤ ∑ b ∈ B, max 0 (V b) := Finset.sum_le_sum fun b hb => (box_mul_bounds (hx b hb).1 (hx b hb).2).2
    have hsp := sign_split_sum B V x
    have s2_lo : 0 ≤ ∑ b ∈ B.filter (fun b => V b = 0), x b := Finset.sum_nonneg fun b hb => (hx b (Finset.mem_filter.mp hb).1).1
    have s2_hi : ∑ b ∈ B.filter (fun b => V b = 0), x b ≤ (N_zero : ℚ) := (Finset.sum_le_sum fun b hb => (hx b (Finset.mem_filter.mp hb).1).2).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul, mul_one])
    have hiff : (∑ b ∈ B, x b * V b = ∑ b ∈ B, min 0 (V b)) ↔ (∀ b ∈ B, V b < 0 → x b = 1) ∧ (∀ b ∈ B, 0 < V b → x b = 0) := by
      have hnn : ∀ b ∈ B, 0 ≤ x b * V b - min 0 (V b) := fun b hb => sub_nonneg.mpr (box_mul_bounds (hx b hb).1 (hx b hb).2).1
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib, Finset.sum_eq_zero_iff_of_nonneg hnn]
      refine ⟨fun hall => ⟨fun b hb hlt => ?_, fun b hb hgt => ?_⟩, fun ⟨hn, hp⟩ b hb => ?_⟩
      · have h0 := hall b hb; rw [min_eq_right (le_of_lt hlt)] at h0
        exact sub_eq_zero.mp ((mul_eq_zero.mp (by rw [sub_mul, one_mul]; linarith : (x b - 1) * V b = 0)).resolve_right (ne_of_lt hlt))
      · have h0 := hall b hb; rw [min_eq_left (le_of_lt hgt), sub_zero] at h0; exact (mul_eq_zero.mp h0).resolve_right (ne_of_gt hgt)
      · rcases lt_trichotomy (V b) 0 with hlt | heq | hgt
        · rw [min_eq_right (le_of_lt hlt), hn b hb hlt]; ring
        · rw [heq, mul_zero, min_self, sub_self]
        · rw [min_eq_left (le_of_lt hgt), hp b hb hgt]; ring
    have hmass_min : (∑ b ∈ B, x b * V b = ∑ b ∈ B, min 0 (V b)) → (N_neg : ℚ) ≤ ∑ b ∈ B, x b ∧ ∑ b ∈ B, x b ≤ (N_neg : ℚ) + (N_zero : ℚ) := fun hmin => by
      obtain ⟨hneg, hpos⟩ := hiff.mp hmin
      have s1 : ∑ b ∈ B.filter (fun b => V b < 0), x b = (N_neg : ℚ) := by rw [Finset.sum_congr rfl fun b hb => hneg b (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hb).2, Finset.sum_const, nsmul_eq_mul, mul_one]
      have s3 : ∑ b ∈ B.filter (fun b => 0 < V b), x b = 0 := Finset.sum_eq_zero fun b hb => hpos b (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hb).2
      exact ⟨by linarith, by linarith⟩
    have hmass_max : (∑ b ∈ B, x b * V b = ∑ b ∈ B, max 0 (V b)) → (N_pos : ℚ) ≤ ∑ b ∈ B, x b ∧ ∑ b ∈ B, x b ≤ (N_pos : ℚ) + (N_zero : ℚ) := fun hmax => by
      have hzero : ∀ b ∈ B, max 0 (V b) - x b * V b = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun b hb => sub_nonneg.mpr (box_mul_bounds (hx b hb).1 (hx b hb).2).2).mp (by rw [Finset.sum_sub_distrib, hmax, sub_self])
      have s1 : ∑ b ∈ B.filter (fun b => V b < 0), x b = 0 := Finset.sum_eq_zero fun b hb => by
        have h0 := hzero b (Finset.mem_filter.mp hb).1; rw [max_eq_left (le_of_lt (Finset.mem_filter.mp hb).2), zero_sub, neg_eq_zero] at h0; exact (mul_eq_zero.mp h0).resolve_right (ne_of_lt (Finset.mem_filter.mp hb).2)
      have hx1 : ∀ b ∈ B.filter (fun b => 0 < V b), x b = 1 := fun b hb => by
        have h0 := hzero b (Finset.mem_filter.mp hb).1; rw [max_eq_right (le_of_lt (Finset.mem_filter.mp hb).2)] at h0
        exact sub_eq_zero.mp ((mul_eq_zero.mp (by rw [sub_mul, one_mul]; linarith : (x b - 1) * V b = 0)).resolve_right (ne_of_gt (Finset.mem_filter.mp hb).2))
      have s3 : ∑ b ∈ B.filter (fun b => 0 < V b), x b = (N_pos : ℚ) := by rw [Finset.sum_congr rfl hx1, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact ⟨by linarith, by linarith⟩
    exact ⟨⟨hlo, hhi⟩, hiff, hmass_min, fun hout => lt_of_le_of_ne hlo fun heq => by have hbnd := hmass_min heq.symm; rcases hout with h1 | h2 <;> linarith, hmass_max⟩
  · let t : ℚ := if N_zero = 0 then 0 else (M - (N_neg : ℚ)) / (N_zero : ℚ)
    have ht : 0 ≤ t ∧ t ≤ 1 ∧ (N_zero : ℚ) * t = M - (N_neg : ℚ) := by
      dsimp only [t]; by_cases hz : N_zero = 0
      · rw [ite_eq_left hz]; have hNz0 : (N_zero : ℚ) = 0 := (by exact_mod_cast hz); exact ⟨by norm_num, by norm_num, by rw [hNz0, zero_mul]; linarith⟩
      · rw [ite_eq_right hz]; have hNzp : (0 : ℚ) < (N_zero : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)
        exact ⟨div_nonneg (by linarith) hNzp.le, (div_le_one hNzp).mpr (by linarith), mul_div_cancel₀ _ (ne_of_gt hNzp)⟩
    let x : β → ℚ := fun b => if V b < 0 then 1 else if V b = 0 then t else 0
    refine ⟨x, fun b _ => ?_, ?_, Finset.sum_congr rfl fun b _ => ?_⟩
    · dsimp only [x]; by_cases h1 : V b < 0
      · rw [ite_eq_left h1]; exact ⟨by norm_num, by norm_num⟩
      · rw [ite_eq_right h1]; by_cases h2 : V b = 0
        · rw [ite_eq_left h2]; exact ⟨ht.1, ht.2.1⟩
        · rw [ite_eq_right h2]; exact ⟨by norm_num, by norm_num⟩
    · rw [sign_split_sum B V x]
      have hx1 : ∀ b ∈ B.filter (fun b => V b < 0), x b = 1 := fun b hb => by dsimp only [x]; exact ite_eq_left (Finset.mem_filter.mp hb).2
      have hxt : ∀ b ∈ B.filter (fun b => V b = 0), x b = t := fun b hb => by dsimp only [x]; rw [ite_eq_right (fun hlt => by linarith [(Finset.mem_filter.mp hb).2]), ite_eq_left (Finset.mem_filter.mp hb).2]
      have s1 : ∑ b ∈ B.filter (fun b => V b < 0), x b = (N_neg : ℚ) := by rw [Finset.sum_congr rfl hx1, Finset.sum_const, nsmul_eq_mul, mul_one]
      have s2 : ∑ b ∈ B.filter (fun b => V b = 0), x b = (N_zero : ℚ) * t := by rw [Finset.sum_congr rfl hxt, Finset.sum_const, nsmul_eq_mul]
      have s3 : ∑ b ∈ B.filter (fun b => 0 < V b), x b = 0 := Finset.sum_eq_zero fun b hb => by dsimp only [x]; rw [ite_eq_right (fun hlt => by linarith [(Finset.mem_filter.mp hb).2]), ite_eq_right (fun heq => by linarith [(Finset.mem_filter.mp hb).2])]
      rw [s1, s2, s3, ht.2.2]; ring
    · dsimp only [x]; rcases lt_trichotomy (V b) 0 with hlt | heq | hgt
      · rw [ite_eq_left hlt, one_mul, min_eq_right (le_of_lt hlt)]
      · rw [ite_eq_right (fun h1 => by linarith), ite_eq_left heq, heq, mul_zero, min_self]
      · rw [ite_eq_right (fun h1 => by linarith), ite_eq_right (fun h2 => by linarith), zero_mul, min_eq_left (le_of_lt hgt)]

/-- **3. Chiral `W^±` (`mod 4`) Multiplicativity & Total Displacement Transfer (`D = D_+ + D_-`):** -/
theorem chiralFour_multiplicative_and_odd_displacement_transfer (B : Finset ℕ) (D₀_plus D₀_minus : ℚ) (status V : ℕ → ℚ) :
    (∀ a b : ℕ, chiralFour (a * b) = chiralFour a * chiralFour b) ∧ (∀ j a b : ℕ, chiralFour (j * a * b) = chiralFour j * chiralFour a * chiralFour b) ∧
    (∀ j a b : ℕ, a % 2 = 1 → b % 2 = 1 → (((j * a * b) % 4 = 0 ∨ (j * a * b) % 4 = 2) ↔ (j % 4 = 0 ∨ j % 4 = 2))) ∧
    (let S_plus := ∑ b ∈ B.filter (fun b => b % 4 = 1), status b * V b; let S_minus := ∑ b ∈ B.filter (fun b => b % 4 = 3), status b * V b; let S_even := ∑ b ∈ B.filter (fun b => b % 2 = 0), status b * V b
     (D₀_plus + D₀_minus) + ∑ b ∈ B, status b * V b = (D₀_plus + S_plus) + (D₀_minus + S_minus) + S_even ∧ (∑ b ∈ B, (chiralFour b : ℚ) * (status b * V b) = S_plus - S_minus) ∧
     ((∀ b ∈ B, b % 2 = 1) → S_even = 0 ∧ (D₀_plus + D₀_minus) + ∑ b ∈ B, status b * V b = (D₀_plus + S_plus) + (D₀_minus + S_minus) ∧
       2 * S_plus = (∑ b ∈ B, status b * V b) + ∑ b ∈ B, (chiralFour b : ℚ) * (status b * V b) ∧ 2 * S_minus = (∑ b ∈ B, status b * V b) - ∑ b ∈ B, (chiralFour b : ℚ) * (status b * V b))) := by
  have hmul : ∀ a b : ℕ, chiralFour (a * b) = chiralFour a * chiralFour b := fun a b => by
    have ha := Nat.mod_lt a (by norm_num : 0 < 4); have hb := Nat.mod_lt b (by norm_num : 0 < 4); interval_cases hA : a % 4 <;> interval_cases hB : b % 4 <;> simp [chiralFour, Nat.mul_mod, hA, hB]
  have heven : ∀ n : ℕ, (n % 4 = 0 ∨ n % 4 = 2) ↔ n % 2 = 0 := fun n => by
    have hlt : n % 4 < 4 := Nat.mod_lt n (by norm_num); have hmod : (n % 4) % 2 = n % 2 := Nat.mod_mod_of_dvd n (by norm_num : 2 ∣ 4); interval_cases n % 4 <;> (rw [← hmod]; simp)
  have hmod4 : ∀ g : ℕ → ℚ, ∑ b ∈ B, g b = (∑ b ∈ B.filter (fun b => b % 4 = 1), g b) + (∑ b ∈ B.filter (fun b => b % 4 = 3), g b) + (∑ b ∈ B.filter (fun b => b % 2 = 0), g b) :=
    fun g => finset_three_way_sum B _ _ _ g (fun _ h3 h1 => by linarith) fun b => by
      have hlt : b % 4 < 4 := Nat.mod_lt b (by norm_num); have hmod : (b % 4) % 2 = b % 2 := Nat.mod_mod_of_dvd b (by norm_num : 2 ∣ 4); interval_cases b % 4 <;> (rw [← hmod]; simp)
  refine ⟨hmul, fun j a b => by rw [hmul, hmul], fun j a b ha hb => (heven _).trans ((by simp [Nat.mul_mod, ha, hb] : (j * a * b) % 2 = 0 ↔ j % 2 = 0).trans (heven _).symm), ?_⟩
  dsimp only; have hsp := hmod4 (fun b => status b * V b)
  have hchi : ∑ b ∈ B, (chiralFour b : ℚ) * (status b * V b) = (∑ b ∈ B.filter (fun b => b % 4 = 1), status b * V b) - (∑ b ∈ B.filter (fun b => b % 4 = 3), status b * V b) := by
    rw [hmod4 (fun b => (chiralFour b : ℚ) * (status b * V b))]
    have c1 : ∑ b ∈ B.filter (fun b => b % 4 = 1), (chiralFour b : ℚ) * (status b * V b) = ∑ b ∈ B.filter (fun b => b % 4 = 1), status b * V b := Finset.sum_congr rfl fun b hb => by unfold chiralFour; rw [ite_eq_left (Finset.mem_filter.mp hb).2]; push_cast; ring
    have c3 : ∑ b ∈ B.filter (fun b => b % 4 = 3), (chiralFour b : ℚ) * (status b * V b) = -(∑ b ∈ B.filter (fun b => b % 4 = 3), status b * V b) := by rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun b hb => by unfold chiralFour; rw [ite_eq_right (fun h1 => by linarith [(Finset.mem_filter.mp hb).2]), ite_eq_left (Finset.mem_filter.mp hb).2]; push_cast; ring
    have ce : ∑ b ∈ B.filter (fun b => b % 2 = 0), (chiralFour b : ℚ) * (status b * V b) = 0 := Finset.sum_eq_zero fun b hb => by have h02 := (heven b).mpr (Finset.mem_filter.mp hb).2; unfold chiralFour; rw [ite_eq_right (fun h1 => by rcases h02 with h0 | h2 <;> linarith), ite_eq_right (fun h3 => by rcases h02 with h0 | h2 <;> linarith)]; push_cast; ring
    rw [c1, c3, ce]; ring
  refine ⟨by linarith, hchi, fun hodd => ?_⟩
  have hSe : ∑ b ∈ B.filter (fun b => b % 2 = 0), status b * V b = 0 := Finset.sum_eq_zero fun b hb => by
    exfalso; have := hodd b (Finset.mem_filter.mp hb).1; linarith [(Finset.mem_filter.mp hb).2]
  exact ⟨hSe, by linarith, by linarith, by linarith⟩

/-- **4. Rational Gram PSD & Schur Complement Survivor Upper Bound (Phase 4):** -/
theorem finite_gram_psd_and_rational_schur_survivor_upper {α β : Type*} (A : Finset α) (B : Finset β) (F : β → α → ℚ) (w : β → ℚ) :
    ((∑ j ∈ B, ∑ k ∈ B, w j * finiteGramEntry A F j k * w k) = ∑ i ∈ A, (∑ j ∈ B, w j * F j i) ^ 2) ∧ (0 ≤ ∑ j ∈ B, ∑ k ∈ B, w j * finiteGramEntry A F j k * w k) ∧
    ((∀ j ∈ B, ∑ k ∈ B, finiteGramEntry A F j k * w k = finiteGramHead A F j) →
      (∑ i ∈ A, (1 - ∑ j ∈ B, w j * F j i) ^ 2 = (A.card : ℚ) - ∑ j ∈ B, finiteGramHead A F j * w j) ∧ (0 ≤ (A.card : ℚ) - ∑ j ∈ B, finiteGramHead A F j * w j) ∧
      (∀ live : α → ℚ, (∀ i ∈ A, live i = 0 ∨ live i = 1) → (∀ j ∈ B, ∑ i ∈ A, live i * F j i = 0) → ∑ i ∈ A, live i ≤ (A.card : ℚ) - ∑ j ∈ B, finiteGramHead A F j * w j)) := by
  have hpsd_eq : (∑ j ∈ B, ∑ k ∈ B, w j * finiteGramEntry A F j k * w k) = ∑ i ∈ A, (∑ j ∈ B, w j * F j i) ^ 2 := by
    calc (∑ j ∈ B, ∑ k ∈ B, w j * finiteGramEntry A F j k * w k) = ∑ j ∈ B, ∑ k ∈ B, ∑ i ∈ A, w j * F j i * w k * F k i := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp only [finiteGramEntry, Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ j ∈ B, ∑ i ∈ A, ∑ k ∈ B, w j * F j i * w k * F k i := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i ∈ A, ∑ j ∈ B, ∑ k ∈ B, w j * F j i * w k * F k i := Finset.sum_comm
      _ = ∑ i ∈ A, (∑ j ∈ B, w j * F j i) ^ 2 := Finset.sum_congr rfl fun _ _ => by rw [pow_two, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  refine ⟨hpsd_eq, by rw [hpsd_eq]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _, fun normal => ?_⟩
  let T : α → ℚ := fun i => ∑ j ∈ B, w j * F j i
  have hT : (∑ i ∈ A, T i) = ∑ j ∈ B, finiteGramHead A F j * w j := by dsimp only [T]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => by unfold finiteGramHead; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hT2 : (∑ i ∈ A, (T i) ^ 2) = ∑ j ∈ B, finiteGramHead A F j * w j := by dsimp only [T]; rw [← hpsd_eq]; exact Finset.sum_congr rfl fun j hj => by rw [(show (∑ k ∈ B, w j * finiteGramEntry A F j k * w k) = w j * ∑ k ∈ B, finiteGramEntry A F j k * w k by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring), normal j hj, mul_comm]
  have hres : ∑ i ∈ A, (1 - T i) ^ 2 = (A.card : ℚ) - ∑ j ∈ B, finiteGramHead A F j * w j := by rw [Finset.sum_congr rfl fun i _ => show (1 - T i) ^ 2 = 1 - 2 * T i + (T i) ^ 2 by ring]; simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]; rw [hT, hT2]; ring
  have hschur : 0 ≤ (A.card : ℚ) - ∑ j ∈ B, finiteGramHead A F j * w j := by rw [← hres]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨hres, hschur, fun live hlive horth => ?_⟩
  let R : α → ℚ := fun i => 1 - T i; let S : ℚ := ∑ i ∈ A, live i
  have hs0 : 0 ≤ S := Finset.sum_nonneg fun i hi => by rcases hlive i hi with h | h <;> simp [h]
  have hsq : ∑ i ∈ A, live i ^ 2 = S := Finset.sum_congr rfl fun i hi => by rcases hlive i hi with h | h <;> simp [h]
  have hor : ∑ i ∈ A, live i * R i = S := by
    dsimp only [R, S]; simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
    have hz : ∑ i ∈ A, live i * T i = 0 := by
      dsimp only [T]
      calc ∑ i ∈ A, live i * (∑ j ∈ B, w j * F j i) = ∑ i ∈ A, ∑ j ∈ B, live i * (w j * F j i) := Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum]
        _ = ∑ j ∈ B, ∑ i ∈ A, live i * (w j * F j i) := Finset.sum_comm
        _ = ∑ j ∈ B, w j * (∑ i ∈ A, live i * F j i) := Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = 0 := Finset.sum_eq_zero fun j hj => by rw [horth j hj, mul_zero]
    rw [hz, sub_zero]
  have hresR : ∑ i ∈ A, R i ^ 2 = (A.card : ℚ) - ∑ j ∈ B, finiteGramHead A F j * w j := hres
  have hcs := finset_cauchy_schwarz_rat A live R; rw [hor, hsq, hresR] at hcs
  by_cases hSz : S = 0
  · change S ≤ _; rw [hSz]; exact hschur
  · have hSp : 0 < S := lt_of_le_of_ne hs0 (Ne.symm hSz); change S ≤ _; nlinarith

-- SECTION 2: `Run 38` `V3.3-LEG-01` — HEAD-TAIL COVARIANCE & CLIPPED VS. COMPLETE-PERIOD GRAM
/-- Exact pure-`ℤ` pulse-band Gram entry `G_F(p; e, f) = ∑_{X ∈ F} H_{p,e}(X) H_{p,f}(X)`. -/
def pulseBandGramZ (F : Finset ℤ) (p e f : ℕ) : ℤ := ∑ X ∈ F, orthPulseBandZ p e X * orthPulseBandZ p f X

/-- **5. `Run 38` `V3.3-LEG-01` Coupled Head-Tail Covariance Cancellation (`LMT-GUARD-11`):** -/
theorem coupled_headTail_covariance_energy_cancellation {ι : Type*} (S : Finset ι) (dh dt : ι → ℚ) (Δh Δt : ℚ) (a b : ℤ) :
    ((Δh + Δt) ^ 2 = Δh ^ 2 + 2 * Δh * Δt + Δt ^ 2 ∧ ((Δh + Δt) ^ 2 ≤ Δh ^ 2 + Δt ^ 2 ↔ 2 * Δh * Δt ≤ 0) ∧
      ((Δh + Δt) ^ 2 < Δh ^ 2 + Δt ^ 2 ↔ 2 * Δh * Δt < 0) ∧ (2 * Δh * Δt ≤ 0 → (Δh + Δt) ^ 2 ≤ Δh ^ 2 + Δt ^ 2 ∧ Δh ^ 2 + Δt ^ 2 ≤ (|Δh| + |Δt|) ^ 2)) ∧
    ((a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 ∧ (2 * a * b ≤ 0 → (a + b) ^ 2 ≤ a ^ 2 + b ^ 2) ∧ (2 * a * b < 0 → (a + b) ^ 2 < a ^ 2 + b ^ 2)) ∧
    (∑ i ∈ S, (dh i + dt i) ^ 2 = (∑ i ∈ S, dh i ^ 2) + 2 * (∑ i ∈ S, dh i * dt i) + (∑ i ∈ S, dt i ^ 2) ∧
      ((∑ i ∈ S, (dh i + dt i) ^ 2 ≤ (∑ i ∈ S, dh i ^ 2) + (∑ i ∈ S, dt i ^ 2)) ↔ 2 * (∑ i ∈ S, dh i * dt i) ≤ 0) ∧
      ((∑ i ∈ S, (dh i + dt i) ^ 2 < (∑ i ∈ S, dh i ^ 2) + (∑ i ∈ S, dt i ^ 2)) ↔ 2 * (∑ i ∈ S, dh i * dt i) < 0)) := by
  have hq : (Δh + Δt) ^ 2 = Δh ^ 2 + 2 * Δh * Δt + Δt ^ 2 := (by ring); have hz : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by ring
  have htri : Δh ^ 2 + Δt ^ 2 ≤ (|Δh| + |Δt|) ^ 2 := by
    rcases le_total 0 Δh with hh | hh <;> rcases le_total 0 Δt with ht | ht
    · rw [abs_of_nonneg hh, abs_of_nonneg ht]; nlinarith
    · rw [abs_of_nonneg hh, abs_of_nonpos ht]; nlinarith
    · rw [abs_of_nonpos hh, abs_of_nonneg ht]; nlinarith
    · rw [abs_of_nonpos hh, abs_of_nonpos ht]; nlinarith
  have hsum : ∑ i ∈ S, (dh i + dt i) ^ 2 = (∑ i ∈ S, dh i ^ 2) + 2 * (∑ i ∈ S, dh i * dt i) + (∑ i ∈ S, dt i ^ 2) := by
    rw [Finset.sum_congr rfl fun i _ => show (dh i + dt i) ^ 2 = dh i ^ 2 + 2 * (dh i * dt i) + dt i ^ 2 by ring, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  exact ⟨⟨hq, ⟨fun h => by linarith, fun h => by linarith⟩, ⟨fun h => by linarith, fun h => by linarith⟩, fun h => ⟨by linarith, htri⟩⟩,
    ⟨hz, fun h => by linarith, fun h => by linarith⟩, ⟨hsum, ⟨fun h => by linarith, fun h => by linarith⟩, ⟨fun h => by linarith, fun h => by linarith⟩⟩⟩

/-- **6. `Run 38` `V3.3-LEG-01` Clipped vs. Complete-Period Pulse-Band Gram Separation (`27-M3d` Wired):** -/
theorem clipped_vs_completePeriod_pulseGram_discrepancy (F : Finset ℤ) (E : Finset ℕ) (p : ℕ) (c : ℕ → ℤ) (hE : ∀ e ∈ E, 1 ≤ e) :
    let Diag : ℤ := ∑ e ∈ E, c e ^ 2 * ((p : ℤ) * ((p : ℤ) - 2) * frameDivCountZ F p e + frameDivCountZ F p (e - 1))
    let Off : ℤ := 2 * ∑ e ∈ E, ∑ f ∈ E.filter (fun f => e < f), c e * c f * (((p : ℤ) - 1) * ((p : ℤ) * frameDivCountZ F p f - frameDivCountZ F p (f - 1)))
    (∑ X ∈ F, (∑ e ∈ E, c e * orthPulseBandZ p e X) ^ 2 = Diag + Off) ∧
    (|(∑ X ∈ F, (∑ e ∈ E, c e * orthPulseBandZ p e X) ^ 2) - Diag| ≤ 2 * ∑ e ∈ E, ∑ f ∈ E.filter (fun f => e < f), |c e * c f * (((p : ℤ) - 1) * ((p : ℤ) * frameDivCountZ F p f - frameDivCountZ F p (f - 1)))|) ∧
    (1 ≤ p → ∀ (t₀ J : ℤ) (e f : ℕ), 0 ≤ J → 1 ≤ e → e < f →
      |(p : ℤ) * frameDivCountZ (Finset.Ico t₀ (t₀ + J)) p f - frameDivCountZ (Finset.Ico t₀ (t₀ + J)) p (f - 1)| ≤ (p : ℤ) ∧
      |pulseBandGramZ (Finset.Ico t₀ (t₀ + J)) p e f| ≤ ((p : ℤ) - 1) * (p : ℤ)) ∧
    (1 ≤ p → ∀ (t₀ k : ℤ) (f_max : ℕ), 0 ≤ k → (∀ e ∈ E, e ≤ f_max) →
      let Fper := Finset.Ico t₀ (t₀ + k * ((p ^ f_max : ℕ) : ℤ))
      ∑ X ∈ Fper, (∑ e ∈ E, c e * orthPulseBandZ p e X) ^ 2 = ∑ e ∈ E, c e ^ 2 * ((p : ℤ) * ((p : ℤ) - 2) * frameDivCountZ Fper p e + frameDivCountZ Fper p (e - 1))) := by
  have hsplit_any : ∀ (F' : Finset ℤ), ∑ X ∈ F', (∑ e ∈ E, c e * orthPulseBandZ p e X) ^ 2 =
      (∑ e ∈ E, c e ^ 2 * ((p : ℤ) * ((p : ℤ) - 2) * frameDivCountZ F' p e + frameDivCountZ F' p (e - 1))) + 2 * ∑ e ∈ E, ∑ f ∈ E.filter (fun f => e < f), c e * c f * pulseBandGramZ F' p e f := fun F' => by
    have hexp : ∑ X ∈ F', (∑ e ∈ E, c e * orthPulseBandZ p e X) ^ 2 = ∑ e ∈ E, ∑ f ∈ E, c e * c f * pulseBandGramZ F' p e f := by
      calc ∑ X ∈ F', (∑ e ∈ E, c e * orthPulseBandZ p e X) ^ 2 = ∑ X ∈ F', ∑ e ∈ E, ∑ f ∈ E, c e * c f * (orthPulseBandZ p e X * orthPulseBandZ p f X) :=
            Finset.sum_congr rfl fun _ _ => by rw [pow_two, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = ∑ e ∈ E, ∑ X ∈ F', ∑ f ∈ E, c e * c f * (orthPulseBandZ p e X * orthPulseBandZ p f X) := Finset.sum_comm
        _ = ∑ e ∈ E, ∑ f ∈ E, ∑ X ∈ F', c e * c f * (orthPulseBandZ p e X * orthPulseBandZ p f X) := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ e ∈ E, ∑ f ∈ E, c e * c f * pulseBandGramZ F' p e f := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by unfold pulseBandGramZ; rw [Finset.mul_sum]
    let g : ℕ → ℕ → ℤ := fun e f => c e * c f * pulseBandGramZ F' p e f
    have hsym : ∀ e f : ℕ, g e f = g f e := fun e f => by dsimp only [g]; unfold pulseBandGramZ; rw [show (∑ X ∈ F', orthPulseBandZ p e X * orthPulseBandZ p f X) = ∑ X ∈ F', orthPulseBandZ p f X * orthPulseBandZ p e X from Finset.sum_congr rfl fun _ _ => mul_comm _ _]; ring
    have hrow : ∀ e ∈ E, ∑ f ∈ E, g e f = g e e + (∑ f ∈ E.filter (fun f => e < f), g e f) + (∑ f ∈ E.filter (fun f => f < e), g e f) := fun e he => by
      have hfeq : E.filter (fun f => f = e) = {e} := by ext f; simp only [Finset.mem_filter, Finset.mem_singleton]; exact ⟨fun ⟨_, h⟩ => h, fun h => by rw [h]; exact ⟨he, rfl⟩⟩
      simpa only [hfeq, Finset.sum_singleton] using finset_three_way_sum E (fun f => f = e) (fun f => e < f) (fun f => f < e) (g e)
        (fun _ hlt heq => by linarith) fun _ => ⟨fun ⟨h1, h2⟩ => lt_of_le_of_ne (le_of_not_gt h2) h1, fun hlt => ⟨fun heq => by linarith, fun hgt => by linarith⟩⟩
    have hlow : ∑ e ∈ E, ∑ f ∈ E.filter (fun f => f < e), g e f = ∑ e ∈ E, ∑ f ∈ E.filter (fun f => e < f), g e f := by
      calc ∑ e ∈ E, ∑ f ∈ E.filter (fun f => f < e), g e f = ∑ e ∈ E, ∑ f ∈ E, if f < e then g e f else 0 := Finset.sum_congr rfl fun _ _ => by rw [Finset.sum_filter]
        _ = ∑ f ∈ E, ∑ e ∈ E, if f < e then g e f else 0 := Finset.sum_comm
        _ = ∑ f ∈ E, ∑ e ∈ E, if f < e then g f e else 0 := Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun e _ => by rw [hsym e f]
        _ = ∑ f ∈ E, ∑ e ∈ E.filter (fun e => f < e), g f e := Finset.sum_congr rfl fun _ _ => by rw [← Finset.sum_filter]
    have hdiag : ∀ e ∈ E, g e e = c e ^ 2 * ((p : ℤ) * ((p : ℤ) - 2) * frameDivCountZ F' p e + frameDivCountZ F' p (e - 1)) := fun e he => by dsimp only [g]; unfold pulseBandGramZ; rw [show (∑ X ∈ F', orthPulseBandZ p e X * orthPulseBandZ p e X) = ∑ X ∈ F', (orthPulseBandZ p e X) ^ 2 from Finset.sum_congr rfl fun _ _ => (pow_two _).symm, incompleteFrame_gram_diag F' p e (hE e he)]; ring
    rw [hexp, Finset.sum_congr rfl hrow, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_congr rfl hdiag, hlow]; ring
  have hF_eq : ∑ X ∈ F, (∑ e ∈ E, c e * orthPulseBandZ p e X) ^ 2 = (∑ e ∈ E, c e ^ 2 * ((p : ℤ) * ((p : ℤ) - 2) * frameDivCountZ F p e + frameDivCountZ F p (e - 1))) +
      2 * ∑ e ∈ E, ∑ f ∈ E.filter (fun f => e < f), c e * c f * (((p : ℤ) - 1) * ((p : ℤ) * frameDivCountZ F p f - frameDivCountZ F p (f - 1))) := by
    rw [hsplit_any F, show (∑ e ∈ E, ∑ f ∈ E.filter (fun f => e < f), c e * c f * pulseBandGramZ F p e f) = ∑ e ∈ E, ∑ f ∈ E.filter (fun f => e < f), c e * c f * (((p : ℤ) - 1) * ((p : ℤ) * frameDivCountZ F p f - frameDivCountZ F p (f - 1))) from
      Finset.sum_congr rfl fun e he => Finset.sum_congr rfl fun f hf => by unfold pulseBandGramZ; rw [(incompleteFrame_gram_offDiag_and_orthogonality F p e f (hE e he) (Finset.mem_filter.mp hf).2).1]]
  refine ⟨hF_eq, ?_, fun hp t₀ J e f hJ he hef => ?_, fun hp t₀ k f_max hk hfmax => ?_⟩
  · rw [hF_eq, add_sub_cancel_left, abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)) (by norm_num)
  · have hpZ : (1 : ℤ) ≤ (p : ℤ) := (by exact_mod_cast hp); have hp1 : (0 : ℤ) ≤ (p : ℤ) - 1 := by linarith
    have hpf : (0 : ℤ) < ((p ^ f : ℕ) : ℤ) := (by exact_mod_cast pow_pos hp f); have hpf1 : (0 : ℤ) < ((p ^ (f - 1) : ℕ) : ℤ) := by exact_mod_cast pow_pos hp (f - 1)
    have hpow : ((p ^ f : ℕ) : ℤ) = (p : ℤ) * ((p ^ (f - 1) : ℕ) : ℤ) := by
      have hnat : p ^ f = p * p ^ (f - 1) := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (le_trans he (le_of_lt hef))]
      rw [hnat, Nat.cast_mul]
    obtain ⟨hlo_f, hhi_f⟩ := (clippedPhaseCount_bounds t₀ J 0 ((p ^ f : ℕ) : ℤ) hpf).2; obtain ⟨hlo_f1, hhi_f1⟩ := (clippedPhaseCount_bounds t₀ J 0 ((p ^ (f - 1) : ℕ) : ℤ) hpf1).2
    rw [← (frameDivCountZ_Ico_and_fullPeriod_orthogonality t₀ hp).1 J f hJ] at hlo_f hhi_f; rw [← (frameDivCountZ_Ico_and_fullPeriod_orthogonality t₀ hp).1 J (f - 1) hJ] at hlo_f1 hhi_f1
    set q := Int.ediv J ((p ^ f : ℕ) : ℤ)
    have hdiv_lo : q * (p : ℤ) ≤ Int.ediv J ((p ^ (f - 1) : ℕ) : ℤ) := (Int.le_ediv_iff_mul_le hpf1).mpr (by rw [mul_assoc, ← hpow]; exact (Int.le_ediv_iff_mul_le hpf).mp le_rfl)
    have hdiv_hi : Int.ediv J ((p ^ (f - 1) : ℕ) : ℤ) + 1 ≤ (q + 1) * (p : ℤ) := Int.add_one_le_of_lt ((Int.ediv_lt_iff_lt_mul hpf1).mpr (by rw [mul_assoc, ← hpow]; exact (Int.ediv_lt_iff_lt_mul hpf).mp (lt_add_one q)))
    have hpm_lo : (p : ℤ) * q ≤ (p : ℤ) * frameDivCountZ (Finset.Ico t₀ (t₀ + J)) p f := mul_le_mul_of_nonneg_left hlo_f (by linarith)
    have hpm_hi : (p : ℤ) * frameDivCountZ (Finset.Ico t₀ (t₀ + J)) p f ≤ (p : ℤ) * (q + 1) := mul_le_mul_of_nonneg_left hhi_f (by linarith)
    have hm1 : (p : ℤ) * q = q * (p : ℤ) := (by ring); have hm2 : (p : ℤ) * (q + 1) = q * (p : ℤ) + (p : ℤ) := (by ring); have hm3 : (q + 1) * (p : ℤ) = q * (p : ℤ) + (p : ℤ) := by ring
    have hdisc : |(p : ℤ) * frameDivCountZ (Finset.Ico t₀ (t₀ + J)) p f - frameDivCountZ (Finset.Ico t₀ (t₀ + J)) p (f - 1)| ≤ (p : ℤ) := abs_le.mpr ⟨by linarith, by linarith⟩
    refine ⟨hdisc, ?_⟩; unfold pulseBandGramZ; rw [(incompleteFrame_gram_offDiag_and_orthogonality _ p e f he hef).1, abs_mul, abs_of_nonneg hp1]; exact mul_le_mul_of_nonneg_left hdisc hp1
  · dsimp only; rw [hsplit_any (Finset.Ico t₀ (t₀ + k * ((p ^ f_max : ℕ) : ℤ)))]
    have hoff0 : ∑ e ∈ E, ∑ f ∈ E.filter (fun f => e < f), c e * c f * pulseBandGramZ (Finset.Ico t₀ (t₀ + k * ((p ^ f_max : ℕ) : ℤ))) p e f = 0 :=
      Finset.sum_eq_zero fun e he => Finset.sum_eq_zero fun f hf => by
        have hlt := (Finset.mem_filter.mp hf).2; have hfm : f ≤ f_max := hfmax f (Finset.mem_filter.mp hf).1
        have hsplit_p : ((p ^ f_max : ℕ) : ℤ) = ((p ^ (f_max - f) : ℕ) : ℤ) * ((p ^ f : ℕ) : ℤ) := by
          have hnat : p ^ f_max = p ^ (f_max - f) * p ^ f := by rw [← pow_add, Nat.sub_add_cancel hfm]
          rw [hnat, Nat.cast_mul]
        have hzero : pulseBandGramZ (Finset.Ico t₀ (t₀ + k * ((p ^ f_max : ℕ) : ℤ))) p e f = 0 := by
          unfold pulseBandGramZ; rw [show k * ((p ^ f_max : ℕ) : ℤ) = (k * ((p ^ (f_max - f) : ℕ) : ℤ)) * ((p ^ f : ℕ) : ℤ) by rw [hsplit_p]; ring]
          exact (frameDivCountZ_Ico_and_fullPeriod_orthogonality t₀ hp).2 (k * ((p ^ (f_max - f) : ℕ) : ℤ)) e f (mul_nonneg hk (Int.natCast_nonneg _)) (hE e he) hlt
        rw [hzero, mul_zero]
    rw [hoff0, mul_zero, add_zero]

-- SECTION 3: `Run 38` `V3.3-LEG-02` — `50`TH-POWER JÄRVINIEMI `X^{7/50}` & PRIME-PRONIC CENSUS
/-- Log-free pure-`ℕ` Järviniemi `X^{7/50}` exceptional-shell certificate (`bad^50 ≤ X^7`). -/
def JarviniemiEnvelope50 (bad X : ℕ) : Prop := bad ^ 50 ≤ X ^ 7

/-- **7. `Run 38` `V3.3-LEG-02` Pure-`ℕ` `50`th-Power Järviniemi Interface & Dyadic Band Closures:** -/
theorem jarviniemiEnvelope50_monotone_scaling_and_run38_dyadic_bands :
    (∀ {bad X₁ X₂ : ℕ}, X₁ ≤ X₂ → JarviniemiEnvelope50 bad X₁ → JarviniemiEnvelope50 bad X₂) ∧ (∀ {bad₁ bad₂ X : ℕ}, bad₁ ≤ bad₂ → JarviniemiEnvelope50 bad₂ X → JarviniemiEnvelope50 bad₁ X) ∧
    (∀ (bad X : ℕ), bad = 0 → JarviniemiEnvelope50 bad X) ∧ (∀ {X : ℕ}, 1 ≤ X → JarviniemiEnvelope50 1 X) ∧
    (∀ {bad X : ℕ}, JarviniemiEnvelope50 bad X → JarviniemiEnvelope50 bad (2 * X)) ∧ (∀ {bad X : ℕ}, JarviniemiEnvelope50 bad X → JarviniemiEnvelope50 (2 * bad) (2 ^ 8 * X)) ∧
    (JarviniemiEnvelope50 1 64 ∧ ¬ JarviniemiEnvelope50 2 64 ∧ (∀ k : ℕ, JarviniemiEnvelope50 0 (2 ^ k * 128)) ∧ JarviniemiEnvelope50 0 128 ∧ JarviniemiEnvelope50 0 8192) := by
  have hmonoX : ∀ {bad X₁ X₂ : ℕ}, X₁ ≤ X₂ → JarviniemiEnvelope50 bad X₁ → JarviniemiEnvelope50 bad X₂ := fun hX h => h.trans (Nat.pow_le_pow_left hX 7)
  have h0 : ∀ (bad X : ℕ), bad = 0 → JarviniemiEnvelope50 bad X := fun _ _ hb => by subst hb; unfold JarviniemiEnvelope50; simp
  have h1 : ∀ {X : ℕ}, 1 ≤ X → JarviniemiEnvelope50 1 X := fun hX => by unfold JarviniemiEnvelope50; rw [one_pow]; exact le_trans (by norm_num : (1 : ℕ) ≤ 1 ^ 7) (Nat.pow_le_pow_left hX 7)
  have hnot2 : ¬ JarviniemiEnvelope50 2 64 := fun h => by
    unfold JarviniemiEnvelope50 at h; have h64 : (64 : ℕ) ^ 7 = 2 ^ 42 := (by rw [show (64 : ℕ) = 2 ^ 6 by norm_num, ← pow_mul])
    have h50 : (2 : ℕ) ^ 50 = 2 ^ 42 * 2 ^ 8 := (by rw [← pow_add]); have hlt : (2 : ℕ) ^ 42 * 1 < 2 ^ 42 * 2 ^ 8 := Nat.mul_lt_mul_of_pos_left (by norm_num) (pow_pos (by norm_num) 42)
    rw [h64, h50] at h; rw [mul_one] at hlt; linarith
  refine ⟨hmonoX, fun hb h => (Nat.pow_le_pow_left hb 50).trans h, h0, h1, fun h => hmonoX (by linarith) h, fun {bad X} h => ?_, h1 (by norm_num), hnot2, fun _ => h0 0 _ rfl, h0 0 128 rfl, h0 0 8192 rfl⟩
  unfold JarviniemiEnvelope50 at h ⊢; rw [mul_pow, mul_pow, ← pow_mul]
  exact (Nat.mul_le_mul_right (bad ^ 50) (Nat.pow_le_pow_right (by norm_num) (by norm_num : 50 ≤ 8 * 7))).trans (Nat.mul_le_mul_left (2 ^ (8 * 7)) h)

/-- **8. `Run 38` `V3.3-LEG-02` Prime-Pronic Shell-Skip Law & Census Witnesses:** -/
theorem pronic_even_gap_shell_skip_and_run38_census_witnesses :
    (∀ p k : ℕ, k * k ≤ 2 * p → Nat.sqrt (p * (p + 2 * (k + 1))) = p + k ∧ Nat.sqrt (p * (p + 2 * (k + 1))) - p = k) ∧
    (Nat.sqrt (29 * 31) = 29 ∧ Nat.sqrt (29 * 31) - 29 = 0) ∧ (Nat.sqrt (7 * 11) = 8 ∧ Nat.sqrt (7 * 11) - 7 = 1) ∧
    (Nat.sqrt (6917 * 6947) = 6931 ∧ Nat.sqrt (6917 * 6947) - 6917 = 14) ∧ (Nat.sqrt (9551 * 9587) = 9568 ∧ Nat.sqrt (9551 * 9587) - 9551 = 17) ∧
    (∀ p q : ℕ, 3 ≤ p → p < q → p ^ 3 < p ^ 2 * q ∧ p ^ 2 * q < q ^ 3) ∧ (2 * 3 ≤ 2 ^ 3 ∧ 2 ^ 3 < 3 ^ 2) := by
  have hgen : ∀ p k : ℕ, k * k ≤ 2 * p → Nat.sqrt (p * (p + 2 * (k + 1))) = p + k ∧ Nat.sqrt (p * (p + 2 * (k + 1))) - p = k := fun p k hgap => by
    have h1 : (p + k) * (p + k) ≤ p * (p + 2 * (k + 1)) := by rw [show (p + k) * (p + k) = p * p + 2 * p * k + k * k by ring, show p * (p + 2 * (k + 1)) = p * p + 2 * p * k + 2 * p by ring]; linarith
    have h2 : p * (p + 2 * (k + 1)) < (p + k + 1) * (p + k + 1) := by
      rw [show (p + k + 1) * (p + k + 1) = p * (p + 2 * (k + 1)) + (k * k + 2 * k + 1) by ring]
      exact Nat.lt_add_of_pos_right (Nat.succ_pos (k * k + 2 * k))
    have hsq : Nat.sqrt (p * (p + 2 * (k + 1))) = p + k := (Nat.eq_sqrt.mpr ⟨h1, h2⟩).symm; exact ⟨hsq, by rw [hsq, Nat.add_sub_cancel_left]⟩
  refine ⟨hgen,
    (by simpa only [show 29 * (29 + 2 * (0 + 1)) = 29 * 31 by norm_num, show 29 + 0 = 29 by norm_num] using hgen 29 0 (by norm_num)),
    (by simpa only [show 7 * (7 + 2 * (1 + 1)) = 7 * 11 by norm_num, show 7 + 1 = 8 by norm_num] using hgen 7 1 (by norm_num)),
    (by simpa only [show 6917 * (6917 + 2 * (14 + 1)) = 6917 * 6947 by norm_num, show 6917 + 14 = 6931 by norm_num] using hgen 6917 14 (by norm_num)),
    (by simpa only [show 9551 * (9551 + 2 * (17 + 1)) = 9551 * 9587 by norm_num, show 9551 + 17 = 9568 by norm_num] using hgen 9551 17 (by norm_num)),
    fun p q hp3 hpq => ?_, by norm_num⟩
  have hp0 : 0 < p := (by linarith); have hq0 : 0 < q := (by linarith); have hsq : p * p < q * q := lt_trans (Nat.mul_lt_mul_of_pos_left hpq hp0) (Nat.mul_lt_mul_of_pos_right hpq hq0)
  exact ⟨by rw [show p ^ 3 = p ^ 2 * p by ring]; exact Nat.mul_lt_mul_of_pos_left hpq (pow_pos hp0 2), by rw [show p ^ 2 * q = (p * p) * q by ring, show q ^ 3 = (q * q) * q by ring]; exact Nat.mul_lt_mul_of_pos_right hsq hq0⟩

-- SECTION 4: FORMAL GUARDRAIL `LMT-GUARD-13` & MASTER BUNDLE (`def`, NOT `abbrev`)
/-- **9. Formal Guardrail `LMT-GUARD-13` — Shared-Cofactor Signed-Gram Separation:** -/
theorem lmt_guard_13_sharedCofactor_signedGram_separation {α β : Type*} (A : Finset α) (B : Finset β) (D₀ R : ℚ) (V : β → ℚ) :
    ((D₀ + ∑ b ∈ B, upperVertexIndicator V b * V b) - (D₀ + ∑ b ∈ B, lowerVertexIndicator V b * V b) = ∑ b ∈ B, |V b|) ∧
    (∑ b ∈ B, |V b| ≤ |(D₀ + ∑ b ∈ B, upperVertexIndicator V b * V b) - R| + |(D₀ + ∑ b ∈ B, lowerVertexIndicator V b * V b) - R|) ∧
    (D₀ + ∑ b ∈ B, min 0 (V b) ≤ 0 → ∀ M : ℚ, ((B.filter (fun b => V b < 0)).card : ℚ) ≤ M →
      M ≤ ((B.filter (fun b => V b < 0)).card : ℚ) + ((B.filter (fun b => V b = 0)).card : ℚ) →
      ∃ x : β → ℚ, (∀ b ∈ B, 0 ≤ x b ∧ x b ≤ 1) ∧ ∑ b ∈ B, x b = M ∧ D₀ + ∑ b ∈ B, x b * V b ≤ 0) ∧
    (∀ (F : β → α → ℚ) (w : β → ℚ), (∀ j ∈ B, ∑ k ∈ B, finiteGramEntry A F j k * w k = finiteGramHead A F j) →
      ∀ live₁ live₂ : α → ℚ, (∀ i ∈ A, live₁ i = 0 ∨ live₁ i = 1) → (∀ j ∈ B, ∑ i ∈ A, live₁ i * F j i = 0) →
        (∀ i ∈ A, live₂ i = 0 ∨ live₂ i = 1) → (∀ j ∈ B, ∑ i ∈ A, live₂ i * F j i = 0) →
        let price := (A.card : ℚ) - ∑ j ∈ B, finiteGramHead A F j * w j
        0 ≤ price - ∑ i ∈ A, live₁ i ∧ 0 ≤ price - ∑ i ∈ A, live₂ i ∧ price = ∑ i ∈ A, (1 - ∑ j ∈ B, w j * F j i) ^ 2) ∧
    (∀ (k : ℕ) (d₀ : ℚ), d₀ ≤ (k : ℚ) → d₀ + ∑ _ ∈ Finset.range k, min 0 (-1 : ℚ) ≤ 0 ∧ (d₀ + ∑ _ ∈ Finset.range k, max 0 (-1 : ℚ)) - (d₀ + ∑ _ ∈ Finset.range k, min 0 (-1 : ℚ)) = (k : ℚ)) := by
  obtain ⟨_, hlo_att, hhi_att, _, hfeas⟩ := sharedCofactor_vertex_polytope_bracket_and_sharp_minimum B V
  have hspread : (D₀ + ∑ b ∈ B, upperVertexIndicator V b * V b) - (D₀ + ∑ b ∈ B, lowerVertexIndicator V b * V b) = ∑ b ∈ B, |V b| := by
    rw [hhi_att, hlo_att, show (D₀ + ∑ b ∈ B, max 0 (V b)) - (D₀ + ∑ b ∈ B, min 0 (V b)) = (∑ b ∈ B, max 0 (V b)) - (∑ b ∈ B, min 0 (V b)) by ring, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun b _ => by
      by_cases h : 0 ≤ V b
      · rw [max_eq_right h, min_eq_left h, sub_zero, abs_of_nonneg h]
      · have hv : V b ≤ 0 := le_of_lt (lt_of_not_ge h); rw [max_eq_left hv, min_eq_right hv, zero_sub, abs_of_nonpos hv]
  have htri : ∑ b ∈ B, |V b| ≤ |(D₀ + ∑ b ∈ B, upperVertexIndicator V b * V b) - R| + |(D₀ + ∑ b ∈ B, lowerVertexIndicator V b * V b) - R| := by
    set x := (D₀ + ∑ b ∈ B, upperVertexIndicator V b * V b) - R; set y := (D₀ + ∑ b ∈ B, lowerVertexIndicator V b * V b) - R
    have hxy : x - y = ∑ b ∈ B, |V b| := by dsimp only [x, y]; linarith
    have hnn : 0 ≤ x - y := by rw [hxy]; exact Finset.sum_nonneg fun _ _ => abs_nonneg _
    rw [← hxy]; rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hx, abs_of_nonneg hy]; linarith
    · rw [abs_of_nonneg hx, abs_of_nonpos hy]; linarith
    · rw [abs_of_nonpos hx, abs_of_nonneg hy]; linarith
    · rw [abs_of_nonpos hx, abs_of_nonpos hy]; linarith
  refine ⟨hspread, htri, fun hnonpos M hMl hMu => ?_, fun F w hnorm l1 l2 hl1 ho1 hl2 ho2 => ?_, fun k d₀ hd => ?_⟩
  · obtain ⟨x, hx, hsum, hmin⟩ := hfeas M hMl hMu; exact ⟨x, hx, hsum, by rw [hmin]; exact hnonpos⟩
  · obtain ⟨hres, _, hup⟩ := (finite_gram_psd_and_rational_schur_survivor_upper A B F w).2.2 hnorm
    exact ⟨sub_nonneg.mpr (hup l1 hl1 ho1), sub_nonneg.mpr (hup l2 hl2 ho2), hres.symm⟩
  · have hmin : ∑ _ ∈ Finset.range k, min 0 (-1 : ℚ) = -(k : ℚ) := (by rw [show min (0 : ℚ) (-1) = -1 by norm_num, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring)
    have hmax : ∑ _ ∈ Finset.range k, max 0 (-1 : ℚ) = 0 := (by rw [show max (0 : ℚ) (-1) = 0 by norm_num, Finset.sum_const, nsmul_eq_mul, mul_zero])
    rw [hmin, hmax]; exact ⟨by linarith [hd], by ring⟩

/-- Compact `28-M2c` master summary bundle (`def`, not `abbrev`, for `.olean` budget). -/
def SharedCofactorGramAndRun38Tail9Bundle : Prop :=
  (∀ (B : Finset ℕ) (V : ℕ → ℚ) (M : ℚ), ((B.filter (fun b => V b < 0)).card : ℚ) ≤ M → M ≤ ((B.filter (fun b => V b < 0)).card : ℚ) + ((B.filter (fun b => V b = 0)).card : ℚ) →
    ∃ x : ℕ → ℚ, (∀ b ∈ B, 0 ≤ x b ∧ x b ≤ 1) ∧ ∑ b ∈ B, x b = M ∧ ∑ b ∈ B, x b * V b = ∑ b ∈ B, min 0 (V b)) ∧
  (∀ (B : Finset ℕ) (D₀_plus D₀_minus : ℚ) (status V : ℕ → ℚ), (∀ b ∈ B, b % 2 = 1) →
    (D₀_plus + D₀_minus) + ∑ b ∈ B, status b * V b = (D₀_plus + ∑ b ∈ B.filter (fun b => b % 4 = 1), status b * V b) + (D₀_minus + ∑ b ∈ B.filter (fun b => b % 4 = 3), status b * V b)) ∧
  (∀ (A B : Finset ℕ) (F : ℕ → ℕ → ℚ) (w : ℕ → ℚ), 0 ≤ ∑ j ∈ B, ∑ k ∈ B, w j * finiteGramEntry A F j k * w k) ∧
  (∀ Δh Δt : ℚ, (2 * Δh * Δt ≤ 0 → (Δh + Δt) ^ 2 ≤ Δh ^ 2 + Δt ^ 2) ∧ (2 * Δh * Δt < 0 → (Δh + Δt) ^ 2 < Δh ^ 2 + Δt ^ 2)) ∧
  (∀ (p e f : ℕ) (t₀ J : ℤ), 1 ≤ p → 0 ≤ J → 1 ≤ e → e < f → |pulseBandGramZ (Finset.Ico t₀ (t₀ + J)) p e f| ≤ ((p : ℤ) - 1) * (p : ℤ)) ∧
  (JarviniemiEnvelope50 1 64 ∧ ¬ JarviniemiEnvelope50 2 64 ∧ (∀ k : ℕ, JarviniemiEnvelope50 0 (2 ^ k * 128)) ∧ Nat.sqrt (7 * 11) - 7 = 1 ∧ Nat.sqrt (9551 * 9587) - 9551 = 17)

/-- **10. Master Bundle Theorem (`28-M2c`):** unconditional proof of `SharedCofactorGramAndRun38Tail9Bundle`. -/
theorem sharedCofactorGram_and_run38Tail9_master_bundle : SharedCofactorGramAndRun38Tail9Bundle := by
  obtain ⟨_, _, _, _, _, _, h1_64, hn2_64, hdyad, _, _⟩ := jarviniemiEnvelope50_monotone_scaling_and_run38_dyadic_bands
  obtain ⟨_, _, ⟨_, h7_11⟩, _, ⟨_, h9551⟩, _, _⟩ := pronic_even_gap_shell_skip_and_run38_census_witnesses
  refine ⟨fun B V M hMl hMu => (sharedCofactor_vertex_polytope_bracket_and_sharp_minimum B V).2.2.2.2 M hMl hMu,
    fun B Dp Dm st V hodd => ((chiralFour_multiplicative_and_odd_displacement_transfer B Dp Dm st V).2.2.2.2.2 hodd).2.1,
    fun A B F w => (finite_gram_psd_and_rational_schur_survivor_upper A B F w).2.1,
    fun Δh Δt => ⟨(coupled_headTail_covariance_energy_cancellation (∅ : Finset ℕ) (fun _ => 0) (fun _ => 0) Δh Δt 0 0).1.2.1.mpr,
      (coupled_headTail_covariance_energy_cancellation (∅ : Finset ℕ) (fun _ => 0) (fun _ => 0) Δh Δt 0 0).1.2.2.1.mpr⟩,
    fun p e f t₀ J hp hJ he hef => ((clipped_vs_completePeriod_pulseGram_discrepancy ∅ ∅ p (fun _ => 0) (fun _ h => by cases h)).2.2.1 hp t₀ J e f hJ he hef).2,
    ⟨h1_64, hn2_64, hdyad, h7_11, h9551⟩⟩

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.SharedCofactorPolytopeSignedGramAndRun38Tail9Bridge

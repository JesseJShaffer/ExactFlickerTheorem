module

public import TwinPrimes.Research.Gate4CharacterFTDMOriginWeld

set_option autoImplicit false

namespace ExactFlickerTheorem.TwinPrimes.Research.Batch17TwinParentRefinementAndSubperiodGate4

open scoped BigOperators
open ExactFlickerTheorem.TwinPrimes.Research.Gate4CharacterFTDMOriginWeld

@[expose] public section

attribute [local instance 10] Classical.propDecidable

/-!
# `R17` — Batch 17 Pure-Discrete Twin Selective Parent Refinement & Subperiod Gate 4

Pure discrete `ℕ / ℤ` (`LAW-4` & `LAW-5` clean: `module` on line 1, zero `ℝ`/`ℂ`/`Analysis` imports,
zero prohibited tokens, zero kernel overrides):

1. **`selective_parent_refinement_credit_exact_and_subset_sum`:**
   Batch 17 `T2` exact identity `(∑ i ∈ I, max (x i) 0) - max (∑ i ∈ I, x i) 0 = min P N`
   measuring the exact integral credit unlocked by splitting mixed-sign parent `I`, plus
   subset-selection strict surplus `1 - b ≤ ∑_{j ∈ U} min(P_j, N_j) ⇒ 1 ≤ b + ∑_{j ∈ U} ...`.
2. **`subperiod_cauchy_schwarz_min_floor_int`:**
   Exact zero-sum projection in `ℤ`: `(s - h * X u₀)^2 ≤ (h - 1) * (h * v - s^2)` on ANY nonempty
   finite subperiod `C` (`h = C.card`), certifying `∀ u ∈ C, k ≤ X u` without any real analysis!
3. **`proper_subperiod_gate4_surplus_and_shared_factor_crt_weld`:**
   Exact origin-loss inclusion–exclusion `|L_lo ∪ L_hi| + |L_lo ∩ L_hi| = |L_lo| + |L_hi|`,
   proper-subperiod (`u ≡ r mod m`) Gate 4 surplus transfer, and multi-conductor shared-factor
   CRT minimum sum bound.
-/

-- ============================================================================
-- SECTION 1: SELECTIVE PARENT-REFINEMENT CREDIT (`T2`)
-- ============================================================================

/-- **Batch 17 Selective Parent-Refinement Credit Identity & Subset Surplus (`R17.1`):**
    1. For ANY finite child family `I` with signed surplus `x : ι → ℤ`, splitting `I` gains exactly
       `min (∑ i ∈ I, max (x i) 0) (∑ i ∈ I, max (-x i) 0)` over the parent positive cutoff;
    2. Refining any parent subset `U` yields strict positivity whenever `1 - b ≤ ∑_{j ∈ U} min(P_j, N_j)`. -/
theorem selective_parent_refinement_credit_exact_and_subset_sum :
    (∀ {ι : Type*} (I : Finset ι) (x : ι → ℤ),
      let P := ∑ i ∈ I, max (x i) 0
      let N := ∑ i ∈ I, max (-x i) 0
      (P - max (∑ i ∈ I, x i) 0 = min P N)) ∧
    (∀ {κ : Type*} (U : Finset κ) (P N : κ → ℤ) (b : ℤ),
      b ≤ 0 → (∀ j ∈ U, 0 ≤ P j ∧ 0 ≤ N j) →
      1 - b ≤ (∑ j ∈ U, min (P j) (N j)) →
      1 ≤ b + ∑ j ∈ U, min (P j) (N j)) := by
  refine ⟨fun I x => ?_, fun U P N b _ _ hcr => by linarith⟩
  dsimp only
  have hsum_eq : ∑ i ∈ I, x i = (∑ i ∈ I, max (x i) 0) - ∑ i ∈ I, max (-x i) 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases le_total (x i) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by lia : 0 ≤ -x i)]; ring
    · rw [max_eq_left h, max_eq_right (by lia : -x i ≤ 0)]; ring
  rw [hsum_eq]
  have hP0 : 0 ≤ ∑ i ∈ I, max (x i) 0 := Finset.sum_nonneg fun _ _ => le_max_right _ _
  have hN0 : 0 ≤ ∑ i ∈ I, max (-x i) 0 := Finset.sum_nonneg fun _ _ => le_max_right _ _
  rcases le_total (∑ i ∈ I, max (x i) 0) (∑ i ∈ I, max (-x i) 0) with h | h
  · rw [max_eq_right (sub_nonpos.mpr h), min_eq_left h]; ring
  · rw [max_eq_left (sub_nonneg.mpr h), min_eq_right h]; ring

-- ============================================================================
-- SECTION 2: EXACT ZERO-SUM SUBPERIOD CAUCHY–SCHWARZ FLOOR (`ℤ`)
-- ============================================================================

private lemma finset_cs_int {α : Type*} (S : Finset α) (f : α → ℤ) :
    (∑ u ∈ S, f u) ^ 2 ≤ (S.card : ℤ) * ∑ u ∈ S, (f u) ^ 2 := by
  have hnonneg : (0 : ℤ) ≤ ∑ x ∈ S, ∑ y ∈ S, (f x - f y) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hid : (∑ x ∈ S, ∑ y ∈ S, (f x - f y) ^ 2) =
      2 * (S.card : ℤ) * (∑ x ∈ S, (f x) ^ 2) - 2 * (∑ x ∈ S, f x) ^ 2 := by
    have h1 : ∀ x ∈ S, (∑ y ∈ S, (f x - f y) ^ 2) =
        (S.card : ℤ) * (f x) ^ 2 - 2 * f x * (∑ y ∈ S, f y) + ∑ y ∈ S, (f y) ^ 2 := fun x _ => by
      have hexp : ∀ y ∈ S, (f x - f y) ^ 2 = ((f x) ^ 2 + (f y) ^ 2) - 2 * f x * f y :=
        fun y _ => by ring
      rw [Finset.sum_congr rfl hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, sq]
    have hmul1 : (∑ x ∈ S, 2 * f x * ∑ y ∈ S, f y) =
        2 * (∑ x ∈ S, f x) * ∑ y ∈ S, f y := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    rw [← Finset.mul_sum, hmul1]
    ring
  rw [hid] at hnonneg
  linarith

/-- **Batch 17 Exact `ℤ` Zero-Sum Subperiod Cauchy–Schwarz Floor (`R17.2`):**
    On ANY finite subperiod class `C` (`h = C.card`, `s = ∑ X`, `v = ∑ X^2`):
    1. Every `u₀ ∈ C` satisfies **`(s - h * X u₀)^2 ≤ (h - 1) * (h * v - s^2)`**;
    2. Whenever `(k : ℤ) * h ≤ s` and `(h - 1) * (h * v - s^2) < (s - (k - 1) * h)^2`,
       every residue `u ∈ C` satisfies **`k ≤ X u`**! -/
theorem subperiod_cauchy_schwarz_min_floor_int {α : Type*} (C : Finset α) (X : α → ℤ) :
    let h : ℤ := (C.card : ℤ)
    let s : ℤ := ∑ u ∈ C, X u
    let v : ℤ := ∑ u ∈ C, (X u) ^ 2
    (∀ u₀ ∈ C, (s - h * X u₀) ^ 2 ≤ (h - 1) * (h * v - s ^ 2)) ∧
    (∀ k : ℤ, k * h ≤ s → (h - 1) * (h * v - s ^ 2) < (s - (k - 1) * h) ^ 2 →
      ∀ u ∈ C, k ≤ X u) := by
  intro h s v
  have hproj : ∀ u₀ ∈ C, (s - h * X u₀) ^ 2 ≤ (h - 1) * (h * v - s ^ 2) := fun u₀ hu₀ => by
    let C' := C.erase u₀
    have hcard' : (C'.card : ℤ) = h - 1 := by
      have hc := Finset.card_erase_add_one hu₀
      have hz : ((C.erase u₀).card : ℤ) + 1 = (C.card : ℤ) := by exact_mod_cast hc
      dsimp only [C', h]; linarith
    have hsum' : ∑ u ∈ C', (h * X u - s) = s - h * X u₀ := by
      have htot : ∑ u ∈ C, (h * X u - s) = 0 := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
        change h * s - h * s = 0; ring
      have hadd := Finset.add_sum_erase C (fun u => h * X u - s) hu₀
      change (h * X u₀ - s) + ∑ u ∈ C', (h * X u - s) = ∑ u ∈ C, (h * X u - s) at hadd
      linarith
    have hsq_all : ∑ u ∈ C, (h * X u - s) ^ 2 = h * (h * v - s ^ 2) := by
      have hexp : ∀ u ∈ C, (h * X u - s) ^ 2 = h ^ 2 * (X u) ^ 2 - 2 * h * s * X u + s ^ 2 :=
        fun _ _ => by ring
      rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      change h ^ 2 * v - 2 * h * s * s + h * s ^ 2 = h * (h * v - s ^ 2)
      ring
    have hsq' : ∑ u ∈ C', (h * X u - s) ^ 2 = h * (h * v - s ^ 2) - (s - h * X u₀) ^ 2 := by
      have hadd := Finset.add_sum_erase C (fun u => (h * X u - s) ^ 2) hu₀
      change (h * X u₀ - s) ^ 2 + ∑ u ∈ C', (h * X u - s) ^ 2 = ∑ u ∈ C, (h * X u - s) ^ 2 at hadd
      rw [hsq_all] at hadd
      have hdiff : (h * X u₀ - s) ^ 2 = (s - h * X u₀) ^ 2 := by ring
      linarith
    have hcs := finset_cs_int C' (fun u => h * X u - s)
    rw [hsum', hcard', hsq'] at hcs
    have hh_pos : (0 : ℤ) < h := by dsimp only [h]; exact_mod_cast Finset.card_pos.mpr ⟨u₀, hu₀⟩
    have hmul_le : h * (s - h * X u₀) ^ 2 ≤ h * ((h - 1) * (h * v - s ^ 2)) := by linarith
    exact Int.le_of_mul_le_mul_left hmul_le hh_pos
  refine ⟨hproj, fun k hkh hlt u hu => ?_⟩
  by_contra hlt_k
  have hle_km1 : X u ≤ k - 1 := by lia
  have hh_pos : 1 ≤ h := by
    dsimp only [h]
    exact_mod_cast Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨u, hu⟩)
  have hdiff_ge : 0 ≤ s - (k - 1) * h := by nlinarith
  have hdiff_le : s - (k - 1) * h ≤ s - h * X u := by nlinarith
  have hsq_le : (s - (k - 1) * h) ^ 2 ≤ (s - h * X u) ^ 2 := by nlinarith
  linarith [hproj u hu]

-- ============================================================================
-- SECTION 3: PROPER-SUBPERIOD GATE 4 SURPLUS & SHARED-FACTOR CRT WELD (`T2`)
-- ============================================================================

/-- **Origin-Loss Inclusion–Exclusion, Proper-Subperiod Gate 4 Surplus & Shared-Factor CRT (`R17.3`):**
    1. Exact physical origin-loss inclusion–exclusion `|L_lo ∪ L_hi| + |L_lo ∩ L_hi| = |L_lo| + |L_hi|`;
    2. Proper-subperiod (`u ≡ r mod m`) Gate 4 surplus: when subperiod Cauchy–Schwarz certifies
       `L_loss + 1 ≤ X u` uniformly on `C`, `1 ≤ X u - L_loss` for EVERY `u ∈ C`;
    3. Multi-conductor shared-factor CRT sum minimum floor. -/
theorem proper_subperiod_gate4_surplus_and_shared_factor_crt_weld :
    (∀ (L_lo L_hi : Finset ℕ),
      (L_lo ∪ L_hi).card + (L_lo ∩ L_hi).card = L_lo.card + L_hi.card) ∧
    (∀ {α : Type*} (C : Finset α) (X : α → ℤ) (L_loss : ℤ),
      let h : ℤ := (C.card : ℤ)
      let s : ℤ := ∑ u ∈ C, X u
      let v : ℤ := ∑ u ∈ C, (X u) ^ 2
      (L_loss + 1) * h ≤ s →
      (h - 1) * (h * v - s ^ 2) < (s - L_loss * h) ^ 2 →
      ∀ u ∈ C, 1 ≤ X u - L_loss) ∧
    (∀ {κ : Type*} (J : Finset κ) (R : Finset ℕ) (f : κ → ℕ → ℤ) (mmin : κ → ℤ),
      (∀ j ∈ J, ∀ r ∈ R, mmin j ≤ f j r) →
      ∀ r ∈ R, ∑ j ∈ J, mmin j ≤ ∑ j ∈ J, f j r) := by
  refine ⟨fun L_lo L_hi => Finset.card_union_add_card_inter L_lo L_hi, ?_, fun J R f mmin hbd r hr => ?_⟩
  · intro α C X L_loss h s v hmean hcs u hu
    have hlt_eq : s - ((L_loss + 1) - 1) * h = s - L_loss * h := by ring
    have hmin := (subperiod_cauchy_schwarz_min_floor_int C X).2 (L_loss + 1) hmean (by rw [hlt_eq]; exact hcs) u hu
    linarith
  · exact Finset.sum_le_sum fun j hj => hbd j hj r hr

end

#print axioms selective_parent_refinement_credit_exact_and_subset_sum
#print axioms subperiod_cauchy_schwarz_min_floor_int
#print axioms proper_subperiod_gate4_surplus_and_shared_factor_crt_weld

end ExactFlickerTheorem.TwinPrimes.Research.Batch17TwinParentRefinementAndSubperiodGate4

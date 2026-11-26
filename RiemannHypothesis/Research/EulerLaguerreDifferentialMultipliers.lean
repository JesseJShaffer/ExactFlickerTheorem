module

public import RiemannHypothesis.Research.CenteredAbsorberAndHermitePoulainOperators
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.EulerLaguerreDifferentialMultipliers

open Complex Real Polynomial MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.CenteredAbsorberAndHermitePoulainOperators

@[expose] public section

/-!
# Euler-Laguerre Differential Multipliers, Hurwitz Gaussian Limit & Simple-Root Preservation

Supporting all-degree (`∀ d ≥ 1`) Pólya-Schur / Hermite-Poulain / Euler-Laguerre operator module:
1. `eulerTheta P = X * P'`, `eulerShiftPos r P = P + r X P'` (`r ≥ 0`), `eulerShiftNeg s P = P - s X P'`
   (`0 ≤ s < 1 / deg P`), and `eulerQuadStep a P = P - a (X D)^2 P` (`0 ≤ a < 1 / (deg P)^2`);
2. Exact bisection iteration `(1 - (c/N) k^2)^m` for `N > c * (deg P)^2` and Hurwitz limit `N → ∞`
   proving `polyApplySeq (fun k => Real.exp (-c * (k : ℝ)^2))` preserves `IsHyperbolicRealPoly`;
3. `HasSimpleRealRoots`: preservation of simple real-rootedness (zero root collisions) across ALL
   degrees under `hermitePoulainStep` (`c ≠ 0`) and iterated `heatFlowStep` (`s ≥ 0`).
-/

-- ============================================================================
-- SECTION 1: PUBLIC DEFINITIONS & COEFFICIENT ALGEBRA
-- ============================================================================

/-- Euler differential operator `θ P = X * P'` (`(θ P).coeff k = k * P.coeff k`). -/
noncomputable def eulerTheta (P : Polynomial ℝ) : Polynomial ℝ :=
  Polynomial.X * Polynomial.derivative P

/-- Positive Euler-Laguerre multiplier step `P + r * X * P'` multiplying coeff `k` by `1 + r * k`. -/
noncomputable def eulerShiftPos (r : ℝ) (P : Polynomial ℝ) : Polynomial ℝ :=
  P + Polynomial.C r * eulerTheta P

/-- Negative Euler-Laguerre multiplier step `P - s * X * P'` multiplying coeff `k` by `1 - s * k`. -/
noncomputable def eulerShiftNeg (s : ℝ) (P : Polynomial ℝ) : Polynomial ℝ :=
  P - Polynomial.C s * eulerTheta P

/-- Quadratic Euler-Laguerre step `P - a * (X D)^2 P` multiplying coeff `k` by `1 - a * k^2`. -/
noncomputable def eulerQuadStep (a : ℝ) (P : Polynomial ℝ) : Polynomial ℝ :=
  P - Polynomial.C a * eulerTheta (eulerTheta P)

/-- Coefficient-wise Pólya-Schur sequence multiplier applied to a polynomial `P`. -/
noncomputable def polyApplySeq (w : ℕ → ℝ) (P : Polynomial ℝ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (P.natDegree + 1), Polynomial.C (w k * P.coeff k) * Polynomial.X ^ k

/-- Simple real-rootedness predicate: `P ≠ 0` has `P.natDegree` strictly increasing real roots. -/
def HasSimpleRealRoots (P : Polynomial ℝ) : Prop :=
  P ≠ 0 ∧
  ∃ r : ℕ → ℝ,
    (∀ i j : ℕ, i < j → j < P.natDegree → r i < r j) ∧
    (∀ i : ℕ, i < P.natDegree → P.eval (r i) = 0)

theorem eulerTheta_coeff (P : Polynomial ℝ) (k : ℕ) :
    (eulerTheta P).coeff k = (k : ℝ) * P.coeff k := by
  unfold eulerTheta
  cases k with
  | zero => simp
  | succ m => rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]; push_cast; ring

theorem eulerShiftPos_coeff (r : ℝ) (P : Polynomial ℝ) (k : ℕ) :
    (eulerShiftPos r P).coeff k = (1 + r * (k : ℝ)) * P.coeff k := by
  unfold eulerShiftPos; rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, eulerTheta_coeff]; ring

theorem eulerShiftNeg_coeff (s : ℝ) (P : Polynomial ℝ) (k : ℕ) :
    (eulerShiftNeg s P).coeff k = (1 - s * (k : ℝ)) * P.coeff k := by
  unfold eulerShiftNeg; rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, eulerTheta_coeff]; ring

theorem eulerQuadStep_coeff (a : ℝ) (P : Polynomial ℝ) (k : ℕ) :
    (eulerQuadStep a P).coeff k = (1 - a * (k : ℝ) ^ 2) * P.coeff k := by
  unfold eulerQuadStep
  rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, eulerTheta_coeff, eulerTheta_coeff]; ring

theorem eulerQuadStep_eq_shiftNeg_shiftPos (r : ℝ) (P : Polynomial ℝ) :
    eulerQuadStep (r ^ 2) P = eulerShiftNeg r (eulerShiftPos r P) := by
  ext k; rw [eulerQuadStep_coeff, eulerShiftNeg_coeff, eulerShiftPos_coeff]; ring

theorem polyApplySeq_coeff (w : ℕ → ℝ) (P : Polynomial ℝ) (k : ℕ) :
    (polyApplySeq w P).coeff k = w k * P.coeff k := by
  unfold polyApplySeq
  change Polynomial.lcoeff ℝ k (∑ j ∈ Finset.range (P.natDegree + 1),
    Polynomial.C (w j * P.coeff j) * (Polynomial.X : Polynomial ℝ) ^ j) = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hkd : k ≤ P.natDegree
  · rw [Finset.sum_eq_single k (fun _ _ hbk => by simp [Ne.symm hbk])
      (fun hk => absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hkd)) hk)]; simp
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_not_ge hkd), mul_zero]
    exact Finset.sum_eq_zero fun b hb => by
      simp [show k ≠ b from fun heq => hkd (heq ▸ Nat.lt_succ_iff.mp (Finset.mem_range.mp hb))]

theorem polyApplySeq_natDegree_eq {w : ℕ → ℝ} {P : Polynomial ℝ} (hP : P ≠ 0) (hw : w P.natDegree ≠ 0) :
    polyApplySeq w P ≠ 0 ∧ (polyApplySeq w P).natDegree = P.natDegree := by
  have hcd : (polyApplySeq w P).coeff P.natDegree ≠ 0 := by
    rw [polyApplySeq_coeff]; exact mul_ne_zero hw (Polynomial.leadingCoeff_ne_zero.mpr hP)
  have hne : polyApplySeq w P ≠ 0 := fun h0 => by rw [h0, Polynomial.coeff_zero] at hcd; exact hcd rfl
  exact ⟨hne, le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => by
    rw [polyApplySeq_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt hm, mul_zero])
    (Polynomial.le_natDegree_of_ne_zero hcd)⟩

theorem eulerQuadStep_iterate_eq_polyApplySeq (a : ℝ) (m : ℕ) (P : Polynomial ℝ) :
    (eulerQuadStep a)^[m] P = polyApplySeq (fun k => (1 - a * (k : ℝ) ^ 2) ^ m) P := by
  have hcoeff : ∀ (n : ℕ) (Q : Polynomial ℝ) (k : ℕ),
      ((eulerQuadStep a)^[n] Q).coeff k = (1 - a * (k : ℝ) ^ 2) ^ n * Q.coeff k := fun n Q k => by
    induction n generalizing Q with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', eulerQuadStep_coeff, ih, pow_succ']; ring
  ext k; rw [hcoeff, polyApplySeq_coeff]

-- ============================================================================
-- SECTION 2: SHARED `comp (-X)`, ROLLE AT `+∞` & ROOT-COUNTING HELPERS
-- ============================================================================

theorem comp_neg_X_coeff (P : Polynomial ℝ) (k : ℕ) :
    (P.comp (-Polynomial.X)).coeff k = (-1 : ℝ) ^ k * P.coeff k := by
  have h1 : -Polynomial.X = Polynomial.C (-1 : ℝ) * Polynomial.X := by simp
  rw [h1, Polynomial.comp_C_mul_X_coeff]; ring

theorem comp_neg_X_hyperbolic {P : Polynomial ℝ} (hP : IsHyperbolicRealPoly P) :
    IsHyperbolicRealPoly (P.comp (-Polynomial.X)) := by
  intro z hz; rw [Polynomial.aeval_comp, map_neg, Polynomial.aeval_X] at hz
  have him := hP (-z) hz; rw [Complex.neg_im] at him; linarith

theorem comp_neg_X_natDegree (P : Polynomial ℝ) :
    (P.comp (-Polynomial.X)).natDegree = P.natDegree := by
  by_cases hP0 : P = 0
  · subst hP0; simp
  · have hcd : (P.comp (-Polynomial.X)).coeff P.natDegree ≠ 0 := by
      rw [comp_neg_X_coeff]; exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (Polynomial.leadingCoeff_ne_zero.mpr hP0)
    refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero hcd)
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
    rw [comp_neg_X_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt hm, mul_zero]

private theorem strictMonoOn_range_of_succ {k : ℕ} {f : ℕ → ℝ}
    (h : ∀ j : ℕ, j + 1 < k → f j < f (j + 1)) :
    ∀ i j : ℕ, i < j → j < k → f i < f j := by
  intro i j hij hjk; induction j with
  | zero => exact absurd hij (Nat.not_lt_zero _)
  | succ j ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hij) with rfl | hlt
    · exact h i hjk
    · exact lt_trans (ih hlt (Nat.lt_of_succ_lt hjk)) (h j hjk)

private theorem injOn_range_of_strict {k : ℕ} {f : ℕ → ℝ}
    (h : ∀ i j : ℕ, i < j → j < k → f i < f j) :
    Set.InjOn f (Finset.range k) := fun i₁ hi₁ i₂ hi₂ heq => by
  rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
  · exact absurd heq (h i₁ i₂ hlt (Finset.mem_range.mp hi₂)).ne
  · rfl
  · exact absurd heq.symm (h i₂ i₁ hgt (Finset.mem_range.mp hi₁)).ne

theorem tendsto_finset_sum' {α ι : Type*} {l : Filter α} (s : Finset ι)
    (f : ι → α → ℝ) (L : ι → ℝ) (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (L i))) :
    Tendsto (fun n => ∑ i ∈ s, f i n) l (𝓝 (∑ i ∈ s, L i)) := by
  induction s using Finset.cons_induction with
  | empty => simp; exact tendsto_const_nhds
  | cons a s _ ih =>
    simp_rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self _ _)).add (ih fun i hi => hf i (Finset.mem_cons_of_mem hi))

theorem rolle_at_top {a : ℝ} {g g' : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Ici a))
    (hg_deriv : ∀ x ∈ Set.Ioi a, HasDerivAt g (g' x) x)
    (hga : g a = 0) (hlim : Tendsto g atTop (𝓝 0)) :
    ∃ ξ : ℝ, a < ξ ∧ g' ξ = 0 := by
  have hpos : ∀ (f f' : ℝ → ℝ), ContinuousOn f (Set.Ici a) →
      (∀ x ∈ Set.Ioi a, HasDerivAt f (f' x) x) → f a = 0 → 0 < f (a + 1) →
      Tendsto f atTop (𝓝 0) → ∃ ξ : ℝ, a < ξ ∧ f' ξ = 0 := fun f f' hfc hfd hfa hf1 hfl => by
    obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (hfl.eventually (eventually_lt_nhds (half_pos hf1)))
    set M : ℝ := max M₀ (a + 2)
    have hb_mem : a + 1 ∈ Set.Icc a M := ⟨by linarith, le_trans (by linarith) (le_max_right M₀ (a + 2))⟩
    have hM_lt : f M < f (a + 1) := by have := hM₀ M (le_max_left M₀ (a + 2)); linarith
    obtain ⟨ξ, hξ_mem, hξ_max⟩ := isCompact_Icc.exists_isMaxOn ⟨a + 1, hb_mem⟩ (hfc.mono Set.Icc_subset_Ici_self)
    have hξ_ge : f (a + 1) ≤ f ξ := hξ_max hb_mem
    have hξ_Ioo : ξ ∈ Set.Ioo a M :=
      ⟨lt_of_le_of_ne hξ_mem.1 (fun h => by rw [← h, hfa] at hξ_ge; linarith),
       lt_of_le_of_ne hξ_mem.2 (fun h => by rw [h] at hξ_ge; linarith)⟩
    have hloc : IsLocalMax f ξ :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hξ_Ioo) fun y hy => hξ_max (Set.Ioo_subset_Icc_self hy)
    exact ⟨ξ, hξ_Ioo.1, hloc.hasDerivAt_eq_zero (hfd ξ hξ_Ioo.1)⟩
  by_cases hzero : ∃ b : ℝ, a < b ∧ g b = 0
  · obtain ⟨b, hab, hgb⟩ := hzero
    obtain ⟨ξ, hξ_mem, hξ_d⟩ := exists_hasDerivAt_eq_zero hab (hg_cont.mono Set.Icc_subset_Ici_self)
      (by rw [hga, hgb]) (fun x hx => hg_deriv x hx.1)
    exact ⟨ξ, hξ_mem.1, hξ_d⟩
  · push Not at hzero
    rcases lt_or_gt_of_ne (hzero (a + 1) (by linarith)) with hneg | hp
    · obtain ⟨ξ, hξ, hξ_d⟩ := hpos (fun x => -g x) (fun x => -g' x) hg_cont.neg
        (fun x hx => (hg_deriv x hx).neg) (by simp [hga]) (neg_pos.mpr hneg) (by simpa using hlim.neg)
      exact ⟨ξ, hξ, by linarith⟩
    · exact hpos g g' hg_cont hg_deriv hga hp hlim

theorem isHyperbolicRealPoly_of_card_roots {Q : Polynomial ℝ} (hQ0 : Q ≠ 0)
    (hle : Q.natDegree ≤ Q.roots.card) : IsHyperbolicRealPoly Q := by
  have hcard : Q.roots.card = Q.natDegree := le_antisymm (Polynomial.card_roots' Q) hle
  have hprod := (Polynomial.splits_iff_card_roots.mpr hcard).eq_prod_roots
  intro z hz
  rw [hprod, map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Complex.real_smul, mul_one] at hz
  have hlc : (Q.leadingCoeff : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hQ0)
  have h0 := (mul_eq_zero.mp hz).resolve_left hlc
  rw [map_multiset_prod] at h0
  obtain ⟨g, hg, hg0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h0)
  obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hg
  simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
    Complex.real_smul, mul_one] at hg0
  rw [sub_eq_zero.mp hg0, Complex.ofReal_im]

private theorem euler_dvd_zero_and_nonzero {P Q : Polynomial ℝ}
    (hQ_eq : ∀ k : ℕ, ∃ c : ℝ, Q.coeff k = c * P.coeff k)
    (hder : ∃ s : ℝ, Q = P + Polynomial.C s * eulerTheta P) :
    (P ≠ 0 → Q ≠ 0 → P.rootMultiplicity 0 ≤ Q.rootMultiplicity 0) ∧
    (∀ r : ℝ, P ≠ 0 → Q ≠ 0 → P.rootMultiplicity r - 1 ≤ Q.rootMultiplicity r) := by
  refine ⟨fun _ hQ0 => (Polynomial.le_rootMultiplicity_iff hQ0).mpr ?_, fun r _ hQ0 => ?_⟩
  · rw [Polynomial.C_0, sub_zero, Polynomial.X_pow_dvd_iff]
    intro k hk; obtain ⟨c, hc⟩ := hQ_eq k
    have hm := Polynomial.pow_rootMultiplicity_dvd P 0
    rw [Polynomial.C_0, sub_zero, Polynomial.X_pow_dvd_iff] at hm
    rw [hc, hm k hk, mul_zero]
  · obtain ⟨s, hs⟩ := hder; have hm := Polynomial.pow_rootMultiplicity_dvd P r
    refine (Polynomial.le_rootMultiplicity_iff hQ0).mpr (hs ▸ dvd_add (dvd_trans (pow_dvd_pow _ (Nat.sub_le _ 1)) hm)
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (Polynomial.pow_sub_one_dvd_derivative_of_pow_dvd hm) _) _))

private theorem hyperbolic_of_pos_neg_zero_root_counts {P Q : Polynomial ℝ}
    (hP : IsHyperbolicRealPoly P) (hP0 : P ≠ 0) (hd : 1 ≤ P.natDegree)
    (hQ0 : Q ≠ 0) (hQ_deg : Q.natDegree = P.natDegree)
    (hmult0 : P.rootMultiplicity 0 ≤ Q.rootMultiplicity 0)
    (hmult_nz : ∀ r : ℝ, r ≠ 0 → P.rootMultiplicity r - 1 ≤ Q.rootMultiplicity r)
    (hX_pos : ∃ X_pos : Finset ℝ,
      (∀ x ∈ X_pos, 0 < x ∧ P.eval x ≠ 0 ∧ Q.eval x = 0) ∧
      X_pos.card = (P.roots.toFinset.filter (0 < ·)).card)
    (hX_neg : ∃ X_neg : Finset ℝ,
      (∀ x ∈ X_neg, x < 0 ∧ P.eval x ≠ 0 ∧ Q.eval x = 0) ∧
      X_neg.card = (P.roots.toFinset.filter (· < 0)).card) :
    IsHyperbolicRealPoly Q := by
  set d : ℕ := P.natDegree
  have hP_splits : P.Splits := by
    refine Polynomial.Splits.of_splits_map Complex.ofRealHom (IsAlgClosed.splits _) fun a ha => ?_
    have ha_eval : Polynomial.aeval a P = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]; exact Polynomial.isRoot_of_mem_roots ha
    exact ⟨a.re, by apply Complex.ext <;> simp [hP a ha_eval]⟩
  have hP_card : P.roots.card = d := hP_splits.natDegree_eq_card_roots.symm
  let S : Finset ℝ := P.roots.toFinset
  let S_pos : Finset ℝ := S.filter (0 < ·)
  let S_neg : Finset ℝ := S.filter (· < 0)
  have hS_sum : ∑ r ∈ S, P.rootMultiplicity r = d := by
    rw [← hP_card, Finset.sum_congr rfl fun r _ => (Polynomial.count_roots P).symm]
    exact Multiset.toFinset_sum_count_eq P.roots
  obtain ⟨X_pos, hXp_mem, hXp_card⟩ := hX_pos
  obtain ⟨X_neg, hXn_mem, hXn_card⟩ := hX_neg
  have hdisj_SXp : Disjoint S X_pos := Finset.disjoint_left.mpr fun x hxS hxX =>
    (hXp_mem x hxX).2.1 ((Polynomial.mem_roots hP0).mp (Multiset.mem_toFinset.mp hxS))
  have hdisj_SXn : Disjoint S X_neg := Finset.disjoint_left.mpr fun x hxS hxX =>
    (hXn_mem x hxX).2.1 ((Polynomial.mem_roots hP0).mp (Multiset.mem_toFinset.mp hxS))
  have hdisj_XpXn : Disjoint X_pos X_neg := Finset.disjoint_left.mpr fun x hx1 hx2 =>
    lt_asymm (hXp_mem x hx1).1 (hXn_mem x hx2).1
  have hdisj_pn : Disjoint S_pos S_neg := Finset.disjoint_left.mpr fun x h1 h2 =>
    lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hS_lower : d - (S_pos.card + S_neg.card) ≤ ∑ r ∈ S, Q.rootMultiplicity r := by
    have hterm : ∀ r ∈ S, P.rootMultiplicity r ≤ Q.rootMultiplicity r + (if r ≠ 0 then 1 else 0) := fun r _ => by
      by_cases hr0 : r = 0
      · subst hr0; simpa using hmult0
      · simp only [hr0, ne_eq, not_false_eq_true, ↓reduceIte]
        exact Nat.le_trans (Nat.le_add_of_sub_le le_rfl) (Nat.add_le_add_right (hmult_nz r hr0) 1)
    have hif_sum : ∑ r ∈ S, (if r ≠ 0 then (1 : ℕ) else 0) = S_pos.card + S_neg.card := by
      have hpart : S.filter (· ≠ 0) = S_pos ∪ S_neg := by
        ext r; simp only [Finset.mem_filter, Finset.mem_union, S_pos, S_neg, ne_iff_lt_or_gt]; tauto
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one,
        hpart, Finset.card_union_of_disjoint hdisj_pn]
    exact Nat.sub_le_iff_le_add.mpr (by linarith [(Finset.sum_le_sum hterm).trans_eq Finset.sum_add_distrib])
  have hXp_lower : S_pos.card ≤ ∑ x ∈ X_pos, Q.rootMultiplicity x := by
    simpa [hXp_card] using Finset.sum_le_sum (f := fun _ => (1 : ℕ)) (g := fun x => Q.rootMultiplicity x) fun x hx =>
      Nat.succ_le_of_lt ((Polynomial.rootMultiplicity_pos hQ0).mpr (hXp_mem x hx).2.2)
  have hXn_lower : S_neg.card ≤ ∑ x ∈ X_neg, Q.rootMultiplicity x := by
    simpa [hXn_card] using Finset.sum_le_sum (f := fun _ => (1 : ℕ)) (g := fun x => Q.rootMultiplicity x) fun x hx =>
      Nat.succ_le_of_lt ((Polynomial.rootMultiplicity_pos hQ0).mpr (hXn_mem x hx).2.2)
  have hcard_sum : S_pos.card + S_neg.card ≤ d := by
    have hsub : S_pos ∪ S_neg ⊆ S := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have h1 : S_pos.card + S_neg.card = ∑ _r ∈ S_pos ∪ S_neg, (1 : ℕ) := by
      rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_union_of_disjoint hdisj_pn]
    have h2 : ∑ _r ∈ S_pos ∪ S_neg, (1 : ℕ) ≤ ∑ r ∈ S, P.rootMultiplicity r :=
      (Finset.sum_le_sum fun r hr =>
        (Polynomial.rootMultiplicity_pos hP0).mpr ((Polynomial.mem_roots hP0).mp (Multiset.mem_toFinset.mp (hsub hr)))).trans
        (Finset.sum_le_sum_of_subset hsub)
    linarith
  have hQ_real_card : d ≤ Q.roots.card := by
    let T : Finset ℝ := S ∪ (X_pos ∪ X_neg)
    have hT_le : ∑ x ∈ T, Q.roots.count x ≤ Q.roots.card := by
      rw [← Finset.sum_filter_of_ne (fun x _ hx => Multiset.mem_toFinset.mpr
        (Multiset.count_pos.mp (Nat.pos_of_ne_zero hx)))]
      exact (Finset.sum_le_sum_of_subset fun _ hx => (Finset.mem_filter.mp hx).2).trans_eq
        (Multiset.toFinset_sum_count_eq Q.roots)
    have hT_eq : ∑ x ∈ T, Q.roots.count x =
        (∑ r ∈ S, Q.rootMultiplicity r) + (∑ x ∈ X_pos, Q.rootMultiplicity x) +
          (∑ x ∈ X_neg, Q.rootMultiplicity x) := by
      dsimp only [T]
      rw [Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hdisj_SXp, hdisj_SXn⟩),
        Finset.sum_union hdisj_XpXn, add_assoc]
      congr 1 <;> [skip; congr 1] <;> exact Finset.sum_congr rfl fun _ _ => Polynomial.count_roots Q
    have hadd : (d - (S_pos.card + S_neg.card)) + (S_pos.card + S_neg.card) = d := Nat.sub_add_cancel hcard_sum
    linarith
  have _ := hd
  exact isHyperbolicRealPoly_of_card_roots hQ0 (hQ_deg ▸ hQ_real_card)

private theorem hyperbolic_of_euler_pos_witness {op : Polynomial ℝ → Polynomial ℝ} {P : Polynomial ℝ}
    (hP : IsHyperbolicRealPoly P)
    (hop_comm : ∀ R : Polynomial ℝ, op (R.comp (-Polynomial.X)) = (op R).comp (-Polynomial.X))
    (hop_deg0 : ∀ R : Polynomial ℝ, R.natDegree = 0 → op R = R)
    (hop_deg : ∀ R : Polynomial ℝ, R ≠ 0 → 1 ≤ R.natDegree → R.natDegree = P.natDegree →
      op R ≠ 0 ∧ (op R).natDegree = R.natDegree)
    (hop_mult : ∀ R : Polynomial ℝ, R ≠ 0 → op R ≠ 0 →
      R.rootMultiplicity 0 ≤ (op R).rootMultiplicity 0 ∧
      ∀ r : ℝ, r ≠ 0 → R.rootMultiplicity r - 1 ≤ (op R).rootMultiplicity r)
    (hop_pos : ∀ R : Polynomial ℝ, IsHyperbolicRealPoly R → R ≠ 0 → 1 ≤ R.natDegree → R.natDegree = P.natDegree →
      ∃ X_pos : Finset ℝ,
        (∀ x ∈ X_pos, 0 < x ∧ R.eval x ≠ 0 ∧ (op R).eval x = 0) ∧
        X_pos.card = (R.roots.toFinset.filter (0 < ·)).card) :
    IsHyperbolicRealPoly (op P) ∧ (op P).natDegree = P.natDegree := by
  rcases Nat.eq_zero_or_pos P.natDegree with hd0 | hd_pos
  · rw [hop_deg0 P hd0]; exact ⟨hP, rfl⟩
  · have hP0 : P ≠ 0 := fun h0 => by
      have hI := hP Complex.I (by rw [h0, map_zero]); simp only [Complex.I_im] at hI; norm_num at hI
    obtain ⟨hQ0, hQ_deg⟩ := hop_deg P hP0 hd_pos rfl
    obtain ⟨hmult0, hmult_nz⟩ := hop_mult P hP0 hQ0
    have hXp := hop_pos P hP hP0 hd_pos rfl
    set P' : Polynomial ℝ := P.comp (-Polynomial.X)
    have hP'_hyp : IsHyperbolicRealPoly P' := comp_neg_X_hyperbolic hP
    have hP'_deg : P'.natDegree = P.natDegree := comp_neg_X_natDegree P
    have hP'0 : P' ≠ 0 := fun h0 => by
      have := congrArg Polynomial.natDegree h0; rw [Polynomial.natDegree_zero, hP'_deg] at this; linarith
    obtain ⟨X_pos', hXp'_mem, hXp'_card⟩ := hop_pos P' hP'_hyp hP'0 (by linarith) hP'_deg
    have hSn_card : (P.roots.toFinset.filter (· < 0)).card = (P'.roots.toFinset.filter (0 < ·)).card := by
      refine Finset.card_bij (fun r _ => -r) (fun r hr => ?_) (fun r₁ _ r₂ _ h => by linarith) (fun r hr => ?_)
      · simp only [Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.mem_roots hP'0] at hr ⊢
        refine ⟨?_, by linarith [hr.2]⟩
        change (P.comp (-Polynomial.X)).eval (-r) = 0
        rw [Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X, neg_neg]; exact hr.1
      · simp only [Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots hP'0] at hr
        refine ⟨-r, ?_, neg_neg r⟩
        simp only [Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots hP0]
        refine ⟨?_, by linarith [hr.2]⟩
        have hev : (P.comp (-Polynomial.X)).eval r = 0 := hr.1
        rwa [Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X] at hev
    have hXn : ∃ X_neg : Finset ℝ,
        (∀ x ∈ X_neg, x < 0 ∧ P.eval x ≠ 0 ∧ (op P).eval x = 0) ∧
        X_neg.card = (P.roots.toFinset.filter (· < 0)).card := by
      refine ⟨X_pos'.image Neg.neg, fun x hx => ?_, ?_⟩
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨hy_pos, hyP', hyQ'⟩ := hXp'_mem y hy; rw [hop_comm P] at hyQ'
        dsimp only [P'] at hyP'; rw [Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X] at hyP' hyQ'
        exact ⟨by linarith, hyP', hyQ'⟩
      · rw [Finset.card_image_of_injective X_pos' neg_injective, hXp'_card, hSn_card]
    exact ⟨hyperbolic_of_pos_neg_zero_root_counts hP hP0 hd_pos hQ0 hQ_deg hmult0 hmult_nz hXp hXn, hQ_deg⟩

-- ============================================================================
-- SECTION 3: EULER-LAGUERRE MULTIPLIERS & HURWITZ GAUSSIAN LIMIT (`c ≥ 0`)
-- ============================================================================

/-- **All-Degree Positive Euler-Laguerre Multiplier (`1 + r X D`, `r ≥ 0`):** -/
theorem eulerShiftPos_preserves_hyperbolic {r : ℝ} (hr : 0 ≤ r) {P : Polynomial ℝ}
    (hP : IsHyperbolicRealPoly P) :
    IsHyperbolicRealPoly (eulerShiftPos r P) ∧ (eulerShiftPos r P).natDegree = P.natDegree := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · have heq : eulerShiftPos 0 P = P := by unfold eulerShiftPos; simp
    rw [heq]; exact ⟨hP, rfl⟩
  · refine hyperbolic_of_euler_pos_witness hP
      (fun R => by ext k; rw [eulerShiftPos_coeff, comp_neg_X_coeff, comp_neg_X_coeff, eulerShiftPos_coeff]; ring)
      (fun R h0 => by
        have hC := Polynomial.eq_C_of_natDegree_eq_zero h0
        unfold eulerShiftPos eulerTheta; conv_lhs => rw [hC, Polynomial.derivative_C, mul_zero, mul_zero, add_zero]; rw [← hC])
      (fun R hR0 _ _ => by
        have hcd : (eulerShiftPos r R).coeff R.natDegree ≠ 0 := by
          rw [eulerShiftPos_coeff]; exact mul_ne_zero (by positivity) (Polynomial.leadingCoeff_ne_zero.mpr hR0)
        have hne : eulerShiftPos r R ≠ 0 := fun h0 => by rw [h0, Polynomial.coeff_zero] at hcd; exact hcd rfl
        have hle : (eulerShiftPos r R).natDegree ≤ R.natDegree :=
          Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => by
            rw [eulerShiftPos_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt hm, mul_zero]
        exact ⟨hne, le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hcd)⟩)
      (fun R hR0 hQ0 =>
        have hdvd := euler_dvd_zero_and_nonzero (fun k => ⟨1 + r * (k : ℝ), eulerShiftPos_coeff r R k⟩) ⟨r, rfl⟩
        ⟨hdvd.1 hR0 hQ0, fun a _ => hdvd.2 a hR0 hQ0⟩)
      (fun R _ hR0 _ _ => by
        let S_pos : Finset ℝ := R.roots.toFinset.filter (0 < ·)
        set k_pos : ℕ := S_pos.card
        rcases Nat.eq_zero_or_pos k_pos with hk0 | hk_pos
        · exact ⟨∅, fun _ hx => by simp at hx, by simp [hk0]⟩
        · let rEmb : Fin k_pos ↪o ℝ := S_pos.orderEmbOfFin rfl
          have hr_mem : ∀ i : Fin k_pos, 0 < rEmb i ∧ R.eval (rEmb i) = 0 := fun i => by
            have hm := Finset.mem_filter.mp (Finset.orderEmbOfFin_mem S_pos rfl i)
            exact ⟨hm.2, (Polynomial.mem_roots hR0).mp (Multiset.mem_toFinset.mp hm.1)⟩
          let f : ℝ → ℝ := fun x => x ^ (1 / r) * R.eval x
          have hf_cont : Continuous f := (continuous_id.rpow_const (fun _ => Or.inr (by positivity))).mul R.continuous
          have hf_deriv : ∀ x : ℝ, 0 < x →
              HasDerivAt f ((1 / r) * x ^ (1 / r - 1) * (eulerShiftPos r R).eval x) x := fun x hx => by
            refine ((Real.hasDerivAt_rpow_const (p := 1 / r) (Or.inl hx.ne')).mul (R.hasDerivAt x)).congr_deriv ?_
            have hxr : x ^ (1 / r) = x ^ (1 / r - 1) * x := by
              conv_lhs => rw [show (1 / r : ℝ) = (1 / r - 1) + 1 by ring, Real.rpow_add hx, Real.rpow_one]
            have hev : (eulerShiftPos r R).eval x = R.eval x + r * x * (Polynomial.derivative R).eval x := by
              unfold eulerShiftPos eulerTheta; simp [mul_assoc]
            rw [hev, hxr]; field_simp [hr_pos.ne']
          have h0_root : ∃ ξ : ℝ, ξ ∈ Set.Ioo 0 (rEmb ⟨0, hk_pos⟩) ∧ (eulerShiftPos r R).eval ξ = 0 := by
            obtain ⟨ξ, hξ_mem, hξ_d⟩ := exists_hasDerivAt_eq_zero (hr_mem ⟨0, hk_pos⟩).1 hf_cont.continuousOn
              (by dsimp only [f]; rw [Real.zero_rpow (by positivity), zero_mul, (hr_mem ⟨0, hk_pos⟩).2, mul_zero])
              (fun x hx => hf_deriv x hx.1)
            exact ⟨ξ, hξ_mem, (mul_eq_zero.mp hξ_d).resolve_left
              (mul_ne_zero (by positivity) (Real.rpow_pos_of_pos hξ_mem.1 _).ne')⟩
          have hmid_root : ∀ j : ℕ, (hj1 : 1 ≤ j) → (hj : j < k_pos) →
              ∃ ξ : ℝ, ξ ∈ Set.Ioo (rEmb ⟨j - 1, lt_trans (Nat.sub_lt hj1 zero_lt_one) hj⟩) (rEmb ⟨j, hj⟩) ∧
                (eulerShiftPos r R).eval ξ = 0 := fun j hj1 hj => by
            have hjm : j - 1 < k_pos := lt_trans (Nat.sub_lt hj1 zero_lt_one) hj
            have hab := rEmb.strictMono (Fin.mk_lt_mk.mpr (Nat.sub_lt hj1 zero_lt_one) : (⟨j - 1, hjm⟩ : Fin k_pos) < ⟨j, hj⟩)
            obtain ⟨ξ, hξ_mem, hξ_d⟩ := exists_hasDerivAt_eq_zero hab hf_cont.continuousOn
              (by dsimp only [f]; rw [(hr_mem ⟨j - 1, hjm⟩).2, (hr_mem ⟨j, hj⟩).2, mul_zero, mul_zero])
              (fun x hx => hf_deriv x (lt_trans (hr_mem ⟨j - 1, hjm⟩).1 hx.1))
            exact ⟨ξ, hξ_mem, (mul_eq_zero.mp hξ_d).resolve_left
              (mul_ne_zero (by positivity) (Real.rpow_pos_of_pos (lt_trans (hr_mem ⟨j - 1, hjm⟩).1 hξ_mem.1) _).ne')⟩
          let ξ : ℕ → ℝ := fun j => if hj0 : j = 0 then h0_root.choose
            else if hjk : j < k_pos then (hmid_root j (Nat.pos_of_ne_zero hj0) hjk).choose else 0
          have hξ_spec : ∀ j : ℕ, (hj : j < k_pos) →
              0 < ξ j ∧ ξ j < rEmb ⟨j, hj⟩ ∧
              (∀ hj1 : 1 ≤ j, rEmb ⟨j - 1, lt_trans (Nat.sub_lt hj1 zero_lt_one) hj⟩ < ξ j) ∧
              (eulerShiftPos r R).eval (ξ j) = 0 := fun j hj => by
            by_cases hj0 : j = 0
            · subst hj0; have hs := h0_root.choose_spec; simp only [ξ, ↓reduceDIte]
              exact ⟨hs.1.1, hs.1.2, fun h1 => absurd h1 (Nat.not_succ_le_zero 0), hs.2⟩
            · have hs := (hmid_root j (Nat.pos_of_ne_zero hj0) hj).choose_spec; simp only [ξ, hj0, ↓reduceDIte, hj]
              exact ⟨lt_trans (hr_mem ⟨j - 1, lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero hj0) zero_lt_one) hj⟩).1 hs.1.1,
                hs.1.2, fun _ => hs.1.1, hs.2⟩
          have hξ_mono := strictMonoOn_range_of_succ (k := k_pos) (f := ξ) fun j hj1 => by
            have h1 := (hξ_spec j (Nat.lt_of_succ_lt hj1)).2.1
            have h2 := (hξ_spec (j + 1) hj1).2.2.1 (Nat.succ_pos j)
            simpa [Nat.add_sub_cancel] using lt_trans h1 h2
          refine ⟨(Finset.range k_pos).image ξ, fun x hx => ?_, ?_⟩
          · obtain ⟨j, hj_rng, rfl⟩ := Finset.mem_image.mp hx
            have hj := Finset.mem_range.mp hj_rng; have hsp := hξ_spec j hj
            have hR_ne : R.eval (ξ j) ≠ 0 := fun hR_z => by
              have hm : (ξ j : ℝ) ∈ (S_pos : Set ℝ) :=
                Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hR0).mpr hR_z), hsp.1⟩
              rw [← Finset.range_orderEmbOfFin S_pos rfl] at hm; obtain ⟨l, hl_eq⟩ := hm; rw [← hl_eq] at hsp
              by_cases hj0 : j = 0
              · subst hj0; exact absurd (rEmb.monotone (Fin.mk_le_mk.mpr (Nat.zero_le l))) (not_le_of_gt hsp.2.1)
              · have hl_lt : (l : ℕ) < j := by
                  by_contra hge; exact absurd (rEmb.monotone (Fin.mk_le_mk.mpr (not_lt.mp hge))) (not_le_of_gt hsp.2.1)
                exact absurd (rEmb.monotone (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt hl_lt)))
                  (not_le_of_gt (hsp.2.2.1 (Nat.pos_of_ne_zero hj0)))
            exact ⟨hsp.1, hR_ne, hsp.2.2.2⟩
          · rw [Finset.card_image_of_injOn (injOn_range_of_strict hξ_mono), Finset.card_range])

/-- **All-Degree Negative Euler-Laguerre Multiplier (`1 - s X D`, `0 ≤ s < 1 / deg P`):** -/
theorem eulerShiftNeg_preserves_hyperbolic {s : ℝ} (hs : 0 ≤ s) {P : Polynomial ℝ}
    (hs_bd : 1 ≤ P.natDegree → s < 1 / (P.natDegree : ℝ)) (hP : IsHyperbolicRealPoly P) :
    IsHyperbolicRealPoly (eulerShiftNeg s P) ∧ (eulerShiftNeg s P).natDegree = P.natDegree := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · have heq : eulerShiftNeg 0 P = P := by unfold eulerShiftNeg; simp
    rw [heq]; exact ⟨hP, rfl⟩
  · refine hyperbolic_of_euler_pos_witness hP
      (fun R => by ext k; rw [eulerShiftNeg_coeff, comp_neg_X_coeff, comp_neg_X_coeff, eulerShiftNeg_coeff]; ring)
      (fun R h0 => by
        have hC := Polynomial.eq_C_of_natDegree_eq_zero h0
        unfold eulerShiftNeg eulerTheta; conv_lhs => rw [hC, Polynomial.derivative_C, mul_zero, mul_zero, sub_zero]; rw [← hC])
      (fun R hR0 hd hdeg_eq => by
        have hsd : s * (R.natDegree : ℝ) < 1 :=
          (lt_div_iff₀ (Nat.cast_pos.mpr hd)).mp (hdeg_eq ▸ hs_bd (hdeg_eq ▸ hd))
        have hcd : (eulerShiftNeg s R).coeff R.natDegree ≠ 0 := by
          rw [eulerShiftNeg_coeff]; exact mul_ne_zero (by linarith) (Polynomial.leadingCoeff_ne_zero.mpr hR0)
        have hne : eulerShiftNeg s R ≠ 0 := fun h0 => by rw [h0, Polynomial.coeff_zero] at hcd; exact hcd rfl
        have hle : (eulerShiftNeg s R).natDegree ≤ R.natDegree :=
          Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => by
            rw [eulerShiftNeg_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt hm, mul_zero]
        exact ⟨hne, le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hcd)⟩)
      (fun R hR0 hQ0 =>
        have hdvd := euler_dvd_zero_and_nonzero (fun k => ⟨1 - s * (k : ℝ), eulerShiftNeg_coeff s R k⟩)
          ⟨-s, by unfold eulerShiftNeg; rw [Polynomial.C_neg, neg_mul, sub_eq_add_neg]⟩
        ⟨hdvd.1 hR0 hQ0, fun a _ => hdvd.2 a hR0 hQ0⟩)
      (fun R _ hR0 hd hdeg_eq => by
        have hs_lt : s < 1 / (R.natDegree : ℝ) := hdeg_eq ▸ hs_bd (hdeg_eq ▸ hd)
        let S_pos : Finset ℝ := R.roots.toFinset.filter (0 < ·)
        set k_pos : ℕ := S_pos.card
        rcases Nat.eq_zero_or_pos k_pos with hk0 | hk_pos
        · exact ⟨∅, fun _ hx => by simp at hx, by simp [hk0]⟩
        · let rEmb : Fin k_pos ↪o ℝ := S_pos.orderEmbOfFin rfl
          have hr_mem : ∀ i : Fin k_pos, 0 < rEmb i ∧ R.eval (rEmb i) = 0 := fun i => by
            have hm := Finset.mem_filter.mp (Finset.orderEmbOfFin_mem S_pos rfl i)
            exact ⟨hm.2, (Polynomial.mem_roots hR0).mp (Multiset.mem_toFinset.mp hm.1)⟩
          let g : ℝ → ℝ := fun x => x ^ (-(1 / s)) * R.eval x
          have hg_cont : ContinuousOn g (Set.Ici (rEmb ⟨k_pos - 1, Nat.sub_lt hk_pos zero_lt_one⟩)) := by
            refine ContinuousOn.mul (continuousOn_of_forall_continuousAt fun x hx =>
              continuousAt_id.rpow_const (Or.inl (lt_of_lt_of_le (hr_mem _).1 (Set.mem_Ici.mp hx)).ne'))
              R.continuous.continuousOn
          have hg_deriv : ∀ x : ℝ, 0 < x →
              HasDerivAt g ((-1 / s) * x ^ (-(1 / s) - 1) * (eulerShiftNeg s R).eval x) x := fun x hx => by
            refine ((Real.hasDerivAt_rpow_const (p := -(1 / s)) (Or.inl hx.ne')).mul (R.hasDerivAt x)).congr_deriv ?_
            have hxr : x ^ (-(1 / s)) = x ^ (-(1 / s) - 1) * x := by
              conv_lhs => rw [show -(1 / s : ℝ) = (-(1 / s) - 1) + 1 by ring, Real.rpow_add hx, Real.rpow_one]
            have hev : (eulerShiftNeg s R).eval x = R.eval x - s * x * (Polynomial.derivative R).eval x := by
              unfold eulerShiftNeg eulerTheta; simp [mul_assoc]
            rw [hev, hxr]; field_simp [hs_pos.ne']; ring
          have hg_lim : Tendsto g atTop (𝓝 0) := by
            have hsum_eq : ∀ᶠ x : ℝ in atTop,
                g x = ∑ j ∈ Finset.range (R.natDegree + 1), R.coeff j * x ^ ((j : ℝ) - 1 / s) := by
              filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
              dsimp only [g]; rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [← Real.rpow_natCast x j, mul_left_comm, ← Real.rpow_add hx]; congr 2; ring
            have hsum_lim : Tendsto (fun x : ℝ => ∑ j ∈ Finset.range (R.natDegree + 1),
                R.coeff j * x ^ ((j : ℝ) - 1 / s)) atTop (𝓝 0) := by
              have h0 : (0 : ℝ) = ∑ _j ∈ Finset.range (R.natDegree + 1), (0 : ℝ) := by simp
              rw [h0]; refine tendsto_finset_sum' _ _ _ fun j hj => ?_
              have hj_le : (j : ℝ) ≤ (R.natDegree : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              have hd_lt : (R.natDegree : ℝ) < 1 / s := (lt_div_iff₀ hs_pos).mpr
                (by rw [mul_comm]; exact (lt_div_iff₀ (Nat.cast_pos.mpr hd)).mp hs_lt)
              simpa [show (j : ℝ) - 1 / s = -(1 / s - (j : ℝ)) by ring] using
                (tendsto_rpow_neg_atTop (by linarith : 0 < 1 / s - (j : ℝ))).const_mul (R.coeff j)
            exact hsum_lim.congr' (hsum_eq.mono fun _ h => h.symm)
          have htop_root : ∃ ξ : ℝ, rEmb ⟨k_pos - 1, Nat.sub_lt hk_pos zero_lt_one⟩ < ξ ∧
              (eulerShiftNeg s R).eval ξ = 0 := by
            obtain ⟨ξ, hξ_gt, hξ_d⟩ := rolle_at_top hg_cont (fun x hx => hg_deriv x (lt_trans (hr_mem _).1 hx))
              (by dsimp only [g]; rw [(hr_mem _).2, mul_zero]) hg_lim
            exact ⟨ξ, hξ_gt, (mul_eq_zero.mp hξ_d).resolve_left
              (mul_ne_zero (div_ne_zero (by norm_num) hs_pos.ne')
                (Real.rpow_pos_of_pos (lt_trans (hr_mem _).1 hξ_gt) _).ne')⟩
          have hmid_root : ∀ j : ℕ, (hj1 : j + 1 < k_pos) →
              ∃ ξ : ℝ, ξ ∈ Set.Ioo (rEmb ⟨j, Nat.lt_of_succ_lt hj1⟩) (rEmb ⟨j + 1, hj1⟩) ∧
                (eulerShiftNeg s R).eval ξ = 0 := fun j hj1 => by
            have hab := rEmb.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j) :
              (⟨j, Nat.lt_of_succ_lt hj1⟩ : Fin k_pos) < ⟨j + 1, hj1⟩)
            have hcont_seg : ContinuousOn g (Set.Icc (rEmb ⟨j, Nat.lt_of_succ_lt hj1⟩) (rEmb ⟨j + 1, hj1⟩)) := by
              refine ContinuousOn.mul ?_ R.continuous.continuousOn
              exact continuousOn_of_forall_continuousAt fun x hx =>
                continuousAt_id.rpow_const (Or.inl (lt_of_lt_of_le (hr_mem _).1 hx.1).ne')
            obtain ⟨ξ, hξ_mem, hξ_d⟩ := exists_hasDerivAt_eq_zero hab hcont_seg
              (by dsimp only [g]; rw [(hr_mem ⟨j, Nat.lt_of_succ_lt hj1⟩).2, (hr_mem ⟨j + 1, hj1⟩).2, mul_zero, mul_zero])
              (fun x hx => hg_deriv x (lt_trans (hr_mem _).1 hx.1))
            exact ⟨ξ, hξ_mem, (mul_eq_zero.mp hξ_d).resolve_left
              (mul_ne_zero (div_ne_zero (by norm_num) hs_pos.ne')
                (Real.rpow_pos_of_pos (lt_trans (hr_mem _).1 hξ_mem.1) _).ne')⟩
          let ξ : ℕ → ℝ := fun j => if hj : j + 1 < k_pos then (hmid_root j hj).choose
            else if hj_top : j = k_pos - 1 then htop_root.choose else 0
          have hξ_spec : ∀ j : ℕ, (hj : j < k_pos) →
              rEmb ⟨j, hj⟩ < ξ j ∧ (∀ hj1 : j + 1 < k_pos, ξ j < rEmb ⟨j + 1, hj1⟩) ∧
              (eulerShiftNeg s R).eval (ξ j) = 0 := fun j hj => by
            by_cases hj1_not : j + 1 < k_pos
            · have hs := (hmid_root j hj1_not).choose_spec; simp only [ξ, hj1_not, ↓reduceDIte]; exact ⟨hs.1.1, fun _ => hs.1.2, hs.2⟩
            · have hk1 : k_pos - 1 + 1 = k_pos := Nat.sub_add_cancel hk_pos
              have hj_sub : j = k_pos - 1 := by linarith
              subst hj_sub; have hs := htop_root.choose_spec; simp only [ξ, hj1_not, ↓reduceDIte]
              exact ⟨hs.1, fun hbad => hbad.elim, hs.2⟩
          have hξ_mono := strictMonoOn_range_of_succ (k := k_pos) (f := ξ) fun j hj1 =>
            lt_trans ((hξ_spec j (Nat.lt_of_succ_lt hj1)).2.1 hj1) (hξ_spec (j + 1) hj1).1
          refine ⟨(Finset.range k_pos).image ξ, fun x hx => ?_, ?_⟩
          · obtain ⟨j, hj_rng, rfl⟩ := Finset.mem_image.mp hx
            have hj := Finset.mem_range.mp hj_rng; have hsp := hξ_spec j hj
            have hξ_pos : 0 < ξ j := lt_trans (hr_mem ⟨j, hj⟩).1 hsp.1
            have hR_ne : R.eval (ξ j) ≠ 0 := fun hR_z => by
              have hm : (ξ j : ℝ) ∈ (S_pos : Set ℝ) :=
                Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hR0).mpr hR_z), hξ_pos⟩
              rw [← Finset.range_orderEmbOfFin S_pos rfl] at hm; obtain ⟨l, hl_eq⟩ := hm; rw [← hl_eq] at hsp
              have hgt_j : j < (l : ℕ) := by
                by_contra hle; exact absurd (rEmb.monotone (Fin.mk_le_mk.mpr (not_lt.mp hle))) (not_le_of_gt hsp.1)
              by_cases hj1 : j + 1 < k_pos
              · exact absurd (rEmb.monotone (Fin.mk_le_mk.mpr hgt_j)) (not_le_of_gt (hsp.2.1 hj1))
              · linarith [l.isLt]
            exact ⟨hξ_pos, hR_ne, hsp.2.2⟩
          · rw [Finset.card_image_of_injOn (injOn_range_of_strict hξ_mono), Finset.card_range])

/-- **Quadratic Euler-Laguerre Step `(1 - a (X D)^2)` Preservation (`0 ≤ a < 1 / (deg P)^2`):** -/
theorem eulerQuadStep_preserves_hyperbolic {a : ℝ} (ha : 0 ≤ a) {P : Polynomial ℝ}
    (ha_bd : 1 ≤ P.natDegree → a < 1 / (P.natDegree : ℝ) ^ 2) (hP : IsHyperbolicRealPoly P) :
    IsHyperbolicRealPoly (eulerQuadStep a P) ∧ (eulerQuadStep a P).natDegree = P.natDegree := by
  set r : ℝ := Real.sqrt a
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg a
  have hr_sq : r ^ 2 = a := Real.sq_sqrt ha
  rw [← hr_sq, eulerQuadStep_eq_shiftNeg_shiftPos]
  have h1 := eulerShiftPos_preserves_hyperbolic hr_nn hP
  have hr_bd : 1 ≤ (eulerShiftPos r P).natDegree → r < 1 / ((eulerShiftPos r P).natDegree : ℝ) := fun hd => by
    rw [h1.2] at hd ⊢
    have hd_pos : (0 : ℝ) < (P.natDegree : ℝ) := Nat.cast_pos.mpr hd
    have hsq : r ^ 2 < (1 / (P.natDegree : ℝ)) ^ 2 := by rw [hr_sq, div_pow, one_pow]; exact ha_bd hd
    nlinarith [div_pos one_pos hd_pos]
  have h2 := eulerShiftNeg_preserves_hyperbolic hr_nn hr_bd h1.1
  exact ⟨h2.1, h2.2.trans h1.2⟩

/-- **Exact Euler-Laguerre Bisection Theorem (`N > c * (deg P)^2`):** -/
theorem eulerQuadStep_iterate_preserves_hyperbolic {c : ℝ} (hc : 0 ≤ c) {N : ℕ} (m : ℕ)
    {P : Polynomial ℝ} (hN_pos : 1 ≤ N)
    (hN_bisect : 1 ≤ P.natDegree → c * (P.natDegree : ℝ) ^ 2 < (N : ℝ))
    (hP : IsHyperbolicRealPoly P) :
    IsHyperbolicRealPoly (polyApplySeq (fun k => (1 - (c / (N : ℝ)) * (k : ℝ) ^ 2) ^ m) P) ∧
    (polyApplySeq (fun k => (1 - (c / (N : ℝ)) * (k : ℝ) ^ 2) ^ m) P).natDegree = P.natDegree := by
  rw [← eulerQuadStep_iterate_eq_polyApplySeq]
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have ha_nn : 0 ≤ c / (N : ℝ) := div_nonneg hc hNR.le
  induction m with
  | zero => exact ⟨hP, rfl⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have ha_bd : 1 ≤ ((eulerQuadStep (c / (N : ℝ)))^[m] P).natDegree →
        c / (N : ℝ) < 1 / (((eulerQuadStep (c / (N : ℝ)))^[m] P).natDegree : ℝ) ^ 2 := fun hd => by
      rw [ih.2] at hd ⊢
      have hd2 : (0 : ℝ) < (P.natDegree : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr hd)
      rw [div_lt_div_iff₀ hNR hd2]; nlinarith [hN_bisect hd]
    have hstep := eulerQuadStep_preserves_hyperbolic ha_nn ha_bd ih.1
    exact ⟨hstep.1, hstep.2.trans ih.2⟩

private theorem aeval_polyApplySeq_differentiable (w : ℕ → ℝ) (P : Polynomial ℝ) :
    Differentiable ℂ (fun z : ℂ => Polynomial.aeval z (polyApplySeq w P)) := by
  unfold polyApplySeq; simp_rw [map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
  exact Differentiable.fun_sum fun _ _ => (differentiable_const _).mul (differentiable_id.pow _)

/-- **Theorem 3a (Hurwitz Gaussian Multiplier Theorem `exp(-c k^2)` for ALL `c ≥ 0`):** -/
theorem gaussianMultiplier_preserves_hyperbolic {c : ℝ} (hc : 0 ≤ c) {P : Polynomial ℝ}
    (hP : IsHyperbolicRealPoly P) :
    IsHyperbolicRealPoly (polyApplySeq (fun k => Real.exp (-c * (k : ℝ) ^ 2)) P) ∧
    (polyApplySeq (fun k => Real.exp (-c * (k : ℝ) ^ 2)) P).natDegree = P.natDegree := by
  have hP0 : P ≠ 0 := fun h0 => by
    have hI := hP Complex.I (by rw [h0, map_zero]); simp only [Complex.I_im] at hI; norm_num at hI
  set Q := polyApplySeq (fun k => Real.exp (-c * (k : ℝ) ^ 2)) P
  have hdeg_g := polyApplySeq_natDegree_eq (w := fun k => Real.exp (-c * (k : ℝ) ^ 2)) hP0 (Real.exp_pos _).ne'
  refine ⟨?_, hdeg_g.2⟩
  let G : ℂ → ℂ := fun z => Polynomial.aeval z Q
  let F : ℕ → ℂ → ℂ := fun N z =>
    Polynomial.aeval z (polyApplySeq (fun k => (1 - (c / (N : ℝ)) * (k : ℝ) ^ 2) ^ N) P)
  have hG_ne0 : ∃ w : ℂ, G w ≠ 0 := by
    have hQC : Q.map (algebraMap ℝ ℂ) ≠ 0 := Polynomial.map_ne_zero hdeg_g.1
    obtain ⟨w, hw⟩ := Infinite.exists_notMem_finset (Q.map (algebraMap ℝ ℂ)).roots.toFinset
    refine ⟨w, fun h0 => hw (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQC).mpr ?_))⟩
    change (Q.map (algebraMap ℝ ℂ)).eval w = 0; rw [Polynomial.eval_map, ← Polynomial.aeval_def]; exact h0
  have h_unif_F : ∀ R : ℝ, 0 < R → TendstoUniformlyOn F G atTop (Metric.closedBall 0 R) := fun R _ => by
    set M : ℝ := max 1 R; have hM1 : 1 ≤ M := le_max_left 1 R; have hRM : R ≤ M := le_max_right 1 R
    let err : ℕ → ℝ := fun N => ∑ k ∈ Finset.range (P.natDegree + 1),
      |(1 - (c / (N : ℝ)) * (k : ℝ) ^ 2) ^ N - Real.exp (-c * (k : ℝ) ^ 2)| * (|P.coeff k| * M ^ P.natDegree)
    have herr_lim : Tendsto err atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∑ _k ∈ Finset.range (P.natDegree + 1), (0 : ℝ) := by simp
      dsimp only [err]; rw [h0]; refine tendsto_finset_sum' _ _ _ fun k _ => ?_
      have hlim_k : Tendsto (fun N : ℕ => (1 - (c / (N : ℝ)) * (k : ℝ) ^ 2) ^ N)
          atTop (𝓝 (Real.exp (-c * (k : ℝ) ^ 2))) :=
        (Real.tendsto_one_add_div_pow_exp (-c * (k : ℝ) ^ 2)).congr fun N => by congr 1; ring
      have hsub_k := ((hlim_k.sub (tendsto_const_nhds (x := Real.exp (-c * (k : ℝ) ^ 2)))).abs).mul_const
        (|P.coeff k| * M ^ P.natDegree)
      rwa [sub_self, abs_zero, zero_mul] at hsub_k
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (herr_lim.eventually (eventually_lt_nhds hε))
    rw [Filter.eventually_atTop]; refine ⟨N₁, fun N hN z hz => ?_⟩
    have hzM : ‖z‖ ≤ M := (by simpa [Metric.mem_closedBall, dist_zero_right] using hz : ‖z‖ ≤ R).trans hRM
    have hdiff : G z - F N z = ∑ k ∈ Finset.range (P.natDegree + 1),
        (((Real.exp (-c * (k : ℝ) ^ 2) - (1 - (c / (N : ℝ)) * (k : ℝ) ^ 2) ^ N) * P.coeff k : ℝ) : ℂ) * z ^ k := by
      dsimp only [G, F, Q]; unfold polyApplySeq
      simp_rw [map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, Complex.coe_algebraMap]
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ => ?_; push_cast; ring
    rw [dist_eq_norm, hdiff]
    refine lt_of_le_of_lt ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)) (hN₁ N hN)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, norm_pow, abs_sub_comm]
    have hzk : ‖z‖ ^ k ≤ M ^ P.natDegree :=
      (pow_le_pow_left₀ (norm_nonneg z) hzM k).trans
        (pow_le_pow_right₀ hM1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
    calc |(1 - (c / (N : ℝ)) * (k : ℝ) ^ 2) ^ N - Real.exp (-c * (k : ℝ) ^ 2)| * |P.coeff k| * ‖z‖ ^ k
        ≤ _ := mul_le_mul_of_nonneg_left hzk (by positivity)
      _ = _ := by ring
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (c * (P.natDegree : ℝ) ^ 2)
  have hN₀_pos : 1 ≤ N₀ := by
    by_contra hlt; have h0 : N₀ = 0 := by linarith
    rw [h0, Nat.cast_zero] at hN₀; exact absurd hN₀ (not_lt.mpr (by positivity))
  have h_unif' : ∀ R : ℝ, 0 < R → TendstoUniformlyOn (fun n => F (N₀ + n)) G atTop (Metric.closedBall 0 R) := by
    intro R hR; rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp (h_unif_F R hR)) ε hε)
    rw [Filter.eventually_atTop]; exact ⟨N₁, fun n hn z hz => hN₁ (N₀ + n) (le_trans hn (Nat.le_add_left n N₀)) z hz⟩
  intro z₀ hz₀
  exact hurwitz_real_zeros_of_uniform_limit_entire (fun n => aeval_polyApplySeq_differentiable _ P)
    (aeval_polyApplySeq_differentiable _ P) hG_ne0 h_unif' (fun n _ z hz =>
      (eulerQuadStep_iterate_preserves_hyperbolic hc (N₀ + n) (le_trans hN₀_pos (Nat.le_add_right N₀ n))
        (fun _ => lt_of_lt_of_le hN₀ (by exact_mod_cast Nat.le_add_right N₀ n)) hP).1 z hz) hz₀

-- ============================================================================
-- SECTION 4: SIMPLE-ROOT ZERO-COLLISION IMMUNITY (`hermitePoulainStep` & `heatFlowStep`)
-- ============================================================================

/-- Every `HasSimpleRealRoots P` polynomial is hyperbolic (`IsHyperbolicRealPoly P`). -/
theorem hasSimpleRealRoots_implies_hyperbolic {P : Polynomial ℝ} (hS : HasSimpleRealRoots P) :
    IsHyperbolicRealPoly P := by
  obtain ⟨hP0, r, hr_mono, hr_eval⟩ := hS
  have hinj : Set.InjOn r (Finset.range P.natDegree) := injOn_range_of_strict hr_mono
  have hsub : (Finset.range P.natDegree).image r ⊆ P.roots.toFinset := fun x hx => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP0).mpr (hr_eval i (Finset.mem_range.mp hi)))
  have hle : P.natDegree ≤ P.roots.card := by
    calc P.natDegree = ((Finset.range P.natDegree).image r).card := by
          rw [Finset.card_image_of_injOn hinj, Finset.card_range]
      _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ P.roots.card := Multiset.toFinset_card_le P.roots
  exact isHyperbolicRealPoly_of_card_roots hP0 hle

private theorem hasSimpleRealRoots_comp_neg_X {P : Polynomial ℝ} (hS : HasSimpleRealRoots P) :
    HasSimpleRealRoots (P.comp (-Polynomial.X)) := by
  obtain ⟨hP0, r, hr_mono, hr_eval⟩ := hS
  have hP'0 : P.comp (-Polynomial.X) ≠ 0 := fun h0 => by
    have hk := congrArg (fun T : Polynomial ℝ => T.coeff P.natDegree) h0
    rw [Polynomial.coeff_zero, comp_neg_X_coeff] at hk
    exact Polynomial.leadingCoeff_ne_zero.mpr hP0 ((mul_eq_zero.mp hk).resolve_left (pow_ne_zero _ (by norm_num)))
  refine ⟨hP'0, fun i => -r (P.natDegree - 1 - i), fun i j hij hjd => ?_, fun i hi => ?_⟩
  · rw [comp_neg_X_natDegree] at hjd
    have hj1 : j + 1 ≤ P.natDegree := Nat.succ_le_of_lt hjd
    have hi1 : i + 1 ≤ P.natDegree := by linarith
    have hsub : P.natDegree - 1 - j < P.natDegree - 1 - i := by
      rw [Nat.sub_sub, Nat.sub_sub, add_comm 1 j, add_comm 1 i]
      have := Nat.sub_add_cancel hj1; have := Nat.sub_add_cancel hi1; linarith
    have hlt_d : P.natDegree - 1 - i < P.natDegree := by
      rw [Nat.sub_sub, add_comm 1 i]; exact Nat.sub_lt (by linarith) (by positivity)
    exact neg_lt_neg (hr_mono _ _ hsub hlt_d)
  · rw [comp_neg_X_natDegree] at hi
    rw [Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X, neg_neg]
    exact hr_eval _ (by rw [Nat.sub_sub, add_comm 1 i]; exact Nat.sub_lt (by linarith) (by positivity))

private theorem hermitePoulainStep_pos_simpleRoots {c : ℝ} (hc : 0 < c) {P : Polynomial ℝ}
    (hS : HasSimpleRealRoots P) :
    HasSimpleRealRoots (hermitePoulainStep c P) ∧ (hermitePoulainStep c P).natDegree = P.natDegree := by
  obtain ⟨hP0, r, hr_mono, hr_eval⟩ := hS
  set Q : Polynomial ℝ := hermitePoulainStep c P
  rcases Nat.eq_zero_or_pos P.natDegree with hd0 | hd_pos
  · have hP_c : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
    have hQ_eq : Q = P := by
      dsimp only [Q]; unfold hermitePoulainStep; rw [hP_c, Polynomial.derivative_C, mul_zero, sub_zero]
    rw [hQ_eq]; exact ⟨⟨hP0, r, hr_mono, hr_eval⟩, rfl⟩
  · set d : ℕ := P.natDegree
    have hder_lt : (Polynomial.C c * Polynomial.derivative P).natDegree < d :=
      (Polynomial.natDegree_C_mul_le c _).trans_lt
        (lt_of_le_of_lt (Polynomial.natDegree_derivative_le P) (Nat.sub_lt hd_pos zero_lt_one))
    have hQ_deg : Q.natDegree = d := by
      dsimp only [Q]; unfold hermitePoulainStep; exact Polynomial.natDegree_sub_eq_left_of_natDegree_lt hder_lt
    have hQ0 : Q ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hQ_deg; linarith
    let f : ℝ → ℝ := fun x => Real.exp (-x / c) * P.eval x
    have hf_cont : Continuous f := (Real.continuous_exp.comp (continuous_neg.div_const c)).mul P.continuous
    have hf_deriv : ∀ x : ℝ, HasDerivAt f ((-1 / c) * Real.exp (-x / c) * Q.eval x) x := fun x => by
      have h1 : HasDerivAt (fun t : ℝ => Real.exp (-t / c)) ((-1 / c) * Real.exp (-x / c)) x := by
        refine ((hasDerivAt_id x).neg.div_const c).exp.congr_deriv ?_; simp; ring
      refine (h1.mul (P.hasDerivAt x)).congr_deriv ?_
      dsimp only [Q]; unfold hermitePoulainStep; simp; field_simp [hc.ne']; ring
    have hf_lim : Tendsto f atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∑ _j ∈ Finset.range (d + 1), (0 : ℝ) := by simp
      have hsum_lim : Tendsto (fun x : ℝ => ∑ j ∈ Finset.range (d + 1), P.coeff j * (x ^ j * Real.exp (-x / c)))
          atTop (𝓝 0) := by
        rw [h0]; refine tendsto_finset_sum' _ _ _ fun j _ => ?_
        have h1 := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero j).comp (tendsto_id.atTop_div_const hc)).const_mul
          (P.coeff j * c ^ j)
        rw [mul_zero] at h1
        exact h1.congr fun x => by
          change (P.coeff j * c ^ j) * ((x / c) ^ j * Real.exp (-(x / c))) = P.coeff j * (x ^ j * Real.exp (-x / c))
          rw [div_pow, show -(x / c) = -x / c by ring]; field_simp [hc.ne']
      exact hsum_lim.congr fun x => by
        dsimp only [f]; rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
    have hmid : ∀ i : ℕ, (hi : i + 1 < d) → ∃ ξ : ℝ, r i < ξ ∧ ξ < r (i + 1) ∧ Q.eval ξ = 0 := fun i hi => by
      obtain ⟨ξ, hξ_mem, hξ_d⟩ := exists_hasDerivAt_eq_zero (hr_mono i (i + 1) (Nat.lt_succ_self i) hi)
        hf_cont.continuousOn (by dsimp only [f]; rw [hr_eval i (by linarith), hr_eval (i + 1) hi, mul_zero, mul_zero])
        (fun x _ => hf_deriv x)
      exact ⟨ξ, hξ_mem.1, hξ_mem.2, (mul_eq_zero.mp hξ_d).resolve_left
        (mul_ne_zero (div_ne_zero (by norm_num) hc.ne') (Real.exp_pos _).ne')⟩
    have htop : ∃ ξ : ℝ, r (d - 1) < ξ ∧ Q.eval ξ = 0 := by
      obtain ⟨ξ, hξ_gt, hξ_d⟩ := rolle_at_top hf_cont.continuousOn (fun x _ => hf_deriv x)
        (by dsimp only [f]; rw [hr_eval (d - 1) (Nat.sub_lt hd_pos zero_lt_one), mul_zero]) hf_lim
      exact ⟨ξ, hξ_gt, (mul_eq_zero.mp hξ_d).resolve_left
        (mul_ne_zero (div_ne_zero (by norm_num) hc.ne') (Real.exp_pos _).ne')⟩
    let ξ : ℕ → ℝ := fun j => if hj : j + 1 < d then (hmid j hj).choose
      else if hj_top : j = d - 1 then htop.choose else 0
    have hξ_spec : ∀ j : ℕ, (hj : j < d) → r j < ξ j ∧ (∀ hj1 : j + 1 < d, ξ j < r (j + 1)) ∧ Q.eval (ξ j) = 0 :=
      fun j hj => by
        by_cases hj1_not : j + 1 < d
        · have hs := (hmid j hj1_not).choose_spec; simp only [ξ, hj1_not, ↓reduceDIte]; exact ⟨hs.1, fun _ => hs.2.1, hs.2.2⟩
        · have hd1 : d - 1 + 1 = d := Nat.sub_add_cancel hd_pos
          have hj_sub : j = d - 1 := by linarith
          subst hj_sub; have hs := htop.choose_spec; simp only [ξ, hj1_not, ↓reduceDIte]
          exact ⟨hs.1, fun hbad => hbad.elim, hs.2⟩
    refine ⟨⟨hQ0, ξ, fun i j hij hjd => ?_, fun i hi => (hξ_spec i (by linarith)).2.2⟩, hQ_deg⟩
    rw [hQ_deg] at hjd
    have hle : r (i + 1) ≤ r j := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hij) with rfl | hlt
      · exact le_rfl
      · exact (hr_mono (i + 1) j hlt hjd).le
    linarith [(hξ_spec i (by linarith)).2.1 (by linarith), (hξ_spec j hjd).1]

/-- **Simple-Root Zero-Collision Immunity for `hermitePoulainStep` (`c ≠ 0`) & `heatFlowStep` (`s ≥ 0`):** -/
theorem hermitePoulainStep_and_heatFlowStep_preserve_simpleRealRoots :
    (∀ {c : ℝ}, c ≠ 0 → ∀ {P : Polynomial ℝ}, HasSimpleRealRoots P →
      HasSimpleRealRoots (hermitePoulainStep c P) ∧ (hermitePoulainStep c P).natDegree = P.natDegree) ∧
    (∀ {s : ℝ}, 0 ≤ s → ∀ (N m : ℕ) {P : Polynomial ℝ}, HasSimpleRealRoots P →
      HasSimpleRealRoots ((fun Q : Polynomial ℝ => Q - Polynomial.C (s / ((N + 1 : ℕ) : ℝ)) *
        Polynomial.derivative (Polynomial.derivative Q))^[m] P) ∧
      ((fun Q : Polynomial ℝ => Q - Polynomial.C (s / ((N + 1 : ℕ) : ℝ)) *
        Polynomial.derivative (Polynomial.derivative Q))^[m] P).natDegree = P.natDegree) := by
  have hhp : ∀ {c : ℝ}, c ≠ 0 → ∀ {P : Polynomial ℝ}, HasSimpleRealRoots P →
      HasSimpleRealRoots (hermitePoulainStep c P) ∧ (hermitePoulainStep c P).natDegree = P.natDegree := fun {c} hc {P} hS => by
    rcases lt_or_gt_of_ne hc with hneg | hpos
    · have hcomp_eq : hermitePoulainStep (-c) (P.comp (-Polynomial.X)) = (hermitePoulainStep c P).comp (-Polynomial.X) := by
        ext k; unfold hermitePoulainStep
        rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_derivative,
          comp_neg_X_coeff, comp_neg_X_coeff, comp_neg_X_coeff, Polynomial.coeff_sub,
          Polynomial.coeff_C_mul, Polynomial.coeff_derivative, pow_succ]; ring
      have hres := hermitePoulainStep_pos_simpleRoots (neg_pos.mpr hneg) (hasSimpleRealRoots_comp_neg_X hS)
      rw [hcomp_eq, comp_neg_X_natDegree, comp_neg_X_natDegree] at hres
      have href := hasSimpleRealRoots_comp_neg_X hres.1
      have hcomp_id : ((hermitePoulainStep c P).comp (-Polynomial.X)).comp (-Polynomial.X) = hermitePoulainStep c P := by
        ext k; rw [comp_neg_X_coeff, comp_neg_X_coeff, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num
      rw [hcomp_id] at href; exact ⟨href, hres.2⟩
    · exact hermitePoulainStep_pos_simpleRoots hpos hS
  refine ⟨fun {c} hc {P} hS => hhp hc hS, fun {s} hs N m {P} hS => ?_⟩
  let c : ℝ := Real.sqrt (s / ((N + 1 : ℕ) : ℝ))
  have hc_sq : c ^ 2 = s / ((N + 1 : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
  have hstep : ∀ Q : Polynomial ℝ,
      Q - Polynomial.C (s / ((N + 1 : ℕ) : ℝ)) * Polynomial.derivative (Polynomial.derivative Q) =
        hermitePoulainStep c (hermitePoulainStep (-c) Q) := fun Q => by
    unfold hermitePoulainStep
    rw [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul,
      zero_add, ← hc_sq, Polynomial.C_neg]
    simp only [Polynomial.C_pow, mul_sub, neg_mul, mul_neg]; ring
  have hpres : ∀ Q : Polynomial ℝ, HasSimpleRealRoots Q →
      HasSimpleRealRoots (Q - Polynomial.C (s / ((N + 1 : ℕ) : ℝ)) *
        Polynomial.derivative (Polynomial.derivative Q)) ∧
      (Q - Polynomial.C (s / ((N + 1 : ℕ) : ℝ)) *
        Polynomial.derivative (Polynomial.derivative Q)).natDegree = Q.natDegree := fun Q hQ => by
    rw [hstep Q]; by_cases hc0 : c = 0
    · unfold hermitePoulainStep; rw [hc0]; simp [hQ]
    · have h1 := hhp (neg_ne_zero.mpr hc0) hQ; have h2 := hhp hc0 h1.1; exact ⟨h2.1, h2.2.trans h1.2⟩
  induction m generalizing P with
  | zero => exact ⟨hS, rfl⟩
  | succ m ih => rw [Function.iterate_succ_apply']; have h1 := ih hS; have h2 := hpres _ h1.1; exact ⟨h2.1, h2.2.trans h1.2⟩

end

#print axioms eulerTheta_coeff
#print axioms eulerShiftPos_preserves_hyperbolic
#print axioms eulerShiftNeg_preserves_hyperbolic
#print axioms eulerQuadStep_preserves_hyperbolic
#print axioms eulerQuadStep_iterate_preserves_hyperbolic
#print axioms gaussianMultiplier_preserves_hyperbolic
#print axioms hasSimpleRealRoots_implies_hyperbolic
#print axioms hermitePoulainStep_and_heatFlowStep_preserve_simpleRealRoots

end ExactFlickerTheorem.RiemannHypothesis.Research.EulerLaguerreDifferentialMultipliers

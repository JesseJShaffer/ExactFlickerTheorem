module

public import RiemannHypothesis.Research.TierAGrowingDiskFactorsPrelims

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.TierAGrowingDiskFactorsAndParityPrelims

open Complex Real Polynomial MeasureTheory Filter Set Topology Metric
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research
open PolarDerivAndSzegoEngine CenteredAbsorberAndHermitePoulainOperators
open AllDegreeLaguerreKernelSplitAndReciprocalJensenBridge MaloSchurInterlacingAndHigherTuranRow0Engine
open FallingWeightDiskEngine UnitDiskRouchePrelims UnitDiskRoucheAndConjugateRootsPrelims
open RolleAndHermitePoulainNonrealPrelims TierARadiusAveragingPrelims EulerLaguerreDifferentialMultipliers
open Q3PersistentPairWitnessPrelims TierAGrowingDiskFactorsPrelims

@[expose] public section

/-!
# Tier-A Parity & Rolle Root-Count Comparison Preliminaries (`GRH59a`)

1. `rootsGt_le_hermitePoulainStep` & `rootsGt_parity_sign` on `(a, ∞)`.
2. `rootsInNegR_eq_rootsGt` & `recipComp_eval_div_eq`:
   exact multiplicity-preserving correspondence between real roots of `fallingJensenPoly G d` in `(-R, 0)`
   and real roots of `(recipJensenPoly (taylorGamma G) d 0).comp (-X)` in `(d / R, ∞)`.
-/

/-- Number of real roots of `Q : ℝ[X]` strictly greater than `a`, counted with multiplicity. -/
noncomputable def rootsGt (Q : ℝ[X]) (a : ℝ) : ℕ :=
  (Q.roots.filter (fun r : ℝ => a < r)).card

/-- Number of real roots of `H : ℝ[X]` in `(-R, 0)`, counted with multiplicity. -/
noncomputable def rootsInNegR (H : ℝ[X]) (R : ℝ) : ℕ :=
  (H.roots.filter (fun x : ℝ => -R < x ∧ x < 0)).card

/-- Exact Rolle monotonicity on `(a, ∞)` for `rootsGt Q a` under `hermitePoulainStep c Q` (`c > 0`). -/
theorem rootsGt_le_hermitePoulainStep {c : ℝ} (hc : 0 < c) {Q : ℝ[X]} (hQ : Q ≠ 0) (a : ℝ) :
    rootsGt Q a ≤ rootsGt (hermitePoulainStep c Q) a := by
  set R_hp : ℝ[X] := hermitePoulainStep c Q
  rcases Nat.eq_zero_or_pos Q.natDegree with hd0 | hd_pos
  · have hQ_c : Q = Polynomial.C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
    have hR_eq : R_hp = Q := by
      dsimp only [R_hp]; unfold hermitePoulainStep; rw [hQ_c, Polynomial.derivative_C, mul_zero, sub_zero]
    rw [hR_eq]
  · have hder_lt : (Polynomial.C c * Q.derivative).natDegree < Q.natDegree :=
      (Polynomial.natDegree_C_mul_le c _).trans_lt
        (lt_of_le_of_lt (Polynomial.natDegree_derivative_le Q) (Nat.sub_lt hd_pos one_pos))
    have hR_deg : R_hp.natDegree = Q.natDegree := by
      dsimp only [R_hp]; unfold hermitePoulainStep
      exact Polynomial.natDegree_sub_eq_left_of_natDegree_lt hder_lt
    have hR0 : R_hp ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hR_deg; linarith
    let S : Finset ℝ := (Q.roots.filter (fun r : ℝ => a < r)).toFinset
    set m : ℕ := S.card
    rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
    · have hS0 : S = ∅ := Finset.card_eq_zero.mp hm0
      have hQ0 : Q.roots.filter (fun r : ℝ => a < r) = 0 := Multiset.toFinset_eq_empty.mp hS0
      unfold rootsGt; rw [hQ0, Multiset.card_zero]; exact Nat.zero_le _
    · let rEmb : Fin m ↪o ℝ := S.orderEmbOfFin rfl
      have hr_mem : ∀ i : Fin m, rEmb i ∈ Q.roots.filter (fun r : ℝ => a < r) := fun i =>
        Multiset.mem_toFinset.mp (Finset.orderEmbOfFin_mem S rfl i)
      have hr_eval : ∀ i : Fin m, Q.eval (rEmb i) = 0 := fun i =>
        (Polynomial.mem_roots hQ).mp (Multiset.mem_filter.mp (hr_mem i)).1
      have hr_gt : ∀ i : Fin m, a < rEmb i := fun i => (Multiset.mem_filter.mp (hr_mem i)).2
      have hderiv_f : ∀ x : ℝ, HasDerivAt (fun t : ℝ => Real.exp (-t / c) * Q.eval t)
          ((-1 / c) * Real.exp (-x / c) * R_hp.eval x) x := fun x => by
        have h1 : HasDerivAt (fun t : ℝ => Real.exp (-t / c)) ((-1 / c) * Real.exp (-x / c)) x := by
          refine ((hasDerivAt_id x).neg.div_const c).exp.congr_deriv ?_; simp; ring
        refine (h1.mul (Q.hasDerivAt x)).congr_deriv ?_
        have hRr : R_hp.eval x = Q.eval x - c * Q.derivative.eval x := by
          dsimp only [R_hp]; unfold hermitePoulainStep; simp
        rw [hRr]; field_simp [hc.ne']; ring
      have hgap : ∀ i : ℕ, (hi : i + 1 < m) →
          ∃ ξ ∈ Ioo (rEmb ⟨i, Nat.lt_of_succ_lt hi⟩) (rEmb ⟨i + 1, hi⟩), R_hp.eval ξ = 0 := fun i hi => by
        obtain ⟨ξ, hξ_mem, hξ_d⟩ := exists_hasDerivAt_eq_zero
          (rEmb.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i)))
          (continuous_iff_continuousAt.mpr (fun x => (hderiv_f x).continuousAt) |>.continuousOn)
          (by simp [hr_eval]) (fun x _ => hderiv_f x)
        exact ⟨ξ, hξ_mem, (mul_eq_zero.mp hξ_d).resolve_left
          (mul_ne_zero (div_ne_zero (by norm_num) hc.ne') (Real.exp_pos _).ne')⟩
      let rlast : ℝ := rEmb ⟨m - 1, Nat.sub_lt hm_pos one_pos⟩
      have hex_top : ∃ ξ : ℝ, rlast < ξ ∧ R_hp.eval ξ = 0 := by
        let Q₁ : ℝ[X] := Q.comp (Polynomial.C c * Polynomial.X)
        have hlim : Tendsto (fun x : ℝ => Real.exp (-x / c) * Q.eval x) atTop (𝓝 0) := by
          have heq : (fun x : ℝ => Real.exp (-x / c) * Q.eval x) =
              (fun x : ℝ => Q₁.eval (x / c) / Real.exp (x / c)) := by
            ext x; dsimp only [Q₁]
            rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
              show -x / c = -(x / c) by ring, Real.exp_neg, mul_div_cancel₀ x hc.ne', inv_mul_eq_div]
          rw [heq]
          exact (Polynomial.tendsto_div_exp_atTop Q₁).comp (tendsto_id.atTop_div_const hc)
        obtain ⟨ξ, hξ_gt, hξ_d⟩ := rolle_at_top (a := rlast)
          (continuous_iff_continuousAt.mpr (fun x => (hderiv_f x).continuousAt) |>.continuousOn)
          (fun x _ => hderiv_f x) (by simp [rlast, hr_eval]) hlim
        exact ⟨ξ, hξ_gt, (mul_eq_zero.mp hξ_d).resolve_left
          (mul_ne_zero (div_ne_zero (by norm_num) hc.ne') (Real.exp_pos _).ne')⟩
      let ξ : ℕ → ℝ := fun i =>
        if hi : i + 1 < m then (hgap i hi).choose else hex_top.choose
      have hξ_spec : ∀ i : ℕ, (hi : i < m) →
          (if hi1 : i + 1 < m then
            rEmb ⟨i, hi⟩ < ξ i ∧ ξ i < rEmb ⟨i + 1, hi1⟩ ∧ R_hp.eval (ξ i) = 0
          else
            rlast < ξ i ∧ R_hp.eval (ξ i) = 0) := fun i hi => by
        dsimp only [ξ]
        split_ifs with hi1
        · have h := (hgap i hi1).choose_spec; exact ⟨h.1.1, h.1.2, h.2⟩
        · exact hex_top.choose_spec
      have hξ_gt_a : ∀ i ∈ Finset.range m, a < ξ i := fun i hi => by
        have hsp := hξ_spec i (Finset.mem_range.mp hi)
        split_ifs at hsp with hi1
        · exact lt_trans (hr_gt _) hsp.1
        · exact lt_trans (hr_gt _) hsp.1
      have hξ_eval : ∀ i ∈ Finset.range m, R_hp.eval (ξ i) = 0 := fun i hi => by
        have hsp := hξ_spec i (Finset.mem_range.mp hi)
        split_ifs at hsp with hi1
        · exact hsp.2.2
        · exact hsp.2
      let Xset : Finset ℝ := (Finset.range m).image ξ
      have hX_disj : Disjoint S Xset := Finset.disjoint_left.mpr fun s hs hX => by
        have hmem : s ∈ Set.range (S.orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]; exact hs
        obtain ⟨j, rfl⟩ := hmem
        obtain ⟨i, hi_rng, hi_eq⟩ := Finset.mem_image.mp hX
        have hsp := hξ_spec i (Finset.mem_range.mp hi_rng); rw [hi_eq] at hsp
        split_ifs at hsp with hi1
        · by_cases hji : (j : ℕ) ≤ i
          · exact absurd (rEmb.monotone (Fin.mk_le_mk.mpr hji)) (not_le_of_gt hsp.1)
          · exact absurd (rEmb.monotone (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt (not_le.mp hji))))
              (not_le_of_gt hsp.2.1)
        · exact absurd (rEmb.monotone (Fin.mk_le_mk.mpr (Nat.le_pred_of_lt j.2))) (not_le_of_gt hsp.1)
      have hξ_inj : Set.InjOn ξ (Finset.range m) := fun i₁ hi₁ i₂ hi₂ heq => by
        have h1 : i₁ < m := Finset.mem_range.mp hi₁
        have h2 : i₂ < m := Finset.mem_range.mp hi₂
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hsp1 := hξ_spec i₁ h1
          have hi1 : i₁ + 1 < m := by lia
          simp only [hi1, ↓reduceDIte] at hsp1
          have hsp2 := hξ_spec i₂ h2
          by_cases hi2 : i₂ + 1 < m
          · simp only [hi2, ↓reduceDIte] at hsp2
            have hle := rEmb.monotone
              (show (⟨i₁ + 1, by lia⟩ : Fin m) ≤ ⟨i₂, by lia⟩ from
                Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hlt))
            linarith [hsp1.2.1, hsp2.1]
          · simp only [hi2, ↓reduceDIte] at hsp2
            have hle := rEmb.monotone
              (show (⟨i₁ + 1, by lia⟩ : Fin m) ≤ ⟨m - 1, by lia⟩ from
                Fin.mk_le_mk.mpr (by lia))
            linarith [hsp1.2.1, hsp2.1]
        · have hsp2 := hξ_spec i₂ h2
          have hi2 : i₂ + 1 < m := by lia
          simp only [hi2, ↓reduceDIte] at hsp2
          have hsp1 := hξ_spec i₁ h1
          by_cases hi1 : i₁ + 1 < m
          · simp only [hi1, ↓reduceDIte] at hsp1
            have hle := rEmb.monotone
              (show (⟨i₂ + 1, by lia⟩ : Fin m) ≤ ⟨i₁, by lia⟩ from
                Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hgt))
            linarith [hsp2.2.1, hsp1.1]
          · simp only [hi1, ↓reduceDIte] at hsp1
            have hle := rEmb.monotone
              (show (⟨i₂ + 1, by lia⟩ : Fin m) ≤ ⟨m - 1, by lia⟩ from
                Fin.mk_le_mk.mpr (by lia))
            linarith [hsp2.2.1, hsp1.1]
      have hX_card : Xset.card = m := by
        dsimp only [Xset]; rw [Finset.card_image_of_injOn hξ_inj, Finset.card_range]
      have hmult : ∀ r : ℝ, Q.roots.count r - 1 ≤ R_hp.roots.count r := fun r => by
        rw [Polynomial.count_roots, Polynomial.count_roots]
        rcases Nat.eq_zero_or_pos (Q.rootMultiplicity r) with h0 | hpos
        · rw [h0]; simp
        · refine (Polynomial.le_rootMultiplicity_iff hR0).mpr ?_
          have hdvd := Polynomial.pow_rootMultiplicity_dvd Q r
          have hdvd' := Polynomial.pow_sub_one_dvd_derivative_of_pow_dvd hdvd
          have hdvd0 := dvd_trans (pow_dvd_pow _ (Nat.sub_le _ 1)) hdvd
          unfold R_hp hermitePoulainStep
          exact dvd_sub hdvd0 (dvd_mul_of_dvd_right hdvd' _)
      have hS_sum : ∑ r ∈ S, Q.roots.count r = rootsGt Q a := by
        unfold rootsGt
        rw [← Multiset.toFinset_sum_count_eq (Q.roots.filter (fun r : ℝ => a < r))]
        refine Finset.sum_congr rfl fun r hr => ?_
        exact (Multiset.count_filter_of_pos (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hr)).2).symm
      have hS_lower : rootsGt Q a - m ≤ ∑ r ∈ S, R_hp.roots.count r := by
        have h1 : rootsGt Q a ≤ (∑ r ∈ S, (Q.roots.count r - 1)) + m := by
          rw [← hS_sum]
          calc ∑ r ∈ S, Q.roots.count r ≤ ∑ r ∈ S, ((Q.roots.count r - 1) + 1) :=
                Finset.sum_le_sum fun r _ => Nat.le_add_of_sub_le le_rfl
            _ = (∑ r ∈ S, (Q.roots.count r - 1)) + m := by
                rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
        exact (Nat.sub_le_iff_le_add.mpr h1).trans (Finset.sum_le_sum fun r _ => hmult r)
      have hX_lower : m ≤ ∑ x ∈ Xset, R_hp.roots.count x := by
        have h := Finset.sum_le_sum (f := fun _ => (1 : ℕ)) (g := fun x => R_hp.roots.count x) fun x hx => by
          obtain ⟨i, hi_rng, rfl⟩ := Finset.mem_image.mp hx
          exact Nat.succ_le_of_lt (Multiset.count_pos.mpr ((Polynomial.mem_roots hR0).mpr (hξ_eval i hi_rng)))
        rwa [Finset.sum_const, smul_eq_mul, mul_one, hX_card] at h
      have hS_gt_a : ∀ r ∈ S, a < r := fun r hr => (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hr)).2
      have hX_gt_a : ∀ x ∈ Xset, a < x := fun x hx => by
        obtain ⟨i, hi_rng, rfl⟩ := Finset.mem_image.mp hx
        exact hξ_gt_a i hi_rng
      let M : Multiset ℝ := R_hp.roots.filter (fun r : ℝ => a < r)
      have hS_M : ∑ r ∈ S, R_hp.roots.count r = ∑ r ∈ S, M.count r :=
        Finset.sum_congr rfl fun r hr => (Multiset.count_filter_of_pos (hS_gt_a r hr)).symm
      have hX_M : ∑ x ∈ Xset, R_hp.roots.count x = ∑ x ∈ Xset, M.count x :=
        Finset.sum_congr rfl fun x hx => (Multiset.count_filter_of_pos (hX_gt_a x hx)).symm
      have hsum_union : (∑ r ∈ S, M.count r) + (∑ x ∈ Xset, M.count x) ≤ M.card := by
        rw [← Finset.sum_union hX_disj]
        have hdrop : ∑ x ∈ S ∪ Xset, M.count x = ∑ x ∈ (S ∪ Xset) ∩ M.toFinset, M.count x := by
          symm
          refine Finset.sum_subset_zero_on_sdiff Finset.inter_subset_left (fun x hx => ?_) (fun _ _ => rfl)
          rw [Finset.mem_sdiff, Finset.mem_inter, not_and] at hx
          exact Multiset.count_eq_zero.mpr fun hm => hx.2 hx.1 (Multiset.mem_toFinset.mpr hm)
        rw [hdrop, ← Multiset.toFinset_sum_count_eq M]
        exact Finset.sum_le_sum_of_subset Finset.inter_subset_right
      have hm_le : m ≤ rootsGt Q a := by
        have h1 : m = ∑ _r ∈ S, 1 := by simp [m]
        rw [h1, ← hS_sum]
        exact Finset.sum_le_sum fun r hr => Nat.succ_le_of_lt
          (Multiset.count_pos.mpr (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hr)).1)
      rw [hS_M] at hS_lower
      rw [hX_M] at hX_lower
      have hgoal : rootsGt Q a ≤ M.card := by
        linarith [Nat.sub_add_cancel hm_le]
      exact hgoal

/-- Parity-sign law for real polynomials on `(a, ∞)`: `0 < (-1)^(rootsGt Q a) * Q.leadingCoeff * Q.eval a`. -/
theorem rootsGt_parity_sign {Q : ℝ[X]} (hQ : Q ≠ 0) {a : ℝ} (ha : Q.eval a ≠ 0) :
    0 < (-1 : ℝ) ^ rootsGt Q a * Q.leadingCoeff * Q.eval a := by
  suffices h : ∀ (n : ℕ) (P : ℝ[X]), P.natDegree ≤ n → P ≠ 0 → P.eval a ≠ 0 →
      0 < (-1 : ℝ) ^ rootsGt P a * P.leadingCoeff * P.eval a from
    h Q.natDegree Q le_rfl hQ ha
  intro n
  induction n with
  | zero =>
    intro P hdeg hP hPa
    have hPc : P = Polynomial.C (P.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)
    have hc0 : P.coeff 0 ≠ 0 := fun h0 => hP (by rw [hPc, h0, Polynomial.C_0])
    have hr0 : P.roots = 0 := by rw [hPc, Polynomial.roots_C]
    unfold rootsGt
    rw [hr0, Multiset.filter_zero, Multiset.card_zero, pow_zero, one_mul, hPc,
      Polynomial.leadingCoeff_C, Polynomial.eval_C]
    exact mul_self_pos.mpr hc0
  | succ n ih =>
    intro P hdeg hP hPa
    by_cases hroots : P.roots = 0
    · unfold rootsGt
      rw [hroots, Multiset.filter_zero, Multiset.card_zero, pow_zero, one_mul]
      rcases Nat.eq_zero_or_pos P.natDegree with hd0 | hd_pos
      · have hPc : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
        have hc0 : P.coeff 0 ≠ 0 := fun h0 => hP (by rw [hPc, h0, Polynomial.C_0])
        rw [hPc, Polynomial.leadingCoeff_C, Polynomial.eval_C]
        exact mul_self_pos.mpr hc0
      · set m : ℕ := P.natDegree
        set L : ℝ := P.leadingCoeff
        have hL2 : 0 < L ^ 2 := sq_pos_of_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hP)
        set B : ℝ := ∑ k ∈ Finset.range m, |L * P.coeff k|
        let Xb : ℝ := max (max (|a| + 1) 1) (B / L ^ 2 + 1)
        have hXb_gt_a : a < Xb := lt_of_lt_of_le (lt_of_le_of_lt (le_abs_self a) (lt_add_one _))
          (le_trans (le_max_left _ _) (le_max_left _ _))
        have hXb_ge1 : 1 ≤ Xb := le_trans (le_max_right _ _) (le_max_left _ _)
        have hXb_gtB : B / L ^ 2 < Xb := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
        have hLP_pos : 0 < L * P.eval Xb := by
          have hexp : L * P.eval Xb = L ^ 2 * Xb ^ m + ∑ k ∈ Finset.range m, (L * P.coeff k) * Xb ^ k := by
            rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, mul_add, Finset.mul_sum]
            rw [show P.coeff m = L from Polynomial.coeff_natDegree, add_comm]
            congr 1
            · ring
            · refine Finset.sum_congr rfl fun k _ => by ring
          have hrem : |∑ k ∈ Finset.range m, (L * P.coeff k) * Xb ^ k| ≤ B * Xb ^ (m - 1) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            rw [Finset.sum_mul]
            refine Finset.sum_le_sum fun k hk => ?_
            rw [abs_mul, abs_pow, abs_of_nonneg (by positivity : 0 ≤ Xb)]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ hXb_ge1 (Nat.le_pred_of_lt (Finset.mem_range.mp hk))) (abs_nonneg _)
          have hlead : B * Xb ^ (m - 1) < L ^ 2 * Xb ^ m := by
            have hpow : Xb ^ m = Xb * Xb ^ (m - 1) := by
              conv_lhs => rw [← Nat.sub_add_cancel hd_pos, pow_succ']
            rw [hpow, ← mul_assoc]
            exact mul_lt_mul_of_pos_right (by linarith [(div_lt_iff₀ hL2).mp hXb_gtB]) (pow_pos (by positivity) _)
          have hneg_lt := (abs_lt.mp (lt_of_le_of_lt hrem hlead)).1
          linarith [hexp]
        by_contra! hle
        obtain ⟨y, _, hy_eq⟩ := intermediate_value_Icc hXb_gt_a.le
          (continuous_const.mul P.continuous).continuousOn ⟨hle, hLP_pos.le⟩
        have hPy : P.eval y = 0 := (mul_eq_zero.mp hy_eq).resolve_left
          (Polynomial.leadingCoeff_ne_zero.mpr hP)
        have hy_mem_r : y ∈ P.roots := (Polynomial.mem_roots hP).mpr hPy
        rw [hroots] at hy_mem_r
        simp at hy_mem_r
    · obtain ⟨r, hr⟩ := Multiset.exists_mem_of_ne_zero hroots
      have hr_eval : P.eval r = 0 := (Polynomial.mem_roots hP).mp hr
      obtain ⟨P₁, hP_eq⟩ := Polynomial.dvd_iff_isRoot.mpr hr_eval
      have hP1 : P₁ ≠ 0 := fun h0 => hP (by rw [hP_eq, h0, mul_zero])
      have hX_monic : (Polynomial.X - Polynomial.C r).Monic := Polynomial.monic_X_sub_C r
      have hdeg1 : P₁.natDegree ≤ n := by
        have h := hX_monic.natDegree_mul' hP1
        rw [← hP_eq, Polynomial.natDegree_X_sub_C] at h; lia
      have hP1a : P₁.eval a ≠ 0 := fun h0 => hPa (by rw [hP_eq, Polynomial.eval_mul, h0, mul_zero])
      have hih := ih P₁ hdeg1 hP1 hP1a
      have hroots_eq : P.roots = r ::ₘ P₁.roots := by
        rw [hP_eq, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero r) hP1),
          Polynomial.roots_X_sub_C, Multiset.singleton_add]
      have hlc_eq : P.leadingCoeff = P₁.leadingCoeff := by
        rw [hP_eq, Polynomial.leadingCoeff_mul, hX_monic.leadingCoeff, one_mul]
      have har_ne : a - r ≠ 0 := sub_ne_zero.mpr fun heq => hPa (by rw [heq]; exact hr_eval)
      have hev_eq : P.eval a = (a - r) * P₁.eval a := by
        rw [hP_eq, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      unfold rootsGt at hih ⊢
      rw [hroots_eq, Multiset.filter_cons]
      split_ifs with har
      · rw [Multiset.card_add, Multiset.card_singleton, add_comm 1 _, pow_succ, hlc_eq, hev_eq]
        have heq : (-1 : ℝ) ^ (P₁.roots.filter (fun r_1 => a < r_1)).card * (-1) * P₁.leadingCoeff *
            ((a - r) * P₁.eval a) =
            (r - a) * ((-1 : ℝ) ^ (P₁.roots.filter (fun r_1 => a < r_1)).card * P₁.leadingCoeff * P₁.eval a) := by
          ring
        rw [heq]; exact mul_pos (sub_pos.mpr har) hih
      · rw [zero_add, hlc_eq, hev_eq]
        have har_pos : 0 < a - r := lt_of_le_of_ne (sub_nonneg.mpr (not_lt.mp har)) har_ne.symm
        have heq : (-1 : ℝ) ^ (P₁.roots.filter (fun r_1 => a < r_1)).card * P₁.leadingCoeff *
            ((a - r) * P₁.eval a) =
            (a - r) * ((-1 : ℝ) ^ (P₁.roots.filter (fun r_1 => a < r_1)).card * P₁.leadingCoeff * P₁.eval a) := by
          ring
        rw [heq]; exact mul_pos har_pos hih

private lemma dvd_pow_comp_linear_mul {P : ℝ[X]} {c : ℝ} (hc : c ≠ 0) (r : ℝ) (k : ℕ) :
    (Polynomial.X - Polynomial.C r) ^ k ∣ P ↔
      (Polynomial.X - Polynomial.C (r / c)) ^ k ∣ P.comp (Polynomial.C c * Polynomial.X) := by
  have h1 : (Polynomial.X - Polynomial.C r).comp (Polynomial.C c * Polynomial.X) =
      Polynomial.C c * (Polynomial.X - Polynomial.C (r / c)) := by
    rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, mul_sub, ← Polynomial.C_mul,
      mul_div_cancel₀ _ hc]
  have h2 : (Polynomial.X - Polynomial.C (r / c)).comp (Polynomial.C c⁻¹ * Polynomial.X) =
      Polynomial.C c⁻¹ * (Polynomial.X - Polynomial.C r) := by
    rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, mul_sub, ← Polynomial.C_mul,
      div_eq_inv_mul]
  constructor
  · rintro ⟨W, hW⟩
    refine ⟨Polynomial.C (c ^ k) * W.comp (Polynomial.C c * Polynomial.X), ?_⟩
    have hcomp := congrArg (fun T : ℝ[X] => T.comp (Polynomial.C c * Polynomial.X)) hW
    rw [Polynomial.mul_comp, Polynomial.pow_comp, h1, mul_pow, ← Polynomial.C_pow] at hcomp
    rw [hcomp]; ring
  · rintro ⟨W, hW⟩
    refine ⟨Polynomial.C (c⁻¹ ^ k) * W.comp (Polynomial.C c⁻¹ * Polynomial.X), ?_⟩
    have hcomp := congrArg (fun T : ℝ[X] => T.comp (Polynomial.C c⁻¹ * Polynomial.X)) hW
    have hleft : (P.comp (Polynomial.C c * Polynomial.X)).comp (Polynomial.C c⁻¹ * Polynomial.X) = P := by
      rw [Polynomial.comp_assoc, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
        ← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hc, Polynomial.C_1, one_mul, Polynomial.comp_X]
    rw [hleft, Polynomial.mul_comp, Polynomial.pow_comp, h2, mul_pow, ← Polynomial.C_pow] at hcomp
    rw [hcomp]; ring

private lemma reverse_reverse_of_coeff_zero_ne_zero {P : ℝ[X]} (hc0 : P.coeff 0 ≠ 0) :
    P.reverse.reverse = P := by
  have hdeg : P.reverse.natDegree = P.natDegree := by
    refine le_antisymm (Polynomial.reverse_natDegree_le P) (Polynomial.le_natDegree_of_ne_zero ?_)
    rw [Polynomial.coeff_reverse, Polynomial.revAt_le (le_refl _), Nat.sub_self]
    exact hc0
  ext k
  rw [Polynomial.coeff_reverse, hdeg]
  by_cases hk : k ≤ P.natDegree
  · rw [Polynomial.revAt_le hk, Polynomial.coeff_reverse, Polynomial.revAt_le (Nat.sub_le _ _),
      Nat.sub_sub_self hk]
  · have hgt : P.natDegree < k := lt_of_not_ge hk
    rw [Polynomial.revAt_eq_self_of_lt hgt,
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (Polynomial.reverse_natDegree_le P) hgt),
      Polynomial.coeff_eq_zero_of_natDegree_lt hgt]

private lemma dvd_pow_reverse_iff {P : ℝ[X]} (hP0 : P ≠ 0) (hPc0 : P.coeff 0 ≠ 0)
    {r : ℝ} (hr : r ≠ 0) (k : ℕ) :
    (Polynomial.X - Polynomial.C r) ^ k ∣ P ↔
      (Polynomial.X - Polynomial.C r⁻¹) ^ k ∣ P.reverse := by
  suffices hfwd : ∀ (T : ℝ[X]) (u : ℝ), T ≠ 0 → u ≠ 0 →
      (Polynomial.X - Polynomial.C u) ^ k ∣ T →
      (Polynomial.X - Polynomial.C u⁻¹) ^ k ∣ T.reverse by
    constructor
    · exact hfwd P r hP0 hr
    · intro h
      have hrev_rev : P.reverse.reverse = P := reverse_reverse_of_coeff_zero_ne_zero hPc0
      have Prev0 : P.reverse ≠ 0 := Polynomial.reverse_eq_zero.not.mpr hP0
      simpa [inv_inv, hrev_rev] using hfwd P.reverse r⁻¹ Prev0 (inv_ne_zero hr) h
  intro T u hT0 hu ⟨W, hW⟩
  have hrev := congrArg Polynomial.reverse hW
  rw [Polynomial.reverse_mul_of_domain] at hrev
  have hrev_pow : ((Polynomial.X - Polynomial.C u) ^ k).reverse =
      Polynomial.C ((-u) ^ k) * (Polynomial.X - Polynomial.C u⁻¹) ^ k := by
    clear hW hrev
    have hrev1 : (1 : ℝ[X]).reverse = 1 := by
      rw [← Polynomial.C_1, Polynomial.reverse_C, Polynomial.C_1]
    have hrevX : (Polynomial.X : ℝ[X]).reverse = 1 := by
      have h1 := Polynomial.reverse_X_mul (1 : ℝ[X])
      rwa [mul_one, hrev1] at h1
    induction k with
    | zero => simpa using hrev1
    | succ m ih =>
      rw [pow_succ, Polynomial.reverse_mul_of_domain, ih]
      have hlin : (Polynomial.X - Polynomial.C u).reverse = Polynomial.C (-u) * (Polynomial.X - Polynomial.C u⁻¹) := by
        have hsub : Polynomial.X - Polynomial.C u = Polynomial.X + Polynomial.C (-u) := by
          rw [sub_eq_add_neg, ← map_neg Polynomial.C u]
        rw [hsub, Polynomial.reverse_add_C, Polynomial.natDegree_X, pow_one, hrevX,
          mul_sub, ← Polynomial.C_mul, neg_mul, mul_inv_cancel₀ hu,
          show Polynomial.C (-1 : ℝ) = -1 from by simp,
          show Polynomial.C (-u) = -Polynomial.C u from map_neg Polynomial.C u]; ring
      rw [hlin, pow_succ, pow_succ, Polynomial.C_mul]; ring
  rw [hrev_pow] at hrev
  exact ⟨Polynomial.C ((-u) ^ k) * W.reverse, by rw [hrev]; ring⟩

/-- Multiplicity-preserving bijection between real roots of `fallingJensenPoly G d` in `(-R, 0)`
    and real roots of `(recipJensenPoly (taylorGamma G) d 0).comp (-X)` in `(d / R, ∞)`. -/
theorem rootsInNegR_eq_rootsGt {G : ℝ[X]} (hG0 : G.coeff 0 ≠ 0) {d : ℕ} (hd : 1 ≤ d)
    {R : ℝ} (hR : 0 < R) :
    rootsInNegR (fallingJensenPoly G d) R =
      rootsGt ((recipJensenPoly (taylorGamma G) d 0).comp (-Polynomial.X)) ((d : ℝ) / R) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  set H : ℝ[X] := fallingJensenPoly G d
  set J : ℝ[X] := jensenPoly (taylorGamma G) d 0
  set P : ℝ[X] := recipJensenPoly (taylorGamma G) d 0
  set Q : ℝ[X] := P.comp (-Polynomial.X)
  have hGc_ne : taylorGamma G 0 ≠ 0 := by simpa [taylorGamma] using hG0
  have hP0 : P ≠ 0 := (recipJensenPoly_ne_zero_and_natDegree (γ := taylorGamma G) (d := d) (n := 0) hGc_ne).1
  have hJ0 : J ≠ 0 := fun h0 => by
    have := congrArg (fun T : ℝ[X] => T.coeff 0) h0
    simp [J, jensenPoly_coeff, taylorGamma] at this
    exact hG0 this
  have hH0 : H ≠ 0 := fallingJensenPoly_ne_zero hG0 hd
  have hQ0 : Q ≠ 0 := fun h0 => hP0 (by
    have h1 := congrArg (fun T : ℝ[X] => T.comp (-Polynomial.X)) h0
    simpa [Q, Polynomial.comp_assoc] using h1)
  have hJH : J = H.comp (Polynomial.C (d : ℝ) * Polynomial.X) := by
    dsimp only [H, fallingJensenPoly]
    rw [Polynomial.comp_assoc, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
      ← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hd_pos.ne', Polynomial.C_1, one_mul,
      Polynomial.comp_X]
  have hcount : ∀ x : ℝ, x ≠ 0 → H.roots.count x = Q.roots.count (-(d : ℝ) / x) := fun x hx => by
    have h1 : H.roots.count x = J.roots.count (x / (d : ℝ)) := by
      rw [Polynomial.count_roots, Polynomial.count_roots]
      refine le_antisymm ?_ ?_
      · have hd := (dvd_pow_comp_linear_mul hd_pos.ne' x (H.rootMultiplicity x)).mp
          (Polynomial.pow_rootMultiplicity_dvd H x)
        rw [← hJH] at hd
        exact (Polynomial.le_rootMultiplicity_iff hJ0).mpr hd
      · have hd := Polynomial.pow_rootMultiplicity_dvd J (x / d)
        nth_rw 2 [hJH] at hd
        exact (Polynomial.le_rootMultiplicity_iff hH0).mpr
          ((dvd_pow_comp_linear_mul hd_pos.ne' x _).mpr hd)
    have hxd : x / (d : ℝ) ≠ 0 := div_ne_zero hx hd_pos.ne'
    have hxd_inv : (x / (d : ℝ))⁻¹ ≠ 0 := inv_ne_zero hxd
    have h2 : J.roots.count (x / (d : ℝ)) = P.roots.count ((d : ℝ) / x) := by
      let m := P.rootMultiplicity 0
      obtain ⟨P₁, hP_eq⟩ := Polynomial.pow_rootMultiplicity_dvd P 0
      have hP1 : P₁ ≠ 0 := fun h0 => hP0 (by rw [hP_eq, h0, mul_zero])
      have hP1_c0 : P₁.coeff 0 ≠ 0 := fun hc0 => by
        have hX : (Polynomial.X : ℝ[X]) ∣ P₁ := Polynomial.X_dvd_iff.mpr hc0
        have hdvd : Polynomial.X ^ (m + 1) ∣ P := by
          rw [hP_eq, show (Polynomial.X - Polynomial.C (0 : ℝ)) ^ m = Polynomial.X ^ m by simp, pow_succ]
          exact mul_dvd_mul_left _ hX
        have hle : m + 1 ≤ P.rootMultiplicity 0 :=
          (Polynomial.le_rootMultiplicity_iff hP0).mpr (by simpa only [map_zero, sub_zero] using hdvd)
        exact Nat.not_succ_le_self m hle
      have hXm : (Polynomial.X - Polynomial.C (0 : ℝ)) ^ m = Polynomial.X ^ m := by simp
      rw [hXm] at hP_eq
      have hrev_Xm : (Polynomial.X ^ m : ℝ[X]).reverse = 1 := by
        have hrev1 : (1 : ℝ[X]).reverse = 1 := by
          rw [← Polynomial.C_1, Polynomial.reverse_C, Polynomial.C_1]
        have hrevX : (Polynomial.X : ℝ[X]).reverse = 1 := by
          have h1 := Polynomial.reverse_X_mul (1 : ℝ[X])
          rwa [mul_one, hrev1] at h1
        induction m with
        | zero => simpa using hrev1
        | succ n ihn =>
          rw [pow_succ, Polynomial.reverse_mul_of_domain, ihn, hrevX, one_mul]
      have hP1_rev : P₁.reverse = J := by
        dsimp only [J]
        rw [← recipJensenPoly_reverse_eq_jensenPoly hGc_ne]
        change P₁.reverse = P.reverse
        rw [hP_eq, Polynomial.reverse_mul_of_domain, hrev_Xm, one_mul]
      have hP_count : P.roots.count ((d : ℝ) / x) = P₁.roots.count ((d : ℝ) / x) := by
        have hdx_ne : (d : ℝ) / x ≠ 0 := div_ne_zero hd_pos.ne' hx
        rw [hP_eq, Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) hP1),
          Multiset.count_add, Polynomial.roots_pow, Polynomial.roots_X, Multiset.count_nsmul,
          Multiset.count_singleton]
        split_ifs with h0
        · simp [h0] at hdx_ne
        · simp
      rw [hP_count, ← hP1_rev]
      symm
      rw [Polynomial.count_roots, Polynomial.count_roots,
        show (d : ℝ) / x = (x / (d : ℝ))⁻¹ by rw [inv_div]]
      refine le_antisymm ?_ ?_
      · have hd2 := (dvd_pow_reverse_iff hP1 hP1_c0 hxd_inv
            (P₁.rootMultiplicity (x / d)⁻¹)).mp
          (Polynomial.pow_rootMultiplicity_dvd P₁ (x / d)⁻¹)
        rw [inv_inv] at hd2
        exact (Polynomial.le_rootMultiplicity_iff (Polynomial.reverse_eq_zero.not.mpr hP1)).mpr hd2
      · have hd1 : (Polynomial.X - Polynomial.C ((x / d)⁻¹)⁻¹) ^
            (P₁.reverse.rootMultiplicity (x / d)) ∣ P₁.reverse := by
          rw [inv_inv]
          exact Polynomial.pow_rootMultiplicity_dvd P₁.reverse (x / d)
        exact (Polynomial.le_rootMultiplicity_iff hP1).mpr
          ((dvd_pow_reverse_iff hP1 hP1_c0 hxd_inv _).mpr hd1)
    have h3 : P.roots.count ((d : ℝ) / x) = Q.roots.count (-(d : ℝ) / x) := by
      have hdvd_eq : ∀ u k, (Polynomial.X - Polynomial.C u) ^ k ∣ P ↔
          (Polynomial.X - Polynomial.C (-u)) ^ k ∣ Q := fun u k => by
        have h := dvd_pow_comp_linear_mul (P := P) (c := (-1 : ℝ)) (by norm_num) u k
        simpa [Q, Polynomial.C_neg, Polynomial.C_1, div_neg, div_one, neg_mul, one_mul] using h
      rw [Polynomial.count_roots, Polynomial.count_roots]
      refine le_antisymm ?_ ?_
      · have hd := (hdvd_eq ((d : ℝ) / x) _).mp (Polynomial.pow_rootMultiplicity_dvd P (d / x))
        rw [← neg_div] at hd
        exact (Polynomial.le_rootMultiplicity_iff hQ0).mpr hd
      · have hQ_dvd : (Polynomial.X - Polynomial.C (-((d : ℝ) / x))) ^
            Q.rootMultiplicity (-(d : ℝ) / x) ∣ Q := by
          rw [← neg_div]
          exact Polynomial.pow_rootMultiplicity_dvd Q (-(d : ℝ) / x)
        have hd := (hdvd_eq ((d : ℝ) / x) _).mpr hQ_dvd
        exact (Polynomial.le_rootMultiplicity_iff hP0).mpr hd
    rw [h1, h2, h3]
  let M₁ : Multiset ℝ := H.roots.filter (fun x : ℝ => -R < x ∧ x < 0)
  let M₂ : Multiset ℝ := Q.roots.filter (fun t : ℝ => (d : ℝ) / R < t)
  change M₁.card = M₂.card
  rw [← Multiset.toFinset_sum_count_eq M₁, ← Multiset.toFinset_sum_count_eq M₂]
  refine Finset.sum_bij (fun x _ => -(d : ℝ) / x) ?_ ?_ ?_ ?_
  · intro x hx
    rw [Multiset.mem_toFinset, Multiset.mem_filter] at hx ⊢
    have hneg_pos : 0 < -x := neg_pos.mpr hx.2.2
    have hneg_lt : -x < R := by linarith [hx.2.1]
    have hgt : (d : ℝ) / R < -(d : ℝ) / x := by
      rw [neg_div, ← div_neg]
      exact div_lt_div_of_pos_left hd_pos hneg_pos hneg_lt
    refine ⟨Multiset.count_pos.mp ?_, hgt⟩
    rw [← hcount x hx.2.2.ne]
    exact Multiset.count_pos.mpr hx.1
  · intro x₁ hx₁ x₂ hx₂ heq
    rw [Multiset.mem_toFinset, Multiset.mem_filter] at hx₁ hx₂
    have h1 : x₁ ≠ 0 := hx₁.2.2.ne
    have h2 : x₂ ≠ 0 := hx₂.2.2.ne
    field_simp [h1, h2] at heq
    exact (neg_inj.mp heq).symm
  · intro t ht
    rw [Multiset.mem_toFinset, Multiset.mem_filter] at ht
    have ht_pos : 0 < t := lt_trans (div_pos hd_pos hR) ht.2
    refine ⟨-(d : ℝ) / t, ?_, ?_⟩
    · rw [Multiset.mem_toFinset, Multiset.mem_filter]
      have hx_neg : -(d : ℝ) / t < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hd_pos) ht_pos
      have hx_gt : -R < -(d : ℝ) / t := by
        rw [neg_div, neg_lt_neg_iff]
        have h1 : (d : ℝ) / t < (d : ℝ) / ((d : ℝ) / R) :=
          div_lt_div_of_pos_left hd_pos (div_pos hd_pos hR) ht.2
        simpa [div_div_eq_mul_div, hd_pos.ne'] using h1
      refine ⟨Multiset.count_pos.mp ?_, hx_gt, hx_neg⟩
      rw [hcount (-(d : ℝ) / t) hx_neg.ne]
      have hback : -(d : ℝ) / (-(d : ℝ) / t) = t := by field_simp [hd_pos.ne', ht_pos.ne']
      rw [hback]
      exact Multiset.count_pos.mpr ht.1
    · field_simp [hd_pos.ne', ht_pos.ne']
  · intro x hx
    rw [Multiset.mem_toFinset, Multiset.mem_filter] at hx
    have hneg_pos : 0 < -x := neg_pos.mpr hx.2.2
    have hneg_lt : -x < R := by linarith [hx.2.1]
    have hgt : (d : ℝ) / R < -(d : ℝ) / x := by
      rw [neg_div, ← div_neg]
      exact div_lt_div_of_pos_left hd_pos hneg_pos hneg_lt
    dsimp only [M₁, M₂]
    have hc1 := Multiset.count_filter_of_pos (s := H.roots) (p := fun y : ℝ => -R < y ∧ y < 0) hx.2
    have hc2 := Multiset.count_filter_of_pos (s := Q.roots) (p := fun t : ℝ => (d : ℝ) / R < t) hgt
    rw [hc1, hc2]
    exact hcount x hx.2.2.ne

/-- Exact algebraic link between `(P.comp (-X)).eval (d / R)` and `(fallingJensenPoly G d).eval (-R)`
    when `G.coeff 0 ≠ 0`, `1 ≤ d`, `0 < R`. -/
theorem recipComp_eval_div_eq {G : ℝ[X]} (hG0 : G.coeff 0 ≠ 0) {d : ℕ} (hd : 1 ≤ d)
    {R : ℝ} (hR : 0 < R) :
    ((recipJensenPoly (taylorGamma G) d 0).comp (-Polynomial.X)).eval ((d : ℝ) / R) =
      (-(d : ℝ) / R) ^ d * (fallingJensenPoly G d).eval (-R) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hGc_ne : taylorGamma G 0 ≠ 0 := by simpa [taylorGamma] using hG0
  set P : ℝ[X] := recipJensenPoly (taylorGamma G) d 0
  set J : ℝ[X] := jensenPoly (taylorGamma G) d 0
  have hdeg : P.natDegree = d :=
    (recipJensenPoly_ne_zero_and_natDegree (γ := taylorGamma G) (d := d) (n := 0) hGc_ne).2
  have hrev : P.reverse = J := recipJensenPoly_reverse_eq_jensenPoly hGc_ne
  rw [Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X, ← neg_div]
  have hsum_P : P.eval (-(d : ℝ) / R) = ∑ j ∈ Finset.range (d + 1), P.coeff j * (-(d : ℝ) / R) ^ j := by
    rw [Polynomial.eval_eq_sum_range, hdeg]
  have hsum_J : J.eval (-R / (d : ℝ)) = ∑ k ∈ Finset.range (d + 1), P.coeff (d - k) * (-R / (d : ℝ)) ^ k := by
    rw [Polynomial.eval_eq_sum_range]
    have hJdeg : J.natDegree ≤ d := by rw [← hrev]; simpa [hdeg] using Polynomial.reverse_natDegree_le P
    have hsub : ∑ k ∈ Finset.range (J.natDegree + 1), J.coeff k * (-R / (d : ℝ)) ^ k =
        ∑ k ∈ Finset.range (d + 1), J.coeff k * (-R / (d : ℝ)) ^ k := by
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hJdeg)) fun k _ hk => ?_
      rw [Finset.mem_range, not_lt] at hk
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk, zero_mul]
    rw [hsub]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [← hrev, Polynomial.coeff_reverse, hdeg, Polynomial.revAt_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  have hFJ : (fallingJensenPoly G d).eval (-R) = J.eval (-R / (d : ℝ)) := by
    unfold fallingJensenPoly
    rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    congr 1; ring
  rw [hFJ, hsum_P, hsum_J, Finset.mul_sum, ← Finset.sum_range_reflect (fun k => P.coeff k * (-(d : ℝ) / R) ^ k) (d + 1)]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Nat.add_sub_cancel_right, show (-R / (d : ℝ)) ^ k = (-(d : ℝ) / R)⁻¹ ^ k by
    rw [inv_div, neg_div, div_neg]]
  have hne : -(d : ℝ) / R ≠ 0 := div_ne_zero (neg_ne_zero.mpr hd_pos.ne') hR.ne'
  have hpow : (-(d : ℝ) / R) ^ d * ((-(d : ℝ) / R)⁻¹ ^ k) = (-(d : ℝ) / R) ^ (d - k) := by
    conv_lhs => arg 1; arg 2; rw [← Nat.sub_add_cancel hkd]
    rw [pow_add, mul_assoc, inv_pow, mul_inv_cancel₀ (pow_ne_zero k hne), mul_one]
  calc P.coeff (d - k) * (-(d : ℝ) / R) ^ (d - k)
      = P.coeff (d - k) * ((-(d : ℝ) / R) ^ d * (-(d : ℝ) / R)⁻¹ ^ k) := by rw [← hpow]
    _ = (-(d : ℝ) / R) ^ d * (P.coeff (d - k) * (-(d : ℝ) / R)⁻¹ ^ k) := by ring

end

#print axioms rootsGt_le_hermitePoulainStep
#print axioms rootsGt_parity_sign
#print axioms rootsInNegR_eq_rootsGt
#print axioms recipComp_eval_div_eq

end ExactFlickerTheorem.RiemannHypothesis.Research.TierAGrowingDiskFactorsAndParityPrelims

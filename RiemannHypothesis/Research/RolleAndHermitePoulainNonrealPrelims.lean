module

public import RiemannHypothesis.Research.UnitDiskRoucheAndConjugateRootsPrelims
public import RiemannHypothesis.Research.EulerLaguerreDifferentialMultipliers
public import Mathlib.Analysis.SpecialFunctions.PolynomialExp

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.RolleAndHermitePoulainNonrealPrelims

open Complex Real Polynomial Filter Set Topology Metric
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research
open PolyaHurwitzJensenRHAndGRHBridge PolarDerivAndSzegoEngine
open CenteredAbsorberAndHermitePoulainOperators EulerLaguerreDifferentialMultipliers
open UnitDiskRoucheAndConjugateRootsPrelims

@[expose] public section

/-!
# Rolle & Hermite–Poulain Nonreal Root Monotonicity Preliminaries (`GRH59a`)

Provides exact multiplicity-aware Rolle inequalities for nonreal root counts:
1. `deriv_nonrealRootCount_le`: `nonrealRootCount P.derivative ≤ nonrealRootCount P` (`0 < P.natDegree`).
2. `hermitePoulainStep_nonrealRootCount_le`: `nonrealRootCount (hermitePoulainStep c P) ≤ nonrealRootCount P`.
3. `hermitePoulainList_nonrealRootCount_le`: iteration over finite lists of `(1 + λ_i ∂_t)` operators.
-/

private lemma rootMultiplicity_sub_one_le_of_dvd {P Q : ℝ[X]} (hQ : Q ≠ 0)
    (hdvd_diff : ∀ r : ℝ, ∀ k : ℕ, 1 ≤ k → (Polynomial.X - Polynomial.C r) ^ k ∣ P →
      (Polynomial.X - Polynomial.C r) ^ (k - 1) ∣ Q) (r : ℝ) :
    P.roots.count r - 1 ≤ Q.roots.count r := by
  rw [Polynomial.count_roots, Polynomial.count_roots]
  rcases Nat.eq_zero_or_pos (P.rootMultiplicity r) with h0 | hpos
  · rw [h0]; simp
  · exact (Polynomial.le_rootMultiplicity_iff hQ).mpr
      (hdvd_diff r (P.rootMultiplicity r) hpos (Polynomial.pow_rootMultiplicity_dvd P r))

private lemma realRoots_card_ge_gaps {P Q : ℝ[X]} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hmult : ∀ r : ℝ, P.roots.count r - 1 ≤ Q.roots.count r)
    (hgaps : ∀ a b : ℝ, a < b → P.eval a = 0 → P.eval b = 0 →
      ∃ ξ ∈ Ioo a b, Q.eval ξ = 0) :
    P.roots.card - 1 ≤ Q.roots.card := by
  let S : Finset ℝ := P.roots.toFinset
  set m : ℕ := S.card
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · have hS0 : S = ∅ := Finset.card_eq_zero.mp hm0
    have hP0 : P.roots = 0 := Multiset.toFinset_eq_empty.mp hS0
    rw [hP0, Multiset.card_zero]; simp
  · let rEmb : Fin m ↪o ℝ := S.orderEmbOfFin rfl
    have hr_eval : ∀ i : Fin m, P.eval (rEmb i) = 0 := fun i =>
      (Polynomial.mem_roots hP).mp (Multiset.mem_toFinset.mp (Finset.orderEmbOfFin_mem S rfl i))
    have hgap : ∀ i : ℕ, (hi : i + 1 < m) →
        ∃ ξ ∈ Ioo (rEmb ⟨i, Nat.lt_of_succ_lt hi⟩) (rEmb ⟨i + 1, hi⟩), Q.eval ξ = 0 := fun i hi =>
      hgaps _ _ (rEmb.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))) (hr_eval _) (hr_eval _)
    let ξ : ℕ → ℝ := fun i => if hi : i + 1 < m then (hgap i hi).choose else 0
    have hξ_spec : ∀ i : ℕ, (hi : i + 1 < m) →
        rEmb ⟨i, Nat.lt_of_succ_lt hi⟩ < ξ i ∧ ξ i < rEmb ⟨i + 1, hi⟩ ∧ Q.eval (ξ i) = 0 := fun i hi => by
      have h := (hgap i hi).choose_spec
      simp only [ξ, hi, ↓reduceDIte]
      exact ⟨h.1.1, h.1.2, h.2⟩
    let Xset : Finset ℝ := (Finset.range (m - 1)).image ξ
    have hX_disj : Disjoint S Xset := Finset.disjoint_left.mpr fun s hs hX => by
      have hs_rng : s ∈ Set.range rEmb := by rw [Finset.range_orderEmbOfFin S rfl]; exact hs
      obtain ⟨j, rfl⟩ := hs_rng
      obtain ⟨i, hi_rng, hi_eq⟩ := Finset.mem_image.mp hX
      have hi : i + 1 < m := Nat.add_lt_of_lt_sub (Finset.mem_range.mp hi_rng)
      have hsp := hξ_spec i hi; rw [hi_eq] at hsp
      by_cases hji : (j : ℕ) ≤ i
      · exact absurd (rEmb.monotone (Fin.mk_le_mk.mpr hji)) (not_le_of_gt hsp.1)
      · exact absurd (rEmb.monotone (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt (not_le.mp hji)))) (not_le_of_gt hsp.2.1)
    have hξ_inj : Set.InjOn ξ (Finset.range (m - 1)) := fun i₁ hi₁ i₂ hi₂ heq => by
      have h1 : i₁ + 1 < m := Nat.add_lt_of_lt_sub (Finset.mem_range.mp hi₁)
      have h2 : i₂ + 1 < m := Nat.add_lt_of_lt_sub (Finset.mem_range.mp hi₂)
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle := rEmb.monotone (show (⟨i₁ + 1, h1⟩ : Fin m) ≤ ⟨i₂, Nat.lt_of_succ_lt h2⟩ from
          Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hlt))
        linarith [(hξ_spec i₁ h1).2.1, (hξ_spec i₂ h2).1]
      · have hle := rEmb.monotone (show (⟨i₂ + 1, h2⟩ : Fin m) ≤ ⟨i₁, Nat.lt_of_succ_lt h1⟩ from
          Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hgt))
        linarith [(hξ_spec i₂ h2).2.1, (hξ_spec i₁ h1).1]
    have hX_card : Xset.card = m - 1 := by
      dsimp only [Xset]; rw [Finset.card_image_of_injOn hξ_inj, Finset.card_range]
    have hS_sum : ∑ r ∈ S, P.roots.count r = P.roots.card := Multiset.toFinset_sum_count_eq P.roots
    have hS_lower : P.roots.card - m ≤ ∑ r ∈ S, Q.roots.count r := by
      have h1 : P.roots.card ≤ (∑ r ∈ S, (P.roots.count r - 1)) + m := by
        rw [← hS_sum]
        have hsub : ∀ r ∈ S, P.roots.count r ≤ (P.roots.count r - 1) + 1 := fun _ _ =>
          Nat.le_add_of_sub_le le_rfl
        calc ∑ r ∈ S, P.roots.count r ≤ ∑ r ∈ S, ((P.roots.count r - 1) + 1) := Finset.sum_le_sum hsub
          _ = (∑ r ∈ S, (P.roots.count r - 1)) + m := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      exact (Nat.sub_le_iff_le_add.mpr h1).trans (Finset.sum_le_sum fun r _ => hmult r)
    have hX_lower : m - 1 ≤ ∑ x ∈ Xset, Q.roots.count x := by
      have h := Finset.sum_le_sum (f := fun _ => (1 : ℕ)) (g := fun x => Q.roots.count x) fun x hx => by
        obtain ⟨i, hi_rng, rfl⟩ := Finset.mem_image.mp hx
        exact Nat.succ_le_of_lt (Multiset.count_pos.mpr ((Polynomial.mem_roots hQ).mpr
          (hξ_spec i (Nat.add_lt_of_lt_sub (Finset.mem_range.mp hi_rng))).2.2))
      rwa [Finset.sum_const, smul_eq_mul, mul_one, hX_card] at h
    have hm_le : m ≤ P.roots.card := by
      have h1 : m = ∑ _r ∈ S, 1 := by simp [m]
      rw [h1, ← hS_sum]
      exact Finset.sum_le_sum fun r hr => Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hr)
    let T : Finset ℝ := S ∪ Xset
    have hT_le : ∑ x ∈ T, Q.roots.count x ≤ Q.roots.card := by
      have h1 : ∑ x ∈ T, Q.roots.count x = ∑ x ∈ T.filter (· ∈ Q.roots.toFinset), Q.roots.count x :=
        (Finset.sum_filter_of_ne fun x _ hx => Multiset.mem_toFinset.mpr
          (Multiset.count_pos.mp (Nat.pos_of_ne_zero hx))).symm
      rw [h1]
      exact (Finset.sum_le_sum_of_subset fun x hx => (Finset.mem_filter.mp hx).2).trans_eq
        (Multiset.toFinset_sum_count_eq Q.roots)
    rw [Finset.sum_union hX_disj] at hT_le
    have hpart : P.roots.card - 1 = (P.roots.card - m) + (m - 1) := by
      rw [← Nat.add_sub_assoc hm_pos, Nat.sub_add_cancel hm_le]
    linarith

/-- **Rolle Derivative Monotonicity (`deriv_nonrealRootCount_le`):**
    Differentiating a non-constant real polynomial never increases its nonreal root count:
    `nonrealRootCount P.derivative ≤ nonrealRootCount P`. -/
theorem deriv_nonrealRootCount_le {P : ℝ[X]} (hP_deg : 0 < P.natDegree) :
    nonrealRootCount P.derivative ≤ nonrealRootCount P := by
  have hP0 : P ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hP_deg; exact lt_irrefl 0 hP_deg
  have hQ0 : P.derivative ≠ 0 := fun h0 => by
    have hlc := congrArg (fun T : ℝ[X] => T.coeff (P.natDegree - 1)) h0
    rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hP_deg, Polynomial.coeff_zero] at hlc
    have hdeg_ne : ((P.natDegree - 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    have hc := (mul_eq_zero.mp hlc).resolve_right hdeg_ne
    exact Polynomial.leadingCoeff_ne_zero.mpr hP0 hc
  have hQ_deg : P.derivative.natDegree = P.natDegree - 1 := by
    have hle := Polynomial.natDegree_derivative_le P
    have hcd : P.derivative.coeff (P.natDegree - 1) ≠ 0 := by
      rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hP_deg]
      have hdeg_ne : ((P.natDegree - 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
      exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hP0) hdeg_ne
    exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hcd)
  have hmult : ∀ r : ℝ, P.roots.count r - 1 ≤ P.derivative.roots.count r :=
    rootMultiplicity_sub_one_le_of_dvd hQ0 fun r k hk hd =>
      Polynomial.pow_sub_one_dvd_derivative_of_pow_dvd hd
  have hgaps : ∀ a b : ℝ, a < b → P.eval a = 0 → P.eval b = 0 →
      ∃ ξ ∈ Ioo a b, P.derivative.eval ξ = 0 := fun a b hab ha hb =>
    exists_hasDerivAt_eq_zero hab P.continuous.continuousOn (ha.trans hb.symm)
      (fun x _ => P.hasDerivAt x)
  have hcard := realRoots_card_ge_gaps hP0 hQ0 hmult hgaps
  have h1 := nonrealRootCount_add_real_card hP0
  have h2 := nonrealRootCount_add_real_card hQ0
  rw [hQ_deg] at h2
  lia

private lemma hermitePoulainStep_pos_real_roots {c : ℝ} (hc : 0 < c) {P : ℝ[X]} (hP : P ≠ 0) :
    P.roots.card ≤ (hermitePoulainStep c P).roots.card := by
  set Q : ℝ[X] := hermitePoulainStep c P
  rcases Nat.eq_zero_or_pos P.natDegree with hd0 | hd_pos
  · have hP_c : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
    have hQ_eq : Q = P := by
      dsimp only [Q]; unfold hermitePoulainStep; rw [hP_c, Polynomial.derivative_C, mul_zero, sub_zero]
    rw [hQ_eq]
  · have hder_lt : (Polynomial.C c * P.derivative).natDegree < P.natDegree :=
      (Polynomial.natDegree_C_mul_le c _).trans_lt
        (lt_of_le_of_lt (Polynomial.natDegree_derivative_le P) (Nat.sub_lt hd_pos one_pos))
    have hQ_deg : Q.natDegree = P.natDegree := by
      dsimp only [Q]; unfold hermitePoulainStep; exact Polynomial.natDegree_sub_eq_left_of_natDegree_lt hder_lt
    have hQ0 : Q ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hQ_deg; linarith
    let S : Finset ℝ := P.roots.toFinset
    set m : ℕ := S.card
    rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
    · have hS0 : S = ∅ := Finset.card_eq_zero.mp hm0
      have hP0 : P.roots = 0 := Multiset.toFinset_eq_empty.mp hS0
      rw [hP0, Multiset.card_zero]; exact Nat.zero_le _
    · let rEmb : Fin m ↪o ℝ := S.orderEmbOfFin rfl
      have hr_eval : ∀ i : Fin m, P.eval (rEmb i) = 0 := fun i =>
        (Polynomial.mem_roots hP).mp (Multiset.mem_toFinset.mp (Finset.orderEmbOfFin_mem S rfl i))
      have hderiv_f : ∀ x : ℝ, HasDerivAt (fun t : ℝ => Real.exp (-t / c) * P.eval t)
          ((-1 / c) * Real.exp (-x / c) * Q.eval x) x := fun x => by
        have h1 : HasDerivAt (fun t : ℝ => Real.exp (-t / c)) ((-1 / c) * Real.exp (-x / c)) x := by
          refine ((hasDerivAt_id x).neg.div_const c).exp.congr_deriv ?_; simp; ring
        refine (h1.mul (P.hasDerivAt x)).congr_deriv ?_
        have hQr : Q.eval x = P.eval x - c * P.derivative.eval x := by
          dsimp only [Q]; unfold hermitePoulainStep; simp
        rw [hQr]; field_simp [hc.ne']; ring
      have hgap : ∀ i : ℕ, (hi : i + 1 < m) →
          ∃ ξ ∈ Ioo (rEmb ⟨i, Nat.lt_of_succ_lt hi⟩) (rEmb ⟨i + 1, hi⟩), Q.eval ξ = 0 := fun i hi => by
        obtain ⟨ξ, hξ_mem, hξ_d⟩ := exists_hasDerivAt_eq_zero
          (rEmb.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i)))
          (continuous_iff_continuousAt.mpr (fun x => (hderiv_f x).continuousAt) |>.continuousOn)
          (by simp [hr_eval]) (fun x _ => hderiv_f x)
        exact ⟨ξ, hξ_mem, (mul_eq_zero.mp hξ_d).resolve_left
          (mul_ne_zero (div_ne_zero (by norm_num) hc.ne') (Real.exp_pos _).ne')⟩
      let rlast : ℝ := rEmb ⟨m - 1, Nat.sub_lt hm_pos one_pos⟩
      have hex_top : ∃ ξ : ℝ, rlast < ξ ∧ Q.eval ξ = 0 := by
        let P₁ : ℝ[X] := P.comp (Polynomial.C c * Polynomial.X)
        have hlim : Tendsto (fun x : ℝ => Real.exp (-x / c) * P.eval x) atTop (𝓝 0) := by
          have heq : (fun x : ℝ => Real.exp (-x / c) * P.eval x) =
              (fun x : ℝ => P₁.eval (x / c) / Real.exp (x / c)) := by
            ext x
            dsimp only [P₁]
            rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
              show -x / c = -(x / c) by ring, Real.exp_neg, mul_comm, ← div_eq_mul_inv]
            congr 2; field_simp [hc.ne']
          rw [heq]
          exact (Polynomial.tendsto_div_exp_atTop P₁).comp (tendsto_id.atTop_div_const hc)
        obtain ⟨ξ, hξ_gt, hξ_d⟩ := rolle_at_top (a := rlast)
          (continuous_iff_continuousAt.mpr (fun x => (hderiv_f x).continuousAt) |>.continuousOn)
          (fun x _ => hderiv_f x) (by simp [rlast, hr_eval]) hlim
        exact ⟨ξ, hξ_gt, (mul_eq_zero.mp hξ_d).resolve_left
          (mul_ne_zero (div_ne_zero (by norm_num) hc.ne') (Real.exp_pos _).ne')⟩
      obtain ⟨ξ_top, hξ_top_gt, hξ_top_eval⟩ := hex_top
      let ξ : ℕ → ℝ := fun i => if hi : i + 1 < m then (hgap i hi).choose else 0
      have hξ_spec : ∀ i : ℕ, (hi : i + 1 < m) →
          rEmb ⟨i, Nat.lt_of_succ_lt hi⟩ < ξ i ∧ ξ i < rEmb ⟨i + 1, hi⟩ ∧ Q.eval (ξ i) = 0 := fun i hi => by
        have h := (hgap i hi).choose_spec; simp only [ξ, hi, ↓reduceDIte]; exact ⟨h.1.1, h.1.2, h.2⟩
      let Xset : Finset ℝ := insert ξ_top ((Finset.range (m - 1)).image ξ)
      have hX_disj : Disjoint S Xset := Finset.disjoint_left.mpr fun s hs hX => by
        have hs_rng : s ∈ Set.range rEmb := by rw [Finset.range_orderEmbOfFin S rfl]; exact hs
        obtain ⟨j, rfl⟩ := hs_rng
        rcases Finset.mem_insert.mp hX with rfl | hX'
        · exact absurd (rEmb.monotone (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt j.isLt))) (not_le_of_gt hξ_top_gt)
        · obtain ⟨i, hi_rng, hi_eq⟩ := Finset.mem_image.mp hX'
          have hi : i + 1 < m := Nat.add_lt_of_lt_sub (Finset.mem_range.mp hi_rng)
          have hsp := hξ_spec i hi; rw [hi_eq] at hsp
          by_cases hji : (j : ℕ) ≤ i
          · exact absurd (rEmb.monotone (Fin.mk_le_mk.mpr hji)) (not_le_of_gt hsp.1)
          · exact absurd (rEmb.monotone (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt (not_le.mp hji)))) (not_le_of_gt hsp.2.1)
      have htop_not_in : ξ_top ∉ (Finset.range (m - 1)).image ξ := by
        intro hmem
        obtain ⟨i, hi_rng, hi_eq⟩ := Finset.mem_image.mp hmem
        have hi : i + 1 < m := Nat.add_lt_of_lt_sub (Finset.mem_range.mp hi_rng)
        have hsp := hξ_spec i hi
        have hle := rEmb.monotone (show (⟨i + 1, hi⟩ : Fin m) ≤ ⟨m - 1, Nat.sub_lt hm_pos zero_lt_one⟩ from
          Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt hi))
        linarith [hi_eq, hξ_top_gt, hsp.2.1]
      have hξ_inj : Set.InjOn ξ (Finset.range (m - 1)) := fun i₁ hi₁ i₂ hi₂ heq => by
        have h1 : i₁ + 1 < m := Nat.add_lt_of_lt_sub (Finset.mem_range.mp hi₁)
        have h2 : i₂ + 1 < m := Nat.add_lt_of_lt_sub (Finset.mem_range.mp hi₂)
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle := rEmb.monotone (show (⟨i₁ + 1, h1⟩ : Fin m) ≤ ⟨i₂, Nat.lt_of_succ_lt h2⟩ from
            Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hlt))
          linarith [(hξ_spec i₁ h1).2.1, (hξ_spec i₂ h2).1]
        · have hle := rEmb.monotone (show (⟨i₂ + 1, h2⟩ : Fin m) ≤ ⟨i₁, Nat.lt_of_succ_lt h1⟩ from
            Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hgt))
          linarith [(hξ_spec i₂ h2).2.1, (hξ_spec i₁ h1).1]
      have hX_card : Xset.card = m := by
        dsimp only [Xset]
        rw [Finset.card_insert_of_notMem htop_not_in, Finset.card_image_of_injOn hξ_inj, Finset.card_range,
          Nat.sub_add_cancel hm_pos]
      have hmult : ∀ r : ℝ, P.roots.count r - 1 ≤ Q.roots.count r :=
        rootMultiplicity_sub_one_le_of_dvd hQ0 fun r k hk hd => by
          have hd' := Polynomial.pow_sub_one_dvd_derivative_of_pow_dvd hd
          exact dvd_sub (dvd_trans (pow_dvd_pow _ (Nat.sub_le _ 1)) hd) (dvd_mul_of_dvd_right hd' _)
      have hS_sum : ∑ r ∈ S, P.roots.count r = P.roots.card := Multiset.toFinset_sum_count_eq P.roots
      have hS_lower : P.roots.card - m ≤ ∑ r ∈ S, Q.roots.count r := by
        have h1 : P.roots.card ≤ (∑ r ∈ S, (P.roots.count r - 1)) + m := by
          rw [← hS_sum]
          calc ∑ r ∈ S, P.roots.count r ≤ ∑ r ∈ S, ((P.roots.count r - 1) + 1) :=
                Finset.sum_le_sum fun _ _ => Nat.le_add_of_sub_le le_rfl
            _ = (∑ r ∈ S, (P.roots.count r - 1)) + m := by
              rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
        exact (Nat.sub_le_iff_le_add.mpr h1).trans (Finset.sum_le_sum fun r _ => hmult r)
      have hX_lower : m ≤ ∑ x ∈ Xset, Q.roots.count x := by
        have h := Finset.sum_le_sum (f := fun _ => (1 : ℕ)) (g := fun x => Q.roots.count x) fun x hx => by
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact Nat.succ_le_of_lt (Multiset.count_pos.mpr ((Polynomial.mem_roots hQ0).mpr hξ_top_eval))
          · obtain ⟨i, hi_rng, rfl⟩ := Finset.mem_image.mp hx'
            exact Nat.succ_le_of_lt (Multiset.count_pos.mpr ((Polynomial.mem_roots hQ0).mpr
              (hξ_spec i (Nat.add_lt_of_lt_sub (Finset.mem_range.mp hi_rng))).2.2))
        rwa [Finset.sum_const, smul_eq_mul, mul_one, hX_card] at h
      have hm_le : m ≤ P.roots.card := by
        have h1 : m = ∑ _r ∈ S, 1 := by simp [m]
        rw [h1, ← hS_sum]
        exact Finset.sum_le_sum fun r hr => Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hr)
      let T : Finset ℝ := S ∪ Xset
      have hT_le : ∑ x ∈ T, Q.roots.count x ≤ Q.roots.card := by
        have h1 : ∑ x ∈ T, Q.roots.count x = ∑ x ∈ T.filter (· ∈ Q.roots.toFinset), Q.roots.count x :=
          (Finset.sum_filter_of_ne fun x _ hx => Multiset.mem_toFinset.mpr
            (Multiset.count_pos.mp (Nat.pos_of_ne_zero hx))).symm
        rw [h1]
        exact (Finset.sum_le_sum_of_subset fun x hx => (Finset.mem_filter.mp hx).2).trans_eq
          (Multiset.toFinset_sum_count_eq Q.roots)
      rw [Finset.sum_union hX_disj] at hT_le
      linarith [Nat.sub_add_cancel hm_le]

private lemma nonrealRootCount_comp_neg (P : ℝ[X]) :
    nonrealRootCount (P.comp (-Polynomial.X)) = nonrealRootCount P := by
  by_cases hP0 : P = 0
  · subst hP0; simp [nonrealRootCount]
  · have hmap : (P.comp (-Polynomial.X)).map Complex.ofRealHom =
        (P.map Complex.ofRealHom).comp (-Polynomial.X) := by
      rw [Polynomial.map_comp, Polynomial.map_neg, Polynomial.map_X]
    let PC : ℂ[X] := P.map Complex.ofRealHom
    have hPC0 : PC ≠ 0 := Polynomial.map_ne_zero hP0
    have hroots : (PC.comp (-Polynomial.X)).roots = PC.roots.map Neg.neg := by
      have hspl := IsAlgClosed.splits PC
      have hfac := hspl.eq_prod_roots
      have hprod : PC.comp (-Polynomial.X) = Polynomial.C ((-1 : ℂ) ^ PC.roots.card * PC.leadingCoeff) *
          (PC.roots.map (fun r => Polynomial.X - Polynomial.C (-r))).prod := by
        nth_rw 1 [hfac]
        rw [Polynomial.mul_comp, Polynomial.C_comp]
        have hm : (PC.roots.map (fun r => Polynomial.X - Polynomial.C r)).prod.comp (-Polynomial.X) =
            Polynomial.C ((-1 : ℂ) ^ PC.roots.card) *
              (PC.roots.map (fun r => Polynomial.X - Polynomial.C (-r))).prod := by
          induction PC.roots using Multiset.induction_on with
          | empty => simp
          | cons a s ih =>
            rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.mul_comp, Polynomial.sub_comp,
              Polynomial.X_comp, Polynomial.C_comp, ih, Multiset.card_cons, pow_succ,
              Multiset.map_cons, Multiset.prod_cons, Polynomial.C_mul]
            have hlin : -Polynomial.X - Polynomial.C a =
                Polynomial.C (-1 : ℂ) * (Polynomial.X - Polynomial.C (-a)) := by
              simp only [map_neg, map_one]; ring
            rw [hlin]; ring
        rw [hm, Polynomial.C_mul]; ring
      have hcoeff_ne : (-1 : ℂ) ^ PC.roots.card * PC.leadingCoeff ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ (by norm_num)) (Polynomial.leadingCoeff_ne_zero.mpr hPC0)
      rw [hprod, Polynomial.roots_C_mul _ hcoeff_ne]
      clear hprod hfac hspl hcoeff_ne
      induction PC.roots using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        have ha_ne : Polynomial.X - Polynomial.C (-a) ≠ 0 := Polynomial.X_sub_C_ne_zero _
        have hs_ne : (s.map (fun r => Polynomial.X - Polynomial.C (-r))).prod ≠ 0 :=
          Multiset.prod_ne_zero fun h0 => by
            obtain ⟨r, _, hr0⟩ := Multiset.mem_map.mp h0
            exact Polynomial.X_sub_C_ne_zero (-r) hr0
        rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.roots_mul (mul_ne_zero ha_ne hs_ne),
          Polynomial.roots_X_sub_C, ih, Multiset.map_cons]
        simp
    unfold nonrealRootCount
    rw [hmap, show (P.map Complex.ofRealHom).comp (-Polynomial.X) = PC.comp (-Polynomial.X) from rfl,
      hroots, Multiset.filter_map, Multiset.card_map]
    congr 1
    refine Multiset.filter_congr fun z _ => ?_
    simp

/-- **Hermite–Poulain Step Monotonicity (`hermitePoulainStep_nonrealRootCount_le`):**
    Applying `hermitePoulainStep c P = P - C c * P'` never increases the nonreal root count:
    `nonrealRootCount (hermitePoulainStep c P) ≤ nonrealRootCount P`. -/
theorem hermitePoulainStep_nonrealRootCount_le (c : ℝ) {P : ℝ[X]} (hP : P ≠ 0) :
    nonrealRootCount (hermitePoulainStep c P) ≤ nonrealRootCount P := by
  rcases lt_trichotomy c 0 with hc_neg | rfl | hc_pos
  · have hc_pos' : 0 < -c := neg_pos.mpr hc_neg
    have hcomp_eq : (hermitePoulainStep c P).comp (-Polynomial.X) =
        hermitePoulainStep (-c) (P.comp (-Polynomial.X)) := by
      unfold hermitePoulainStep
      rw [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.derivative_comp,
        Polynomial.derivative_neg, Polynomial.derivative_X, map_neg]
      ring
    have hP_neg0 : P.comp (-Polynomial.X) ≠ 0 := fun h0 => hP (by
      have := congrArg (fun T : ℝ[X] => T.comp (-Polynomial.X)) h0
      simpa [Polynomial.comp_assoc] using this)
    have hcard := hermitePoulainStep_pos_real_roots hc_pos' hP_neg0
    have hdeg_Q : (hermitePoulainStep (-c) (P.comp (-Polynomial.X))).natDegree =
        (P.comp (-Polynomial.X)).natDegree := by
      rcases Nat.eq_zero_or_pos (P.comp (-Polynomial.X)).natDegree with hd0 | hd_pos
      · have hC := Polynomial.eq_C_of_natDegree_eq_zero hd0
        unfold hermitePoulainStep; rw [hC, Polynomial.derivative_C, mul_zero, sub_zero]
      · refine Polynomial.natDegree_sub_eq_left_of_natDegree_lt ?_
        exact (Polynomial.natDegree_C_mul_le _ _).trans_lt
          (lt_of_le_of_lt (Polynomial.natDegree_derivative_le _) (Nat.sub_lt hd_pos one_pos))
    have hQ0 : hermitePoulainStep (-c) (P.comp (-Polynomial.X)) ≠ 0 := fun h0 => by
      rcases Nat.eq_zero_or_pos (P.comp (-Polynomial.X)).natDegree with hd0 | hd_pos
      · unfold hermitePoulainStep at h0
        rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, Polynomial.derivative_C, mul_zero, sub_zero,
          ← Polynomial.eq_C_of_natDegree_eq_zero hd0] at h0
        exact hP_neg0 h0
      · rw [h0, Polynomial.natDegree_zero] at hdeg_Q; linarith
    have h1 := nonrealRootCount_add_real_card hP_neg0
    have h2 := nonrealRootCount_add_real_card hQ0
    rw [← nonrealRootCount_comp_neg (hermitePoulainStep c P), ← nonrealRootCount_comp_neg P, hcomp_eq]
    linarith
  · have hQ_eq : hermitePoulainStep 0 P = P := by unfold hermitePoulainStep; simp
    rw [hQ_eq]
  · have hcard := hermitePoulainStep_pos_real_roots hc_pos hP
    have hdeg_Q : (hermitePoulainStep c P).natDegree = P.natDegree := by
      rcases Nat.eq_zero_or_pos P.natDegree with hd0 | hd_pos
      · have hC := Polynomial.eq_C_of_natDegree_eq_zero hd0
        unfold hermitePoulainStep; rw [hC, Polynomial.derivative_C, mul_zero, sub_zero]
      · refine Polynomial.natDegree_sub_eq_left_of_natDegree_lt ?_
        exact (Polynomial.natDegree_C_mul_le _ _).trans_lt
          (lt_of_le_of_lt (Polynomial.natDegree_derivative_le _) (Nat.sub_lt hd_pos one_pos))
    have hQ0 : hermitePoulainStep c P ≠ 0 := fun h0 => by
      rcases Nat.eq_zero_or_pos P.natDegree with hd0 | hd_pos
      · unfold hermitePoulainStep at h0
        rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, Polynomial.derivative_C, mul_zero, sub_zero,
          ← Polynomial.eq_C_of_natDegree_eq_zero hd0] at h0
        exact hP h0
      · rw [h0, Polynomial.natDegree_zero] at hdeg_Q; linarith
    have h1 := nonrealRootCount_add_real_card hP
    have h2 := nonrealRootCount_add_real_card hQ0
    linarith

/-- **Iterated Real `(1 + λ_i ∂_t)` Operator Nonreal Monotonicity:**
    Applying any finite list of real Rolle operators `P ↦ P + λ ∂_t P = hermitePoulainStep (-λ) P`
    cannot increase `nonrealRootCount`. -/
theorem hermitePoulainList_nonrealRootCount_le (cs : List ℝ) {P : ℝ[X]} (hP : P ≠ 0) :
    (cs.foldl (fun Q lam => hermitePoulainStep (-lam) Q) P) ≠ 0 ∧
    nonrealRootCount (cs.foldl (fun Q lam => hermitePoulainStep (-lam) Q) P) ≤ nonrealRootCount P := by
  induction cs generalizing P with
  | nil => exact ⟨hP, le_rfl⟩
  | cons a t ih =>
    simp only [List.foldl_cons]
    have hstep0 : hermitePoulainStep (-a) P ≠ 0 := by
      rcases Nat.eq_zero_or_pos P.natDegree with hd0 | hd_pos
      · unfold hermitePoulainStep
        rwa [Polynomial.eq_C_of_natDegree_eq_zero hd0, Polynomial.derivative_C, mul_zero, sub_zero,
          ← Polynomial.eq_C_of_natDegree_eq_zero hd0]
      · have hlt : (Polynomial.C (-a) * P.derivative).natDegree < P.natDegree :=
          (Polynomial.natDegree_C_mul_le _ _).trans_lt
            (lt_of_le_of_lt (Polynomial.natDegree_derivative_le _) (Nat.sub_lt hd_pos one_pos))
        have hdeg : (hermitePoulainStep (-a) P).natDegree = P.natDegree :=
          Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt
        intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg; linarith
    obtain ⟨hne, hle⟩ := ih hstep0
    exact ⟨hne, hle.trans (hermitePoulainStep_nonrealRootCount_le (-a) hP)⟩

end

#print axioms deriv_nonrealRootCount_le
#print axioms hermitePoulainStep_nonrealRootCount_le
#print axioms hermitePoulainList_nonrealRootCount_le

end ExactFlickerTheorem.RiemannHypothesis.Research.RolleAndHermitePoulainNonrealPrelims
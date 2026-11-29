module

public import RiemannHypothesis.Research.TierAGrowingDiskFactorsPrelims
public import RiemannHypothesis.Research.TierAGrowingDiskFactorsAndParityPrelims

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.TierAGrowingDiskComparisonPrelims

open Complex Real Polynomial MeasureTheory Filter Set Topology Metric
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research
open AllDegreeLaguerreKernelSplitAndReciprocalJensenBridge MaloSchurInterlacingAndHigherTuranRow0Engine
open FallingWeightDiskEngine UnitDiskRouchePrelims UnitDiskRoucheAndConjugateRootsPrelims
open RolleAndHermitePoulainNonrealPrelims TierARadiusAveragingPrelims
open Q3PersistentPairWitnessPrelims TierAGrowingDiskFactorsPrelims
open TierAGrowingDiskFactorsAndParityPrelims

@[expose] public section

/-!
# Tier-A Effective Growing-Disk Comparison (`d ≥ 88^B`, `GRH59a`)

Proves `tierA_growingDisk_nonreal_le`: for any finite left-cone product
`G_full = C c₀ * (cs.map quadFactor).prod * (rs.map linFactor).prod`
(`0 < c₀`, `∀ μ ∈ cs, 0 < μ.im ∧ ‖μ‖ / 2 ≤ -μ.re`, `∀ r ∈ rs, r < 0`)
satisfying `‖(G_full.map ofReal).eval (8 * Y)‖ ≤ c₀ * 2^B` (`1 ≤ B`, `0 < Y`),
and EVERY `d ≥ 88^B`, `nonrealClosedBallCount (fallingJensenPoly G_full d) Y ≤ nonrealDiskCount G_full (2 * Y)`
with zero zero-spacing hypothesis.
-/

-- ============================================================================
-- SECTION 1: REAL-ROOT INCREMENT STEP UNDER BOUNDARY SIGN FLIP
-- ============================================================================

private lemma list_perm_filter_append_not {α : Type*} (p : α → Bool) (l : List α) :
    (l.filter p ++ l.filter (fun a => !p a)).Perm l := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.filter_cons]
    by_cases h : p a = true
    · simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.cons_append]
      exact ih.cons a
    · simp only [Bool.not_eq_true] at h
      simp only [h, Bool.false_eq_true, Bool.not_false, ↓reduceIte]
      exact List.perm_middle.trans (ih.cons a)

private lemma list_nodup_prod_toFinset {α β : Type*} [DecidableEq α] [CommMonoid β]
    (f : α → β) : ∀ l : List α, l.Nodup → (l.map f).prod = ∏ x ∈ l.toFinset, f x
  | [], _ => by simp
  | a :: t, h => by
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.prod_cons, List.toFinset_cons,
      Finset.prod_insert (List.mem_toFinset.not.mpr h.1), list_nodup_prod_toFinset f t h.2]

private lemma multiset_filter_le_filter_of_imp {α : Type*} (p q : α → Prop)
    [DecidablePred p] [DecidablePred q] (s : Multiset α) (h : ∀ a, p a → q a) :
    s.filter p ≤ s.filter q := by
  rw [Multiset.le_iff_count]
  intro a
  rw [Multiset.count_filter, Multiset.count_filter]
  by_cases hp : p a
  · have hq : q a := h a hp
    simp only [hp, hq, ↓reduceIte, le_refl]
  · simp only [hp, ↓reduceIte, Nat.zero_le]

private lemma same_sign_of_norm_sub_lt {h g : ℝ} (hbd : ‖(h : ℂ) - (g : ℂ)‖ < ‖(g : ℂ)‖) :
    0 < h * g := by
  have h1 : |h - g| < |g| := by
    simpa [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using hbd
  rcases lt_trichotomy g 0 with hg_neg | rfl | hg_pos
  · rw [abs_of_neg hg_neg] at h1
    have hlt := (abs_lt.mp h1).2
    have hh_neg : h < 0 := by linarith
    exact mul_pos_of_neg_of_neg hh_neg hg_neg
  · rw [abs_zero] at h1; exact absurd h1 (not_lt_of_ge (abs_nonneg _))
  · rw [abs_of_pos hg_pos] at h1
    have hlt := (abs_lt.mp h1).1
    have hh_pos : 0 < h := by linarith
    exact mul_pos hh_pos hg_pos

/-- Restoring one negative real root `r ∈ (-R, 0)` (`linFactor r`) strictly increments the
    real-root count of `fallingJensenPoly G d` inside `(-R, 0)` whenever `fallingJensenPoly`
    stays strictly within Rouché radius `‖G(-R)‖` at `-R`. -/
theorem tierA_linFactor_real_root_step {G_prev : ℝ[X]} (hG0 : G_prev.coeff 0 ≠ 0)
    {r R : ℝ} (hr_neg : r < 0) (hr_lt : |r| < R) {d : ℕ} (hd : 1 ≤ d)
    (hprev : ‖((fallingJensenPoly G_prev d).map Complex.ofRealHom).eval ((-R : ℝ) : ℂ) -
        (G_prev.map Complex.ofRealHom).eval ((-R : ℝ) : ℂ)‖ <
      ‖(G_prev.map Complex.ofRealHom).eval ((-R : ℝ) : ℂ)‖)
    (hnext : ‖((fallingJensenPoly (linFactor r * G_prev) d).map Complex.ofRealHom).eval ((-R : ℝ) : ℂ) -
        ((linFactor r * G_prev).map Complex.ofRealHom).eval ((-R : ℝ) : ℂ)‖ <
      ‖((linFactor r * G_prev).map Complex.ofRealHom).eval ((-R : ℝ) : ℂ)‖) :
    rootsInNegR (fallingJensenPoly G_prev d) R + 1 ≤
      rootsInNegR (fallingJensenPoly (linFactor r * G_prev) d) R := by
  have hR_pos : 0 < R := lt_of_le_of_lt (abs_nonneg r) hr_lt
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  set G_next : ℝ[X] := linFactor r * G_prev
  have hGnext0 : G_next.coeff 0 ≠ 0 := by
    dsimp only [G_next]
    rw [Polynomial.mul_coeff_zero, linFactor_coeff_zero, one_mul]
    exact hG0
  let lam : ℝ := -r⁻¹
  have hlam_pos : 0 < lam := neg_pos.mpr (inv_lt_zero.mpr hr_neg)
  have hlin_eq : linFactor r = 1 + Polynomial.C lam * Polynomial.X := rfl
  have hHP : recipJensenPoly (taylorGamma G_next) d 0 =
      CenteredAbsorberAndHermitePoulainOperators.hermitePoulainStep (-lam) (recipJensenPoly (taylorGamma G_prev) d 0) := by
    dsimp only [G_next]; rw [hlin_eq, recipJensenPoly_mul_linear]
  set P_prev : ℝ[X] := recipJensenPoly (taylorGamma G_prev) d 0
  set P_next : ℝ[X] := recipJensenPoly (taylorGamma G_next) d 0
  set Q_prev : ℝ[X] := P_prev.comp (-Polynomial.X)
  set Q_next : ℝ[X] := P_next.comp (-Polynomial.X)
  have hQ_eq : Q_next = CenteredAbsorberAndHermitePoulainOperators.hermitePoulainStep lam Q_prev := by
    dsimp only [Q_next, Q_prev]; rw [hHP]
    unfold CenteredAbsorberAndHermitePoulainOperators.hermitePoulainStep
    rw [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.derivative_comp,
      Polynomial.derivative_neg, Polynomial.derivative_X, map_neg]
    ring
  have hGc_prev : taylorGamma G_prev 0 ≠ 0 := by simpa [taylorGamma] using hG0
  have hGc_next : taylorGamma G_next 0 ≠ 0 := by simpa [taylorGamma] using hGnext0
  have hP_prev0 : P_prev ≠ 0 :=
    (recipJensenPoly_ne_zero_and_natDegree (γ := taylorGamma G_prev) (d := d) (n := 0) hGc_prev).1
  have hP_next0 : P_next ≠ 0 :=
    (recipJensenPoly_ne_zero_and_natDegree (γ := taylorGamma G_next) (d := d) (n := 0) hGc_next).1
  have hQ_prev0 : Q_prev ≠ 0 := fun h0 => hP_prev0 (by
    have h1 := congrArg (fun T : ℝ[X] => T.comp (-Polynomial.X)) h0
    simpa [Q_prev, Polynomial.comp_assoc] using h1)
  have hQ_next0 : Q_next ≠ 0 := fun h0 => hP_next0 (by
    have h1 := congrArg (fun T : ℝ[X] => T.comp (-Polynomial.X)) h0
    simpa [Q_next, Polynomial.comp_assoc] using h1)
  have hrolle : rootsGt Q_prev ((d : ℝ) / R) ≤ rootsGt Q_next ((d : ℝ) / R) := by
    rw [hQ_eq]; exact rootsGt_le_hermitePoulainStep hlam_pos hQ_prev0 ((d : ℝ) / R)
  have hre_ev : ∀ (P : ℝ[X]) (x : ℝ),
      (P.map Complex.ofRealHom).eval (x : ℂ) = ((P.eval x : ℝ) : ℂ) := fun P x => by
    rw [Polynomial.eval_map]
    change Polynomial.eval₂ (algebraMap ℝ ℂ) (algebraMap ℝ ℂ x) P = _
    rw [← Polynomial.aeval_def, Polynomial.aeval_algebraMap_apply]
    rfl
  have hGprev_sgn : 0 < (fallingJensenPoly G_prev d).eval (-R) * G_prev.eval (-R) := by
    rw [hre_ev, hre_ev] at hprev
    exact same_sign_of_norm_sub_lt hprev
  have hGnext_sgn : 0 < (fallingJensenPoly G_next d).eval (-R) * G_next.eval (-R) := by
    rw [hre_ev, hre_ev] at hnext
    exact same_sign_of_norm_sub_lt hnext
  have hlin_neg : (linFactor r).eval (-R) < 0 := by
    unfold linFactor
    rw [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, abs_of_neg hr_neg] at *
    have hlt1 : 1 < R / (-r) := (one_lt_div (neg_pos.mpr hr_neg)).mpr hr_lt
    have heq : 1 + (-r⁻¹) * (-R) = 1 - R / (-r) := by field_simp [hr_neg.ne]; ring
    linarith
  have hG_flip : G_next.eval (-R) * G_prev.eval (-R) < 0 := by
    have hmul : G_next.eval (-R) * G_prev.eval (-R) =
        (linFactor r).eval (-R) * (G_prev.eval (-R)) ^ 2 := by
      dsimp only [G_next]; rw [Polynomial.eval_mul]; ring
    have hGprev_ne : G_prev.eval (-R) ≠ 0 := fun h0 => by rw [h0, mul_zero] at hGprev_sgn; exact lt_irrefl 0 hGprev_sgn
    rw [hmul]
    exact mul_neg_of_neg_of_pos hlin_neg (sq_pos_of_ne_zero hGprev_ne)
  have hH_flip : (fallingJensenPoly G_prev d).eval (-R) * (fallingJensenPoly G_next d).eval (-R) < 0 := by
    have hsq_pos : 0 < (G_prev.eval (-R)) ^ 2 := by
      have hne : G_prev.eval (-R) ≠ 0 := fun h0 => by rw [h0, mul_zero] at hGprev_sgn; exact lt_irrefl 0 hGprev_sgn
      exact sq_pos_of_ne_zero hne
    have hprod : ((fallingJensenPoly G_prev d).eval (-R) * (fallingJensenPoly G_next d).eval (-R)) *
        ((G_prev.eval (-R)) * (G_next.eval (-R))) =
        ((fallingJensenPoly G_prev d).eval (-R) * G_prev.eval (-R)) *
        ((fallingJensenPoly G_next d).eval (-R) * G_next.eval (-R)) := by ring
    have hrhs : 0 < ((fallingJensenPoly G_prev d).eval (-R) * G_prev.eval (-R)) *
        ((fallingJensenPoly G_next d).eval (-R) * G_next.eval (-R)) := mul_pos hGprev_sgn hGnext_sgn
    rw [← hprod] at hrhs
    exact neg_of_mul_pos_left hrhs (le_of_lt (by rw [mul_comm]; exact hG_flip))
  have hQ_flip : Q_prev.eval ((d : ℝ) / R) * Q_next.eval ((d : ℝ) / R) < 0 := by
    rw [recipComp_eval_div_eq hG0 hd hR_pos, recipComp_eval_div_eq hGnext0 hd hR_pos]
    have hscale_ne : (-(d : ℝ) / R) ^ d ≠ 0 :=
      pow_ne_zero _ (div_ne_zero (neg_ne_zero.mpr hd_pos.ne') hR_pos.ne')
    have heq : (-(d : ℝ) / R) ^ d * (fallingJensenPoly G_prev d).eval (-R) *
        ((-(d : ℝ) / R) ^ d * (fallingJensenPoly G_next d).eval (-R)) =
        (((-(d : ℝ) / R) ^ d) ^ 2) *
          ((fallingJensenPoly G_prev d).eval (-R) * (fallingJensenPoly G_next d).eval (-R)) := by ring
    rw [heq]
    exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hscale_ne) hH_flip
  have hQ_prev_a : Q_prev.eval ((d : ℝ) / R) ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hQ_flip; exact lt_irrefl 0 hQ_flip
  have hQ_next_a : Q_next.eval ((d : ℝ) / R) ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hQ_flip; exact lt_irrefl 0 hQ_flip
  have hlead_eq : Q_prev.leadingCoeff = Q_next.leadingCoeff := by
    have hdegP : P_prev.natDegree = d :=
      (recipJensenPoly_ne_zero_and_natDegree (γ := taylorGamma G_prev) (d := d) (n := 0) hGc_prev).2
    have hder_lt : (Polynomial.C lam * Q_prev.derivative).natDegree < Q_prev.natDegree := by
      have hQ_deg : Q_prev.natDegree = d := by
        dsimp only [Q_prev]
        have hcomp := Polynomial.natDegree_comp_le (p := P_prev) (q := -Polynomial.X)
        have hback : P_prev.natDegree ≤ Q_prev.natDegree := by
          have := Polynomial.natDegree_comp_le (p := Q_prev) (q := -Polynomial.X)
          have heq : Q_prev.comp (-Polynomial.X) = P_prev := by dsimp only [Q_prev]; rw [Polynomial.comp_assoc]; simp
          rw [heq] at this; simpa using this
        have h1 : Q_prev.natDegree ≤ d := by simpa [hdegP] using hcomp
        exact le_antisymm h1 (hdegP ▸ hback)
      rw [hQ_deg]
      exact (Polynomial.natDegree_C_mul_le _ _).trans_lt
        (lt_of_le_of_lt (Polynomial.natDegree_derivative_le Q_prev) (by rw [hQ_deg]; exact Nat.sub_lt hd one_pos))
    rw [hQ_eq]; unfold CenteredAbsorberAndHermitePoulainOperators.hermitePoulainStep
    set Dp : ℝ[X] := Polynomial.C lam * Q_prev.derivative
    have hcoeff_top : (Q_prev - Dp).coeff Q_prev.natDegree = Q_prev.leadingCoeff := by
      rw [Polynomial.coeff_sub, Polynomial.coeff_eq_zero_of_natDegree_lt hder_lt, sub_zero]; rfl
    have hdeg_le : (Q_prev - Dp).natDegree ≤ Q_prev.natDegree :=
      Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => by
        rw [Polynomial.coeff_sub, Polynomial.coeff_eq_zero_of_natDegree_lt hm,
          Polynomial.coeff_eq_zero_of_natDegree_lt (lt_trans hder_lt hm), sub_zero]
    have hdeg_ge : Q_prev.natDegree ≤ (Q_prev - Dp).natDegree :=
      Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff_top]; exact Polynomial.leadingCoeff_ne_zero.mpr hQ_prev0)
    have hdeg_eq : (Q_prev - Dp).natDegree = Q_prev.natDegree := le_antisymm hdeg_le hdeg_ge
    symm
    change (Q_prev - Dp).coeff (Q_prev - Dp).natDegree = Q_prev.leadingCoeff
    rw [hdeg_eq, hcoeff_top]
  have hs1 := rootsGt_parity_sign hQ_prev0 hQ_prev_a
  have hs2 := rootsGt_parity_sign hQ_next0 hQ_next_a
  have hparity_prod := mul_pos hs1 hs2
  have hL2 : 0 < Q_prev.leadingCoeff ^ 2 := sq_pos_of_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hQ_prev0)
  have hpow_neg : (-1 : ℝ) ^ (rootsGt Q_prev ((d : ℝ) / R) + rootsGt Q_next ((d : ℝ) / R)) < 0 := by
    have heq : ((-1 : ℝ) ^ rootsGt Q_prev ((d : ℝ) / R) * Q_prev.leadingCoeff * Q_prev.eval ((d : ℝ) / R)) *
        ((-1 : ℝ) ^ rootsGt Q_next ((d : ℝ) / R) * Q_next.leadingCoeff * Q_next.eval ((d : ℝ) / R)) =
        (-1 : ℝ) ^ (rootsGt Q_prev ((d : ℝ) / R) + rootsGt Q_next ((d : ℝ) / R)) *
          (Q_prev.leadingCoeff ^ 2 * (Q_prev.eval ((d : ℝ) / R) * Q_next.eval ((d : ℝ) / R))) := by
      rw [← hlead_eq, pow_add]; ring
    rw [heq] at hparity_prod
    exact neg_of_mul_pos_left hparity_prod (le_of_lt (mul_neg_of_pos_of_neg hL2 hQ_flip))
  have hne_cnt : rootsGt Q_prev ((d : ℝ) / R) ≠ rootsGt Q_next ((d : ℝ) / R) := fun heq => by
    rw [heq, ← two_mul, pow_mul, neg_one_sq, one_pow] at hpow_neg
    linarith
  have hlt_cnt : rootsGt Q_prev ((d : ℝ) / R) + 1 ≤ rootsGt Q_next ((d : ℝ) / R) :=
    lt_of_le_of_ne hrolle hne_cnt
  rw [rootsInNegR_eq_rootsGt hG0 hd hR_pos, rootsInNegR_eq_rootsGt hGnext0 hd hR_pos]
  exact hlt_cnt

-- ============================================================================
-- SECTION 2: TIER-A GROWING-DISK COMPARISON (`d ≥ 88^B`, ZERO SPACING HYPOTHESIS)
-- ============================================================================

/-- **Tier-A Effective Growing-Disk Comparison (`d ≥ 88^B`, `tierA_growingDisk_nonreal_le`):**
    For any finite left-cone product `G_full = C c₀ * (cs.map quadFactor).prod * (rs.map linFactor).prod`
    with `0 < c₀`, `1 ≤ B`, `0 < Y`, `‖G_full(8Y)‖ ≤ c₀ * 2^B`, and EVERY `d ≥ 88^B`:
    `nonrealClosedBallCount (fallingJensenPoly G_full d) Y ≤ nonrealDiskCount G_full (2 * Y)`
    with zero zero-spacing hypothesis. -/
theorem tierA_growingDisk_nonreal_le {Y c₀ : ℝ} (hY : 0 < Y) (hc₀ : 0 < c₀)
    {B d : ℕ} (hB : 1 ≤ B) (hd : 88 ^ B ≤ d)
    (cs : List ℂ) (hcs_im : ∀ μ ∈ cs, 0 < μ.im) (hcs_cone : ∀ μ ∈ cs, ‖μ‖ / 2 ≤ -μ.re)
    (rs : List ℝ) (hrs_neg : ∀ r ∈ rs, r < 0)
    (hF8Y : ‖((Polynomial.C c₀ * (cs.map quadFactor).prod * (rs.map linFactor).prod).map
        Complex.ofRealHom).eval ((8 * Y : ℝ) : ℂ)‖ ≤ c₀ * (2 : ℝ) ^ B) :
    nonrealClosedBallCount
        (fallingJensenPoly (Polynomial.C c₀ * (cs.map quadFactor).prod * (rs.map linFactor).prod) d) Y ≤
      nonrealDiskCount (Polynomial.C c₀ * (cs.map quadFactor).prod * (rs.map linFactor).prod) (2 * Y) := by
  have hd_ge1 : 1 ≤ d := by
    calc 1 ≤ 88 ^ 1 := by norm_num
      _ ≤ 88 ^ B := Nat.pow_le_pow_right (by norm_num) hB
      _ ≤ d := hd
  set G_c : ℝ[X] := Polynomial.C c₀ * (cs.map quadFactor).prod
  set G_full : ℝ[X] := G_c * (rs.map linFactor).prod
  let m_r : ℕ := rs.length
  let m_c : ℕ := cs.length
  let ρ : Fin (m_r + (m_c + m_c)) → ℂ := fun i =>
    Fin.addCases (fun i_r => (rs.get i_r : ℂ))
      (Fin.addCases (fun i_c => cs.get i_c) (fun i_c => starRingEnd ℂ (cs.get i_c))) i
  have hρ_ne : ∀ i, ρ i ≠ 0 := fun i => by
    refine Fin.addCases ?_ ?_ i
    · intro i_r
      dsimp only [ρ]
      rw [Fin.addCases_left]
      exact Complex.ofReal_ne_zero.mpr (hrs_neg (rs.get i_r) (List.get_mem rs i_r)).ne
    · intro i_cc; refine Fin.addCases ?_ ?_ i_cc
      · intro i_c h0
        dsimp only [ρ] at h0
        rw [Fin.addCases_right, Fin.addCases_left] at h0
        have him := congrArg Complex.im h0
        simp only [Complex.zero_im] at him
        exact (hcs_im (cs.get i_c) (List.get_mem cs i_c)).ne' him
      · intro i_c h0
        dsimp only [ρ] at h0
        rw [Fin.addCases_right, Fin.addCases_right] at h0
        have him := congrArg Complex.im h0
        have hpos := hcs_im (cs.get i_c) (List.get_mem cs i_c)
        simp only [Complex.conj_im, Complex.zero_im] at him
        linarith
  have hρ_cone : ∀ i, ‖ρ i‖ / 2 ≤ -(ρ i).re := fun i => by
    refine Fin.addCases ?_ ?_ i
    · intro i_r
      have hr : rs.get i_r < 0 := hrs_neg (rs.get i_r) (List.get_mem rs i_r)
      simp only [ρ, Fin.addCases_left, Complex.norm_real, Real.norm_eq_abs, abs_of_neg hr,
        Complex.ofReal_re]
      linarith
    · intro i_cc; refine Fin.addCases ?_ ?_ i_cc
      · intro i_c
        dsimp only [ρ]
        rw [Fin.addCases_right, Fin.addCases_left]
        exact hcs_cone (cs.get i_c) (List.get_mem cs i_c)
      · intro i_c
        dsimp only [ρ]
        rw [Fin.addCases_right, Fin.addCases_right]
        simpa [Complex.norm_conj, Complex.conj_re] using hcs_cone (cs.get i_c) (List.get_mem cs i_c)
  have hG_prod_eval : ∀ (idx_r : List (Fin m_r)) (z : ℂ),
      ((G_c * (idx_r.map (fun i => linFactor (rs.get i))).prod).map Complex.ofRealHom).eval z =
        (c₀ : ℂ) * (∏ i_c : Fin m_c, (1 - z / cs.get i_c) * (1 - z / starRingEnd ℂ (cs.get i_c))) *
          (idx_r.map (fun i_r => 1 - z / (rs.get i_r : ℂ))).prod := fun idx_r z => by
    have hcs_eval : ((cs.map quadFactor).prod.map Complex.ofRealHom).eval z =
        ∏ i_c : Fin m_c, (1 - z / cs.get i_c) * (1 - z / starRingEnd ℂ (cs.get i_c)) := by
      have hlist_aux : ∀ l : List ℂ, (∀ μ ∈ l, 0 < μ.im) →
          ((l.map quadFactor).prod.map Complex.ofRealHom).eval z =
            (l.map (fun μ => (1 - z / μ) * (1 - z / starRingEnd ℂ μ))).prod := fun l => by
        induction l with
        | nil => intro _; simp
        | cons μ t ih =>
          intro hlt
          have hμ_ne : μ ≠ 0 := fun h0 => (hlt μ List.mem_cons_self).ne' (by simp [h0])
          rw [List.map_cons, List.prod_cons, Polynomial.map_mul, Polynomial.eval_mul,
            quadFactor_eval_complex hμ_ne, ih (fun a ha => hlt a (List.mem_cons_of_mem μ ha))]
          simp
      have hlist := hlist_aux cs hcs_im
      rw [hlist, ← Fin.prod_ofFn]
      congr 1
      conv_lhs => rw [← List.ofFn_get cs]
      rw [List.map_ofFn]
      rfl
    have hrs_eval : (((idx_r.map (fun i => linFactor (rs.get i))).prod).map Complex.ofRealHom).eval z =
        (idx_r.map (fun i_r => 1 - z / (rs.get i_r : ℂ))).prod := by
      induction idx_r with
      | nil => simp
      | cons i t ih =>
        have hr_ne : rs.get i ≠ 0 := (hrs_neg (rs.get i) (List.get_mem rs i)).ne
        rw [List.map_cons, List.prod_cons, Polynomial.map_mul, Polynomial.eval_mul,
          linFactor_eval_complex hr_ne, ih]
        simp
    dsimp only [G_c]
    rw [Polynomial.map_mul, Polynomial.eval_mul, Polynomial.map_mul, Polynomial.eval_mul,
      Polynomial.map_C, Polynomial.eval_C, hcs_eval, hrs_eval]
    rfl
  have hfull_eq_fin : ∀ z : ℂ,
      (G_full.map Complex.ofRealHom).eval z = (c₀ : ℂ) * ∏ i : Fin (m_r + (m_c + m_c)), (1 - z / ρ i) := fun z => by
    have hr_list : (rs.map linFactor).prod = ((List.finRange m_r).map (fun i => linFactor (rs.get i))).prod := by
      congr 1
      conv_lhs => rw [← List.ofFn_get rs]
      rw [List.ofFn_eq_map, List.map_map]
      rfl
    dsimp only [G_full]; rw [hr_list, hG_prod_eval (List.finRange m_r) z]
    rw [Fin.prod_univ_add, Fin.prod_univ_add, Finset.prod_mul_distrib]
    simp only [ρ, Fin.addCases_left, Fin.addCases_right]
    have hmap_r : ((List.finRange m_r).map (fun i_r => 1 - z / (rs.get i_r : ℂ))).prod =
        ∏ i_r : Fin m_r, (1 - z / (rs.get i_r : ℂ)) := by
      rw [← Fin.prod_ofFn]; congr 1
      simp [List.ofFn_eq_map]
    rw [hmap_r]; ring
  have hF8Y' : ‖(c₀ : ℂ) * ∏ i : Fin (m_r + (m_c + m_c)), (1 - ((8 * Y : ℝ) : ℂ) / ρ i)‖ ≤ c₀ * (2 : ℝ) ^ B := by
    rw [← hfull_eq_fin]; exact hF8Y
  obtain ⟨R, hR_mem, hR_ne, hR_low⟩ := tierA_subproduct_lower_bound hY hc₀ B ρ hρ_ne hρ_cone hF8Y'
  have hR_pos : 0 < R := lt_trans hY hR_mem.1
  have hthresh : (2 : ℝ) ^ B / (d : ℝ) < (16 * Real.exp 1) ^ (-(B : ℤ)) :=
    tierA_exp_threshold_lt hB hd
  let p_in : Fin m_r → Bool := fun i => |rs.get i| < R
  let idx_in : List (Fin m_r) := (List.finRange m_r).filter p_in
  let idx_out : List (Fin m_r) := (List.finRange m_r).filter (fun i => !p_in i)
  have hperm_r : (idx_out ++ idx_in).Perm (List.finRange m_r) :=
    List.perm_append_comm.trans (list_perm_filter_append_not p_in (List.finRange m_r))
  have hG_full_eq_in_out : G_full = G_c * (idx_out.map (fun i => linFactor (rs.get i))).prod *
      (idx_in.map (fun i => linFactor (rs.get i))).prod := by
    have hr_list : (rs.map linFactor).prod = ((List.finRange m_r).map (fun i => linFactor (rs.get i))).prod := by
      congr 1
      conv_lhs => rw [← List.ofFn_get rs]
      rw [List.ofFn_eq_map, List.map_map]
      rfl
    dsimp only [G_full]; rw [hr_list, (hperm_r.map _).prod_eq.symm, List.map_append, List.prod_append]
    dsimp only [G_c]; ring
  have hsub_bound : ∀ (k : ℕ) (hk : k ≤ idx_in.length),
      let l_k := idx_out ++ idx_in.take k
      let G_k := G_c * (l_k.map (fun i => linFactor (rs.get i))).prod
      G_k.coeff 0 = c₀ ∧
      (∀ m : ℕ, 0 ≤ G_k.coeff m) ∧
      (∀ z ∈ Metric.sphere (0 : ℂ) R,
        ‖((fallingJensenPoly G_k d).map Complex.ofRealHom).eval z - (G_k.map Complex.ofRealHom).eval z‖ <
          ‖(G_k.map Complex.ofRealHom).eval z‖) := fun k hk => by
    intro l_k G_k
    have hnodup_all : (idx_out ++ idx_in).Nodup := hperm_r.symm.nodup (List.nodup_finRange m_r)
    have hnodup_k : l_k.Nodup := hnodup_all.sublist ((List.append_sublist_append_left idx_out).mpr (List.take_sublist _ _))
    have hGc_nn : ∀ m : ℕ, 0 ≤ G_c.coeff m := fun m => by
      dsimp only [G_c]
      refine coeff_nonneg_mul (fun j => by simp only [Polynomial.coeff_C]; split_ifs <;> positivity)
        (fun j => list_prod_coeff_nonneg cs quadFactor (fun μ hμ => quadFactor_coeff_nonneg (hcs_cone μ hμ)) j) m
    have hGk_nn : ∀ m : ℕ, 0 ≤ G_k.coeff m := fun m =>
      coeff_nonneg_mul hGc_nn (fun j => list_prod_coeff_nonneg l_k (fun i => linFactor (rs.get i))
        (fun i _ => linFactor_coeff_nonneg (hrs_neg _ (List.get_mem _ _))) j) m
    have hGk_c0 : G_k.coeff 0 = c₀ := by
      dsimp only [G_k, G_c]
      rw [Polynomial.mul_coeff_zero, Polynomial.mul_coeff_zero, Polynomial.coeff_C_zero,
        list_prod_coeff_zero cs quadFactor (fun μ _ => quadFactor_coeff_zero μ),
        list_prod_coeff_zero l_k _ (fun i _ => linFactor_coeff_zero _), mul_one, mul_one]
    have hcompl_ge1 : (1 : ℝ) ≤ ((idx_in.drop k).map (fun i => linFactor (rs.get i))).prod.eval (2 * R) := by
      refine eval_ge_one_of_coeff_nonneg
        (list_prod_coeff_nonneg _ _ (fun i _ => linFactor_coeff_nonneg (hrs_neg _ (List.get_mem _ _))))
        (list_prod_coeff_zero _ _ (fun i _ => linFactor_coeff_zero _)) (by positivity)
    have hG_full_fac : G_full = G_k * ((idx_in.drop k).map (fun i => linFactor (rs.get i))).prod := by
      rw [hG_full_eq_in_out]
      have hsplit : idx_in = idx_in.take k ++ idx_in.drop k := (List.take_append_drop k idx_in).symm
      conv_lhs => rw [hsplit, List.map_append, List.prod_append]
      dsimp only [G_k, l_k]; rw [List.map_append, List.prod_append]; ring
    have hGk_eval_le : G_k.eval (2 * R) ≤ c₀ * (2 : ℝ) ^ B := by
      have h1 : G_k.eval (2 * R) ≤ G_full.eval (2 * R) := by
        conv_rhs => rw [hG_full_fac, Polynomial.eval_mul]
        have hnn : 0 ≤ G_k.eval (2 * R) := by
          rw [Polynomial.eval_eq_sum_range]
          exact Finset.sum_nonneg fun m _ => mul_nonneg (hGk_nn m) (by positivity)
        exact le_mul_of_one_le_right hnn hcompl_ge1
      have hfull_nn : ∀ m : ℕ, 0 ≤ G_full.coeff m := fun m => by
        dsimp only [G_full]
        exact coeff_nonneg_mul hGc_nn (fun j => list_prod_coeff_nonneg rs linFactor
          (fun r hr => linFactor_coeff_nonneg (hrs_neg r hr)) j) m
      have h2 : G_full.eval (2 * R) ≤ G_full.eval (8 * Y) :=
        eval_mono_of_coeff_nonneg hfull_nn (by positivity) (by linarith [hR_mem.2])
      have h3 : G_full.eval (8 * Y) = ‖(G_full.map Complex.ofRealHom).eval ((8 * Y : ℝ) : ℂ)‖ := by
        have hre : (G_full.map Complex.ofRealHom).eval ((8 * Y : ℝ) : ℂ) = ((G_full.eval (8 * Y) : ℝ) : ℂ) := by
          rw [Polynomial.eval_map]
          change Polynomial.eval₂ (algebraMap ℝ ℂ) (algebraMap ℝ ℂ (8 * Y)) G_full = _
          rw [← Polynomial.aeval_def, Polynomial.aeval_algebraMap_apply]
          rfl
        rw [hre, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by
          rw [Polynomial.eval_eq_sum_range]; exact Finset.sum_nonneg fun m _ => mul_nonneg (hfull_nn m) (by positivity))]
      linarith [h1, h2, h3, hF8Y]
    refine ⟨hGk_c0, hGk_nn, fun z hz => ?_⟩
    have hz_norm : ‖z‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hz
    have herr := tierA_fallingWeight_poly_diff_le hGk_nn hd_ge1 hR_pos.le hz_norm.le
    have haeval : Polynomial.aeval z G_k = (G_k.map Complex.ofRealHom).eval z := by
      rw [Polynomial.aeval_def, Polynomial.eval_map]; rfl
    rw [← fallingJensenPoly_eval_complex G_k hd_ge1 z, haeval] at herr
    have herr_lt : ‖((fallingJensenPoly G_k d).map Complex.ofRealHom).eval z - (G_k.map Complex.ofRealHom).eval z‖ <
        c₀ * (16 * Real.exp 1) ^ (-(B : ℤ)) := by
      have h1 : G_k.eval (2 * R) / (d : ℝ) ≤ (c₀ * (2 : ℝ) ^ B) / (d : ℝ) :=
        div_le_div_of_nonneg_right hGk_eval_le (by positivity)
      have h2 : (c₀ * (2 : ℝ) ^ B) / (d : ℝ) = c₀ * ((2 : ℝ) ^ B / (d : ℝ)) := by ring
      have h3 : c₀ * ((2 : ℝ) ^ B / (d : ℝ)) < c₀ * (16 * Real.exp 1) ^ (-(B : ℤ)) :=
        mul_lt_mul_of_pos_left hthresh hc₀
      exact lt_of_le_of_lt (herr.trans h1 |>.trans_eq h2) h3
    let J_r : Finset (Fin m_r) := l_k.toFinset
    let J_c : Finset (Fin (m_c + m_c)) := Finset.univ
    let J : Finset (Fin (m_r + (m_c + m_c))) :=
      J_r.map (Fin.castAddEmb (m_c + m_c)) ∪ J_c.map (Fin.natAddEmb m_r)
    have hdisj : Disjoint (J_r.map (Fin.castAddEmb (m_c + m_c))) (J_c.map (Fin.natAddEmb m_r)) :=
      Finset.disjoint_left.mpr fun x hx1 hx2 => by
        obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx1
        obtain ⟨b, _, hb⟩ := Finset.mem_map.mp hx2
        have := congrArg Fin.val hb
        change m_r + b.1 = a.1 at this
        have ha := a.isLt; lia
    have hJ_eval : (G_k.map Complex.ofRealHom).eval z = (c₀ : ℂ) * ∏ i ∈ J, (1 - z / ρ i) := by
      rw [hG_prod_eval l_k z, Finset.prod_union hdisj, Finset.prod_map, Finset.prod_map]
      have hprod_r : (l_k.map (fun i_r => 1 - z / (rs.get i_r : ℂ))).prod =
          ∏ x ∈ J_r, (1 - z / ρ (Fin.castAddEmb (m_c + m_c) x)) := by
        rw [list_nodup_prod_toFinset (fun i_r => 1 - z / (rs.get i_r : ℂ)) l_k hnodup_k]
        refine Finset.prod_congr rfl fun x _ => ?_
        have hx : ρ ((Fin.castAddEmb (m_c + m_c)) x) = (rs.get x : ℂ) := by
          dsimp only [ρ]
          rw [show (Fin.castAddEmb (m_c + m_c)) x = Fin.castAdd (m_c + m_c) x from rfl, Fin.addCases_left]
        rw [hx]
      have hprod_c : (∏ i_c : Fin m_c, (1 - z / cs.get i_c) * (1 - z / starRingEnd ℂ (cs.get i_c))) =
          ∏ x ∈ J_c, (1 - z / ρ (Fin.natAddEmb m_r x)) := by
        dsimp only [J_c]
        rw [Fin.prod_univ_add, Finset.prod_mul_distrib]
        refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ => ?_) (Finset.prod_congr rfl fun i _ => ?_)
        · have hx : ρ ((Fin.natAddEmb m_r) (Fin.castAdd m_c i)) = cs.get i := by
            dsimp only [ρ]
            rw [show (Fin.natAddEmb m_r) (Fin.castAdd m_c i) = Fin.natAdd m_r (Fin.castAdd m_c i) from rfl,
              Fin.addCases_right, Fin.addCases_left]
          rw [hx]
        · have hx : ρ ((Fin.natAddEmb m_r) (Fin.natAdd m_c i)) = starRingEnd ℂ (cs.get i) := by
            dsimp only [ρ]
            rw [show (Fin.natAddEmb m_r) (Fin.natAdd m_c i) = Fin.natAdd m_r (Fin.natAdd m_c i) from rfl,
              Fin.addCases_right, Fin.addCases_right]
          rw [hx]
      rw [hprod_r, hprod_c]; ring
    have hlow := hR_low J z hz
    rw [← hJ_eval] at hlow
    exact lt_of_lt_of_le herr_lt hlow
  have hind : ∀ (k : ℕ) (hk : k ≤ idx_in.length),
      k ≤ rootsInNegR (fallingJensenPoly (G_c * ((idx_out ++ idx_in.take k).map (fun i => linFactor (rs.get i))).prod) d) R := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have hk_lt : k < idx_in.length := Nat.lt_of_succ_le hk
      have ih' := ih (Nat.le_of_lt hk_lt)
      set G_prev := G_c * ((idx_out ++ idx_in.take k).map (fun i => linFactor (rs.get i))).prod
      let r_k : ℝ := rs.get (idx_in.get ⟨k, hk_lt⟩)
      have hrk_neg : r_k < 0 := hrs_neg _ (List.get_mem _ _)
      have hrk_lt : |r_k| < R := of_decide_eq_true (List.mem_filter.mp (List.get_mem idx_in ⟨k, hk_lt⟩)).2
      have htake : idx_in.take (k + 1) = idx_in.take k ++ [idx_in.get ⟨k, hk_lt⟩] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hk_lt, Option.toList_some]; rfl
      have hGnext_eq : G_c * ((idx_out ++ idx_in.take (k + 1)).map (fun i => linFactor (rs.get i))).prod =
          linFactor r_k * G_prev := by
        rw [htake, ← List.append_assoc, List.map_append, List.prod_append]
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        dsimp only [G_prev, r_k]; ring
      obtain ⟨hprev_c0, _, hprev_bd⟩ := hsub_bound k (Nat.le_of_lt hk_lt)
      obtain ⟨_, _, hnext_bd⟩ := hsub_bound (k + 1) hk
      have hnegR_mem : ((-R : ℝ) : ℂ) ∈ Metric.sphere (0 : ℂ) R := by
        rw [Metric.mem_sphere, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_neg,
          abs_of_pos hR_pos]
      have hstep := tierA_linFactor_real_root_step (by rw [hprev_c0]; exact hc₀.ne') hrk_neg hrk_lt hd_ge1
        (hprev_bd ((-R : ℝ) : ℂ) hnegR_mem)
        (by rw [← hGnext_eq]; exact hnext_bd ((-R : ℝ) : ℂ) hnegR_mem)
      rw [← hGnext_eq] at hstep
      exact le_trans (Nat.succ_le_succ ih') hstep
  have hreal_lb : idx_in.length ≤ rootsInNegR (fallingJensenPoly G_full d) R := by
    have hfull_take : G_c * ((idx_out ++ idx_in.take idx_in.length).map (fun i => linFactor (rs.get i))).prod = G_full := by
      rw [List.take_length, hG_full_eq_in_out, List.map_append, List.prod_append]; ring
    have h1 := hind idx_in.length le_rfl
    rw [hfull_take] at h1
    exact h1
  obtain ⟨hfull_c0, _, hfull_bd⟩ := hsub_bound idx_in.length le_rfl
  have hfull_take : G_c * ((idx_out ++ idx_in.take idx_in.length).map (fun i => linFactor (rs.get i))).prod = G_full := by
    rw [List.take_length, hG_full_eq_in_out, List.map_append, List.prod_append]; ring
  rw [hfull_take] at hfull_c0 hfull_bd
  have hGfull_ne : G_full ≠ 0 := fun h0 => by rw [h0, Polynomial.coeff_zero] at hfull_c0; exact hc₀.ne' hfull_c0.symm
  have hH_ne : fallingJensenPoly G_full d ≠ 0 := fallingJensenPoly_ne_zero (by rw [hfull_c0]; exact hc₀.ne') hd_ge1
  have hrouche := (rouche_poly_ball_zeroCount_eq (Polynomial.map_ne_zero hGfull_ne)
    (Polynomial.map_ne_zero hH_ne) hR_pos hfull_bd).2.symm
  have hcs_roots : ((cs.map quadFactor).prod.map Complex.ofRealHom).roots =
      (cs.flatMap (fun μ => [μ, starRingEnd ℂ μ]) : Multiset ℂ) := by
    have hcs_aux : ∀ l : List ℂ, (∀ μ ∈ l, 0 < μ.im) →
        ((l.map quadFactor).prod.map Complex.ofRealHom).roots =
          (l.flatMap (fun μ => [μ, starRingEnd ℂ μ]) : Multiset ℂ) := fun l => by
      induction l with
      | nil => intro _; simp
      | cons μ t ih =>
        intro hlt
        have hμ_ne : μ ≠ 0 := fun h0 => (hlt μ List.mem_cons_self).ne' (by simp [h0])
        have hq_ne : (quadFactor μ).map Complex.ofRealHom ≠ 0 := fun h0 => by
          have h1 := congrArg (fun T : ℂ[X] => T.eval 0) h0
          simp [quadFactor] at h1
        have ht_ne : ((t.map quadFactor).prod).map Complex.ofRealHom ≠ 0 := fun h0 => by
          have h1 := congrArg (fun T : ℂ[X] => T.eval 0) h0
          have hc0t : (t.map quadFactor).prod.coeff 0 = 1 :=
            list_prod_coeff_zero t quadFactor (fun a _ => quadFactor_coeff_zero a)
          simp [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map, hc0t] at h1
        rw [List.map_cons, List.prod_cons, Polynomial.map_mul, Polynomial.roots_mul (mul_ne_zero hq_ne ht_ne),
          quadFactor_roots_complex hμ_ne, ih (fun a ha => hlt a (List.mem_cons_of_mem μ ha))]
        have hpair : ({μ, starRingEnd ℂ μ} : Multiset ℂ) = ↑[μ, starRingEnd ℂ μ] := by
          simp only [Multiset.insert_eq_cons]; rfl
        rw [hpair, Multiset.coe_add, List.flatMap_cons]
    exact hcs_aux cs hcs_im
  have hrs_roots : ((rs.map linFactor).prod.map Complex.ofRealHom).roots =
      (rs.map (Complex.ofReal : ℝ → ℂ) : Multiset ℂ) := by
    have hrs_aux : ∀ l : List ℝ, (∀ r ∈ l, r < 0) →
        ((l.map linFactor).prod.map Complex.ofRealHom).roots =
          (l.map (Complex.ofReal : ℝ → ℂ) : Multiset ℂ) := fun l => by
      induction l with
      | nil => intro _; simp
      | cons r t ih =>
        intro hlt
        have hr_ne : r ≠ 0 := (hlt r List.mem_cons_self).ne
        have hl_ne : (linFactor r).map Complex.ofRealHom ≠ 0 := fun h0 => by
          have h1 := congrArg (fun T : ℂ[X] => T.eval 0) h0
          simp [linFactor] at h1
        have ht_ne : ((t.map linFactor).prod).map Complex.ofRealHom ≠ 0 := fun h0 => by
          have h1 := congrArg (fun T : ℂ[X] => T.eval 0) h0
          have hc0t : (t.map linFactor).prod.coeff 0 = 1 :=
            list_prod_coeff_zero t linFactor (fun a _ => linFactor_coeff_zero a)
          simp [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map, hc0t] at h1
        rw [List.map_cons, List.prod_cons, Polynomial.map_mul, Polynomial.roots_mul (mul_ne_zero hl_ne ht_ne),
          linFactor_roots_complex hr_ne, ih (fun a ha => hlt a (List.mem_cons_of_mem r ha)),
          ← Multiset.coe_singleton, Multiset.coe_add, List.map_cons]
        rfl
    exact hrs_aux rs hrs_neg
  have hGfull_roots : (G_full.map Complex.ofRealHom).roots =
      (cs.flatMap (fun μ => [μ, starRingEnd ℂ μ]) : Multiset ℂ) + (rs.map (Complex.ofReal : ℝ → ℂ) : Multiset ℂ) := by
    have hGc_ne : G_c.map Complex.ofRealHom ≠ 0 := fun h0 => by
      have h1 := congrArg (fun T : ℂ[X] => T.coeff 0) h0
      have hc0c : (cs.map quadFactor).prod.coeff 0 = 1 :=
        list_prod_coeff_zero cs quadFactor (fun a _ => quadFactor_coeff_zero a)
      simp [G_c, hc0c] at h1; exact hc₀.ne' h1
    have hrl_ne : (rs.map linFactor).prod.map Complex.ofRealHom ≠ 0 := fun h0 => by
      have h1 := congrArg (fun T : ℂ[X] => T.coeff 0) h0
      have hc0r : (rs.map linFactor).prod.coeff 0 = 1 :=
        list_prod_coeff_zero rs linFactor (fun a _ => linFactor_coeff_zero a)
      simp [hc0r] at h1
    have hc_hom : Complex.ofRealHom c₀ = (c₀ : ℂ) := rfl
    dsimp only [G_full, G_c]
    rw [Polynomial.map_mul, Polynomial.roots_mul (mul_ne_zero hGc_ne hrl_ne),
      Polynomial.map_mul, Polynomial.map_C, hc_hom,
      Polynomial.roots_C_mul _ (Complex.ofReal_ne_zero.mpr hc₀.ne'),
      hcs_roots, hrs_roots]
  have hdisk_full : polyDiskZeroCount (G_full.map Complex.ofRealHom) 0 R =
      nonrealDiskCount G_full R + idx_in.length := by
    unfold polyDiskZeroCount nonrealDiskCount
    have hr_ball_eq : ((rs.map (Complex.ofReal : ℝ → ℂ) : Multiset ℂ).filter (· ∈ Metric.ball (0 : ℂ) R)).card =
        idx_in.length := by
      have h1 : ∀ l : List ℝ, ((l.map (Complex.ofReal : ℝ → ℂ) : Multiset ℂ).filter (· ∈ Metric.ball (0 : ℂ) R)).card =
          (l.filter (fun r => |r| < R)).length := fun l => by
        induction l with
        | nil => simp
        | cons r t ih =>
          rw [List.map_cons, ← Multiset.cons_coe, Multiset.filter_cons, List.filter_cons]
          by_cases hrt : (r : ℂ) ∈ Metric.ball (0 : ℂ) R
          · have hrt' : |r| < R := by
              simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] using hrt
            have hdec := decide_eq_true hrt'
            simp only [hrt, hdec, ↓reduceIte, Multiset.card_add, Multiset.card_singleton, List.length_cons, ih]
            ring
          · have hrt' : ¬ |r| < R := by
              simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] using hrt
            have hdec := decide_eq_false hrt'
            simp only [hrt, hdec, Bool.false_eq_true, ↓reduceIte, zero_add, ih]
      rw [h1 rs]
      have hfilt : rs.filter (fun r => |r| < R) = idx_in.map rs.get := by
        dsimp only [idx_in, p_in]
        conv_lhs => rw [← List.ofFn_get rs, List.ofFn_eq_map, List.filter_map]
        rfl
      rw [hfilt, List.length_map]
    have hcs_real0 : ((cs.flatMap (fun μ => [μ, starRingEnd ℂ μ]) : Multiset ℂ).filter
        (fun z => z ∈ Metric.ball (0 : ℂ) R ∧ z.im = 0)).card = 0 := by
      rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
      intro z hz hbad
      rw [Multiset.mem_coe, List.mem_flatMap] at hz
      obtain ⟨μ, hμ, hmem⟩ := hz
      have hμ_im := hcs_im μ hμ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · exact hμ_im.ne' hbad.2
      · simp at hbad; exact hμ_im.ne' hbad.2
    have hrs_nonreal0 : ((rs.map (Complex.ofReal : ℝ → ℂ) : Multiset ℂ).filter
        (fun z => z ∈ Metric.ball (0 : ℂ) R ∧ z.im ≠ 0)).card = 0 := by
      rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
      intro z hz hbad
      rw [Multiset.mem_coe, List.mem_map] at hz
      obtain ⟨a, _, haz⟩ := hz
      exact hbad.2 (by rw [← haz, Complex.ofReal_im])
    rw [hGfull_roots, Multiset.filter_add, Multiset.card_add, Multiset.filter_add, Multiset.card_add,
      hrs_nonreal0, add_zero, hr_ball_eq]
    congr 1
    have hpart := congrArg Multiset.card (Multiset.filter_add_not (fun z : ℂ => z.im ≠ 0)
        ((cs.flatMap (fun μ => [μ, starRingEnd ℂ μ]) : Multiset ℂ).filter (· ∈ Metric.ball (0 : ℂ) R)))
    rw [Multiset.card_add, Multiset.filter_filter, Multiset.filter_filter] at hpart
    have hreal_part : (Multiset.filter (fun a => ¬a.im ≠ 0 ∧ a ∈ Metric.ball (0 : ℂ) R)
        ↑(cs.flatMap fun μ => [μ, (starRingEnd ℂ) μ])).card = 0 := by
      rw [Multiset.filter_congr fun _ _ => by rw [not_not, and_comm]]
      exact hcs_real0
    rw [hreal_part, add_zero] at hpart
    rw [← hpart]
    exact congrArg Multiset.card (Multiset.filter_congr fun _ _ => and_comm)
  have hH_split : nonrealDiskCount (fallingJensenPoly G_full d) R +
      rootsInNegR (fallingJensenPoly G_full d) R ≤
      polyDiskZeroCount ((fallingJensenPoly G_full d).map Complex.ofRealHom) 0 R := by
    let HC := (fallingJensenPoly G_full d).map Complex.ofRealHom
    have hsplit : polyDiskZeroCount HC 0 R =
        nonrealDiskCount (fallingJensenPoly G_full d) R +
        (HC.roots.filter (fun z : ℂ => z ∈ Metric.ball (0 : ℂ) R ∧ z.im = 0)).card := by
      unfold polyDiskZeroCount nonrealDiskCount
      have h := congrArg Multiset.card (Multiset.filter_add_not (fun z : ℂ => z.im ≠ 0)
        (HC.roots.filter (· ∈ Metric.ball (0 : ℂ) R)))
      rw [Multiset.card_add, Multiset.filter_filter, Multiset.filter_filter] at h
      have h1 : HC.roots.filter (fun a => a.im ≠ 0 ∧ a ∈ Metric.ball (0 : ℂ) R) =
          HC.roots.filter (fun z => z ∈ Metric.ball (0 : ℂ) R ∧ z.im ≠ 0) :=
        Multiset.filter_congr fun _ _ => and_comm
      have h2 : HC.roots.filter (fun a => ¬a.im ≠ 0 ∧ a ∈ Metric.ball (0 : ℂ) R) =
          HC.roots.filter (fun z => z ∈ Metric.ball (0 : ℂ) R ∧ z.im = 0) :=
        Multiset.filter_congr fun _ _ => by rw [not_not, and_comm]
      rw [h1, h2] at h
      exact h.symm
    rw [hsplit]
    refine Nat.add_le_add_left ?_ _
    have hsub : ((fallingJensenPoly G_full d).roots.filter (fun x => -R < x ∧ x < 0)).map Complex.ofRealHom ≤
        HC.roots.filter (fun z : ℂ => z ∈ Metric.ball (0 : ℂ) R ∧ z.im = 0) := by
      have hmap_filt : (Multiset.filter (fun x : ℝ => -R < x ∧ x < 0) (fallingJensenPoly G_full d).roots).map
            Complex.ofRealHom =
          ((fallingJensenPoly G_full d).roots.map Complex.ofRealHom).filter
            (fun z : ℂ => -R < z.re ∧ z.re < 0) := by
        rw [Multiset.filter_map]; rfl
      rw [hmap_filt, ← Polynomial.filter_roots_map_range_eq_map_roots Complex.ofRealHom.injective
          (fallingJensenPoly G_full d), Multiset.filter_filter]
      refine multiset_filter_le_filter_of_imp _ _ HC.roots fun z hz => ?_
      obtain ⟨x, rfl⟩ := hz.2
      have hxb : -R < x ∧ x < 0 := by simpa using hz.1
      exact ⟨by simpa [Metric.mem_ball, dist_zero_right, abs_lt] using ⟨hxb.1, lt_trans hxb.2 hR_pos⟩,
        Complex.ofReal_im x⟩
    have hcard := Multiset.card_le_card hsub
    rw [Multiset.card_map] at hcard
    exact hcard
  have hY_le_R : nonrealClosedBallCount (fallingJensenPoly G_full d) Y ≤
      nonrealDiskCount (fallingJensenPoly G_full d) R := by
    unfold nonrealClosedBallCount nonrealDiskCount
    refine Multiset.card_le_card (multiset_filter_le_filter_of_imp _ _ _ fun z hz => ?_)
    have hz_ball : z ∈ Metric.ball (0 : ℂ) R := lt_of_le_of_lt (by simpa [Metric.mem_closedBall, dist_zero_right] using hz.1) hR_mem.1
    exact ⟨hz_ball, hz.2⟩
  have hR_le_2Y : nonrealDiskCount G_full R ≤ nonrealDiskCount G_full (2 * Y) := by
    unfold nonrealDiskCount
    refine Multiset.card_le_card (multiset_filter_le_filter_of_imp _ _ _ fun z hz => ?_)
    have hz_ball : z ∈ Metric.ball (0 : ℂ) (2 * Y) := lt_trans (by simpa [Metric.mem_ball, dist_zero_right] using hz.1) hR_mem.2
    exact ⟨hz_ball, hz.2⟩
  have hfin : nonrealDiskCount (fallingJensenPoly G_full d) R ≤ nonrealDiskCount G_full R := by
    lia
  exact hY_le_R.trans (hfin.trans hR_le_2Y)

end

#print axioms tierA_linFactor_real_root_step
#print axioms tierA_growingDisk_nonreal_le

end ExactFlickerTheorem.RiemannHypothesis.Research.TierAGrowingDiskComparisonPrelims

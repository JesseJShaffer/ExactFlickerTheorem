module

public import RiemannHypothesis.Research.EulerLaguerreDifferentialMultipliers
public import RiemannHypothesis.Research.PolyaSchurMultipliersAndRow0GlobalEngine
public import RiemannHypothesis.Research.PolarDerivAndSzegoEngine
public import RiemannHypothesis.Research.MaloSchurPolyaMultipliersEngine

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.LaguerreSimpleRootsAndTuranEngine

open Complex Real Polynomial MeasureTheory Filter Set Topology Metric
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.CenteredAbsorberAndHermitePoulainOperators
open ExactFlickerTheorem.RiemannHypothesis.Research.EulerLaguerreDifferentialMultipliers
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaSchurMultipliersAndRow0GlobalEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.PolarDerivAndSzegoEngine

@[expose] public section

/-!
# `GRH35` (Lane S4 Part 3): Strict Laguerre `L_1`, Higher Turán/Newton/`H_2` & Simple-Root Openness

Supporting engine for `MaloSchurInterlacingAndHigherTuranRow0Engine`:
1. `laguerreL1`, `laguerreL1_mul`, `laguerreL1_nonneg_of_hyperbolic`, and
   `laguerreL1_strict_pos_of_simpleRealRoots` (global `0 < L_1(P)(x)` + log-derivative formula);
2. `hasSimpleRealRoots_shift`, `hasSimpleRealRoots_derivative`, `hasSimpleRealRoots_iterate_derivative`,
   `hasSimpleRealRoots_reverse`, `quadratic_strict_discriminant_of_simpleRealRoots`;
3. `simpleRealRoots_top_hermiteH2_strict`, `simpleRealRoots_turan_hankel2_necessity`, and
   `heatFlowStep_hermiteH2_lift`;
4. `hasSimpleRealRoots_add_sub_C_small`, `hasSimpleRealRoots_of_add_sub_C_hyperbolic`, and
   the unified closure theorem `linearOp_preserves_simpleRealRoots_and_laguerreL1`.
-/

-- ============================================================================
-- SECTION 1: LAGUERRE INEQUALITY `L_1(P) = (P')^2 - P P''` & LOG DERIVATIVE
-- ============================================================================

/-- Laguerre differential expression `L_1(P) = (P')^2 - P * P''`. -/
noncomputable def laguerreL1 (P : Polynomial ℝ) : Polynomial ℝ :=
  P.derivative ^ 2 - P * P.derivative.derivative

theorem laguerreL1_mul (A B : Polynomial ℝ) :
    laguerreL1 (A * B) = laguerreL1 A * B ^ 2 + A ^ 2 * laguerreL1 B := by
  unfold laguerreL1; simp only [Polynomial.derivative_mul, Polynomial.derivative_add]; ring

theorem laguerreL1_X_sub_C (a : ℝ) : laguerreL1 (Polynomial.X - Polynomial.C a) = 1 := by
  unfold laguerreL1; simp

theorem laguerreL1_C (c : ℝ) : laguerreL1 (Polynomial.C c) = 0 := by
  unfold laguerreL1; simp

theorem laguerreL1_nonneg_of_hyperbolic {P : Polynomial ℝ} (hP : IsHyperbolicRealPoly P) (x : ℝ) :
    0 ≤ (laguerreL1 P).eval x := by
  have hspl := real_splits_of_hyperbolic hP
  have hms : ∀ (c : ℝ) (s : Multiset ℝ),
      0 ≤ (laguerreL1 (Polynomial.C c * (s.map (fun r => Polynomial.X - Polynomial.C r)).prod)).eval x := by
    intro c s; induction s using Multiset.induction_on with
    | empty => simp [laguerreL1_C]
    | @cons a t ih =>
      have hfac : Polynomial.C c * ((a ::ₘ t).map (fun r => Polynomial.X - Polynomial.C r)).prod =
          (Polynomial.X - Polynomial.C a) * (Polynomial.C c * (t.map (fun r => Polynomial.X - Polynomial.C r)).prod) := by
        simp only [Multiset.map_cons, Multiset.prod_cons]; ring
      rw [hfac, laguerreL1_mul, laguerreL1_X_sub_C, one_mul, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_pow]
      exact add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) ih)
  nth_rw 1 [hspl.eq_prod_roots]; exact hms P.leadingCoeff P.roots

theorem comp_X_add_C_hyperbolic {P : Polynomial ℝ} (t : ℝ) (hP : IsHyperbolicRealPoly P) :
    IsHyperbolicRealPoly (P.comp (Polynomial.X + Polynomial.C t)) := by
  intro z hz
  rw [Polynomial.aeval_comp, map_add, Polynomial.aeval_X, Polynomial.aeval_C,
    Algebra.algebraMap_eq_smul_one, Complex.real_smul, mul_one] at hz
  have him := hP (z + (t : ℂ)) hz
  simpa only [Complex.add_im, Complex.ofReal_im, add_zero] using him

private theorem simpleRealRoots_mem_roots_prod {P : Polynomial ℝ} (hP0 : P ≠ 0) {r : ℕ → ℝ}
    (hrmono : ∀ i j : ℕ, i < j → j < P.natDegree → r i < r j)
    (hreval : ∀ i : ℕ, i < P.natDegree → P.eval (r i) = 0) :
    Set.InjOn r (Finset.range P.natDegree) ∧
    ((Finset.range P.natDegree).image r).val = P.roots ∧
    P = Polynomial.C P.leadingCoeff * ∏ i ∈ Finset.range P.natDegree, (Polynomial.X - Polynomial.C (r i)) := by
  have hinj : Set.InjOn r (Finset.range P.natDegree) := fun i₁ hi₁ i₂ hi₂ heq => by
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · exact absurd heq (hrmono i₁ i₂ hlt (Finset.mem_range.mp hi₂)).ne
    · rfl
    · exact absurd heq.symm (hrmono i₂ i₁ hgt (Finset.mem_range.mp hi₁)).ne
  let S : Finset ℝ := (Finset.range P.natDegree).image r
  have hScard : S.card = P.natDegree := by dsimp only [S]; rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hle : S.val ≤ P.roots := Multiset.le_iff_count.mpr fun x => by
    by_cases hx : x ∈ S
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      have h1 : S.val.count (r i) ≤ 1 := Multiset.nodup_iff_count_le_one.mp S.nodup (r i)
      have h2 : 1 ≤ P.roots.count (r i) := Multiset.count_pos.mpr ((Polynomial.mem_roots hP0).mpr (hreval i (Finset.mem_range.mp hi)))
      linarith
    · rw [Multiset.count_eq_zero.mpr (mt Finset.mem_def.mpr hx)]; exact Nat.zero_le _
  have hroots_eq : S.val = P.roots :=
    Multiset.eq_of_le_of_card_le hle (by rw [← Finset.card_def, hScard]; exact Polynomial.card_roots' P)
  have hcard : P.roots.card = P.natDegree := by rw [← hroots_eq, ← Finset.card_def, hScard]
  have hspl : P.Splits := Polynomial.splits_iff_card_roots.mpr hcard
  have hprod : P = Polynomial.C P.leadingCoeff * ∏ i ∈ Finset.range P.natDegree, (Polynomial.X - Polynomial.C (r i)) := by
    nth_rw 1 [hspl.eq_prod_roots]; rw [← hroots_eq]
    change Polynomial.C P.leadingCoeff * (S.val.map _).prod = _; rw [← Finset.prod_eq_multiset_prod]
    dsimp only [S]; rw [Finset.prod_image fun i₁ hi₁ i₂ hi₂ => hinj hi₁ hi₂]
  exact ⟨hinj, hroots_eq, hprod⟩

theorem hasSimpleRealRoots_of_finset_card {Q : Polynomial ℝ} (hQ0 : Q ≠ 0) {S : Finset ℝ}
    (hScard : S.card = Q.natDegree) (hSroot : ∀ x ∈ S, Q.eval x = 0) :
    HasSimpleRealRoots Q := by
  let e := S.orderEmbOfFin hScard
  refine ⟨hQ0, fun i => if h : i < Q.natDegree then e ⟨i, h⟩ else 0, fun i j hij hj => ?_, fun i hi => ?_⟩
  · have hi : i < Q.natDegree := lt_trans hij hj
    simp only [hi, hj, ↓reduceDIte]; exact e.strictMono (Fin.mk_lt_mk.mpr hij)
  · simp only [hi, ↓reduceDIte]; exact hSroot _ (Finset.orderEmbOfFin_mem S hScard ⟨i, hi⟩)

private theorem laguerreL1_prod_eval_eq (c : ℝ) (T : Finset ℝ) (x : ℝ) :
    (laguerreL1 (Polynomial.C c * ∏ a ∈ T, (Polynomial.X - Polynomial.C a))).eval x =
      c ^ 2 * ∑ a ∈ T, ∏ b ∈ T.erase a, (x - b) ^ 2 := by
  induction T using Finset.induction_on with
  | empty => simp [laguerreL1_C]
  | @insert a T ha ih =>
    set Q := Polynomial.C c * ∏ b ∈ T, (Polynomial.X - Polynomial.C b)
    have hfac : Polynomial.C c * ∏ b ∈ insert a T, (Polynomial.X - Polynomial.C b) =
        (Polynomial.X - Polynomial.C a) * Q := by rw [Finset.prod_insert ha]; dsimp only [Q]; ring
    rw [hfac, laguerreL1_mul, laguerreL1_X_sub_C, one_mul, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_pow, ih]
    have hQsq : (Q.eval x) ^ 2 = c ^ 2 * ∏ b ∈ T, (x - b) ^ 2 := by
      dsimp only [Q]; rw [Polynomial.eval_mul, Polynomial.eval_C, mul_pow, Polynomial.eval_prod, ← Finset.prod_pow]
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have hrhs : ∑ j ∈ insert a T, ∏ u ∈ (insert a T).erase j, (x - u) ^ 2 =
        (∏ b ∈ T, (x - b) ^ 2) + (x - a) ^ 2 * ∑ j ∈ T, ∏ u ∈ T.erase j, (x - u) ^ 2 := by
      rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun j hj => ?_
      have hja : j ≠ a := fun heq => ha (heq ▸ hj)
      have her : (insert a T).erase j = insert a (T.erase j) := by
        ext u; simp only [Finset.mem_erase, Finset.mem_insert]
        constructor
        · rintro ⟨huj, rfl | huT⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨huj, huT⟩
        · rintro (rfl | ⟨huj, huT⟩)
          · exact ⟨hja.symm, Or.inl rfl⟩
          · exact ⟨huj, Or.inr huT⟩
      have ha_not : a ∉ T.erase j := fun h => ha (Finset.mem_of_mem_erase h)
      rw [her, Finset.prod_insert ha_not]
    rw [hQsq, hrhs, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]; ring

/-- **Universal All-Degree Strict Laguerre Positivity & Log-Derivative Theorem:** -/
theorem laguerreL1_strict_pos_of_simpleRealRoots {P : Polynomial ℝ} (hsr : HasSimpleRealRoots P)
    (hdeg : 1 ≤ P.natDegree) :
    (∀ x : ℝ, 0 < (laguerreL1 P).eval x) ∧
    (∀ r : ℕ → ℝ, (∀ i j : ℕ, i < j → j < P.natDegree → r i < r j) →
      (∀ i : ℕ, i < P.natDegree → P.eval (r i) = 0) →
      (∀ x : ℝ, P.eval x ≠ 0 →
        (laguerreL1 P).eval x / (P.eval x) ^ 2 =
          ∑ i ∈ Finset.range P.natDegree, 1 / (x - r i) ^ 2) ∧
      (∀ i : ℕ, i < P.natDegree →
        (laguerreL1 P).eval (r i) = (P.derivative.eval (r i)) ^ 2 ∧
        0 < (P.derivative.eval (r i)) ^ 2)) := by
  have hP0 := hsr.1
  have hlc0 : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
  have hpos_core : ∀ r : ℕ → ℝ, (∀ i j : ℕ, i < j → j < P.natDegree → r i < r j) →
      (∀ i : ℕ, i < P.natDegree → P.eval (r i) = 0) →
      (∀ x : ℝ, 0 < (laguerreL1 P).eval x) ∧
      (∀ x : ℝ, P.eval x ≠ 0 →
        (laguerreL1 P).eval x / (P.eval x) ^ 2 = ∑ i ∈ Finset.range P.natDegree, 1 / (x - r i) ^ 2) := by
    intro r hrmono hreval
    obtain ⟨hinj, hS_eq, hP_range⟩ := simpleRealRoots_mem_roots_prod hP0 hrmono hreval
    let S : Finset ℝ := (Finset.range P.natDegree).image r
    have hP_S : P = Polynomial.C P.leadingCoeff * ∏ a ∈ S, (Polynomial.X - Polynomial.C a) := by
      nth_rw 1 [hP_range]; dsimp only [S]; rw [Finset.prod_image (fun i₁ hi₁ i₂ hi₂ => hinj hi₁ hi₂)]
    have hScard : S.card = P.natDegree := by dsimp only [S]; rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    have hpos : ∀ x : ℝ, 0 < (laguerreL1 P).eval x := fun x => by
      nth_rw 1 [hP_S]; rw [laguerreL1_prod_eval_eq]
      have hnn : ∀ a ∈ S, 0 ≤ ∏ b ∈ S.erase a, (x - b) ^ 2 := fun a _ => Finset.prod_nonneg fun b _ => sq_nonneg _
      have hsum_pos : 0 < ∑ a ∈ S, ∏ b ∈ S.erase a, (x - b) ^ 2 := by
        by_cases hxS : x ∈ S
        · refine lt_of_lt_of_le (Finset.prod_pos fun b hb => ?_) (Finset.single_le_sum hnn hxS)
          exact sq_pos_iff.mpr (sub_ne_zero.mpr (Finset.ne_of_mem_erase hb).symm)
        · obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (hScard.symm ▸ hdeg)
          refine lt_of_lt_of_le (Finset.prod_pos fun b hb => ?_) (Finset.single_le_sum hnn ha₀)
          exact sq_pos_iff.mpr (sub_ne_zero.mpr fun heq => hxS (heq ▸ Finset.mem_of_mem_erase hb))
      exact mul_pos (sq_pos_iff.mpr hlc0) hsum_pos
    refine ⟨hpos, fun x hx => ?_⟩
    nth_rw 1 2 [hP_S]
    rw [laguerreL1_prod_eval_eq, Polynomial.eval_mul, Polynomial.eval_C, mul_pow, Polynomial.eval_prod, ← Finset.prod_pow]
    have hP_sq : (P.leadingCoeff ^ 2 * ∏ a ∈ S, (Polynomial.eval x (Polynomial.X - Polynomial.C a)) ^ 2) =
        P.leadingCoeff ^ 2 * ∏ a ∈ S, (x - a) ^ 2 := by
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have hprod_ne : ∏ a ∈ S, (x - a) ^ 2 ≠ 0 := by
      have hx' := hx; nth_rw 1 [hP_S] at hx'
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod] at hx'
      intro h0; apply hx'; rw [Finset.prod_eq_zero_iff] at h0
      obtain ⟨a, ha, ha0⟩ := h0; rw [sq_eq_zero_iff] at ha0
      exact mul_eq_zero_of_right _ (Finset.prod_eq_zero ha (by simp [ha0]))
    rw [hP_sq, mul_div_mul_left _ _ (sq_pos_iff.mpr hlc0).ne', Finset.sum_div,
      show ∑ i ∈ Finset.range P.natDegree, 1 / (x - r i) ^ 2 = ∑ a ∈ S, 1 / (x - a) ^ 2 from by
        dsimp only [S]; rw [Finset.sum_image (fun i₁ hi₁ i₂ hi₂ => hinj hi₁ hi₂)]]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hsplit : ∏ b ∈ S, (x - b) ^ 2 = (x - a) ^ 2 * ∏ b ∈ S.erase a, (x - b) ^ 2 :=
      (Finset.mul_prod_erase S (fun b => (x - b) ^ 2) ha).symm
    have her_ne : ∏ b ∈ S.erase a, (x - b) ^ 2 ≠ 0 := fun h0 => hprod_ne (by rw [hsplit, h0, mul_zero])
    have hxa_ne : (x - a) ^ 2 ≠ 0 := fun h0 => hprod_ne (by rw [hsplit, h0, zero_mul])
    rw [hsplit]; field_simp [her_ne, hxa_ne]
  obtain ⟨_, r₀, hrmono₀, hreval₀⟩ := hsr
  have hpos := (hpos_core r₀ hrmono₀ hreval₀).1
  refine ⟨hpos, fun r hrmono hreval => ⟨(hpos_core r hrmono hreval).2, fun i hi => ?_⟩⟩
  have hval : (laguerreL1 P).eval (r i) = (P.derivative.eval (r i)) ^ 2 := by
    unfold laguerreL1; simp [hreval i hi]
  exact ⟨hval, hval ▸ hpos (r i)⟩

-- ============================================================================
-- SECTION 2: SHIFT, ROLLE DERIVATIVE, RECIPROCAL & QUADRATIC DISCRIMINANT
-- ============================================================================

theorem hasSimpleRealRoots_shift {P : Polynomial ℝ} (hsr : HasSimpleRealRoots P) (t : ℝ) :
    HasSimpleRealRoots (P.comp (Polynomial.X + Polynomial.C t)) ∧
    (P.comp (Polynomial.X + Polynomial.C t)).natDegree = P.natDegree := by
  have hid : (P.comp (Polynomial.X + Polynomial.C t)).comp (Polynomial.X - Polynomial.C t) = P := by
    rw [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, sub_add_cancel,
      Polynomial.comp_X]
  have hdeg : (P.comp (Polynomial.X + Polynomial.C t)).natDegree = P.natDegree := by
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]
  obtain ⟨hP0, r, hrmono, hreval⟩ := hsr
  have hne0 : P.comp (Polynomial.X + Polynomial.C t) ≠ 0 := fun h0 => hP0 (by rw [← hid, h0, Polynomial.zero_comp])
  refine ⟨⟨hne0, fun i => r i - t, fun i j hij hj => ?_, fun i hi => ?_⟩, hdeg⟩
  · rw [hdeg] at hj; linarith [hrmono i j hij hj]
  · rw [hdeg] at hi; rw [Polynomial.eval_comp]; simp [hreval i hi]

theorem hasSimpleRealRoots_derivative {P : Polynomial ℝ} (hsr : HasSimpleRealRoots P)
    (hdeg : 1 ≤ P.natDegree) :
    HasSimpleRealRoots P.derivative ∧ P.derivative.natDegree = P.natDegree - 1 := by
  obtain ⟨hP0, r, hrmono, hreval⟩ := hsr
  have hlc0 : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
  have hderiv_deg : P.derivative.natDegree = P.natDegree - 1 := by
    have hcast1 : ((P.natDegree - 1 : ℕ) : ℝ) + 1 = (P.natDegree : ℝ) := by exact_mod_cast Nat.sub_add_cancel hdeg
    have hcoeff : P.derivative.coeff (P.natDegree - 1) ≠ 0 := by
      rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hdeg, hcast1]
      exact mul_ne_zero hlc0 (Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hdeg))
    refine le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => by
      rw [Polynomial.coeff_derivative]
      have hlt : P.natDegree < m + 1 := by have := Nat.sub_add_cancel hdeg; linarith
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, zero_mul]) (Polynomial.le_natDegree_of_ne_zero hcoeff)
  have hderiv_ne0 : P.derivative ≠ 0 := fun h0 => by
    have hcast1 : ((P.natDegree - 1 : ℕ) : ℝ) + 1 = (P.natDegree : ℝ) := by exact_mod_cast Nat.sub_add_cancel hdeg
    have hc := congrArg (fun T : Polynomial ℝ => T.coeff (P.natDegree - 1)) h0
    rw [Polynomial.coeff_zero, Polynomial.coeff_derivative, Nat.sub_add_cancel hdeg, hcast1] at hc
    exact mul_ne_zero hlc0 (Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hdeg)) hc
  rcases eq_or_lt_of_le hdeg with hd1 | _
  · have hderiv_deg0 : P.derivative.natDegree = 0 := by rw [hderiv_deg, ← hd1]
    exact ⟨⟨hderiv_ne0, fun _ => 0, fun _ _ _ hj => by linarith, fun _ hi => by linarith⟩, hderiv_deg⟩
  · have hrolle : ∀ i : ℕ, i < P.natDegree - 1 →
        ∃ c ∈ Set.Ioo (r i) (r (i + 1)), P.derivative.eval c = 0 := fun i hi => by
      have hi1 : i + 1 < P.natDegree := by linarith [Nat.sub_add_cancel hdeg]
      exact exists_hasDerivAt_eq_zero (hrmono i (i + 1) (Nat.lt_succ_self i) hi1)
        P.continuous.continuousOn
        (by rw [hreval i (Nat.lt_of_succ_lt hi1), hreval (i + 1) hi1])
        (fun x _ => P.hasDerivAt x)
    choose c hc_ioo hc_zero using fun i (hi : i < P.natDegree - 1) => hrolle i hi
    let c' : ℕ → ℝ := fun i => if h : i < P.natDegree - 1 then c i h else 0
    refine ⟨⟨hderiv_ne0, c', fun i j hij hj => ?_, fun i hi => ?_⟩, hderiv_deg⟩
    · rw [hderiv_deg] at hj
      have hi' : i < P.natDegree - 1 := lt_trans hij hj
      dsimp only [c']; simp only [hi', hj, ↓reduceDIte]
      have hrj : r (i + 1) ≤ r j := by
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hij) with rfl | hlt'
        · exact le_rfl
        · exact (hrmono (i + 1) j hlt' (by linarith [Nat.sub_add_cancel hdeg])).le
      exact lt_of_lt_of_le (hc_ioo i hi').2 (le_trans hrj (hc_ioo j hj).1.le)
    · rw [hderiv_deg] at hi; dsimp only [c']; simp only [hi, ↓reduceDIte]; exact hc_zero i hi

theorem hasSimpleRealRoots_iterate_derivative {P : Polynomial ℝ} (hsr : HasSimpleRealRoots P)
    (j : ℕ) (hj : j ≤ P.natDegree) :
    HasSimpleRealRoots (Polynomial.derivative^[j] P) ∧
    (Polynomial.derivative^[j] P).natDegree = P.natDegree - j := by
  induction j with
  | zero => simp [hsr]
  | succ j ih =>
    obtain ⟨hsr_j, hdeg_j⟩ := ih (Nat.le_of_lt hj)
    have h1 : 1 ≤ (Polynomial.derivative^[j] P).natDegree := by rw [hdeg_j]; exact Nat.sub_pos_of_lt hj
    rw [Function.iterate_succ_apply']
    obtain ⟨hsr_s, hdeg_s⟩ := hasSimpleRealRoots_derivative hsr_j h1
    exact ⟨hsr_s, by rw [hdeg_s, hdeg_j, Nat.sub_sub]⟩

theorem hasSimpleRealRoots_reverse {P : Polynomial ℝ} (hsr : HasSimpleRealRoots P)
    (hc0 : P.coeff 0 ≠ 0) :
    HasSimpleRealRoots P.reverse ∧ P.reverse.natDegree = P.natDegree := by
  obtain ⟨hP0, r, hrmono, hreval⟩ := hsr
  obtain ⟨hinj, hS_eq, _⟩ := simpleRealRoots_mem_roots_prod hP0 hrmono hreval
  let S := (Finset.range P.natDegree).image r
  have hS0 : ∀ x ∈ S, x ≠ 0 := fun x hx heq => hc0 (by
    have hmem : x ∈ P.roots := hS_eq ▸ Finset.mem_def.mp hx
    have hev : P.eval x = 0 := (Polynomial.mem_roots hP0).mp hmem
    rwa [heq, ← Polynomial.coeff_zero_eq_eval_zero] at hev)
  have hrev_deg : P.reverse.natDegree = P.natDegree := by
    rw [Polynomial.reverse_natDegree, Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hc0), Nat.sub_zero]
  have hrev_ne : P.reverse ≠ 0 := fun h0 => hc0 (by
    have hc := congrArg (fun F : Polynomial ℝ => F.coeff P.natDegree) h0
    rwa [Polynomial.coeff_reverse, Polynomial.revAt_le le_rfl, Nat.sub_self, Polynomial.coeff_zero] at hc)
  let T : Finset ℝ := S.image Inv.inv
  have hTcard : T.card = P.natDegree := by
    dsimp only [T, S]
    rw [Finset.card_image_of_injOn inv_injective.injOn, Finset.card_image_of_injOn hinj, Finset.card_range]
  have hTroot : ∀ y ∈ T, P.reverse.eval y = 0 := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    have hx_root : P.eval x = 0 := (Polynomial.mem_roots hP0).mp (hS_eq ▸ Finset.mem_def.mp hx)
    have hx_inv := invertibleOfNonzero (hS0 x hx)
    have hiff := @Polynomial.eval₂_reverse_eq_zero_iff ℝ _ ℝ _ (RingHom.id ℝ) x hx_inv P
    change P.reverse.eval (x⁻¹) = 0
    rw [← @invOf_eq_inv ℝ _ x hx_inv]
    exact hiff.mpr hx_root
  exact ⟨hasSimpleRealRoots_of_finset_card hrev_ne (hTcard.trans hrev_deg.symm) hTroot, hrev_deg⟩

theorem quadratic_strict_discriminant_of_simpleRealRoots {Q : Polynomial ℝ}
    (hsr : HasSimpleRealRoots Q) (hdeg : Q.natDegree = 2) :
    0 < (Q.coeff 1) ^ 2 - 4 * Q.coeff 0 * Q.coeff 2 := by
  have hL1 := (laguerreL1_strict_pos_of_simpleRealRoots hsr (by linarith)).1
  have hQ_eq : Q = Polynomial.C (Q.coeff 0) + Polynomial.C (Q.coeff 1) * Polynomial.X +
      Polynomial.C (Q.coeff 2) * Polynomial.X ^ 2 := by
    nth_rw 1 [Polynomial.as_sum_range_C_mul_X_pow (p := Q)]
    rw [hdeg, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]; simp
  have ha0 : Q.coeff 2 ≠ 0 := by rw [← hdeg]; exact Polynomial.leadingCoeff_ne_zero.mpr hsr.1
  let t : ℝ := -Q.coeff 1 / (2 * Q.coeff 2)
  have ht := hL1 t
  have hev : (laguerreL1 Q).eval t = ((Q.coeff 1) ^ 2 - 4 * Q.coeff 0 * Q.coeff 2) / 2 := by
    nth_rw 1 [hQ_eq]; unfold laguerreL1
    simp only [Polynomial.derivative_add, Polynomial.derivative_C, Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
    dsimp only [t]; simp; field_simp [ha0]; ring
  rw [hev] at ht; linarith

-- ============================================================================
-- SECTION 3: ALL-DEGREE HANKEL-2, TURÁN, NEWTON, HERMITE `H_2` & HEAT FLOW
-- ============================================================================

private theorem descFactorial_mul_factorial_eq (i j : ℕ) :
    (i + j).descFactorial j * i.factorial = (i + j).factorial := by
  calc (i + j).descFactorial j * i.factorial
      = j.factorial * (i + j).choose j * i.factorial := by rw [Nat.descFactorial_eq_factorial_mul_choose]
    _ = (i + j).choose i * i.factorial * (i + j - i).factorial := by
        rw [← Nat.choose_symm (Nat.le_add_right i j), Nat.add_sub_cancel_left]; ring
    _ = (i + j).factorial := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right i j)

private theorem coeff_iter_deriv_eq (P : Polynomial ℝ) (j i : ℕ) :
    (i.factorial : ℝ) * ((Polynomial.derivative^[j] P).coeff i) =
      (Nat.factorial (i + j) : ℝ) * P.coeff (i + j) := by
  rw [Polynomial.coeff_iterate_derivative, nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul,
    mul_comm (i.factorial), descFactorial_mul_factorial_eq]

theorem simpleRealRoots_top_hermiteH2_strict {F : Polynomial ℝ} (hsr : HasSimpleRealRoots F)
    (hdeg2 : 2 ≤ F.natDegree) :
    0 < ((F.natDegree - 1 : ℕ) : ℝ) * (F.coeff (F.natDegree - 1)) ^ 2 -
      2 * (F.natDegree : ℝ) * F.coeff F.natDegree * F.coeff (F.natDegree - 2) := by
  let d := F.natDegree
  obtain ⟨hsr2, hdeg2_r⟩ := hasSimpleRealRoots_iterate_derivative hsr (d - 2) (Nat.sub_le d 2)
  have hq := quadratic_strict_discriminant_of_simpleRealRoots hsr2
    (by rw [hdeg2_r]; exact Nat.sub_sub_self hdeg2)
  set Q := Polynomial.derivative^[d - 2] F
  have hQ0 : Q.coeff 0 = (Nat.factorial (d - 2) : ℝ) * F.coeff (d - 2) := by
    have h := coeff_iter_deriv_eq F (d - 2) 0; simp only [Nat.factorial_zero, Nat.cast_one, one_mul, zero_add] at h; exact h
  have hQ1 : Q.coeff 1 = (Nat.factorial (d - 1) : ℝ) * F.coeff (d - 1) := by
    have h := coeff_iter_deriv_eq F (d - 2) 1
    rw [show 1 + (d - 2) = d - 1 from by rw [add_comm 1 (d - 2), ← Nat.sub_add_comm hdeg2]; rfl] at h
    simpa only [Nat.factorial_one, Nat.cast_one, one_mul] using h
  have hQ2 : 2 * Q.coeff 2 = (Nat.factorial d : ℝ) * F.coeff d := by
    have h := coeff_iter_deriv_eq F (d - 2) 2
    rw [show 2 + (d - 2) = d from Nat.add_sub_cancel' hdeg2] at h
    simpa only [show Nat.factorial 2 = 2 by norm_num, Nat.cast_ofNat] using h
  have hd_fac : (Nat.factorial d : ℝ) = (d : ℝ) * (Nat.factorial (d - 1) : ℝ) := by
    exact_mod_cast (Nat.mul_factorial_pred (by linarith : d ≠ 0)).symm
  have hd1_fac : (Nat.factorial (d - 1) : ℝ) = ((d - 1 : ℕ) : ℝ) * (Nat.factorial (d - 2) : ℝ) := by
    have hm := (Nat.mul_factorial_pred (by have := Nat.sub_pos_of_lt (by linarith : 1 < d); linarith : d - 1 ≠ 0)).symm
    rw [Nat.sub_sub] at hm; exact_mod_cast hm
  have hrel : (Q.coeff 1) ^ 2 - 4 * Q.coeff 0 * Q.coeff 2 =
      (Nat.factorial (d - 1) : ℝ) * (Nat.factorial (d - 2) : ℝ) *
        (((d - 1 : ℕ) : ℝ) * (F.coeff (d - 1)) ^ 2 - 2 * (d : ℝ) * F.coeff d * F.coeff (d - 2)) := by
    rw [show 4 * Q.coeff 0 * Q.coeff 2 = 2 * Q.coeff 0 * (2 * Q.coeff 2) by ring, hQ1, hQ0, hQ2, hd_fac, hd1_fac]
    ring
  rw [hrel] at hq
  have hpf : 0 < (Nat.factorial (d - 1) : ℝ) * (Nat.factorial (d - 2) : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_pos.mpr (Nat.factorial_pos _))
  exact (mul_pos_iff.mp hq).elim And.right fun ⟨hneg, _⟩ => absurd hneg (not_lt_of_gt hpf)

/-- **Universal All-Degree Turán, Newton & Hermite `H_2` Necessity Theorem:** -/
theorem simpleRealRoots_turan_hankel2_necessity {P : Polynomial ℝ} (hsr : HasSimpleRealRoots P) :
    (1 ≤ P.natDegree →
      0 < (P.coeff 1) ^ 2 - 2 * P.coeff 0 * P.coeff 2 ∧ ∀ t : ℝ, 0 < (laguerreL1 P).eval t) ∧
    (∀ k : ℕ, 1 ≤ k → k < P.natDegree →
      0 < (k : ℝ) * (P.coeff k) ^ 2 - ((k + 1 : ℕ) : ℝ) * P.coeff (k - 1) * P.coeff (k + 1) ∧
      0 < (P.coeff k / (Nat.choose P.natDegree k : ℝ)) ^ 2 -
        (P.coeff (k - 1) / (Nat.choose P.natDegree (k - 1) : ℝ)) *
          (P.coeff (k + 1) / (Nat.choose P.natDegree (k + 1) : ℝ))) ∧
    (2 ≤ P.natDegree →
      0 < ((P.natDegree - 1 : ℕ) : ℝ) * (P.coeff (P.natDegree - 1)) ^ 2 -
        2 * (P.natDegree : ℝ) * P.coeff P.natDegree * P.coeff (P.natDegree - 2)) := by
  refine ⟨fun hdeg => ⟨?_, (laguerreL1_strict_pos_of_simpleRealRoots hsr hdeg).1⟩, fun k hk1 hklt => ?_,
    fun hdeg2 => simpleRealRoots_top_hermiteH2_strict hsr hdeg2⟩
  · have h0 := (laguerreL1_strict_pos_of_simpleRealRoots hsr hdeg).1 0
    have hev0 : (laguerreL1 P).eval 0 = (P.coeff 1) ^ 2 - 2 * P.coeff 0 * P.coeff 2 := by
      unfold laguerreL1
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul,
        ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]; norm_num; ring
    linarith
  · obtain ⟨hsr_r, hdeg_r⟩ := hasSimpleRealRoots_iterate_derivative hsr (k - 1) (le_trans (Nat.sub_le k 1) hklt.le)
    let d := P.natDegree
    have hn_eq : d - (k - 1) = d - k + 1 := by
      dsimp only [d] at *
      obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le' hk1
      obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le' hklt
      have he1 : P.natDegree - (k - 1) = v + 2 := by
        rw [hv, hu, Nat.add_sub_cancel, show v + (u + 1 + 1) = v + 2 + u by ring, Nat.add_sub_cancel]
      have he2 : P.natDegree - k + 1 = v + 2 := by
        rw [hv, show v + (k + 1) = v + 1 + k by ring, Nat.add_sub_cancel]
      exact he1.trans he2.symm
    have hdeg_r2 : 2 ≤ (Polynomial.derivative^[k - 1] P).natDegree := by
      rw [hdeg_r, hn_eq]; exact Nat.succ_le_succ (Nat.sub_pos_of_lt hklt)
    set R := Polynomial.derivative^[k - 1] P
    have hR0 : R.coeff 0 = (Nat.factorial (k - 1) : ℝ) * P.coeff (k - 1) := by
      have h := coeff_iter_deriv_eq P (k - 1) 0; simp only [Nat.factorial_zero, Nat.cast_one, one_mul, zero_add] at h; exact h
    have hR1 : R.coeff 1 = (Nat.factorial k : ℝ) * P.coeff k := by
      have h := coeff_iter_deriv_eq P (k - 1) 1
      rw [show 1 + (k - 1) = k from by linarith [Nat.sub_add_cancel hk1]] at h
      simpa only [Nat.factorial_one, Nat.cast_one, one_mul] using h
    have hR2 : 2 * R.coeff 2 = (Nat.factorial (k + 1) : ℝ) * P.coeff (k + 1) := by
      have h := coeff_iter_deriv_eq P (k - 1) 2
      rw [show 2 + (k - 1) = k + 1 from by linarith [Nat.sub_add_cancel hk1]] at h
      simpa only [show Nat.factorial 2 = 2 by norm_num, Nat.cast_ofNat] using h
    have hr0 := (laguerreL1_strict_pos_of_simpleRealRoots hsr_r (le_trans (by norm_num) hdeg_r2)).1 0
    have hR_eval : (laguerreL1 R).eval 0 = (R.coeff 1) ^ 2 - 2 * R.coeff 0 * R.coeff 2 := by
      unfold laguerreL1
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul,
        ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]; norm_num; ring
    rw [hR_eval] at hr0
    have hkf : (Nat.factorial k : ℝ) = (k : ℝ) * (Nat.factorial (k - 1) : ℝ) := by
      exact_mod_cast (Nat.mul_factorial_pred (Nat.one_le_iff_ne_zero.mp hk1)).symm
    have hk1f : (Nat.factorial (k + 1) : ℝ) = ((k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ) := by
      exact_mod_cast Nat.factorial_succ k
    have hpf : 0 < (Nat.factorial k : ℝ) * (Nat.factorial (k - 1) : ℝ) :=
      mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos k)) (Nat.cast_pos.mpr (Nat.factorial_pos (k - 1)))
    have hturan : 0 < (k : ℝ) * (P.coeff k) ^ 2 - ((k + 1 : ℕ) : ℝ) * P.coeff (k - 1) * P.coeff (k + 1) := by
      have hfac : (R.coeff 1) ^ 2 - 2 * R.coeff 0 * R.coeff 2 =
          (Nat.factorial k : ℝ) * (Nat.factorial (k - 1) : ℝ) *
            ((k : ℝ) * (P.coeff k) ^ 2 - ((k + 1 : ℕ) : ℝ) * P.coeff (k - 1) * P.coeff (k + 1)) := by
        rw [show 2 * R.coeff 0 * R.coeff 2 = R.coeff 0 * (2 * R.coeff 2) by ring, hR1, hR0, hR2, hk1f, hkf]
        ring
      rw [hfac] at hr0
      exact (mul_pos_iff.mp hr0).elim And.right fun ⟨hneg, _⟩ => absurd hneg (not_lt_of_gt hpf)
    refine ⟨hturan, ?_⟩
    have hc_k : (Nat.choose d k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hklt.le).ne'
    have hc_km1 : (Nat.choose d (k - 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (le_trans (Nat.sub_le k 1) hklt.le)).ne'
    have hc_kp1 : (Nat.choose d (k + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hklt).ne'
    by_cases hPk_prev : P.coeff (k - 1) = 0
    · have hR1_ne : R.coeff 1 ≠ 0 := by
        have hpos0 := (laguerreL1_strict_pos_of_simpleRealRoots hsr_r (le_trans (by norm_num) hdeg_r2)).1 0
        rw [hR_eval, hR0, hPk_prev, mul_zero, mul_zero, zero_mul, sub_zero] at hpos0
        exact fun h0 => by rw [h0, zero_pow (by norm_num)] at hpos0; exact lt_irrefl _ hpos0
      have hPk_ne : P.coeff k ≠ 0 := fun h0 => hR1_ne (by rw [hR1, h0, mul_zero])
      rw [hPk_prev, zero_div, zero_mul, sub_zero]; exact sq_pos_iff.mpr (div_ne_zero hPk_ne hc_k)
    · have hR0_ne : R.coeff 0 ≠ 0 := by rw [hR0]; exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) hPk_prev
      obtain ⟨hsr_rev, hrev_deg⟩ := hasSimpleRealRoots_reverse hsr_r hR0_ne
      have htop := simpleRealRoots_top_hermiteH2_strict hsr_rev (by rw [hrev_deg]; exact hdeg_r2)
      rw [hrev_deg, hdeg_r, hn_eq] at htop
      obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.sub_pos_of_lt hklt))
      have hcrev0 : R.reverse.coeff (d - k + 1) = R.coeff 0 := by
        rw [Polynomial.coeff_reverse, show R.natDegree = d - k + 1 from hdeg_r.trans hn_eq, Polynomial.revAt_le le_rfl, Nat.sub_self]
      have hcrev1 : R.reverse.coeff (d - k) = R.coeff 1 := by
        rw [Polynomial.coeff_reverse, show R.natDegree = d - k + 1 from hdeg_r.trans hn_eq,
          Polynomial.revAt_le (Nat.le_succ _), show d - k + 1 - (d - k) = 1 from Nat.add_sub_cancel_left _ 1]
      have hcrev2 : R.reverse.coeff (d - k - 1) = R.coeff 2 := by
        rw [Polynomial.coeff_reverse, show R.natDegree = d - k + 1 from hdeg_r.trans hn_eq,
          Polynomial.revAt_le (le_trans (Nat.sub_le _ 1) (Nat.le_succ _)), hq,
          show q.succ.succ - (q.succ - 1) = 2 from Nat.add_sub_cancel_left q 2]
      have hsub2_eq : d - k + 1 - 2 = d - k - 1 := by rw [hq]; rfl
      have hsub1_eq : d - k + 1 - 1 = d - k := Nat.add_sub_cancel _ 1
      rw [hsub1_eq, hsub2_eq, hcrev1, hcrev0, hcrev2] at htop
      have hrel2 : ((d - k : ℕ) : ℝ) * (R.coeff 1) ^ 2 - 2 * ((d - k + 1 : ℕ) : ℝ) * R.coeff 0 * R.coeff 2 =
          (Nat.factorial k : ℝ) * (Nat.factorial (k - 1) : ℝ) *
            (((d - k : ℕ) : ℝ) * (k : ℝ) * (P.coeff k) ^ 2 -
              ((d - k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * P.coeff (k - 1) * P.coeff (k + 1)) := by
        rw [show 2 * ((d - k + 1 : ℕ) : ℝ) * R.coeff 0 * R.coeff 2 =
          ((d - k + 1 : ℕ) : ℝ) * R.coeff 0 * (2 * R.coeff 2) by ring, hR1, hR0, hR2, hk1f, hkf]
        ring
      rw [hrel2] at htop
      have hnew_int : 0 < ((d - k : ℕ) : ℝ) * (k : ℝ) * (P.coeff k) ^ 2 -
          ((d - k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * P.coeff (k - 1) * P.coeff (k + 1) :=
        (mul_pos_iff.mp htop).elim And.right fun ⟨hneg, _⟩ => absurd hneg (not_lt_of_gt hpf)
      have hbin1 : (k : ℝ) * (Nat.choose d k : ℝ) = ((d - k + 1 : ℕ) : ℝ) * (Nat.choose d (k - 1) : ℝ) := by
        have hnat : k * Nat.choose d k * (Nat.factorial (k - 1) * Nat.factorial (d - k + 1)) =
            (d - k + 1) * Nat.choose d (k - 1) * (Nat.factorial (k - 1) * Nat.factorial (d - k + 1)) := by
          have hm1 := Nat.choose_mul_factorial_mul_factorial hklt.le
          have hm2 := Nat.choose_mul_factorial_mul_factorial (le_trans (Nat.sub_le k 1) hklt.le)
          rw [hn_eq, hq] at hm2
          rw [hq] at hm1 ⊢
          have hkf_nat := (Nat.mul_factorial_pred (Nat.one_le_iff_ne_zero.mp hk1)).symm
          have hdk_nat : (q + 2).factorial = (q + 2) * (q + 1).factorial := Nat.factorial_succ (q + 1)
          have hq1s : q.succ = q + 1 := rfl
          rw [hq1s] at hm1 hm2 ⊢
          calc k * Nat.choose d k * (Nat.factorial (k - 1) * Nat.factorial (q + 1 + 1))
              = Nat.choose d k * (k * Nat.factorial (k - 1)) * ((q + 2) * Nat.factorial (q + 1)) := by
                  rw [show q + 1 + 1 = q + 2 from rfl, hdk_nat]; ring
            _ = (q + 2) * (Nat.choose d k * Nat.factorial k * Nat.factorial (q + 1)) := by rw [← hkf_nat]; ring
            _ = (q + 2) * Nat.factorial d := by rw [hm1]
            _ = (q + 2) * (Nat.choose d (k - 1) * Nat.factorial (k - 1) * Nat.factorial (q + 1 + 1)) := by rw [hm2]
            _ = (q + 1 + 1) * Nat.choose d (k - 1) * (Nat.factorial (k - 1) * Nat.factorial (q + 1 + 1)) := by ring
        exact_mod_cast Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))) hnat
      have hbin2 : ((k + 1 : ℕ) : ℝ) * (Nat.choose d (k + 1) : ℝ) = ((d - k : ℕ) : ℝ) * (Nat.choose d k : ℝ) := by
        have hnat : (k + 1) * Nat.choose d (k + 1) * (Nat.factorial k * Nat.factorial (d - k)) =
            (d - k) * Nat.choose d k * (Nat.factorial k * Nat.factorial (d - k)) := by
          have hm1 := Nat.choose_mul_factorial_mul_factorial hklt.le
          have hm2 := Nat.choose_mul_factorial_mul_factorial hklt
          have hdk_eq : d - (k + 1) = q := by rw [Nat.sub_succ, hq]; rfl
          rw [hq] at hm1 ⊢
          rw [hdk_eq] at hm2
          have hq1s : q.succ = q + 1 := rfl
          rw [hq1s] at hm1 ⊢
          calc (k + 1) * Nat.choose d (k + 1) * (Nat.factorial k * Nat.factorial (q + 1))
              = Nat.choose d (k + 1) * ((k + 1) * Nat.factorial k) * ((q + 1) * Nat.factorial q) := by
                  rw [Nat.factorial_succ q]; ring
            _ = (q + 1) * (Nat.choose d (k + 1) * Nat.factorial (k + 1) * Nat.factorial q) := by
                  rw [← Nat.factorial_succ k]; ring
            _ = (q + 1) * Nat.factorial d := by rw [hm2]
            _ = (q + 1) * (Nat.choose d k * Nat.factorial k * Nat.factorial (q + 1)) := by rw [hm1]
            _ = (q + 1) * Nat.choose d k * (Nat.factorial k * Nat.factorial (q + 1)) := by ring
        exact_mod_cast Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))) hnat
      have hscale : 0 < ((d - k : ℕ) : ℝ) * (k : ℝ) * (Nat.choose d k : ℝ) ^ 2 := by
        have : (0 : ℝ) < (d - k : ℕ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hklt)
        have : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
        positivity
      have hid_new : (((d - k : ℕ) : ℝ) * (k : ℝ) * (Nat.choose d k : ℝ) ^ 2) *
          ((P.coeff k / (Nat.choose d k : ℝ)) ^ 2 -
            (P.coeff (k - 1) / (Nat.choose d (k - 1) : ℝ)) *
              (P.coeff (k + 1) / (Nat.choose d (k + 1) : ℝ))) =
          ((d - k : ℕ) : ℝ) * (k : ℝ) * (P.coeff k) ^ 2 -
            ((d - k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * P.coeff (k - 1) * P.coeff (k + 1) := by
        have hch_prod : ((d - k : ℕ) : ℝ) * (k : ℝ) * (Nat.choose d k : ℝ) ^ 2 =
            ((d - k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * (Nat.choose d (k - 1) : ℝ) * (Nat.choose d (k + 1) : ℝ) := by
          linear_combination ((d - k : ℕ) : ℝ) * (Nat.choose d k : ℝ) * hbin1 -
            ((d - k + 1 : ℕ) : ℝ) * (Nat.choose d (k - 1) : ℝ) * hbin2
        field_simp [hc_k, hc_km1, hc_kp1]
        linear_combination -(P.coeff (k - 1) * P.coeff (k + 1)) * hch_prod
      rw [← hid_new] at hnew_int
      exact (mul_pos_iff.mp hnew_int).elim And.right fun ⟨hneg, _⟩ => absurd hneg (not_lt_of_gt hscale)

theorem heatFlowStep_hermiteH2_lift {P : Polynomial ℝ} (hP_hyp : IsHyperbolicRealPoly P)
    (hP_deg : 2 ≤ P.natDegree) {a : ℝ} (ha : 0 ≤ a) :
    let Q := P - Polynomial.C a * P.derivative.derivative
    let d := P.natDegree
    Q.natDegree = d ∧
    ((d - 1 : ℕ) : ℝ) * (Q.coeff (d - 1)) ^ 2 - 2 * (d : ℝ) * Q.coeff d * Q.coeff (d - 2) =
      (((d - 1 : ℕ) : ℝ) * (P.coeff (d - 1)) ^ 2 - 2 * (d : ℝ) * P.coeff d * P.coeff (d - 2)) +
        2 * a * (d : ℝ) ^ 2 * ((d : ℝ) - 1) * (P.coeff d) ^ 2 ∧
    (Q.roots.map (fun x => (Q.roots.map (fun y => (x - y) ^ 2)).sum)).sum =
      (P.roots.map (fun x => (P.roots.map (fun y => (x - y) ^ 2)).sum)).sum +
        4 * a * (d : ℝ) ^ 2 * ((d : ℝ) - 1) := by
  have hsep := heatFlowStep_root_variance_separation hP_hyp (hyperbolic_ne_zero hP_hyp) hP_deg ha
  refine ⟨hsep.2.2.1, ?_, hsep.2.2.2.2.2⟩
  have hdd : ∀ m : ℕ, P.derivative.derivative.coeff m =
      ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * P.coeff (m + 2) := fun m => by
    rw [Polynomial.coeff_derivative, Polynomial.coeff_derivative]; push_cast; ring
  have hQd : (P - Polynomial.C a * P.derivative.derivative).coeff P.natDegree = P.coeff P.natDegree := by
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, hdd,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by linarith : P.natDegree < P.natDegree + 2),
      mul_zero, mul_zero, sub_zero]
  have hQd1 : (P - Polynomial.C a * P.derivative.derivative).coeff (P.natDegree - 1) = P.coeff (P.natDegree - 1) := by
    have hlt1 : P.natDegree < P.natDegree - 1 + 2 := by
      have h1 := Nat.sub_add_cancel (by linarith : 1 ≤ P.natDegree); linarith
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, hdd, Polynomial.coeff_eq_zero_of_natDegree_lt hlt1]
    simp only [mul_zero, sub_zero]
  have hQd2 : (P - Polynomial.C a * P.derivative.derivative).coeff (P.natDegree - 2) =
      P.coeff (P.natDegree - 2) - a * (P.natDegree : ℝ) * ((P.natDegree : ℝ) - 1) * P.coeff P.natDegree := by
    have hsub21 : P.natDegree - 2 + 1 = P.natDegree - 1 := by
      obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le' hP_deg
      rw [hq, Nat.add_sub_cancel]; rfl
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, hdd, Nat.sub_add_cancel hP_deg, hsub21,
      Nat.cast_sub (by linarith : 1 ≤ P.natDegree), Nat.cast_one]
    ring
  rw [hQd, hQd1, hQd2]; ring

-- ============================================================================
-- SECTION 4: SIMPLE-ROOT PERTURBATION OPENNESS, BOUNDARY EXCLUSION & CLOSURE
-- ============================================================================

private theorem le_of_succ_lt {f : ℕ → ℝ} {d : ℕ} (hstep : ∀ j < d, f j < f (j + 1)) :
    ∀ a b : ℕ, a ≤ b → b ≤ d → f a ≤ f b := fun a b hab hbd => by
  induction b with
  | zero => cases Nat.le_zero.mp hab; exact le_rfl
  | succ m ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact le_trans (ih (Nat.le_of_lt_succ hlt) (Nat.le_of_lt hbd)) (hstep m hbd).le

/-- **Simple-Root Perturbation Openness (`P ± C ε`):** -/
theorem hasSimpleRealRoots_add_sub_C_small {P : Polynomial ℝ} (hsr : HasSimpleRealRoots P)
    (hdeg : 1 ≤ P.natDegree) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, |ε| < δ → HasSimpleRealRoots (P + Polynomial.C ε) := by
  obtain ⟨hP0, r, hrmono, hreval⟩ := hsr
  obtain ⟨hinj, hS_eq, hP_range⟩ := simpleRealRoots_mem_roots_prod hP0 hrmono hreval
  have hlc0 : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
  let d := P.natDegree
  let t : ℕ → ℝ := fun j =>
    if j = 0 then r 0 - 1
    else if j < d then (r (j - 1) + r j) / 2
    else r (d - 1) + 1
  have hr_between : ∀ j < d, t j < r j ∧ r j < t (j + 1) := fun j hj => by
    cases j with
    | zero =>
      dsimp only [t]; simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
      split_ifs with hd1
      · exact ⟨by linarith, by linarith [hrmono 0 1 zero_lt_one hd1]⟩
      · have hd_eq : d = 1 := by linarith
        have hd_sub : d - 1 = 0 := by rw [hd_eq]
        rw [hd_sub]; simp
    | succ q =>
      have hq1 : q + 1 < d := hj
      have hq1_0 : q + 1 ≠ 0 := Nat.succ_ne_zero q
      have hq2_0 : q + 2 ≠ 0 := Nat.succ_ne_zero (q + 1)
      dsimp only [t]; simp only [hq1_0, ↓reduceIte, hq1, hq2_0, Nat.add_sub_cancel]
      split_ifs with hd2
      · exact ⟨by linarith [hrmono q (q + 1) (Nat.lt_succ_self q) hq1],
               by linarith [hrmono (q + 1) (q + 2) (Nat.lt_succ_self _) hd2]⟩
      · have hd_eq : d = q + 2 := by linarith
        have hd_sub : d - 1 = q + 1 := by rw [hd_eq]; exact Nat.add_sub_cancel _ 1
        rw [hd_sub]
        exact ⟨by linarith [hrmono q (q + 1) (Nat.lt_succ_self q) hq1], by linarith⟩
  have ht_mono : ∀ j < d, t j < t (j + 1) := fun j hj => lt_trans (hr_between j hj).1 (hr_between j hj).2
  have hnot_root : ∀ j ≤ d, P.eval (t j) ≠ 0 := fun j hj hev => by
    have hmem : t j ∈ P.roots := (Polynomial.mem_roots hP0).mpr hev
    rw [← hS_eq, ← Finset.mem_def, Finset.mem_image] at hmem
    obtain ⟨i, hi_rng, heqi⟩ := hmem
    have hi : i < d := Finset.mem_range.mp hi_rng
    rcases lt_or_ge i j with hij | hij
    · have hle := le_of_succ_lt ht_mono (i + 1) j hij hj
      linarith [(hr_between i hi).2]
    · have hle : r j ≤ r i := by
        rcases eq_or_lt_of_le hij with rfl | hlt
        · exact le_rfl
        · exact (hrmono j i hlt hi).le
      linarith [(hr_between j (lt_of_le_of_lt hij hi)).1]
  have hsign : ∀ j < d, P.eval (t j) * P.eval (t (j + 1)) < 0 := fun j hj => by
    nth_rw 1 2 [hP_range]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_X]
    rw [mul_mul_mul_comm, ← pow_two, ← Finset.prod_mul_distrib]
    refine mul_neg_of_pos_of_neg (sq_pos_iff.mpr hlc0) ?_
    rw [← Finset.mul_prod_erase (Finset.range P.natDegree) (fun i => (t j - r i) * (t (j + 1) - r i)) (Finset.mem_range.mpr hj)]
    have hneg_j : (t j - r j) * (t (j + 1) - r j) < 0 :=
      mul_neg_of_neg_of_pos (sub_neg.mpr (hr_between j hj).1) (sub_pos.mpr (hr_between j hj).2)
    have hpos_er : 0 < ∏ i ∈ (Finset.range P.natDegree).erase j, ((t j - r i) * (t (j + 1) - r i)) :=
      Finset.prod_pos fun i hi => by
        obtain ⟨hne_ij, himem⟩ := Finset.mem_erase.mp hi
        have hid := Finset.mem_range.mp himem
        rcases lt_or_gt_of_ne hne_ij with hij | hij
        · have h1 : r i < t j := lt_of_lt_of_le (hr_between i hid).2 (le_of_succ_lt ht_mono (i + 1) j hij hj.le)
          exact mul_pos (sub_pos.mpr h1) (sub_pos.mpr (lt_trans h1 (ht_mono j hj)))
        · have h2 : t (j + 1) < r i := lt_of_le_of_lt (le_of_succ_lt ht_mono (j + 1) i hij hid.le) (hr_between i hid).1
          exact mul_pos_of_neg_of_neg (sub_neg.mpr (lt_trans (ht_mono j hj) h2)) (sub_neg.mpr h2)
    exact mul_neg_of_neg_of_pos hneg_j hpos_er
  let vals := (Finset.range (d + 1)).image (fun j => |P.eval (t j)|)
  have hvals_ne : vals.Nonempty := ⟨|P.eval (t 0)|, Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.succ_pos d))⟩
  let δ := vals.min' hvals_ne
  have hδ : 0 < δ := by
    rw [Finset.lt_min'_iff]; intro y hy; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    exact abs_pos.mpr (hnot_root j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
  refine ⟨δ, hδ, fun ε hε => ?_⟩
  have hsame : ∀ j ≤ d, 0 < (P.eval (t j)) * ((P + Polynomial.C ε).eval (t j)) := fun j hj => by
    rw [Polynomial.eval_add, Polynomial.eval_C]
    have h1 := lt_of_lt_of_le hε (Finset.min'_le vals _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))))
    rcases le_total 0 (P.eval (t j)) with hp_nn | hn_np
    · rw [abs_of_nonneg hp_nn, abs_lt] at h1
      have hpos_ev : 0 < P.eval (t j) := lt_of_le_of_ne hp_nn (hnot_root j hj).symm
      exact mul_pos hpos_ev (by linarith)
    · rw [abs_of_nonpos hn_np, abs_lt] at h1
      have hneg_ev : P.eval (t j) < 0 := lt_of_le_of_ne hn_np (hnot_root j hj)
      exact mul_pos_of_neg_of_neg hneg_ev (by linarith)
  have hsign' : ∀ j < d, ((P + Polynomial.C ε).eval (t j)) * ((P + Polynomial.C ε).eval (t (j + 1))) < 0 := fun j hj => by
    have h0 := hsign j hj; have h1 := hsame j hj.le; have h2 := hsame (j + 1) hj
    nlinarith [mul_pos h1 h2]
  have hivt : ∀ j < d, ∃ s ∈ Set.Ioo (t j) (t (j + 1)), (P + Polynomial.C ε).eval s = 0 := fun j hj => by
    have hlt := ht_mono j hj
    have hcont : ContinuousOn (P + Polynomial.C ε).eval (Set.Icc (t j) (t (j + 1))) := (P + Polynomial.C ε).continuous.continuousOn
    have hs := hsign' j hj
    have hz : (0 : ℝ) ∈ Set.Icc ((P + Polynomial.C ε).eval (t j)) ((P + Polynomial.C ε).eval (t (j + 1))) ∨
        (0 : ℝ) ∈ Set.Icc ((P + Polynomial.C ε).eval (t (j + 1))) ((P + Polynomial.C ε).eval (t j)) := by
      rcases lt_trichotomy ((P + Polynomial.C ε).eval (t j)) 0 with hneg | hzero | hpos
      · left; exact ⟨hneg.le, (by nlinarith : 0 ≤ (P + Polynomial.C ε).eval (t (j + 1)))⟩
      · exfalso; rw [hzero, zero_mul] at hs; exact lt_irrefl 0 hs
      · right; exact ⟨(by nlinarith : (P + Polynomial.C ε).eval (t (j + 1)) ≤ 0), hpos.le⟩
    obtain ⟨s, hs_icc, hs_eq⟩ := hz.elim
      (fun h => intermediate_value_Icc hlt.le hcont h) (fun h => intermediate_value_Icc' hlt.le hcont h)
    have hs_eval : (P + Polynomial.C ε).eval s = 0 := hs_eq
    refine ⟨s, ⟨lt_of_le_of_ne hs_icc.1 ?_, lt_of_le_of_ne hs_icc.2 ?_⟩, hs_eval⟩
    · intro heq; rw [heq, hs_eval, zero_mul] at hs; exact lt_irrefl 0 hs
    · intro heq; rw [← heq, hs_eval, mul_zero] at hs; exact lt_irrefl 0 hs
  choose s hs_ioo hs_zero using fun j (hj : j < d) => hivt j hj
  have hPε_deg : (P + Polynomial.C ε).natDegree = d := by rw [Polynomial.natDegree_add_C]
  have hPε_ne0 : P + Polynomial.C ε ≠ 0 := fun h0 => by
    have := congrArg Polynomial.natDegree h0; rw [hPε_deg, Polynomial.natDegree_zero] at this; linarith [hdeg]
  let s' : ℕ → ℝ := fun j => if h : j < d then s j h else 0
  refine ⟨hPε_ne0, s', fun i j hij hj => ?_, fun i hi => ?_⟩
  · rw [hPε_deg] at hj; have hi : i < d := lt_trans hij hj
    dsimp only [s']; simp only [hi, hj, ↓reduceDIte]
    exact lt_of_lt_of_le (hs_ioo i hi).2 (le_trans (le_of_succ_lt ht_mono (i + 1) j hij hj.le) (hs_ioo j hj).1.le)
  · rw [hPε_deg] at hi; dsimp only [s']; simp only [hi, ↓reduceDIte]; exact hs_zero i hi

/-- **Boundary-Exclusion Simple-Root Theorem (`Q ± C δ`):** -/
theorem hasSimpleRealRoots_of_add_sub_C_hyperbolic {Q : Polynomial ℝ} (hQ_hyp : IsHyperbolicRealPoly Q)
    {δ : ℝ} (hδ : 0 < δ)
    (hp : IsHyperbolicRealPoly (Q + Polynomial.C δ)) (hm : IsHyperbolicRealPoly (Q - Polynomial.C δ)) :
    HasSimpleRealRoots Q := by
  have hQ0 := hyperbolic_ne_zero hQ_hyp
  have hspl := real_splits_of_hyperbolic hQ_hyp
  have hcard : Q.roots.card = Q.natDegree := hspl.natDegree_eq_card_roots.symm
  have hnodup : Q.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro u; by_contra hlt
    have h2m : 2 ≤ Q.rootMultiplicity u := by have hm_cnt := not_le.mp hlt; rwa [Polynomial.count_roots] at hm_cnt
    set m := Q.rootMultiplicity u
    obtain ⟨R, hR⟩ := Polynomial.pow_rootMultiplicity_dvd Q u
    have hm1 : 1 ≤ m := le_trans (by norm_num) h2m
    let Qtilde := Q.comp (Polynomial.X + Polynomial.C u)
    let Rtilde := R.comp (Polynomial.X + Polynomial.C u)
    have hQt_eq : Qtilde = Polynomial.X ^ m * Rtilde := by
      dsimp only [Qtilde, Rtilde]; nth_rw 1 [hR]
      rw [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
      change (Polynomial.X + Polynomial.C u - Polynomial.C u) ^ m * R.comp (Polynomial.X + Polynomial.C u) = _
      simp
    have hRt0 : Rtilde.eval 0 ≠ 0 := fun h0 => by
      have hRu : R.eval u = 0 := by
        dsimp only [Rtilde] at h0; rwa [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add] at h0
      obtain ⟨R', hR'⟩ := Polynomial.dvd_iff_isRoot.mpr hRu
      exact Nat.not_succ_le_self m ((Polynomial.le_rootMultiplicity_iff hQ0).mpr ⟨R', by rw [hR, hR', pow_succ]; ring⟩)
    let s : ℝ := if 0 < Rtilde.eval 0 then δ else -δ
    have hs_prod : s * Rtilde.eval 0 > 0 := by
      dsimp only [s]; split_ifs with hpR
      · exact mul_pos hδ hpR
      · exact mul_pos_of_neg_of_neg (neg_neg_of_pos hδ) (lt_of_le_of_ne (not_lt.mp hpR) hRt0)
    let A := Polynomial.C (m : ℝ) * Rtilde + Polynomial.X * Rtilde.derivative
    let B := Polynomial.C ((m : ℝ) * ((m : ℝ) - 1)) * Rtilde +
        Polynomial.X * (Polynomial.C (2 * (m : ℝ)) * Rtilde.derivative + Polynomial.X * Rtilde.derivative.derivative)
    let H := Polynomial.X ^ m * (A ^ 2 - Rtilde * B) - Polynomial.C s * B
    have hQt_d1 : Qtilde.derivative = Polynomial.X ^ (m - 1) * A := by
      rw [hQt_eq, Polynomial.derivative_mul, Polynomial.derivative_X_pow]
      have hxp : (Polynomial.X : Polynomial ℝ) ^ m = (Polynomial.X : Polynomial ℝ) ^ (m - 1) * Polynomial.X := by
        rw [← pow_succ, Nat.sub_add_cancel hm1]
      rw [hxp]; dsimp only [A]; ring
    have hQt_d2 : Qtilde.derivative.derivative = Polynomial.X ^ (m - 2) * B := by
      rw [hQt_d1, Polynomial.derivative_mul, Polynomial.derivative_X_pow]
      have hA_d : A.derivative = Polynomial.C ((m : ℝ) + 1) * Rtilde.derivative + Polynomial.X * Rtilde.derivative.derivative := by
        dsimp only [A]; rw [Polynomial.derivative_add, Polynomial.derivative_C_mul, Polynomial.derivative_mul,
          Polynomial.derivative_X, one_mul, Polynomial.C_add, Polynomial.C_1]; ring
      rw [hA_d]
      have hm21 : m - 2 + 1 = m - 1 := by
        obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le' h2m
        rw [hq, Nat.add_sub_cancel]; rfl
      have hxp1 : (Polynomial.X : Polynomial ℝ) ^ (m - 1) = (Polynomial.X : Polynomial ℝ) ^ (m - 2) * Polynomial.X := by
        rw [← pow_succ, hm21]
      rw [hxp1, Nat.sub_sub]; dsimp only [A, B]
      simp only [Nat.cast_sub hm1, Nat.cast_one, Polynomial.C_mul, Polynomial.C_add, Polynomial.C_sub,
        Polynomial.C_1, map_ofNat]
      ring
    have hL1_eq : laguerreL1 (Qtilde + Polynomial.C s) = Polynomial.X ^ (m - 2) * H := by
      unfold laguerreL1
      simp only [Polynomial.derivative_add, Polynomial.derivative_C, add_zero]
      rw [hQt_d2, hQt_d1, hQt_eq]
      have hexp : ((Polynomial.X : Polynomial ℝ) ^ (m - 1)) ^ 2 =
          (Polynomial.X : Polynomial ℝ) ^ (m - 2) * (Polynomial.X : Polynomial ℝ) ^ m := by
        rw [← pow_mul, ← pow_add]; congr 1
        have h1 := Nat.sub_add_cancel hm1; have h2 := Nat.sub_add_cancel h2m; linarith
      rw [mul_pow, hexp]; dsimp only [H]; ring
    have hH0 : H.eval 0 < 0 := by
      have hm_ne0 : m ≠ 0 := Nat.one_le_iff_ne_zero.mp hm1
      have hm2R : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast h2m
      have hevH : H.eval 0 = -(s * Rtilde.eval 0) * ((m : ℝ) * ((m : ℝ) - 1)) := by
        dsimp only [H, B]
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_C, Polynomial.eval_add, zero_pow hm_ne0, zero_mul, add_zero, zero_sub]
        ring
      rw [hevH]; have : 0 < (m : ℝ) * ((m : ℝ) - 1) := by nlinarith
      nlinarith
    obtain ⟨ε, hε_pos, hε⟩ := Metric.continuous_iff.mp H.continuous 0 (-H.eval 0) (neg_pos.mpr hH0)
    have ht_pos : 0 < ε / 2 := half_pos hε_pos
    have hHt_neg : H.eval (ε / 2) < 0 := by
      have hdist : dist (ε / 2) 0 < ε := by rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]; linarith
      have hsub := hε (ε / 2) hdist
      rw [Real.dist_eq, abs_lt] at hsub; linarith
    have hQts_hyp : IsHyperbolicRealPoly (Qtilde + Polynomial.C s) := by
      have hcomp_s : Qtilde + Polynomial.C s = (Q + Polynomial.C s).comp (Polynomial.X + Polynomial.C u) := by
        dsimp only [Qtilde]; rw [Polynomial.add_comp, Polynomial.C_comp]
      rw [hcomp_s]; refine comp_X_add_C_hyperbolic u ?_
      dsimp only [s]; split_ifs
      · exact hp
      · simpa only [Polynomial.C_neg, ← sub_eq_add_neg] using hm
    have hnonneg := laguerreL1_nonneg_of_hyperbolic hQts_hyp (ε / 2)
    rw [hL1_eq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at hnonneg
    exact absurd (mul_neg_of_pos_of_neg (pow_pos ht_pos (m - 2)) hHt_neg) (not_lt.mpr hnonneg)
  have hScard : Q.roots.toFinset.card = Q.natDegree := by rw [Multiset.toFinset_card_of_nodup hnodup, hcard]
  exact hasSimpleRealRoots_of_finset_card hQ0 hScard fun x hx =>
    (Polynomial.mem_roots hQ0).mp (Multiset.mem_toFinset.mp hx)

/-- **Master Linear Operator Simple-Root & Strict-Laguerre Closure Lemma:** -/
theorem linearOp_preserves_simpleRealRoots_and_laguerreL1
    {L : Polynomial ℝ → Polynomial ℝ} {a : ℝ} (ha : a ≠ 0)
    (hshift : ∀ (P : Polynomial ℝ) (c : ℝ), L (P + Polynomial.C c) = L P + Polynomial.C (a * c))
    {P : Polynomial ℝ} (hsr : HasSimpleRealRoots P) (hdeg : 1 ≤ P.natDegree)
    (hhyp : ∀ Q : Polynomial ℝ, IsHyperbolicRealPoly Q → Q.natDegree = P.natDegree →
      IsHyperbolicRealPoly (L Q) ∧ (L Q).natDegree = P.natDegree) :
    HasSimpleRealRoots (L P) ∧ (L P).natDegree = P.natDegree ∧
    ∀ x : ℝ, 0 < (laguerreL1 (L P)).eval x := by
  obtain ⟨δ, hδ, hsm⟩ := hasSimpleRealRoots_add_sub_C_small hsr hdeg
  have hP_res := hhyp P (hasSimpleRealRoots_implies_hyperbolic hsr) rfl
  have hPp_res := hhyp (P + Polynomial.C (δ / 2))
    (hasSimpleRealRoots_implies_hyperbolic (hsm (δ / 2) (by rw [abs_of_pos (half_pos hδ)]; linarith)))
    (Polynomial.natDegree_add_C)
  have hPm_res := hhyp (P + Polynomial.C (-(δ / 2)))
    (hasSimpleRealRoots_implies_hyperbolic (hsm (-(δ / 2)) (by rw [abs_neg, abs_of_pos (half_pos hδ)]; linarith)))
    (Polynomial.natDegree_add_C)
  have hp_shift : L (P + Polynomial.C (δ / 2)) = L P + Polynomial.C (a * (δ / 2)) := hshift P (δ / 2)
  have hm_shift : L (P + Polynomial.C (-(δ / 2))) = L P - Polynomial.C (a * (δ / 2)) := by
    rw [hshift P (-(δ / 2)), mul_neg, Polynomial.C_neg, sub_eq_add_neg]
  rw [hp_shift] at hPp_res; rw [hm_shift] at hPm_res
  have hsr_L : HasSimpleRealRoots (L P) := by
    rcases lt_or_gt_of_ne ha with ha_neg | ha_pos
    · have hδ' : 0 < -(a * (δ / 2)) := by nlinarith
      refine hasSimpleRealRoots_of_add_sub_C_hyperbolic hP_res.1 hδ' ?_ ?_
      · simpa only [Polynomial.C_neg, sub_eq_add_neg] using hPm_res.1
      · simpa only [Polynomial.C_neg, sub_neg_eq_add] using hPp_res.1
    · exact hasSimpleRealRoots_of_add_sub_C_hyperbolic hP_res.1 (mul_pos ha_pos (half_pos hδ))
        hPp_res.1 hPm_res.1
  exact ⟨hsr_L, hP_res.2, (laguerreL1_strict_pos_of_simpleRealRoots hsr_L (by linarith [hP_res.2])).1⟩

end

#print axioms laguerreL1_strict_pos_of_simpleRealRoots
#print axioms hasSimpleRealRoots_reverse
#print axioms simpleRealRoots_turan_hankel2_necessity
#print axioms heatFlowStep_hermiteH2_lift
#print axioms hasSimpleRealRoots_add_sub_C_small
#print axioms hasSimpleRealRoots_of_add_sub_C_hyperbolic
#print axioms linearOp_preserves_simpleRealRoots_and_laguerreL1

end ExactFlickerTheorem.RiemannHypothesis.Research.LaguerreSimpleRootsAndTuranEngine

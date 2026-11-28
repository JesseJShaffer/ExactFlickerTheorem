module

public import RiemannHypothesis.Research.UnitDiskRouchePrelims
public import Mathlib.Algebra.Polynomial.Reverse

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.SchurCohnUnitDiskPrelims

open Complex Real Polynomial Filter Set Topology Metric
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.Research
open UnitDiskRouchePrelims

@[expose] public section

/-!
# Schur–Cohn Algebraic Unit-Disk Zero Counting & Continuous Homotopy Rouché (`GRH59a`)

1. **`polyRecip` & Unit-Circle Norm Preservation:** `polyRecip p := p.reverse` satisfies
   `‖((polyRecip p).map ofReal).eval u‖ = ‖(p.map ofReal).eval u‖` on `‖u‖ = 1`.
2. **Cohn Reduction Steps (`schurCohn_step_lt`, `schurCohn_step_gt`):**
   - `|b₀| < |b_m|`: `q := (C b_m * p - C b₀ * p^*).divX` drops degree and reduces unit-disk root count by `1`.
   - `|b_m| < |b₀|`: `q := C b₀ * p - C b_m * p^*` drops degree and preserves unit-disk root count.
3. **Computable Rational Verifier (`schurCohnCountList`, `schurCohnCountList_sound`):**
   Pure integer/rational recursion with automatic unit-circle nonvanishing soundness.
4. **Continuous Homotopy Rouché (`homotopy_ball_zeroCount_const`, `homotopy_jensen_tail_cert`):**
   Invariance of `polyDiskZeroCount (P v) c R` across `v ∈ [0, 1]` whenever `‖P v z‖ > 0` on `sphere c R`.
-/

-- ============================================================================
-- SECTION 1: RECIPROCAL POLYNOMIAL & COHN REDUCTION STEPS
-- ============================================================================

/-- Reciprocal polynomial `p^*(X) = X^m p(1/X)` via `Polynomial.reverse`. -/
noncomputable def polyRecip (p : ℝ[X]) : ℝ[X] := p.reverse

/-- On the unit circle `‖u‖ = 1`, `‖p^*(u)‖ = ‖p(u)‖` for every `p : ℝ[X]`. -/
theorem norm_polyRecip_unitCircle (p : ℝ[X]) {u : ℂ} (hu : ‖u‖ = 1) :
    ‖((polyRecip p).map Complex.ofRealHom).eval u‖ = ‖(p.map Complex.ofRealHom).eval u‖ := by
  have hu_ne : u ≠ 0 := fun h0 => by rw [h0, norm_zero] at hu; exact zero_ne_one hu
  let : Invertible u := invertibleOfNonzero hu_ne
  have hinv_conj : ⅟u = starRingEnd ℂ u := by
    have hmul : starRingEnd ℂ u * u = 1 := by
      have h1 := Complex.normSq_eq_conj_mul_self (z := u)
      have h2 : Complex.normSq u = 1 := by rw [Complex.normSq_eq_norm_sq, hu, one_pow]
      rw [h2, Complex.ofReal_one] at h1
      exact h1.symm
    exact invOf_eq_left_inv hmul
  have hrev := Polynomial.eval₂_reverse_mul_pow Complex.ofRealHom u p
  rw [hinv_conj] at hrev
  have hconj : Polynomial.eval₂ Complex.ofRealHom (starRingEnd ℂ u) p.reverse =
      starRingEnd ℂ (Polynomial.eval₂ Complex.ofRealHom u p.reverse) := by
    have hmap_alg : Complex.ofRealHom = algebraMap ℝ ℂ := by ext; simp
    rw [hmap_alg, ← Polynomial.aeval_def, ← Polynomial.aeval_def]
    exact Polynomial.aeval_algHom_apply Complex.conjAe u p.reverse
  rw [hconj] at hrev
  have hnorm := congrArg norm hrev
  rw [norm_mul, Complex.norm_conj, norm_pow, hu, one_pow, mul_one] at hnorm
  simpa [polyRecip, Polynomial.eval₂_eq_eval_map] using hnorm

private lemma eval_C_mul_sub_eq {a b : ℝ} (p q : ℝ[X]) (z : ℂ) :
    ((Polynomial.C a * p - Polynomial.C b * q).map Complex.ofRealHom).eval z =
      (a : ℂ) * (p.map Complex.ofRealHom).eval z - (b : ℂ) * (q.map Complex.ofRealHom).eval z := by
  simp [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]

/-- **Cohn Reduction Step 1 (`|b₀| < |b_m|`):**
    `q := (C b_m * p - C b₀ * p^*).divX` drops degree (`q.natDegree < p.natDegree`),
    avoids the unit circle, and reduces the unit-disk root count by `1`. -/
theorem schurCohn_step_lt {p : ℝ[X]} (_hp : 1 ≤ p.natDegree)
    (hpivot : |p.coeff 0| < |p.leadingCoeff|)
    (hsph : ∀ u ∈ Metric.sphere (0 : ℂ) 1, (p.map Complex.ofRealHom).eval u ≠ 0) :
    let q := (Polynomial.C p.leadingCoeff * p - Polynomial.C (p.coeff 0) * polyRecip p).divX
    q ≠ 0 ∧ q.natDegree < p.natDegree ∧
    q * Polynomial.X = Polynomial.C p.leadingCoeff * p - Polynomial.C (p.coeff 0) * polyRecip p ∧
    (∀ u ∈ Metric.sphere (0 : ℂ) 1, (q.map Complex.ofRealHom).eval u ≠ 0) ∧
    polyDiskZeroCount (p.map Complex.ofRealHom) 0 1 =
      polyDiskZeroCount (q.map Complex.ofRealHom) 0 1 + 1 := by
  intro q
  let F : ℝ[X] := Polynomial.C p.leadingCoeff * p - Polynomial.C (p.coeff 0) * polyRecip p
  have hF0_coeff : F.coeff 0 = 0 := by
    dsimp only [F, polyRecip]
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
      Polynomial.coeff_zero_reverse]
    ring
  have hqX : q * Polynomial.X = F := by
    have hdiv := Polynomial.divX_mul_X_add F
    rw [hF0_coeff, Polynomial.C_0, add_zero] at hdiv
    exact hdiv
  have hrouche_bd : ∀ u ∈ Metric.sphere (0 : ℂ) 1,
      ‖(F.map Complex.ofRealHom).eval u - ((Polynomial.C p.leadingCoeff * p).map Complex.ofRealHom).eval u‖ <
        ‖((Polynomial.C p.leadingCoeff * p).map Complex.ofRealHom).eval u‖ := by
    intro u hu
    have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu
    have hsub : (F.map Complex.ofRealHom).eval u - ((Polynomial.C p.leadingCoeff * p).map Complex.ofRealHom).eval u =
        -((p.coeff 0 : ℂ) * ((polyRecip p).map Complex.ofRealHom).eval u) := by
      dsimp only [F]; simp [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
    rw [hsub, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_polyRecip_unitCircle p hu_norm,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C, norm_mul]
    change |p.coeff 0| * _ < ‖(p.leadingCoeff : ℂ)‖ * _
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact mul_lt_mul_of_pos_right hpivot (norm_pos_iff.mpr (hsph u hu))
  have hbm_ne : p.leadingCoeff ≠ 0 := fun h0 => by
    rw [h0, abs_zero] at hpivot; exact (abs_nonneg _).not_gt hpivot
  have hp_ne : p ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp hbm_ne
  have hpC_ne : p.map Complex.ofRealHom ≠ 0 := Polynomial.map_ne_zero hp_ne
  have hCbp_ne : (Polynomial.C p.leadingCoeff * p).map Complex.ofRealHom ≠ 0 := by
    rw [Polynomial.map_mul, Polynomial.map_C]
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hbm_ne)) hpC_ne
  have hF_sph : ∀ u ∈ Metric.sphere (0 : ℂ) 1, (F.map Complex.ofRealHom).eval u ≠ 0 := fun u hu h0 => by
    have hb := hrouche_bd u hu
    rw [h0, zero_sub, norm_neg] at hb
    exact lt_irrefl _ hb
  have hq_sph : ∀ u ∈ Metric.sphere (0 : ℂ) 1, (q.map Complex.ofRealHom).eval u ≠ 0 := fun u hu h0 => by
    apply hF_sph u hu
    rw [← hqX, Polynomial.map_mul, Polynomial.eval_mul, h0, zero_mul]
  have hq_ne : q ≠ 0 := fun h0 => by
    have h1 := hq_sph 1 (by simp)
    rw [h0, Polynomial.map_zero, Polynomial.eval_zero] at h1
    exact h1 rfl
  have hFC_ne : F.map Complex.ofRealHom ≠ 0 := by
    rw [← hqX, Polynomial.map_mul, Polynomial.map_X]
    exact mul_ne_zero (Polynomial.map_ne_zero hq_ne) Polynomial.X_ne_zero
  have hF_deg : F.natDegree ≤ p.natDegree := by
    dsimp only [F, polyRecip]
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
    · exact Polynomial.natDegree_C_mul_le _ _
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.reverse_natDegree_le p)
  have hF_ne0 : F ≠ 0 := fun h0 => hFC_ne (by simp [h0])
  have hF_deg_pos : 1 ≤ F.natDegree := by
    rw [← hqX, Polynomial.natDegree_mul hq_ne Polynomial.X_ne_zero, Polynomial.natDegree_X]
    exact Nat.le_add_left 1 q.natDegree
  have hq_deg : q.natDegree < p.natDegree := by
    rw [show q = F.divX from rfl, Polynomial.natDegree_divX_eq_natDegree_tsub_one]
    exact Nat.lt_of_lt_of_le (Nat.sub_lt hF_deg_pos one_pos) hF_deg
  have hrc := (rouche_poly_ball_zeroCount_eq hCbp_ne hFC_ne one_pos hrouche_bd).2
  have hCbp_cnt : polyDiskZeroCount ((Polynomial.C p.leadingCoeff * p).map Complex.ofRealHom) 0 1 =
      polyDiskZeroCount (p.map Complex.ofRealHom) 0 1 := by
    unfold polyDiskZeroCount
    rw [Polynomial.map_mul, Polynomial.map_C,
      Polynomial.roots_C_mul _ (show (Complex.ofRealHom p.leadingCoeff : ℂ) ≠ 0 from Complex.ofReal_ne_zero.mpr hbm_ne)]
  have hFX_cnt : polyDiskZeroCount (F.map Complex.ofRealHom) 0 1 =
      polyDiskZeroCount (q.map Complex.ofRealHom) 0 1 + 1 := by
    unfold polyDiskZeroCount
    rw [← hqX, Polynomial.map_mul, Polynomial.map_X,
      Polynomial.roots_mul (mul_ne_zero (Polynomial.map_ne_zero hq_ne) Polynomial.X_ne_zero),
      Polynomial.roots_X, Multiset.filter_add, Multiset.card_add]
    have h0 : ({(0 : ℂ)} : Multiset ℂ).filter (· ∈ Metric.ball (0 : ℂ) 1) = {0} :=
      Multiset.filter_eq_self.mpr fun _ hx => by
        rw [Multiset.mem_singleton.mp hx]; exact Metric.mem_ball_self zero_lt_one
    rw [h0, Multiset.card_singleton]
  refine ⟨hq_ne, hq_deg, hqX, hq_sph, ?_⟩
  rw [← hCbp_cnt, ← hrc, hFX_cnt]

/-- **Cohn Reduction Step 2 (`|b_m| < |b₀|`):**
    `q := C b₀ * p - C b_m * p^*` drops degree (`q.natDegree < p.natDegree`),
    avoids the unit circle, and preserves the unit-disk root count. -/
theorem schurCohn_step_gt {p : ℝ[X]} (_hp : 1 ≤ p.natDegree)
    (hpivot : |p.leadingCoeff| < |p.coeff 0|)
    (hsph : ∀ u ∈ Metric.sphere (0 : ℂ) 1, (p.map Complex.ofRealHom).eval u ≠ 0) :
    let q := Polynomial.C (p.coeff 0) * p - Polynomial.C p.leadingCoeff * polyRecip p
    q ≠ 0 ∧ q.natDegree < p.natDegree ∧
    (∀ u ∈ Metric.sphere (0 : ℂ) 1, (q.map Complex.ofRealHom).eval u ≠ 0) ∧
    polyDiskZeroCount (p.map Complex.ofRealHom) 0 1 =
      polyDiskZeroCount (q.map Complex.ofRealHom) 0 1 := by
  intro q
  have hrouche_bd : ∀ u ∈ Metric.sphere (0 : ℂ) 1,
      ‖(q.map Complex.ofRealHom).eval u - ((Polynomial.C (p.coeff 0) * p).map Complex.ofRealHom).eval u‖ <
        ‖((Polynomial.C (p.coeff 0) * p).map Complex.ofRealHom).eval u‖ := by
    intro u hu
    have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu
    have hsub : (q.map Complex.ofRealHom).eval u - ((Polynomial.C (p.coeff 0) * p).map Complex.ofRealHom).eval u =
        -((p.leadingCoeff : ℂ) * ((polyRecip p).map Complex.ofRealHom).eval u) := by
      dsimp only [q]; simp [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
    rw [hsub, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_polyRecip_unitCircle p hu_norm,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C, norm_mul]
    change |p.leadingCoeff| * _ < ‖(p.coeff 0 : ℂ)‖ * _
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact mul_lt_mul_of_pos_right hpivot (norm_pos_iff.mpr (hsph u hu))
  have hb0_ne : p.coeff 0 ≠ 0 := fun h0 => by
    rw [h0, abs_zero] at hpivot; exact (abs_nonneg _).not_gt hpivot
  have hp_ne : p ≠ 0 := fun h0 => by rw [h0, Polynomial.coeff_zero] at hb0_ne; exact hb0_ne rfl
  have hCb0p_ne : (Polynomial.C (p.coeff 0) * p).map Complex.ofRealHom ≠ 0 := by
    rw [Polynomial.map_mul, Polynomial.map_C]
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hb0_ne))
      (Polynomial.map_ne_zero hp_ne)
  have hq_sph : ∀ u ∈ Metric.sphere (0 : ℂ) 1, (q.map Complex.ofRealHom).eval u ≠ 0 := fun u hu h0 => by
    have hb := hrouche_bd u hu
    rw [h0, zero_sub, norm_neg] at hb
    exact lt_irrefl _ hb
  have hq_ne : q ≠ 0 := fun h0 => by
    have h1 := hq_sph 1 (by simp)
    rw [h0, Polynomial.map_zero, Polynomial.eval_zero] at h1
    exact h1 rfl
  have hq_le : q.natDegree ≤ p.natDegree := by
    dsimp only [q, polyRecip]
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (Polynomial.natDegree_C_mul_le _ _) ?_)
    exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.reverse_natDegree_le p)
  have hq_top : q.coeff p.natDegree = 0 := by
    dsimp only [q, polyRecip]
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
      Polynomial.coeff_reverse, Polynomial.revAt_le (le_refl _), Nat.sub_self, Polynomial.coeff_natDegree]
    ring
  have hq_deg : q.natDegree < p.natDegree := by
    refine lt_of_le_of_ne hq_le fun heq => ?_
    exact Polynomial.leadingCoeff_ne_zero.mpr hq_ne (by rw [← Polynomial.coeff_natDegree, heq, hq_top])
  have hrc := (rouche_poly_ball_zeroCount_eq hCb0p_ne (Polynomial.map_ne_zero hq_ne) one_pos hrouche_bd).2
  have hCb0p_cnt : polyDiskZeroCount ((Polynomial.C (p.coeff 0) * p).map Complex.ofRealHom) 0 1 =
      polyDiskZeroCount (p.map Complex.ofRealHom) 0 1 := by
    unfold polyDiskZeroCount
    rw [Polynomial.map_mul, Polynomial.map_C,
      Polynomial.roots_C_mul _ (show (Complex.ofRealHom (p.coeff 0) : ℂ) ≠ 0 from Complex.ofReal_ne_zero.mpr hb0_ne)]
  refine ⟨hq_ne, hq_deg, hq_sph, ?_⟩
  rw [← hCb0p_cnt, hrc]

-- ============================================================================
-- SECTION 2: COMPUTABLE RATIONAL SCHUR–COHN VERIFIER
-- ============================================================================

/-- Polynomial represented by ascending rational coefficient list `cs`. -/
noncomputable def polyOfRatList (cs : List ℚ) : ℝ[X] :=
  cs.foldr (fun (a : ℚ) (q : ℝ[X]) => Polynomial.C (a : ℝ) + Polynomial.X * q) 0

/-- Trim trailing zero coefficients from an ascending rational list. -/
def trimTrailingZeros (cs : List ℚ) : List ℚ :=
  (cs.reverse.dropWhile (· == 0)).reverse

/-- Bounded-fuel computable rational Schur–Cohn unit-disk zero counter (`strict pivots |b₀| ≠ |b_m|`). -/
def schurCohnAux : ℕ → List ℚ → Option ℕ
  | 0, _ => none
  | _, [] => none
  | _, [c] => if c = 0 then none else some 0
  | fuel + 1, cs =>
    let cs' := trimTrailingZeros cs
    match cs' with
    | [] => none
    | [c] => if c = 0 then none else some 0
    | b₀ :: _ =>
      let bm := cs'.getLast?.getD 0
      let diff := List.zipWith (fun a b => if |b₀| < |bm| then bm * a - b₀ * b else b₀ * a - bm * b)
        cs' cs'.reverse
      if |b₀| < |bm| then
        (schurCohnAux fuel diff.tail).map (· + 1)
      else if |bm| < |b₀| then
        schurCohnAux fuel diff.dropLast
      else none

/-- Computable rational Schur–Cohn unit-disk zero counter on ascending coefficient lists. -/
def schurCohnCountList (cs : List ℚ) : Option ℕ :=
  schurCohnAux (cs.length + 1) cs

private lemma polyOfRatList_coeff (cs : List ℚ) (j : ℕ) :
    (polyOfRatList cs).coeff j = if h : j < cs.length then (cs[j] : ℝ) else 0 := by
  induction cs generalizing j with
  | nil => simp [polyOfRatList]
  | cons a t ih =>
    change (Polynomial.C (a : ℝ) + Polynomial.X * polyOfRatList t).coeff j = _
    cases j with
    | zero =>
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_X_mul_zero,
        List.length_cons, Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero, add_zero]
    | succ k =>
      rw [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_X_mul]
      simp only [Nat.succ_ne_zero, ↓reduceIte, List.length_cons, Nat.succ_lt_succ_iff,
        List.getElem_cons_succ, zero_add]
      exact ih k

private lemma polyOfRatList_append_singleton (xs : List ℚ) (x : ℚ) :
    polyOfRatList (xs ++ [x]) = polyOfRatList xs + Polynomial.C (x : ℝ) * Polynomial.X ^ xs.length := by
  induction xs with
  | nil => simp [polyOfRatList]
  | cons a t ih =>
    change Polynomial.C (a : ℝ) + Polynomial.X * polyOfRatList (t ++ [x]) =
      (Polynomial.C (a : ℝ) + Polynomial.X * polyOfRatList t) +
        Polynomial.C (x : ℝ) * Polynomial.X ^ (a :: t).length
    rw [ih, List.length_cons, pow_succ]
    ring

private lemma polyOfRatList_trim (cs : List ℚ) :
    polyOfRatList (trimTrailingZeros cs) = polyOfRatList cs := by
  induction cs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs x ih =>
    unfold trimTrailingZeros at ih ⊢
    simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.singleton_append]
    by_cases hx : x = 0
    · subst hx
      simp only [beq_self_eq_true, List.dropWhile_cons_of_pos]
      rw [ih, polyOfRatList_append_singleton]
      simp
    · have hx_b : (x == 0) = false := beq_false_of_ne hx
      rw [List.dropWhile_cons_of_neg (by simp [hx_b]), List.reverse_cons, List.reverse_reverse]

private lemma trimTrailingZeros_last_ne_zero (cs : List ℚ) (hne : trimTrailingZeros cs ≠ []) :
    (trimTrailingZeros cs).getLast?.getD 0 ≠ 0 := by
  unfold trimTrailingZeros at hne ⊢
  set rs := cs.reverse.dropWhile (· == 0)
  have hrs_ne : rs ≠ [] := fun h0 => hne (by simp [h0])
  cases hrs : rs with
  | nil => exact absurd hrs hrs_ne
  | cons a t =>
    have ha : (a == 0) = false := by
      have hhd := List.head_dropWhile_not (l := cs.reverse) (p := (· == 0)) hrs_ne
      change (rs.head hrs_ne == 0) = false at hhd
      revert hrs_ne hhd
      rw [hrs]
      intro _ hhd
      exact hhd
    have hlast : ((a :: t).reverse.getLast?).getD 0 = a := by
      rw [List.reverse_cons, List.getLast?_eq_getLast_of_ne_nil (by simp),
        List.getLast_append_singleton, Option.getD_some]
    rw [hlast]
    exact ne_of_beq_false ha

private lemma polyOfRatList_props {cs : List ℚ} (hne : cs ≠ []) (hlast : cs.getLast?.getD 0 ≠ 0) :
    let p := polyOfRatList cs
    p ≠ 0 ∧ p.natDegree = cs.length - 1 ∧
    p.coeff 0 = (cs.head! : ℝ) ∧ p.leadingCoeff = (cs.getLast?.getD 0 : ℝ) ∧
    polyRecip p = polyOfRatList cs.reverse := by
  intro p
  have hlen : 1 ≤ cs.length := List.length_pos_of_ne_nil hne
  have hlast_eq : cs[cs.length - 1]'(Nat.sub_lt hlen one_pos) = cs.getLast?.getD 0 := by
    rw [List.getLast?_eq_getLast_of_ne_nil hne, Option.getD_some, List.getLast_eq_getElem]
  have htop_nz : p.coeff (cs.length - 1) ≠ 0 := by
    dsimp only [p]
    rw [polyOfRatList_coeff]
    simp only [Nat.sub_lt hlen one_pos, ↓reduceDIte, hlast_eq]
    exact_mod_cast hlast
  have hp_ne : p ≠ 0 := fun h0 => htop_nz (by rw [h0, Polynomial.coeff_zero])
  have hp_deg : p.natDegree = cs.length - 1 := by
    refine le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_)
      (Polynomial.le_natDegree_of_ne_zero htop_nz)
    dsimp only [p]
    rw [polyOfRatList_coeff]
    simp only [show ¬ k < cs.length by lia, ↓reduceDIte]
  have hc0 : p.coeff 0 = (cs.head! : ℝ) := by
    cases cs with
    | nil => exact absurd rfl hne
    | cons a t => simp [p, polyOfRatList_coeff]
  have hlc : p.leadingCoeff = (cs.getLast?.getD 0 : ℝ) := by
    rw [← Polynomial.coeff_natDegree, hp_deg]
    dsimp only [p]
    rw [polyOfRatList_coeff]
    simp only [Nat.sub_lt hlen one_pos, ↓reduceDIte, hlast_eq]
  have hrev : polyRecip p = polyOfRatList cs.reverse := by
    ext j
    unfold polyRecip
    rw [Polynomial.coeff_reverse, hp_deg]
    dsimp only [p]
    rw [polyOfRatList_coeff, polyOfRatList_coeff]
    by_cases hj : j ≤ cs.length - 1
    · rw [Polynomial.revAt_le hj]
      have h1 : cs.length - 1 - j < cs.length := by lia
      have hj_lt : j < cs.length := by lia
      simp only [h1, hj_lt, ↓reduceDIte, List.getElem_reverse, List.length_reverse]
    · rw [Polynomial.revAt_eq_self_of_lt (Nat.lt_of_not_ge hj)]
      have h1 : ¬ j < cs.length := by lia
      have h2 : ¬ j < cs.reverse.length := by rw [List.length_reverse]; lia
      simp only [h1, h2, ↓reduceDIte]
  exact ⟨hp_ne, hp_deg, hc0, hlc, hrev⟩

/-- **Soundness of Rational Schur–Cohn Verifier (`schurCohnCountList_sound`):**
    If `schurCohnCountList cs = some k`, then `p = polyOfRatList cs` is nonzero, never vanishes
    on the unit circle `sphere 0 1`, and has exactly `k` roots in `ball 0 1` (with multiplicity). -/
theorem schurCohnCountList_sound (cs : List ℚ) (k : ℕ)
    (hok : schurCohnCountList cs = some k) :
    let p := polyOfRatList cs
    p ≠ 0 ∧ (∀ u ∈ Metric.sphere (0 : ℂ) 1, (p.map Complex.ofRealHom).eval u ≠ 0) ∧
      polyDiskZeroCount (p.map Complex.ofRealHom) 0 1 = k := by
  suffices haux : ∀ (fuel : ℕ) (l : List ℚ) (k : ℕ), schurCohnAux fuel l = some k →
      let p := polyOfRatList l
      p ≠ 0 ∧ (∀ u ∈ Metric.sphere (0 : ℂ) 1, (p.map Complex.ofRealHom).eval u ≠ 0) ∧
        polyDiskZeroCount (p.map Complex.ofRealHom) 0 1 = k from
    haux (cs.length + 1) cs k hok
  intro fuel
  induction fuel with
  | zero => intro l k h; simp [schurCohnAux] at h
  | succ fuel ih =>
    intro l k h
    rcases l with _ | ⟨a, _ | ⟨b, t⟩⟩
    · simp [schurCohnAux] at h
    · by_cases ha0 : a = 0
      · simp [schurCohnAux, ha0] at h
      · simp only [schurCohnAux, ha0, ↓reduceIte, Option.some.injEq] at h
        subst h
        have hp_eq : polyOfRatList [a] = Polynomial.C (a : ℝ) := by simp [polyOfRatList]
        have ha_ne : (a : ℝ) ≠ 0 := by exact_mod_cast ha0
        refine ⟨by rw [hp_eq]; exact Polynomial.C_ne_zero.mpr ha_ne, fun u _ => ?_, ?_⟩
        · rw [hp_eq, Polynomial.map_C, Polynomial.eval_C]; exact Complex.ofReal_ne_zero.mpr ha_ne
        · unfold polyDiskZeroCount; rw [hp_eq, Polynomial.map_C, Polynomial.roots_C]; simp
    · dsimp only [schurCohnAux] at h
      set cs' := trimTrailingZeros (a :: b :: t)
      have hcs'_eq : polyOfRatList cs' = polyOfRatList (a :: b :: t) := polyOfRatList_trim _
      rcases hcs_cases : cs' with _ | ⟨c, _ | ⟨d, t'⟩⟩
      · rw [hcs_cases] at h; simp at h
      · rw [hcs_cases] at h
        by_cases hc0 : c = 0
        · simp [hc0] at h
        · simp only [hc0, ↓reduceIte, Option.some.injEq] at h
          subst h
          have hp_eq : polyOfRatList (a :: b :: t) = Polynomial.C (c : ℝ) := by
            rw [← hcs'_eq, hcs_cases]; simp [polyOfRatList]
          have hc_ne : (c : ℝ) ≠ 0 := by exact_mod_cast hc0
          refine ⟨by rw [hp_eq]; exact Polynomial.C_ne_zero.mpr hc_ne, fun u _ => ?_, ?_⟩
          · rw [hp_eq, Polynomial.map_C, Polynomial.eval_C]; exact Complex.ofReal_ne_zero.mpr hc_ne
          · unfold polyDiskZeroCount; rw [hp_eq, Polynomial.map_C, Polynomial.roots_C]; simp
      · have hne : cs' ≠ [] := by rw [hcs_cases]; simp
        have hlast_nz : cs'.getLast?.getD 0 ≠ 0 := trimTrailingZeros_last_ne_zero _ hne
        obtain ⟨hp_ne, hp_deg, hc0, hlc, hrev⟩ := polyOfRatList_props hne hlast_nz
        have hdeg1 : 1 ≤ (polyOfRatList cs').natDegree := by rw [hp_deg, hcs_cases]; simp
        have hc0_eq : (polyOfRatList cs').coeff 0 = ((c : ℚ) : ℝ) := by
          rw [hc0, hcs_cases]; rfl
        rw [hcs_cases] at h
        dsimp only at h
        set b₀ : ℚ := c
        set bm : ℚ := (c :: d :: t').getLast?.getD 0
        have hbm_eq : (polyOfRatList cs').leadingCoeff = (bm : ℝ) := by rw [hlc, hcs_cases]
        let diff := List.zipWith (fun x y => if |b₀| < |bm| then bm * x - b₀ * y else b₀ * x - bm * y)
          (c :: d :: t') (c :: d :: t').reverse
        have hdiff_len : diff.length = cs'.length := by
          dsimp only [diff]; rw [List.length_zipWith, List.length_reverse, min_self, hcs_cases]
        have hdiff_eq (α β : ℚ) (hbranch : ∀ x y, (if |b₀| < |bm| then bm * x - b₀ * y else b₀ * x - bm * y) = α * x - β * y) :
            polyOfRatList diff = Polynomial.C (α : ℝ) * polyOfRatList cs' - Polynomial.C (β : ℝ) * polyRecip (polyOfRatList cs') := by
          ext j
          rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, hrev,
            polyOfRatList_coeff, polyOfRatList_coeff, polyOfRatList_coeff]
          by_cases hj : j < cs'.length
          · have hjd : j < diff.length := hdiff_len ▸ hj
            have hjr : j < cs'.reverse.length := by rw [List.length_reverse]; exact hj
            simp only [hjd, hj, hjr, ↓reduceDIte]
            dsimp only [diff]
            rw [List.getElem_zipWith]
            have hcs_j : (c :: d :: t')[j]'(by rw [← hcs_cases]; exact hj) = cs'[j] := by
              simp only [hcs_cases]; rfl
            have hcsr_j : (c :: d :: t').reverse[j]'(by rw [← hcs_cases]; exact hjr) = cs'.reverse[j] := by
              simp only [hcs_cases]; rfl
            rw [hbranch, hcs_j, hcsr_j]; push_cast; ring
          · have hjd : ¬ j < diff.length := fun h0 => hj (hdiff_len ▸ h0)
            have hjr : ¬ j < cs'.reverse.length := fun h0 => hj (List.length_reverse ▸ h0)
            simp only [hjd, hj, hjr, ↓reduceDIte]; ring
        by_cases hlt : |b₀| < |bm|
        · simp only [hlt, ↓reduceIte] at h
          obtain ⟨k', hk', hk_eq⟩ := Option.map_eq_some_iff.mp h
          have hdiff_tail_eq :
              (List.zipWith (fun a b => bm * a - b₀ * b) (b₀ :: d :: t') (b₀ :: d :: t').reverse).tail =
                diff.tail := by
            dsimp only [diff]; simp only [b₀, hlt, ↓reduceIte]
          rw [hdiff_tail_eq] at hk'
          have htail_eq : polyOfRatList diff.tail = (polyOfRatList diff).divX := by
            ext j
            rw [polyOfRatList_coeff, Polynomial.coeff_divX, polyOfRatList_coeff]
            split_ifs with h1 h2
            · revert h1 h2
              cases diff with
              | nil => intro h1 _; exact absurd h1 (by simp)
              | cons _ _ => intro _ _; rfl
            · rw [List.length_tail] at h1; exact absurd (by lia : j + 1 < diff.length) h2
            · rw [List.length_tail] at h1; exact absurd (by lia : j < diff.length - 1) h1
            · rfl
          have hbranch : ∀ x y, (if |b₀| < |bm| then bm * x - b₀ * y else b₀ * x - bm * y) = bm * x - b₀ * y :=
            fun x y => by simp only [hlt, ↓reduceIte]
          have hq_eq : polyOfRatList diff.tail =
              (Polynomial.C (polyOfRatList cs').leadingCoeff * polyOfRatList cs' -
                Polynomial.C ((polyOfRatList cs').coeff 0) * polyRecip (polyOfRatList cs')).divX := by
            rw [htail_eq, hdiff_eq bm b₀ hbranch, hc0_eq, hbm_eq]
          obtain ⟨_, hq_sph, hq_cnt⟩ := ih diff.tail k' hk'
          rw [hq_eq] at hq_sph hq_cnt
          have hpivot : |(polyOfRatList cs').coeff 0| < |(polyOfRatList cs').leadingCoeff| := by
            rw [hc0_eq, hbm_eq]; exact_mod_cast hlt
          have hsph : ∀ u ∈ Metric.sphere (0 : ℂ) 1,
              ((polyOfRatList cs').map Complex.ofRealHom).eval u ≠ 0 := fun u hu h0 => by
            have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu
            have hrec0 : ((polyRecip (polyOfRatList cs')).map Complex.ofRealHom).eval u = 0 := by
              rw [← norm_eq_zero, norm_polyRecip_unitCircle _ hu_norm, h0, norm_zero]
            have hF0 : ((Polynomial.C (polyOfRatList cs').leadingCoeff * polyOfRatList cs' -
                Polynomial.C ((polyOfRatList cs').coeff 0) * polyRecip (polyOfRatList cs')).map
                Complex.ofRealHom).eval u = 0 := by
              rw [eval_C_mul_sub_eq, h0, hrec0, mul_zero, mul_zero, sub_zero]
            have hdiv := Polynomial.divX_mul_X_add (Polynomial.C (polyOfRatList cs').leadingCoeff * polyOfRatList cs' -
                Polynomial.C ((polyOfRatList cs').coeff 0) * polyRecip (polyOfRatList cs'))
            have hcoeff0 : (Polynomial.C (polyOfRatList cs').leadingCoeff * polyOfRatList cs' -
                Polynomial.C ((polyOfRatList cs').coeff 0) * polyRecip (polyOfRatList cs')).coeff 0 = 0 := by
              rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, polyRecip,
                Polynomial.coeff_zero_reverse]
              ring
            rw [hcoeff0, Polynomial.C_0, add_zero] at hdiv
            have hq0 : ((Polynomial.C (polyOfRatList cs').leadingCoeff * polyOfRatList cs' -
                Polynomial.C ((polyOfRatList cs').coeff 0) * polyRecip (polyOfRatList cs')).divX.map
                Complex.ofRealHom).eval u * u = 0 := by
              conv_lhs => rhs; rw [← Polynomial.eval_X (R := ℂ) (x := u), ← Polynomial.map_X Complex.ofRealHom]
              rw [← Polynomial.eval_mul, ← Polynomial.map_mul, hdiv]
              exact hF0
            have hu_ne : u ≠ 0 := fun hz => by rw [hz, norm_zero] at hu_norm; exact zero_ne_one hu_norm
            exact hq_sph u hu ((mul_eq_zero.mp hq0).resolve_right hu_ne)
          have hstep := schurCohn_step_lt hdeg1 hpivot hsph
          rw [← hcs'_eq]
          refine ⟨hp_ne, hsph, ?_⟩
          rw [hstep.2.2.2.2, hq_cnt, ← hk_eq]
        · by_cases hgt : |bm| < |b₀|
          · simp only [hlt, hgt, ↓reduceIte] at h
            have hdiff_drop_eq :
                (List.zipWith (fun a b => b₀ * a - bm * b) (b₀ :: d :: t') (b₀ :: d :: t').reverse).dropLast =
                  diff.dropLast := by
              dsimp only [diff]; simp only [b₀, hlt, ↓reduceIte]
            rw [hdiff_drop_eq] at h
            have hdrop_eq : polyOfRatList diff.dropLast = polyOfRatList diff := by
              have hbranch : ∀ x y, (if |b₀| < |bm| then bm * x - b₀ * y else b₀ * x - bm * y) = b₀ * x - bm * y :=
                fun x y => by simp only [hlt, ↓reduceIte]
              have htop0 : (polyOfRatList diff).coeff (diff.length - 1) = 0 := by
                rw [hdiff_eq b₀ bm hbranch, hdiff_len, ← hp_deg, Polynomial.coeff_sub,
                  Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_natDegree, hbm_eq,
                  polyRecip, Polynomial.coeff_reverse, Polynomial.revAt_le (le_refl _), Nat.sub_self, hc0_eq]
                ring
              ext j
              rw [polyOfRatList_coeff, polyOfRatList_coeff]
              split_ifs with h1 h2
              · rw [List.getElem_dropLast]
              · rw [List.length_dropLast] at h1; exact absurd (by lia : j < diff.length) h2
              · rw [List.length_dropLast] at h1
                have hje : j = diff.length - 1 := by lia
                subst hje
                have hcoeff_eq := polyOfRatList_coeff diff (diff.length - 1)
                simp only [show diff.length - 1 < diff.length by lia, ↓reduceDIte, htop0] at hcoeff_eq
                exact hcoeff_eq
              · rfl
            have hbranch : ∀ x y, (if |b₀| < |bm| then bm * x - b₀ * y else b₀ * x - bm * y) = b₀ * x - bm * y :=
              fun x y => by simp only [hlt, ↓reduceIte]
            have hq_eq : polyOfRatList diff.dropLast =
                Polynomial.C ((polyOfRatList cs').coeff 0) * polyOfRatList cs' -
                  Polynomial.C (polyOfRatList cs').leadingCoeff * polyRecip (polyOfRatList cs') := by
              rw [hdrop_eq, hdiff_eq b₀ bm hbranch, hc0_eq, hbm_eq]
            obtain ⟨_, hq_sph, hq_cnt⟩ := ih diff.dropLast k h
            rw [hq_eq] at hq_sph hq_cnt
            have hpivot : |(polyOfRatList cs').leadingCoeff| < |(polyOfRatList cs').coeff 0| := by
              rw [hc0_eq, hbm_eq]; exact_mod_cast hgt
            have hsph : ∀ u ∈ Metric.sphere (0 : ℂ) 1,
                ((polyOfRatList cs').map Complex.ofRealHom).eval u ≠ 0 := fun u hu h0 => by
              have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu
              have hrec0 : ((polyRecip (polyOfRatList cs')).map Complex.ofRealHom).eval u = 0 := by
                rw [← norm_eq_zero, norm_polyRecip_unitCircle _ hu_norm, h0, norm_zero]
              exact hq_sph u hu (by rw [eval_C_mul_sub_eq, h0, hrec0, mul_zero, mul_zero, sub_zero])
            have hstep := schurCohn_step_gt hdeg1 hpivot hsph
            rw [← hcs'_eq]
            refine ⟨hp_ne, hsph, ?_⟩
            rw [hstep.2.2.2, hq_cnt]
          · simp [hlt, hgt] at h

-- ============================================================================
-- SECTION 3: CONTINUOUS HOMOTOPY ROUCHÉ INVARIANCE ACROSS `v ∈ [0, 1]`
-- ============================================================================

/-- **Continuous Homotopy Rouché Invariance (`homotopy_ball_zeroCount_const`):**
    If a degree-bounded family `P : ℝ → ℂ[X]` has continuous coefficients on `Icc 0 1` and
    never vanishes on `sphere c R` (`0 < R`) for any `v ∈ Icc 0 1`, then
    `polyDiskZeroCount (P v) c R` is constant across `v ∈ [0, 1]`. -/
theorem homotopy_ball_zeroCount_const {D : ℕ} (P : ℝ → ℂ[X]) {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hdeg : ∀ v ∈ Set.Icc (0 : ℝ) 1, (P v).natDegree ≤ D)
    (hcont : ∀ j ≤ D, ContinuousOn (fun v : ℝ => (P v).coeff j) (Set.Icc 0 1))
    (hnonvan : ∀ v ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ Metric.sphere c R, (P v).eval z ≠ 0) :
    ∀ v ∈ Set.Icc (0 : ℝ) 1, polyDiskZeroCount (P v) c R = polyDiskZeroCount (P 0) c R := by
  let S : Set ℝ := {v ∈ Set.Icc (0 : ℝ) 1 | polyDiskZeroCount (P v) c R = polyDiskZeroCount (P 0) c R}
  let T : Set ℝ := {v ∈ Set.Icc (0 : ℝ) 1 | polyDiskZeroCount (P v) c R ≠ polyDiskZeroCount (P 0) c R}
  have hloc : ∀ v₀ ∈ Set.Icc (0 : ℝ) 1, ∃ δ > 0, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      dist v v₀ < δ → polyDiskZeroCount (P v) c R = polyDiskZeroCount (P v₀) c R := by
    intro v₀ hv₀
    have hs_ne : (Metric.sphere c R).Nonempty := ⟨c + (R : ℂ), by
      rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hR]⟩
    obtain ⟨ζ, hζ_mem, hζ_min⟩ := (isCompact_sphere c R).exists_isMinOn hs_ne
      (P v₀).continuous.norm.continuousOn
    set m : ℝ := ‖(P v₀).eval ζ‖
    have hm_pos : 0 < m := norm_pos_iff.mpr (hnonvan v₀ hv₀ ζ hζ_mem)
    let M : ℝ := max 1 (‖c‖ + R)
    have hM1 : 1 ≤ M := le_max_left _ _
    have hcont_sum : ContinuousOn (fun v : ℝ =>
        ∑ j ∈ Finset.range (D + 1), ‖(P v).coeff j - (P v₀).coeff j‖ * M ^ D) (Set.Icc 0 1) :=
      continuousOn_finsetSum _ fun j hj =>
        (((hcont j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).sub continuousOn_const).norm).mul
          continuousOn_const
    have hval0 : (∑ j ∈ Finset.range (D + 1), ‖(P v₀).coeff j - (P v₀).coeff j‖ * M ^ D) = 0 := by simp
    have hnhds := Metric.continuousWithinAt_iff.mp (hcont_sum v₀ hv₀) m hm_pos
    rw [hval0] at hnhds
    obtain ⟨δ, hδ_pos, hδ⟩ := hnhds
    refine ⟨δ, hδ_pos, fun v hv hdist => ?_⟩
    have hsum_lt : (∑ j ∈ Finset.range (D + 1), ‖(P v).coeff j - (P v₀).coeff j‖ * M ^ D) < m := by
      have h1 := hδ hv hdist
      rw [dist_zero_right, Real.norm_of_nonneg (Finset.sum_nonneg fun j _ => by positivity)] at h1
      exact h1
    have hbound : ∀ z ∈ Metric.sphere c R, ‖(P v).eval z - (P v₀).eval z‖ < ‖(P v₀).eval z‖ := by
      intro z hz
      have hz_norm : ‖z‖ ≤ M := by
        have hzd : ‖z - c‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
        calc ‖z‖ = ‖(z - c) + c‖ := by ring_nf
          _ ≤ ‖z - c‖ + ‖c‖ := norm_add_le _ _
          _ ≤ M := by rw [hzd, add_comm]; exact le_max_right _ _
      have hsum_ev : ∀ w ∈ Set.Icc (0 : ℝ) 1,
          (P w).eval z = ∑ j ∈ Finset.range (D + 1), (P w).coeff j * z ^ j := fun w hw => by
        rw [Polynomial.eval_eq_sum_range]
        exact Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (hdeg w hw))) fun j _ hj => by
          rw [Finset.mem_range, not_lt] at hj
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hj, zero_mul]
      rw [hsum_ev v hv, hsum_ev v₀ hv₀, ← Finset.sum_sub_distrib]
      have hle_err : ‖∑ j ∈ Finset.range (D + 1), ((P v).coeff j * z ^ j - (P v₀).coeff j * z ^ j)‖ ≤
          ∑ j ∈ Finset.range (D + 1), ‖(P v).coeff j - (P v₀).coeff j‖ * M ^ D := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
        rw [← sub_mul, norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg z) hz_norm j).trans
          (pow_le_pow_right₀ hM1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))) (norm_nonneg _)
      have hζ_le : m ≤ ‖(P v₀).eval z‖ := hζ_min hz
      rw [hsum_ev v₀ hv₀] at hζ_le
      exact lt_of_le_of_lt hle_err (lt_of_lt_of_le hsum_lt hζ_le)
    have hPv0_ne : P v₀ ≠ 0 := fun h0 => hnonvan v₀ hv₀ ζ hζ_mem (by rw [h0, Polynomial.eval_zero])
    have hPv_ne : P v ≠ 0 := fun h0 => hnonvan v hv ζ hζ_mem (by rw [h0, Polynomial.eval_zero])
    exact (rouche_poly_ball_zeroCount_eq hPv0_ne hPv_ne hR hbound).2
  let S₀ : Set ℝ := {v ∈ Set.Icc (0 : ℝ) 1 | ∀ w ∈ Set.Icc (0 : ℝ) v,
    polyDiskZeroCount (P w) c R = polyDiskZeroCount (P 0) c R}
  have h0_mem : (0 : ℝ) ∈ S₀ := by
    refine ⟨⟨le_rfl, zero_le_one⟩, fun w hw => ?_⟩
    have hw0 : w = 0 := le_antisymm hw.2 hw.1
    rw [hw0]
  have hS₀_ne : S₀.Nonempty := ⟨0, h0_mem⟩
  have hS₀_bdd : BddAbove S₀ := ⟨1, fun _ hv => hv.1.2⟩
  set v_star : ℝ := sSup S₀
  have hv_star_mem : v_star ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_csSup hS₀_bdd h0_mem, csSup_le hS₀_ne fun _ hv => hv.1.2⟩
  have hv_star_cnt : polyDiskZeroCount (P v_star) c R = polyDiskZeroCount (P 0) c R := by
    rcases eq_or_lt_of_le hv_star_mem.1 with h0 | hpos
    · rw [← h0]
    · obtain ⟨δ, hδ_pos, hδ⟩ := hloc v_star hv_star_mem
      obtain ⟨a, ha_mem, ha_lt⟩ := exists_lt_of_lt_csSup hS₀_ne (sub_lt_self v_star hδ_pos)
      have ha_le : a ≤ v_star := le_csSup hS₀_bdd ha_mem
      have hdist : dist a v_star < δ := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ha_le)]; linarith
      rw [← hδ a ha_mem.1 hdist]
      exact ha_mem.2 a ⟨ha_mem.1.1, le_rfl⟩
  have hv_star_in : v_star ∈ S₀ := by
    refine ⟨hv_star_mem, fun w hw => ?_⟩
    rcases eq_or_lt_of_le hw.2 with rfl | hlt
    · exact hv_star_cnt
    · obtain ⟨a, ha_mem, ha_gt⟩ := exists_lt_of_lt_csSup hS₀_ne hlt
      exact ha_mem.2 w ⟨hw.1, ha_gt.le⟩
  have hv_star_eq_one : v_star = 1 := by
    by_contra hne
    have hv_lt : v_star < 1 := lt_of_le_of_ne hv_star_mem.2 hne
    obtain ⟨δ, hδ_pos, hδ⟩ := hloc v_star hv_star_mem
    let v₁ : ℝ := min 1 (v_star + δ / 2)
    have hv₁_gt : v_star < v₁ := lt_min hv_lt (by linarith)
    have hv₁_mem : v₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans hv_star_mem.1 hv₁_gt.le, min_le_left _ _⟩
    have hv₁_in : v₁ ∈ S₀ := by
      refine ⟨hv₁_mem, fun w hw => ?_⟩
      rcases le_or_gt w v_star with hw_le | hw_gt
      · exact hv_star_in.2 w ⟨hw.1, hw_le⟩
      · have hw_le1 : w ≤ 1 := hw.2.trans (min_le_left _ _)
        have hw_le2 : w ≤ v_star + δ / 2 := hw.2.trans (min_le_right _ _)
        have hdist : dist w v_star < δ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hw_gt)]; linarith
        rw [hδ w ⟨hw.1, hw_le1⟩ hdist, hv_star_cnt]
    exact absurd (le_csSup hS₀_bdd hv₁_in) (not_le_of_gt hv₁_gt)
  intro v hv
  exact hv_star_in.2 v ⟨hv.1, hv.2.trans_eq hv_star_eq_one.symm⟩

/-- **Homotopy + Tail Rouché Certificate (`homotopy_tail_cert_of_norm_bound`):**
    If a continuous family `P : ℝ → ℂ[X]` never vanishes on `sphere c R` across `v ∈ [0, 1]`,
    and `Q : ℂ[X]` satisfies `‖Q.eval z - (P 1).eval z‖ < ‖(P 1).eval z‖` on `sphere c R`,
    then `polyDiskZeroCount Q c R = polyDiskZeroCount (P 0) c R`. -/
theorem homotopy_tail_cert_of_norm_bound {D : ℕ} (P : ℝ → ℂ[X]) (Q : ℂ[X])
    {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hdeg : ∀ v ∈ Set.Icc (0 : ℝ) 1, (P v).natDegree ≤ D)
    (hcont : ∀ j ≤ D, ContinuousOn (fun v : ℝ => (P v).coeff j) (Set.Icc 0 1))
    (hnonvan : ∀ v ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ Metric.sphere c R, (P v).eval z ≠ 0)
    (htail : ∀ z ∈ Metric.sphere c R, ‖Q.eval z - (P 1).eval z‖ < ‖(P 1).eval z‖) :
    polyDiskZeroCount Q c R = polyDiskZeroCount (P 0) c R := by
  have hs_ne : (Metric.sphere c R).Nonempty := ⟨c + (R : ℂ), by
    rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hR]⟩
  obtain ⟨z₀, hz₀⟩ := hs_ne
  have hP1_ne : P 1 ≠ 0 := fun h0 =>
    hnonvan 1 ⟨zero_le_one, le_rfl⟩ z₀ hz₀ (by rw [h0, Polynomial.eval_zero])
  have hQ_ne : Q ≠ 0 := fun h0 => by
    have hlt := htail z₀ hz₀
    rw [h0, Polynomial.eval_zero, zero_sub, norm_neg] at hlt
    exact (lt_irrefl _ hlt).elim
  have hrouche := (rouche_poly_ball_zeroCount_eq hP1_ne hQ_ne hR htail).2
  rw [hrouche]
  exact homotopy_ball_zeroCount_const P hR hdeg hcont hnonvan 1 ⟨zero_le_one, le_rfl⟩

end

#print axioms norm_polyRecip_unitCircle
#print axioms schurCohn_step_lt
#print axioms schurCohn_step_gt
#print axioms schurCohnCountList_sound
#print axioms homotopy_ball_zeroCount_const
#print axioms homotopy_tail_cert_of_norm_bound

end ExactFlickerTheorem.RiemannHypothesis.Research.SchurCohnUnitDiskPrelims
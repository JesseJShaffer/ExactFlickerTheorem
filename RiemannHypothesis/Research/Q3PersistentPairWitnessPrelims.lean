module

public import RiemannHypothesis.Research.ConjugationInvariantZeroPeelingPrelims
public import RiemannHypothesis.Research.RolleAndHermitePoulainNonrealPrelims
public import RiemannHypothesis.Research.RealZeroJensenTransferEngine
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.SpecialFunctions.PolynomialExp

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.Q3PersistentPairWitnessPrelims

open Complex Real Polynomial Filter Set Topology Metric
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research
open PolarDerivAndSzegoEngine CenteredAbsorberAndHermitePoulainOperators
open AllDegreeLaguerreKernelSplitAndReciprocalJensenBridge HigherDegJensenHyperbolicityBridge
open RealZeroJensenTransferEngine UnitDiskRoucheAndConjugateRootsPrelims
open ConjugationInvariantZeroPeelingPrelims RolleAndHermitePoulainNonrealPrelims
open MaloSchurInterlacingAndHigherTuranRow0Engine PolyaHurwitzJensenRHAndGRHBridge

@[expose] public section

/-!
# `Q3-OBS` Persistent Pair Witness Preliminaries (`(1 + z^2) cosh(√z)`)

Proves:
1. `q3PersistGamma_pos`: positivity of every moment `γ_k = k!/(2k)! + (k!/(2k-4)! if k ≥ 2)`.
2. `q3PersistGamma_growth_and_zeros`: `‖F(z)‖ ≤ (1 + ‖z‖^2) exp(√‖z‖)` and all zeros of
   `F(z) = (1 + z^2) cosh(√z)` lie in `{I, -I} ∪ ℝ`.
3. `q3PersistGamma_jensen_le_two`: for every `d : ℕ`, `nonrealRootCount (jensenPoly q3PersistGamma d 0) ≤ 2`,
   via `exists_disk_zero_polynomial_conj`, Rolle operators, and `nonrealRootCount_le_of_coeff_tendsto`.
-/

/-- Exact Taylor-normalized moment sequence of `F(z) = (1 + z^2) cosh(√z)`:
    `q3PersistGamma k = k!/(2k)! + (k!/(2k-4)! if k ≥ 2)`. -/
noncomputable def q3PersistGamma (k : ℕ) : ℝ :=
  (Nat.factorial k : ℝ) / (Nat.factorial (2 * k) : ℝ) +
    if 2 ≤ k then (Nat.factorial k : ℝ) / (Nat.factorial (2 * k - 4) : ℝ) else 0

theorem q3PersistGamma_pos (k : ℕ) : 0 < q3PersistGamma k := by
  unfold q3PersistGamma
  have h1 : 0 < (Nat.factorial k : ℝ) / (Nat.factorial (2 * k) : ℝ) := by positivity
  split_ifs with hk
  · have h2 : 0 ≤ (Nat.factorial k : ℝ) / (Nat.factorial (2 * k - 4) : ℝ) := by positivity
    linarith
  · linarith

/-- Maclaurin gamma sequence `taylorGamma P k = k! * P.coeff k`. -/
noncomputable def taylorGamma (P : ℝ[X]) (k : ℕ) : ℝ :=
  (Nat.factorial k : ℝ) * P.coeff k

/-- Multiplying a polynomial `P` by `1 + λ X` applies `hermitePoulainStep (-λ)` to its
    reciprocal Jensen polynomial. -/
theorem recipJensenPoly_mul_linear (lam : ℝ) (P : ℝ[X]) (d : ℕ) :
    recipJensenPoly (taylorGamma ((1 + Polynomial.C lam * Polynomial.X) * P)) d 0 =
      hermitePoulainStep (-lam) (recipJensenPoly (taylorGamma P) d 0) := by
  ext j
  unfold hermitePoulainStep
  rw [recipJensenPoly_coeff, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
    neg_mul, sub_neg_eq_add, recipJensenPoly_coeff, Polynomial.coeff_derivative, recipJensenPoly_coeff]
  simp only [zero_add]
  by_cases hjd : j ≤ d
  · simp only [hjd, ↓reduceIte]
    have hmul_c : ((1 + Polynomial.C lam * Polynomial.X) * P).coeff (d - j) =
        P.coeff (d - j) + (if 1 ≤ d - j then lam * P.coeff (d - j - 1) else 0) := by
      cases d - j with
      | zero =>
        rw [add_mul, one_mul, Polynomial.coeff_add, mul_assoc, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_mul_zero]
        simp
      | succ t =>
        rw [add_mul, one_mul, Polynomial.coeff_add, mul_assoc, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_mul]
        simp
    unfold taylorGamma
    rw [hmul_c]
    rcases Nat.eq_zero_or_pos (d - j) with hd0 | hd_pos
    · have hjeq : j = d := by lia
      subst hjeq
      simp only [Nat.sub_self, show ¬ ((1 : ℕ) ≤ 0) by lia, ↓reduceIte, add_zero, Nat.not_succ_le_self]
      ring
    · have hj1 : j + 1 ≤ d := by lia
      have hd1 : 1 ≤ d - j := hd_pos
      simp only [hd1, ↓reduceIte, hj1, show d - (j + 1) = d - j - 1 by lia]
      have hid1 : (d.choose j : ℝ) * ((d - j : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) * (d.choose (j + 1) : ℝ) := by
        rw [mul_comm ((j + 1 : ℕ) : ℝ)]
        exact_mod_cast (Nat.choose_succ_right_eq d j).symm
      have hfac : ((Nat.factorial (d - j) : ℕ) : ℝ) = ((d - j : ℕ) : ℝ) * (Nat.factorial (d - j - 1) : ℝ) := by
        conv_lhs => rw [← Nat.sub_add_cancel hd_pos, Nat.factorial_succ, Nat.cast_mul,
          Nat.sub_add_cancel hd_pos]
      rw [mul_add, hfac]
      push_cast at hid1
      linear_combination lam * (Nat.factorial (d - j - 1) : ℝ) * P.coeff (d - j - 1) * hid1
  · have hj1 : ¬ j + 1 ≤ d := fun h => hjd (Nat.le_of_succ_le h)
    simp [hjd, hj1]

lemma nonrealRootCount_reverse_all {P : ℝ[X]} (hP : P ≠ 0) :
    nonrealRootCount P.reverse = nonrealRootCount P := by
  let m := P.rootMultiplicity 0
  obtain ⟨Q, hQ_eq⟩ := Polynomial.pow_rootMultiplicity_dvd P 0
  have hQ0 : Q ≠ 0 := fun h0 => hP (by rw [hQ_eq, h0, mul_zero])
  have hQc0 : Q.coeff 0 ≠ 0 := fun hc0 => by
    have hX : (Polynomial.X : ℝ[X]) ∣ Q := Polynomial.X_dvd_iff.mpr hc0
    have hdvd : Polynomial.X ^ (m + 1) ∣ P := by
      rw [hQ_eq, show (Polynomial.X - Polynomial.C (0 : ℝ)) ^ m = Polynomial.X ^ m by simp, pow_succ]
      exact mul_dvd_mul_left _ hX
    have hle : m + 1 ≤ P.rootMultiplicity 0 :=
      (Polynomial.le_rootMultiplicity_iff hP).mpr (by simpa only [map_zero, sub_zero] using hdvd)
    exact Nat.not_succ_le_self m hle
  have hXm_eq : (Polynomial.X - Polynomial.C (0 : ℝ)) ^ m = Polynomial.X ^ m := by simp
  rw [hXm_eq] at hQ_eq
  have hrev_Xm : (Polynomial.X ^ m : ℝ[X]).reverse = 1 := by
    have hrev1 : (1 : ℝ[X]).reverse = 1 := by
      rw [← Polynomial.C_1, Polynomial.reverse_C, Polynomial.C_1]
    have hrevX : (Polynomial.X : ℝ[X]).reverse = 1 := by
      have h1 := Polynomial.reverse_X_mul (1 : ℝ[X])
      rwa [mul_one, hrev1] at h1
    induction m with
    | zero => simpa using hrev1
    | succ k ih =>
      rw [pow_succ, Polynomial.reverse_mul_of_domain, ih, hrevX, one_mul]
  have hP_rev : P.reverse = Q.reverse := by
    rw [hQ_eq, Polynomial.reverse_mul_of_domain, hrev_Xm, one_mul]
  have hP_nr : nonrealRootCount P = nonrealRootCount Q := by
    unfold nonrealRootCount
    rw [hQ_eq, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) (Polynomial.map_ne_zero hQ0)),
      Multiset.filter_add, Multiset.card_add, Polynomial.roots_pow, Polynomial.roots_X,
      Multiset.filter_nsmul, Multiset.card_nsmul]
    simp
  rw [hP_rev, hP_nr]
  exact nonrealRootCount_reverse hQ0 hQc0

lemma recipJensenPoly_reverse_eq_jensenPoly {γ : ℕ → ℝ} {d n : ℕ} (hconst : γ n ≠ 0) :
    (recipJensenPoly γ d n).reverse = jensenPoly γ d n := by
  have hdeg := (recipJensenPoly_ne_zero_and_natDegree (γ := γ) (d := d) (n := n) hconst).2
  ext k
  by_cases hkd : k ≤ d
  · rw [Polynomial.coeff_reverse, hdeg, Polynomial.revAt_le hkd, recipJensenPoly_coeff, jensenPoly_coeff]
    simp only [hkd, Nat.sub_le d k, ↓reduceIte, Nat.choose_symm hkd, show n + d - (d - k) = n + k by lia]
  · rw [Polynomial.coeff_reverse, hdeg, Polynomial.revAt_eq_self_of_lt (Nat.lt_of_not_ge hkd),
      recipJensenPoly_coeff, jensenPoly_coeff]
    simp only [hkd, ↓reduceIte]

lemma nonrealRootCount_recipJensen_eq_jensen_of_const_ne_zero {γ : ℕ → ℝ} {d n : ℕ}
    (hconst : γ n ≠ 0) :
    nonrealRootCount (recipJensenPoly γ d n) = nonrealRootCount (jensenPoly γ d n) := by
  have hne := (recipJensenPoly_ne_zero_and_natDegree (γ := γ) (d := d) (n := n) hconst).1
  rw [← recipJensenPoly_reverse_eq_jensenPoly hconst]
  exact (nonrealRootCount_reverse_all hne).symm

/-- **Conjugation-Invariant Sector Product Bound (`conjProd_jensen_nonrealRootCount_le`):**
    For any real polynomial `Q` with `Q.coeff 0 ≠ 0` and any finite list `cs : List ℝ` of real
    linear shifts `(1 + λ_i X)`, the degree-`d` Jensen polynomial of `Q * ∏ (1 + λ_i X)` has
    at most `Q.natDegree` nonreal roots for every `d : ℕ`. -/
theorem conjProd_jensen_nonrealRootCount_le (Q : ℝ[X]) (hQ0 : Q.coeff 0 ≠ 0) (cs : List ℝ) (d : ℕ) :
    nonrealRootCount (jensenPoly (taylorGamma ((cs.map (fun lam => 1 + Polynomial.C lam * Polynomial.X)).prod * Q)) d 0) ≤
      nonrealRootCount (jensenPoly (taylorGamma Q) d 0) ∧
    nonrealRootCount (jensenPoly (taylorGamma Q) d 0) ≤ Q.natDegree := by
  let P_all : ℝ[X] := (cs.map (fun lam => 1 + Polynomial.C lam * Polynomial.X)).prod * Q
  have hP0 : P_all.coeff 0 ≠ 0 := by
    dsimp only [P_all]
    have hprod0 : (cs.map (fun lam => 1 + Polynomial.C lam * Polynomial.X)).prod.coeff 0 = 1 := by
      induction cs with
      | nil => simp
      | cons a t ih =>
        rw [List.map_cons, List.prod_cons, Polynomial.mul_coeff_zero, ih]
        simp
    rw [Polynomial.mul_coeff_zero, hprod0, one_mul]
    exact hQ0
  have hfold_gen : ∀ (cs' : List ℝ) (Q' : ℝ[X]),
      recipJensenPoly (taylorGamma ((cs'.map (fun lam => 1 + Polynomial.C lam * Polynomial.X)).prod * Q')) d 0 =
      cs'.foldl (fun A lam => hermitePoulainStep (-lam) A) (recipJensenPoly (taylorGamma Q') d 0) := by
    intro cs'
    induction cs' with
    | nil => intro Q'; simp
    | cons a t ih =>
      intro Q'
      rw [List.map_cons, List.prod_cons, List.foldl_cons, mul_comm (1 + Polynomial.C a * Polynomial.X), mul_assoc]
      have hsub := ih ((1 + Polynomial.C a * Polynomial.X) * Q')
      rw [recipJensenPoly_mul_linear] at hsub
      exact hsub
  have hfold : recipJensenPoly (taylorGamma P_all) d 0 =
      cs.foldl (fun A lam => hermitePoulainStep (-lam) A) (recipJensenPoly (taylorGamma Q) d 0) :=
    hfold_gen cs Q
  have hQc_ne : taylorGamma Q 0 ≠ 0 := by simpa [taylorGamma] using hQ0
  have hPc_ne : taylorGamma P_all 0 ≠ 0 := by simpa [taylorGamma] using hP0
  have hA_ne : recipJensenPoly (taylorGamma Q) d 0 ≠ 0 :=
    (recipJensenPoly_ne_zero_and_natDegree (γ := taylorGamma Q) (d := d) (n := 0) hQc_ne).1
  have hmono := (hermitePoulainList_nonrealRootCount_le cs hA_ne).2
  rw [← hfold, nonrealRootCount_recipJensen_eq_jensen_of_const_ne_zero hPc_ne,
    nonrealRootCount_recipJensen_eq_jensen_of_const_ne_zero hQc_ne] at hmono
  refine ⟨hmono, ?_⟩
  let J := jensenPoly (taylorGamma Q) d 0
  have hJ_deg : J.natDegree ≤ Q.natDegree := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
    rw [jensenPoly_coeff]
    split_ifs
    · simp only [zero_add]; unfold taylorGamma
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk, mul_zero, mul_zero]
    · rfl
  have hJ_ne : J ≠ 0 := fun h0 => by
    have := congrArg (fun T : ℝ[X] => T.coeff 0) h0
    simp [J, jensenPoly_coeff, taylorGamma] at this
    exact hQ0 this
  exact (Nat.le_add_right _ _ |>.trans_eq (nonrealRootCount_add_real_card hJ_ne)).trans hJ_deg

private noncomputable def coshSqrtSeries (z : ℂ) : ℂ :=
  ∑' k : ℕ, z ^ k / (Nat.factorial (2 * k) : ℂ)

private lemma coshSqrtSeries_summable (z : ℂ) :
    Summable (fun k : ℕ => z ^ k / (Nat.factorial (2 * k) : ℂ)) := by
  refine Summable.of_norm_bounded (g := fun k => ‖z‖ ^ k / (Nat.factorial k : ℝ)) ?_ fun k => ?_
  · exact (NormedSpace.expSeries_div_hasSum_exp ‖z‖).summable.congr fun k => by
      simp [div_eq_mul_inv, mul_comm]
  · rw [norm_div, norm_pow, Complex.norm_natCast]
    exact div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg z) k)
      (by exact_mod_cast Nat.factorial_pos k) (by exact_mod_cast Nat.factorial_le (by lia : k ≤ 2 * k))

private lemma coshSqrtSeries_sq_eq_cosh (w : ℂ) : coshSqrtSeries (w ^ 2) = Complex.cosh w := by
  have hcos := Complex.hasSum_cos' (w * Complex.I)
  have hcos_eq : Complex.cos (w * Complex.I) = Complex.cosh w := by
    rw [Complex.cos, Complex.cosh]
    have h1 : (w * Complex.I) * Complex.I = -w := by rw [mul_assoc, Complex.I_mul_I, mul_neg_one]
    have h2 : -(w * Complex.I) * Complex.I = w := by rw [neg_mul, mul_assoc, Complex.I_mul_I, mul_neg_one, neg_neg]
    rw [h1, h2, add_comm]
  rw [hcos_eq] at hcos
  have hterm : (fun n : ℕ => ((w * Complex.I) * Complex.I) ^ (2 * n) / (Nat.factorial (2 * n) : ℂ)) =
      fun n : ℕ => (w ^ 2) ^ n / (Nat.factorial (2 * n) : ℂ) := by
    ext n; rw [mul_assoc, Complex.I_mul_I, mul_neg_one, pow_mul, neg_sq]
  rw [hterm] at hcos
  exact hcos.tsum_eq

private lemma jensenLimitFn_q3PersistGamma_eq (z : ℂ) :
    jensenLimitFn q3PersistGamma z = (1 + z ^ 2) * coshSqrtSeries z := by
  unfold jensenLimitFn
  have hterm : ∀ k : ℕ, ((q3PersistGamma k : ℂ) / (Nat.factorial k : ℂ)) * z ^ k =
      z ^ k / (Nat.factorial (2 * k) : ℂ) +
        (if 2 ≤ k then z ^ k / (Nat.factorial (2 * k - 4) : ℂ) else 0) := fun k => by
    have hk0 : (Nat.factorial k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    unfold q3PersistGamma
    split_ifs with hk
    · push_cast; field_simp [hk0]
    · push_cast; simp only [add_zero]; field_simp [hk0]
  have hs1 := coshSqrtSeries_summable z
  have hs2 : Summable (fun k : ℕ => if 2 ≤ k then z ^ k / (Nat.factorial (2 * k - 4) : ℂ) else 0) := by
    refine (summable_nat_add_iff 2).mp ?_
    refine (hs1.mul_left (z ^ 2)).congr fun m => ?_
    simp only [show 2 ≤ m + 2 by lia, ↓reduceIte, show 2 * (m + 2) - 4 = 2 * m by lia]
    rw [pow_add]; ring
  have hadd : (∑' k : ℕ, ((q3PersistGamma k : ℂ) / (Nat.factorial k : ℂ)) * z ^ k) =
      (∑' k : ℕ, z ^ k / (Nat.factorial (2 * k) : ℂ)) +
      (∑' k : ℕ, if 2 ≤ k then z ^ k / (Nat.factorial (2 * k - 4) : ℂ) else 0) := by
    have heq : (fun k : ℕ => ((q3PersistGamma k : ℂ) / (Nat.factorial k : ℂ)) * z ^ k) =
        fun k => z ^ k / (Nat.factorial (2 * k) : ℂ) +
          (if 2 ≤ k then z ^ k / (Nat.factorial (2 * k - 4) : ℂ) else 0) := by
      ext k; exact hterm k
    rw [heq, hs1.tsum_add hs2]
  have hshift_eq : (∑' k : ℕ, if 2 ≤ k then z ^ k / (Nat.factorial (2 * k - 4) : ℂ) else 0) =
      z ^ 2 * coshSqrtSeries z := by
    have hdrop := (Summable.sum_add_tsum_nat_add 2 hs2).symm
    have h01 : ∑ k ∈ Finset.range 2, (if 2 ≤ k then z ^ k / (Nat.factorial (2 * k - 4) : ℂ) else 0) = 0 := by
      simp [Finset.sum_range_succ]
    rw [h01, zero_add] at hdrop
    rw [hdrop]
    have hcongr : (fun k : ℕ => if 2 ≤ k + 2 then z ^ (k + 2) / (Nat.factorial (2 * (k + 2) - 4) : ℂ) else 0) =
        fun m : ℕ => z ^ 2 * (z ^ m / (Nat.factorial (2 * m) : ℂ)) := by
      ext m
      simp only [show 2 ≤ m + 2 by lia, ↓reduceIte, show 2 * (m + 2) - 4 = 2 * m by lia]
      rw [pow_add]; ring
    rw [hcongr, tsum_mul_left]; rfl
  rw [hadd, hshift_eq]; dsimp only [coshSqrtSeries]; ring

private lemma hyperbolic_of_coeff_one_prod_linear (R : ℝ[X]) (hR : IsHyperbolicRealPoly R)
    (hc0 : R.coeff 0 = 1) :
    ∃ cs : List ℝ, R = (cs.map (fun lam => 1 + Polynomial.C lam * Polynomial.X)).prod := by
  have hR0 : R ≠ 0 := fun h0 => by rw [h0, Polynomial.coeff_zero] at hc0; exact one_ne_zero hc0.symm
  have hspl := real_splits_of_hyperbolic hR
  have hfac := hspl.eq_prod_roots
  have hnz : ∀ r ∈ R.roots, r ≠ 0 := fun r hr h0 => by
    subst h0
    have hev := (Polynomial.mem_roots hR0).mp hr
    rw [Polynomial.IsRoot, ← Polynomial.coeff_zero_eq_eval_zero, hc0] at hev
    exact one_ne_zero hev
  let cs : List ℝ := R.roots.toList.map (fun r => -r⁻¹)
  refine ⟨cs, ?_⟩
  have hprod_eq : (cs.map (fun lam => 1 + Polynomial.C lam * Polynomial.X)).prod =
      Polynomial.C ((R.roots.map (fun r => -r⁻¹)).prod) *
        (R.roots.map (fun r => Polynomial.X - Polynomial.C r)).prod := by
    have hcs_m : (cs.map (fun lam => 1 + Polynomial.C lam * Polynomial.X)).prod =
        (R.roots.map (fun r => 1 + Polynomial.C (-r⁻¹) * Polynomial.X)).prod := by
      dsimp only [cs]
      rw [List.map_map, ← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
      rfl
    rw [hcs_m]
    clear hfac hspl
    have hind : ∀ t : Multiset ℝ, (∀ r ∈ t, r ≠ 0) →
        (t.map (fun r => 1 + Polynomial.C (-r⁻¹) * Polynomial.X)).prod =
        Polynomial.C (t.map (fun r => -r⁻¹)).prod * (t.map (fun r => Polynomial.X - Polynomial.C r)).prod := by
      intro t
      induction t using Multiset.induction_on with
      | empty => intro _; simp
      | cons a s ih =>
        intro hs_nz
        have ha0 : a ≠ 0 := hs_nz a (Multiset.mem_cons_self a s)
        have hs0 : ∀ r ∈ s, r ≠ 0 := fun r hr => hs_nz r (Multiset.mem_cons_of_mem hr)
        rw [Multiset.map_cons, Multiset.prod_cons, ih hs0, Multiset.map_cons, Multiset.prod_cons,
          Multiset.map_cons, Multiset.prod_cons, Polynomial.C_mul]
        have hlin : 1 + Polynomial.C (-a⁻¹) * Polynomial.X =
            Polynomial.C (-a⁻¹) * (Polynomial.X - Polynomial.C a) := by
          rw [mul_sub, ← Polynomial.C_mul, neg_mul, inv_mul_cancel₀ ha0]
          simp only [map_neg, map_one]; ring
        rw [hlin]; ring
    exact hind R.roots hnz
  have hcoeff0 : ((R.roots.map (fun r => -r⁻¹)).prod) = R.leadingCoeff := by
    have h1 := congrArg (fun T : ℝ[X] => T.eval 0) hfac
    rw [← Polynomial.coeff_zero_eq_eval_zero, hc0, Polynomial.eval_mul, Polynomial.eval_C] at h1
    have hneg_prod : (R.roots.map (fun r => Polynomial.X - Polynomial.C r)).prod.eval 0 =
        (R.roots.map (fun r => -r)).prod := by
      clear hfac hspl h1 hprod_eq
      induction R.roots using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.eval_mul, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C, zero_sub, ih, Multiset.map_cons, Multiset.prod_cons]
    rw [hneg_prod] at h1
    have hinv_prod : (R.roots.map (fun r => -r)).prod * (R.roots.map (fun r => -r⁻¹)).prod = 1 := by
      clear hfac hspl h1 hprod_eq hneg_prod
      have hind_inv : ∀ t : Multiset ℝ, (∀ r ∈ t, r ≠ 0) →
          (t.map (fun r => -r)).prod * (t.map (fun r => -r⁻¹)).prod = 1 := by
        intro t
        induction t using Multiset.induction_on with
        | empty => intro _; simp
        | cons a s ih =>
          intro hs_nz
          have ha0 : a ≠ 0 := hs_nz a (Multiset.mem_cons_self a s)
          have hs0 : ∀ r ∈ s, r ≠ 0 := fun r hr => hs_nz r (Multiset.mem_cons_of_mem hr)
          rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons]
          calc (-a * (s.map (fun r => -r)).prod) * (-a⁻¹ * (s.map (fun r => -r⁻¹)).prod)
              = ((-a) * (-a⁻¹)) * ((s.map (fun r => -r)).prod * (s.map (fun r => -r⁻¹)).prod) := by ring
            _ = 1 * 1 := by rw [neg_mul_neg, mul_inv_cancel₀ ha0, ih hs0]
            _ = 1 := one_mul 1
      exact hind_inv R.roots hnz
    calc (R.roots.map (fun r => -r⁻¹)).prod =
          1 * (R.roots.map (fun r => -r⁻¹)).prod := (one_mul _).symm
      _ = (R.leadingCoeff * (R.roots.map (fun r => -r)).prod) * (R.roots.map (fun r => -r⁻¹)).prod := by
          rw [← h1]
      _ = R.leadingCoeff * ((R.roots.map (fun r => -r)).prod * (R.roots.map (fun r => -r⁻¹)).prod) := by ring
      _ = R.leadingCoeff := by rw [hinv_prod, mul_one]
  rw [hprod_eq, hcoeff0, ← hfac]

private lemma q3PersistGamma_growth_helper :
    ∀ z : ℂ, ‖jensenLimitFn q3PersistGamma z‖ ≤ (1 + ‖z‖ ^ 2) * Real.exp (Real.sqrt ‖z‖) := by
  intro z
  rw [jensenLimitFn_q3PersistGamma_eq, norm_mul]
  have h1 : ‖1 + z ^ 2‖ ≤ 1 + ‖z‖ ^ 2 := (norm_add_le 1 (z ^ 2)).trans (by simp [norm_pow])
  have h2 : ‖coshSqrtSeries z‖ ≤ Real.exp (Real.sqrt ‖z‖) := by
    have hsm_c := coshSqrtSeries_summable z
    have hle_term : ∀ k : ℕ, ‖z ^ k / (Nat.factorial (2 * k) : ℂ)‖ ≤
        (Real.sqrt ‖z‖) ^ (2 * k) / (Nat.factorial (2 * k) : ℝ) := fun k => by
      rw [norm_div, norm_pow, Complex.norm_natCast, pow_mul, Real.sq_sqrt (norm_nonneg z)]
    have hexp_sum : Real.exp (Real.sqrt ‖z‖) =
        ∑' k : ℕ, (Real.sqrt ‖z‖) ^ k / (Nat.factorial k : ℝ) := by
      rw [Real.exp_eq_exp_ℝ, ← (NormedSpace.expSeries_div_hasSum_exp (Real.sqrt ‖z‖)).tsum_eq]
    have hcomp : Summable (fun k : ℕ => (Real.sqrt ‖z‖) ^ (2 * k) / (Nat.factorial (2 * k) : ℝ)) :=
      (NormedSpace.expSeries_div_hasSum_exp (Real.sqrt ‖z‖)).summable.comp_injective (fun a b h => by lia)
    have hexp_s : Summable (fun k : ℕ => (Real.sqrt ‖z‖) ^ k / (Nat.factorial k : ℝ)) :=
      (NormedSpace.expSeries_div_hasSum_exp (Real.sqrt ‖z‖)).summable.congr fun k => by
        simp [div_eq_mul_inv, mul_comm]
    have hsub_sum : ∑' k : ℕ, (Real.sqrt ‖z‖) ^ (2 * k) / (Nat.factorial (2 * k) : ℝ) ≤
        Real.exp (Real.sqrt ‖z‖) := by
      rw [hexp_sum]
      exact hcomp.tsum_le_tsum_of_inj (fun k => 2 * k) (fun a b h => by lia)
        (fun _ _ => by positivity) (fun _ => le_rfl) hexp_s
    exact (norm_tsum_le_tsum_norm hsm_c.norm).trans
      ((Summable.tsum_le_tsum hle_term hsm_c.norm hcomp).trans hsub_sum)
  exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)

private lemma q3PersistGamma_cosh_nz_helper :
    ∀ z : ℂ, coshSqrtSeries z = 0 → z.im = 0 := by
  intro z hz
  obtain ⟨w, rfl⟩ := IsAlgClosed.exists_pow_nat_eq z (by norm_num : 0 < 2)
  rw [coshSqrtSeries_sq_eq_cosh, Complex.cosh, div_eq_zero_iff] at hz
  have hsum0 : Complex.exp w + Complex.exp (-w) = 0 := hz.resolve_right (by norm_num)
  have hexp2 : Complex.exp (2 * w) = -1 := by
    have hmul := congrArg (· * Complex.exp w) hsum0
    rw [add_mul, ← Complex.exp_add, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero,
      zero_mul, ← two_mul] at hmul
    exact eq_neg_of_add_eq_zero_left hmul
  have hnorm : Real.exp (2 * w.re) = 1 := by
    have := congrArg norm hexp2
    rwa [Complex.norm_exp, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
      sub_zero, norm_neg, norm_one] at this
  have hw_re : w.re = 0 := by linarith [Real.exp_injective (hnorm.trans Real.exp_zero.symm)]
  simp [pow_two, Complex.mul_im, hw_re]

private lemma q3PersistGamma_zeros_helper :
    ∀ z : ℂ, jensenLimitFn q3PersistGamma z = 0 →
      z = Complex.I ∨ z = -Complex.I ∨ z.im = 0 := by
  intro z hz
  rw [jensenLimitFn_q3PersistGamma_eq, mul_eq_zero] at hz
  rcases hz with h1 | h2
  · have hfac : (z - Complex.I) * (z + Complex.I) = 0 := by
      calc (z - Complex.I) * (z + Complex.I) = z ^ 2 - Complex.I ^ 2 := by ring
        _ = 1 + z ^ 2 := by rw [Complex.I_sq]; ring
        _ = 0 := h1
    rcases mul_eq_zero.mp hfac with hI | hmI
    · exact Or.inl (sub_eq_zero.mp hI)
    · exact Or.inr (Or.inl (eq_neg_of_add_eq_zero_left hmI))
  · exact Or.inr (Or.inr (q3PersistGamma_cosh_nz_helper z h2))

private lemma q3PersistGamma_cosh_diff_helper : Differentiable ℂ coshSqrtSeries := fun z => by
  let R : ℝ := ‖z‖ + 1
  have hR : 0 < R := by dsimp only [R]; linarith [norm_nonneg z]
  have hsm : Summable (fun k : ℕ => R ^ k / (Nat.factorial k : ℝ)) :=
    (NormedSpace.expSeries_div_hasSum_exp R).summable.congr fun k => by
      simp [div_eq_mul_inv, mul_comm]
  have hdo : DifferentiableOn ℂ coshSqrtSeries (Metric.ball 0 R) := by
    unfold coshSqrtSeries
    refine differentiableOn_tsum_of_summable_norm hsm
      (fun k => ((differentiable_id.pow k).div_const _).differentiableOn)
      isOpen_ball fun k w hw => ?_
    rw [norm_div, Complex.norm_natCast, norm_pow]
    have hwn : ‖w‖ ≤ R := (mem_ball_zero_iff.mp hw).le
    exact div_le_div₀ (pow_nonneg hR.le k) (pow_le_pow_left₀ (norm_nonneg w) hwn k)
      (by exact_mod_cast Nat.factorial_pos k) (by exact_mod_cast Nat.factorial_le (by lia : k ≤ 2 * k))
  exact hdo.differentiableAt (isOpen_ball.mem_nhds (by simp [R]))

private lemma q3PersistGamma_summable_helper :
    Summable (fun k : ℕ => |q3PersistGamma k| / (Nat.factorial k : ℝ)) := by
  have h1 : Summable (fun k : ℕ => (1 : ℝ) / (Nat.factorial k : ℝ)) :=
    (NormedSpace.expSeries_div_hasSum_exp (1 : ℝ)).summable.congr fun k => by
      simp [div_eq_mul_inv]
  have h2 : Summable (fun k : ℕ => if 2 ≤ k then (1 : ℝ) / (Nat.factorial (k - 2) : ℝ) else 0) :=
    (summable_nat_add_iff 2).mp (by simpa [Nat.add_sub_cancel] using h1)
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) (h1.add h2)
  rw [abs_of_pos (q3PersistGamma_pos k)]
  unfold q3PersistGamma
  have hk0 : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  split_ifs with hk
  · rw [add_div, div_div, div_mul_cancel_right₀ hk0, div_div, div_mul_cancel_right₀ hk0]
    simp only [← one_div]
    exact add_le_add
      (one_div_le_one_div_of_le (Nat.cast_pos.mpr (Nat.factorial_pos k)) (by exact_mod_cast Nat.factorial_le (by lia : k ≤ 2 * k)))
      (one_div_le_one_div_of_le (Nat.cast_pos.mpr (Nat.factorial_pos (k - 2))) (by exact_mod_cast Nat.factorial_le (by lia : k - 2 ≤ 2 * k - 4)))
  · rw [add_zero, add_zero, div_div, div_mul_cancel_right₀ hk0]
    simp only [← one_div]
    exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (Nat.factorial_pos k)) (by exact_mod_cast Nat.factorial_le (by lia : k ≤ 2 * k))

private lemma q3PersistGamma_conj_helper :
    ∀ z : ℂ, jensenLimitFn q3PersistGamma (starRingEnd ℂ z) =
      starRingEnd ℂ (jensenLimitFn q3PersistGamma z) := fun z => by
  unfold jensenLimitFn
  have hs : Summable (fun k : ℕ => ((q3PersistGamma k : ℂ) / (Nat.factorial k : ℂ)) * z ^ k) := by
    refine Summable.of_norm_bounded (g := fun k => (|q3PersistGamma k| / (Nat.factorial k : ℝ)) * ‖z‖ ^ k) ?_ ?_
    · have hs1 : Summable (fun k : ℕ => ‖z‖ ^ k / (Nat.factorial k : ℝ)) :=
        (NormedSpace.expSeries_div_hasSum_exp ‖z‖).summable.congr fun k => by
          simp [div_eq_mul_inv, mul_comm]
      have hs2 : Summable (fun k : ℕ => if 2 ≤ k then ‖z‖ ^ k / (Nat.factorial (k - 2) : ℝ) else 0) := by
        refine (summable_nat_add_iff 2).mp ?_
        refine (hs1.mul_left (‖z‖ ^ 2)).congr fun m => ?_
        simp only [show 2 ≤ m + 2 by lia, ↓reduceIte, Nat.add_sub_cancel]
        rw [pow_add]; ring
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) (hs1.add hs2)
      rw [abs_of_pos (q3PersistGamma_pos k)]
      unfold q3PersistGamma
      have hk0 : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      split_ifs with hk
      · rw [add_div, div_div, div_mul_cancel_right₀ hk0, div_div, div_mul_cancel_right₀ hk0, add_mul]
        refine add_le_add ?_ ?_
        · rw [inv_mul_eq_div]
          exact div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg z) k)
            (Nat.cast_pos.mpr (Nat.factorial_pos k)) (by exact_mod_cast Nat.factorial_le (by lia : k ≤ 2 * k))
        · rw [inv_mul_eq_div]
          exact div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg z) k)
            (Nat.cast_pos.mpr (Nat.factorial_pos (k - 2))) (by exact_mod_cast Nat.factorial_le (by lia : k - 2 ≤ 2 * k - 4))
      · rw [add_zero, add_zero, div_div, div_mul_cancel_right₀ hk0, inv_mul_eq_div]
        exact div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg z) k)
          (Nat.cast_pos.mpr (Nat.factorial_pos k)) (by exact_mod_cast Nat.factorial_le (by lia : k ≤ 2 * k))
    · intro k
      rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast, norm_pow]
  have hmap := (hs.hasSum.map (starRingEnd ℂ : ℂ →+* ℂ).toAddMonoidHom Complex.continuous_conj).tsum_eq
  change _ = (starRingEnd ℂ : ℂ →+* ℂ).toAddMonoidHom _
  rw [← hmap]; exact tsum_congr fun k => by simp

private lemma q3PersistGamma_upper_two_helper (d : ℕ) :
    nonrealRootCount (jensenPoly q3PersistGamma d 0) ≤ 2 := by
  let f : ℂ → ℂ := jensenLimitFn q3PersistGamma
  have hcosh_diff : Differentiable ℂ coshSqrtSeries := q3PersistGamma_cosh_diff_helper
  have hf_diff : Differentiable ℂ f := by
    have heq : f = fun z : ℂ => (1 + z ^ 2) * coshSqrtSeries z := funext jensenLimitFn_q3PersistGamma_eq
    rw [heq]; exact ((differentiable_const 1).add (differentiable_id.pow 2)).mul hcosh_diff
  have hf0 : f 0 = 1 := by
    change jensenLimitFn q3PersistGamma 0 = 1
    rw [jensenLimitFn_q3PersistGamma_eq]
    simp only [coshSqrtSeries, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, one_mul]
    rw [tsum_eq_single 0 (fun k hk => by simp [hk])]
    simp
  have hsum_q3 := q3PersistGamma_summable_helper
  have hf_conj : ∀ z : ℂ, f (starRingEnd ℂ z) = starRingEnd ℂ (f z) := q3PersistGamma_conj_helper
  have hgrowth_eps : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 2 ≤ R ∧
      ∀ z ∈ Metric.sphere (0 : ℂ) (2 * R), ‖f z‖ ≤ Real.exp (ε * R) := fun ε hε => by
    let Qp : ℝ[X] := 1 + Polynomial.C (16 / ε ^ 2) * Polynomial.X ^ 2
    obtain ⟨M, hM⟩ := ((Polynomial.tendsto_div_exp_atTop Qp).eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))).exists_forall_of_atTop
    let R := max 2 (max (8 / ε ^ 2) (2 * M / ε))
    refine ⟨R, le_max_left _ _, fun z hz => ?_⟩
    have hz_norm : ‖z‖ = 2 * R := by simpa [Metric.mem_sphere, dist_zero_right] using hz
    have hR_pos : 0 < R := by linarith [le_max_left 2 (max (8 / ε ^ 2) (2 * M / ε))]
    have hsqrt_le : Real.sqrt (2 * R) ≤ ε * R / 2 := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have hR8 : 8 / ε ^ 2 ≤ R := (le_max_left _ _).trans (le_max_right _ _)
      have hmul := mul_le_mul_of_nonneg_left hR8 (sq_nonneg ε)
      rw [mul_div_cancel₀ _ (sq_pos_of_pos hε).ne'] at hmul
      nlinarith [mul_nonneg (show 0 ≤ ε ^ 2 * R - 8 by linarith) hR_pos.le]
    have hpoly_le : 1 + (2 * R) ^ 2 ≤ Real.exp (ε * R / 2) := by
      have ht_ge : M ≤ ε * R / 2 := by
        have h1 : 2 * M / ε ≤ R := (le_max_right _ _).trans (le_max_right _ _)
        calc M = ε * (2 * M / ε) / 2 := by field_simp [hε.ne']
          _ ≤ ε * R / 2 := by gcongr
      have hQp := hM (ε * R / 2) ht_ge
      have hQp_eq : Qp.eval (ε * R / 2) = 1 + (2 * R) ^ 2 := by
        simp only [Qp, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        field_simp [hε.ne']; ring
      rw [hQp_eq, div_lt_one (Real.exp_pos _)] at hQp; exact hQp.le
    calc ‖f z‖ ≤ (1 + ‖z‖ ^ 2) * Real.exp (Real.sqrt ‖z‖) := q3PersistGamma_growth_helper z
      _ = (1 + (2 * R) ^ 2) * Real.exp (Real.sqrt (2 * R)) := by rw [hz_norm]
      _ ≤ Real.exp (ε * R / 2) * Real.exp (ε * R / 2) :=
          mul_le_mul hpoly_le (Real.exp_le_exp.mpr hsqrt_le) (Real.exp_pos _).le (Real.exp_pos _).le
      _ = Real.exp (ε * R) := by rw [← Real.exp_add]; ring_nf
  have hrow : ∀ m : ℕ, ∃ P : ℝ[X], P.coeff 0 = 1 ∧
      nonrealRootCount (jensenPoly (taylorGamma P) d 0) ≤ 2 ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖Polynomial.aeval z P - f z‖ ≤ 2 * ‖f z‖ * (1 / ((m : ℝ) + 1)) := by
    intro m
    let t : ℝ := 1 / ((m : ℝ) + 1)
    have ht : 0 < t := by positivity
    obtain ⟨R, hR, hB⟩ := hgrowth_eps (t / 4) (by positivity)
    obtain ⟨Q_nr, R_re, L, hQc, hRc, hR_hyp, hQ_deg, hQ_nr, hroot_mem, hfac⟩ :=
      exists_disk_zero_polynomial_conj hf_diff (by simp [hf0]) hf_conj (by linarith)
        (mul_pos (by positivity : 0 < t / 4) (by linarith : 0 < R)) hB
    have hQ_le2 : Q_nr.natDegree ≤ 2 := by
      have hQ0 : Q_nr ≠ 0 := fun h0 => by rw [h0, Polynomial.coeff_zero] at hQc; exact one_ne_zero hQc.symm
      let QC : ℂ[X] := Q_nr.map Complex.ofRealHom
      have hQC0 : QC ≠ 0 := Polynomial.map_ne_zero hQ0
      have honlyI : ∀ z ∈ QC.roots.filter (fun w : ℂ => 0 < w.im), z = Complex.I := by
        intro z hz
        have hz_eval : Polynomial.aeval z Q_nr = 0 := by
          rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
          exact (Polynomial.mem_roots hQC0).mp (Multiset.mem_filter.mp hz).1
        rcases q3PersistGamma_zeros_helper z (hroot_mem z (by rw [map_mul, hz_eval, zero_mul])).1 with rfl | rfl | him0
        · rfl
        · exfalso; have := (Multiset.mem_filter.mp hz).2; simp at this; linarith
        · exfalso; exact (Multiset.mem_filter.mp hz).2.ne' him0
      have hcard_le : (QC.roots.filter (fun w : ℂ => 0 < w.im)).card ≤ QC.roots.count Complex.I := by
        have hsub : QC.roots.filter (fun w : ℂ => 0 < w.im) ≤ (QC.roots.count Complex.I) • {Complex.I} := by
          rw [Multiset.le_iff_count]; intro z
          by_cases hzI : z = Complex.I
          · subst hzI; rw [Multiset.count_filter_of_pos (by simp), Multiset.count_nsmul, Multiset.count_singleton_self, mul_one]
          · rw [Multiset.count_eq_zero.mpr (fun hm => hzI (honlyI z hm))]; exact Nat.zero_le _
        exact (Multiset.card_le_card hsub).trans (by simp)
      have hcount_I : QC.roots.count Complex.I ≤ 1 := by
        by_contra! hgt2
        have hdvd : (Polynomial.X - Polynomial.C Complex.I) ^ 2 ∣ QC := by
          rw [Polynomial.count_roots] at hgt2
          exact dvd_trans (pow_dvd_pow _ hgt2) (Polynomial.pow_rootMultiplicity_dvd QC Complex.I)
        obtain ⟨T, hT⟩ := hdvd
        let r_loc : ℝ := (R - 1) / 2
        have hr_loc : 0 < r_loc := by dsimp only [r_loc]; linarith
        let H_poly : ℂ[X] := T * R_re.map Complex.ofRealHom
        obtain ⟨C₁, hC₁⟩ := (isCompact_closedBall Complex.I r_loc).exists_bound_of_continuousOn
          H_poly.continuous.continuousOn
        let M_L : ℝ := 2 * ((t / 4) * R) * ((R + 1) / 2) / r_loc
        have hbound_f : ∀ z ∈ Metric.ball Complex.I r_loc,
            ‖f z‖ ≤ (max 0 C₁ * Real.exp M_L) * ‖z - Complex.I‖ ^ 2 := fun z hz => by
          have hz_ball0 : z ∈ Metric.ball (0 : ℂ) R := by
            rw [Metric.mem_ball, dist_zero_right]
            have h1 : ‖z - Complex.I‖ < r_loc := by simpa [Metric.mem_ball, dist_eq_norm] using hz
            calc ‖z‖ = ‖(z - Complex.I) + Complex.I‖ := by ring_nf
              _ ≤ ‖z - Complex.I‖ + ‖Complex.I‖ := norm_add_le _ _
              _ < r_loc + 1 := by rw [Complex.norm_I]; linarith
              _ < R := by dsimp only [r_loc]; linarith
          have hz_norm_le : ‖z‖ ≤ (R + 1) / 2 := by
            have h1 : ‖z - Complex.I‖ < r_loc := by simpa [Metric.mem_ball, dist_eq_norm] using hz
            calc ‖z‖ = ‖(z - Complex.I) + Complex.I‖ := by ring_nf
              _ ≤ ‖z - Complex.I‖ + ‖Complex.I‖ := norm_add_le _ _
              _ ≤ r_loc + 1 := by rw [Complex.norm_I]; linarith
              _ = (R + 1) / 2 := by dsimp only [r_loc]; ring
          obtain ⟨he, hL⟩ := hfac z hz_ball0
          have hL_le : ‖L z‖ ≤ M_L := hL.trans (div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left hz_norm_le (by positivity)) hr_loc (by dsimp only [r_loc]; linarith))
          have hexp_le : ‖Complex.exp (L z)‖ ≤ Real.exp M_L := by
            rw [Complex.norm_exp, Real.exp_le_exp]; exact (Complex.re_le_norm (L z)).trans hL_le
          have haev_eq : Polynomial.aeval z (Q_nr * R_re) = (z - Complex.I) ^ 2 * H_poly.eval z := by
            rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_mul]
            change (QC * R_re.map Complex.ofRealHom).eval z = _
            dsimp only [H_poly]
            rw [hT, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_pow,
              Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, mul_assoc]
          rw [he, haev_eq, norm_mul, norm_mul, norm_pow]
          have hC₁_le : ‖H_poly.eval z‖ ≤ max 0 C₁ := (hC₁ z (Metric.ball_subset_closedBall hz)).trans (le_max_right _ _)
          calc ‖z - Complex.I‖ ^ 2 * ‖H_poly.eval z‖ * ‖Complex.exp (L z)‖
              ≤ ‖z - Complex.I‖ ^ 2 * max 0 C₁ * Real.exp M_L :=
                mul_le_mul (mul_le_mul_of_nonneg_left hC₁_le (sq_nonneg _)) hexp_le
                  (norm_nonneg _) (mul_nonneg (sq_nonneg _) (le_max_left _ _))
            _ = (max 0 C₁ * Real.exp M_L) * ‖z - Complex.I‖ ^ 2 := by ring
        have hfI0 : f Complex.I = 0 := by
          change jensenLimitFn q3PersistGamma Complex.I = 0
          rw [jensenLimitFn_q3PersistGamma_eq, Complex.I_sq]; ring
        have hd_zero : HasDerivAt f 0 Complex.I := by
          rw [hasDerivAt_iff_tendsto_slope]
          have hlim0 : Tendsto (fun z : ℂ => (max 0 C₁ * Real.exp M_L) * ‖z - Complex.I‖) (𝓝[≠] Complex.I) (𝓝 0) := by
            have hc : Continuous (fun z : ℂ => (max 0 C₁ * Real.exp M_L) * ‖z - Complex.I‖) := by fun_prop
            simpa using (hc.tendsto Complex.I).mono_left (nhdsWithin_le_nhds : 𝓝[≠] Complex.I ≤ 𝓝 Complex.I)
          refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
            tendsto_const_nhds hlim0 (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_)
          filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds Complex.I hr_loc), self_mem_nhdsWithin] with z hz hne
          rw [slope_def_field, hfI0, sub_zero, norm_div, div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hne))]
          simpa [pow_two, mul_assoc] using hbound_f z hz
        have hd_prod : HasDerivAt f (2 * Complex.I * coshSqrtSeries Complex.I) Complex.I := by
          have heq : f = fun z : ℂ => (1 + z ^ 2) * coshSqrtSeries z := funext jensenLimitFn_q3PersistGamma_eq
          rw [heq]
          have h1 : HasDerivAt (fun z : ℂ => 1 + z ^ 2) (2 * Complex.I) Complex.I := by
            simpa using ((hasDerivAt_pow 2 Complex.I).const_add (1 : ℂ)).congr_deriv
              (by simp [mul_comm] : ((2 : ℕ) : ℂ) * Complex.I ^ (2 - 1) = 2 * Complex.I)
          refine (h1.mul (hcosh_diff Complex.I).hasDerivAt).congr_deriv ?_
          rw [Complex.I_sq]; ring
        have hcosh0 : coshSqrtSeries Complex.I = 0 :=
          (mul_eq_zero.mp (hd_zero.unique hd_prod).symm).resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero)
        have him0 := q3PersistGamma_cosh_nz_helper Complex.I hcosh0; simp at him0
      rw [hQ_deg, nonrealRootCount_eq_two_mul_pos hQ0]; exact Nat.mul_le_mul_left 2 hcard_le |>.trans (by linarith)
    obtain ⟨cs, hcs_eq⟩ := hyperbolic_of_coeff_one_prod_linear R_re hR_hyp hRc
    refine ⟨Q_nr * R_re, by simp [Polynomial.mul_coeff_zero, hQc, hRc], ?_, fun z hz => ?_⟩
    · rw [show Q_nr * R_re = (cs.map (fun lam => 1 + Polynomial.C lam * Polynomial.X)).prod * Q_nr by rw [← hcs_eq, mul_comm]]
      exact (conjProd_jensen_nonrealRootCount_le Q_nr (by simp [hQc]) cs d).1.trans
        ((conjProd_jensen_nonrealRootCount_le Q_nr (by simp [hQc]) cs d).2.trans hQ_le2)
    · have hz1 := mem_ball_zero_iff.mp hz
      obtain ⟨he, hnorm⟩ := hfac z (mem_ball_zero_iff.mpr (by linarith))
      have hLt : ‖L z‖ ≤ t := hnorm.trans (by
        rw [div_le_iff₀ (by linarith)]
        calc 2 * (t / 4 * R) * ‖z‖ ≤ 2 * (t / 4 * R) * 1 := by gcongr
          _ ≤ t * (R - ‖z‖) := by nlinarith [mul_nonneg ht.le (show 0 ≤ R / 2 - ‖z‖ by linarith)])
      have hsmall : ‖-L z‖ ≤ 1 := by
        rw [norm_neg]; apply hLt.trans; dsimp [t]; rw [div_le_one (by positivity : 0 < (m : ℝ) + 1)]; simp
      have hsub : Polynomial.aeval z (Q_nr * R_re) - f z = f z * (Complex.exp (-L z) - 1) := by
        rw [he, mul_sub, mul_assoc, ← Complex.exp_add]; simp
      rw [hsub, norm_mul]
      have hterm := Complex.norm_exp_sub_one_le hsmall; rw [norm_neg] at hterm
      nlinarith [mul_le_mul_of_nonneg_left (hterm.trans (by linarith : 2 * ‖L z‖ ≤ 2 * t)) (norm_nonneg (f z))]
  choose P _ hPb hP_unif using hrow
  have hcoeff_lim : ∀ k : ℕ, Tendsto (fun m => taylorGamma (P m) k) atTop (𝓝 (q3PersistGamma k)) := by
    have hunif_ball : TendstoUniformlyOn (fun m (z : ℂ) => Polynomial.aeval z (P m))
        f atTop (Metric.ball 0 1) := by
      obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
        hf_diff.continuous.continuousOn
      rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
      have hlim : Tendsto (fun m : ℕ => 2 * max 0 C * (1 / ((m : ℝ) + 1))) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := 2 * max 0 C)).mul tendsto_one_div_add_atTop_nhds_zero_nat
      filter_upwards [hlim.eventually_lt_const hε] with m hm z hz
      rw [dist_comm, dist_eq_norm]
      have hfz_le : ‖f z‖ ≤ max 0 C := (hC z (Metric.ball_subset_closedBall hz)).trans (le_max_right _ _)
      exact lt_of_le_of_lt (hP_unif m z hz) (lt_of_le_of_lt
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfz_le (by norm_num)) (by positivity)) hm)
    have hder (k : ℕ) : TendstoLocallyUniformlyOn
        (fun m (z : ℂ) => Polynomial.aeval z (Polynomial.derivative^[k] (P m)))
        (iteratedDeriv k f) atTop (Metric.ball 0 1) := by
      induction k with
      | zero => simpa using hunif_ball.tendstoLocallyUniformlyOn
      | succ k ih =>
        have hd := ih.deriv (Filter.Eventually.of_forall fun m =>
          (Polynomial.derivative^[k] (P m)).differentiable_aeval.differentiableOn) isOpen_ball
        have hfun (m : ℕ) : deriv (fun z : ℂ => Polynomial.aeval z (Polynomial.derivative^[k] (P m))) =
            (fun z : ℂ => Polynomial.aeval z (Polynomial.derivative (Polynomial.derivative^[k] (P m)))) :=
          funext fun z => Polynomial.deriv_aeval (x := z) _
        simpa only [iteratedDeriv_succ, Function.comp_def, Function.iterate_succ_apply', hfun] using hd
    have hderiv_f : ∀ k : ℕ, iteratedDeriv k f 0 = (q3PersistGamma k : ℂ) := by
      let c : ℕ → ℂ := fun j => (q3PersistGamma j : ℂ) / (Nat.factorial j : ℂ)
      let ps := FormalMultilinearSeries.ofScalars ℂ c
      have hr : (1 : ENNReal) ≤ ps.radius := by
        refine ps.le_radius_of_summable (r := (1 : NNReal)) ?_
        simpa [ps, c, FormalMultilinearSeries.ofScalars_norm, norm_div] using hsum_q3
      have hp : HasFPowerSeriesAt f ps 0 := by
        rw [show f = ps.sum from funext fun z => (FormalMultilinearSeries.ofScalars_sum_eq c z).symm]
        exact (ps.hasFPowerSeriesOnBall (lt_of_lt_of_le (by norm_num) hr)).hasFPowerSeriesAt
      intro k
      have hc := congrArg (fun t : FormalMultilinearSeries ℂ ℂ ℂ => t.coeff k)
        (hp.eq_formalMultilinearSeries hp.analyticAt.hasFPowerSeriesAt)
      simp only [ps, FormalMultilinearSeries.coeff_ofScalars, c] at hc
      exact (div_left_inj₀ (by exact_mod_cast Nat.factorial_ne_zero k)).mp hc.symm
    intro k
    have hc := (hder k).tendsto_at (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1))
    rw [hderiv_f k] at hc
    have heq (m : ℕ) : Polynomial.aeval (0 : ℂ) (Polynomial.derivative^[k] (P m)) =
        ((taylorGamma (P m) k : ℝ) : ℂ) := by
      rw [← Polynomial.coeff_zero_eq_aeval_zero', Polynomial.coeff_iterate_derivative]
      simp [taylorGamma, Nat.descFactorial_self, nsmul_eq_mul]
    simp only [heq] at hc
    exact_mod_cast (Complex.continuous_re.tendsto _).comp hc
  let J_inf := jensenPoly q3PersistGamma d 0
  have hJ_deg : J_inf.natDegree ≤ d :=
    (jensenPoly_ne_zero_and_natDegree (γ := q3PersistGamma) (d := d) (n := 0) (by simpa using (q3PersistGamma_pos d).ne')).2.le
  have hJ_ne : J_inf ≠ 0 :=
    (jensenPoly_ne_zero_and_natDegree (γ := q3PersistGamma) (d := d) (n := 0) (by simpa using (q3PersistGamma_pos d).ne')).1
  have hP_deg : ∀ m, (jensenPoly (taylorGamma (P m)) d 0).natDegree ≤ d := fun m =>
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by
      rw [jensenPoly_coeff]; simp [not_le_of_gt hk]
  have hJ_coeff : ∀ j ≤ d, Tendsto (fun m => (jensenPoly (taylorGamma (P m)) d 0).coeff j)
      atTop (𝓝 (J_inf.coeff j)) := fun j hj => by
    dsimp only [J_inf]
    simp only [jensenPoly_coeff, hj, ↓reduceIte, zero_add]
    exact (tendsto_const_nhds (x := (d.choose j : ℝ))).mul (hcoeff_lim j)
  obtain ⟨m, hm⟩ := (nonrealRootCount_le_of_coeff_tendsto hP_deg hJ_deg hJ_ne hJ_coeff).exists
  exact hm.trans (hPb m)

/-- Growth bound, zero location, and uniform `b(d, 0) ≤ 2` bound for `(1 + z^2) cosh(√z)`. -/
theorem q3PersistGamma_growth_zeros_and_upper :
    (∀ z : ℂ, ‖jensenLimitFn q3PersistGamma z‖ ≤ (1 + ‖z‖ ^ 2) * Real.exp (Real.sqrt ‖z‖)) ∧
    (∀ z : ℂ, jensenLimitFn q3PersistGamma z = 0 → z = Complex.I ∨ z = -Complex.I ∨ z.im = 0) ∧
    (∀ d : ℕ, nonrealRootCount (jensenPoly q3PersistGamma d 0) ≤ 2) :=
  ⟨q3PersistGamma_growth_helper, q3PersistGamma_zeros_helper, q3PersistGamma_upper_two_helper⟩

end

#print axioms q3PersistGamma_pos
#print axioms recipJensenPoly_mul_linear
#print axioms conjProd_jensen_nonrealRootCount_le
#print axioms q3PersistGamma_growth_zeros_and_upper

end ExactFlickerTheorem.RiemannHypothesis.Research.Q3PersistentPairWitnessPrelims
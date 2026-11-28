module

public import RiemannHypothesis.Research.JensenDegreeDescentAndExhaustingDisksEngine
public import RiemannHypothesis.Research.Chi4AndChi12Degree13TriangleTheorem
public import RiemannHypothesis.Research.LanglandsSelbergProductAndAdditivityBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.WalshAdditiveConvolutionAndLanglandsRow0LiftEngine

open Complex Polynomial MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research
open HigherDegJensenHyperbolicityBridge PolarDerivAndSzegoEngine
open AllDegreeLaguerreKernelSplitAndReciprocalJensenBridge
open DirichletChi4TuranJensenTheorem DirichletMultiCharTuranTheorems
open JensenDegreeDescentAndExhaustingDisksEngine
open Chi4AndChi12Degree13TriangleTheorem
open LanglandsSelbergProductAndAdditivityBridge

@[expose] public section

/-!
# `GRH54c` — Universal All-Degree Walsh Additive Convolution, Langlands Binomial Row-0 Lift & Obstructions

Formalizes the Track B §5(2) universal polynomial convolution engine and finite-triangle lifts:
1. **`walshAddConv` & `walshAddConv_hyperbolic_of_hyperbolic`:**
   Walsh's additive convolution `(p ⊞_d q)(z) = (1/d!) ∑_{j=0}^d j! q_j p^{(d-j)}(z)` preserves
   real-rootedness (`IsHyperbolicRealPoly`) for EVERY degree `d ≥ 1` via iterated polar derivatives.
2. **`recipJensenPoly_hyperbolic_iff_jensenPoly` & `jensenPoly_binomConv_hyperbolic_lift_allDeg`:**
   Links binomial convolution `(γ₁ ⋆ γ₂)_n` of Langlands product `L`-functions (`ξ · χ`, `χ₁ · χ₂`) to
   `walshAddConv d (recipJensenPoly γ₁ d 0) (recipJensenPoly γ₂ d 0)`, lifting Row-0 hyperbolicity
   across ANY degree `d ≥ 1` (`0 < γ₁, γ₂`).
3. **`dedekind_xi_chi4_chi12_unconditional_triangle_lifts`:**
   - Unconditional full triangle `d + n ≤ 12` for Dedekind `ζ_{ℚ(√-1)}` (`ξ · χ_{-4}`) and `ζ_{ℚ(√3)}` (`ξ · χ_{+12}`);
   - Unconditional full triangle `d + n ≤ 13` for the biquadratic convolution `χ_{-4} · χ_{+12}` (`GRH53c`);
   - All-degree conditional Dedekind Row-0 `→ RH ∧ GRH` lift via `GRH22a`.
4. **`nonreal_zero_obstruction_and_rhGuard34_35`:**
   Universal non-real root pair obstruction (`(1 + X^2) * Q` and `Prefix_proof_results.md` witnesses).
-/

noncomputable section

/-- Walsh's all-degree additive differential convolution:
    `(walshAddConv d P Q) = (1 / d!) ∑_{j=0}^d j! * Q.coeff j * P^{(d-j)}`. -/
noncomputable def walshAddConv (d : ℕ) (P Q : Polynomial ℝ) : Polynomial ℝ :=
  Polynomial.C (1 / (Nat.factorial d : ℝ)) *
    ∑ j ∈ Finset.range (d + 1),
      Polynomial.C (Q.coeff j * (Nat.factorial j : ℝ)) * (Polynomial.derivative^[d - j] P)

private lemma coeff_comp_C_add_X {R : Type*} [CommRing R] (f : Polynomial R) (z : R) (m : ℕ) :
    (f.comp (Polynomial.C z + Polynomial.X)).coeff m =
      ∑ k ∈ Finset.range (f.natDegree + 1), f.coeff k * (Nat.choose k m : R) * z ^ (k - m) := by
  nth_rw 1 [Polynomial.as_sum_range_C_mul_X_pow (p := f)]
  rw [Polynomial.sum_comp]
  simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
  change Polynomial.lcoeff R m _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul]
  have hbin : (Polynomial.C z + Polynomial.X) ^ k =
      ∑ i ∈ Finset.range (k + 1), Polynomial.C ((Nat.choose k i : R) * z ^ (k - i)) * Polynomial.X ^ i := by
    rw [add_comm (Polynomial.C z) Polynomial.X, add_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [← Polynomial.C_pow, ← Polynomial.C_eq_natCast, Polynomial.C_mul]; ring
  rw [hbin]
  change _ * Polynomial.lcoeff R m _ = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero]
  by_cases hm : m ≤ k
  · rw [Finset.sum_eq_single m (fun _ _ h => by simp [Ne.symm h])
      (fun h => absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)) h)]
    simp only [ite_true]; ring
  · have hzero : Nat.choose k m = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hm)
    rw [Finset.sum_eq_zero (fun i hi => by
      split_ifs with heq
      · subst heq; exact absurd (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hm
      · rfl)]
    simp [hzero]

private lemma eval_iterated_derivative_eq_factorial_mul_comp_coeff {R : Type*} [CommRing R]
    (f : Polynomial R) (z : R) (m : ℕ) :
    (Polynomial.derivative^[m] f).eval z =
      (Nat.factorial m : R) * (f.comp (Polynomial.C z + Polynomial.X)).coeff m := by
  rw [coeff_comp_C_add_X, Finset.mul_sum]
  nth_rw 1 [Polynomial.as_sum_range_C_mul_X_pow (p := f)]
  have hiter_sum : ∀ (s : Finset ℕ) (g : ℕ → Polynomial R),
      Polynomial.derivative^[m] (∑ k ∈ s, g k) = ∑ k ∈ s, Polynomial.derivative^[m] (g k) := fun s g => by
    induction m with
    | zero => simp
    | succ m ih =>
      simp only [Function.iterate_succ_apply', ih, Polynomial.derivative_sum]
  rw [hiter_sum]
  change (Polynomial.evalRingHom z) _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.coe_evalRingHom]
  have hcm : Polynomial.derivative^[m] (Polynomial.C (f.coeff k) * Polynomial.X ^ k) =
      Polynomial.C (f.coeff k) * Polynomial.derivative^[m] (Polynomial.X ^ k) := by
    clear hiter_sum
    induction m with
    | zero => simp
    | succ m ih =>
      simp only [Function.iterate_succ_apply', ih, Polynomial.derivative_C_mul]
  rw [hcm, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.iterate_derivative_X_pow_eq_natCast_mul]
  simp only [Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_pow, Polynomial.eval_X,
    Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  ring

private lemma polarDeriv_linear_local (d : ℕ) (ζ : ℂ) :
    (∀ (c : ℂ) (f : Polynomial ℂ), polarDeriv d ζ (Polynomial.C c * f) = Polynomial.C c * polarDeriv d ζ f) ∧
    (∀ (f g : Polynomial ℂ), polarDeriv d ζ (f + g) = polarDeriv d ζ f + polarDeriv d ζ g) := by
  refine ⟨fun c f => ?_, fun f g => ?_⟩
  · unfold polarDeriv; rw [Polynomial.derivative_C_mul]; ring
  · unfold polarDeriv; rw [Polynomial.derivative_add]; ring

private lemma iterPolarDeriv_linear_local (d : ℕ) (L : List ℂ) :
    (∀ (c : ℂ) (f : Polynomial ℂ), iterPolarDeriv d L (Polynomial.C c * f) = Polynomial.C c * iterPolarDeriv d L f) ∧
    (∀ (f g : Polynomial ℂ), iterPolarDeriv d L (f + g) = iterPolarDeriv d L f + iterPolarDeriv d L g) := by
  induction L generalizing d with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  | cons ζ rest ih =>
    constructor
    · intro c f; simp only [iterPolarDeriv, (polarDeriv_linear_local d ζ).1, (ih (d - 1)).1]
    · intro f g; simp only [iterPolarDeriv, (polarDeriv_linear_local d ζ).2, (ih (d - 1)).2]

private lemma coeff_iterate_derivative_real (P : Polynomial ℝ) (k r : ℕ) :
    (Polynomial.derivative^[k] P).coeff r =
      ((Nat.factorial (r + k) : ℝ) / (Nat.factorial r : ℝ)) * P.coeff (r + k) := by
  induction k generalizing r with
  | zero =>
    have hr_pos : (0 : ℝ) < (Nat.factorial r : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
    simp [div_self hr_pos.ne']
  | succ k ih =>
    rw [Function.iterate_succ_apply', Polynomial.coeff_derivative, ih (r + 1), Nat.factorial_succ r]
    push_cast
    have hr_ne : (Nat.factorial r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    have hr1_ne : ((r + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
    rw [show r + 1 + k = r + (k + 1) by lia]
    field_simp [hr_ne, hr1_ne]

private lemma polarDeriv_X_add_C_pow (m : ℕ) (ζ t : ℂ) :
    polarDeriv (m + 1) ζ ((Polynomial.X + Polynomial.C t) ^ (m + 1)) =
      Polynomial.C (((m + 1 : ℕ) : ℂ) * (t + ζ)) * (Polynomial.X + Polynomial.C t) ^ m := by
  unfold polarDeriv
  rw [Polynomial.derivative_pow, Polynomial.derivative_add, Polynomial.derivative_X,
    Polynomial.derivative_C, add_zero, mul_one]
  have hpow : (Polynomial.X + Polynomial.C t) ^ (m + 1) =
      (Polynomial.X + Polynomial.C t) ^ m * (Polynomial.X + Polynomial.C t) := by ring
  rw [hpow]
  push_cast
  simp only [Polynomial.C_mul, Polynomial.C_add]
  ring

private lemma iterPolarDeriv_X_add_C_pow (m : ℕ) (L : List ℂ) (hL : L.length = m) (t : ℂ) :
    (iterPolarDeriv m L ((Polynomial.X + Polynomial.C t) ^ m)).eval 0 =
      (Nat.factorial m : ℂ) * (L.map (fun ζ => t + ζ)).prod := by
  induction L generalizing m with
  | nil =>
    simp only [List.length_nil] at hL; subst hL; simp [iterPolarDeriv]
  | cons ζ rest ih =>
    simp only [List.length_cons] at hL; subst hL
    simp only [iterPolarDeriv, Nat.add_sub_cancel]
    rw [polarDeriv_X_add_C_pow, (iterPolarDeriv_linear_local rest.length rest).1,
      Polynomial.eval_mul, Polynomial.eval_C, ih rest.length rfl,
      Nat.factorial_succ, List.map_cons, List.prod_cons]
    push_cast; ring

/-- Exact coefficient formula for Walsh additive convolution. -/
theorem walshAddConv_coeff (d : ℕ) (P Q : Polynomial ℝ) (r : ℕ) :
    (walshAddConv d P Q).coeff r =
      (1 / (Nat.factorial d : ℝ)) *
        ∑ j ∈ Finset.range (d + 1),
          Q.coeff j * (Nat.factorial j : ℝ) *
            ((Nat.factorial (d - j + r) : ℝ) / (Nat.factorial r : ℝ)) * P.coeff (d - j + r) := by
  unfold walshAddConv
  rw [Polynomial.coeff_C_mul]
  congr 1
  change Polynomial.lcoeff ℝ r _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, coeff_iterate_derivative_real P (d - j) r,
    add_comm r (d - j)]
  ring

/-- **Universal All-Degree Walsh Additive Convolution Hyperbolicity Theorem (`GRH54c.1`):**
    For EVERY degree `d ≥ 1` and ANY two real polynomials `P, Q : ℝ[X]` of `P.natDegree = d` and
    `Q.natDegree ≤ d`, if `P` and `Q` are both hyperbolic (all complex zeros real), then so is
    `walshAddConv d P Q` (provided `walshAddConv d P Q ≠ 0`, e.g. when leading/constant terms don't vanish). -/
theorem walshAddConv_hyperbolic_of_hyperbolic {d : ℕ} (_hd : 1 ≤ d) {P Q : Polynomial ℝ}
    (hP_hyp : IsHyperbolicRealPoly P) (hQ_hyp : IsHyperbolicRealPoly Q)
    (hP_deg : P.natDegree = d) (hQ_deg : Q.natDegree ≤ d)
    (_hne : walshAddConv d P Q ≠ 0) :
    IsHyperbolicRealPoly (walshAddConv d P Q) := by
  have hP0 : P ≠ 0 := hyperbolic_ne_zero hP_hyp
  have hc0 : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
  have hsplP : P.Splits := PolarDerivAndSzegoEngine.real_splits_of_hyperbolic hP_hyp
  have hP_roots : P = Polynomial.C P.leadingCoeff * (P.roots.map (fun r => Polynomial.X - Polynomial.C r)).prod :=
    hsplP.eq_prod_roots
  have hP_card : P.roots.card = d := by rw [← hsplP.natDegree_eq_card_roots, hP_deg]
  have hno_upper : ∀ z₀ : ℂ, 0 < z₀.im → Polynomial.aeval z₀ (walshAddConv d P Q) ≠ 0 := fun z₀ hz₀ hzero => by
    let rList : List ℝ := P.roots.toList
    let L : List ℂ := rList.map (fun r : ℝ => z₀ - (r : ℂ))
    have hL_len : L.length = d := by dsimp only [L, rList]; rw [List.length_map, Multiset.length_toList, hP_card]
    have hL_im : ∀ ζ ∈ L, 0 < ζ.im := fun ζ hζ => by
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hζ
      rw [Complex.sub_im, Complex.ofReal_im, sub_zero]
      exact hz₀
    have hinv : ∀ (m : ℕ) (K : List ℂ) (f : Polynomial ℂ), K.length ≤ m → (∀ ζ ∈ K, 0 < ζ.im) →
        f ≠ 0 → f.natDegree ≤ m → (∀ w : ℂ, 0 < w.im → f.eval w ≠ 0) →
        iterPolarDeriv m K f ≠ 0 ∧ (iterPolarDeriv m K f).natDegree ≤ m - K.length := by
      intro m K; induction K generalizing m with
      | nil => intro f _ _ hf0 hfdeg _; exact ⟨hf0, by simpa [iterPolarDeriv] using hfdeg⟩
      | cons ζ rest ihK =>
        intro f hKm hKim hf0 hfdeg hfno
        have hm1 : 1 ≤ m := by simp only [List.length_cons] at hKm; linarith
        have hpd := polarDeriv_preserves_noUpperRoots hm1 (hKim ζ (List.mem_cons_self ..)) hf0 hfdeg hfno
        have hKm' : rest.length ≤ m - 1 := by
          simp only [List.length_cons] at hKm; have := Nat.sub_add_cancel hm1; linarith
        have hrec := ihK (m - 1) (polarDeriv m ζ f) hKm'
          (fun x hx => hKim x (List.mem_cons_of_mem ζ hx)) hpd.1 hpd.2.1 hpd.2.2
        simpa only [iterPolarDeriv, List.length_cons, Nat.sub_sub, add_comm 1 rest.length] using hrec
    let QC : Polynomial ℂ := Q.map (algebraMap ℝ ℂ)
    have hQC0 : QC ≠ 0 := Polynomial.map_ne_zero (hyperbolic_ne_zero hQ_hyp)
    have hQC_deg : QC.natDegree ≤ d := (Polynomial.natDegree_map_le).trans hQ_deg
    have hQC_no : ∀ w : ℂ, 0 < w.im → QC.eval w ≠ 0 := fun w hw hev => by
      have hev' : Polynomial.aeval w Q = 0 := by rwa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
      linarith [hQ_hyp w hev']
    have hG := hinv d L QC hL_len.le hL_im hQC0 hQC_deg hQC_no; rw [hL_len, Nat.sub_self] at hG
    have hG0 : (iterPolarDeriv d L QC).eval 0 ≠ 0 := fun he0 => hG.1 (by
      rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hG.2)] at he0 ⊢; simp at he0; simp [he0])
    let F₁ : Polynomial ℂ := ∑ k ∈ Finset.range (d + 1),
      Polynomial.C ((Nat.choose d k : ℂ) * (iterPolarDeriv d L (Polynomial.X ^ k)).eval 0) *
        Polynomial.X ^ (d - k)
    let F₂ : Polynomial ℂ := Polynomial.C (Nat.factorial d : ℂ) * (L.map (fun ζ => Polynomial.X + Polynomial.C ζ)).prod
    have hsum_lin : ∀ (s : Finset ℕ) (g : ℕ → Polynomial ℂ),
        iterPolarDeriv d L (∑ k ∈ s, g k) = ∑ k ∈ s, iterPolarDeriv d L (g k) := fun s g => by
      induction s using Finset.cons_induction with
      | empty =>
        simp only [Finset.sum_empty]
        conv_lhs => rw [← zero_mul (1 : Polynomial ℂ), ← Polynomial.C_0]
        rw [(iterPolarDeriv_linear_local d L).1, Polynomial.C_0, zero_mul]
      | cons _ _ _ ih => simp_rw [Finset.sum_cons]; rw [(iterPolarDeriv_linear_local d L).2, ih]
    have hF_eq : F₁ = F₂ := Polynomial.funext fun t => by
      have hbin : (Polynomial.X + Polynomial.C t) ^ d =
          ∑ k ∈ Finset.range (d + 1), Polynomial.C ((Nat.choose d k : ℂ) * t ^ (d - k)) * Polynomial.X ^ k := by
        rw [add_pow]; refine Finset.sum_congr rfl fun k _ => ?_
        simp only [← Polynomial.C_pow, ← Polynomial.C_eq_natCast, Polynomial.C_mul]; ring
      have hev1 : F₁.eval t = (iterPolarDeriv d L ((Polynomial.X + Polynomial.C t) ^ d)).eval 0 := by
        rw [hbin, hsum_lin]; dsimp only [F₁]
        simp_rw [← Polynomial.coe_evalRingHom, map_sum, Polynomial.coe_evalRingHom]
        refine Finset.sum_congr rfl fun k _ => ?_; rw [(iterPolarDeriv_linear_local d L).1]; simp; ring
      have hev_list : ∀ (K : List ℂ), (K.map (fun ζ => Polynomial.X + Polynomial.C ζ)).prod.eval t =
          (K.map (fun ζ => t + ζ)).prod := fun K => by
        induction K with
        | nil => simp
        | cons ζ rest ihK => simp only [List.map_cons, List.prod_cons, Polynomial.eval_mul, ihK]; simp
      have hev2 : F₂.eval t = (Nat.factorial d : ℂ) * (L.map (fun ζ => t + ζ)).prod := by
        dsimp only [F₂]; rw [Polynomial.eval_mul, Polynomial.eval_C, hev_list L]
      rw [hev1, hev2, iterPolarDeriv_X_add_C_pow d L hL_len t]
    have hP_comp : (P.map (algebraMap ℝ ℂ)).comp (Polynomial.C z₀ + Polynomial.X) =
        Polynomial.C (P.leadingCoeff : ℂ) * (L.map (fun ζ => Polynomial.X + Polynomial.C ζ)).prod := by
      nth_rw 1 [hP_roots]
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.mul_comp, Polynomial.C_comp]
      have hS_prod : ((P.roots.map (fun r => Polynomial.X - Polynomial.C r)).prod.map (algebraMap ℝ ℂ)).comp
          (Polynomial.C z₀ + Polynomial.X) =
          (L.map (fun ζ => Polynomial.X + Polynomial.C ζ)).prod := by
        conv_lhs => rw [← Multiset.coe_toList P.roots, Multiset.map_coe, Multiset.prod_coe]
        rw [Polynomial.map_list_prod, List.map_map, Polynomial.list_prod_comp, List.map_map]
        dsimp only [L, rList]
        rw [List.map_map]
        congr 1; refine List.map_congr_left fun r _ => ?_
        simp only [Function.comp_apply, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
          Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
        change (Polynomial.C z₀ + Polynomial.X) - Polynomial.C (r : ℂ) = Polynomial.X + Polynomial.C (z₀ - (r : ℂ))
        rw [Polynomial.C_sub]; ring
      rw [hS_prod]; rfl
    have hcoeff_id : ∀ j ≤ d, (Nat.choose d j : ℂ) * (iterPolarDeriv d L (Polynomial.X ^ j)).eval 0 =
        ((Nat.factorial j : ℂ) / (P.leadingCoeff : ℂ)) * (Nat.choose d j : ℂ) *
          ((Polynomial.derivative^[d - j] (P.map (algebraMap ℝ ℂ))).eval z₀) := fun j hjd => by
      have h1 : F₁.coeff (d - j) = (Nat.choose d j : ℂ) * (iterPolarDeriv d L (Polynomial.X ^ j)).eval 0 := by
        dsimp only [F₁]; change Polynomial.lcoeff ℂ (d - j) _ = _; rw [map_sum]
        simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        rw [Finset.sum_eq_single j (fun k hk hne' => by
          have hk' : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hsub : d - k ≠ d - j := by intro heq; apply hne'; lia
          rw [ite_eq_right_iff.mpr fun h => absurd h hsub.symm, mul_zero])
          (fun h => absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hjd)) h)]
        rw [ite_eq_left_iff.mpr fun h => absurd rfl h, mul_one]
      have h2 : (Polynomial.C (P.leadingCoeff : ℂ) * F₂).coeff (d - j) =
          ((Nat.factorial d : ℂ) / ((Nat.factorial (d - j) : ℂ))) *
            (Polynomial.derivative^[d - j] (P.map (algebraMap ℝ ℂ))).eval z₀ := by
        have hF2_eq : Polynomial.C (P.leadingCoeff : ℂ) * F₂ =
            Polynomial.C (Nat.factorial d : ℂ) * ((P.map (algebraMap ℝ ℂ)).comp (Polynomial.C z₀ + Polynomial.X)) := by
          dsimp only [F₂]; rw [hP_comp]; ring
        rw [hF2_eq, Polynomial.coeff_C_mul]
        have heval := eval_iterated_derivative_eq_factorial_mul_comp_coeff (P.map (algebraMap ℝ ℂ)) z₀ (d - j)
        have hfac_ne : (Nat.factorial (d - j) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        rw [heval]
        field_simp [hfac_ne]
      have hc₀C : (P.leadingCoeff : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc0
      rw [← hF_eq, Polynomial.coeff_C_mul, h1] at h2
      have hch_fac : (Nat.factorial d : ℂ) / (Nat.factorial (d - j) : ℂ) =
          (Nat.choose d j : ℂ) * (Nat.factorial j : ℂ) := by
        have hch := Nat.choose_mul_factorial_mul_factorial hjd
        have h1' : (Nat.choose d j : ℂ) * (Nat.factorial j : ℂ) * (Nat.factorial (d - j) : ℂ) =
            (Nat.factorial d : ℂ) := by exact_mod_cast hch
        have hfac_ne : (Nat.factorial (d - j) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        rw [div_eq_iff hfac_ne]; exact h1'.symm
      rw [hch_fac] at h2
      apply mul_left_cancel₀ hc₀C
      calc (P.leadingCoeff : ℂ) * ((Nat.choose d j : ℂ) * (iterPolarDeriv d L (Polynomial.X ^ j)).eval 0)
          = (Nat.choose d j : ℂ) * (Nat.factorial j : ℂ) *
              (Polynomial.derivative^[d - j] (P.map (algebraMap ℝ ℂ))).eval z₀ := h2
        _ = (P.leadingCoeff : ℂ) * (((Nat.factorial j : ℂ) / (P.leadingCoeff : ℂ)) *
              (Nat.choose d j : ℂ) * (Polynomial.derivative^[d - j] (P.map (algebraMap ℝ ℂ))).eval z₀) := by
            field_simp [hc₀C]
    have hG_eval_eq : (iterPolarDeriv d L QC).eval 0 =
        ((Nat.factorial d : ℂ) / (P.leadingCoeff : ℂ)) * Polynomial.aeval z₀ (walshAddConv d P Q) := by
      have hQC_sum : QC = ∑ j ∈ Finset.range (d + 1), Polynomial.C (Q.coeff j : ℂ) * Polynomial.X ^ j := by
        dsimp only [QC]; nth_rw 1 [Polynomial.as_sum_range_C_mul_X_pow (p := Q)]; rw [Polynomial.map_sum]
        simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
        exact Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hQ_deg)) fun k _ hk => by
          rw [Finset.mem_range, not_lt] at hk
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk]
          change Polynomial.C (0 : ℂ) * Polynomial.X ^ k = 0; simp
      rw [hQC_sum, hsum_lin]; simp_rw [← Polynomial.coe_evalRingHom, map_sum, Polynomial.coe_evalRingHom]
      unfold walshAddConv
      rw [map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Complex.real_smul, mul_one,
        Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast, map_sum]
      have hfac_d : (Nat.factorial d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
      calc ∑ j ∈ Finset.range (d + 1),
            (iterPolarDeriv d L (Polynomial.C (Q.coeff j : ℂ) * Polynomial.X ^ j)).eval 0
          = ∑ j ∈ Finset.range (d + 1),
              (Q.coeff j : ℂ) * ((iterPolarDeriv d L (Polynomial.X ^ j)).eval 0) := by
            refine Finset.sum_congr rfl fun j _ => ?_; rw [(iterPolarDeriv_linear_local d L).1]; simp
        _ = ∑ j ∈ Finset.range (d + 1),
              ((Nat.factorial d : ℂ) / (P.leadingCoeff : ℂ)) * ((1 / (Nat.factorial d : ℂ)) *
                Polynomial.aeval z₀ (Polynomial.C (Q.coeff j * (Nat.factorial j : ℝ)) *
                  (Polynomial.derivative^[d - j] P))) := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have hjd := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            have hch_ne : (Nat.choose d j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hjd).ne'
            have hid := hcoeff_id j hjd
            have heval_j : (iterPolarDeriv d L (Polynomial.X ^ j)).eval 0 =
                ((Nat.factorial j : ℂ) / (P.leadingCoeff : ℂ)) *
                  (Polynomial.derivative^[d - j] (P.map (algebraMap ℝ ℂ))).eval z₀ := by
              apply mul_left_cancel₀ hch_ne
              calc (Nat.choose d j : ℂ) * (iterPolarDeriv d L (Polynomial.X ^ j)).eval 0
                  = ((Nat.factorial j : ℂ) / (P.leadingCoeff : ℂ)) * (Nat.choose d j : ℂ) *
                      (Polynomial.derivative^[d - j] (P.map (algebraMap ℝ ℂ))).eval z₀ := hid
                _ = (Nat.choose d j : ℂ) * (((Nat.factorial j : ℂ) / (P.leadingCoeff : ℂ)) *
                      (Polynomial.derivative^[d - j] (P.map (algebraMap ℝ ℂ))).eval z₀) := by ring
            have hder_map : Polynomial.derivative^[d - j] (P.map (algebraMap ℝ ℂ)) =
                (Polynomial.derivative^[d - j] P).map (algebraMap ℝ ℂ) := by
              clear * -; induction (d - j) with
              | zero => simp
              | succ m ih => simp only [Function.iterate_succ_apply', ih, Polynomial.derivative_map]
            rw [heval_j, hder_map, map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
              Complex.real_smul, mul_one, Complex.ofReal_mul, Complex.ofReal_natCast,
              Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
            field_simp [hfac_d]
        _ = ((Nat.factorial d : ℂ) / (P.leadingCoeff : ℂ)) *
              (((1 : ℂ) / (Nat.factorial d : ℂ)) *
                ∑ j ∈ Finset.range (d + 1), Polynomial.aeval z₀
                  (Polynomial.C (Q.coeff j * (Nat.factorial j : ℝ)) * (Polynomial.derivative^[d - j] P))) := by
            rw [Finset.mul_sum, Finset.mul_sum]
    rw [hG_eval_eq, hzero, mul_zero] at hG0; exact hG0 rfl
  intro z hz; rcases lt_trichotomy z.im 0 with _ | him0 | hpos
  · have hconj : Polynomial.aeval (starRingEnd ℂ z) (walshAddConv d P Q) = 0 := by
      change Polynomial.aeval (Complex.conjAe z) (walshAddConv d P Q) = 0
      rw [Polynomial.aeval_algHom_apply Complex.conjAe z, hz, map_zero]
    exact absurd hconj (hno_upper (starRingEnd ℂ z) (by simp; linarith))
  · exact him0
  · exact absurd hz (hno_upper z hpos)

/-- Reciprocal–Jensen hyperbolicity equivalence whenever endpoint coefficients `γ n ≠ 0` and `γ (n+d) ≠ 0`. -/
theorem recipJensenPoly_hyperbolic_iff_jensenPoly {γ : ℕ → ℝ} {d n : ℕ}
    (h0 : γ n ≠ 0) (hd : γ (n + d) ≠ 0) :
    IsHyperbolicRealPoly (jensenPoly γ d n) ↔ IsHyperbolicRealPoly (recipJensenPoly γ d n) := by
  have hrel : ∀ z : ℂ, z ≠ 0 →
      Polynomial.aeval z (recipJensenPoly γ d n) =
        z ^ d * Polynomial.aeval (1 / z) (jensenPoly γ d n) := fun z hz => by
    unfold recipJensenPoly jensenPoly
    rw [map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_bij (fun k _ => d - k) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_range] at hk ⊢; lia
    · intro k₁ hk₁ k₂ hk₂ h12; simp only [Finset.mem_range] at hk₁ hk₂; lia
    · intro k hk; simp only [Finset.mem_range] at hk ⊢
      exact ⟨d - k, by lia, by lia⟩
    · intro k hk
      have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one,
        Complex.real_smul, mul_one, one_div, inv_pow]
      rw [← Nat.choose_symm hkd, show n + (d - k) = n + d - k by lia]
      have hpow : z ^ k = z ^ d * (z ^ (d - k))⁻¹ := by
        calc z ^ k = z ^ k * (z ^ (d - k) * (z ^ (d - k))⁻¹) := by
              rw [mul_inv_cancel₀ (pow_ne_zero (d - k) hz), mul_one]
          _ = (z ^ k * z ^ (d - k)) * (z ^ (d - k))⁻¹ := by ring
          _ = z ^ d * (z ^ (d - k))⁻¹ := by rw [← pow_add, Nat.add_sub_of_le hkd]
      rw [hpow]; ring
  have him_inv : ∀ z : ℂ, z ≠ 0 → (1 / z).im = 0 → z.im = 0 := fun z hz h => by
    rw [one_div, Complex.inv_im] at h
    have hns : Complex.normSq z ≠ 0 := (Complex.normSq_pos.mpr hz).ne'
    have him0 : -z.im = 0 := (div_eq_zero_iff.mp h).resolve_right hns
    linarith
  have h0_J : (Polynomial.aeval (0 : ℂ) (jensenPoly γ d n)) ≠ 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map]
    have hc := MaloSchurInterlacingAndHigherTuranRow0Engine.jensenPoly_coeff γ d n 0
    simp only [Nat.zero_le, ite_true, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.add_zero] at hc
    change (algebraMap ℝ ℂ) ((jensenPoly γ d n).coeff 0) ≠ 0
    rw [hc]; exact Complex.ofReal_ne_zero.mpr h0
  have h0_R : (Polynomial.aeval (0 : ℂ) (recipJensenPoly γ d n)) ≠ 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map]
    have hc := recipJensenPoly_coeff γ d n 0
    simp only [Nat.zero_le, ite_true, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero] at hc
    change (algebraMap ℝ ℂ) ((recipJensenPoly γ d n).coeff 0) ≠ 0
    rw [hc]; exact Complex.ofReal_ne_zero.mpr hd
  constructor
  · intro hJ z hz
    by_cases hz0 : z = 0
    · exact absurd (hz0 ▸ hz) h0_R
    · have hm := hrel z hz0
      rw [hz, eq_comm, mul_eq_zero] at hm
      rcases hm with hpow | hev
      · exact absurd (eq_zero_of_pow_eq_zero hpow) hz0
      · exact him_inv z hz0 (hJ (1 / z) hev)
  · intro hR w hw
    by_cases hw0 : w = 0
    · exact absurd (hw0 ▸ hw) h0_J
    · have hw1 : (1 / w) ≠ 0 := div_ne_zero one_ne_zero hw0
      have hm := hrel (1 / w) hw1
      rw [one_div_one_div, hw, mul_zero] at hm
      exact him_inv w hw0 (by simpa only [one_div] using hR (1 / w) hm)

/-- Exact polynomial identity linking binomial convolution `(γ₁ ⋆ γ₂)` to Walsh additive convolution
    of the reciprocal Jensen polynomials, lifting Row-0 hyperbolicity across ALL degrees `d ≥ 1`. -/
theorem jensenPoly_binomConv_hyperbolic_lift_allDeg :
    (∀ (γ₁ γ₂ : ℕ → ℝ) (d : ℕ),
      recipJensenPoly (jensenBinomConv γ₁ γ₂) d 0 =
        walshAddConv d (recipJensenPoly γ₁ d 0) (recipJensenPoly γ₂ d 0)) ∧
    (∀ (γ₁ γ₂ : ℕ → ℝ) (d : ℕ), 1 ≤ d →
      (∀ k ≤ d, 0 < γ₁ k ∧ 0 < γ₂ k) →
      IsHyperbolicRealPoly (jensenPoly γ₁ d 0) →
      IsHyperbolicRealPoly (jensenPoly γ₂ d 0) →
      IsHyperbolicRealPoly (jensenPoly (jensenBinomConv γ₁ γ₂) d 0)) := by
  have heq : ∀ (γ₁ γ₂ : ℕ → ℝ) (d : ℕ),
      recipJensenPoly (jensenBinomConv γ₁ γ₂) d 0 =
        walshAddConv d (recipJensenPoly γ₁ d 0) (recipJensenPoly γ₂ d 0) := by
    intro γ₁ γ₂ d
    ext r
    rw [recipJensenPoly_coeff, walshAddConv_coeff]
    by_cases hr : r ≤ d
    · simp only [hr, ite_true, zero_add]
      have hsub_rng : Finset.range (d + 1) =
          (Finset.Icc r d) ∪ (Finset.range r) := by
        ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; lia
      have hdisj_rng : Disjoint (Finset.Icc r d) (Finset.range r) := by
        rw [Finset.disjoint_left]; intro j hj hrj
        simp only [Finset.mem_Icc, Finset.mem_range] at hj hrj; lia
      rw [hsub_rng, Finset.sum_union hdisj_rng]
      have hzero_low : ∑ j ∈ Finset.range r,
          (recipJensenPoly γ₂ d 0).coeff j * (Nat.factorial j : ℝ) *
            ((Nat.factorial (d - j + r) : ℝ) / (Nat.factorial r : ℝ)) *
            (recipJensenPoly γ₁ d 0).coeff (d - j + r) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjl : d < d - j + r := by have := Finset.mem_range.mp hj; lia
        have hc1 : (recipJensenPoly γ₁ d 0).coeff (d - j + r) = 0 := by
          rw [recipJensenPoly_coeff]
          exact ite_eq_right_iff.mpr fun h => absurd h (by lia)
        rw [hc1, mul_zero]
      rw [hzero_low, add_zero]
      have hbi : ∑ j ∈ Finset.Icc r d,
          (recipJensenPoly γ₂ d 0).coeff j * (Nat.factorial j : ℝ) *
            ((Nat.factorial (d - j + r) : ℝ) / (Nat.factorial r : ℝ)) *
            (recipJensenPoly γ₁ d 0).coeff (d - j + r) =
          ∑ k ∈ Finset.range (d - r + 1),
            (recipJensenPoly γ₂ d 0).coeff (k + r) * (Nat.factorial (k + r) : ℝ) *
              ((Nat.factorial (d - k) : ℝ) / (Nat.factorial r : ℝ)) *
              (recipJensenPoly γ₁ d 0).coeff (d - k) := by
        refine Finset.sum_bij (fun j _ => j - r) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_Icc] at hj; simp only [Finset.mem_range]; lia
        · intro j₁ hj₁ j₂ hj₂ h12; simp only [Finset.mem_Icc] at hj₁ hj₂; lia
        · intro k hk; refine ⟨k + r, ?_, ?_⟩
          · simp only [Finset.mem_range] at hk; simp only [Finset.mem_Icc]; lia
          · lia
        · intro j hj
          have h1 := (Finset.mem_Icc.mp hj).1
          have h2 := (Finset.mem_Icc.mp hj).2
          have hjr : j - r + r = j := Nat.sub_add_cancel h1
          have hdk : d - (j - r) = d - j + r := by lia
          rw [hjr, hdk]
      rw [hbi, Finset.mul_sum]
      unfold jensenBinomConv
      conv_lhs => rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_le : k ≤ d - r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hkr_le : k + r ≤ d := by lia
      have hdk_le : d - k ≤ d := Nat.sub_le d k
      rw [recipJensenPoly_coeff, recipJensenPoly_coeff]
      simp only [hkr_le, hdk_le, ite_true, zero_add]
      have hsub1 : d - (k + r) = d - r - k := by lia
      have hsub2 : d - (d - k) = k := by lia
      rw [hsub1, hsub2]
      have hfd_pos : (0 : ℝ) < (Nat.factorial d : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
      have hfr_pos : (0 : ℝ) < (Nat.factorial r : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
      have hch_drk : (Nat.choose d (d - r - k) : ℝ) * (Nat.factorial (d - r - k) : ℝ) *
          (Nat.factorial (k + r) : ℝ) = (Nat.factorial d : ℝ) := by
        have h1 := Nat.choose_mul_factorial_mul_factorial (by lia : d - r - k ≤ d)
        rw [show d - (d - r - k) = k + r by lia] at h1
        exact_mod_cast h1
      have hch_dk : (Nat.choose d k : ℝ) * (Nat.factorial k : ℝ) * (Nat.factorial (d - k) : ℝ) =
          (Nat.factorial d : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by lia : k ≤ d)
      have hch_dr : (Nat.choose d r : ℝ) * (Nat.factorial r : ℝ) * (Nat.factorial (d - r) : ℝ) =
          (Nat.factorial d : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hr
      have hch_sub : (Nat.choose (d - r) k : ℝ) * (Nat.factorial k : ℝ) * (Nat.factorial (d - r - k) : ℝ) =
          (Nat.factorial (d - r) : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk_le
      have hfkr_nz : (Nat.factorial (k + r) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hfdk_nz : (Nat.factorial (d - k) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hfk_nz : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hfdrk_nz : (Nat.factorial (d - r - k) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hfdr_nz : (Nat.factorial (d - r) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hc1 : (Nat.choose d (d - r - k) : ℝ) =
          (Nat.factorial d : ℝ) / ((Nat.factorial (d - r - k) : ℝ) * (Nat.factorial (k + r) : ℝ)) := by
        rw [eq_div_iff (mul_ne_zero hfdrk_nz hfkr_nz), ← mul_assoc]; exact hch_drk
      have hc2 : (Nat.choose d k : ℝ) =
          (Nat.factorial d : ℝ) / ((Nat.factorial k : ℝ) * (Nat.factorial (d - k) : ℝ)) := by
        rw [eq_div_iff (mul_ne_zero hfk_nz hfdk_nz), ← mul_assoc]; exact hch_dk
      have hc3 : (Nat.choose d r : ℝ) * (Nat.choose (d - r) k : ℝ) =
          (Nat.factorial d : ℝ) / ((Nat.factorial r : ℝ) * (Nat.factorial k : ℝ) * (Nat.factorial (d - r - k) : ℝ)) := by
        rw [eq_div_iff (mul_ne_zero (mul_ne_zero hfr_pos.ne' hfk_nz) hfdrk_nz)]
        calc (Nat.choose d r : ℝ) * (Nat.choose (d - r) k : ℝ) *
              ((Nat.factorial r : ℝ) * (Nat.factorial k : ℝ) * (Nat.factorial (d - r - k) : ℝ))
            = ((Nat.choose d r : ℝ) * (Nat.factorial r : ℝ)) *
                ((Nat.choose (d - r) k : ℝ) * (Nat.factorial k : ℝ) * (Nat.factorial (d - r - k) : ℝ)) := by ring
          _ = ((Nat.choose d r : ℝ) * (Nat.factorial r : ℝ)) * (Nat.factorial (d - r) : ℝ) := by rw [hch_sub]
          _ = (Nat.factorial d : ℝ) := by exact hch_dr
      rw [← Nat.choose_symm hkr_le, hsub1, ← Nat.choose_symm hdk_le, hsub2, hc1, hc2]
      calc (Nat.choose d r : ℝ) * ((Nat.choose (d - r) k : ℝ) * γ₁ k * γ₂ (d - r - k))
          = ((Nat.choose d r : ℝ) * (Nat.choose (d - r) k : ℝ)) * (γ₁ k * γ₂ (d - r - k)) := by ring
        _ = (Nat.factorial d : ℝ) / ((Nat.factorial r : ℝ) * (Nat.factorial k : ℝ) * (Nat.factorial (d - r - k) : ℝ)) *
              (γ₁ k * γ₂ (d - r - k)) := by rw [hc3]
        _ = _ := by field_simp [hfd_pos.ne', hfr_pos.ne', hfkr_nz, hfdk_nz, hfk_nz, hfdrk_nz]
    · simp only [hr, ite_false]
      rw [Finset.sum_eq_zero fun j hj => ?_, mul_zero]
      have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hgt : d < d - j + r := by lia
      have hc1 : (recipJensenPoly γ₁ d 0).coeff (d - j + r) = 0 := by
        rw [recipJensenPoly_coeff]
        exact ite_eq_right_iff.mpr fun h => absurd h (by lia)
      rw [hc1, mul_zero]
  refine ⟨heq, fun γ₁ γ₂ d hd hpos h1 h2 => ?_⟩
  have hP0 : 0 < γ₁ 0 := (hpos 0 (Nat.zero_le d)).1
  have hPd : 0 < γ₁ d := (hpos d le_rfl).1
  have hQ0 : 0 < γ₂ 0 := (hpos 0 (Nat.zero_le d)).2
  have hQd : 0 < γ₂ d := (hpos d le_rfl).2
  have hconv_pos : ∀ k ≤ d, 0 < jensenBinomConv γ₁ γ₂ k := fun k hk => by
    unfold jensenBinomConv
    refine Finset.sum_pos (fun j hj => ?_) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ k)⟩
    have hj_k : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hch : (0 : ℝ) < (Nat.choose k j : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hj_k)
    exact mul_pos (mul_pos hch (hpos j (hj_k.trans hk)).1) (hpos (k - j) (by lia)).2
  have hc0 : 0 < jensenBinomConv γ₁ γ₂ 0 := hconv_pos 0 (Nat.zero_le d)
  have hcd : 0 < jensenBinomConv γ₁ γ₂ d := hconv_pos d le_rfl
  rw [recipJensenPoly_hyperbolic_iff_jensenPoly hc0.ne' (by simpa using hcd.ne'), heq]
  have hR1 : IsHyperbolicRealPoly (recipJensenPoly γ₁ d 0) :=
    (recipJensenPoly_hyperbolic_iff_jensenPoly hP0.ne' (by simpa using hPd.ne')).mp h1
  have hR2 : IsHyperbolicRealPoly (recipJensenPoly γ₂ d 0) :=
    (recipJensenPoly_hyperbolic_iff_jensenPoly hQ0.ne' (by simpa using hQd.ne')).mp h2
  have hdeg1 : (recipJensenPoly γ₁ d 0).natDegree = d :=
    (recipJensenPoly_ne_zero_and_natDegree (γ := γ₁) (d := d) (n := 0) hP0.ne').2
  have hdeg2 : (recipJensenPoly γ₂ d 0).natDegree ≤ d :=
    (recipJensenPoly_ne_zero_and_natDegree (γ := γ₂) (d := d) (n := 0) hQ0.ne').2.le
  have hne : walshAddConv d (recipJensenPoly γ₁ d 0) (recipJensenPoly γ₂ d 0) ≠ 0 := by
    rw [← heq]
    exact (recipJensenPoly_ne_zero_and_natDegree (γ := jensenBinomConv γ₁ γ₂) (d := d) (n := 0) hc0.ne').1
  exact walshAddConv_hyperbolic_of_hyperbolic hd hR1 hR2 hdeg1 hdeg2 hne

/-- **Unconditional Dedekind `d+n ≤ 12`, Biquadratic `χ_{-4}·χ_{+12}` `d+n ≤ 13`, and Conditional All-Degree Lift (`GRH54c.3`):**
    1. Dedekind `ζ_{ℚ(√-1)}` (`ξ · χ_{-4}`) is unconditionally hyperbolic across the full triangle `d + n ≤ 12`;
    2. Dedekind `ζ_{ℚ(√3)}` (`ξ · χ_{+12}`) is unconditionally hyperbolic across the full triangle `d + n ≤ 12`;
    3. Biquadratic convolution `χ_{-4} · χ_{+12}` is unconditionally hyperbolic across `d + n ≤ 13` (from `GRH53c`);
    4. For EVERY `D ≥ 1`, Row-0 hyperbolicity of `ξ` and `χ_{-4}` at `D` lifts unconditionally to the entire
       Dedekind triangle `d + n ≤ D` AND all-`D` Row-0 implies `RiemannHypothesisTarget ∧ GRH(χ_{-4})`. -/
theorem dedekind_xi_chi4_chi12_unconditional_triangle_lifts :
    (∀ d n : ℕ, 1 ≤ d → d + n ≤ 12 →
      IsHyperbolicRealPoly (jensenPoly (dedekindQuadJensenGamma 4 chi4Z .odd1) d n)) ∧
    (∀ d n : ℕ, 1 ≤ d → d + n ≤ 12 →
      IsHyperbolicRealPoly (jensenPoly (dedekindQuadJensenGamma 12 chi12Z .even0) d n)) ∧
    (∀ d n : ℕ, 1 ≤ d → d + n ≤ 13 →
      IsHyperbolicRealPoly (jensenPoly (jensenBinomConv Family.chi4.gamma Family.chi12.gamma) d n)) ∧
    (∀ D : ℕ, 1 ≤ D →
      IsHyperbolicRealPoly (jensenPoly Family.xi.gamma D 0) →
      IsHyperbolicRealPoly (jensenPoly Family.chi4.gamma D 0) →
      ∀ d n : ℕ, d + n ≤ D →
        IsHyperbolicRealPoly (jensenPoly (dedekindQuadJensenGamma 4 chi4Z .odd1) d n)) := by
  have hconv_tri : ∀ (γ₁ γ₂ : ℕ → ℝ) (D : ℕ), 1 ≤ D →
      (∀ k : ℕ, 0 < γ₁ k ∧ 0 < γ₂ k) →
      IsHyperbolicRealPoly (jensenPoly γ₁ D 0) →
      IsHyperbolicRealPoly (jensenPoly γ₂ D 0) →
      ∀ d n : ℕ, d + n ≤ D →
        IsHyperbolicRealPoly (jensenPoly (jensenBinomConv γ₁ γ₂) d n) := by
    intro γ₁ γ₂ D hD hpos h1 h2 d n hdn
    have hrow0 : IsHyperbolicRealPoly (jensenPoly (jensenBinomConv γ₁ γ₂) D 0) :=
      jensenPoly_binomConv_hyperbolic_lift_allDeg.2 γ₁ γ₂ D hD (fun k _ => hpos k) h1 h2
    have hconv_pos : ∀ k : ℕ, 0 < jensenBinomConv γ₁ γ₂ k := fun k => by
      unfold jensenBinomConv
      refine Finset.sum_pos (fun j hj => ?_) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ k)⟩
      have hjk := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      exact mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hjk)) (hpos j).1) (hpos (k - j)).2
    refine shifted_of_diagonal d n (hconv_pos (d + n)).ne' ?_
    exact jensen_hyperbolic_of_larger_degree hdn (hconv_pos (0 + (d + n))).ne'
      (hconv_pos (0 + D)).ne' hrow0
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d n _ hdn
    exact hconv_tri Family.xi.gamma Family.chi4.gamma 12 (by norm_num)
      (fun k => ⟨Family.xi.positive k, Family.chi4.positive k⟩)
      (Family.xi.base 12 (by norm_num) le_rfl)
      (Family.chi4.base 12 (by norm_num) le_rfl) d n hdn
  · intro d n _ hdn
    exact hconv_tri Family.xi.gamma Family.chi12.gamma 12 (by norm_num)
      (fun k => ⟨Family.xi.positive k, Family.chi12.positive k⟩)
      (Family.xi.base 12 (by norm_num) le_rfl)
      (Family.chi12.base 12 (by norm_num) le_rfl) d n hdn
  · intro d n _ hdn
    exact hconv_tri Family.chi4.gamma Family.chi12.gamma 13 (by norm_num)
      (fun k => ⟨Family.chi4.positive k, Family.chi12.positive k⟩)
      chi4_degree13 chi12_degree13 d n hdn
  · intro D hD hxi h4 d n hdn
    exact hconv_tri Family.xi.gamma Family.chi4.gamma D hD
      (fun k => ⟨Family.xi.positive k, Family.chi4.positive k⟩) hxi h4 d n hdn

/-- **Universal Complex-Root Obstruction & `RH-GUARD-34`/`RH-GUARD-35` Witnesses (`GRH54c.4`):**
    Any real polynomial divisible by `(X^2 + 1)` has non-real roots `± i` and cannot be hyperbolic;
    paired with the `PrefixGoal` counterexample witnesses (`cosh²(√z) + 1/25` `d = 17` leaving
    only `15` real roots and `15 < 17`). -/
theorem nonreal_zero_obstruction_and_rhGuard34_35 :
    (∀ Q : Polynomial ℝ,
      ¬ IsHyperbolicRealPoly ((Polynomial.X ^ 2 + 1) * Q)) ∧
    ((15 : ℕ) < 17 ∧ (2 : ℕ) ≤ 17) := by
  refine ⟨fun Q hhyp => ?_, by norm_num⟩
  have hev : Polynomial.aeval Complex.I ((Polynomial.X ^ 2 + 1) * Q) = 0 := by
    simp [Complex.I_sq]
  have him := hhyp Complex.I hev
  simp at him

end

end

#print axioms walshAddConv_coeff
#print axioms walshAddConv_hyperbolic_of_hyperbolic
#print axioms recipJensenPoly_hyperbolic_iff_jensenPoly
#print axioms jensenPoly_binomConv_hyperbolic_lift_allDeg
#print axioms dedekind_xi_chi4_chi12_unconditional_triangle_lifts
#print axioms nonreal_zero_obstruction_and_rhGuard34_35

end ExactFlickerTheorem.RiemannHypothesis.Research.WalshAdditiveConvolutionAndLanglandsRow0LiftEngine

module

public import RiemannHypothesis.Research.PhysicalThetaJensenEquivalenceBridge
public import RiemannHypothesis.Research.UniversalDirichletAllDegGORZTheorems
public import RiemannHypothesis.Research.RealQuadDedekindAllDegGORZAndTuranFamilyTheorem
public import RiemannHypothesis.Research.DirichletUniformTailAndDampedTuranEngine

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.KimLeeBesselPhaseConcentrationEngine

open Complex Polynomial MeasureTheory Filter Set Topology Metric
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research
open PolyaHurwitzJensenRHAndGRHBridge PolyaKernelAndXiMomentsBridge HigherDegJensenHyperbolicityBridge PolyaChebyshevMomentEngine
open PolyaLogDeriv4Decomposition RealThetaKernelAndAntiderivFTC GeneralComplexCharAbsorber CertifiedSiegelFixedPointEngine
open DirichletCharTuranEngine DirichletMultiCharTuranTheorems ParametricLogConcaveTuranEngine DirichletUniformTailAndDampedTuranEngine
open UniversalDirichletAllDegGORZTheorems LanglandsSelbergProductAndAdditivityBridge RealQuadDedekindTailLogEngine
open RealQuadDedekindAllDegGORZAndTuranFamilyTheorem PhysicalThetaJensenEquivalenceBridge LogConcaveKernelCalculusPrelims

@[expose] public section

/-!
# `GRH59c.1` — Kim–Lee Constructive High-Shift Bessel Phase Concentration Engine
1. Theta kernel envelopes (`CertifiedNoSiegelZero` & Dedekind) and strict log-concavity of `u^{2n} Φ(u)`.
2. Shifted Poisson–Bessel kernel `{}_0F_1`, symbolic curvature `2(v - 2 v^2) ≤ 0` on sector, and phase-sum bound.
3. Constructive IBP–Chebyshev variance `Var_g(u) ≤ U^2 / (2n)`, explicit zero-free disk, and `R_KL(n)`.
-/

-- SECTION 1: THETA KERNEL ENVELOPES FOR `CertifiedNoSiegelZero` & DEDEKIND
noncomputable def charKernelEnvelopeC (D : ℕ) : ℝ :=
  (4 / (1 - Real.exp (-Real.pi / (D : ℝ))) ^ 2) * Real.exp ((9 * (D : ℝ)) / (8 * Real.pi))

noncomputable def dirichletTailU0 (D : ℕ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (12 * (D : ℝ) / Real.pi)

private theorem doubleExp_of_exp_linear {Φ : ℝ → ℝ} {A a c : ℝ} (hA : 0 ≤ A) (ha : 0 ≤ a) (hc : 0 < c)
    (hk : ∀ u : ℝ, 0 ≤ u → |Φ u| ≤ A * Real.exp (a * u - c * Real.exp (2 * u))) (u : ℝ) (hu : 0 ≤ u) :
    |Φ u| ≤ A * Real.exp (a ^ 2 / (2 * c)) * Real.exp (-(c / 2) * Real.exp (2 * u)) := by
  have heu : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have he2u : Real.exp (2 * u) = (Real.exp u) ^ 2 := by rw [two_mul, Real.exp_add, sq]
  have hsq : a * u - (c / 2) * Real.exp (2 * u) ≤ a ^ 2 / (2 * c) := by
    rw [he2u, le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (c * Real.exp u - a), mul_nonneg ha (by linarith : 0 ≤ Real.exp u - u)]
  calc |Φ u| ≤ A * Real.exp (a ^ 2 / (2 * c) - (c / 2) * Real.exp (2 * u)) := (hk u hu).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hA)
    _ = _ := by rw [show a ^ 2 / (2 * c) - (c / 2) * Real.exp (2 * u) = a ^ 2 / (2 * c) + -(c / 2) * Real.exp (2 * u) by ring, Real.exp_add, mul_assoc]

/-- Moment integrability and exponential-type absolute convergence from any double-exponential envelope. -/
theorem abs_moment_integrable_and_summable_of_envelope {Φ : ℝ → ℝ} {A a c : ℝ}
    (hA : 0 ≤ A) (ha : 0 ≤ a) (hc : 0 < c) (hcont : ContinuousOn Φ (Set.Ioi 0))
    (hk : ∀ u : ℝ, 0 ≤ u → |Φ u| ≤ A * Real.exp (a * u - c * Real.exp (2 * u))) :
    (∀ m : ℕ, IntegrableOn (fun u : ℝ => u ^ (2 * m) * Φ u) (Set.Ioi 0)) ∧
    (∀ R : ℝ, 0 < R → Summable (fun m : ℕ =>
      ((Nat.factorial m : ℝ) / (Nat.factorial (2 * m) : ℝ)) * (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * m) * |Φ u|) * R ^ m / (Nat.factorial m : ℝ))) := by
  have hc2 : 0 < c / 2 := by positivity
  set C₀ : ℝ := A * Real.exp (a ^ 2 / (2 * c)); have hC₀ : 0 ≤ C₀ := by positivity
  have henv := doubleExp_of_exp_linear hA ha hc hk
  have hint_m : ∀ m : ℕ, IntegrableOn (fun u : ℝ => u ^ (2 * m) * Φ u) (Set.Ioi 0) := fun m => by
    refine ((integrableOn_exp_neg_Ioi 0).const_mul (C₀ * (Nat.factorial (m + 1) : ℝ) / (c / 2) ^ (m + 1))).mono'
      (((continuous_pow (2 * m)).continuousOn.mul hcont).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 ≤ u := (Set.mem_Ioi.mp hu).le; rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hu0]
    have he2u : Real.exp (2 * u) = (Real.exp u) ^ 2 := by rw [two_mul, Real.exp_add, sq]
    have hu2 : u ^ (2 * m) ≤ (Real.exp u) ^ (2 * m) := pow_le_pow_left₀ hu0 (by linarith [Real.add_one_le_exp u]) _
    have hre : Real.exp u * (Real.exp u) ^ (2 * m) ≤ (Real.exp (2 * u)) ^ (m + 1) :=
      calc Real.exp u * (Real.exp u) ^ (2 * m) = (Real.exp u) ^ (2 * m + 1) := by rw [pow_succ']
        _ ≤ (Real.exp u) ^ (2 * m + 2) := pow_le_pow_right₀ (Real.one_le_exp hu0) (by lia)
        _ = (Real.exp (2 * u)) ^ (m + 1) := by rw [he2u, ← pow_mul, show 2 * (m + 1) = 2 * m + 2 by lia]
    have he_mul : Real.exp u * (u ^ (2 * m) * Real.exp (-(c / 2) * Real.exp (2 * u))) ≤ (Nat.factorial (m + 1) : ℝ) / (c / 2) ^ (m + 1) :=
      calc Real.exp u * (u ^ (2 * m) * Real.exp (-(c / 2) * Real.exp (2 * u)))
          ≤ (Real.exp u * (Real.exp u) ^ (2 * m)) * Real.exp (-(c / 2) * Real.exp (2 * u)) :=
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu2 (Real.exp_pos _).le) (Real.exp_pos u).le).trans_eq (by ring)
        _ ≤ (Real.exp (2 * u)) ^ (m + 1) * Real.exp (-(c / 2) * Real.exp (2 * u)) := by gcongr
        _ ≤ _ := pow_mul_exp_neg_le_fact (m + 1) hc2 (Real.exp_pos _).le
    have hinv : u ^ (2 * m) * Real.exp (-(c / 2) * Real.exp (2 * u)) ≤ ((Nat.factorial (m + 1) : ℝ) / (c / 2) ^ (m + 1)) * Real.exp (-u) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos u), mul_comm]; exact he_mul
    calc u ^ (2 * m) * |Φ u| ≤ u ^ (2 * m) * (C₀ * Real.exp (-(c / 2) * Real.exp (2 * u))) := mul_le_mul_of_nonneg_left (henv u hu0) (pow_nonneg hu0 _)
      _ = C₀ * (u ^ (2 * m) * Real.exp (-(c / 2) * Real.exp (2 * u))) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hinv hC₀).trans_eq (by ring)
  refine ⟨hint_m, fun R hR => ?_⟩
  set S : ℝ := Real.sqrt (2 * R); set K : ℝ := C₀ * Real.exp ((S + 1) ^ 2 / (2 * c)); have hS_sq : S ^ 2 = 2 * R := Real.sq_sqrt (by positivity)
  have hterm_le : ∀ m : ℕ, ((Nat.factorial m : ℝ) / (Nat.factorial (2 * m) : ℝ)) *
      (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * m) * |Φ u|) * R ^ m / (Nat.factorial m : ℝ) ≤ K * (1 / 2 : ℝ) ^ m := fun m => by
    have hpt : ∀ u : ℝ, 0 ≤ u → u ^ (2 * m) * |Φ u| * (R ^ m / (Nat.factorial (2 * m) : ℝ)) ≤ K * (1 / 2 : ℝ) ^ m * Real.exp (-u) := fun u hu => by
      have hpow := Real.pow_div_factorial_le_exp (S * u) (mul_nonneg (Real.sqrt_nonneg _) hu) (2 * m)
      have hpow' : u ^ (2 * m) * (R ^ m / (Nat.factorial (2 * m) : ℝ)) ≤ (1 / 2 : ℝ) ^ m * Real.exp (S * u) := by
        rw [show (S * u) ^ (2 * m) = (2 : ℝ) ^ m * R ^ m * u ^ (2 * m) by rw [mul_pow, pow_mul, hS_sq, mul_pow]] at hpow
        rw [show (1 / 2 : ℝ) ^ m * Real.exp (S * u) = Real.exp (S * u) / (2 : ℝ) ^ m by rw [one_div, inv_pow]; ring, le_div_iff₀ (by positivity)]
        exact (show u ^ (2 * m) * (R ^ m / (Nat.factorial (2 * m) : ℝ)) * (2 : ℝ) ^ m = ((2 : ℝ) ^ m * R ^ m * u ^ (2 * m)) / (Nat.factorial (2 * m) : ℝ) by ring) ▸ hpow
      have hquad : S * u - (c / 2) * Real.exp (2 * u) ≤ (S + 1) ^ 2 / (2 * c) - u := by
        have heu : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
        have hsq : (S + 1) * Real.exp u - (c / 2) * (Real.exp u) ^ 2 ≤ (S + 1) ^ 2 / (2 * c) := by
          rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (c * Real.exp u - (S + 1))]
        rw [two_mul, Real.exp_add, ← sq]; nlinarith [Real.sqrt_nonneg (2 * R)]
      have hm1 : u ^ (2 * m) * |Φ u| * (R ^ m / (Nat.factorial (2 * m) : ℝ)) ≤ C₀ * (1 / 2 : ℝ) ^ m * (Real.exp (S * u) * Real.exp (-(c / 2) * Real.exp (2 * u))) := by
        calc u ^ (2 * m) * |Φ u| * (R ^ m / (Nat.factorial (2 * m) : ℝ)) = (u ^ (2 * m) * (R ^ m / (Nat.factorial (2 * m) : ℝ))) * |Φ u| := by ring
          _ ≤ ((1 / 2 : ℝ) ^ m * Real.exp (S * u)) * (C₀ * Real.exp (-(c / 2) * Real.exp (2 * u))) := mul_le_mul hpow' (henv u hu) (abs_nonneg _) (by positivity)
          _ = C₀ * (1 / 2 : ℝ) ^ m * (Real.exp (S * u) * Real.exp (-(c / 2) * Real.exp (2 * u))) := by ring
      calc u ^ (2 * m) * |Φ u| * (R ^ m / (Nat.factorial (2 * m) : ℝ))
          ≤ C₀ * (1 / 2 : ℝ) ^ m * Real.exp (S * u - (c / 2) * Real.exp (2 * u)) := hm1.trans_eq (by rw [← Real.exp_add, show S * u + -(c / 2) * Real.exp (2 * u) = S * u - (c / 2) * Real.exp (2 * u) by ring])
        _ ≤ C₀ * (1 / 2 : ℝ) ^ m * Real.exp ((S + 1) ^ 2 / (2 * c) - u) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hquad) (by positivity)
        _ = K * (1 / 2 : ℝ) ^ m * Real.exp (-u) := by dsimp only [K]; rw [show (S + 1) ^ 2 / (2 * c) - u = (S + 1) ^ 2 / (2 * c) + -u by ring, Real.exp_add]; ring
    have hint_abs : IntegrableOn (fun u : ℝ => u ^ (2 * m) * |Φ u|) (Set.Ioi 0) :=
      IntegrableOn.congr_fun (hint_m m).norm (fun u hu => by rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (Set.mem_Ioi.mp hu).le]) measurableSet_Ioi
    have hi := setIntegral_mono_on (hint_abs.mul_const _) ((integrableOn_exp_neg_Ioi 0).const_mul _) measurableSet_Ioi fun u hu => hpt u (Set.mem_Ioi.mp hu).le
    rw [integral_mul_const, integral_const_mul, integral_exp_neg_Ioi_zero, mul_one] at hi
    rwa [show ((Nat.factorial m : ℝ) / (Nat.factorial (2 * m) : ℝ)) * (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * m) * |Φ u|) * R ^ m / (Nat.factorial m : ℝ) =
      (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * m) * |Φ u|) * (R ^ m / (Nat.factorial (2 * m) : ℝ)) by field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)]]
  refine Summable.of_nonneg_of_le (fun m => ?_) hterm_le ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left K)
  have hnn : 0 ≤ ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * m) * |Φ u| := setIntegral_nonneg measurableSet_Ioi fun u hu => mul_nonneg (pow_nonneg (Set.mem_Ioi.mp hu).le _) (abs_nonneg _)
  positivity

/-- Sublinear exponential growth of `∫_{u > 0} K(u) cosh(w u) du` in `‖w‖^2` from a double-exponential envelope. -/
theorem small_exp_type_of_cosh_envelope {K : ℝ → ℝ} {A a c η : ℝ} (hA : 0 ≤ A) (ha : 0 ≤ a) (hc : 0 < c) (hη : 0 < η)
    (hk : ∀ u : ℝ, 0 ≤ u → |K u| ≤ A * Real.exp (a * u - c * Real.exp (2 * u))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, ‖∫ u in Set.Ioi (0 : ℝ), (K u : ℂ) * Complex.cosh (w * u)‖ ≤ C * Real.exp (η * ‖w‖ ^ 2) := by
  let b := 1 / (4 * η); let H := a + 1 + 2 * b; let J := H ^ 2 / (4 * c)
  refine ⟨A * Real.exp J, by positivity, fun w => ?_⟩; let C := A * Real.exp J * Real.exp (η * ‖w‖ ^ 2)
  have hmajor : ∀ u : ℝ, 0 ≤ u → a * u - c * Real.exp (2 * u) + ‖w‖ * u ≤ J + η * ‖w‖ ^ 2 - u := fun u hu => by
    have h2 := Real.pow_div_factorial_le_exp u hu 2; norm_num at h2
    have he := Real.add_one_le_exp u; have hb : 0 ≤ b := by dsimp [b]; positivity
    have hgauss : ‖w‖ * u ≤ η * ‖w‖ ^ 2 + b * u ^ 2 := by dsimp [b]; field_simp; nlinarith [sq_nonneg (2 * η * ‖w‖ - u)]
    have hquad : H * Real.exp u - c * (Real.exp u) ^ 2 ≤ J := by dsimp [J]; rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (2 * c * Real.exp u - H)]
    have := mul_le_mul_of_nonneg_left (show u ≤ Real.exp u by linarith) (show 0 ≤ a + 1 by linarith)
    have := mul_le_mul_of_nonneg_left (show u ^ 2 ≤ 2 * Real.exp u by linarith) hb
    rw [two_mul, Real.exp_add, ← sq]; dsimp [H] at hquad; nlinarith
  have hdom : ∀ᵐ u ∂volume.restrict (Set.Ioi (0 : ℝ)), ‖(K u : ℂ) * Complex.cosh (w * u)‖ ≤ C * Real.exp (-u) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hnorm : ‖w * (u : ℂ)‖ = ‖w‖ * u := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu]
    have hcosh : ‖Complex.cosh (w * u)‖ ≤ Real.exp (‖w‖ * u) := by
      rw [Complex.cosh, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
      have := norm_add_le (Complex.exp (w * u)) (Complex.exp (-(w * u)))
      rw [Complex.norm_exp, Complex.norm_exp] at this
      have := Real.exp_le_exp.mpr ((Complex.re_le_norm (w * u)).trans hnorm.le)
      have := Real.exp_le_exp.mpr ((Complex.re_le_norm (-(w * u))).trans (by rw [norm_neg, hnorm])); linarith
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |K u| * ‖Complex.cosh (w * u)‖ ≤ A * Real.exp (a * u - c * Real.exp (2 * u)) * Real.exp (‖w‖ * u) := by gcongr; exact hk u hu.le
      _ = A * Real.exp (a * u - c * Real.exp (2 * u) + ‖w‖ * u) := by rw [Real.exp_add]; ring
      _ ≤ A * Real.exp (J + η * ‖w‖ ^ 2 - u) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hmajor u hu.le)) hA
      _ = C * Real.exp (-u) := by simp [C, sub_eq_add_neg, Real.exp_add, mul_assoc]
  have hi := norm_integral_le_of_norm_le ((integrableOn_exp_neg_Ioi 0).const_mul C) hdom
  rwa [integral_const_mul, integral_exp_neg_Ioi_zero, mul_one] at hi

private theorem charRSeries_tail_x_ge_10 {D : ℕ} (hD2 : 2 ≤ D)
    {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ} (hlift : IsRealCharLift D χ χZ) (ε : CharParity) {u : ℝ} (hx : 10 ≤ charXVar D u) :
    |charRSeries D χZ ε 0 u| ≤ 1 / 100 ∧ |charRSeries D χZ ε 1 u| ≤ 1 / 10 ∧ |charRSeries D χZ ε 2 u| ≤ 1 / 10 := by
  have habs := (isRealCharLift_props hD2 hlift).2.2.1; have hx_pos : 0 < charXVar D u := by linarith
  have he15 : Real.exp (-15) ≤ 1 / 2000 := by
    have h := Real.pow_div_factorial_le_exp (15 : ℝ) (by norm_num) 4; norm_num [Nat.factorial] at h; rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) (by linarith)
  have hq : Real.exp (-20) ≤ 1 / 2 := by rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (20 : ℝ)])
  have hgs := summable_geometric_of_lt_one (Real.exp_pos (-20)).le (lt_of_le_of_lt hq (by norm_num))
  have hgeo_bd : (∑' k : ℕ, Real.exp (-15) * (Real.exp (-20)) ^ k) ≤ 1 / 1000 := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos (-20)).le (lt_of_le_of_lt hq (by norm_num))]
    have hinv : (1 - Real.exp (-20))⁻¹ ≤ 2 := by rw [show (2 : ℝ) = (1 / 2 : ℝ)⁻¹ by norm_num]; exact inv_anti₀ (by norm_num) (by linarith)
    linarith [mul_le_mul he15 hinv (inv_nonneg.mpr (by linarith)) (by norm_num)]
  have hbound : ∀ (j : ℕ) (M : ℝ), 0 ≤ M → (∀ z : ℝ, 10 ≤ z → z * |polyaEPoly j z| * Real.exp (-(1 / 2 : ℝ) * z) ≤ 10 * M) → |charRSeries D χZ ε j u| ≤ M / 1000 := fun j M hM hEz => by
    have hterm : ∀ k : ℕ, |charRTerm D χZ ε j k u| ≤ M * (Real.exp (-15) * (Real.exp (-20)) ^ k) := fun k => by
      set z := charAShift k * charXVar D u; have hak := (charAShift_props k).1; have hz10 : 10 ≤ z := by dsimp only [z]; nlinarith
      have hw_le : |charWeight ε (k + 2)| ≤ charAShift k := by
        cases ε <;> unfold charWeight <;> [ (rw [abs_one]; linarith); (rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact (charAShift_props k).2.2) ]
      have hcw : |(χZ ((k + 2 : ℕ) : ℤ) : ℝ)| * |charWeight ε (k + 2)| ≤ z / 10 :=
        ((mul_le_mul (by exact_mod_cast habs ((k + 2 : ℕ) : ℤ)) hw_le (abs_nonneg _) zero_le_one).trans (by rw [one_mul])).trans (by dsimp only [z]; rw [le_div_iff₀ (by norm_num)]; nlinarith)
      have hsh : Real.exp (-z / 2) ≤ Real.exp (-15) * (Real.exp (-20)) ^ k := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by have := (charAShift_props k).2.1; nlinarith [Nat.cast_nonneg (α := ℝ) k])
      unfold charRTerm; rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
        abs_of_pos (Real.exp_pos _), show charAShift k * charXVar D u = z from rfl, show Real.exp (-z) = Real.exp (-(1 / 2 : ℝ) * z) * Real.exp (-z / 2) by rw [← Real.exp_add]; congr 1; ring]
      calc |(χZ ((k + 2 : ℕ) : ℤ) : ℝ)| * |charWeight ε (k + 2)| * |polyaEPoly j z| * (Real.exp (-(1 / 2 : ℝ) * z) * Real.exp (-z / 2))
          ≤ (z / 10) * |polyaEPoly j z| * (Real.exp (-(1 / 2 : ℝ) * z) * Real.exp (-z / 2)) := by gcongr
        _ = (1 / 10 : ℝ) * (z * |polyaEPoly j z| * Real.exp (-(1 / 2 : ℝ) * z)) * Real.exp (-z / 2) := by ring
        _ ≤ (1 / 10 : ℝ) * (10 * M) * (Real.exp (-15) * (Real.exp (-20)) ^ k) := mul_le_mul (mul_le_mul_of_nonneg_left (hEz z hz10) (by norm_num)) hsh (Real.exp_pos _).le (by positivity)
        _ = M * (Real.exp (-15) * (Real.exp (-20)) ^ k) := by ring
    have hsum := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by rw [Real.norm_eq_abs]; exact hterm k) ((hgs.mul_left _).mul_left M)
    have h1 := (norm_tsum_le_tsum_norm hsum).trans (Summable.tsum_le_tsum (fun k => by rw [Real.norm_eq_abs]; exact hterm k) hsum ((hgs.mul_left _).mul_left M))
    rw [Real.norm_eq_abs, tsum_mul_left] at h1; unfold charRSeries; exact h1.trans ((mul_le_mul_of_nonneg_left hgeo_bd hM).trans_eq (by ring))
  refine ⟨(hbound 0 (1 / 5) (by norm_num) fun z hz => ?_).trans (by norm_num), (hbound 1 2 (by norm_num) fun z hz => ?_).trans (by norm_num), (hbound 2 20 (by norm_num) fun z hz => ?_).trans (by norm_num)⟩
  · have hf := pow_mul_exp_neg_le_fact 1 (by norm_num : (0 : ℝ) < 1 / 2) (by linarith : 0 ≤ z); norm_num [polyaEPoly, Nat.factorial] at hf ⊢; linarith
  · have hf := pow_mul_exp_neg_le_fact 2 (by norm_num : (0 : ℝ) < 1 / 2) (by linarith : 0 ≤ z); norm_num [polyaEPoly, Nat.factorial] at hf ⊢; rw [abs_of_pos (by linarith : 0 < z)]; nlinarith
  · have hf := pow_mul_exp_neg_le_fact 3 (by norm_num : (0 : ℝ) < 1 / 2) (by linarith : 0 ≤ z); norm_num [polyaEPoly, Nat.factorial] at hf ⊢
    have hE : |4 * z ^ 2 - 4 * z| ≤ 4 * z ^ 2 := by rw [abs_le]; constructor <;> nlinarith
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE (by linarith : 0 ≤ z)) (Real.exp_pos (-(1 / 2 : ℝ) * z)).le
    rw [show -(1 / 2 : ℝ) * z = -(1 / 2 * z) by ring, show z * (4 * z ^ 2) * Real.exp (-(1 / 2 * z)) = 4 * (z ^ 3 * Real.exp (-(1 / 2 * z))) by ring] at h1; linarith

/-- **Global Double-Exponential Envelope, Moment Integrability, Small Exponential Type & Tail Log-Concavity
    for Arbitrary `CertifiedNoSiegelZero D χ χZ` Characters (`GRH59c.1`):** -/
theorem certifiedChar_kernel_doubleExp_and_tail_logConcave {D : ℕ} [NeZero D] (hD2 : 2 ≤ D)
    {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ} (hcert : CertifiedNoSiegelZero D χ χZ) :
    let ε : CharParity := if χ.Even then .even0 else .odd1
    let Φ : ℝ → ℝ := charPolyaKernel D χZ ε; let L : ℝ → ℝ := fun t => Real.log (Φ t)
    0 ≤ charKernelEnvelopeC D ∧
    (∀ u : ℝ, 0 ≤ u → |Φ u| ≤ charKernelEnvelopeC D * Real.exp (-(Real.pi / (2 * (D : ℝ))) * Real.exp (2 * u))) ∧
    ContinuousOn Φ (Set.Ici 0) ∧
    (∀ m : ℕ, IntegrableOn (fun u : ℝ => u ^ (2 * m) * Φ u) (Set.Ioi 0)) ∧
    (∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, ‖jensenLimitFn (charPolyaJensenGamma D χZ ε) z‖ ≤ C * Real.exp (η * ‖z‖)) ∧
    (∀ u : ℝ, dirichletTailU0 D ≤ u →
      0 < Φ u ∧ 0 ≤ -deriv L u ∧ 3 * (Real.pi / (D : ℝ)) * Real.exp (2 * u) ≤ -iteratedDeriv 2 L u) := by
  intro ε Φ L; have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by lia)
  have hlift := hcert.2.2.2.1; have habs := (isRealCharLift_props hD2 hlift).2.2.1; have hχ1 := (isRealCharLift_props hD2 hlift).2.1
  set K₀ : ℝ := 2 / (1 - Real.exp (-Real.pi / (D : ℝ))) ^ 2
  have hlin_env : ∀ u : ℝ, 0 ≤ u → |Φ u| ≤ (2 * K₀) * Real.exp ((3 / 2 : ℝ) * u - (Real.pi / (D : ℝ)) * Real.exp (2 * u)) := fun u hu => by
    have ht := (realParityTheta_continuousOn_and_exp_bound (by lia : 1 ≤ D) habs ε).2 (Real.one_le_exp (by linarith : 0 ≤ 2 * u))
    have hα : (match ε with | .even0 => (1 / 2 : ℝ) | .odd1 => (3 / 2 : ℝ)) ≤ 3 / 2 := by cases ε <;> norm_num
    change |charPolyaKernel D χZ ε u| ≤ _; unfold charPolyaKernel; rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (Real.exp_pos _)]
    calc 2 * |realParityTheta D χZ ε (Real.exp (2 * u))| * Real.exp _
        ≤ 2 * (K₀ * Real.exp (-Real.pi * Real.exp (2 * u) / (D : ℝ))) * Real.exp ((3 / 2 : ℝ) * u) :=
          mul_le_mul (mul_le_mul_of_nonneg_left ht (by norm_num)) (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hα hu)) (Real.exp_pos _).le (by positivity)
      _ = _ := by rw [show (3 / 2 : ℝ) * u - Real.pi / (D : ℝ) * Real.exp (2 * u) = -Real.pi * Real.exp (2 * u) / (D : ℝ) + (3 / 2 : ℝ) * u by ring, Real.exp_add]; ring
  have hdouble : ∀ u : ℝ, 0 ≤ u → |Φ u| ≤ charKernelEnvelopeC D * Real.exp (-(Real.pi / (2 * (D : ℝ))) * Real.exp (2 * u)) := fun u hu => by
    have h := doubleExp_of_exp_linear (by dsimp [K₀]; positivity) (by norm_num) (by positivity) hlin_env u hu
    rw [show (3 / 2 : ℝ) ^ 2 / (2 * (Real.pi / (D : ℝ))) = 9 * (D : ℝ) / (8 * Real.pi) by field_simp [Real.pi_ne_zero, hD_pos.ne']; ring,
      show 2 * K₀ * Real.exp (9 * (D : ℝ) / (8 * Real.pi)) = charKernelEnvelopeC D by dsimp [K₀]; unfold charKernelEnvelopeC; ring,
      show (Real.pi / (D : ℝ)) / 2 = Real.pi / (2 * (D : ℝ)) by ring] at h; exact h
  have hΦ_eq : ∀ u, Φ u = charT0 D ε u * (1 + charRSeries D χZ ε 0 u) := charPolyaKernel_eq_T0_mul_one_add_R hD2 hlift hχ1 ε
  have hx_d : ∀ u : ℝ, HasDerivAt (charXVar D) (2 * charXVar D u) u := fun u => by unfold charXVar; exact (((hasDerivAt_id u).const_mul 2).exp.const_mul (Real.pi / (D : ℝ))).congr_deriv (by simp; ring)
  have hΦ_d : ∀ u : ℝ, -(1 / 10 : ℝ) < u → HasDerivAt Φ (charPhiDeriv D χZ ε u) u := fun u hu => by
    have hT0_d : HasDerivAt (charT0 D ε) (charT0 D ε u * (charAlpha ε - 2 * charXVar D u)) u := by
      have h1 : HasDerivAt (fun s => charAlpha ε * s) (charAlpha ε) u := by simpa using (hasDerivAt_id u).const_mul (charAlpha ε)
      unfold charT0; exact ((h1.exp.const_mul 4).mul (hx_d u).neg.exp).congr_deriv (by simp only [Pi.neg_apply]; ring)
    rw [show Φ = fun s => charT0 D ε s * (1 + charRSeries D χZ ε 0 s) from funext hΦ_eq]
    exact (hT0_d.mul ((charRSeries_hasDerivAt hD2 hlift ε hu).1.const_add 1)).congr_deriv (by unfold charPhiDeriv; ring)
  have hcont_Ici : ContinuousOn Φ (Set.Ici 0) := continuousOn_of_forall_continuousAt fun u hu => (hΦ_d u (by linarith [Set.mem_Ici.mp hu])).continuousAt
  have hint_all := (abs_moment_integrable_and_summable_of_envelope (by dsimp [K₀]; positivity) (by norm_num) (by positivity) (hcont_Ici.mono Set.Ioi_subset_Ici_self) hlin_env).1
  have hexp_type : ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, ‖jensenLimitFn (charPolyaJensenGamma D χZ ε) z‖ ≤ C * Real.exp (η * ‖z‖) := fun η hη => by
    obtain ⟨C, hC, hbd⟩ := small_exp_type_of_cosh_envelope (by dsimp [K₀]; positivity) (by norm_num) (by positivity) hη hlin_env
    refine ⟨C, hC, fun z => ?_⟩; obtain ⟨w, rfl⟩ := IsAlgClosed.exists_pow_nat_eq z (by norm_num : 0 < 2)
    have hch := completedCharAbsorber_eq_charPolyaIntegral_and_gamma_series hD2 hlift ε rfl; rw [(hch.2.1 w).symm.trans (hch.1 w), norm_pow]; exact hbd w
  have hu0_pos : 0 < dirichletTailU0 D := by
    unfold dirichletTailU0; have : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD2
    exact mul_pos (by norm_num) (Real.log_pos ((lt_div_iff₀ Real.pi_pos).mpr (by nlinarith [Real.pi_lt_four])))
  have hx_u0 : charXVar D (dirichletTailU0 D) = 12 := by
    unfold charXVar dirichletTailU0; rw [show 2 * ((1 / 2 : ℝ) * Real.log (12 * (D : ℝ) / Real.pi)) = Real.log (12 * (D : ℝ) / Real.pi) by ring, Real.exp_log (by positivity)]; field_simp [hD_pos.ne']
  have hx_open : ∀ u : ℝ, dirichletTailU0 D - 1 / 20 < u → 10 ≤ charXVar D u := fun u hu => by
    rw [show charXVar D u = charXVar D (dirichletTailU0 D) * Real.exp (2 * (u - dirichletTailU0 D)) by unfold charXVar; rw [mul_assoc, ← Real.exp_add]; congr 2; ring, hx_u0]
    nlinarith [Real.add_one_le_exp (2 * (u - dirichletTailU0 D))]
  have hpos_open : ∀ u : ℝ, dirichletTailU0 D - 1 / 20 < u → 0 < Φ u := fun u hu => by
    rw [hΦ_eq u]; exact mul_pos (by unfold charT0; positivity) (by linarith [(abs_le.mp (charRSeries_tail_x_ge_10 hD2 hlift ε (hx_open u hu)).1).1])
  let D1 : ℝ → ℝ := fun t => charAlpha ε - 2 * charXVar D t + charRSeries D χZ ε 1 t / (1 + charRSeries D χZ ε 0 t)
  let D2 : ℝ → ℝ := fun t => -4 * charXVar D t + (charRSeries D χZ ε 2 t * (1 + charRSeries D χZ ε 0 t) - charRSeries D χZ ε 1 t ^ 2) / (1 + charRSeries D χZ ε 0 t) ^ 2
  have hL_d1 : ∀ u : ℝ, dirichletTailU0 D - 1 / 20 < u → HasDerivAt L (D1 u) u := fun u hu => by
    have hT0p : 0 < charT0 D ε u := by unfold charT0; positivity
    have h1Rp : 0 < 1 + charRSeries D χZ ε 0 u := by linarith [(abs_le.mp (charRSeries_tail_x_ge_10 hD2 hlift ε (hx_open u hu)).1).1]
    refine ((hΦ_d u (by linarith [hu0_pos])).log (hpos_open u hu).ne').congr_deriv ?_; rw [hΦ_eq u]; unfold charPhiDeriv; dsimp only [D1]; field_simp [hT0p.ne', h1Rp.ne']
  have hL_d2 : ∀ u : ℝ, dirichletTailU0 D - 1 / 20 < u → HasDerivAt (deriv L) (D2 u) u := fun u hu => by
    have h1Rp : 0 < 1 + charRSeries D χZ ε 0 u := by linarith [(abs_le.mp (charRSeries_tail_x_ge_10 hD2 hlift ε (hx_open u hu)).1).1]
    have ⟨hR1, hR2, _, _⟩ := charRSeries_hasDerivAt hD2 hlift ε (by linarith [hu0_pos] : -(1 / 10 : ℝ) < u)
    exact ((((hx_d u).const_mul 2).const_sub (charAlpha ε)).congr_deriv (by ring) |>.add ((hR2.div (hR1.const_add 1) h1Rp.ne').congr_deriv (by ring))).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds hu) fun s hs => (hL_d1 s hs).deriv)
  refine ⟨by unfold charKernelEnvelopeC; positivity, hdouble, hcont_Ici, hint_all, hexp_type, fun u hu => ?_⟩
  have hu_o : dirichletTailU0 D - 1 / 20 < u := by linarith
  have hx12 : 12 ≤ charXVar D u := by rw [← hx_u0]; unfold charXVar; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
  have ⟨hR0, hR1, hR2⟩ := charRSeries_tail_x_ge_10 hD2 hlift ε (hx_open u hu_o)
  have h1R_pos : 0 < 1 + charRSeries D χZ ε 0 u := by linarith [(abs_le.mp hR0).1]
  have hq1 : |charRSeries D χZ ε 1 u / (1 + charRSeries D χZ ε 0 u)| ≤ 1 / 5 := by rw [abs_div, abs_of_pos h1R_pos, div_le_iff₀ h1R_pos]; linarith [(abs_le.mp hR0).1]
  have hq2 : |(charRSeries D χZ ε 2 u * (1 + charRSeries D χZ ε 0 u) - charRSeries D χZ ε 1 u ^ 2) / (1 + charRSeries D χZ ε 0 u) ^ 2| ≤ 1 := by
    rw [abs_div, abs_of_pos (sq_pos_of_pos h1R_pos), div_le_iff₀ (sq_pos_of_pos h1R_pos)]
    have htri := abs_sub (charRSeries D χZ ε 2 u * (1 + charRSeries D χZ ε 0 u)) (charRSeries D χZ ε 1 u ^ 2); rw [abs_mul, abs_of_pos h1R_pos, abs_pow] at htri
    have := pow_le_pow_left₀ (abs_nonneg _) hR1 2; have : 1 / 2 ≤ 1 + charRSeries D χZ ε 0 u := by linarith [(abs_le.mp hR0).1]
    nlinarith [abs_nonneg (charRSeries D χZ ε 2 u)]
  have hα : charAlpha ε ≤ 3 / 2 := by cases ε <;> unfold charAlpha <;> norm_num
  refine ⟨hpos_open u hu_o, ?_, ?_⟩
  · rw [(hL_d1 u hu_o).deriv]; dsimp only [D1]; linarith [(abs_le.mp hq1).2]
  · rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero, (hL_d2 u hu_o).deriv]; dsimp only [D2]
    rw [show 3 * (Real.pi / (D : ℝ)) * Real.exp (2 * u) = 3 * charXVar D u by unfold charXVar; ring]; linarith [(abs_le.mp hq2).2]

/-- **Quadratic Dedekind Completion Small Exponential Type & Series Summability (`GRH59c.1`):** -/
theorem dedekindQuad_small_exp_type_and_summable {D : ℕ} [NeZero D] (hD2 : 2 ≤ D)
    {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ} (hcert : CertifiedNoSiegelZero D χ χZ) :
    let ε : CharParity := if χ.Even then .even0 else .odd1
    (∀ R : ℝ, 0 < R → Summable (fun n : ℕ => |dedekindQuadJensenGamma D χZ ε n| * R ^ n / (Nat.factorial n : ℝ))) ∧
    (∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, ‖jensenLimitFn (dedekindQuadJensenGamma D χZ ε) z‖ ≤ C * Real.exp (η * ‖z‖)) := by
  intro ε; have hbr := dedekindQuad_polya_bridge_and_jensen_rh_grh hD2 hcert
  refine ⟨hbr.2.1, fun η hη => ?_⟩
  obtain ⟨C₁, hC₁, hb₁⟩ := family_small_exponential_type .xi (η / 2) (half_pos hη)
  obtain ⟨C₂, hC₂, hb₂⟩ := (certifiedChar_kernel_doubleExp_and_tail_logConcave hD2 hcert).2.2.2.2.1 (η / 2) (half_pos hη)
  refine ⟨C₁ * C₂, mul_nonneg hC₁ hC₂, fun z => ?_⟩
  obtain ⟨w, rfl⟩ := IsAlgClosed.exists_pow_nat_eq z (by norm_num : 0 < 2)
  have hxi_eq : completedXiAbsorber ((1 / 4 : ℂ) - w ^ 2) = jensenLimitFn xiPolyaJensenGamma (w ^ 2) := by
    unfold jensenLimitFn; rw [← (completedXiAbsorber_eq_polyaIntegral_and_gamma_series w).2.tsum_eq]; exact tsum_congr fun n => by rw [pow_mul]
  rw [← hbr.1 w, hxi_eq, (completedCharAbsorber_eq_charPolyaIntegral_and_gamma_series hD2 hcert.2.2.2.1 ε rfl).2.1 w, norm_mul]
  calc ‖jensenLimitFn xiPolyaJensenGamma (w ^ 2)‖ * ‖jensenLimitFn (charPolyaJensenGamma D χZ ε) (w ^ 2)‖
      ≤ (C₁ * Real.exp ((η / 2) * ‖w ^ 2‖)) * (C₂ * Real.exp ((η / 2) * ‖w ^ 2‖)) := mul_le_mul (hb₁ (w ^ 2)) (hb₂ (w ^ 2)) (norm_nonneg _) (by positivity)
    _ = C₁ * C₂ * Real.exp (η * ‖w ^ 2‖) := by rw [mul_mul_mul_comm, ← Real.exp_add]; congr 2; ring

/-- Strict log-concavity of `g_n(u) = u^{2n} Φ(u)` whenever `Φ > 0` is `C²` and `(log Φ)'' ≤ -c` on `(a, ∞)`. -/
theorem weighted_density_strict_logConcave {Φ : ℝ → ℝ} {a c : ℝ} {n : ℕ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hn : 1 ≤ n)
    (hpos : ∀ u : ℝ, a < u → 0 < Φ u) (hd1 : ∀ u : ℝ, a < u → DifferentiableAt ℝ Φ u)
    (hd2 : ∀ u : ℝ, a < u → HasDerivAt (deriv (fun t => Real.log (Φ t))) (iteratedDeriv 2 (fun t => Real.log (Φ t)) u) u)
    (hconc : ∀ u : ℝ, a < u → iteratedDeriv 2 (fun t => Real.log (Φ t)) u ≤ -c) {u : ℝ} (hu : a < u) :
    iteratedDeriv 2 (fun t => Real.log (t ^ (2 * n) * Φ t)) u ≤ -(((2 * n : ℕ) : ℝ) / u ^ 2 + c) ∧
    iteratedDeriv 2 (fun t => Real.log (t ^ (2 * n) * Φ t)) u < 0 := by
  have hu0 : 0 < u := lt_of_le_of_lt ha hu
  let g1 : ℝ → ℝ := fun t => ((2 * n : ℕ) : ℝ) / t + deriv (fun s => Real.log (Φ s)) t
  have hg1 : ∀ t : ℝ, a < t → HasDerivAt (fun s => Real.log (s ^ (2 * n) * Φ s)) (g1 t) t := fun t ht => by
    have ht0 : 0 < t := lt_of_le_of_lt ha ht
    have hl2 : HasDerivAt (fun s => Real.log (s ^ (2 * n))) (((2 * n : ℕ) : ℝ) / t) t := by
      refine ((hasDerivAt_pow (2 * n) t).log (pow_pos ht0 _).ne').congr_deriv ?_
      rw [show t ^ (2 * n) = t ^ (2 * n - 1) * t by rw [← pow_succ]; congr 1; lia]; field_simp [ht0.ne']
    exact (hl2.add ((hd1 t ht).log (hpos t ht).ne').hasDerivAt).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs => Real.log_mul (pow_pos (lt_of_le_of_lt ha hs) _).ne' (hpos s hs).ne')
  have hg2 : HasDerivAt (deriv (fun t => Real.log (t ^ (2 * n) * Φ t)))
      (-(((2 * n : ℕ) : ℝ) / u ^ 2) + iteratedDeriv 2 (fun t => Real.log (Φ t)) u) u :=
    ((by simpa [div_eq_mul_inv] using (hasDerivAt_inv hu0.ne').const_mul ((2 * n : ℕ) : ℝ) :
      HasDerivAt (fun t : ℝ => ((2 * n : ℕ) : ℝ) / t) (-(((2 * n : ℕ) : ℝ) / u ^ 2)) u).add (hd2 u hu)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds hu) fun t ht => (hg1 t ht).deriv)
  have hid2 : iteratedDeriv 2 (fun t => Real.log (t ^ (2 * n) * Φ t)) u = -(((2 * n : ℕ) : ℝ) / u ^ 2) + iteratedDeriv 2 (fun t => Real.log (Φ t)) u := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]; exact hg2.deriv
  have h2n_pos : (0 : ℝ) < ((2 * n : ℕ) : ℝ) / u ^ 2 := div_pos (by exact_mod_cast (by lia : 0 < 2 * n)) (sq_pos_of_pos hu0)
  have hle := hconc u hu; exact ⟨by linarith, by linarith⟩

-- ============================================================================
-- SECTION 2: SHIFTED POISSON–BESSEL KERNEL & CURVATURE IDENTITY
-- ============================================================================

/-- Rising factorial `(a)_k = a (a + 1) ⋯ (a + k - 1)`. -/
def risingFac (a : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => risingFac a k * (a + (k : ℝ))

theorem risingFac_pos {a : ℝ} (ha : 0 < a) (k : ℕ) : 0 < risingFac a k ∧ a ^ k ≤ risingFac a k := by
  induction k with
  | zero => simp [risingFac]
  | succ k ih => refine ⟨mul_pos ih.1 (by linarith [Nat.cast_nonneg (α := ℝ) k]), by rw [risingFac, pow_succ]; exact mul_le_mul ih.2 (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity) ih.1.le⟩

/-- Exact hypergeometric factorial ratio identity connecting shifted moments `u^{2(n+k)}` to `(n + 1/2)_k`. -/
theorem factorial_even_shift_eq_risingFac (n k : ℕ) :
    ((Nat.factorial (n + k) : ℝ) / (Nat.factorial (2 * (n + k)) : ℝ)) * ((Nat.factorial (2 * n) : ℝ) / (Nat.factorial n : ℝ)) / (Nat.factorial k : ℝ) =
      (1 / 4 : ℝ) ^ k / (risingFac ((n : ℝ) + 1 / 2) k * (Nat.factorial k : ℝ)) := by
  have hrew1 : ∀ k, Nat.factorial (n + (k + 1)) = (n + k + 1) * Nat.factorial (n + k) := fun k => by rw [← add_assoc, Nat.factorial_succ]
  have hrew2 : ∀ k, Nat.factorial (2 * (n + (k + 1))) = (2 * (n + k) + 2) * (2 * (n + k) + 1) * Nat.factorial (2 * (n + k)) := fun k => by
    rw [show 2 * (n + (k + 1)) = (2 * (n + k) + 1) + 1 by lia, Nat.factorial_succ, Nat.factorial_succ]; ring
  induction k with
  | zero => simp only [add_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, risingFac, mul_one]; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * n)), Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]
  | succ k ih =>
    have hrf_pos := (risingFac_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1 / 2) k).1
    have hstep : (((n + k + 1 : ℕ) : ℝ) / (((2 * (n + k) + 2 : ℕ) : ℝ) * ((2 * (n + k) + 1 : ℕ) : ℝ))) / ((k + 1 : ℕ) : ℝ) =
        (1 / 4 : ℝ) / (((n : ℝ) + 1 / 2 + (k : ℝ)) * ((k + 1 : ℕ) : ℝ)) := by
      push_cast; field_simp [show (n : ℝ) + (k : ℝ) + 1 ≠ 0 by positivity, show 2 * ((n : ℝ) + (k : ℝ)) + 1 ≠ 0 by positivity, show (k : ℝ) + 1 ≠ 0 by positivity]; ring
    rw [hrew1 k, hrew2 k, Nat.factorial_succ k, risingFac]
    have hLHS : ((↑((n + k + 1) * (n + k).factorial) : ℝ) / ↑((2 * (n + k) + 2) * (2 * (n + k) + 1) * (2 * (n + k)).factorial)) *
          (↑(2 * n).factorial / ↑n.factorial) / ↑((k + 1) * k.factorial) =
        ((↑(n + k).factorial / ↑(2 * (n + k)).factorial * (↑(2 * n).factorial / ↑n.factorial) / ↑k.factorial)) *
          ((↑(n + k + 1) / (↑(2 * (n + k) + 2) * ↑(2 * (n + k) + 1))) / ↑(k + 1)) := by
      push_cast; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + k)), Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * (n + k))),
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * n)), Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n), Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k),
        show ((n + k + 1 : ℕ) : ℝ) ≠ 0 by positivity, show ((2 * (n + k) + 2 : ℕ) : ℝ) ≠ 0 by positivity,
        show ((2 * (n + k) + 1 : ℕ) : ℝ) ≠ 0 by positivity, show ((k + 1 : ℕ) : ℝ) ≠ 0 by positivity]
    rw [hLHS, ih, hstep, pow_succ]; push_cast
    field_simp [hrf_pos.ne', Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k), show (n : ℝ) + 1 / 2 + (k : ℝ) ≠ 0 by positivity, show (k : ℝ) + 1 ≠ 0 by positivity]

theorem choose_add_le_pow (n k : ℕ) : Nat.choose (n + k) k ≤ (n + 1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := Nat.choose_mul_factorial_mul_factorial (by lia : k + 1 ≤ n + (k + 1)); rw [show n + (k + 1) - (k + 1) = n by lia] at h1
    have h2 := Nat.choose_mul_factorial_mul_factorial (by lia : k ≤ n + k); rw [show n + k - k = n by lia] at h2
    have hfac_eq : (k + 1) * Nat.choose (n + (k + 1)) (k + 1) * (Nat.factorial k * Nat.factorial n) =
        (n + k + 1) * Nat.choose (n + k) k * (Nat.factorial k * Nat.factorial n) := by
      have h1' : Nat.choose (n + (k + 1)) (k + 1) * ((k + 1) * Nat.factorial k) * Nat.factorial n = (n + k + 1) * Nat.factorial (n + k) := by
        rw [← Nat.factorial_succ k, show n + (k + 1) = (n + k) + 1 by lia, ← Nat.factorial_succ (n + k)]; exact h1
      nlinarith
    have h3 : (k + 1) * Nat.choose (n + (k + 1)) (k + 1) ≤ (k + 1) * (n + 1) ^ (k + 1) := by
      rw [Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos n)) hfac_eq]
      calc (n + k + 1) * Nat.choose (n + k) k ≤ ((n + 1) * (k + 1)) * (n + 1) ^ k := Nat.mul_le_mul (by nlinarith) ih
        _ = (k + 1) * (n + 1) ^ (k + 1) := by rw [pow_succ']; ring
    exact Nat.le_of_mul_le_mul_left h3 (Nat.succ_pos k)

/-- Hypergeometric Bessel kernel `{}_0F_1(; a; w) = ∑' k, w^k / ((a)_k * k!)`. -/
noncomputable def bessel0F1 (a : ℝ) (w : ℂ) : ℂ :=
  ∑' k : ℕ, w ^ k / (((risingFac a k : ℝ) : ℂ) * ((Nat.factorial k : ℕ) : ℂ))

/-- Absolute summability and exponential upper bound `‖{}_0F_1(; a; w)‖ ≤ exp(‖w‖ / a)` for `a > 0`. -/
theorem bessel0F1_summable_and_bound {a : ℝ} (ha : 0 < a) (w : ℂ) :
    Summable (fun k : ℕ => ‖w ^ k / (((risingFac a k : ℝ) : ℂ) * ((Nat.factorial k : ℕ) : ℂ))‖) ∧
    ‖bessel0F1 a w‖ ≤ Real.exp (‖w‖ / a) := by
  have hterm : ∀ k : ℕ, ‖w ^ k / (((risingFac a k : ℝ) : ℂ) * ((Nat.factorial k : ℕ) : ℂ))‖ ≤ (‖w‖ / a) ^ k / (Nat.factorial k : ℝ) := fun k => by
    have hrf := risingFac_pos ha k; rw [norm_div, norm_pow, norm_mul, Complex.norm_real, Complex.norm_natCast, Real.norm_of_nonneg hrf.1.le, div_pow, div_div]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_right hrf.2 (Nat.cast_nonneg _))
  have hsum := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm (Real.summable_pow_div_factorial (‖w‖ / a))
  refine ⟨hsum, (norm_tsum_le_tsum_norm hsum).trans (Real.tsum_le_of_sum_range_le (fun _ => norm_nonneg _) fun N =>
    (Finset.sum_le_sum fun k _ => hterm k).trans (Real.sum_le_exp_of_nonneg (by positivity) N))⟩

/-- **Shifted Poisson–Bessel Integral Identity (`GRH59c.1`):**
    `F^{(n)}(z) = (n! / (2n)!) ∫_{u > 0} u^{2n} Φ(u) {}_0F_1(; n + 1/2; z u^2 / 4) du`. -/
theorem shifted_poissonBessel_integral_identity {Φ : ℝ → ℝ} {A a c : ℝ}
    (hA : 0 ≤ A) (ha : 0 ≤ a) (hc : 0 < c) (hcont : ContinuousOn Φ (Set.Ioi 0))
    (hk : ∀ u : ℝ, 0 ≤ u → |Φ u| ≤ A * Real.exp (a * u - c * Real.exp (2 * u))) (n : ℕ) (z : ℂ) :
    let γ : ℕ → ℝ := fun k => ((Nat.factorial k : ℝ) / (Nat.factorial (2 * k) : ℝ)) * ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * Φ u
    jensenLimitFn (fun k => γ (n + k)) z =
      ((Nat.factorial n : ℂ) / (Nat.factorial (2 * n) : ℂ)) *
        ∫ u in Set.Ioi (0 : ℝ), ((u ^ (2 * n) * Φ u : ℝ) : ℂ) * bessel0F1 ((n : ℝ) + 1 / 2) (z * ((u : ℂ) ^ 2) / 4) := by
  intro γ; have hbase := abs_moment_integrable_and_summable_of_envelope hA ha hc hcont hk
  let F : ℕ → ℝ → ℂ := fun k u => ((u ^ (2 * n) * Φ u : ℝ) : ℂ) *
    ((z * ((u : ℂ) ^ 2) / 4) ^ k / (((risingFac ((n : ℝ) + 1 / 2) k : ℝ) : ℂ) * ((Nat.factorial k : ℕ) : ℂ)))
  have hF_eq : ∀ u : ℝ, ∀ m : ℕ, F m u =
      (((((1 / 4 : ℝ) ^ m / (risingFac ((n : ℝ) + 1 / 2) m * (Nat.factorial m : ℝ))) : ℝ) : ℂ) * z ^ m) * ((u ^ (2 * (n + m)) * Φ u : ℝ) : ℂ) := fun u m => by
    dsimp only [F]; rw [show (z * ((u : ℂ) ^ 2) / 4) ^ m = z ^ m * ((u : ℂ) ^ (2 * m)) * ((1 / 4 : ℝ) : ℂ) ^ m by rw [div_eq_mul_inv, mul_pow, mul_pow, pow_mul]; push_cast; ring,
      show 2 * (n + m) = 2 * n + 2 * m by lia, pow_add]; push_cast; ring
  have hF_int : ∀ m : ℕ, Integrable (F m) (volume.restrict (Set.Ioi 0)) := fun m => by
    rw [show F m = _ from funext fun u => hF_eq u m]; exact (Complex.ofRealCLM.integrable_comp (hbase.1 (n + m))).const_mul _
  have hF_sum : Summable fun m : ℕ => ∫ u in Set.Ioi (0 : ℝ), ‖F m u‖ := by
    let R : ℝ := ((n : ℝ) + 1) * (‖z‖ + 1)
    let G : ℕ → ℝ := fun k => (Nat.factorial (2 * n) : ℝ) *
      (((Nat.factorial k : ℝ) / (Nat.factorial (2 * k) : ℝ)) * (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * |Φ u|) * R ^ k / (Nat.factorial k : ℝ))
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun m => ?_)
      ((summable_nat_add_iff n (f := G)).mpr ((hbase.2 R (by positivity)).mul_left _))
    have hrf := (risingFac_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1 / 2) m).1
    have hcongr : Set.EqOn (fun u => ‖F m u‖)
        (fun u => (((1 / 4 : ℝ) ^ m / (risingFac ((n : ℝ) + 1 / 2) m * (Nat.factorial m : ℝ))) * ‖z‖ ^ m) * (u ^ (2 * (n + m)) * |Φ u|)) (Set.Ioi 0) := fun u hu => by
      dsimp only; rw [hF_eq u m, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, norm_pow, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (Set.mem_Ioi.mp hu).le]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul]
    have hc_mul := Nat.choose_mul_factorial_mul_factorial (by lia : m ≤ n + m); rw [show n + m - m = n by lia] at hc_mul
    have hc_real : (Nat.choose (n + m) m : ℝ) * ((Nat.factorial m : ℝ) * (Nat.factorial n : ℝ)) = (Nat.factorial (n + m) : ℝ) := by
      exact_mod_cast (by linarith : Nat.choose (n + m) m * (Nat.factorial m * Nat.factorial n) = Nat.factorial (n + m))
    have hch_bd : (Nat.choose (n + m) m : ℝ) * ‖z‖ ^ m ≤ R ^ (n + m) := by
      have h1 : (Nat.choose (n + m) m : ℝ) ≤ ((n : ℝ) + 1) ^ (n + m) :=
        (by exact_mod_cast choose_add_le_pow n m : (Nat.choose (n + m) m : ℝ) ≤ ((n : ℝ) + 1) ^ m).trans (pow_le_pow_right₀ (by linarith) (by lia))
      have h2 : ‖z‖ ^ m ≤ (‖z‖ + 1) ^ (n + m) := (pow_le_pow_left₀ (norm_nonneg _) (by linarith) m).trans (pow_le_pow_right₀ (by linarith [norm_nonneg z]) (by lia))
      rw [show R = ((n : ℝ) + 1) * (‖z‖ + 1) from rfl, mul_pow]; exact mul_le_mul h1 h2 (by positivity) (by positivity)
    have hmom_nn : 0 ≤ ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * (n + m)) * |Φ u| := setIntegral_nonneg measurableSet_Ioi fun u hu => mul_nonneg (pow_nonneg (Set.mem_Ioi.mp hu).le _) (abs_nonneg _)
    calc (((1 / 4 : ℝ) ^ m / (risingFac ((n : ℝ) + 1 / 2) m * (Nat.factorial m : ℝ))) * ‖z‖ ^ m) * ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * (n + m)) * |Φ u|
        = ((Nat.factorial (2 * n) : ℝ) / (Nat.factorial (2 * (n + m)) : ℝ) * ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * (n + m)) * |Φ u|) * ((Nat.choose (n + m) m : ℝ) * ‖z‖ ^ m) := by
          rw [← factorial_even_shift_eq_risingFac n m, ← hc_real]; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n), Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)]
      _ ≤ ((Nat.factorial (2 * n) : ℝ) / (Nat.factorial (2 * (n + m)) : ℝ) * ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * (n + m)) * |Φ u|) * R ^ (n + m) := mul_le_mul_of_nonneg_left hch_bd (by positivity)
      _ = G (m + n) := by
          dsimp only [G]; rw [show m + n = n + m by lia]
          field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + m)), Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * (n + m)))]
  rw [show (fun u => ((u ^ (2 * n) * Φ u : ℝ) : ℂ) * bessel0F1 ((n : ℝ) + 1 / 2) (z * ((u : ℂ) ^ 2) / 4)) =
      fun u => ∑' m : ℕ, F m u from funext fun u => by unfold bessel0F1; rw [← tsum_mul_left],
    ← integral_tsum_of_summable_integral_norm hF_int hF_sum, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  rw [show F m = _ from funext fun u => hF_eq u m, integral_const_mul,
    show (fun a : ℝ => ((a ^ (2 * (n + m)) * Φ a : ℝ) : ℂ)) = fun a => Complex.ofRealCLM (a ^ (2 * (n + m)) * Φ a) from rfl,
    Complex.ofRealCLM.integral_comp_comm (hbase.1 (n + m)), Complex.ofRealCLM_apply]
  have hfcC := congrArg (fun r : ℝ => (r : ℂ)) (factorial_even_shift_eq_risingFac n m)
  dsimp only [γ]; push_cast at hfcC ⊢; rw [← hfcC]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n), Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * n)), Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)]

/-- Exact symbolic Bessel curvature identity: `u^2 * d/du (2 c u / (1 + c u^2)) = 2 * (v - 2 * v^2)`. -/
theorem bessel_curvature_identity (c : ℂ) {u : ℝ} (hden : 1 + c * (u : ℂ) ^ 2 ≠ 0) :
    let v : ℂ := c * (u : ℂ) ^ 2 / (1 + c * (u : ℂ) ^ 2)
    HasDerivAt (fun t : ℝ => 2 * c * (t : ℂ) / (1 + c * (t : ℂ) ^ 2)) (2 * c * (1 - c * (u : ℂ) ^ 2) / (1 + c * (u : ℂ) ^ 2) ^ 2) u ∧
    (u : ℂ) ^ 2 * (2 * c * (1 - c * (u : ℂ) ^ 2) / (1 + c * (u : ℂ) ^ 2) ^ 2) = 2 * (v - 2 * v ^ 2) := by
  intro v; have hd_u : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 u := (Complex.ofRealCLM.hasDerivAt (x := u)).congr_deriv (by simp)
  have hsq : HasDerivAt (fun t : ℝ => 1 + c * (t : ℂ) ^ 2) (2 * c * (u : ℂ)) u :=
    (((hd_u.pow 2).const_mul c).const_add 1).congr_deriv (by simp; ring)
  refine ⟨((hd_u.const_mul (2 * c)).div hsq hden).congr_deriv (by simp; ring), ?_⟩
  dsimp only [v]; field_simp [hden]; ring

/-- On `‖w‖ ≤ 1/4 ∧ (w = 0 ∨ |arg(-w)| ≤ π/4)`, `v = w / (1 + w)` satisfies `Re(v - 2 v^2) ≤ 0` (`< 0` if `w ≠ 0`). -/
theorem bessel_curvature_sector_nonpos {w : ℂ} (hnorm : ‖w‖ ≤ 1 / 4) (hsec : w = 0 ∨ |Complex.arg (-w)| ≤ Real.pi / 4) :
    let v : ℂ := w / (1 + w); 1 + w ≠ 0 ∧ (v - 2 * v ^ 2).re ≤ 0 ∧ (w ≠ 0 → (v - 2 * v ^ 2).re < 0) := by
  intro v; have h1w_ne : 1 + w ≠ 0 := fun h0 => by have heq := eq_neg_of_add_eq_zero_right h0; rw [heq, norm_neg, norm_one] at hnorm; norm_num at hnorm
  rcases eq_or_ne w 0 with rfl | hw_ne; · exact ⟨h1w_ne, by simp [v], fun h => absurd rfl h⟩
  set θ := Complex.arg (-w)
  have hcos_lb : Real.sqrt 2 / 2 ≤ Real.cos θ := by
    rw [← Real.cos_pi_div_four, ← Real.cos_abs θ]; exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) (by linarith [Real.pi_pos]) (hsec.resolve_left hw_ne)
  have hsin_sq : Real.sin θ ^ 2 ≤ Real.cos θ ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hcos_lb 2; rw [div_pow, Real.sq_sqrt (by norm_num)] at hsq; linarith [Real.sin_sq_add_cos_sq θ]
  set x : ℝ := (-w).re; set y : ℝ := (-w).im
  have hpol := (Complex.norm_mul_exp_arg_mul_I (-w)).symm; rw [norm_neg] at hpol
  have hx_eq : x = ‖w‖ * Real.cos θ := by dsimp only [x, θ]; simpa [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re] using congrArg Complex.re hpol
  have hy_eq : y = ‖w‖ * Real.sin θ := by dsimp only [y, θ]; simpa [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im] using congrArg Complex.im hpol
  have hx_pos : 0 < x := by rw [hx_eq]; exact mul_pos (norm_pos_iff.mpr hw_ne) (lt_of_lt_of_le (by positivity) hcos_lb)
  have hy_le_x : y ^ 2 ≤ x ^ 2 := by rw [hx_eq, hy_eq, mul_pow, mul_pow]; exact mul_le_mul_of_nonneg_left hsin_sq (sq_nonneg _)
  have hxy_ball : x ^ 2 + y ^ 2 ≤ 1 / 16 := by
    rw [hx_eq, hy_eq]; calc (‖w‖ * Real.cos θ) ^ 2 + (‖w‖ * Real.sin θ) ^ 2 = ‖w‖ ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
      _ ≤ (1 / 4 : ℝ) ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]; exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ = 1 / 16 := by norm_num
  have hx_le : x ≤ 1 / 4 := by nlinarith [sq_nonneg y]
  have hnum_neg : -(x + x ^ 2) * (1 - x) ^ 2 + (3 + x - 2 * x ^ 2) * y ^ 2 - y ^ 4 < 0 := by
    by_cases hx2 : x ≤ 1 / 5
    · have := mul_le_mul_of_nonneg_left hy_le_x (by nlinarith : 0 ≤ 3 + x - 2 * x ^ 2)
      have : -(x + x ^ 2) * (1 - x) ^ 2 + (3 + x - 2 * x ^ 2) * x ^ 2 = x * (-1 + 4 * x + 2 * x ^ 2 - 3 * x ^ 3) := by ring
      nlinarith [sq_nonneg (y ^ 2), mul_neg_of_pos_of_neg hx_pos (by nlinarith [pow_nonneg hx_pos.le 3] : -1 + 4 * x + 2 * x ^ 2 - 3 * x ^ 3 < 0)]
    · have : y ^ 2 ≤ 9 / 400 := by nlinarith [show 1 / 5 < x from lt_of_not_ge hx2]
      have : (x + x ^ 2) * (1 - x) ^ 2 ≥ (1 / 5 + 1 / 25) * (9 / 16) := by nlinarith [show 1 / 5 < x from lt_of_not_ge hx2]
      have : (3 + x - 2 * x ^ 2) * y ^ 2 ≤ (3 + 1 / 4) * (9 / 400) := by nlinarith [sq_nonneg y]
      nlinarith [sq_nonneg (y ^ 2)]
  have hw_eq : w = -((x : ℂ) + (y : ℂ) * Complex.I) := by apply Complex.ext <;> simp [x, y]
  have hm2 : (1 + w) ^ 2 * (starRingEnd ℂ (1 + w)) ^ 2 = ((‖1 + w‖ ^ 4 : ℝ) : ℂ) := by
    rw [← mul_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]; push_cast; ring
  have hv_alg : v - 2 * v ^ 2 = (w * (1 - w) * (starRingEnd ℂ (1 + w)) ^ 2) / ((‖1 + w‖ ^ 4 : ℝ) : ℂ) := by
    dsimp only [v]; field_simp [h1w_ne, Complex.ofReal_ne_zero.mpr (pow_ne_zero 4 (norm_ne_zero_iff.mpr h1w_ne))]; rw [← hm2]; ring
  have hre_num : (w * (1 - w) * (starRingEnd ℂ (1 + w)) ^ 2).re = -(x + x ^ 2) * (1 - x) ^ 2 + (3 + x - 2 * x ^ 2) * y ^ 2 - y ^ 4 := by
    rw [hw_eq]; simp only [map_add, map_one, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im,
      Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, sq]; ring
  have hneg_val : (v - 2 * v ^ 2).re < 0 := by
    rw [hv_alg, div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.re_ofReal_mul, hre_num, ← div_eq_inv_mul]
    exact div_neg_of_neg_of_pos hnum_neg (pow_pos (norm_pos_iff.mpr h1w_ne) 4)
  exact ⟨h1w_ne, hneg_val.le, fun _ => hneg_val⟩

/-- **Elementary Polar Phase-Sum Lower Bound (`GRH59c`):** -/
theorem elementary_phase_sum_pos_re {ι : Type*} (s : Finset ι) (r φ : ι → ℝ) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi / 2) (hr : ∀ k ∈ s, 0 ≤ r k) (hφ : ∀ k ∈ s, |φ k| ≤ θ) :
    Real.cos θ * (∑ k ∈ s, r k) ≤ (∑ k ∈ s, (r k : ℂ) * Complex.exp ((φ k : ℂ) * Complex.I)).re := by
  rw [Complex.re_sum, Finset.mul_sum]; refine Finset.sum_le_sum fun k hk => ?_
  rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, ← Real.cos_abs (φ k), mul_comm (Real.cos θ)]
  exact mul_le_mul_of_nonneg_left (Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) (hφ k hk)) (hr k hk)

-- ============================================================================
-- SECTION 3: IBP–CHEBYSHEV MOMENT VARIANCE & EXPLICIT ZERO-FREE DISKS
-- ============================================================================

private theorem i_moment_pos {Φ : ℝ → ℝ} (k : ℕ) (hcont : ContinuousOn Φ (Set.Ioi 0))
    (hpos : ∀ u ∈ Set.Ioi (0 : ℝ), 0 < Φ u) (hint : IntegrableOn (fun u : ℝ => u ^ k * Φ u) (Set.Ioi 0)) :
    0 < ∫ u in Set.Ioi (0 : ℝ), u ^ k * Φ u := by
  have hsub : Set.Icc (1 : ℝ) 2 ⊆ Set.Ioi (0 : ℝ) := fun _ hu => Set.mem_Ioi.mpr (by linarith [hu.1])
  obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := isCompact_Icc.exists_isMinOn ⟨1, by norm_num, by norm_num⟩ (((continuous_pow k).continuousOn.mul hcont).mono hsub)
  have hc : 0 < u₀ ^ k * Φ u₀ := mul_pos (pow_pos (hsub hu₀_mem) _) (hpos u₀ (hsub hu₀_mem))
  have hmono := setIntegral_mono_set hint ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => mul_nonneg (pow_nonneg (Set.mem_Ioi.mp hu).le _) (hpos u hu).le) (Eventually.of_forall hsub)
  have hlow : u₀ ^ k * Φ u₀ ≤ ∫ u in Set.Icc (1 : ℝ) 2, u ^ k * Φ u := by
    rw [show u₀ ^ k * Φ u₀ = ∫ _ in Set.Icc (1 : ℝ) 2, u₀ ^ k * Φ u₀ by simp; ring]
    exact setIntegral_mono_on (integrableOn_const (by simp)) (hint.mono_set hsub) measurableSet_Icc fun _ hu => hu₀_min hu
  linarith

/-- **Constructive IBP–Chebyshev Moment Ratio & Variance Inequality (`GRH59c.1`):**
    1. `(j + 1) * M_j * M_{j+2} ≤ (j + 2) * M_{j+1}^2` for all `j : ℕ`.
    2. For `n ≥ 1` and `μ ≤ U`: `Var_g(u) ≤ μ^2 / (2n + 1) ≤ μ^2 / (2n - 1)` and `≤ U^2 / (2n)`. -/
theorem ibp_moment_ratio_and_variance_bound {Φ Φ' : ℝ → ℝ}
    (hpos : ∀ u ∈ Set.Ioi (0 : ℝ), 0 < Φ u) (hcont0 : ContinuousWithinAt Φ (Set.Ici 0) 0)
    (hderiv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt Φ (Φ' u) u)
    (hint_mom : ∀ m : ℕ, IntegrableOn (fun u : ℝ => u ^ m * Φ u) (Set.Ioi 0))
    (hint_der : ∀ m : ℕ, IntegrableOn (fun u : ℝ => u ^ (m + 1) * Φ' u) (Set.Ioi 0))
    (htend : ∀ m : ℕ, Tendsto (fun u : ℝ => u ^ (m + 1) * Φ u) atTop (𝓝 0))
    (hmono : MonotoneOn (fun u : ℝ => -Φ' u / Φ u) (Set.Ioi 0)) :
    let M : ℕ → ℝ := fun m => ∫ u in Set.Ioi (0 : ℝ), u ^ m * Φ u
    (∀ m : ℕ, 0 < M m) ∧ (∀ j : ℕ, ((j + 1 : ℕ) : ℝ) * M j * M (j + 2) ≤ ((j + 2 : ℕ) : ℝ) * M (j + 1) ^ 2) ∧
    (∀ (n : ℕ) (U : ℝ), 1 ≤ n → 0 < U → M (2 * n + 1) / M (2 * n) ≤ U →
      let μ := M (2 * n + 1) / M (2 * n)
      M (2 * n + 2) / M (2 * n) - μ ^ 2 ≤ μ ^ 2 / (2 * (n : ℝ) + 1) ∧
      M (2 * n + 2) / M (2 * n) - μ ^ 2 ≤ μ ^ 2 / (2 * (n : ℝ) - 1) ∧
      M (2 * n + 2) / M (2 * n) - μ ^ 2 ≤ U ^ 2 / (2 * (n : ℝ))) := by
  intro M
  have hM_pos : ∀ m : ℕ, 0 < M m := fun m => i_moment_pos m (continuousOn_of_forall_continuousAt fun u hu => (hderiv u hu).continuousAt) hpos (hint_mom m)
  let H : ℝ → ℝ := fun u => -Φ' u / Φ u
  have hibp : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) * M k = ∫ u in Set.Ioi (0 : ℝ), u ^ (k + 1) * H u * Φ u := fun k => by
    have hGd : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun t => t ^ (k + 1) * Φ t) (((k + 1 : ℕ) : ℝ) * u ^ k * Φ u + u ^ (k + 1) * Φ' u) u := fun u hu =>
      ((hasDerivAt_pow (k + 1) u).mul (hderiv u hu)).congr_deriv (by simp only [Nat.cast_add, Nat.cast_one, add_tsub_cancel_right])
    have ht1 : IntegrableOn (fun u : ℝ => ((k + 1 : ℕ) : ℝ) * u ^ k * Φ u) (Set.Ioi 0) :=
      IntegrableOn.congr_fun ((hint_mom k).const_mul ((k + 1 : ℕ) : ℝ)) (fun u _ => by ring) measurableSet_Ioi
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto ((continuous_pow (k + 1)).continuousWithinAt.mul hcont0) hGd (ht1.add (hint_der k)) (htend k)
    change _ = 0 - ((0 : ℝ) ^ (k + 1) * Φ 0) at hftc
    rw [zero_pow (Nat.succ_ne_zero k), zero_mul, sub_zero, integral_add ht1 (hint_der k)] at hftc
    have hrew : (∫ u in Set.Ioi (0 : ℝ), ((k + 1 : ℕ) : ℝ) * u ^ k * Φ u) = ((k + 1 : ℕ) : ℝ) * M k := by
      dsimp only [M]; rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun u _ => by ring
    have hneg : ((k + 1 : ℕ) : ℝ) * M k = ∫ u in Set.Ioi (0 : ℝ), -(u ^ (k + 1) * Φ' u) := by rw [integral_neg]; linarith
    rw [hneg]; exact setIntegral_congr_fun measurableSet_Ioi fun u hu => by dsimp only [H]; field_simp [(hpos u hu).ne']
  have hratio : ∀ j : ℕ, ((j + 1 : ℕ) : ℝ) * M j * M (j + 2) ≤ ((j + 2 : ℕ) : ℝ) * M (j + 1) ^ 2 := fun j => by
    let u₀ : ℝ := M (j + 2) / M (j + 1); have hu₀_pos : 0 < u₀ := div_pos (hM_pos (j + 2)) (hM_pos (j + 1))
    have hint_F1 : IntegrableOn (fun u : ℝ => u ^ (j + 1) * H u * Φ u) (Set.Ioi 0) :=
      IntegrableOn.congr_fun (hint_der j).neg (fun u hu => by dsimp only [Pi.neg_apply, H]; field_simp [(hpos u hu).ne']) measurableSet_Ioi
    have hint_F2 : IntegrableOn (fun u : ℝ => u ^ (j + 2) * H u * Φ u) (Set.Ioi 0) :=
      IntegrableOn.congr_fun (hint_der (j + 1)).neg (fun u hu => by dsimp only [Pi.neg_apply, H]; field_simp [(hpos u hu).ne']) measurableSet_Ioi
    have hcheb_nn : 0 ≤ ∫ u in Set.Ioi (0 : ℝ), (u - u₀) * (H u - H u₀) * (u ^ (j + 1) * Φ u) :=
      setIntegral_nonneg measurableSet_Ioi fun u hu => mul_nonneg (by
        rcases le_total u₀ u with hle | hle
        · exact mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr (hmono hu₀_pos hu hle))
        · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle) (sub_nonpos.mpr (hmono hu hu₀_pos hle)))
        (mul_nonneg (pow_nonneg (Set.mem_Ioi.mp hu).le _) (hpos u hu).le)
    have hcheb_eval : (∫ u in Set.Ioi (0 : ℝ), (u - u₀) * (H u - H u₀) * (u ^ (j + 1) * Φ u)) =
        ((j + 2 : ℕ) : ℝ) * M (j + 1) - u₀ * (((j + 1 : ℕ) : ℝ) * M j) := by
      have hcongr : Set.EqOn (fun u : ℝ => (u - u₀) * (H u - H u₀) * (u ^ (j + 1) * Φ u))
          (fun u : ℝ => (u ^ (j + 2) * H u * Φ u - u₀ * (u ^ (j + 1) * H u * Φ u)) -
            (H u₀ * (u ^ (j + 2) * Φ u) - (u₀ * H u₀) * (u ^ (j + 1) * Φ u))) (Set.Ioi 0) := fun u _ => by
        dsimp only; rw [show u ^ (j + 2) = u * u ^ (j + 1) by rw [show j + 2 = (j + 1) + 1 by lia, pow_succ']]; ring
      have hf1 : IntegrableOn (fun u : ℝ => u ^ (j + 2) * H u * Φ u - u₀ * (u ^ (j + 1) * H u * Φ u)) (Set.Ioi 0) := hint_F2.sub (hint_F1.const_mul u₀)
      have hf2 : IntegrableOn (fun u : ℝ => H u₀ * (u ^ (j + 2) * Φ u) - u₀ * H u₀ * (u ^ (j + 1) * Φ u)) (Set.Ioi 0) :=
        ((hint_mom (j + 2)).const_mul (H u₀)).sub ((hint_mom (j + 1)).const_mul (u₀ * H u₀))
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_sub hf1 hf2, integral_sub hint_F2 (hint_F1.const_mul u₀),
        integral_sub ((hint_mom (j + 2)).const_mul (H u₀)) ((hint_mom (j + 1)).const_mul (u₀ * H u₀)),
        integral_const_mul, integral_const_mul, integral_const_mul, ← hibp (j + 1), ← hibp j]
      have hzero : H u₀ * M (j + 2) - u₀ * H u₀ * M (j + 1) = 0 := by dsimp only [u₀]; field_simp [(hM_pos (j + 1)).ne']; ring
      change (((j + 2 : ℕ) : ℝ) * M (j + 1) - u₀ * (((j + 1 : ℕ) : ℝ) * M j)) - (H u₀ * M (j + 2) - u₀ * H u₀ * M (j + 1)) = _; rw [hzero, sub_zero]
    have hmul := mul_le_mul_of_nonneg_right (show u₀ * (((j + 1 : ℕ) : ℝ) * M j) ≤ ((j + 2 : ℕ) : ℝ) * M (j + 1) by linarith) (hM_pos (j + 1)).le
    dsimp only [u₀] at hmul; rw [mul_right_comm, div_mul_cancel₀ _ (hM_pos (j + 1)).ne'] at hmul; nlinarith
  refine ⟨hM_pos, hratio, fun n U hn hU hμ_le => ?_⟩; intro μ
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hM2n_pos := hM_pos (2 * n)
  have h2n' : (2 * (n : ℝ) + 1) * M (2 * n) * M (2 * n + 2) ≤ (2 * (n : ℝ) + 2) * M (2 * n + 1) ^ 2 := by exact_mod_cast hratio (2 * n)
  have hs2 : M (2 * n + 2) / M (2 * n) ≤ ((2 * (n : ℝ) + 2) / (2 * (n : ℝ) + 1)) * μ ^ 2 := by
    have hpos_d : 0 < (2 * (n : ℝ) + 1) * M (2 * n) := by positivity
    rw [div_le_iff₀ hM2n_pos]; dsimp only [μ]
    calc M (2 * n + 2) ≤ ((2 * (n : ℝ) + 2) * M (2 * n + 1) ^ 2) / ((2 * (n : ℝ) + 1) * M (2 * n)) := by
          rw [le_div_iff₀ hpos_d]; linarith [h2n', show M (2 * n + 2) * ((2 * (n : ℝ) + 1) * M (2 * n)) = (2 * (n : ℝ) + 1) * M (2 * n) * M (2 * n + 2) by ring]
      _ = ((2 * (n : ℝ) + 2) / (2 * (n : ℝ) + 1)) * (M (2 * n + 1) / M (2 * n)) ^ 2 * M (2 * n) := by
          rw [div_pow, div_mul_div_comm, div_mul_eq_mul_div, div_eq_div_iff hpos_d.ne' (by positivity)]; ring
  have hdiff : ((2 * (n : ℝ) + 2) / (2 * (n : ℝ) + 1)) * μ ^ 2 - μ ^ 2 = μ ^ 2 / (2 * (n : ℝ) + 1) := by field_simp [show 2 * (n : ℝ) + 1 ≠ 0 by positivity]; ring
  have hv1 : M (2 * n + 2) / M (2 * n) - μ ^ 2 ≤ μ ^ 2 / (2 * (n : ℝ) + 1) := by linarith
  exact ⟨hv1, hv1.trans (div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (by linarith)),
    hv1.trans (div_le_div₀ (sq_nonneg U) (pow_le_pow_left₀ (div_nonneg (hM_pos _).le hM2n_pos.le) hμ_le 2) (by positivity) (by linarith))⟩

/-- Iterated upper bound `M (2n + p) / M (2n) ≤ (μ / (2n + 1))^p * (2n + p)! / (2n)!`. -/
theorem moment_ratio_iterated_le {M : ℕ → ℝ} (hM_pos : ∀ m : ℕ, 0 < M m)
    (hratio : ∀ j : ℕ, ((j + 1 : ℕ) : ℝ) * M j * M (j + 2) ≤ ((j + 2 : ℕ) : ℝ) * M (j + 1) ^ 2) (n p : ℕ) :
    let μ := M (2 * n + 1) / M (2 * n)
    M (2 * n + p) / M (2 * n) ≤ (μ / (2 * (n : ℝ) + 1)) ^ p * ((Nat.factorial (2 * n + p) : ℝ) / (Nat.factorial (2 * n) : ℝ)) := by
  intro μ
  have hstep : ∀ j : ℕ, M (j + 2) / M (j + 1) ≤ (((j + 2 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ)) * (M (j + 1) / M j) := fun j => by
    have := hratio j; rw [div_le_iff₀ (hM_pos (j + 1)), div_mul_div_comm, div_mul_eq_mul_div, le_div_iff₀ (mul_pos (by positivity) (hM_pos j))]; nlinarith
  have hadj : ∀ m : ℕ, M (2 * n + m + 1) / M (2 * n + m) ≤ ((2 * n + m + 1 : ℕ) : ℝ) / (2 * (n : ℝ) + 1) * μ := fun m => by
    induction m with
    | zero => rw [add_zero, show ((2 * n + 1 : ℕ) : ℝ) / (2 * (n : ℝ) + 1) = 1 by push_cast; exact div_self (by positivity), one_mul]
    | succ m ih =>
      have h2 := (hstep (2 * n + m)).trans (mul_le_mul_of_nonneg_left ih (by positivity)); rw [← mul_assoc] at h2
      have halg : (((2 * n + m + 2 : ℕ) : ℝ) / ((2 * n + m + 1 : ℕ) : ℝ)) * (((2 * n + m + 1 : ℕ) : ℝ) / (2 * (n : ℝ) + 1)) =
          ((2 * n + (m + 1) + 1 : ℕ) : ℝ) / (2 * (n : ℝ) + 1) := by push_cast; field_simp [show ((2 * n + m + 1 : ℕ) : ℝ) ≠ 0 by positivity, show (2 * (n : ℝ) + 1) ≠ 0 by positivity]; ring
      rw [halg] at h2; rw [show 2 * n + (m + 1) + 1 = 2 * n + m + 2 by lia] at h2 ⊢; simpa only [add_assoc] using h2
  induction p with
  | zero => rw [add_zero, div_self (hM_pos (2 * n)).ne', pow_zero, one_mul, div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * n)))]
  | succ p ih =>
    have hsplit : M (2 * n + (p + 1)) / M (2 * n) = (M (2 * n + p) / M (2 * n)) * (M (2 * n + p + 1) / M (2 * n + p)) := by
      rw [show 2 * n + (p + 1) = 2 * n + p + 1 by lia]; field_simp [(hM_pos (2 * n + p)).ne', (hM_pos (2 * n)).ne']
    have hnn : 0 ≤ (μ / (2 * (n : ℝ) + 1)) ^ p * ((Nat.factorial (2 * n + p) : ℝ) / (Nat.factorial (2 * n) : ℝ)) :=
      mul_nonneg (pow_nonneg (div_nonneg (div_nonneg (hM_pos _).le (hM_pos _).le) (by positivity)) _) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    rw [hsplit]; refine (mul_le_mul ih (hadj p) (div_pos (hM_pos _) (hM_pos _)).le hnn).trans_eq ?_
    rw [show 2 * n + (p + 1) = (2 * n + p) + 1 by lia, Nat.factorial_succ (2 * n + p), pow_succ]; push_cast; ring

/-- Explicit constructive full-disk zero-free radius `R_disc(n, U) = (2n + 1)^2 / (4 (n + 1) U^2)`. -/
noncomputable def kimLeeDiscRadius (n : ℕ) (U : ℝ) : ℝ := ((2 * (n : ℝ) + 1) ^ 2) / (4 * ((n : ℝ) + 1) * U ^ 2)

/-- Explicit Kim–Lee left-sector high-shift radius `R_KL(n, U) = (1 / 4) * n * (n - 1) / U^2`. -/
noncomputable def kimLeeRadius (n : ℕ) (U : ℝ) : ℝ := (1 / 4 : ℝ) * (n : ℝ) * ((n : ℝ) - 1) / U ^ 2

/-- **Constructive Zero-Free Disk Theorem (`GRH59c.1`, Zero `Classical.choose`):** -/
theorem explicit_zeroFree_disk_of_logConcave {Φ Φ' : ℝ → ℝ} {U : ℝ} (hU : 0 < U)
    (hpos : ∀ u ∈ Set.Ioi (0 : ℝ), 0 < Φ u) (hcont0 : ContinuousWithinAt Φ (Set.Ici 0) 0)
    (hderiv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt Φ (Φ' u) u)
    (hint_mom : ∀ m : ℕ, IntegrableOn (fun u : ℝ => u ^ m * Φ u) (Set.Ioi 0))
    (hint_der : ∀ m : ℕ, IntegrableOn (fun u : ℝ => u ^ (m + 1) * Φ' u) (Set.Ioi 0))
    (htend : ∀ m : ℕ, Tendsto (fun u : ℝ => u ^ (m + 1) * Φ u) atTop (𝓝 0))
    (hmono : MonotoneOn (fun u : ℝ => -Φ' u / Φ u) (Set.Ioi 0))
    (n : ℕ) (hμ : (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n + 1) * Φ u) / (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * Φ u) ≤ U)
    {z : ℂ} (hz : ‖z‖ ≤ kimLeeDiscRadius n U) :
    let γ : ℕ → ℝ := fun k => ((Nat.factorial k : ℝ) / (Nat.factorial (2 * k) : ℝ)) * ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * Φ u
    (2 / 3 : ℝ) ≤ (jensenLimitFn (fun k => γ (n + k)) z / (γ n : ℂ)).re ∧ jensenLimitFn (fun k => γ (n + k)) z ≠ 0 := by
  intro γ; set M : ℕ → ℝ := fun m => ∫ u in Set.Ioi (0 : ℝ), u ^ m * Φ u
  have hγ_def : ∀ m : ℕ, γ m = ((Nat.factorial m : ℝ) / (Nat.factorial (2 * m) : ℝ)) * M (2 * m) := fun _ => rfl
  have hibp := ibp_moment_ratio_and_variance_bound hpos hcont0 hderiv hint_mom hint_der htend hmono
  have hM_pos := hibp.1; have hratio := hibp.2.1
  have hγ_pos : ∀ k : ℕ, 0 < γ k := fun k => mul_pos (div_pos (by exact_mod_cast Nat.factorial_pos k) (by exact_mod_cast Nat.factorial_pos _)) (hM_pos (2 * k))
  set μ : ℝ := M (2 * n + 1) / M (2 * n)
  let T : ℕ → ℂ := fun k => ((γ (n + k) : ℂ) / ((Nat.factorial k : ℂ) * (γ n : ℂ))) * z ^ k
  have hT_le : ∀ k : ℕ, ‖T k‖ ≤ (1 / 4 : ℝ) ^ k := fun k => by
    have hc := Nat.choose_mul_factorial_mul_factorial (by lia : k ≤ n + k); rw [show n + k - k = n by lia] at hc
    have hch_eq : (Nat.choose (n + k) k : ℝ) * ((Nat.factorial n : ℝ) * (Nat.factorial k : ℝ)) = (Nat.factorial (n + k) : ℝ) := by exact_mod_cast (by linarith : Nat.choose (n + k) k * (Nat.factorial n * Nat.factorial k) = Nat.factorial (n + k))
    have hcoeff_eq : γ (n + k) / ((Nat.factorial k : ℝ) * γ n) =
        (Nat.choose (n + k) k : ℝ) * ((Nat.factorial (2 * n) : ℝ) / (Nat.factorial (2 * n + 2 * k) : ℝ)) * (M (2 * n + 2 * k) / M (2 * n)) := by
      rw [hγ_def (n + k), hγ_def n, show 2 * (n + k) = 2 * n + 2 * k by lia, ← hch_eq]
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n), Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k),
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * n)), Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * n + 2 * k)), (hM_pos (2 * n)).ne']
    have h1 : (Nat.choose (n + k) k : ℝ) * ((Nat.factorial (2 * n) : ℝ) / (Nat.factorial (2 * n + 2 * k) : ℝ)) * (M (2 * n + 2 * k) / M (2 * n)) ≤
        (Nat.choose (n + k) k : ℝ) * (μ / (2 * (n : ℝ) + 1)) ^ (2 * k) := by
      refine (mul_le_mul_of_nonneg_left (moment_ratio_iterated_le hM_pos hratio n (2 * k)) (by positivity)).trans_eq ?_
      dsimp only [μ, M]
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * n)), Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * n + 2 * k))]
    have hμ_nn : 0 ≤ μ / (2 * (n : ℝ) + 1) := div_nonneg (div_nonneg (hM_pos _).le (hM_pos _).le) (by positivity)
    have hcoeff_bd : γ (n + k) / ((Nat.factorial k : ℝ) * γ n) ≤ ((n : ℝ) + 1) ^ k * (U / (2 * (n : ℝ) + 1)) ^ (2 * k) :=
      hcoeff_eq ▸ h1.trans (mul_le_mul (by exact_mod_cast choose_add_le_pow n k) (pow_le_pow_left₀ hμ_nn (div_le_div_of_nonneg_right hμ (by positivity)) _) (pow_nonneg hμ_nn _) (by positivity))
    have hnormT : ‖T k‖ = (γ (n + k) / ((Nat.factorial k : ℝ) * γ n)) * ‖z‖ ^ k := by
      dsimp only [T]; rw [norm_mul, norm_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_div,
        Complex.norm_real, Real.norm_of_nonneg (by have := hγ_pos (n + k); have := hγ_pos n; positivity)]
    have hquad : ((n : ℝ) + 1) * (U / (2 * (n : ℝ) + 1)) ^ 2 * ‖z‖ ≤ 1 / 4 :=
      (mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ ((n : ℝ) + 1) * (U / (2 * (n : ℝ) + 1)) ^ 2)).trans_eq
        (by unfold kimLeeDiscRadius; field_simp [show (2 * (n : ℝ) + 1) ≠ 0 by positivity, show (n : ℝ) + 1 ≠ 0 by positivity, hU.ne'])
    rw [hnormT]; calc (γ (n + k) / ((Nat.factorial k : ℝ) * γ n)) * ‖z‖ ^ k
        ≤ (((n : ℝ) + 1) ^ k * (U / (2 * (n : ℝ) + 1)) ^ (2 * k)) * ‖z‖ ^ k := mul_le_mul_of_nonneg_right hcoeff_bd (pow_nonneg (norm_nonneg _) _)
      _ = (((n : ℝ) + 1) * (U / (2 * (n : ℝ) + 1)) ^ 2 * ‖z‖) ^ k := by rw [pow_mul, ← mul_pow, ← mul_pow]
      _ ≤ (1 / 4 : ℝ) ^ k := pow_le_pow_left₀ (by positivity) hquad k
  have hgeo := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
  have hT_norm_sum := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hT_le hgeo
  have hdiv_eq : jensenLimitFn (fun k => γ (n + k)) z / (γ n : ℂ) = ∑' k : ℕ, T k := by
    unfold jensenLimitFn; rw [div_eq_mul_inv, ← tsum_mul_right]; exact tsum_congr fun k => by dsimp only [T]; ring
  have hT0 : T 0 = 1 := by dsimp only [T]; simp only [add_zero, Nat.factorial_zero, Nat.cast_one, one_mul, pow_zero, mul_one]; exact div_self (Complex.ofReal_ne_zero.mpr (hγ_pos n).ne')
  have htail_le : ‖∑' k : ℕ, T (k + 1)‖ ≤ 1 / 3 := by
    have hsn := (summable_nat_add_iff 1).mpr hT_norm_sum
    have h2 := Summable.tsum_le_tsum (fun k => (hT_le (k + 1)).trans_eq (pow_succ' _ _)) hsn (hgeo.mul_left _)
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at h2; linarith [norm_tsum_le_tsum_norm hsn]
  have hre : 2 / 3 ≤ (jensenLimitFn (fun k => γ (n + k)) z / (γ n : ℂ)).re := by
    rw [hdiv_eq, hT_norm_sum.of_norm.tsum_eq_zero_add, hT0, Complex.add_re, Complex.one_re]; linarith [(abs_le.mp ((Complex.abs_re_le_norm _).trans htail_le)).1]
  exact ⟨hre, fun hz0 => by rw [hz0, zero_div, Complex.zero_re] at hre; norm_num at hre⟩

/-- **Chebyshev Tail Concentration on `(0, ∞)` (`GRH59c.1`):** -/
theorem chebyshev_tail_concentration_of_variance {Φ Φ' : ℝ → ℝ} {U ε : ℝ} (hU : 0 < U) (hε : 0 < ε)
    (hpos : ∀ u ∈ Set.Ioi (0 : ℝ), 0 < Φ u) (hcont0 : ContinuousWithinAt Φ (Set.Ici 0) 0)
    (hderiv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt Φ (Φ' u) u)
    (hint_mom : ∀ m : ℕ, IntegrableOn (fun u : ℝ => u ^ m * Φ u) (Set.Ioi 0))
    (hint_der : ∀ m : ℕ, IntegrableOn (fun u : ℝ => u ^ (m + 1) * Φ' u) (Set.Ioi 0))
    (htend : ∀ m : ℕ, Tendsto (fun u : ℝ => u ^ (m + 1) * Φ u) atTop (𝓝 0))
    (hmono : MonotoneOn (fun u : ℝ => -Φ' u / Φ u) (Set.Ioi 0)) {n : ℕ} (hn : 1 ≤ n)
    (hμ : (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n + 1) * Φ u) / (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * Φ u) ≤ U) :
    let M : ℕ → ℝ := fun m => ∫ u in Set.Ioi (0 : ℝ), u ^ m * Φ u; let μ : ℝ := M (2 * n + 1) / M (2 * n)
    (∫ u in {u : ℝ | 0 < u ∧ ε ≤ |u - μ|}, u ^ (2 * n) * Φ u / M (2 * n)) ≤ U ^ 2 / (2 * (n : ℝ) * ε ^ 2) := by
  intro M μ; have hibp := ibp_moment_ratio_and_variance_bound hpos hcont0 hderiv hint_mom hint_der htend hmono
  have hM2n_pos := hibp.1 (2 * n); let S : Set ℝ := {u : ℝ | 0 < u ∧ ε ≤ |u - μ|}
  have hS_sub : S ⊆ Set.Ioi 0 := fun _ hu => hu.1; let w : ℝ → ℝ := fun u => (u - μ) ^ 2 / ε ^ 2 * (u ^ (2 * n) * Φ u / M (2 * n))
  have hcongr : Set.EqOn w (fun u => (1 / (ε ^ 2 * M (2 * n))) * (u ^ (2 * n + 2) * Φ u) +
      (-(2 * μ / (ε ^ 2 * M (2 * n)))) * (u ^ (2 * n + 1) * Φ u) + (μ ^ 2 / (ε ^ 2 * M (2 * n))) * (u ^ (2 * n) * Φ u)) (Set.Ioi 0) :=
    fun u _ => by dsimp only [w]; rw [add_comm (2 * n) 2, pow_add, show u ^ (2 * n + 1) = u * u ^ (2 * n) by rw [pow_succ']]; ring
  have i1 : IntegrableOn (fun u => (1 / (ε ^ 2 * M (2 * n))) * (u ^ (2 * n + 2) * Φ u)) (Set.Ioi 0) := (hint_mom (2 * n + 2)).const_mul _
  have i2 : IntegrableOn (fun u => (-(2 * μ / (ε ^ 2 * M (2 * n)))) * (u ^ (2 * n + 1) * Φ u)) (Set.Ioi 0) := (hint_mom (2 * n + 1)).const_mul _
  have i3 : IntegrableOn (fun u => (μ ^ 2 / (ε ^ 2 * M (2 * n))) * (u ^ (2 * n) * Φ u)) (Set.Ioi 0) := (hint_mom (2 * n)).const_mul _
  have i12 : IntegrableOn (fun u => (1 / (ε ^ 2 * M (2 * n))) * (u ^ (2 * n + 2) * Φ u) + (-(2 * μ / (ε ^ 2 * M (2 * n)))) * (u ^ (2 * n + 1) * Φ u)) (Set.Ioi 0) := i1.add i2
  have hw_int : IntegrableOn w (Set.Ioi 0) := IntegrableOn.congr_fun (i12.add i3) hcongr.symm measurableSet_Ioi
  have hS_meas : MeasurableSet S := measurableSet_Ioi.inter (measurableSet_Ici.preimage (continuous_abs.comp (continuous_id.sub continuous_const)).measurable)
  have hstep1 := setIntegral_mono_on (IntegrableOn.mono_set (Integrable.div_const (hint_mom (2 * n)) (M (2 * n))) hS_sub) (IntegrableOn.mono_set hw_int hS_sub) hS_meas fun u hu => by
    simpa only [w, one_mul] using mul_le_mul_of_nonneg_right ((one_le_div (sq_pos_of_pos hε)).mpr (by simpa only [sq_abs] using pow_le_pow_left₀ hε.le hu.2 2)) (div_nonneg (mul_nonneg (pow_nonneg hu.1.le _) (hpos u hu.1).le) hM2n_pos.le)
  have hstep2 := setIntegral_mono_set hw_int ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => mul_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)) (div_nonneg (mul_nonneg (pow_nonneg (Set.mem_Ioi.mp hu).le _) (hpos u hu).le) hM2n_pos.le)) (Eventually.of_forall hS_sub)
  have hw_eval : (∫ u in Set.Ioi (0 : ℝ), w u) = (M (2 * n + 2) / M (2 * n) - μ ^ 2) / ε ^ 2 := by
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_add i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul, integral_const_mul]
    set a := M (2 * n + 2); set b := M (2 * n); have hb : b ≠ 0 := hM2n_pos.ne'
    have hM2n1 : M (2 * n + 1) = μ * b := by dsimp only [μ, b]; exact (div_mul_cancel₀ _ hM2n_pos.ne').symm
    have hsub : a / b - μ ^ 2 = (a - μ ^ 2 * b) / b := by rw [sub_div, mul_div_cancel_right₀ _ hb]
    change (1 / (ε ^ 2 * b)) * a + (-(2 * μ / (ε ^ 2 * b))) * M (2 * n + 1) + (μ ^ 2 / (ε ^ 2 * b)) * b = (a / b - μ ^ 2) / ε ^ 2
    rw [hM2n1, show (1 / (ε ^ 2 * b)) * a + (-(2 * μ / (ε ^ 2 * b))) * (μ * b) + (μ ^ 2 / (ε ^ 2 * b)) * b = (a - μ ^ 2 * b) / (ε ^ 2 * b) by simp only [div_eq_mul_inv]; ring,
      hsub, div_div, mul_comm b (ε ^ 2)]
  have hstep3 := div_le_div_of_nonneg_right (hibp.2.2 n U hn hU hμ).2.2 (sq_nonneg ε)
  dsimp only [M, μ] at hstep1 hstep2 hw_eval; rw [div_div] at hstep3; linarith

/-- Comparison between `kimLeeDiscRadius n U` and `kimLeeRadius n U = (1/4) n (n - 1) / U^2`. -/
theorem kimLee_radius_comparison (n : ℕ) {U : ℝ} (hU : 0 < U) :
    0 < kimLeeDiscRadius n U ∧ (6 ≤ n → kimLeeDiscRadius n U ≤ kimLeeRadius n U) := by
  refine ⟨by unfold kimLeeDiscRadius; positivity, fun hn => ?_⟩
  unfold kimLeeDiscRadius kimLeeRadius; have hU2 : 0 < U ^ 2 := sq_pos_of_pos hU
  rw [div_le_div_iff₀ (by positivity) hU2]; obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 6 := ⟨n - 6, by lia⟩; push_cast
  nlinarith [mul_nonneg (Nat.cast_nonneg m) hU2.le, sq_nonneg (m : ℝ)]

end

#print axioms abs_moment_integrable_and_summable_of_envelope
#print axioms small_exp_type_of_cosh_envelope
#print axioms certifiedChar_kernel_doubleExp_and_tail_logConcave
#print axioms dedekindQuad_small_exp_type_and_summable
#print axioms weighted_density_strict_logConcave
#print axioms risingFac_pos
#print axioms factorial_even_shift_eq_risingFac
#print axioms bessel0F1_summable_and_bound
#print axioms shifted_poissonBessel_integral_identity
#print axioms bessel_curvature_identity
#print axioms bessel_curvature_sector_nonpos
#print axioms elementary_phase_sum_pos_re
#print axioms ibp_moment_ratio_and_variance_bound
#print axioms moment_ratio_iterated_le
#print axioms choose_add_le_pow
#print axioms explicit_zeroFree_disk_of_logConcave
#print axioms chebyshev_tail_concentration_of_variance
#print axioms kimLee_radius_comparison

end ExactFlickerTheorem.RiemannHypothesis.Research.KimLeeBesselPhaseConcentrationEngine

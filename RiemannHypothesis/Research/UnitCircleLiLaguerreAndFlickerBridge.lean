module

public import Operations.ReciprocityRules.ComplexReciprocalRules
public import RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.EulerProduct.DirichletLSeries

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.UnitCircleLiLaguerreAndFlickerBridge

open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.Operations.ReciprocityRules.ComplexReciprocalRules
open ExactFlickerTheorem.RiemannHypothesis.SingleSourceFlickerAndGaussBurau
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.DualChannelSQABackbone
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate

@[expose] public section

-- ============================================================================
-- SECTION 1: UNIT-CIRCLE ABSORBER BRIDGE & EXACT RH / GRH DISK EQUIVALENCE
--            (ASTRA STEP 1 + #085 ↔ #122/#123)
-- ============================================================================

/-- Unit-disk completed Riemann Xi function `H(u) = completedXiAbsorber(-u / (1 - u)^2)`,
    mapping `Re(s) > 1/2` to the open unit disk `‖u‖ < 1` with `H(0) = ξ(1) = 1/2 ≠ 0`. -/
noncomputable def xiUnitDiskH (u : ℂ) : ℂ :=
  completedXiAbsorber (-u / (1 - u) ^ 2)

/-- Unit-disk completed Dirichlet character absorber `H_χ(u) = completedCharAbsorber(-u / (1 - u)^2)`. -/
noncomputable def charUnitDiskH (N : ℕ) (χZ : ℤ → ℤ) (ε : CharParity) (u : ℂ) : ℂ :=
  completedCharAbsorber N χZ ε (-u / (1 - u) ^ 2)

/-- Resonant periodic phase `Φ_p(a) = p · 1_{a = 0} - 1` on `ZMod p` (zero residue sum). -/
noncomputable def resonantPhase (p : ℕ) (a : ZMod p) : ℂ :=
  (if a = 0 then (p : ℂ) else 0) - 1

/-- Riemann prime-power staircase jump `j(n) = singleSourceVonMangoldtR n / log n` (`j(p^k) = 1/k`). -/
noncomputable def singleSourcePrimePowerJump (n : ℕ) : ℝ :=
  singleSourceVonMangoldtR n / Real.log n

/-- Associated Laguerre polynomial `L_m^{(1)}(x) = ∑_{j=0}^m (-1)^j C(m+1, j+1) x^j / j!`. -/
noncomputable def assocLaguerre1 (m : ℕ) (x : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (m + 1),
    (-1 : ℂ) ^ j * ((Nat.choose (m + 1) (j + 1) : ℕ) : ℂ) * x ^ j / ((Nat.factorial j : ℕ) : ℂ)

/-- Hardened Weil explicit-formula positivity contract (`RH-GUARD-06` / HideoKuze Audit #1):
    binds a real quadratic functional `Q_weil` explicitly to a zero-sum identity
    `Q_weil f = zeroSum f` rather than accepting any trivially nonnegative diagonal sum. -/
def TrueWeilExplicitFormulaContract (Q_weil zeroSum : (ℕ → ℂ) → ℝ) : Prop :=
  (∀ f : ℕ → ℂ, (∀ n, isSingleSourceFlicker n = false → f n = 0) → Q_weil f = zeroSum f) ∧
  (∀ f : ℕ → ℂ, (∀ n, isSingleSourceFlicker n = false → f n = 0) → 0 ≤ Q_weil f)

/-- **`GRH1.1`:** Exact Unit-Circle Absorber Normalization, `#085` Coordinate Match,
    and Critical-Circle Absorber Ray `A(e^{iθ}) = 1 / (4 sin^2(θ/2)) ≥ 1/4`. -/
theorem xiUnitDiskH_origin_and_circle_ray :
    xiUnitDiskH 0 = 1 / 2 ∧
    (∀ s : ℂ, s ≠ 0 → xiUnitDiskH (mobiusUnitDiskU s) = completedXiAbsorber (s * (1 - s))) ∧
    (∀ θ : ℝ, Complex.exp (Complex.I * (θ : ℂ)) ≠ 1 →
      -(Complex.exp (Complex.I * (θ : ℂ))) / (1 - Complex.exp (Complex.I * (θ : ℂ))) ^ 2 =
        ((1 / (4 * (Real.sin (θ / 2)) ^ 2) : ℝ) : ℂ)) := by
  refine ⟨?_, fun s hs => ?_, fun θ hne => ?_⟩
  · unfold xiUnitDiskH completedXiAbsorber
    simp
  · unfold xiUnitDiskH
    congr 1
    have h1u : 1 - mobiusUnitDiskU s = 1 / s := by unfold mobiusUnitDiskU; ring
    rw [h1u]; unfold mobiusUnitDiskU; field_simp [hs]; ring
  · set z : ℂ := Complex.I * ((θ / 2 : ℝ) : ℂ)
    have hexp2 : Complex.exp (Complex.I * (θ : ℂ)) = Complex.exp z * Complex.exp z := by
      rw [← Complex.exp_add]
      congr 1; dsimp only [z]; push_cast; ring
    have hsin : Complex.exp (-z) - Complex.exp z = -2 * Complex.I * ((Real.sin (θ / 2) : ℝ) : ℂ) := by
      have hz_eq : z = ((θ / 2 : ℝ) : ℂ) * Complex.I := by dsimp only [z]; ring
      have hnegz_eq : -z = (-((θ / 2 : ℝ) : ℂ)) * Complex.I := by dsimp only [z]; ring
      rw [hnegz_eq, hz_eq, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
        ← Complex.ofReal_sin]
      ring
    have hfac : 1 - Complex.exp (Complex.I * (θ : ℂ)) =
        Complex.exp z * (Complex.exp (-z) - Complex.exp z) := by
      have hcancel : Complex.exp z * Complex.exp (-z) = 1 := by
        rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      rw [hexp2, mul_sub, hcancel]
    have hsq : (1 - Complex.exp (Complex.I * (θ : ℂ))) ^ 2 =
        -(4 : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) * (((Real.sin (θ / 2)) ^ 2 : ℝ) : ℂ) := by
      rw [hfac, hsin, mul_pow, hexp2, Complex.ofReal_pow]
      have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
      calc Complex.exp z ^ 2 * (-2 * Complex.I * ((Real.sin (θ / 2) : ℝ) : ℂ)) ^ 2
          = Complex.exp z * Complex.exp z * (4 * Complex.I ^ 2 * ((Real.sin (θ / 2) : ℝ) : ℂ) ^ 2) := by ring
        _ = -(4 : ℂ) * (Complex.exp z * Complex.exp z) * ((Real.sin (θ / 2) : ℝ) : ℂ) ^ 2 := by rw [hi2]; ring
    have h1u : 1 - Complex.exp (Complex.I * (θ : ℂ)) ≠ 0 := sub_ne_zero.mpr hne.symm
    have hsq_ne : (1 - Complex.exp (Complex.I * (θ : ℂ))) ^ 2 ≠ 0 := pow_ne_zero 2 h1u
    have hsin_ne : (((Real.sin (θ / 2)) ^ 2 : ℝ) : ℂ) ≠ 0 := by
      intro hs0; rw [hs0, mul_zero] at hsq; exact hsq_ne hsq
    have hexp_ne : Complex.exp (Complex.I * (θ : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    rw [hsq, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat]
    field_simp [hexp_ne, hsin_ne]

/-- Private helper: `‖u‖ < 1 ↔ Complex.normSq u < 1`. -/
private theorem norm_lt_one_iff_normSq_lt_one (u : ℂ) :
    ‖u‖ < 1 ↔ Complex.normSq u < 1 := by
  rw [Complex.normSq_eq_norm_sq]
  constructor
  · intro h; nlinarith [norm_nonneg u]
  · intro h; nlinarith [norm_nonneg u]

/-- **`GRH1.2` (Astra Step 1 — Exact Unit-Disk RH Equivalence):**
    The Riemann Hypothesis holds if and only if `xiUnitDiskH u = completedXiAbsorber(-u/(1-u)^2)`
    has NO zeros in the open unit disk `‖u‖ < 1`! -/
theorem riemannHypothesisTarget_iff_unitDisk_nonzero :
    RiemannHypothesisTarget ↔ ∀ u : ℂ, ‖u‖ < 1 → xiUnitDiskH u ≠ 0 := by
  constructor
  · intro hRH u hu
    by_cases hu0 : u = 0
    · rw [hu0, xiUnitDiskH_origin_and_circle_ray.1]; norm_num
    · have hu1 : u ≠ 1 := fun h => by rw [h, norm_one] at hu; exact lt_irrefl 1 hu
      have h1u : 1 - u ≠ 0 := sub_ne_zero.mpr hu1.symm
      set s : ℂ := 1 / (1 - u)
      have hs0 : s ≠ 0 := div_ne_zero one_ne_zero h1u
      have hs1 : s ≠ 1 := by
        intro h1
        have : 1 - u = 1 := by
          have := congrArg (· * (1 - u)) h1
          dsimp only [s] at this
          rw [div_mul_cancel₀ _ h1u, one_mul] at this
          exact this.symm
        exact hu0 (by linear_combination -this)
      have hu_eq : mobiusUnitDiskU s = u := by
        unfold mobiusUnitDiskU; dsimp only [s]; field_simp [h1u]; ring
      have hs_half : 1 / 2 < s.re := by
        have hns : Complex.normSq (mobiusUnitDiskU s) < 1 := by
          rw [hu_eq]; exact (norm_lt_one_iff_normSq_lt_one u).mp hu
        exact (mobiusUnitInversion_criticalLine_iff_unitCircle hs0).2.2.2.mpr hns
      rw [← hu_eq, xiUnitDiskH_origin_and_circle_ray.2.1 s hs0,
        completedXiAbsorber_eq_completedRiemannZeta hs0 hs1]
      have hzeta_ne : riemannZeta s ≠ 0 := by
        by_cases hge1 : 1 ≤ s.re
        · exact riemannZeta_ne_zero_of_one_le_re hge1
        · intro hz0
          have hhalf := hRH s hz0 (by linarith) (not_le.mp hge1)
          linarith
      have hcomp_ne : completedRiemannZeta s ≠ 0 := by
        intro hc0
        rw [riemannZeta_def_of_ne_zero hs0, hc0, zero_div] at hzeta_ne
        exact hzeta_ne rfl
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hs0) (sub_ne_zero.mpr hs1)) hcomp_ne
  · intro hdisk s hz h0 h1
    have hs0 : s ≠ 0 := fun h => by rw [h, Complex.zero_re] at h0; exact lt_irrefl 0 h0
    have hs1 : s ≠ 1 := fun h => by rw [h, Complex.one_re] at h1; exact lt_irrefl 1 h1
    have hcomp0 : completedRiemannZeta s = 0 := by
      rw [riemannZeta_def_of_ne_zero hs0] at hz
      exact (div_eq_zero_iff.mp hz).resolve_right (Complex.Gammaℝ_ne_zero_of_re_pos h0)
    have hxi0 : completedXiAbsorber (s * (1 - s)) = 0 := by
      rw [completedXiAbsorber_eq_completedRiemannZeta hs0 hs1, hcomp0, mul_zero]
    rcases lt_trichotomy s.re (1 / 2 : ℝ) with hlt | heq | hgt
    · set s' : ℂ := 1 - s
      have hs'_re : 1 / 2 < s'.re := by dsimp only [s']; simp only [Complex.sub_re, Complex.one_re]; linarith
      have hs'0 : s' ≠ 0 := fun h => by rw [h, Complex.zero_re] at hs'_re; linarith
      have hu'_lt : ‖mobiusUnitDiskU s'‖ < 1 :=
        (norm_lt_one_iff_normSq_lt_one _).mpr
          ((mobiusUnitInversion_criticalLine_iff_unitCircle hs'0).2.2.2.mp hs'_re)
      have hH0 : xiUnitDiskH (mobiusUnitDiskU s') = 0 := by
        rw [xiUnitDiskH_origin_and_circle_ray.2.1 s' hs'0]
        have hsym : s' * (1 - s') = s * (1 - s) := by dsimp only [s']; ring
        rw [hsym]; exact hxi0
      exact False.elim (hdisk _ hu'_lt hH0)
    · exact heq
    · have hu_lt : ‖mobiusUnitDiskU s‖ < 1 :=
        (norm_lt_one_iff_normSq_lt_one _).mpr
          ((mobiusUnitInversion_criticalLine_iff_unitCircle hs0).2.2.2.mp hgt)
      have hH0 : xiUnitDiskH (mobiusUnitDiskU s) = 0 := by
        rw [xiUnitDiskH_origin_and_circle_ray.2.1 s hs0]; exact hxi0
      exact False.elim (hdisk _ hu_lt hH0)

/-- **`GRH1.3` (Unit-Disk GRH Equivalence for Primitive Real Dirichlet Characters):**
    For every primitive real character `χ` (`N ≥ 2`, `χ⁻¹ = χ`, `χ.rootNumber = 1`, `χZ`),
    `GRH(χ)` holds if and only if `charUnitDiskH N χZ ε u` has NO zeros in `‖u‖ < 1`! -/
theorem dirichlet_grh_iff_charUnitDiskH_nonzero
    {N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
    {χ : DirichletCharacter ℂ N} {χZ : ℤ → ℤ}
    (h_prim : χ.IsPrimitive) (h_inv : χ⁻¹ = χ) (h_root : χ.rootNumber = 1)
    (hχZ : ∀ n : ℤ, (χZ n : ℂ) = χ (n : ZMod N)) :
    let ε := if χ.Even then CharParity.even0 else CharParity.odd1
    (∀ s : ℂ, DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2) ↔
      ∀ u : ℂ, ‖u‖ < 1 → charUnitDiskH N χZ ε u ≠ 0 := by
  dsimp only
  set ε := if χ.Even then CharParity.even0 else CharParity.odd1
  have hχ_ne1 : χ ≠ 1 := by
    intro h1
    have hcond : χ.conductor = 1 := by rw [h1]; exact DirichletCharacter.conductor_one
    have hprim_eq : χ.conductor = N := h_prim
    linarith
  have hbridge : ∀ s : ℂ, ∃ c : ℂ, c ≠ 0 ∧
      completedCharAbsorber N χZ ε (s * (1 - s)) = c * DirichletCharacter.completedLFunction χ s := by
    intro s
    have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    rcases χ.even_or_odd with he | ho
    · have hε : ε = CharParity.even0 := by dsimp only [ε]; simp [he]
      rw [hε]
      refine ⟨(N : ℂ) ^ (s / 2), ?_,
        completedCharAbsorber_even_eq_completedLFunction hN2 h_prim he h_inv h_root hχZ s⟩
      rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]; exact Or.inl hN_ne
    · have hnot : ¬ χ.Even := fun he => by
        change χ (-1) = -1 at ho; rw [he] at ho; norm_num at ho
      have hε : ε = CharParity.odd1 := by dsimp only [ε]; simp [hnot]
      rw [hε]
      refine ⟨(N : ℂ) ^ ((s + 1) / 2), ?_,
        completedCharAbsorber_odd_eq_completedLFunction hN2 h_prim ho h_inv h_root hχZ s⟩
      rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]; exact Or.inl hN_ne
  have hgam_ne : ∀ s : ℂ, 0 < s.re → χ.gammaFactor s ≠ 0 := by
    intro s hs
    rcases χ.even_or_odd with he | ho
    · rw [he.gammaFactor_def]; exact Complex.Gammaℝ_ne_zero_of_re_pos hs
    · rw [ho.gammaFactor_def]
      exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp only [Complex.add_re, Complex.one_re]; linarith)
  have hH_s : ∀ s : ℂ, s ≠ 0 → charUnitDiskH N χZ ε (mobiusUnitDiskU s) =
      completedCharAbsorber N χZ ε (s * (1 - s)) := by
    intro s hs; unfold charUnitDiskH; congr 1
    have h1u : 1 - mobiusUnitDiskU s = 1 / s := by unfold mobiusUnitDiskU; ring
    rw [h1u]; unfold mobiusUnitDiskU; field_simp [hs]; ring
  constructor
  · intro hGRH u hu
    have hu1 : u ≠ 1 := fun h => by rw [h, norm_one] at hu; exact lt_irrefl 1 hu
    have h1u : 1 - u ≠ 0 := sub_ne_zero.mpr hu1.symm
    set s : ℂ := 1 / (1 - u)
    have hs0 : s ≠ 0 := div_ne_zero one_ne_zero h1u
    have hu_eq : mobiusUnitDiskU s = u := by
      unfold mobiusUnitDiskU; dsimp only [s]; field_simp [h1u]; ring
    have hs_half : 1 / 2 < s.re := by
      have hns : Complex.normSq (mobiusUnitDiskU s) < 1 := by
        rw [hu_eq]; exact (norm_lt_one_iff_normSq_lt_one u).mp hu
      exact (mobiusUnitInversion_criticalLine_iff_unitCircle hs0).2.2.2.mpr hns
    obtain ⟨c, hc_ne, hcb⟩ := hbridge s
    rw [← hu_eq, hH_s s hs0, hcb]
    have hL_ne : DirichletCharacter.LFunction χ s ≠ 0 := by
      by_cases hge1 : 1 ≤ s.re
      · exact dirichlet_LFunction_ne_zero_of_one_le_re χ (Or.inl hχ_ne1) hge1
      · intro hz0; linarith [hGRH s hz0 (by linarith) (not_le.mp hge1)]
    have hcomp_ne : DirichletCharacter.completedLFunction χ s ≠ 0 := by
      intro hc0
      rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (Or.inl hs0),
        hc0, zero_div] at hL_ne
      exact hL_ne rfl
    exact mul_ne_zero hc_ne hcomp_ne
  · intro hdisk s hz h0 h1
    have hs0 : s ≠ 0 := fun h => by rw [h, Complex.zero_re] at h0; exact lt_irrefl 0 h0
    have hcomp0 : DirichletCharacter.completedLFunction χ s = 0 := by
      rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (Or.inl hs0)] at hz
      exact (div_eq_zero_iff.mp hz).resolve_right (hgam_ne s h0)
    obtain ⟨c, _, hcb⟩ := hbridge s
    have hchar0 : completedCharAbsorber N χZ ε (s * (1 - s)) = 0 := by rw [hcb, hcomp0, mul_zero]
    rcases lt_trichotomy s.re (1 / 2 : ℝ) with hlt | heq | hgt
    · set s' : ℂ := 1 - s
      have hs'_re : 1 / 2 < s'.re := by dsimp only [s']; simp only [Complex.sub_re, Complex.one_re]; linarith
      have hs'0 : s' ≠ 0 := fun h => by rw [h, Complex.zero_re] at hs'_re; linarith
      have hu'_lt : ‖mobiusUnitDiskU s'‖ < 1 :=
        (norm_lt_one_iff_normSq_lt_one _).mpr
          ((mobiusUnitInversion_criticalLine_iff_unitCircle hs'0).2.2.2.mp hs'_re)
      have hH0 : charUnitDiskH N χZ ε (mobiusUnitDiskU s') = 0 := by
        rw [hH_s s' hs'0, show s' * (1 - s') = s * (1 - s) by dsimp only [s']; ring]; exact hchar0
      exact False.elim (hdisk _ hu'_lt hH0)
    · exact heq
    · have hu_lt : ‖mobiusUnitDiskU s‖ < 1 :=
        (norm_lt_one_iff_normSq_lt_one _).mpr
          ((mobiusUnitInversion_criticalLine_iff_unitCircle hs0).2.2.2.mp hgt)
      have hH0 : charUnitDiskH N χZ ε (mobiusUnitDiskU s) = 0 := by
        rw [hH_s s hs0]; exact hchar0
      exact False.elim (hdisk _ hu_lt hH0)

-- ============================================================================
-- SECTION 2: SINGLE-SOURCE FLICKER ↔ VON MANGOLDT / JUMPS / PSI &
--            RESONANT PERIODIC CONTINUATION (ASTRA STEP 3A + HIDEOKUZE STEP 1)
-- ============================================================================

/-- **`GRH1.4`:** Single-Source Flicker ↔ Von Mangoldt, Riemann Prime-Power Jumps (`1/k`),
    Euler Exponential, `-ζ'/ζ`, Chebyshev `ψ`, and Character `-L'/L`! -/
theorem singleSourceFlicker_vonMangoldt_jumps_and_logDeriv_bridge :
    (∀ n : ℕ, singleSourceVonMangoldtR n = ArithmeticFunction.vonMangoldt n) ∧
    (∀ {p k : ℕ}, p.Prime → 0 < k → singleSourcePrimePowerJump (p ^ k) = 1 / (k : ℝ)) ∧
    (∀ {n : ℕ}, ¬ IsPrimePow n → singleSourcePrimePowerJump n = 0) ∧
    (∀ {s : ℂ}, 1 < s.re →
      Complex.exp (LSeries (fun n : ℕ => (singleSourcePrimePowerJump n : ℂ)) s) = riemannZeta s) ∧
    (∀ {s : ℂ}, 1 < s.re →
      LSeries (fun n : ℕ => (singleSourceVonMangoldtR n : ℂ)) s =
        -deriv riemannZeta s / riemannZeta s) ∧
    (∀ x : ℝ, (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, singleSourceVonMangoldtR n) = Chebyshev.psi x) ∧
    (∀ {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}, 1 < s.re →
      LSeries (fun n : ℕ => χ n * (singleSourceVonMangoldtR n : ℂ)) s =
        -deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s) := by
  have hwt : ∀ n : ℕ, singleSourceVonMangoldtR n = ArithmeticFunction.vonMangoldt n := by
    intro n
    have support : isSingleSourceFlicker n = true ↔ IsPrimePow n := by
      rcases n.eq_zero_or_pos with rfl | hn
      · rw [show isSingleSourceFlicker 0 = false by rfl]; simp [not_isPrimePow_zero]
      · rw [isSingleSourceFlicker_iff_primePow hn, isPrimePow_nat_iff]
        exact exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ =>
          and_congr Iff.rfl eq_comm
    unfold singleSourceVonMangoldtR
    rw [ArithmeticFunction.vonMangoldt_apply, if_congr support rfl rfl]
  refine ⟨hwt, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p k hp hk
    rw [singleSourcePrimePowerJump, hwt, ArithmeticFunction.vonMangoldt_apply_pow hk.ne',
      ArithmeticFunction.vonMangoldt_apply_prime hp, Nat.cast_pow, Real.log_pow]
    have hlog : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
    have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    field_simp [hlog, hk']
  · intro n hn
    simp [singleSourcePrimePowerJump, hwt, ArithmeticFunction.vonMangoldt_apply, hn]
  · intro s hs
    simpa only [singleSourcePrimePowerJump, hwt, Complex.ofReal_div] using riemannZeta_eq_exp_LSeries hs
  · intro s hs
    simpa only [hwt] using ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs
  · intro x
    simp only [hwt, Chebyshev.psi]
  · intro N _ χ s hs
    rw [DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs,
      DirichletCharacter.LFunction_eq_LSeries χ hs]
    have ht := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs
    change LSeries (fun n : ℕ => χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) s = _ at ht
    simpa only [hwt] using ht

/-- **`GRH1.5`:** Resonant Periodic Phase Continuation (`(p^{1-s} - 1) ζ(s)` & `-L(s, χ)`),
    preserving critical-strip zeros identically for `Re(s) < 1` (pole-free zeta regularization!). -/
theorem resonantPhase_zeta_and_character_continuation :
    (∀ {p : ℕ} [NeZero p] {s : ℂ}, s ≠ 1 →
      ZMod.LFunction (resonantPhase p) s = ((p : ℂ) ^ (1 - s) - 1) * riemannZeta s) ∧
    (∀ {p : ℕ} [NeZero p], 1 < p → ∀ {s : ℂ}, s.re < 1 →
      (ZMod.LFunction (resonantPhase p) s = 0 ↔ riemannZeta s = 0)) ∧
    (∀ {N : ℕ} [NeZero N], 1 < N → ∀ (χ : DirichletCharacter ℂ N) (s : ℂ),
      ZMod.LFunction (fun a => resonantPhase N a * χ a) s = -DirichletCharacter.LFunction χ s) := by
  have hzeta : ∀ {p : ℕ} [NeZero p] {s : ℂ}, s ≠ 1 →
      ZMod.LFunction (resonantPhase p) s = ((p : ℂ) ^ (1 - s) - 1) * riemannZeta s := by
    intro p _ s hs
    let H := fun a : ZMod p => HurwitzZeta.hurwitzZeta (ZMod.toAddCircle a) s
    have hone : ZMod.LFunction (fun _ : ZMod p => (1 : ℂ)) s = riemannZeta s := by
      simpa [HurwitzZeta.expZeta_zero] using
        (ZMod.LFunction_stdAddChar_eq_expZeta (0 : ZMod p) s (Or.inr hs))
    have hc : (p : ℂ) ^ (-s) * ∑ a : ZMod p, H a = riemannZeta s := by
      simpa only [ZMod.LFunction, one_mul, H] using hone
    have hsum : (∑ a : ZMod p, resonantPhase p a * H a) =
        (p : ℂ) * riemannZeta s - ∑ a : ZMod p, H a := by
      simp [resonantPhase, sub_mul, Finset.sum_sub_distrib, ite_mul, H, HurwitzZeta.hurwitzZeta_zero]
    change (p : ℂ) ^ (-s) * (∑ a : ZMod p, resonantPhase p a * H a) = _
    rw [hsum, mul_sub, hc, sub_eq_add_neg (1 : ℂ) s,
      Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr (NeZero.ne p)), Complex.cpow_one]
    ring
  refine ⟨hzeta, ?_, ?_⟩
  · intro p _ hp s hs
    have h1 : s ≠ 1 := fun h => by simp only [h, Complex.one_re, lt_self_iff_false] at hs
    have hpR : (1 : ℝ) < p := by exact_mod_cast hp
    have hnorm : 1 < ‖(p : ℂ) ^ (1 - s)‖ := by
      change 1 < ‖((p : ℝ) : ℂ) ^ (1 - s)‖
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (lt_trans zero_lt_one hpR), Complex.sub_re, Complex.one_re]
      exact Real.one_lt_rpow hpR (sub_pos.mpr hs)
    have hne : (p : ℂ) ^ (1 - s) ≠ 1 := fun h => by simp only [h, norm_one, lt_self_iff_false] at hnorm
    rw [hzeta h1, mul_eq_zero]
    exact or_iff_right (sub_ne_zero.mpr hne)
  · intro N _ hN χ s
    have h : (fun a : ZMod N => resonantPhase N a * χ a) = fun a => -(χ a) := by
      funext a
      by_cases ha : a = 0
      · subst a; simp [χ.map_zero' (ne_of_gt hN)]
      · simp [resonantPhase, ha]
    rw [h]
    simp only [DirichletCharacter.LFunction, ZMod.LFunction, neg_mul, Finset.sum_neg_distrib, mul_neg]

-- ============================================================================
-- SECTION 3: ASSOCIATED LAGUERRE GENERATING FUNCTION & REGULATED (p, k)
--            SINGLE-SOURCE FTDM CHANNEL IDENTITY (ASTRA STEP 3B)
-- ============================================================================

/-- Private helper: telescoping partial-sum identity
    `(1 - u) * ∑_{r < N} C(r + k + 1, k + 1) u^r = ∑_{r < N} C(r + k, k) u^r - C(N + k, k + 1) u^N`. -/
private theorem neg_binom_partial_sum_telescope {R : Type*} [CommRing R] (u : R) (k N : ℕ) :
    (1 - u) * (∑ r ∈ Finset.range N, ((Nat.choose (r + k + 1) (k + 1) : ℕ) : R) * u ^ r) =
      (∑ r ∈ Finset.range N, ((Nat.choose (r + k) k : ℕ) : R) * u ^ r) -
        ((Nat.choose (N + k) (k + 1) : ℕ) : R) * u ^ N := by
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero, zero_add, zero_sub]
    simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_range_succ]
    have hpas : Nat.choose (N + 1 + k) (k + 1) =
        Nat.choose (N + k) k + Nat.choose (N + k) (k + 1) := by
      rw [show N + 1 + k = (N + k) + 1 by ring, Nat.choose_succ_succ]
    have hpas_r : ((Nat.choose (N + 1 + k) (k + 1) : ℕ) : R) =
        ((Nat.choose (N + k) k : ℕ) : R) + ((Nat.choose (N + k) (k + 1) : ℕ) : R) := by
      rw [hpas, Nat.cast_add]
    have hrew : N + k + 1 = N + 1 + k := by ring
    rw [hrew, hpas_r, pow_succ]
    ring

/-- Private helper: `choose (N + k) (k + 1) ≤ (N + k) ^ (k + 1)` and tail `→ 0` for `0 ≤ ρ < 1`. -/
private theorem tendsto_choose_mul_pow_zero {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (k : ℕ) :
    Tendsto (fun N : ℕ => ((Nat.choose (N + k) (k + 1) : ℕ) : ℝ) * ρ ^ N) atTop (𝓝 0) := by
  have hpoly : Tendsto (fun N : ℕ => ((N + k : ℕ) : ℝ) ^ (k + 1) * ρ ^ N) atTop (𝓝 0) := by
    have hbase := tendsto_pow_const_mul_const_pow_of_lt_one (k + 1) hρ0 hρ1
    have hshift : Tendsto (fun N : ℕ => ((N + k : ℕ) : ℝ) ^ (k + 1) * ρ ^ (N + k)) atTop (𝓝 0) :=
      hbase.comp (tendsto_add_atTop_nat k)
    by_cases hρ_zero : ρ = 0
    · subst hρ_zero
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN0 : N ≠ 0 := by linarith
      simp [zero_pow hN0]
    · have hρk_ne : ρ ^ k ≠ 0 := pow_ne_zero k hρ_zero
      have hdiv := hshift.div_const (ρ ^ k)
      rw [zero_div] at hdiv
      refine hdiv.congr fun N => ?_
      rw [show ρ ^ (N + k) = ρ ^ N * ρ ^ k from pow_add ρ N k, ← mul_assoc,
        mul_div_cancel_right₀ _ hρk_ne]
  refine squeeze_zero (fun N => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hρ0 N)) (fun N => ?_) hpoly
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hρ0 N)
  have hle : Nat.choose (N + k) (k + 1) ≤ (N + k) ^ (k + 1) := by
    calc Nat.choose (N + k) (k + 1)
        ≤ (N + k).descFactorial (k + 1) := Nat.choose_le_descFactorial _ _
      _ ≤ (N + k) ^ (k + 1) := Nat.descFactorial_le_pow _ _
  exact_mod_cast hle

/-- Private helper: negative-binomial generating series in `ℝ` (`0 ≤ ρ < 1`) for every `k : ℕ`. -/
private theorem hasSum_choose_mul_pow_inv_real {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∀ k : ℕ, HasSum (fun r : ℕ => ((Nat.choose (r + k) k : ℕ) : ℝ) * ρ ^ r) ((1 - ρ)⁻¹ ^ (k + 1)) := by
  intro k
  induction k with
  | zero =>
    simpa only [add_zero, zero_add, Nat.choose_zero_right, Nat.cast_one, one_mul, pow_one] using
      hasSum_geometric_of_lt_one hρ0 hρ1
  | succ k ih =>
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun r => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hρ0 r))] at ih ⊢
    have h1ρ : 1 - ρ ≠ 0 := by linarith
    have hdiff := ih.sub (tendsto_choose_mul_pow_zero hρ0 hρ1 k)
    rw [sub_zero] at hdiff
    have hdiv := hdiff.const_mul (1 - ρ)⁻¹
    have hlim : (1 - ρ)⁻¹ * (1 - ρ)⁻¹ ^ (k + 1) = (1 - ρ)⁻¹ ^ (k + 2) := by ring
    rw [hlim] at hdiv
    refine hdiv.congr fun N => ?_
    rw [← neg_binom_partial_sum_telescope ρ k N, ← mul_assoc, inv_mul_cancel₀ h1ρ, one_mul]
    exact Finset.sum_congr rfl fun r _ => by rw [add_assoc]

/-- Private helper: negative-binomial generating series in `ℂ` (`‖u‖ < 1`) for every `k : ℕ`. -/
private theorem hasSum_choose_mul_pow_inv_complex {u : ℂ} (hu : ‖u‖ < 1) :
    ∀ k : ℕ, HasSum (fun r : ℕ => ((Nat.choose (r + k) k : ℕ) : ℂ) * u ^ r) ((1 - u)⁻¹ ^ (k + 1)) := by
  intro k
  have hsn : ∀ m : ℕ, Summable (fun r : ℕ => ‖((Nat.choose (r + m) m : ℕ) : ℂ) * u ^ r‖) := fun m => by
    have hreal := (hasSum_choose_mul_pow_inv_real (norm_nonneg u) hu m).summable
    refine hreal.congr fun r => ?_
    rw [norm_mul, Complex.norm_natCast, norm_pow]
  induction k with
  | zero =>
    simpa only [add_zero, zero_add, Nat.choose_zero_right, Nat.cast_one, one_mul, pow_one] using
      hasSum_geometric_of_norm_lt_one hu
  | succ k ih =>
    rw [hasSum_iff_tendsto_nat_of_summable_norm (hsn (k + 1))]
    rw [hasSum_iff_tendsto_nat_of_summable_norm (hsn k)] at ih
    have htail : Tendsto (fun N : ℕ => ((Nat.choose (N + k) (k + 1) : ℕ) : ℂ) * u ^ N) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine (tendsto_choose_mul_pow_zero (norm_nonneg u) hu k).congr fun N => ?_
      rw [norm_mul, Complex.norm_natCast, norm_pow]
    have h1u : 1 - u ≠ 0 := by
      intro h0
      have h1 : u = 1 := by linear_combination -h0
      rw [h1, norm_one] at hu; exact lt_irrefl 1 hu
    have hdiff := ih.sub htail
    rw [sub_zero] at hdiff
    have hdiv := hdiff.const_mul (1 - u)⁻¹
    have hlim : (1 - u)⁻¹ * (1 - u)⁻¹ ^ (k + 1) = (1 - u)⁻¹ ^ (k + 2) := by ring
    rw [hlim] at hdiv
    refine hdiv.congr fun N => ?_
    rw [← neg_binom_partial_sum_telescope u k N, ← mul_assoc, inv_mul_cancel₀ h1u, one_mul]
    exact Finset.sum_congr rfl fun r _ => by rw [add_assoc]

/-- **`GRH1.6` (Astra Step 3 — Exact Associated Laguerre Generating Function & Regulated
    Single-Source `(p, k)` FTDM Channel Expansion for Both `ζ(s)` and `L(s, χ)`):**
    1. Low-order exact checks: `L_0^{(1)}(x) = 1`, `L_1^{(1)}(x) = 2 - x`;
    2. Exact generating function for EVERY `x : ℂ` and `‖u‖ < 1`:
       `HasSum (fun n => assocLaguerre1 n x * u^n) ((1 - u)⁻¹ ^ 2 * exp(-(x * u / (1 - u))))`;
    3. Exact regulated prime-power channel expansion for EVERY prime `p`, `k ≥ 1`, `δ : ℝ`, `‖u‖ < 1`,
       and arbitrary channel twist `c : ℂ` (`c = 1` for `ζ(s)`, `c = χ(p^k)` for GRH!):
       `-c · singleSourceVonMangoldtR(p^k) / (p^k)^{δ + 1/(1-u)} · (1/(1-u)^2)
         = ∑' n, (-c · log p / (p^k)^{1+δ} · L_n^{(1)}(k log p)) · u^n`! -/
theorem assocLaguerre1_generating_and_regulated_primePow_channel :
    (∀ x : ℂ, assocLaguerre1 0 x = 1 ∧ assocLaguerre1 1 x = 2 - x) ∧
    (∀ (x u : ℂ), ‖u‖ < 1 →
      HasSum (fun n : ℕ => assocLaguerre1 n x * u ^ n)
        ((1 - u)⁻¹ ^ 2 * Complex.exp (-(x * u / (1 - u))))) ∧
    (∀ {p k : ℕ}, p.Prime → 0 < k → ∀ (δ : ℝ) (c u : ℂ), ‖u‖ < 1 →
      HasSum
        (fun n : ℕ =>
          (-c * (Real.log p : ℂ) / ((p ^ k : ℕ) : ℂ) ^ ((1 + δ : ℝ) : ℂ) *
            assocLaguerre1 n ((k : ℂ) * (Real.log p : ℂ))) * u ^ n)
        (-c * (singleSourceVonMangoldtR (p ^ k) : ℂ) /
          ((p ^ k : ℕ) : ℂ) ^ (((δ : ℂ) + 1 / (1 - u))) * (1 / (1 - u) ^ 2))) := by
  have hsmall : ∀ x : ℂ, assocLaguerre1 0 x = 1 ∧ assocLaguerre1 1 x = 2 - x := by
    intro x; unfold assocLaguerre1
    constructor
    · simp
    · rw [Finset.sum_range_succ, Finset.sum_range_one]; norm_num; ring
  have hgen : ∀ (x u : ℂ), ‖u‖ < 1 →
      HasSum (fun n : ℕ => assocLaguerre1 n x * u ^ n)
        ((1 - u)⁻¹ ^ 2 * Complex.exp (-(x * u / (1 - u)))) := by
    intro x u hu
    let f : ℕ × ℕ → ℂ := fun p =>
      (-x) ^ p.1 / ((Nat.factorial p.1 : ℕ) : ℂ) *
        ((Nat.choose (p.2 + p.1 + 1) (p.1 + 1) : ℕ) : ℂ) * u ^ (p.1 + p.2)
    -- Step 1: Norm summability of `f` over `ℕ × ℕ`
    have hrow_norm : ∀ j : ℕ, HasSum (fun r : ℕ => ‖f (j, r)‖)
        ((1 - ‖u‖)⁻¹ ^ 2 * ((‖x‖ * ‖u‖ * (1 - ‖u‖)⁻¹) ^ j / (Nat.factorial j : ℝ))) := by
      intro j
      have hnb := (hasSum_choose_mul_pow_inv_real (norm_nonneg u) hu (j + 1)).mul_left
        (‖x‖ ^ j / (Nat.factorial j : ℝ) * ‖u‖ ^ j)
      have hval : ‖x‖ ^ j / (Nat.factorial j : ℝ) * ‖u‖ ^ j * (1 - ‖u‖)⁻¹ ^ (j + 2) =
          (1 - ‖u‖)⁻¹ ^ 2 * ((‖x‖ * ‖u‖ * (1 - ‖u‖)⁻¹) ^ j / (Nat.factorial j : ℝ)) := by
        rw [pow_add, mul_pow, mul_pow]; ring
      rw [hval] at hnb
      refine hnb.congr_fun fun r => ?_
      dsimp only [f]
      rw [norm_mul, norm_mul, norm_div, norm_pow, norm_neg, Complex.norm_natCast,
        Complex.norm_natCast, norm_pow, pow_add, show r + j + 1 = r + (j + 1) by ring]
      ring
    have hsum_j_norm : Summable (fun j : ℕ => ∑' r : ℕ, ‖f (j, r)‖) := by
      have hser := (Real.summable_pow_div_factorial (‖x‖ * ‖u‖ * (1 - ‖u‖)⁻¹)).mul_left ((1 - ‖u‖)⁻¹ ^ 2)
      refine hser.congr fun j => (hrow_norm j).tsum_eq.symm
    have hprod_norm : Summable (fun p : ℕ × ℕ => ‖f p‖) :=
      (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
        ⟨fun j => (hrow_norm j).summable, hsum_j_norm⟩
    have hprod_sum : Summable f := Summable.of_norm hprod_norm
    -- Step 2: Evaluate `∑' p, f p` via rows `j` then `r`
    have hrow_val : ∀ j : ℕ, HasSum (fun r : ℕ => f (j, r))
        ((1 - u)⁻¹ ^ 2 * ((-(x * u / (1 - u))) ^ j / ((Nat.factorial j : ℕ) : ℂ))) := by
      intro j
      have hnb := (hasSum_choose_mul_pow_inv_complex hu (j + 1)).mul_left
        ((-x) ^ j / ((Nat.factorial j : ℕ) : ℂ) * u ^ j)
      have hval : (-x) ^ j / ((Nat.factorial j : ℕ) : ℂ) * u ^ j * (1 - u)⁻¹ ^ (j + 2) =
          (1 - u)⁻¹ ^ 2 * ((-(x * u / (1 - u))) ^ j / ((Nat.factorial j : ℕ) : ℂ)) := by
        have hrew : -(x * u / (1 - u)) = (-x) * u * (1 - u)⁻¹ := by rw [div_eq_mul_inv]; ring
        rw [hrew, pow_add, mul_pow, mul_pow]; ring
      rw [hval] at hnb
      refine hnb.congr_fun fun r => ?_
      dsimp only [f]; rw [pow_add, show r + j + 1 = r + (j + 1) by ring]; ring
    have hsum_prod_eq : ∑' p : ℕ × ℕ, f p = (1 - u)⁻¹ ^ 2 * Complex.exp (-(x * u / (1 - u))) := by
      rw [hprod_sum.tsum_prod' (fun j => (hrow_val j).summable)]
      have hcongr : (fun j : ℕ => ∑' r : ℕ, f (j, r)) =
          fun j : ℕ => (1 - u)⁻¹ ^ 2 * ((-(x * u / (1 - u))) ^ j / ((Nat.factorial j : ℕ) : ℂ)) :=
        funext fun j => (hrow_val j).tsum_eq
      rw [hcongr, tsum_mul_left, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
    -- Step 3: Reindex `ℕ × ℕ ≃ Σ n : ℕ, Fin (n + 1)` via `(j, r) ↦ ⟨j + r, ⟨j, ...⟩⟩`
    let e : ℕ × ℕ ≃ Σ n : ℕ, Fin (n + 1) :=
      { toFun := fun p => ⟨p.1 + p.2, ⟨p.1, Nat.lt_succ_of_le (Nat.le_add_right p.1 p.2)⟩⟩
        invFun := fun s => (s.2.1, s.1 - s.2.1)
        left_inv := fun ⟨j, r⟩ => Prod.ext rfl (Nat.add_sub_cancel_left j r)
        right_inv := fun ⟨n, ⟨j, hj⟩⟩ => by
          have hle : j ≤ n := Nat.lt_succ_iff.mp hj
          have hadd : j + (n - j) = n := Nat.add_sub_of_le hle
          exact Sigma.ext hadd ((Fin.heq_ext_iff (congrArg (· + 1) hadd)).mpr rfl) }
    have hsig_sum : Summable (fun s : (Σ n : ℕ, Fin (n + 1)) => f (e.symm s)) :=
      (e.symm.summable_iff).mpr hprod_sum
    have hfib : ∀ n : ℕ, assocLaguerre1 n x * u ^ n = ∑ j : Fin (n + 1), f (e.symm ⟨n, j⟩) := by
      intro n
      symm
      change (∑ j : Fin (n + 1),
        (-x) ^ j.1 / ((Nat.factorial j.1 : ℕ) : ℂ) *
          ((Nat.choose ((n - j.1) + j.1 + 1) (j.1 + 1) : ℕ) : ℂ) * u ^ (j.1 + (n - j.1))) = _
      rw [Fin.sum_univ_eq_sum_range (fun j =>
        (-x) ^ j / ((Nat.factorial j : ℕ) : ℂ) *
          ((Nat.choose ((n - j) + j + 1) (j + 1) : ℕ) : ℂ) * u ^ (j + (n - j))) (n + 1)]
      unfold assocLaguerre1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hadd1 : n - j + j = n := Nat.sub_add_cancel hle
      have hadd2 : j + (n - j) = n := Nat.add_sub_of_le hle
      rw [hadd1, hadd2, neg_eq_neg_one_mul, mul_pow]
      ring
    have hhas : HasSum (fun n : ℕ => ∑ j : Fin (n + 1), f (e.symm ⟨n, j⟩)) (∑' p : ℕ × ℕ, f p) := by
      rw [← Equiv.tsum_eq e.symm f]
      exact (hsig_sum.hasSum.sigma fun n => hasSum_fintype (fun j : Fin (n + 1) => f (e.symm ⟨n, j⟩)))
    rw [hsum_prod_eq] at hhas
    exact hhas.congr_fun hfib
  refine ⟨hsmall, hgen, ?_⟩
  intro p k hp hk δ c u hu
  have hpk_pos : (0 : ℝ) < ((p ^ k : ℕ) : ℝ) := by exact_mod_cast pow_pos hp.pos k
  have hpk_ne : ((p ^ k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero k hp.ne_zero)
  have h1u_ne : 1 - u ≠ 0 := by
    intro h0; have h1 : u = 1 := by linear_combination -h0
    rw [h1, norm_one] at hu; exact lt_irrefl 1 hu
  have hvm : singleSourceVonMangoldtR (p ^ k) = Real.log p := by
    rw [singleSourceFlicker_vonMangoldt_jumps_and_logDeriv_bridge.1,
      ArithmeticFunction.vonMangoldt_apply_pow hk.ne',
      ArithmeticFunction.vonMangoldt_apply_prime hp]
  have hlog_pk : Complex.log ((p ^ k : ℕ) : ℂ) = (k : ℂ) * (Real.log p : ℂ) := by
    rw [show ((p ^ k : ℕ) : ℂ) = (((p ^ k : ℕ) : ℝ) : ℂ) from rfl,
      ← Complex.ofReal_log hpk_pos.le, Nat.cast_pow, Real.log_pow]
    push_cast; ring
  have hexp_split :
      ((p ^ k : ℕ) : ℂ) ^ (((δ : ℂ) + 1 / (1 - u))) =
        ((p ^ k : ℕ) : ℂ) ^ ((1 + δ : ℝ) : ℂ) *
          Complex.exp (((k : ℂ) * (Real.log p : ℂ)) * u / (1 - u)) := by
    have harg : (δ : ℂ) + 1 / (1 - u) = ((1 + δ : ℝ) : ℂ) + u / (1 - u) := by
      push_cast; field_simp [h1u_ne]; ring
    have htail_exp : ((p ^ k : ℕ) : ℂ) ^ (u / (1 - u)) =
        Complex.exp (((k : ℂ) * (Real.log p : ℂ)) * u / (1 - u)) := by
      rw [Complex.cpow_def_of_ne_zero hpk_ne, hlog_pk]
      congr 1; ring
    rw [harg, Complex.cpow_add _ _ hpk_ne, htail_exp]
  have hhs := (hgen ((k : ℂ) * (Real.log p : ℂ)) u hu).mul_left
    (-c * (Real.log p : ℂ) / ((p ^ k : ℕ) : ℂ) ^ ((1 + δ : ℝ) : ℂ))
  have hval :
      (-c * (Real.log p : ℂ) / ((p ^ k : ℕ) : ℂ) ^ ((1 + δ : ℝ) : ℂ)) *
        ((1 - u)⁻¹ ^ 2 * Complex.exp (-((k : ℂ) * (Real.log p : ℂ) * u / (1 - u)))) =
      -c * (singleSourceVonMangoldtR (p ^ k) : ℂ) /
        ((p ^ k : ℕ) : ℂ) ^ (((δ : ℂ) + 1 / (1 - u))) * (1 / (1 - u) ^ 2) := by
    rw [hvm, hexp_split, Complex.exp_neg, one_div, inv_pow, div_mul_eq_div_div]
    ring
  rw [hval] at hhs
  exact hhs.congr_fun fun n => by ring

/-- **`GRH1.7` (Hardened Weil Explicit-Formula Contract Refinement & Anti-Triviality Gate):**
    1. `TrueWeilExplicitFormulaContract Q_weil zeroSum` strictly strengthens `#123`'s
       `WeilExplicitPositivityContract Q_weil` and forces `0 ≤ zeroSum f` on all
       single-source-supported test sequences `f`;
    2. Unlike `#123`'s `WeilExplicitPositivityContract`, any unlinked nonnegative functional
       (such as `singleSourcePrimePowerEnergy N_cut`) FAILS `TrueWeilExplicitFormulaContract`
       against any `zeroSum` that attains a negative value on a single-source-supported `f`
       (formally enforcing `RH-GUARD-06`: positivity of an unlinked diagonal energy never
       implies positivity of the zero sum). -/
theorem trueWeilExplicitFormulaContract_refines_weil_and_bars_unlinked_energy
    {Q_weil zeroSum : (ℕ → ℂ) → ℝ} :
    (TrueWeilExplicitFormulaContract Q_weil zeroSum →
      WeilExplicitPositivityContract Q_weil ∧
      ∀ f : ℕ → ℂ, (∀ n, isSingleSourceFlicker n = false → f n = 0) → 0 ≤ zeroSum f) ∧
    (∀ (N_cut : ℕ) (f : ℕ → ℂ),
      (∀ n, isSingleSourceFlicker n = false → f n = 0) →
      zeroSum f < 0 →
      ¬ TrueWeilExplicitFormulaContract (singleSourcePrimePowerEnergy N_cut) zeroSum) := by
  refine ⟨fun h => ⟨h.2, fun f hf => by rw [← h.1 f hf]; exact h.2 f hf⟩, ?_⟩
  intro N_cut f hf hneg htrue
  have hnn : 0 ≤ zeroSum f := by
    rw [← htrue.1 f hf]
    exact singleSourcePrimePowerEnergy_satisfies_weilPositivityContract N_cut f hf
  linarith

end

#print axioms xiUnitDiskH_origin_and_circle_ray
#print axioms riemannHypothesisTarget_iff_unitDisk_nonzero
#print axioms dirichlet_grh_iff_charUnitDiskH_nonzero
#print axioms singleSourceFlicker_vonMangoldt_jumps_and_logDeriv_bridge
#print axioms resonantPhase_zeta_and_character_continuation
#print axioms assocLaguerre1_generating_and_regulated_primePow_channel
#print axioms trueWeilExplicitFormulaContract_refines_weil_and_bars_unlinked_energy

end ExactFlickerTheorem.RiemannHypothesis.Research.UnitCircleLiLaguerreAndFlickerBridge

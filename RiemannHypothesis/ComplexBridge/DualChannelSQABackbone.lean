module

public import RiemannHypothesis.SingleSourceFlickerAndGaussBurau
public import Topologies.ComplexExtensionTopology
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Mathlib.NumberTheory.EulerProduct.DirichletLSeries

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.DualChannelSQABackbone

@[expose] public section

open ExactSpecies.ExactSpecies_canonicalDefinitions

/-! ## 1. Dual-Channel Euler Factorization, Global Odd Square-Backbone & 14-Species Complex Bundle -/

/-- Local Euler channel `∏_{p ∈ S} (1 - χ(p) p^{-s})^{-1}`. -/
noncomputable def finiteEulerChannel (S : Finset ℕ) (χ : ℕ → ℤ) (s : ℂ) : ℂ :=
  ∏ p ∈ S, (1 - (χ p : ℂ) * (p : ℂ) ^ (-s))⁻¹

/-- Squarefree spine `∏_{p ∈ S} (1 + χ(p) p^{-s})`. -/
noncomputable def squarefreeSpine (S : Finset ℕ) (χ : ℕ → ℤ) (s : ℂ) : ℂ :=
  ∏ p ∈ S, (1 + (χ p : ℂ) * (p : ℂ) ^ (-s))

/-- Shared character-independent square-backbone `∏_{p ∈ S} (1 - p^{-2s})^{-1}`. -/
noncomputable def sharedSQABackbone (S : Finset ℕ) (s : ℂ) : ℂ :=
  ∏ p ∈ S, (1 - (p : ℂ) ^ (-(2 * s)))⁻¹

/-- **Global Odd Square-Backbone `(1 - 2^{-2s}) * ζ(2s)`:**
    Non-vacuous global analytic backbone across `1/2 ≤ Re(s)` (`s ≠ 1/2`). -/
noncomputable def globalOddSquareBackbone (s : ℂ) : ℂ :=
  (1 - (2 : ℂ) ^ (-(2 * s))) * riemannZeta (2 * s)

/-- Masked-phase 14-species complex local formula bundle connecting `#027` to complex Dirichlet factors. -/
noncomputable def complexLocalSpeciesBundle (S : Finset ℕ) (phase : ℕ → ℂ) (s : ℂ) :
    GlobalExactSpeciesFormulaBundle ℂ :=
  let z : ℕ → ℂ := fun p => phase p * (p : ℂ) ^ (-s)
  mkGlobalExactSpeciesFormulas S
    (fun p => z p)
    (fun p => (z p) ^ 2)
    (fun p => (z p) ^ 4 * (1 - (z p) ^ 2)⁻¹)
    (fun p => (z p) ^ 3)
    (fun p => (z p) ^ 5)
    (fun p => (z p) ^ 7 * (1 - (z p) ^ 2)⁻¹)

/-! ## 2. Private Norm Helpers -/

private theorem norm_natCast_cpow_neg_lt_one {p : ℕ} (hp : 2 ≤ p) {s : ℂ} (hs : 0 < s.re) :
    ‖(p : ℂ) ^ (-s)‖ < 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by linarith : 0 < p)
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by linarith : 1 < p)
  rw [Complex.norm_natCast_cpow_of_pos (by linarith : 0 < p), Complex.neg_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg hp_gt1 (by linarith)

private theorem cpow_neg_sq_eq {p : ℕ} (hp : 1 ≤ p) (s : ℂ) :
    ((p : ℂ) ^ (-s)) ^ 2 = (p : ℂ) ^ (-(2 * s)) := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith)
  rw [sq, ← Complex.cpow_add _ _ hp0]
  congr 1
  ring

private theorem one_sub_ne_zero_of_norm_lt_one {w : ℂ} (hw : ‖w‖ < 1) : 1 - w ≠ 0 := by
  intro h0
  have heq : w = 1 := (sub_eq_zero.mp h0).symm
  rw [heq, norm_one] at hw
  linarith

/-! ## 3. Exported Theorems (`#120`) -/

/-- **Pillar C Finite Dual-Channel Factorization & Nonvanishing on `Re(s) > 0`:** -/
theorem dual_channel_sqa_factorization_and_backbone_nonzero
    (S : Finset ℕ) (χ : ℕ → ℤ) {s : ℂ}
    (hS : ∀ p ∈ S, Nat.Prime p ∧ (χ p = 1 ∨ χ p = -1))
    (hs : 0 < s.re) :
    finiteEulerChannel S χ s = squarefreeSpine S χ s * sharedSQABackbone S s ∧
    sharedSQABackbone S s ≠ 0 := by
  have hterm : ∀ p ∈ S,
      (1 - (χ p : ℂ) * (p : ℂ) ^ (-s))⁻¹ =
        (1 + (χ p : ℂ) * (p : ℂ) ^ (-s)) * (1 - (p : ℂ) ^ (-(2 * s)))⁻¹ ∧
      (1 - (p : ℂ) ^ (-(2 * s)))⁻¹ ≠ 0 := by
    intro p hp
    obtain ⟨hpr, hchi⟩ := hS p hp
    have hz_lt : ‖(p : ℂ) ^ (-s)‖ < 1 := norm_natCast_cpow_neg_lt_one hpr.two_le hs
    have hchi_sq : (χ p : ℂ) ^ 2 = 1 := by
      rcases hchi with h1 | hm1
      · rw [h1]; norm_num
      · rw [hm1]; norm_num
    have hchi_norm : ‖(χ p : ℂ)‖ = 1 := by
      rcases hchi with h1 | hm1
      · rw [h1]; simp
      · rw [hm1]; simp
    have hw_lt : ‖(χ p : ℂ) * (p : ℂ) ^ (-s)‖ < 1 := by
      rw [norm_mul, hchi_norm, one_mul]; exact hz_lt
    have hsq_eq : ((χ p : ℂ) * (p : ℂ) ^ (-s)) ^ 2 = (p : ℂ) ^ (-(2 * s)) := by
      rw [mul_pow, hchi_sq, one_mul, cpow_neg_sq_eq hpr.pos s]
    have h2_lt : ‖(p : ℂ) ^ (-(2 * s))‖ < 1 := by
      rw [← hsq_eq, norm_pow]
      nlinarith [norm_nonneg ((χ p : ℂ) * (p : ℂ) ^ (-s))]
    have h1_ne : 1 - (χ p : ℂ) * (p : ℂ) ^ (-s) ≠ 0 := one_sub_ne_zero_of_norm_lt_one hw_lt
    have h2_ne : 1 - (p : ℂ) ^ (-(2 * s)) ≠ 0 := one_sub_ne_zero_of_norm_lt_one h2_lt
    refine ⟨?_, inv_ne_zero h2_ne⟩
    have hprod :
        (1 - (χ p : ℂ) * (p : ℂ) ^ (-s)) * (1 + (χ p : ℂ) * (p : ℂ) ^ (-s)) =
          1 - (p : ℂ) ^ (-(2 * s)) := by
      rw [← hsq_eq]; ring
    have h1p_ne : 1 + (χ p : ℂ) * (p : ℂ) ^ (-s) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hprod; exact h2_ne hprod.symm
    rw [inv_eq_iff_eq_inv, mul_inv, inv_inv, ← hprod, mul_comm (1 - _), inv_mul_cancel_left₀ h1p_ne]
  constructor
  · unfold finiteEulerChannel squarefreeSpine sharedSQABackbone
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun p hp => (hterm p hp).1
  · unfold sharedSQABackbone
    rw [Finset.prod_ne_zero_iff]
    exact fun p hp => (hterm p hp).2

/-- **Non-Vacuous Pole-Free Global Odd Square-Backbone Zero Isolation (`1/2 ≤ Re(s)`, `s ≠ 1/2`):**
    The explicit `(hs_ne : s ≠ (1 / 2 : ℂ))` guard ensures `2 * s ≠ 1` so we stay strictly off the pole
    of `ζ(2s)` and never rely on Mathlib's junk value at `1`. -/
theorem globalOddSquareBackbone_ne_zero_and_zero_isolation
    {s L_val H_factor : ℂ} (hs : (1 / 2 : ℝ) ≤ s.re) (hs_ne : s ≠ (1 / 2 : ℂ))
    (h_fac : L_val = H_factor * globalOddSquareBackbone s) :
    globalOddSquareBackbone s ≠ 0 ∧ (L_val = 0 ↔ H_factor = 0) := by
  have h2re : (1 : ℝ) ≤ (2 * s).re := by
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
    linarith
  have h2ne1 : (2 * s : ℂ) ≠ 1 := by
    intro h
    apply hs_ne
    calc s = (2 * s) / 2 := by ring
      _ = 1 / 2 := by rw [h]
  have hzeta_ne : riemannZeta (2 * s) ≠ 0 := by
    have h1 := DirichletCharacter.LFunction_ne_zero_of_one_le_re (χ := (1 : DirichletCharacter ℂ 1))
      (Or.inr h2ne1) h2re
    simpa [DirichletCharacter.LFunction_modOne_eq] using h1
  have h2_norm : ‖(2 : ℂ) ^ (-(2 * s))‖ < 1 := by
    have h2pos : (0 : ℝ) < (2 : ℝ) := by norm_num
    have h2_eq : (2 : ℂ) = ((2 : ℕ) : ℂ) := by norm_num
    rw [h2_eq, Complex.norm_natCast_cpow_of_pos (by norm_num : 0 < 2), Complex.neg_re]
    have hneg : -(2 * s).re < 0 := by linarith
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < (2 : ℕ)) hneg
  have hpre_ne : 1 - (2 : ℂ) ^ (-(2 * s)) ≠ 0 := one_sub_ne_zero_of_norm_lt_one h2_norm
  have hbb_ne : globalOddSquareBackbone s ≠ 0 := mul_ne_zero hpre_ne hzeta_ne
  refine ⟨hbb_ne, ?_⟩
  rw [h_fac, mul_eq_zero]
  exact ⟨fun h => h.elim id (fun hb => absurd hb hbb_ne), Or.inl⟩

/-- **14-Species Complex Euler Product `H_P * H_Q` Decoupling (`Step233`/`Step234` ↔ `#027`):** -/
theorem complexLocalSpeciesBundle_decouples_HP_HQ
    (S : Finset ℕ) (phase : ℕ → ℂ) {s : ℂ}
    (hS : ∀ p ∈ S, Nat.Prime p)
    (h_unit : ∀ p ∈ S, ‖phase p‖ ≤ 1)
    (hs : 0 < s.re) :
    let B := complexLocalSpeciesBundle S phase s
    B.H_PQC = B.H_P * B.H_Q := by
  dsimp only [complexLocalSpeciesBundle]
  refine (master_fourteen_species_partition_and_HP_HQ_decoupling S _ _ _ _ _ _).2 fun p hp => ?_
  set z : ℂ := phase p * (p : ℂ) ^ (-s)
  have hz_lt : ‖z‖ < 1 := by
    have h1 := norm_natCast_cpow_neg_lt_one (hS p hp).two_le hs
    have h2 := h_unit p hp
    calc ‖z‖ = ‖phase p‖ * ‖(p : ℂ) ^ (-s)‖ := norm_mul _ _
      _ ≤ 1 * ‖(p : ℂ) ^ (-s)‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      _ < 1 := by linarith
  have hz2_lt : ‖z ^ 2‖ < 1 := by
    rw [norm_pow]; nlinarith [norm_nonneg z]
  have hden : 1 - z ^ 2 ≠ 0 := one_sub_ne_zero_of_norm_lt_one hz2_lt
  field_simp [hden]
  ring

/-- **Frequency-Domain Separation (`RH-GUARD-05` — Critical-Line Even/Odd Phasor Split):** -/
theorem phasor_sq_critical_line_even_odd_split {p : ℕ} (hp : 2 ≤ p) (t : ℝ) :
    let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
    ‖(p : ℂ) ^ (-(2 * s))‖ = (p : ℝ)⁻¹ ∧
    ((p : ℂ) ^ (-(2 * s))).re = (p : ℝ)⁻¹ * Real.cos (2 * t * Real.log p) ∧
    ((p : ℂ) ^ (-(2 * s))).im = -(p : ℝ)⁻¹ * Real.sin (2 * t * Real.log p) := by
  dsimp only
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by linarith : 0 < p)
  have hp_ne0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith)
  have hlog : Complex.log (p : ℂ) = ((Real.log (p : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log hp_pos.le]
  have hval :
      (p : ℂ) ^ (-(2 * ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))) =
        (((p : ℝ)⁻¹ * Real.cos (2 * t * Real.log (p : ℝ)) : ℝ) : ℂ) +
          ((-(p : ℝ)⁻¹ * Real.sin (2 * t * Real.log (p : ℝ)) : ℝ) : ℂ) * Complex.I := by
    rw [Complex.cpow_def_of_ne_zero hp_ne0, hlog]
    have hexp_arg :
        ((Real.log (p : ℝ) : ℝ) : ℂ) * -(2 * ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) =
          ((-Real.log (p : ℝ) : ℝ) : ℂ) + ((-(2 * t * Real.log (p : ℝ)) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hexp_arg, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_neg, Real.exp_log hp_pos,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [Complex.norm_natCast_cpow_of_pos (by linarith : 0 < p)]
    have hre : (-(2 * ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))).re = -1 := by simp
    rw [hre, Real.rpow_neg_one]
  · rw [congrArg Complex.re hval]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  · rw [congrArg Complex.im hval]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring

/-- Concrete real von Mangoldt weight on `#119`'s discrete single-source flicker carrier (`n = p^k`, `Λ(n) = log p`). -/
noncomputable def singleSourceVonMangoldtR (n : ℕ) : ℝ :=
  if SingleSourceFlickerAndGaussBurau.isSingleSourceFlicker n then Real.log (n.minFac : ℝ) else 0

/-- Concrete finite-cutoff Hermitian prime-power diagonal energy wired to `#119`'s `isSingleSourceFlicker`. -/
noncomputable def singleSourcePrimePowerEnergy (N_cut : ℕ) (f : ℕ → ℂ) : ℝ :=
  ∑ n ∈ Finset.Icc 2 N_cut, singleSourceVonMangoldtR n * Complex.normSq (f n)

/-- **Single-Source Support Invariance & Unconditional Non-Negativity of `singleSourcePrimePowerEnergy`:** -/
theorem singleSourcePrimePowerEnergy_support_and_nonneg (N_cut : ℕ) (f : ℕ → ℂ) :
    singleSourcePrimePowerEnergy N_cut
      (fun n => if SingleSourceFlickerAndGaussBurau.isSingleSourceFlicker n then f n else 0) =
      singleSourcePrimePowerEnergy N_cut f ∧
    0 ≤ singleSourcePrimePowerEnergy N_cut f := by
  refine ⟨?_, ?_⟩
  · unfold singleSourcePrimePowerEnergy singleSourceVonMangoldtR
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hs : SingleSourceFlickerAndGaussBurau.isSingleSourceFlicker n = true <;> simp [hs]
  · unfold singleSourcePrimePowerEnergy singleSourceVonMangoldtR
    refine Finset.sum_nonneg fun n hn => ?_
    have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
    have hmin : (1 : ℝ) ≤ (n.minFac : ℝ) := by
      have hp : 2 ≤ n.minFac := (Nat.minFac_prime (by linarith)).two_le
      exact_mod_cast (by linarith : 1 ≤ n.minFac)
    by_cases hs : SingleSourceFlickerAndGaussBurau.isSingleSourceFlicker n = true
    · simp only [hs, ↓reduceIte]; exact mul_nonneg (Real.log_nonneg hmin) (Complex.normSq_nonneg _)
    · simp [hs]

end

end ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.DualChannelSQABackbone

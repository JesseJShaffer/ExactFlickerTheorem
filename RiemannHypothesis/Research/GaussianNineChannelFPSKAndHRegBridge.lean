module

public import RiemannHypothesis.ComplexBridge.ComplexFullFTDMAndAllPseudoSpeciesBridge
public import RiemannHypothesis.ComplexBridge.DualChannelSQABackbone
public import RiemannHypothesis.Research.ImaginaryQuarterTurnEulerAndBiasBridge
public import RiemannHypothesis.Research.ImaginaryNativeOmegaAndFlatteningBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.GaussianNineChannelFPSKAndHRegBridge

@[expose] public section

open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.Topologies.Domains.SignedIntegerDomains
open ExactFlickerTheorem.Topologies.ComplexExtensionTopology
open ExactFlickerTheorem.ExactSpecies.PseudoExactSpeciesDefinitions (PseudoSpecies9)
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ComplexFullFTDMAndAllPseudoSpeciesBridge
  (ComplexPseudoSpecies9Bundle)
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.DualChannelSQABackbone
  (finiteEulerChannel squarefreeSpine sharedSQABackbone)
open ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryModularSignatureAndSpeciesBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.GaussianSpeciesRSCAndHNFBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryLPFGPFOwnershipRulesBridge
  (ig_lpf_guard1_norm5_conjugate_tie_breaking)

/-!
# Lane C (`#15`): 2D Gaussian 9-Channel FPSK Lift, `H_reg(s)` (`V4-GUARD-2`) & Hecke `ψ_k` Dual (`C5-GUARD-1`)
1. **2D Gaussian Prime-ID Lift of `#158`:** `gaussianLocalPseudoSpeciesBundle` over `S : Finset GaussInt`
   with `U(1)` twists `θ`, 9-channel sum equality on `1 < s.re`, & norm-25 conjugate-twist separation.
2. **Convergent Nonvanishing `H_reg(s)` (`V4-GUARD-2`):** `‖hRegLogLocal z‖ ≤ 2 * ‖z‖^2` (`‖z‖ ≤ 1/2`),
   `Multipliable` / `H_reg(s) ≠ 0` on `1/2 < s.re`, and `(1 - I * z)⁻¹ = (1 - z)^(-I) * hRegLocal z`.
3. **`DualChannelSQABackbone` Character Support & Analytic Hecke `ψ_k` Dual (`C5-GUARD-1`):**
   support-filtered identity, conductor excess `1/(p² - 1)` (`1/3, 1/8, 1/528`), `ψ_k` conjugate separation,
   lattice harmonic reality, functional symmetry & conditional positivity, and `C5-GUARD-1` witness.
-/

-- ============================================================================
-- SECTION 1: 2D GAUSSIAN PRIME-ID LIFT OF `#158` 9-CHANNEL BUNDLE
-- ============================================================================

instance : Fintype PseudoSpecies9 where
  elems := { .PS_UNIT, .PS_PA, .PS_PB, .PS_SQ, .PS_C, .PS_P_SQ, .PS_P_C, .PS_SQ_C, .PS_P_SQ_C }
  complete c := by cases c <;> simp

/-- Extracts the complex channel value of `c : PseudoSpecies9` from `ComplexPseudoSpecies9Bundle`. -/
def pseudoSpecies9ChannelValue (B : ComplexPseudoSpecies9Bundle) : PseudoSpecies9 → ℂ
  | .PS_UNIT => B.psUnit | .PS_PA => B.psPA | .PS_PB => B.psPB | .PS_SQ => B.psSQ
  | .PS_C => B.psC | .PS_P_SQ => B.psPSQ | .PS_P_C => B.psPC
  | .PS_SQ_C => B.psSQC | .PS_P_SQ_C => B.psPSQC

/-- 2D Gaussian prime-ID lift of `#158`'s `complexLocalPseudoSpeciesBundle`. -/
noncomputable def gaussianLocalPseudoSpeciesBundle
    (S : Finset GaussInt) (θ : GaussInt → ℂ) (s : ℂ) : ComplexPseudoSpecies9Bundle :=
  let z : GaussInt → ℂ := fun π => θ π * ((gaussNormSq π : ℝ) : ℂ) ^ (-s)
  let L := z; let Q : GaussInt → ℂ := fun π => (z π) ^ 2 * (1 - (z π) ^ 2)⁻¹
  let C0 : GaussInt → ℂ := fun π => (z π) ^ 3; let SC : GaussInt → ℂ := fun π => (z π) ^ 5 * (1 - (z π) ^ 2)⁻¹
  let H_L := ∏ π ∈ S, (1 + L π); let H_Q := ∏ π ∈ S, (1 + Q π); let H_C0 := ∏ π ∈ S, (1 + C0 π)
  let H_LQ := ∏ π ∈ S, (1 + L π + Q π); let H_LC := ∏ π ∈ S, (1 + L π + C0 π)
  let H_QC := ∏ π ∈ S, (1 + Q π + C0 π + SC π); let H_all := ∏ π ∈ S, (1 + L π + Q π + C0 π + SC π)
  let psPA := ∑ π ∈ S, L π
  { psUnit := 1, psPA := psPA, psPB := H_L - 1 - psPA, psSQ := H_Q - 1, psC := H_C0 - 1
    psPSQ := H_LQ - H_L - H_Q + 1, psPC := H_LC - H_L - H_C0 + 1, psSQC := H_QC - H_Q - H_C0 + 1
    psPSQC := H_all - H_LQ - H_LC - H_QC + H_L + H_Q + H_C0 - 1, totalEuler := H_all
    modelAEuler := fun r => ∏ π ∈ S, (1 + r * z π) * (1 - r * (z π) ^ 2)⁻¹
    modelBEuler := fun r => let E_r := ∏ π ∈ S, (1 + r * z π)
      let Z_ker := ∏ π ∈ S, (1 - (z π) ^ 2)⁻¹ * (1 + r * z π); E_r + r * (Z_ker - E_r) }

private lemma norm_gaussNormSq_cpow_neg_eq {π : GaussInt} (hπ : 2 ≤ gaussNormSq π) (s : ℂ) :
    ‖((gaussNormSq π : ℝ) : ℂ) ^ (-s)‖ = (gaussNormSq π : ℝ) ^ (-s.re) := by
  have hpos : 0 < (gaussNormSq π).toNat := Int.lt_toNat.mpr (by norm_num; linarith)
  have ht : ((gaussNormSq π).toNat : ℤ) = gaussNormSq π := Int.toNat_of_nonneg (by linarith)
  rw [show ((gaussNormSq π : ℝ) : ℂ) = (((gaussNormSq π).toNat : ℕ) : ℂ) by rw [← ht]; push_cast; rfl,
    Complex.norm_natCast_cpow_of_pos hpos, Complex.neg_re,
    show ((gaussNormSq π).toNat : ℝ) = (gaussNormSq π : ℝ) by rw [← ht]; push_cast; rfl]

private lemma norm_gaussNormSq_cpow_neg_lt_one {π : GaussInt} (hπ : 2 ≤ gaussNormSq π)
    {s : ℂ} (hs : 0 < s.re) : ‖((gaussNormSq π : ℝ) : ℂ) ^ (-s)‖ < 1 := by
  rw [norm_gaussNormSq_cpow_neg_eq hπ s]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (by linarith : (1 : ℤ) < gaussNormSq π)) (by linarith)

private lemma one_sub_ne_zero_of_norm_lt_one {w : ℂ} (hw : ‖w‖ < 1) : 1 - w ≠ 0 := fun h0 => by
  have heq : w = 1 := (sub_eq_zero.mp h0).symm; rw [heq, norm_one] at hw; linarith

private lemma pseudoSpecies9_sum_eq (B : ComplexPseudoSpecies9Bundle) :
    (∑ c : PseudoSpecies9, pseudoSpecies9ChannelValue B c) =
      B.psUnit + B.psPA + B.psPB + B.psSQ + B.psC + B.psPSQ + B.psPC + B.psSQC + B.psPSQC := by
  change (∑ c ∈ ({ .PS_UNIT, .PS_PA, .PS_PB, .PS_SQ, .PS_C,
      .PS_P_SQ, .PS_P_C, .PS_SQ_C, .PS_P_SQ_C } : Finset PseudoSpecies9),
      pseudoSpecies9ChannelValue B c) = _
  rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
  simp only [pseudoSpecies9ChannelValue]; ring

/-- Exact 9-channel partition & Gaussian Euler product equality on `0 < s.re`. -/
theorem gaussianLocalPseudoSpeciesBundle_nine_sum_eq_total_of_pos_re
    (S : Finset GaussInt) (θ : GaussInt → ℂ) {s : ℂ}
    (hS : ∀ π ∈ S, isGaussPrimaryPrime π) (hθ : ∀ π ∈ S, ‖θ π‖ = 1) (hs : 0 < s.re) :
    let B := gaussianLocalPseudoSpeciesBundle S θ s
    (∑ c : PseudoSpecies9, pseudoSpecies9ChannelValue B c) = B.totalEuler ∧
    B.totalEuler = ∏ π ∈ S, (1 - θ π * ((gaussNormSq π : ℝ) : ℂ) ^ (-s))⁻¹ := by
  dsimp only [gaussianLocalPseudoSpeciesBundle]
  refine ⟨(pseudoSpecies9_sum_eq _).trans (by dsimp only; ring), Finset.prod_congr rfl fun π hπ => ?_⟩
  set w : ℂ := θ π * ((gaussNormSq π : ℝ) : ℂ) ^ (-s)
  have hw_lt : ‖w‖ < 1 := by rw [norm_mul, hθ π hπ, one_mul]; exact norm_gaussNormSq_cpow_neg_lt_one (hS π hπ).2.1 hs
  have h1 := one_sub_ne_zero_of_norm_lt_one hw_lt
  have h2 := one_sub_ne_zero_of_norm_lt_one (by rw [norm_pow]; nlinarith [norm_nonneg w] : ‖w ^ 2‖ < 1)
  field_simp [h1, h2]; ring

/-- **2D Gaussian Prime-ID 9-Channel Euler Sum (`1 < s.re`):** -/
theorem gaussianLocalPseudoSpeciesBundle_nine_sum_eq_total
    (S : Finset GaussInt) (θ : GaussInt → ℂ) {s : ℂ}
    (hS : ∀ π ∈ S, isGaussPrimaryPrime π) (hθ : ∀ π ∈ S, ‖θ π‖ = 1) (hs : 1 < s.re) :
    let B := gaussianLocalPseudoSpeciesBundle S θ s
    (∑ c : PseudoSpecies9, pseudoSpecies9ChannelValue B c) = B.totalEuler ∧
    B.totalEuler = ∏ π ∈ S, (1 - θ π * ((gaussNormSq π : ℝ) : ℂ) ^ (-s))⁻¹ :=
  gaussianLocalPseudoSpeciesBundle_nine_sum_eq_total_of_pos_re S θ hS hθ (zero_lt_one.trans hs)

/-- **Norm-25 Conjugate-Twist Separation (`θ ⟨1,2⟩ = 1`, `θ ⟨2,1⟩ = I`):** -/
theorem gaussianLocalPseudoSpeciesBundle_norm25_conjugate_twist_separation
    (θ : GaussInt → ℂ) (h12 : θ ⟨1, 2⟩ = 1) (h21 : θ ⟨2, 1⟩ = Complex.I) {s : ℂ} (hs : 0 < s.re) :
    let S₅ : Finset GaussInt := {⟨1, 2⟩, ⟨2, 1⟩}
    let B := gaussianLocalPseudoSpeciesBundle S₅ θ s
    (⟨1, 2⟩ : GaussInt) ≠ ⟨2, 1⟩ ∧ isGaussPrimaryPrime ⟨1, 2⟩ ∧ isGaussPrimaryPrime ⟨2, 1⟩ ∧
    gaussNormSq ⟨1, 2⟩ = 5 ∧ gaussNormSq ⟨2, 1⟩ = 5 ∧
    θ ⟨1, 2⟩ * θ ⟨2, 1⟩ = Complex.I ∧ θ ⟨1, 2⟩ ^ 2 + θ ⟨2, 1⟩ ^ 2 = 0 ∧
    B.psPB = Complex.I * (25 : ℂ) ^ (-s) ∧ B.psSQ = (625 : ℂ) ^ (-s) * (1 - (625 : ℂ) ^ (-s))⁻¹ := by
  have hne : (⟨1, 2⟩ : GaussInt) ≠ ⟨2, 1⟩ := fun h => by have hr := congrArg GaussInt.re h; norm_num at hr
  obtain ⟨hn12, hn21, hp12, hp21, _⟩ := ig_lpf_guard1_norm5_conjugate_tie_breaking
  have h25 : (5 : ℂ) ^ (-s) * (5 : ℂ) ^ (-s) = (25 : ℂ) ^ (-s) := by rw [← Complex.ofNat_mul_cpow]; norm_num
  have h625 : ((25 : ℂ) ^ (-s)) ^ 2 = (625 : ℂ) ^ (-s) := by rw [sq, ← Complex.ofNat_mul_cpow]; norm_num
  have hu_lt : ‖(25 : ℂ) ^ (-s)‖ < 1 := by
    rw [show (25 : ℂ) = ((25 : ℕ) : ℂ) by norm_num, Complex.norm_natCast_cpow_of_pos (by norm_num), Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < (25 : ℕ)) (by linarith)
  have h1m := one_sub_ne_zero_of_norm_lt_one hu_lt
  have h1p := one_sub_ne_zero_of_norm_lt_one (by rwa [norm_neg] : ‖-((25 : ℂ) ^ (-s))‖ < 1)
  have h1m2 := one_sub_ne_zero_of_norm_lt_one (by rw [norm_pow]; nlinarith [norm_nonneg ((25 : ℂ) ^ (-s))] : ‖((25 : ℂ) ^ (-s)) ^ 2‖ < 1)
  refine ⟨hne, hp12, hp21, hn12, hn21, by rw [h12, h21, one_mul],
    by rw [h12, h21, one_pow, Complex.I_sq]; ring, ?_, ?_⟩
  · dsimp only [gaussianLocalPseudoSpeciesBundle]
    rw [Finset.prod_pair hne, Finset.sum_pair hne, hn12, hn21, h12, h21]; push_cast
    rw [show (1 + 1 * (5 : ℂ) ^ (-s)) * (1 + Complex.I * (5 : ℂ) ^ (-s)) - 1 -
      (1 * (5 : ℂ) ^ (-s) + Complex.I * (5 : ℂ) ^ (-s)) = Complex.I * ((5 : ℂ) ^ (-s) * (5 : ℂ) ^ (-s)) by ring, h25]
  · dsimp only [gaussianLocalPseudoSpeciesBundle]
    rw [Finset.prod_pair hne, hn12, hn21, h12, h21]; push_cast
    rw [show (1 * (5 : ℂ) ^ (-s)) ^ 2 = (25 : ℂ) ^ (-s) by rw [one_mul, sq, h25],
      show (Complex.I * (5 : ℂ) ^ (-s)) ^ 2 = -((25 : ℂ) ^ (-s)) by rw [mul_pow, Complex.I_sq, sq, h25]; ring, ← h625]
    field_simp [h1m, h1p, h1m2]; ring

private lemma local_euler_model_factor_eq {π : GaussInt} {θ : GaussInt → ℂ} {s : ℂ}
    (hπ : isGaussPrimaryPrime π) (hθ : ‖θ π‖ = 1) (hs : 0 < s.re) :
    let w : ℂ := θ π * ((gaussNormSq π : ℝ) : ℂ) ^ (-s)
    (1 + w) * (1 - w ^ 2)⁻¹ = (1 - w)⁻¹ := by
  set w : ℂ := θ π * ((gaussNormSq π : ℝ) : ℂ) ^ (-s)
  have hw_lt : ‖w‖ < 1 := by rw [norm_mul, hθ, one_mul]; exact norm_gaussNormSq_cpow_neg_lt_one hπ.2.1 hs
  field_simp [one_sub_ne_zero_of_norm_lt_one hw_lt, one_sub_ne_zero_of_norm_lt_one (by rw [norm_pow]; nlinarith [norm_nonneg w] : ‖w ^ 2‖ < 1)]; ring

/-- Exact `Model A` and `Model B` agreement with `totalEuler` at `r = 1` on `0 < s.re`. -/
theorem gaussianLocalPseudoSpeciesBundle_modelAB_at_one (S : Finset GaussInt) (θ : GaussInt → ℂ) {s : ℂ}
    (hS : ∀ π ∈ S, isGaussPrimaryPrime π) (hθ : ∀ π ∈ S, ‖θ π‖ = 1) (hs : 0 < s.re) :
    let B := gaussianLocalPseudoSpeciesBundle S θ s; B.modelAEuler 1 = B.totalEuler ∧ B.modelBEuler 1 = B.totalEuler := by
  have htot := (gaussianLocalPseudoSpeciesBundle_nine_sum_eq_total_of_pos_re S θ hS hθ hs).2
  dsimp only [gaussianLocalPseudoSpeciesBundle] at htot ⊢; rw [htot]; simp only [one_mul]
  refine ⟨Finset.prod_congr rfl fun π hπ => local_euler_model_factor_eq (hS π hπ) (hθ π hπ) hs, ?_⟩
  rw [show ∀ a b : ℂ, a + (b - a) = b by intros; ring]
  exact Finset.prod_congr rfl fun π hπ => by rw [mul_comm]; exact local_euler_model_factor_eq (hS π hπ) (hθ π hπ) hs

/-- Exact `Model B` mixed-term cancellation at `r = -1` and `EvenΩ` squarefree projection. -/
theorem gaussianLocalPseudoSpeciesBundle_modelB_evenOmega_cancel (S : Finset GaussInt) (θ : GaussInt → ℂ) {s : ℂ}
    (hS : ∀ π ∈ S, isGaussPrimaryPrime π) (hθ : ∀ π ∈ S, ‖θ π‖ = 1) (hs : 0 < s.re) :
    let z : GaussInt → ℂ := fun π => θ π * ((gaussNormSq π : ℝ) : ℂ) ^ (-s)
    let B_pos := gaussianLocalPseudoSpeciesBundle S θ s; let B_neg := gaussianLocalPseudoSpeciesBundle S (fun π => -θ π) s
    B_pos.totalEuler + B_neg.modelBEuler (-1) = 2 * ∏ π ∈ S, (1 + z π) ∧ B_neg.totalEuler + B_pos.modelBEuler (-1) = 2 * ∏ π ∈ S, (1 - z π) ∧
    (B_pos.totalEuler + B_neg.totalEuler) / 2 + (B_pos.modelBEuler (-1) + B_neg.modelBEuler (-1)) / 2 = (∏ π ∈ S, (1 + z π)) + (∏ π ∈ S, (1 - z π)) := by
  have hmix : ∀ (θ' : GaussInt → ℂ), (∀ π ∈ S, ‖θ' π‖ = 1) → (gaussianLocalPseudoSpeciesBundle S θ' s).totalEuler +
      (gaussianLocalPseudoSpeciesBundle S (fun π => -θ' π) s).modelBEuler (-1) = 2 * ∏ π ∈ S, (1 + θ' π * ((gaussNormSq π : ℝ) : ℂ) ^ (-s)) := fun θ' hθ' => by
    have htot := (gaussianLocalPseudoSpeciesBundle_nine_sum_eq_total_of_pos_re S θ' hS hθ' hs).2
    dsimp only [gaussianLocalPseudoSpeciesBundle] at htot ⊢; rw [htot]
    have hE : ∏ π ∈ S, (1 + (-1 : ℂ) * (-θ' π * ((gaussNormSq π : ℝ) : ℂ) ^ (-s))) = ∏ π ∈ S, (1 + θ' π * ((gaussNormSq π : ℝ) : ℂ) ^ (-s)) := Finset.prod_congr rfl fun π _ => by ring
    have hZ : ∏ π ∈ S, (1 - (-θ' π * ((gaussNormSq π : ℝ) : ℂ) ^ (-s)) ^ 2)⁻¹ * (1 + (-1 : ℂ) * (-θ' π * ((gaussNormSq π : ℝ) : ℂ) ^ (-s))) =
        ∏ π ∈ S, (1 - θ' π * ((gaussNormSq π : ℝ) : ℂ) ^ (-s))⁻¹ := Finset.prod_congr rfl fun π hπ => by
      rw [show (-θ' π * ((gaussNormSq π : ℝ) : ℂ) ^ (-s)) ^ 2 = (θ' π * ((gaussNormSq π : ℝ) : ℂ) ^ (-s)) ^ 2 by ring,
        show 1 + (-1 : ℂ) * (-θ' π * ((gaussNormSq π : ℝ) : ℂ) ^ (-s)) = 1 + θ' π * ((gaussNormSq π : ℝ) : ℂ) ^ (-s) by ring, mul_comm]
      exact local_euler_model_factor_eq (hS π hπ) (hθ' π hπ) hs
    rw [hE, hZ]; ring
  have h1 := hmix θ hθ
  have h2 : (gaussianLocalPseudoSpeciesBundle S (fun π => -θ π) s).totalEuler + (gaussianLocalPseudoSpeciesBundle S θ s).modelBEuler (-1) =
      2 * ∏ π ∈ S, (1 - θ π * ((gaussNormSq π : ℝ) : ℂ) ^ (-s)) := by
    have h2' := hmix (fun π => -θ π) fun π hπ => by rw [norm_neg]; exact hθ π hπ
    simp only [neg_neg] at h2'; exact h2'.trans (congrArg (2 * ·) (Finset.prod_congr rfl fun π _ => by ring))
  exact ⟨h1, h2, by dsimp only; rw [show ∀ a b c d : ℂ, (a + b) / 2 + (c + d) / 2 = ((a + d) + (b + c)) / 2 by intros; ring, h1, h2]; ring⟩

-- ============================================================================
-- SECTION 2: CONVERGENT NONVANISHING EULER FACTOR `H_reg(s)` (`V4-GUARD-2`)
-- ============================================================================

/-- Local regularizing Euler factor `((1 - z)^I) / (1 - I * z)` matching `V4-GUARD-2`. -/
noncomputable def hRegLocal (z : ℂ) : ℂ := (1 - z) ^ Complex.I / (1 - Complex.I * z)

/-- Local logarithm of `hRegLocal z` with first-order `-I * z` cancellation. -/
noncomputable def hRegLogLocal (z : ℂ) : ℂ := Complex.log (1 - z) * Complex.I - Complex.log (1 - Complex.I * z)

/-- Local factorization `(1 - I * z)⁻¹ = (1 - z)^(-I) * hRegLocal z` on `‖z‖ < 1`. -/
theorem hRegLocal_factorization {z : ℂ} (hz : ‖z‖ < 1) :
    (1 - Complex.I * z)⁻¹ = (1 - z) ^ (-Complex.I) * hRegLocal z := by
  have hcp_ne : (1 - z) ^ Complex.I ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl (one_sub_ne_zero_of_norm_lt_one hz))
  unfold hRegLocal; rw [Complex.cpow_neg, div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hcp_ne, one_mul]

/-- Exact exponential identity `exp (hRegLogLocal z) = hRegLocal z` on `‖z‖ < 1`. -/
theorem hRegLocal_eq_exp_hRegLogLocal {z : ℂ} (hz : ‖z‖ < 1) : Complex.exp (hRegLogLocal z) = hRegLocal z := by
  have h1z := one_sub_ne_zero_of_norm_lt_one hz
  have h1Iz := one_sub_ne_zero_of_norm_lt_one (by rwa [norm_mul, Complex.norm_I, one_mul] : ‖Complex.I * z‖ < 1)
  unfold hRegLogLocal hRegLocal
  rw [sub_eq_add_neg, Complex.exp_add, Complex.exp_neg, Complex.exp_log h1Iz,
    ← Complex.cpow_def_of_ne_zero h1z Complex.I, div_eq_mul_inv]

private lemma norm_hRegLogLocal_le_of_le {z : ℂ} {r : ℝ} (hr : r < 1) (hz : ‖z‖ ≤ r) :
    ‖hRegLogLocal z‖ ≤ (1 - r)⁻¹ * ‖z‖ ^ 2 := by
  have h1 : ‖Complex.log (1 + (-z)) - (-z)‖ ≤ ‖z‖ ^ 2 * (1 - ‖z‖)⁻¹ / 2 := by
    have h := Complex.norm_log_one_add_sub_self_le (by rw [norm_neg]; exact lt_of_le_of_lt hz hr); rwa [norm_neg] at h
  have h2 : ‖Complex.log (1 + (-Complex.I * z)) - (-Complex.I * z)‖ ≤ ‖z‖ ^ 2 * (1 - ‖z‖)⁻¹ / 2 := by
    have hn : ‖-Complex.I * z‖ = ‖z‖ := by rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
    have h := Complex.norm_log_one_add_sub_self_le (hn.symm ▸ lt_of_le_of_lt hz hr); rwa [hn] at h
  have hmul_le : ‖z‖ ^ 2 * (1 - ‖z‖)⁻¹ / 2 ≤ ‖z‖ ^ 2 * (1 - r)⁻¹ / 2 := by
    have := inv_anti₀ (sub_pos.mpr hr) (sub_le_sub_left hz 1); gcongr
  rw [show hRegLogLocal z = (Complex.log (1 + (-z)) - (-z)) * Complex.I -
      (Complex.log (1 + (-Complex.I * z)) - (-Complex.I * z)) by
    unfold hRegLogLocal; rw [show (1 : ℂ) + -z = 1 - z by ring,
      show (1 : ℂ) + -Complex.I * z = 1 - Complex.I * z by ring]; ring]
  calc _ ≤ ‖(Complex.log (1 + (-z)) - (-z)) * Complex.I‖ + ‖Complex.log (1 + (-Complex.I * z)) - (-Complex.I * z)‖ := norm_sub_le _ _
    _ = ‖Complex.log (1 + (-z)) - (-z)‖ + ‖Complex.log (1 + (-Complex.I * z)) - (-Complex.I * z)‖ := by rw [norm_mul, Complex.norm_I, mul_one]
    _ ≤ ‖z‖ ^ 2 * (1 - r)⁻¹ / 2 + ‖z‖ ^ 2 * (1 - r)⁻¹ / 2 := add_le_add (h1.trans hmul_le) (h2.trans hmul_le)
    _ = (1 - r)⁻¹ * ‖z‖ ^ 2 := by ring

/-- **Local Quadratic Log Bound (`V4-GUARD-2`):** for `‖z‖ ≤ 1 / 2`, `‖hRegLogLocal z‖ ≤ 2 * ‖z‖^2`. -/
theorem norm_hRegLogLocal_le_half {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) : ‖hRegLogLocal z‖ ≤ 2 * ‖z‖ ^ 2 := by
  have h := norm_hRegLogLocal_le_of_le (by norm_num : (1 / 2 : ℝ) < 1) hz; norm_num at h; exact h

private lemma summable_gaussPrime_normSq_rpow {σ : ℝ} (hσ : 1 / 2 < σ) :
    Summable (fun π : {π : GaussInt // isGaussPrimaryPrime π} => (gaussNormSq π.1 : ℝ) ^ (-2 * σ)) := by
  let g : ℕ → ℝ := fun m => if m = 0 then 0 else ((m : ℝ) + 1) * (m : ℝ) ^ (-4 * σ)
  have hg_sum : Summable g := by
    refine Summable.of_nonneg_of_le (fun m => by dsimp only [g]; split_ifs <;> positivity) (fun m => ?_)
      ((Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 4 * σ - 1)).mul_left 2)
    by_cases hm : m = 0
    · dsimp only [g]; rw [ite_eq_left hm]; positivity
    · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
      have hpow : (m : ℝ) * (m : ℝ) ^ (-4 * σ) = ((m : ℝ) ^ (4 * σ - 1))⁻¹ := by
        conv_lhs => arg 1; rw [← Real.rpow_one (m : ℝ)]
        rw [← Real.rpow_add (by linarith), ← Real.rpow_neg (by linarith)]; congr 1; ring
      dsimp only [g]; rw [ite_eq_right hm]
      calc ((m : ℝ) + 1) * (m : ℝ) ^ (-4 * σ) ≤ (2 * (m : ℝ)) * (m : ℝ) ^ (-4 * σ) := by gcongr; linarith
        _ = 2 * ((m : ℝ) ^ (4 * σ - 1))⁻¹ := by rw [← hpow]; ring
  refine summable_of_sum_le (c := 2 * ∑' m : ℕ, g m) (fun π => Real.rpow_nonneg (by exact_mod_cast gaussNormSq_nonneg π.1) _) fun u => ?_
  let M : ℕ := u.sup fun π => max π.1.re.toNat π.1.im.toNat
  have hinj : ∀ a b : {π : GaussInt // isGaussPrimaryPrime π},
      a.1.re.toNat = b.1.re.toNat → a.1.im.toNat = b.1.im.toNat → a = b := fun ⟨a, ha⟩ ⟨b, hb⟩ hr hi =>
    Subtype.ext <| GaussInt.ext (by rw [← Int.toNat_of_nonneg ha.1.1.le, ← Int.toNat_of_nonneg hb.1.1.le, hr])
      (by rw [← Int.toNat_of_nonneg ha.1.2, ← Int.toNat_of_nonneg hb.1.2, hi])
  have hle_max : ∀ π : {π : GaussInt // isGaussPrimaryPrime π},
      (gaussNormSq π.1 : ℝ) ^ (-2 * σ) ≤ (max π.1.re.toNat π.1.im.toNat : ℝ) ^ (-4 * σ) := fun π => by
    have ha1 : 1 ≤ π.1.re.toNat := by rw [← Int.ofNat_le, Int.toNat_of_nonneg π.2.1.1.le]; exact Int.add_one_le_of_lt π.2.1.1
    have hre_r : (π.1.re : ℝ) = (π.1.re.toNat : ℝ) := by exact_mod_cast (Int.toNat_of_nonneg π.2.1.1.le).symm
    have him_r : (π.1.im : ℝ) = (π.1.im.toNat : ℝ) := by exact_mod_cast (Int.toNat_of_nonneg π.2.1.2).symm
    have hsq_le : (max π.1.re.toNat π.1.im.toNat : ℝ) ^ 2 ≤ (gaussNormSq π.1 : ℝ) := by
      rw [show (gaussNormSq π.1 : ℝ) = (π.1.re.toNat : ℝ) ^ 2 + (π.1.im.toNat : ℝ) ^ 2 by unfold gaussNormSq; push_cast; rw [hre_r, him_r]; ring]
      rcases le_total π.1.re.toNat π.1.im.toNat with h | h
      · rw [max_eq_right (Nat.cast_le.mpr h)]; linarith [sq_nonneg (π.1.re.toNat : ℝ)]
      · rw [max_eq_left (Nat.cast_le.mpr h)]; linarith [sq_nonneg (π.1.im.toNat : ℝ)]
    rw [show (max π.1.re.toNat π.1.im.toNat : ℝ) ^ (-4 * σ) = ((max π.1.re.toNat π.1.im.toNat : ℝ) ^ (2 : ℕ)) ^ (-2 * σ) by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; push_cast; ring]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hsq_le (by linarith)
  let tri : Finset (Σ m : ℕ, ℕ) := (Finset.Icc 1 M).sigma fun m => Finset.Icc 0 m
  have hsum_tri : ∑ p ∈ tri, (p.1 : ℝ) ^ (-4 * σ) ≤ ∑' m : ℕ, g m := by
    rw [Finset.sum_sigma]
    calc ∑ m ∈ Finset.Icc 1 M, ∑ _b ∈ Finset.Icc 0 m, (m : ℝ) ^ (-4 * σ)
        = ∑ m ∈ Finset.Icc 1 M, g m := Finset.sum_congr rfl fun m hm => by
            dsimp only [g]; rw [ite_eq_right (by linarith [(Finset.mem_Icc.mp hm).1]), Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; push_cast; ring
      _ ≤ ∑' m : ℕ, g m := hg_sum.sum_le_tsum (Finset.Icc 1 M) fun _ _ => by dsimp only [g]; split_ifs <;> positivity
  have hbranch : ∀ (v : Finset {π : GaussInt // isGaussPrimaryPrime π}) (k₁ k₂ : _ → ℕ),
      (∀ π ∈ v, k₂ π ≤ k₁ π ∧ 1 ≤ k₁ π ∧ k₁ π ≤ M ∧ (max π.1.re.toNat π.1.im.toNat : ℝ) = (k₁ π : ℝ)) →
      (∀ a b, k₁ a = k₁ b → k₂ a = k₂ b → a = b) →
      ∑ π ∈ v, (gaussNormSq π.1 : ℝ) ^ (-2 * σ) ≤ ∑ p ∈ tri, (p.1 : ℝ) ^ (-4 * σ) := fun v k₁ k₂ hprops hinjk => by
    refine (Finset.sum_le_sum fun π hπ => (hle_max π).trans_eq (by rw [(hprops π hπ).2.2.2])).trans ?_
    rw [← Finset.sum_image (f := fun p : Σ _ : ℕ, ℕ => (p.1 : ℝ) ^ (-4 * σ))
      (g := fun π => (⟨k₁ π, k₂ π⟩ : Σ _ : ℕ, ℕ)) fun a _ b _ h => hinjk a b (congrArg Sigma.fst h) (congrArg Sigma.snd h)]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun _ _ _ => by positivity
    rcases Finset.mem_image.mp hp with ⟨π, hπ, rfl⟩; have hp' := hprops π hπ
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hp'.2.1, hp'.2.2.1⟩, Finset.mem_Icc.mpr ⟨Nat.zero_le _, hp'.1⟩⟩
  have h1 := hbranch (u.filter fun π => π.1.im.toNat ≤ π.1.re.toNat) (fun π => π.1.re.toNat) (fun π => π.1.im.toNat)
    (fun π hπ => by
      have ha1 : 1 ≤ π.1.re.toNat := by rw [← Int.ofNat_le, Int.toNat_of_nonneg π.2.1.1.le]; exact Int.add_one_le_of_lt π.2.1.1
      have hle := (Finset.mem_filter.mp hπ).2
      exact ⟨hle, ha1, (le_max_left _ _).trans (Finset.le_sup (f := fun q => max q.1.re.toNat q.1.im.toNat) (Finset.mem_filter.mp hπ).1), by rw [max_eq_left (Nat.cast_le.mpr hle)]⟩)
    fun a b h1' h2' => hinj a b h1' h2'
  have h2 := hbranch (u.filter fun π => ¬ (π.1.im.toNat ≤ π.1.re.toNat)) (fun π => π.1.im.toNat) (fun π => π.1.re.toNat)
    (fun π hπ => by
      have hlt := not_le.mp (Finset.mem_filter.mp hπ).2
      have ha1 : 1 ≤ π.1.re.toNat := by rw [← Int.ofNat_le, Int.toNat_of_nonneg π.2.1.1.le]; exact Int.add_one_le_of_lt π.2.1.1
      exact ⟨hlt.le, ha1.trans hlt.le, (le_max_right _ _).trans (Finset.le_sup (f := fun q => max q.1.re.toNat q.1.im.toNat) (Finset.mem_filter.mp hπ).1), by rw [max_eq_right (Nat.cast_le.mpr hlt.le)]⟩)
    fun a b h1' h2' => hinj a b h2' h1'
  rw [← Finset.sum_filter_add_sum_filter_not u (fun π => π.1.im.toNat ≤ π.1.re.toNat)]; linarith

/-- Convergent Gaussian-prime log-series `∑' π, hRegLogLocal (N(π)^(-s))` on `1/2 < s.re`. -/
noncomputable def hRegSeries (s : ℂ) : ℂ :=
  ∑' π : {π : GaussInt // isGaussPrimaryPrime π}, hRegLogLocal (((gaussNormSq π.1 : ℝ) : ℂ) ^ (-s))

/-- Nonvanishing regularizing Euler factor `H_reg(s) = exp (hRegSeries s)`. -/
noncomputable def hRegEuler (s : ℂ) : ℂ := Complex.exp (hRegSeries s)

/-- **Global `H_reg(s)` Convergence, Multipliability & Nonvanishing (`V4-GUARD-2`) on `1/2 < s.re`:** -/
theorem hReg_summable_and_multipliable_and_ne_zero {s : ℂ} (hs : 1 / 2 < s.re) :
    Summable (fun π : {π : GaussInt // isGaussPrimaryPrime π} => ‖hRegLogLocal (((gaussNormSq π.1 : ℝ) : ℂ) ^ (-s))‖) ∧
    Summable (fun π : {π : GaussInt // isGaussPrimaryPrime π} => hRegLogLocal (((gaussNormSq π.1 : ℝ) : ℂ) ^ (-s))) ∧
    HasProd (fun π : {π : GaussInt // isGaussPrimaryPrime π} => hRegLocal (((gaussNormSq π.1 : ℝ) : ℂ) ^ (-s))) (hRegEuler s) ∧
    Multipliable (fun π : {π : GaussInt // isGaussPrimaryPrime π} => hRegLocal (((gaussNormSq π.1 : ℝ) : ℂ) ^ (-s))) ∧
    (∏' π : {π : GaussInt // isGaussPrimaryPrime π}, hRegLocal (((gaussNormSq π.1 : ℝ) : ℂ) ^ (-s))) = hRegEuler s ∧
    hRegEuler s ≠ 0 := by
  set r : ℝ := (2 : ℝ) ^ (-s.re)
  have hr_lt : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hbd : ∀ π : {π : GaussInt // isGaussPrimaryPrime π},
      ‖hRegLogLocal (((gaussNormSq π.1 : ℝ) : ℂ) ^ (-s))‖ ≤ (1 - r)⁻¹ * (gaussNormSq π.1 : ℝ) ^ (-2 * s.re) := fun π => by
    have hnorm := norm_gaussNormSq_cpow_neg_eq π.2.2.1 s
    have hle_r : ‖((gaussNormSq π.1 : ℝ) : ℂ) ^ (-s)‖ ≤ r := by
      rw [hnorm]; exact Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast π.2.2.1) (by linarith)
    have hsq : ‖((gaussNormSq π.1 : ℝ) : ℂ) ^ (-s)‖ ^ 2 = (gaussNormSq π.1 : ℝ) ^ (-2 * s.re) := by
      rw [hnorm, ← Real.rpow_natCast, ← Real.rpow_mul (by exact_mod_cast (by linarith [π.2.2.1] : 0 ≤ gaussNormSq π.1))]; congr 1; push_cast; ring
    rw [← hsq]; exact norm_hRegLogLocal_le_of_le hr_lt hle_r
  have hsum_norm := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbd ((summable_gaussPrime_normSq_rpow hs).mul_left (1 - r)⁻¹)
  have hsum := hsum_norm.of_norm
  have hprod : HasProd (fun π : {π : GaussInt // isGaussPrimaryPrime π} =>
      hRegLocal (((gaussNormSq π.1 : ℝ) : ℂ) ^ (-s))) (hRegEuler s) :=
    hsum.hasSum.cexp.congr_fun fun π => (hRegLocal_eq_exp_hRegLogLocal (norm_gaussNormSq_cpow_neg_lt_one π.2.2.1 (by linarith))).symm
  exact ⟨hsum_norm, hsum, hprod, hprod.multipliable, hprod.tprod_eq, Complex.exp_ne_zero _⟩

-- SECTION 3: CHARACTER SUPPORT IN `DualChannelSQABackbone` & HECKE `ψ_k` DUAL
theorem dual_channel_sqa_support_filtered_factorization
    (S : Finset ℕ) (χ : ℕ → ℤ) (s : ℂ) (h1 : ∀ p ∈ S, 1 ≤ p)
    (hχ : ∀ p ∈ S, χ p = -1 ∨ χ p = 1) (hnz : ∀ p ∈ S, 1 - (p : ℂ) ^ (-(2 * s)) ≠ 0) :
    finiteEulerChannel S χ s = squarefreeSpine S χ s * sharedSQABackbone S s ∧ sharedSQABackbone S s ≠ 0 := by
  have hterm : ∀ p ∈ S, (1 - (χ p : ℂ) * (p : ℂ) ^ (-s))⁻¹ =
        (1 + (χ p : ℂ) * (p : ℂ) ^ (-s)) * (1 - (p : ℂ) ^ (-(2 * s)))⁻¹ ∧
      (1 - (p : ℂ) ^ (-(2 * s)))⁻¹ ≠ 0 := fun p hp => by
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith [h1 p hp])
    have hchi_sq : (χ p : ℂ) ^ 2 = 1 := by rcases hχ p hp with h | h <;> rw [h] <;> norm_num
    have hsq_eq : ((χ p : ℂ) * (p : ℂ) ^ (-s)) ^ 2 = (p : ℂ) ^ (-(2 * s)) := by
      rw [mul_pow, hchi_sq, one_mul, sq, ← Complex.cpow_add _ _ hp0]; congr 1; ring
    have hprod : (1 - (χ p : ℂ) * (p : ℂ) ^ (-s)) * (1 + (χ p : ℂ) * (p : ℂ) ^ (-s)) = 1 - (p : ℂ) ^ (-(2 * s)) := by
      rw [← hsq_eq]; ring
    have h1p_ne : 1 + (χ p : ℂ) * (p : ℂ) ^ (-s) ≠ 0 := fun h0 => by rw [h0, mul_zero] at hprod; exact hnz p hp hprod.symm
    refine ⟨?_, inv_ne_zero (hnz p hp)⟩
    rw [inv_eq_iff_eq_inv, mul_inv, inv_inv, ← hprod, mul_comm (1 - _), inv_mul_cancel_left₀ h1p_ne]
  refine ⟨?_, Finset.prod_ne_zero_iff.mpr fun p hp => (hterm p hp).2⟩
  unfold finiteEulerChannel squarefreeSpine sharedSQABackbone
  rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun p hp => (hterm p hp).1

theorem unfiltered_conductor_prime_excess :
    (∀ p : ℂ, p ^ 2 ≠ 0 → p ^ 2 - 1 ≠ 0 → (1 - (p ^ (2 : ℕ))⁻¹)⁻¹ - 1 = 1 / (p ^ 2 - 1)) ∧
    ((1 - ((2 : ℂ) ^ (2 : ℕ))⁻¹)⁻¹ - 1 = (1 / 3 : ℂ)) ∧
    ((1 - ((3 : ℂ) ^ (2 : ℕ))⁻¹)⁻¹ - 1 = (1 / 8 : ℂ)) ∧
    ((1 - ((23 : ℂ) ^ (2 : ℕ))⁻¹)⁻¹ - 1 = (1 / 528 : ℂ)) := by
  have hex : ∀ p : ℂ, p ^ 2 ≠ 0 → p ^ 2 - 1 ≠ 0 →
      (1 - (p ^ (2 : ℕ))⁻¹)⁻¹ - 1 = 1 / (p ^ 2 - 1) := fun p hp2 hpm1 => by
    have hp0 : p ≠ 0 := fun h0 => hp2 (by rw [h0]; norm_num)
    have hinv : (1 - (p ^ (2 : ℕ))⁻¹) * (1 + 1 / (p ^ 2 - 1)) = 1 := by rw [← one_div (p ^ 2)]; field_simp [hp0, hpm1]; ring
    rw [inv_eq_of_mul_eq_one_right hinv]; ring
  exact ⟨hex, by rw [hex 2 (by norm_num) (by norm_num)]; norm_num,
    by rw [hex 3 (by norm_num) (by norm_num)]; norm_num, by rw [hex 23 (by norm_num) (by norm_num)]; norm_num⟩

private lemma g2c_apply (z : GaussInt) : gaussIntToComplex z = (z.re : ℂ) + Complex.I * (z.im : ℂ) := rfl
private lemma g2c_normSq (z : GaussInt) : Complex.normSq (gaussIntToComplex z) = (gaussNormSq z : ℝ) := by
  rw [g2c_apply]; simp [Complex.normSq_apply, gaussNormSq]
/-- Weight-`4k` Hecke Grössencharakter factor `ψ_k(α) = α^(4k) / N(α)^(2k)` on `ℤ[i]`. -/
noncomputable def heckePsi (k : ℕ) (α : GaussInt) : ℂ :=
  (gaussIntToComplex α) ^ (4 * k) / ((gaussNormSq α : ℝ) : ℂ) ^ (2 * k)

/-- **Analytic Conjugate Split Separation (`ψ_1` breaks `GAM-GUARD-2` / `V4-GUARD-8`):** -/
theorem heckePsi_conjugate_split_separation :
    heckePsi 1 ⟨1, 2⟩ = (-7 - 24 * Complex.I) / 25 ∧
    heckePsi 1 ⟨2, 1⟩ = (-7 + 24 * Complex.I) / 25 ∧
    heckePsi 1 ⟨1, 2⟩ ≠ heckePsi 1 ⟨2, 1⟩ ∧
    gaussNormSq ⟨1, 2⟩ = gaussNormSq ⟨2, 1⟩ ∧
    (∀ s : ℂ, (1 - heckePsi 1 ⟨1, 2⟩ * (5 : ℂ) ^ (-s))⁻¹ ≠ (1 - heckePsi 1 ⟨2, 1⟩ * (5 : ℂ) ^ (-s))⁻¹) := by
  have h12 : heckePsi 1 ⟨1, 2⟩ = (-7 - 24 * Complex.I) / 25 := by
    unfold heckePsi; rw [g2c_apply, show gaussNormSq ⟨1, 2⟩ = 5 by norm_num [gaussNormSq]]
    have hsq : ((1 : ℂ) + Complex.I * 2) ^ 2 = -3 + 4 * Complex.I := by linear_combination 4 * Complex.I_sq
    have hpow : ((1 : ℂ) + Complex.I * 2) ^ 4 = -7 - 24 * Complex.I := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq]; linear_combination 16 * Complex.I_sq
    push_cast; rw [hpow]; norm_num
  have h21 : heckePsi 1 ⟨2, 1⟩ = (-7 + 24 * Complex.I) / 25 := by
    unfold heckePsi; rw [g2c_apply, show gaussNormSq ⟨2, 1⟩ = 5 by norm_num [gaussNormSq]]
    have hsq : ((2 : ℂ) + Complex.I * 1) ^ 2 = 3 + 4 * Complex.I := by linear_combination Complex.I_sq
    have hpow : ((2 : ℂ) + Complex.I * 1) ^ 4 = -7 + 24 * Complex.I := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq]; linear_combination 16 * Complex.I_sq
    push_cast; rw [hpow]; norm_num
  have hne : heckePsi 1 ⟨1, 2⟩ ≠ heckePsi 1 ⟨2, 1⟩ := fun h => by
    rw [h12, h21] at h; have him := congrArg Complex.im h; simp at him; norm_num at him
  refine ⟨h12, h21, hne, by norm_num [gaussNormSq], fun s heq => ?_⟩
  have h5s : (5 : ℂ) ^ (-s) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num))
  exact hne (mul_right_cancel₀ h5s (by linear_combination -(inv_inj.mp heq)))

/-- Finite `Q1` shell `Q1_norm n = {α ∈ Q1 | gaussNormSq α = n}`. -/
def q1NormFinset (n : ℕ) : Finset GaussInt :=
  (((Finset.Icc 1 n) ×ˢ (Finset.Icc 0 n)).image
    (fun p : ℕ × ℕ => (⟨(p.1 : ℤ), (p.2 : ℤ)⟩ : GaussInt))).filter (fun α => gaussNormSq α = (n : ℤ))

/-- Membership characterization for `q1NormFinset n`. -/
theorem mem_q1NormFinset_iff (n : ℕ) (α : GaussInt) :
    α ∈ q1NormFinset n ↔ gaussInPrimaryQ1 α ∧ gaussNormSq α = (n : ℤ) := by
  unfold q1NormFinset; rw [Finset.mem_filter, Finset.mem_image]; constructor
  · rintro ⟨⟨⟨a, b⟩, hab, rfl⟩, hns⟩; obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    exact ⟨⟨Int.natCast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp ha).1), Int.natCast_nonneg b⟩, hns⟩
  · rintro ⟨⟨hre, him⟩, hns⟩
    refine ⟨⟨(α.re.toNat, α.im.toNat), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩,
        Finset.mem_Icc.mpr ⟨Nat.zero_le _, ?_⟩⟩, GaussInt.ext (Int.toNat_of_nonneg hre.le) (Int.toNat_of_nonneg him)⟩, hns⟩
    · rw [← Int.ofNat_le, Int.toNat_of_nonneg hre.le]; exact Int.add_one_le_of_lt hre
    · have hsq : α.re * α.re ≤ (n : ℤ) := by unfold gaussNormSq at hns; nlinarith
      rw [← Int.ofNat_le, Int.toNat_of_nonneg hre.le]; nlinarith
    · have hsq : α.im * α.im ≤ (n : ℤ) := by unfold gaussNormSq at hns; nlinarith
      rw [← Int.ofNat_le, Int.toNat_of_nonneg him]; nlinarith

/-- Real harmonic lattice sum `c_{4k}(n) = ∑_{α ∈ Q1_norm n} Re(α^{4k})`. -/
noncomputable def heckeHarmonicCoeff (k n : ℕ) : ℝ :=
  ∑ α ∈ q1NormFinset n, ((gaussIntToComplex α) ^ (4 * k)).re

private def swapQ1 (α : GaussInt) : GaussInt := ⟨α.im, α.re⟩

private lemma gaussIntToComplex_swapQ1_pow_im (k : ℕ) (α : GaussInt) :
    ((gaussIntToComplex (swapQ1 α)) ^ (4 * k)).im = -((gaussIntToComplex α) ^ (4 * k)).im := by
  have hsw : gaussIntToComplex (swapQ1 α) = Complex.I * starRingEnd ℂ (gaussIntToComplex α) := by
    rw [g2c_apply, g2c_apply]; unfold swapQ1; dsimp only; simp only [map_add, map_mul, Complex.conj_I, map_intCast]
    calc ((α.im : ℤ) : ℂ) + Complex.I * ((α.re : ℤ) : ℂ)
        = Complex.I * ((α.re : ℂ) + (-Complex.I) * (α.im : ℂ)) + (1 + Complex.I ^ 2) * (α.im : ℂ) := by ring
      _ = Complex.I * ((α.re : ℂ) + (-Complex.I) * (α.im : ℂ)) := by rw [Complex.I_sq]; ring
  rw [hsw, mul_pow, show (Complex.I : ℂ) ^ (4 * k) = 1 by rw [pow_mul, Complex.I_pow_four, one_pow], one_mul, ← map_pow, Complex.conj_im]

/-- **Finite-Lattice Harmonic Reality (`c5_p3`):** imaginary parts on `Q1_norm n` sum to `0`. -/
theorem hecke_harmonic_lattice_reality (k n : ℕ) :
    (∑ α ∈ q1NormFinset n, ((gaussIntToComplex α) ^ (4 * k)).im) = 0 ∧
    (∑ α ∈ q1NormFinset n, (gaussIntToComplex α) ^ (4 * k)) = ((heckeHarmonicCoeff k n : ℝ) : ℂ) := by
  let S_pos := (q1NormFinset n).filter (fun α => 0 < α.im)
  let S_zero := (q1NormFinset n).filter (fun α => ¬ (0 < α.im))
  have hS_pos_im : (∑ α ∈ S_pos, ((gaussIntToComplex α) ^ (4 * k)).im) = 0 := by
    have hbij : ∑ α ∈ S_pos, ((gaussIntToComplex (swapQ1 α)) ^ (4 * k)).im =
        ∑ α ∈ S_pos, ((gaussIntToComplex α) ^ (4 * k)).im :=
      Finset.sum_bij (fun α _ => swapQ1 α)
        (fun α hα => by obtain ⟨hmem, him⟩ := Finset.mem_filter.mp hα; obtain ⟨⟨hre, _⟩, hns⟩ := (mem_q1NormFinset_iff n α).mp hmem
                        exact Finset.mem_filter.mpr ⟨(mem_q1NormFinset_iff n _).mpr ⟨⟨him, hre.le⟩, by unfold swapQ1; unfold gaussNormSq at hns ⊢; linarith⟩, hre⟩)
        (fun _ _ _ _ h => GaussInt.ext (congrArg GaussInt.im h) (congrArg GaussInt.re h))
        (fun β hβ => by obtain ⟨hmem, him⟩ := Finset.mem_filter.mp hβ; obtain ⟨⟨hre, _⟩, hns⟩ := (mem_q1NormFinset_iff n β).mp hmem
                        exact ⟨swapQ1 β, Finset.mem_filter.mpr ⟨(mem_q1NormFinset_iff n _).mpr ⟨⟨him, hre.le⟩, by unfold swapQ1; unfold gaussNormSq at hns ⊢; linarith⟩, hre⟩, by ext <;> rfl⟩)
        (fun _ _ => rfl)
    have hneg : ∑ α ∈ S_pos, ((gaussIntToComplex (swapQ1 α)) ^ (4 * k)).im = -∑ α ∈ S_pos, ((gaussIntToComplex α) ^ (4 * k)).im := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun α _ => gaussIntToComplex_swapQ1_pow_im k α
    linarith
  have hS_zero_im : (∑ α ∈ S_zero, ((gaussIntToComplex α) ^ (4 * k)).im) = 0 := Finset.sum_eq_zero fun α hα => by
    obtain ⟨hmem, hnot⟩ := Finset.mem_filter.mp hα
    have him0 : α.im = 0 := le_antisymm (not_lt.mp hnot) ((mem_q1NormFinset_iff n α).mp hmem).1.2
    rw [show gaussIntToComplex α = ((α.re : ℝ) : ℂ) by rw [g2c_apply, him0]; simp, ← Complex.ofReal_pow, Complex.ofReal_im]
  have him_eq : (∑ α ∈ q1NormFinset n, ((gaussIntToComplex α) ^ (4 * k)).im) = 0 := by
    rw [← Finset.sum_filter_add_sum_filter_not (q1NormFinset n) (fun α => 0 < α.im) (fun α => ((gaussIntToComplex α) ^ (4 * k)).im)]
    change (∑ α ∈ S_pos, _) + (∑ α ∈ S_zero, _) = 0; rw [hS_pos_im, hS_zero_im, add_zero]
  exact ⟨him_eq, Complex.ext (by rw [Complex.re_sum, Complex.ofReal_re]; rfl) (by rw [Complex.im_sum, Complex.ofReal_im, him_eq])⟩

/-- Hecke harmonic theta series `θ_{4k}(t) = 4 * ∑' n ≥ 1, c_{4k}(n) * exp(-π * t * n)`. -/
noncomputable def heckeTheta4k (k : ℕ) (t : ℝ) : ℝ :=
  4 * ∑' n : ℕ, heckeHarmonicCoeff k (n + 1) * Real.exp (-Real.pi * t * ((n + 1 : ℕ) : ℝ))

/-- Completed Hecke L-integral `Λ(s, ψ_k) = (1/4) ∫_{t ≥ 1} θ_{4k}(t) (t^{s+2k-1} + t^{1-s+2k-1}) dt`. -/
noncomputable def heckeLambda (k : ℕ) (s : ℂ) : ℂ :=
  (1 / 4 : ℂ) * ∫ t in Set.Ici (1 : ℝ),
    ((heckeTheta4k k t : ℝ) : ℂ) * ((t : ℂ) ^ (s + (2 * k : ℕ) - 1) + (t : ℂ) ^ ((1 - s) + (2 * k : ℕ) - 1))

/-- Real-axis completed Hecke integral `Λ_ℝ(σ, ψ_k)`. -/
noncomputable def heckeLambdaReal (k : ℕ) (σ : ℝ) : ℝ :=
  (1 / 4 : ℝ) * ∫ t in Set.Ici (1 : ℝ),
    heckeTheta4k k t * (t ^ (σ + (2 * k : ℝ) - 1) + t ^ (1 - σ + (2 * k : ℝ) - 1))

private lemma heckeTheta4k_bound_and_cont (k : ℕ) :
    ContinuousOn (heckeTheta4k k) (Set.Ici (1 : ℝ)) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t → |heckeTheta4k k t| ≤ C * Real.exp (-Real.pi * t) := by
  let u : ℕ → ℝ := fun n => ((n + 2 : ℝ) ^ (2 * k + 2)) * (Real.exp (-Real.pi)) ^ n
  have hgeo := summable_geometric_of_lt_one (Real.exp_pos (-Real.pi / 2)).le (Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos]))
  have hu : Summable u := by
    refine Summable.of_nonneg_of_le (fun _ => by dsimp only [u]; positivity) (fun n => ?_)
      (hgeo.mul_left ((2 / Real.pi) ^ (2 * k + 2) * (Nat.factorial (2 * k + 2) : ℝ) * Real.exp Real.pi))
    set x : ℝ := (n + 2 : ℝ)
    have h1 : ((Real.pi / 2) * x) ^ (2 * k + 2) ≤ (Nat.factorial (2 * k + 2) : ℝ) * Real.exp ((Real.pi / 2) * x) :=
      ((div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _))).mp
        (Real.pow_div_factorial_le_exp ((Real.pi / 2) * x) (by positivity) _)).trans_eq (mul_comm _ _)
    have h2 : x ^ (2 * k + 2) ≤ ((2 / Real.pi) ^ (2 * k + 2) * (Nat.factorial (2 * k + 2) : ℝ)) * Real.exp ((Real.pi / 2) * x) := by
      calc x ^ (2 * k + 2) = (2 / Real.pi) ^ (2 * k + 2) * ((Real.pi / 2) * x) ^ (2 * k + 2) := by rw [← mul_pow]; congr 1; field_simp [Real.pi_ne_zero]
        _ ≤ _ := (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by ring)
    have hsplit : (Real.exp (-Real.pi)) ^ n = Real.exp (-(Real.pi / 2) * (n : ℝ)) * (Real.exp (-Real.pi / 2)) ^ n := by
      rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; ring
    have hexp : Real.exp ((Real.pi / 2) * x) * Real.exp (-(Real.pi / 2) * (n : ℝ)) = Real.exp Real.pi := by
      rw [← Real.exp_add]; congr 1; dsimp only [x]; ring
    dsimp only [u]; rw [hsplit, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans_eq (by rw [mul_assoc, hexp])) (by positivity)
  have hterm_le : ∀ n : ℕ, ∀ t : ℝ, 1 ≤ t →
      |heckeHarmonicCoeff k (n + 1) * Real.exp (-Real.pi * t * ((n + 1 : ℕ) : ℝ))| ≤ u n * Real.exp (-Real.pi * t) := fun n t ht => by
    have hcard : (q1NormFinset (n + 1)).card ≤ (n + 2) ^ 2 := by
      calc (q1NormFinset (n + 1)).card ≤ (((Finset.Icc 1 (n + 1)) ×ˢ (Finset.Icc 0 (n + 1))).image _).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ ≤ ((Finset.Icc 1 (n + 1)) ×ˢ (Finset.Icc 0 (n + 1))).card := Finset.card_image_le
        _ = (n + 1) * (n + 2) := by rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc]; simp
        _ ≤ (n + 2) ^ 2 := by nlinarith
    have hcoeff : |heckeHarmonicCoeff k (n + 1)| ≤ (n + 2 : ℝ) ^ (2 * k + 2) := by
      unfold heckeHarmonicCoeff
      calc _ ≤ ∑ α ∈ q1NormFinset (n + 1), |((gaussIntToComplex α) ^ (4 * k)).re| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ((q1NormFinset (n + 1)).card : ℝ) * (n + 2 : ℝ) ^ (2 * k) :=
            (Finset.sum_le_sum fun α hα => show |((gaussIntToComplex α) ^ (4 * k)).re| ≤ (n + 2 : ℝ) ^ (2 * k) from by
              have hns : (gaussNormSq α : ℝ) = (n + 1 : ℝ) := by exact_mod_cast ((mem_q1NormFinset_iff (n + 1) α).mp hα).2
              have hsq : ‖gaussIntToComplex α‖ ^ 2 = (n + 1 : ℝ) := by rw [← Complex.normSq_eq_norm_sq, g2c_normSq, hns]
              exact (Complex.abs_re_le_norm ((gaussIntToComplex α) ^ (4 * k))).trans (by rw [norm_pow, show 4 * k = 2 * (2 * k) by ring, pow_mul, hsq]; exact pow_le_pow_left₀ (by positivity) (by linarith) (2 * k))).trans_eq
              (by simp [Finset.sum_const, nsmul_eq_mul])
        _ ≤ ((n + 2 : ℝ) ^ 2) * (n + 2 : ℝ) ^ (2 * k) := by gcongr; exact_mod_cast hcard
        _ = (n + 2 : ℝ) ^ (2 * k + 2) := by ring
    have hexp : Real.exp (-Real.pi * t * ((n + 1 : ℕ) : ℝ)) ≤ (Real.exp (-Real.pi)) ^ n * Real.exp (-Real.pi * t) := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have h1 : (n : ℝ) * Real.pi ≤ (n : ℝ) * (Real.pi * t) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right Real.pi_pos.le ht) (Nat.cast_nonneg n)
      push_cast; linarith
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul hcoeff hexp (Real.exp_pos _).le (by positivity)).trans_eq (by dsimp only [u]; ring)
  have hcont : ContinuousOn (heckeTheta4k k) (Set.Ici (1 : ℝ)) := by
    unfold heckeTheta4k
    refine ContinuousOn.mul continuousOn_const (continuousOn_tsum (u := u) (fun _ => by fun_prop) hu fun n t ht => ?_)
    have hexp1 : Real.exp (-Real.pi * t) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) (by linarith [Set.mem_Ici.mp ht]))
    exact (hterm_le n t (Set.mem_Ici.mp ht)).trans (by simpa using mul_le_mul_of_nonneg_left hexp1 (by dsimp only [u]; positivity))
  refine ⟨hcont, 4 * ∑' n : ℕ, u n, mul_nonneg (by norm_num) (tsum_nonneg fun _ => by dsimp only [u]; positivity), fun t ht => ?_⟩
  unfold heckeTheta4k; rw [abs_mul, show |(4 : ℝ)| = 4 by norm_num]
  have hsm_maj : Summable (fun n : ℕ => u n * Real.exp (-Real.pi * t)) := hu.mul_right _
  have hsm_norm := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => by rw [Real.norm_eq_abs]; exact hterm_le n t ht) hsm_maj
  have habs_le := (norm_tsum_le_tsum_norm hsm_norm).trans (Summable.tsum_le_tsum (fun n => by rw [Real.norm_eq_abs]; exact hterm_le n t ht) hsm_norm hsm_maj)
  rw [tsum_mul_right, Real.norm_eq_abs] at habs_le
  calc 4 * |∑' n : ℕ, _| ≤ 4 * ((∑' n : ℕ, u n) * Real.exp (-Real.pi * t)) := by gcongr
    _ = (4 * ∑' n : ℕ, u n) * Real.exp (-Real.pi * t) := by ring

/-- **Functional Equation `Λ(1 - s, ψ_k) = Λ(s, ψ_k)` and Real-Axis Positivity (`c5_p3`):** -/
theorem heckeLambda_symm_and_pos_of_theta_pos (k : ℕ) :
    (∀ s : ℂ, heckeLambda k (1 - s) = heckeLambda k s) ∧
    (∀ σ : ℝ, heckeLambda k (σ : ℂ) = ((heckeLambdaReal k σ : ℝ) : ℂ)) ∧
    ((∀ t : ℝ, 1 ≤ t → 0 < heckeTheta4k k t) → ∀ σ : ℝ, 0 < heckeLambdaReal k σ ∧ heckeLambda k (σ : ℂ) ≠ 0) := by
  have hsymm : ∀ s : ℂ, heckeLambda k (1 - s) = heckeLambda k s := fun s => by
    unfold heckeLambda; congr 2; ext t; rw [show (1 - (1 - s) : ℂ) = s by ring, add_comm ((t : ℂ) ^ ((1 - s) + _ - 1))]
  have hreal : ∀ σ : ℝ, heckeLambda k (σ : ℂ) = ((heckeLambdaReal k σ : ℝ) : ℂ) := fun σ => by
    unfold heckeLambda heckeLambdaReal; push_cast; congr 1
    refine (MeasureTheory.setIntegral_congr_fun measurableSet_Ici fun t ht => ?_).trans integral_ofReal
    have ht0 : 0 ≤ t := by linarith [Set.mem_Ici.mp ht]
    change _ = Complex.ofReal (heckeTheta4k k t * (t ^ (σ + 2 * ↑k - 1) + t ^ (1 - σ + 2 * ↑k - 1)))
    rw [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_cpow ht0, Complex.ofReal_cpow ht0]; push_cast; rfl
  refine ⟨hsymm, hreal, fun hθ σ => ?_⟩
  obtain ⟨hcont_θ, C, hC0, hbd_θ⟩ := heckeTheta4k_bound_and_cont k
  set f : ℝ → ℝ := fun t => heckeTheta4k k t * (t ^ (σ + (2 * k : ℝ) - 1) + t ^ (1 - σ + (2 * k : ℝ) - 1))
  have hcont_f : ContinuousOn f (Set.Ici (1 : ℝ)) := hcont_θ.mul (ContinuousOn.add
    (ContinuousOn.rpow_const (by fun_prop) fun t ht => Or.inl (by linarith [Set.mem_Ici.mp ht]))
    (ContinuousOn.rpow_const (by fun_prop) fun t ht => Or.inl (by linarith [Set.mem_Ici.mp ht])))
  have hbigO : f =O[atTop] fun t : ℝ => Real.exp (-(Real.pi - 1) * t) := by
    obtain ⟨K, hK⟩ := Asymptotics.isBigO_iff.mp ((isLittleO_rpow_exp_atTop (σ + (2 * k : ℝ) - 1)).isBigO.add
      (isLittleO_rpow_exp_atTop (1 - σ + (2 * k : ℝ) - 1)).isBigO)
    refine Asymptotics.isBigO_iff.mpr ⟨C * K, ?_⟩
    filter_upwards [hK, Filter.eventually_ge_atTop (1 : ℝ)] with t htK ht1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at htK ⊢
    calc |f t| = |heckeTheta4k k t| * |t ^ (σ + (2 * k : ℝ) - 1) + t ^ (1 - σ + (2 * k : ℝ) - 1)| := abs_mul _ _
      _ ≤ (C * Real.exp (-Real.pi * t)) * (K * Real.exp t) := mul_le_mul (hbd_θ t ht1) htK (abs_nonneg _) (mul_nonneg hC0 (Real.exp_pos _).le)
      _ = (C * K) * (Real.exp (-Real.pi * t) * Real.exp t) := by ring
      _ = (C * K) * Real.exp (-(Real.pi - 1) * t) := by rw [← Real.exp_add, show -Real.pi * t + t = -(Real.pi - 1) * t by ring]
  have hint_Ici := (integrable_of_isBigO_exp_neg (by linarith [Real.two_le_pi] : 0 < Real.pi - 1) hcont_f hbigO).congr_set_ae Ioi_ae_eq_Ici.symm
  have hpos_on : ∀ t ∈ Set.Ici (1 : ℝ), 0 < f t := fun t ht =>
    mul_pos (hθ t (Set.mem_Ici.mp ht)) (add_pos (Real.rpow_pos_of_pos (by linarith [Set.mem_Ici.mp ht]) _)
      (Real.rpow_pos_of_pos (by linarith [Set.mem_Ici.mp ht]) _))
  have hint_pos : 0 < ∫ t in Set.Ici (1 : ℝ), f t := by
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae]
    · rw [Set.inter_eq_right.mpr fun t ht => (hpos_on t ht).ne', Real.volume_Ici]; exact ENNReal.zero_lt_top
    · exact MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ici fun t ht => (hpos_on t ht).le
    · exact hint_Ici
  have hlam_pos : 0 < heckeLambdaReal k σ := by unfold heckeLambdaReal; exact mul_pos (by norm_num) hint_pos
  exact ⟨hlam_pos, by rw [hreal σ, Complex.ofReal_ne_zero]; exact hlam_pos.ne'⟩

/-- **`C5-GUARD-1` (Honest Oscillatory Critical-Strip Tail Witness on Entire `L(s, ψ_1)`):**
    Even with zero `s = 1` pole, factors `1 - ψ_1(π) N(π)^{-σ}` have norm `> 1` at `⟨1, 2⟩`
    and `< 1` at `⟨4, 1⟩` for `0 < x < 1`, certifying non-monotone critical-strip tail oscillations. -/
theorem c5_guard_1_hecke_strip_non_monotone_witness :
    heckePsi 1 ⟨4, 1⟩ = (161 + 240 * Complex.I) / 289 ∧
    (∀ x : ℝ, 0 < x → 1 < Complex.normSq (1 - heckePsi 1 ⟨1, 2⟩ * (x : ℂ))) ∧
    (∀ x : ℝ, 0 < x → x < 1 → Complex.normSq (1 - heckePsi 1 ⟨4, 1⟩ * (x : ℂ)) < 1) := by
  have h41 : heckePsi 1 ⟨4, 1⟩ = (161 + 240 * Complex.I) / 289 := by
    unfold heckePsi; rw [g2c_apply, show gaussNormSq ⟨4, 1⟩ = 17 by norm_num [gaussNormSq]]
    have hsq : ((4 : ℂ) + Complex.I * 1) ^ 2 = 15 + 8 * Complex.I := by linear_combination Complex.I_sq
    have hpow : ((4 : ℂ) + Complex.I * 1) ^ 4 = 161 + 240 * Complex.I := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq]; linear_combination 64 * Complex.I_sq
    push_cast; rw [hpow]; norm_num
  refine ⟨h41, fun x hx => ?_, fun x hx0 hx1 => ?_⟩
  · rw [heckePsi_conjugate_split_separation.1, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im]
    rw [show ((-7 - 24 * Complex.I) / 25 : ℂ).re = -7 / 25 by norm_num,
      show ((-7 - 24 * Complex.I) / 25 : ℂ).im = -24 / 25 by norm_num]; nlinarith
  · rw [h41, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im]
    rw [show ((161 + 240 * Complex.I) / 289 : ℂ).re = 161 / 289 by norm_num,
      show ((161 + 240 * Complex.I) / 289 : ℂ).im = 240 / 289 by norm_num]
    nlinarith

-- ============================================================================
-- SECTION 4: RUN-4 SUMMARY THEOREM (`#15`)
-- ============================================================================

/-- Bundled `#15` summary theorem for `Run4FPSKAndPvenClosureHub`. -/
theorem gaussian_nine_channel_fpsk_and_hreg_summary :
    (∀ (S : Finset GaussInt) (θ : GaussInt → ℂ) {s : ℂ},
      (∀ π ∈ S, isGaussPrimaryPrime π) → (∀ π ∈ S, ‖θ π‖ = 1) → 1 < s.re →
      let B := gaussianLocalPseudoSpeciesBundle S θ s
      (∑ c : PseudoSpecies9, pseudoSpecies9ChannelValue B c) =
        ∏ π ∈ S, (1 - θ π * ((gaussNormSq π : ℝ) : ℂ) ^ (-s))⁻¹) ∧
    (∀ z : ℂ, ‖z‖ ≤ 1 / 2 → ‖hRegLogLocal z‖ ≤ 2 * ‖z‖ ^ 2) ∧
    (∀ z : ℂ, ‖z‖ < 1 → (1 - Complex.I * z)⁻¹ = (1 - z) ^ (-Complex.I) * hRegLocal z) ∧
    (∀ s : ℂ, 1 / 2 < s.re →
      Multipliable (fun π : {π : GaussInt // isGaussPrimaryPrime π} =>
        hRegLocal (((gaussNormSq π.1 : ℝ) : ℂ) ^ (-s))) ∧ hRegEuler s ≠ 0) ∧
    (∀ (S : Finset ℕ) (χ : ℕ → ℤ) (s : ℂ),
      (∀ p ∈ S, 1 ≤ p) → (∀ p ∈ S, χ p = -1 ∨ χ p = 1) → (∀ p ∈ S, 1 - (p : ℂ) ^ (-(2 * s)) ≠ 0) →
      finiteEulerChannel S χ s = squarefreeSpine S χ s * sharedSQABackbone S s) ∧
    (heckePsi 1 ⟨1, 2⟩ ≠ heckePsi 1 ⟨2, 1⟩) ∧
    (∀ k n : ℕ, ∑ α ∈ q1NormFinset n, ((gaussIntToComplex α) ^ (4 * k)).im = 0) ∧
    (∀ k : ℕ, (∀ t : ℝ, 1 ≤ t → 0 < heckeTheta4k k t) →
      ∀ σ : ℝ, 0 < heckeLambdaReal k σ ∧ heckeLambda k (σ : ℂ) ≠ 0) :=
  ⟨fun S θ _s hS hθ hs => (gaussianLocalPseudoSpeciesBundle_nine_sum_eq_total S θ hS hθ hs).1.trans
      (gaussianLocalPseudoSpeciesBundle_nine_sum_eq_total S θ hS hθ hs).2,
    fun _ hz => norm_hRegLogLocal_le_half hz,
    fun _ hz => hRegLocal_factorization hz,
    fun _ hs => ⟨(hReg_summable_and_multipliable_and_ne_zero hs).2.2.2.1,
      (hReg_summable_and_multipliable_and_ne_zero hs).2.2.2.2.2⟩,
    fun S χ s h1 hχ hnz => (dual_channel_sqa_support_filtered_factorization S χ s h1 hχ hnz).1,
    heckePsi_conjugate_split_separation.2.2.1,
    fun k n => (hecke_harmonic_lattice_reality k n).1,
    fun k hθ σ => (heckeLambda_symm_and_pos_of_theta_pos k).2.2 hθ σ⟩

end

end ExactFlickerTheorem.RiemannHypothesis.Research.GaussianNineChannelFPSKAndHRegBridge

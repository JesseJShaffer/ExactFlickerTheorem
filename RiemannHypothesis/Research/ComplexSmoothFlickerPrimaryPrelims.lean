module

public import RiemannHypothesis.Research.ComplexExactFlickerDeRehydratorAndTimingOffsetsBridge
public import RiemannHypothesis.Research.SmoothFlickerPSJacobiThetaBridge
public import RiemannHypothesis.Research.SmoothFlickerThetaAndDilatedConvBridge
public import RiemannHypothesis.Research.SmoothFlickerWaveSetPoissonAndSphereBridge
public import RiemannHypothesis.Research.HeckeLowWeightThetaKernelPrelims
public import RiemannHypothesis.Research.HeckeAllKEulerProductAndGrowthPrelims
public import RiemannHypothesis.Research.GaussianNineChannelFPSKAndHRegBridge
public import RiemannHypothesis.Research.Eisenstein6KAndSmoothHannPoissonBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.ComplexSmoothFlickerPrimaryPrelims

@[expose] public section
open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.Topologies.Domains.SignedIntegerDomains
open ExactFlickerTheorem.Topologies.ComplexExtensionTopology
open ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryModularSignatureAndSpeciesBridge ExactFlickerTheorem.RiemannHypothesis.Research.GaussianSpeciesRSCAndHNFBridge ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryQuarterTurnEulerAndBiasBridge ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryPrimePulseGeneratorBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.UnifiedColumnLatticeFPSKClockBridge ExactFlickerTheorem.RiemannHypothesis.Research.ComplexExactFlickerDeRehydratorAndTimingOffsetsBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.SmoothFlickerPSJacobiThetaBridge ExactFlickerTheorem.RiemannHypothesis.Research.SmoothFlickerThetaAndDilatedConvBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.SmoothFlickerWaveSetPoissonAndSphereBridge ExactFlickerTheorem.RiemannHypothesis.Research.HeckeAllKGaussLatticeAndGrowthPrelims
open ExactFlickerTheorem.RiemannHypothesis.Research.HeckeAllKEulerProductAndGrowthPrelims ExactFlickerTheorem.RiemannHypothesis.Research.GaussianNineChannelFPSKAndHRegBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.HeckeLowWeightThetaKernelPrelims ExactFlickerTheorem.RiemannHypothesis.Research.Eisenstein6KAndSmoothHannPoissonBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.AllKPowerAbsorberEulerAndLogFreeRatioBridge ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryNativeOmegaAndFlatteningBridge ExactFlickerTheorem.RiemannHypothesis.Research.WeightOneComplexGammaAnchorEngine ExactFlickerTheorem.RiemannHypothesis.Research.EvenOmegaSquareAndPBExactFlicker

/-! Primary Ring Spec & Smooth Square-Dilated Convolution Preliminaries -/
lemma ite_true_of {α : Type*} {P : Prop} [Decidable P] {a b : α} (h : P) : (if P then a else b) = a := ite_eq_left_iff.mpr fun hn => absurd h hn
lemma ite_false_of {α : Type*} {P : Prop} [Decidable P] {a b : α} (h : ¬ P) : (if P then a else b) = b := ite_eq_right_iff.mpr fun hp => absurd hp h
lemma tsum_subtype_filter_eq {α : Type*} (P : α → Prop) [DecidablePred P] (g : α → ℂ) : (∑' x : {x : α // P x}, g x.1) = ∑' x : α, if P x then g x else 0 :=
  (tsum_congr fun x => (ite_true_of x.2).symm).trans <| Subtype.val_injective.tsum_eq (f := fun x => if P x then g x else 0) fun x hx =>
    by_contra fun hn => by rw [Function.mem_support] at hx; exact hx (ite_false_of fun h => hn ⟨⟨x, h⟩, rfl⟩)

private lemma int_sq_eq_mul_prime_absurd {p : ℕ} (hp : Nat.Prime p) {m n : ℤ} (hn : n ≠ 0) (h : m ^ 2 = (p : ℤ) * n ^ 2) : False := by
  have hf := congrArg (fun x : ℕ => x.factorization p) (show m.natAbs ^ 2 = p * n.natAbs ^ 2 by zify; rw [sq_abs, sq_abs]; exact h); rw [Nat.factorization_pow, Nat.factorization_mul hp.ne_zero (pow_ne_zero 2 (Int.natAbs_ne_zero.mpr hn)), Nat.factorization_pow, Finsupp.coe_smul, Finsupp.coe_add, Finsupp.coe_smul, Pi.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hp.factorization_self] at hf
  have hmod := congrArg (· % 2) hf; simp [Nat.add_mod] at hmod
lemma q1_eq_one_of_normSq_eq_one {z : GaussInt} (hz : gaussInPrimaryQ1 z) (h1 : gaussNormSq z = 1) : z = 1 := by
  rcases gaussUnit_cases h1 with rfl | rfl | rfl | rfl <;> first | rfl | exact absurd hz (by simp [gaussInPrimaryQ1])
lemma s6_eq_one_of_normSq_eq_one {z : EisenInt} (hz : eisenInPrimaryS6 z) (h1 : eisenNormSq z = 1) : z = 1 := by
  rcases (eisenNormSq_eq_one_iff z).mp h1 with rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | exact absurd hz (by simp [eisenInPrimaryS6, eisenInPrimaryWedge, eisenZeta6])
lemma eisenUnit_mul_conj {u : EisenInt} (hu : eisenNormSq u = 1) : u * eisenConj u = 1 := by
  ext <;> [ (simp [eisenConj, eisen_mul_re]; unfold eisenNormSq at hu; linarith); (simp [eisenConj, eisen_mul_om]; ring) ]

theorem gaussPrimaryPart_sq_inj_on_Q1 {β₁ β₂ : GaussInt} (h₁ : gaussInPrimaryQ1 β₁) (h₂ : gaussInPrimaryQ1 β₂) (heq : gaussPrimaryPart (β₁ ^ 2) = gaussPrimaryPart (β₂ ^ 2)) : β₁ = β₂ := by
  have d1 := gaussPrimaryDecompose (pow_ne_zero 2 (q1_ne_zero h₁)); have d2 := gaussPrimaryDecompose (pow_ne_zero 2 (q1_ne_zero h₂)); set u := gaussPrimaryUnit (β₁ ^ 2) * gaussConj (gaussPrimaryUnit (β₂ ^ 2)); have hu : gaussNormSq u = 1 := by rw [gaussNormSq_mul, d1.1, show gaussNormSq (gaussConj (gaussPrimaryUnit (β₂ ^ 2))) = 1 by unfold gaussNormSq gaussConj; simpa [gaussNormSq] using d2.1, mul_one]
  have hsq : β₁ ^ 2 = u * β₂ ^ 2 := by rw [← d1.2.2, heq, show gaussPrimaryUnit (β₁ ^ 2) * gaussPrimaryPart (β₂ ^ 2) = gaussPrimaryUnit (β₁ ^ 2) * (1 * gaussPrimaryPart (β₂ ^ 2)) by ring, ← gaussUnit_mul_conj d2.1, show gaussPrimaryUnit (β₁ ^ 2) * ((gaussPrimaryUnit (β₂ ^ 2) * gaussConj (gaussPrimaryUnit (β₂ ^ 2))) * gaussPrimaryPart (β₂ ^ 2)) = u * (gaussPrimaryUnit (β₂ ^ 2) * gaussPrimaryPart (β₂ ^ 2)) by dsimp only [u]; ring, d2.2.2]
  have hns : gaussNormSq β₁ = gaussNormSq β₂ := by have hn := congrArg gaussNormSq hsq; rw [gaussNormSq_pow_eq, gaussNormSq_mul, hu, one_mul, gaussNormSq_pow_eq] at hn; exact le_antisymm (by nlinarith [gaussNormSq_nonneg β₁, gaussNormSq_nonneg β₂]) (by nlinarith [gaussNormSq_nonneg β₁, gaussNormSq_nonneg β₂])
  rcases gaussUnit_cases hu with hu1 | hu1 | hu1 | hu1
  · rw [hu1, show ({ re := 1, im := 0 } : GaussInt) = 1 from rfl, one_mul] at hsq
    exact (mul_eq_zero.mp (show (β₁ - β₂) * (β₁ + β₂) = 0 by linear_combination hsq)).elim sub_eq_zero.mp fun h => absurd (congrArg GaussInt.re h) (by simp; linarith [h₁.1, h₁.2, h₂.1, h₂.2])
  · rw [hu1, show ({ re := -1, im := 0 } : GaussInt) = -1 from rfl] at hsq; exfalso
    rcases mul_eq_zero.mp (show (β₁ - gaussI * β₂) * (β₁ + gaussI * β₂) = 0 by have hi2 : gaussI ^ 2 = -1 := (by ext <;> simp [gaussI, pow_two]); rw [show (β₁ - gaussI * β₂) * (β₁ + gaussI * β₂) = β₁ ^ 2 - gaussI ^ 2 * β₂ ^ 2 by ring, hsq, hi2]; ring) with h | h
    · have := congrArg GaussInt.re (sub_eq_zero.mp h); simp [gaussI, gauss_mul_re] at this; linarith [h₁.1, h₂.2]
    · have := congrArg GaussInt.im h; simp [gaussI, gauss_mul_im] at this; linarith [h₁.2, h₂.1]
  · rw [hu1] at hsq; exfalso; have hi := congrArg GaussInt.im hsq; simp [pow_two, gauss_mul_im] at hi
    exact int_sq_eq_mul_prime_absurd Nat.prime_two (by linarith [h₂.1] : β₂.re ≠ 0) (by unfold gaussNormSq at hns; show (β₁.re + β₁.im) ^ 2 = 2 * β₂.re ^ 2; linear_combination hns + hi)
  · rw [hu1] at hsq; exfalso; have hi := congrArg GaussInt.im hsq; simp [pow_two, gauss_mul_im] at hi
    exact int_sq_eq_mul_prime_absurd Nat.prime_two (by linarith [h₂.1] : β₂.re ≠ 0) (by unfold gaussNormSq at hns; show (β₁.re - β₁.im) ^ 2 = 2 * β₂.re ^ 2; linear_combination hns - hi)

theorem eisenPrimaryPart_sq_inj_on_S6 {β₁ β₂ : EisenInt} (h₁ : eisenInPrimaryS6 β₁) (h₂ : eisenInPrimaryS6 β₂) (heq : eisenPrimaryPart (β₁ ^ 2) = eisenPrimaryPart (β₂ ^ 2)) : β₁ = β₂ := by
  have hne1 : β₁ ≠ 0 := fun h0 => by have h := h₁.1; rw [h0] at h; norm_num at h
  have hne2 : β₂ ≠ 0 := fun h0 => by have h := h₂.1; rw [h0] at h; norm_num at h
  have d1 := eisenPrimaryDecompose (pow_ne_zero 2 hne1); have d2 := eisenPrimaryDecompose (pow_ne_zero 2 hne2); set u := eisenPrimaryUnit (β₁ ^ 2) * eisenConj (eisenPrimaryUnit (β₂ ^ 2)); have hu : eisenNormSq u = 1 := by rw [eisenNormSq_mul, d1.1, show eisenNormSq (eisenConj (eisenPrimaryUnit (β₂ ^ 2))) = 1 by have hd2 := d2.1; unfold eisenNormSq at hd2 ⊢; unfold eisenConj; dsimp only; linear_combination hd2, mul_one]
  have hsq : β₁ ^ 2 = u * β₂ ^ 2 := by rw [← d1.2.2, heq, show eisenPrimaryUnit (β₁ ^ 2) * eisenPrimaryPart (β₂ ^ 2) = eisenPrimaryUnit (β₁ ^ 2) * (1 * eisenPrimaryPart (β₂ ^ 2)) by ring, ← eisenUnit_mul_conj d2.1, show eisenPrimaryUnit (β₁ ^ 2) * ((eisenPrimaryUnit (β₂ ^ 2) * eisenConj (eisenPrimaryUnit (β₂ ^ 2))) * eisenPrimaryPart (β₂ ^ 2)) = u * (eisenPrimaryUnit (β₂ ^ 2) * eisenPrimaryPart (β₂ ^ 2)) by dsimp only [u]; ring, d2.2.2]
  have hneg_sq : ∀ v : EisenInt, eisenNormSq v = 1 → β₁ ^ 2 = -(v * β₂) ^ 2 → False := fun v hv hnsq => by
    set w := v * β₂; have hw_pos : 1 ≤ eisenNormSq w := (by rw [eisenNormSq_mul, hv, one_mul]; exact (eisenNormSq_pos_iff β₂).mpr hne2); set γ : EisenInt := β₁ * eisenConj w
    have hγ2 : γ ^ 2 = ⟨-(eisenNormSq w) ^ 2, 0⟩ := by have hmc : w * eisenConj w = ⟨eisenNormSq w, 0⟩ := (by ext <;> [ (simp [eisenConj, eisenNormSq, eisen_mul_re]; ring); (simp [eisenConj, eisen_mul_om]; ring) ]); rw [show γ ^ 2 = β₁ ^ 2 * eisenConj w ^ 2 by dsimp only [γ]; ring, hnsq, show -(w ^ 2) * eisenConj w ^ 2 = -((w * eisenConj w) ^ 2) by ring, hmc]; ext <;> simp [pow_two]
    have hom : γ.om * (2 * γ.re - γ.om) = 0 := (by have := congrArg EisenInt.om hγ2; simp [pow_two, eisen_mul_om] at this; linarith)
    have hre := congrArg EisenInt.re hγ2; simp [pow_two, eisen_mul_re] at hre
    rcases mul_eq_zero.mp hom with h0 | h2r
    · rw [h0] at hre; nlinarith [hw_pos]
    · have hre_ne : γ.re ≠ 0 := by intro h0; rw [h0] at h2r; have hγ0 : γ.om = 0 := (by linarith); rw [h0, hγ0] at hre; nlinarith [hw_pos]
      have hgo : γ.om = 2 * γ.re := by linarith
      have hsq3 : eisenNormSq w ^ 2 = (3 : ℤ) * γ.re ^ 2 := by rw [hgo] at hre; linear_combination hre
      exact int_sq_eq_mul_prime_absurd Nat.prime_three hre_ne hsq3
  rcases (eisenNormSq_eq_one_iff u).mp hu with hu1 | hu1 | hu1 | hu1 | hu1 | hu1
  · rw [hu1, one_mul] at hsq; exact (mul_eq_zero.mp (show (β₁ - β₂) * (β₁ + β₂) = 0 by linear_combination hsq)).elim sub_eq_zero.mp fun h => by have hr := congrArg EisenInt.re h; simp at hr; linarith [h₁.1, h₁.2, h₂.1, h₂.2]
  · rw [hu1] at hsq; exfalso; exact hneg_sq ⟨0, 1⟩ (by simp [eisenNormSq]) (by rw [hsq]; ext <;> simp [pow_two, eisen_mul_re, eisen_mul_om, eisenZeta6] <;> ring)
  · rw [hu1] at hsq; exfalso
    have hi : (⟨-1, -1⟩ : EisenInt) ^ 2 = ⟨0, 1⟩ := by ext <;> simp [pow_two, eisen_mul_re, eisen_mul_om]
    exact (mul_eq_zero.mp (show (β₁ - ⟨-1, -1⟩ * β₂) * (β₁ + ⟨-1, -1⟩ * β₂) = 0 by rw [show (β₁ - ⟨-1, -1⟩ * β₂) * (β₁ + ⟨-1, -1⟩ * β₂) = β₁ ^ 2 - (⟨-1, -1⟩ : EisenInt) ^ 2 * β₂ ^ 2 by ring, hsq, hi]; ring)).elim (fun h => by have := congrArg EisenInt.re (sub_eq_zero.mp h); simp [eisen_mul_re] at this; linarith [h₁.1, h₁.2, h₂.1]) (fun h => by have hr := congrArg EisenInt.re h; have ho := congrArg EisenInt.om h; simp [eisen_mul_re, eisen_mul_om] at hr ho; linarith [h₁.1, h₂.2])
  · rw [hu1] at hsq; exfalso; exact hneg_sq 1 (by simp [eisenNormSq]) (by rw [hsq]; ring)
  · rw [hu1] at hsq; exfalso
    have hi : (⟨0, 1⟩ : EisenInt) ^ 2 = ⟨-1, -1⟩ := by ext <;> simp [pow_two, eisen_mul_re, eisen_mul_om]
    exact (mul_eq_zero.mp (show (β₁ - ⟨0, 1⟩ * β₂) * (β₁ + ⟨0, 1⟩ * β₂) = 0 by rw [show (β₁ - ⟨0, 1⟩ * β₂) * (β₁ + ⟨0, 1⟩ * β₂) = β₁ ^ 2 - (⟨0, 1⟩ : EisenInt) ^ 2 * β₂ ^ 2 by ring, hsq, hi]; ring)).elim (fun h => by have := congrArg EisenInt.re (sub_eq_zero.mp h); simp [eisen_mul_re] at this; linarith [h₁.1, h₁.2, h₂.2]) (fun h => by have hr := congrArg EisenInt.re h; have ho := congrArg EisenInt.om h; simp [eisen_mul_re, eisen_mul_om] at hr ho; linarith [h₁.1, h₁.2, h₂.1, h₂.2])
  · rw [hu1] at hsq; exfalso; exact hneg_sq ⟨-1, -1⟩ (by simp [eisenNormSq]) (by rw [hsq]; ext <;> simp [pow_two, eisen_mul_re, eisen_mul_om] <;> ring)

-- SECTION 3: 2D `k`-ABSORBER, SMOOTH SQUARE-DILATED CONVOLUTION ON `Q₁`/`S₆` & `Model-B r = -1`
def ringPSSQ {R : Type*} [Monoid R] (IsPrim : R → Prop) (normSq : R → ℤ) (primaryPart : R → R) (α : R) : Prop := 2 ≤ normSq α ∧ ∃ β : R, IsPrim β ∧ 2 ≤ normSq β ∧ α = primaryPart (β ^ 2)
def ringEvenPB {R : Type*} [Monoid R] (normSq : R → ℤ) (IsPr : R → Prop) (bigOmega : R → ℕ) (α : R) : Prop := 2 ≤ normSq α ∧ (∀ π : R, IsPr π → ¬ (π ^ 2 ∣ α)) ∧ bigOmega α % 2 = 0
def ringMixedEven {R : Type*} [Monoid R] (IsPrim : R → Prop) (normSq : R → ℤ) (IsPr : R → Prop) (primaryPart : R → R) (bigOmega : R → ℕ) (α : R) : Prop :=
  ∃ a β : R, IsPrim a ∧ IsPrim β ∧ 2 ≤ normSq a ∧ (∀ π : R, IsPr π → ¬ (π ^ 2 ∣ a)) ∧ bigOmega a % 2 = 0 ∧ 2 ≤ normSq β ∧ α = primaryPart (a * β ^ 2)
def ringEvenOmega {R : Type*} (normSq : R → ℤ) (bigOmega : R → ℕ) (α : R) : Prop := 2 ≤ normSq α ∧ bigOmega α % 2 = 0
def ringSQA {R : Type*} [Monoid R] (IsPr : R → Prop) (primaryPart : R → R) (α : R) : Prop := ∃ π : R, IsPr π ∧ α = primaryPart (π ^ 2)
def ringPureP2 {R : Type*} [Monoid R] (IsPr : R → Prop) (primaryPart : R → R) (α : R) : Prop := ∃ π₁ π₂ : R, IsPr π₁ ∧ IsPr π₂ ∧ π₁ ≠ π₂ ∧ α = primaryPart (π₁ * π₂)
structure PrimaryRingSpec (R : Type*) [CommRing R] [NoZeroDivisors R] where
  normSq : R → ℤ
  hns_mul : ∀ a b : R, normSq (a * b) = normSq a * normSq b
  hns1 : normSq 1 = 1
  hns_pos : ∀ a : R, 0 < normSq a ↔ a ≠ 0
  IsPrim : R → Prop
  IsPr : R → Prop
  primaryPart : R → R
  primaryUnit : R → R
  bigOmega : R → ℕ
  hprim1 : IsPrim 1
  hbig1 : bigOmega 1 = 0
  hdec : ∀ {z : R}, z ≠ 0 → normSq (primaryUnit z) = 1 ∧ IsPrim (primaryPart z) ∧ primaryUnit z * primaryPart z = z
  hpart_unit : ∀ {u z : R}, normSq u = 1 → z ≠ 0 → primaryPart (u * z) = primaryPart z
  hunit_inv : ∀ {u : R}, normSq u = 1 → ∃ v : R, u * v = 1
  hprim_ne : ∀ {z : R}, IsPrim z → z ≠ 0
  hprim_one : ∀ {z : R}, IsPrim z → normSq z = 1 → z = 1
  hprim_dvd_eq : ∀ {a b : R}, IsPrim a → IsPrim b → normSq a = normSq b → a ∣ b → a = b
  hpr_prim : ∀ {π : R}, IsPr π → IsPrim π
  hpr_dvd_mul : ∀ {π a b : R}, IsPr π → π ∣ a * b → π ∣ a ∨ π ∣ b
  hpr_dvd_eq : ∀ {p q : R}, IsPr p → IsPr q → p ∣ q → p = q
  hpr_exists : ∀ {z : R}, IsPrim z → 2 ≤ normSq z → ∃ π : R, IsPr π ∧ π ∣ z
  hpr_ge2 : ∀ {π : R}, IsPr π → 2 ≤ normSq π
  hbig_mul : ∀ {x y : R}, IsPrim x → IsPrim y → bigOmega (primaryPart (x * y)) = bigOmega x + bigOmega y
  hbig_pr : ∀ {π : R}, IsPr π → bigOmega π = 1
  hsq_inj : ∀ {β₁ β₂ : R}, IsPrim β₁ → IsPrim β₂ → primaryPart (β₁ ^ 2) = primaryPart (β₂ ^ 2) → β₁ = β₂
lemma eisen_s6_eq_of_dvd_same_normSq {α₁ α₂ : EisenInt} (h1 : eisenInPrimaryS6 α₁) (h2 : eisenInPrimaryS6 α₂) (hns : eisenNormSq α₁ = eisenNormSq α₂) (hd : α₁ ∣ α₂) : α₁ = α₂ := by
  rcases hd with ⟨u, hu⟩; have hpos := (eisenNormSq_pos_iff α₁).mpr fun h0 => by have h := h1.1; rw [h0] at h; norm_num at h
  have hu_ns : eisenNormSq u = 1 := by have h := congrArg eisenNormSq hu; rw [eisenNormSq_mul, ← hns] at h; nlinarith
  rcases (eisenNormSq_eq_one_iff u).mp hu_ns with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hu, mul_one]
  · exfalso; have ho := h2.1; have hn := h2.2; rw [hu, eisen_mul_re, eisen_mul_om] at ho; rw [hu, eisen_mul_om] at hn; simp [eisenZeta6] at ho hn; linarith [h1.1, h1.2]
  all_goals exfalso; have ho := h2.1; have hn := h2.2; rw [hu, eisen_mul_re, eisen_mul_om] at ho; rw [hu, eisen_mul_om] at hn; simp at ho hn; linarith [h1.1, h1.2]
lemma eisenPrimaryPart_unit_mul {u z : EisenInt} (hu : eisenNormSq u = 1) (hz : z ≠ 0) : eisenPrimaryPart (u * z) = eisenPrimaryPart z := by
  have hu_ne : u ≠ 0 := fun h0 => by rw [h0] at hu; simp [eisenNormSq] at hu
  have d1 := eisenPrimaryDecompose (mul_ne_zero hu_ne hz); have d2 := eisenPrimaryDecompose hz
  have hns : eisenNormSq (eisenPrimaryPart (u * z)) = eisenNormSq (eisenPrimaryPart z) := by have h1 := congrArg eisenNormSq d1.2.2; have h2 := congrArg eisenNormSq d2.2.2; rw [eisenNormSq_mul, d1.1, one_mul] at h1; rw [eisenNormSq_mul, d2.1, one_mul] at h2; rw [h1, h2, eisenNormSq_mul, hu, one_mul]
  refine eisen_s6_eq_of_dvd_same_normSq d1.2.1 d2.2.1 hns ⟨eisenConj u * eisenConj (eisenPrimaryUnit z) * eisenPrimaryUnit (u * z), ?_⟩; have hc := congrArg (fun t => eisenConj u * eisenConj (eisenPrimaryUnit z) * t) (show u * (eisenPrimaryUnit z * eisenPrimaryPart z) = eisenPrimaryUnit (u * z) * eisenPrimaryPart (u * z) by rw [d2.2.2, d1.2.2])
  rw [show eisenPrimaryPart z = (u * eisenConj u) * ((eisenPrimaryUnit z * eisenConj (eisenPrimaryUnit z)) * eisenPrimaryPart z) by rw [eisenUnit_mul_conj hu, eisenUnit_mul_conj d2.1, one_mul, one_mul]]; linear_combination hc
noncomputable def q1Spec : PrimaryRingSpec GaussInt :=
  { normSq := gaussNormSq, hns_mul := gaussNormSq_mul, hns1 := rfl, hns_pos := gaussNormSq_pos_iff,
    IsPrim := gaussInPrimaryQ1, IsPr := isGaussPrimaryPrime, primaryPart := gaussPrimaryPart,
    primaryUnit := gaussPrimaryUnit, bigOmega := gaussBigOmega, hprim1 := ⟨by norm_num, by norm_num⟩,
    hbig1 := gaussBigOmega_unit rfl, hdec := fun hz => gaussPrimaryDecompose hz,
    hpart_unit := fun hu hz => gaussPrimaryPart_unit_mul hu hz, hunit_inv := fun hu => ⟨gaussConj _, gaussUnit_mul_conj hu⟩,
    hprim_ne := fun hz => q1_ne_zero hz, hprim_one := q1_eq_one_of_normSq_eq_one,
    hprim_dvd_eq := fun h1 h2 hns hd => gauss_q1_eq_of_dvd_same_normSq h1 h2 hns hd, hpr_prim := fun hπ => hπ.1,
    hpr_dvd_mul := fun hπ hd => gaussPrimaryPrime_dvd_mul hπ hd, hpr_dvd_eq := fun hp hq hd => hq.2.2 _ hp.1 hp.2.1 hd,
    hpr_exists := fun _ hz2 => by obtain ⟨π, hπ, hd, _⟩ := exists_gaussPrimaryPrime_dvd hz2; exact ⟨π, hπ, hd⟩,
    hpr_ge2 := fun hπ => hπ.2.1, hbig_mul := fun hx hy => (gaussBigOmega_Q1_mul_additive hx hy).1,
    hbig_pr := fun hπ => gaussBigOmega_prime hπ, hsq_inj := fun h1 h2 heq => gaussPrimaryPart_sq_inj_on_Q1 h1 h2 heq }
noncomputable def s6Spec : PrimaryRingSpec EisenInt :=
  { normSq := eisenNormSq, hns_mul := eisenNormSq_mul, hns1 := by simp [eisenNormSq], hns_pos := eisenNormSq_pos_iff,
    IsPrim := eisenInPrimaryS6, IsPr := isEisenPrimaryPrime, primaryPart := eisenPrimaryPart,
    primaryUnit := eisenPrimaryUnit, bigOmega := eisenBigOmega, hprim1 := ⟨by norm_num, by norm_num⟩,
    hbig1 := eisenBigOmega_eq_length (ps := []) (by intro h0; have := congrArg EisenInt.re h0; norm_num at this) ⟨fun _ h => by simp at h, 1, by simp [eisenNormSq], by simp⟩,
    hdec := fun hz => eisenPrimaryDecompose hz, hpart_unit := fun hu hz => eisenPrimaryPart_unit_mul hu hz,
    hunit_inv := fun hu => ⟨eisenConj _, eisenUnit_mul_conj hu⟩,
    hprim_ne := fun hz h0 => by have h := hz.1; rw [h0] at h; norm_num at h,
    hprim_one := s6_eq_one_of_normSq_eq_one, hprim_dvd_eq := fun h1 h2 hns hd => eisen_s6_eq_of_dvd_same_normSq h1 h2 hns hd,
    hpr_prim := fun hπ => hπ.1, hpr_dvd_mul := fun hπ hd => isEisenPrimaryPrime_dvd_mul hπ hd,
    hpr_dvd_eq := fun hp hq hd => hq.2.2 _ hp.1 hp.2.1 hd,
    hpr_exists := fun _ hz2 => by
      obtain ⟨ps, hps⟩ := exists_isEisenPrimeList _ _ rfl (by linarith)
      rcases ps with _ | ⟨π, rest⟩
      · exfalso; obtain ⟨u, hu, hz⟩ := hps.2; have := congrArg eisenNormSq hz; rw [eisenNormSq_mul, hu, one_mul, List.prod_nil, show eisenNormSq (1 : EisenInt) = 1 by simp [eisenNormSq]] at this; linarith
      · obtain ⟨u, _, hz⟩ := hps.2; exact ⟨π, hps.1 π (by simp), ⟨u * rest.prod, by rw [hz]; simp only [List.prod_cons]; ring⟩⟩,
    hpr_ge2 := fun hπ => hπ.2.1, hbig_mul := fun hx hy => (eisenBigOmega_S6_mul_additive hx hy).1,
    hbig_pr := fun hπ => eisenBigOmega_prime hπ, hsq_inj := fun h1 h2 heq => eisenPrimaryPart_sq_inj_on_S6 h1 h2 heq }
lemma spec_part_norm {R : Type*} [CommRing R] [NoZeroDivisors R] (S : PrimaryRingSpec R) {z : R} (hz : z ≠ 0) : S.normSq (S.primaryPart z) = S.normSq z := by have d := S.hdec hz; have h := congrArg S.normSq d.2.2; rw [S.hns_mul, d.1, one_mul] at h; exact h
private lemma spec_prim_self {R : Type*} [CommRing R] [NoZeroDivisors R] (S : PrimaryRingSpec R) {z : R} (hz : S.IsPrim z) : S.primaryPart z = z := S.hprim_dvd_eq (S.hdec (S.hprim_ne hz)).2.1 hz (spec_part_norm S (S.hprim_ne hz)) ⟨S.primaryUnit z, by rw [mul_comm, (S.hdec (S.hprim_ne hz)).2.2]⟩
private lemma spec_part_mul_left {R : Type*} [CommRing R] [NoZeroDivisors R] (S : PrimaryRingSpec R) {x y : R} (hx : x ≠ 0) (hy : y ≠ 0) : S.primaryPart (S.primaryPart x * y) = S.primaryPart (x * y) := by have d := S.hdec hx; have h := congrArg (fun t => S.primaryPart (t * y)) d.2.2; rw [mul_assoc, S.hpart_unit d.1 (mul_ne_zero (S.hprim_ne d.2.1) hy)] at h; exact h
private lemma spec_part_mul_right {R : Type*} [CommRing R] [NoZeroDivisors R] (S : PrimaryRingSpec R) {x y : R} (hx : x ≠ 0) (hy : y ≠ 0) : S.primaryPart (x * S.primaryPart y) = S.primaryPart (x * y) := by rw [mul_comm x (S.primaryPart y), spec_part_mul_left S hy hx, mul_comm]
private lemma spec_part_pow {R : Type*} [CommRing R] [NoZeroDivisors R] (S : PrimaryRingSpec R) {x : R} (m : ℕ) (hx : x ≠ 0) : S.primaryPart (S.primaryPart x ^ m) = S.primaryPart (x ^ m) := by induction m with | zero => simp | succ j ih => have hp := S.hprim_ne (S.hdec hx).2.1; rw [pow_succ, pow_succ, ← spec_part_mul_left S (pow_ne_zero j hp) hp, ih, spec_part_mul_left S (pow_ne_zero j hx) hp, spec_part_mul_right S (pow_ne_zero j hx) hx]
lemma spec_part_dvd {R : Type*} [CommRing R] [NoZeroDivisors R] (S : PrimaryRingSpec R) {z π : R} (hz : z ≠ 0) : π ∣ S.primaryPart z ↔ π ∣ z :=
  ⟨fun ⟨c, hc⟩ => ⟨S.primaryUnit z * c, by nth_rw 1 [← (S.hdec hz).2.2]; rw [hc]; ring⟩,
   fun ⟨c, hc⟩ => by obtain ⟨v, hv⟩ := S.hunit_inv (S.hdec hz).1; exact ⟨v * c, by rw [← one_mul (S.primaryPart z), ← hv, show (S.primaryUnit z * v) * S.primaryPart z = v * (S.primaryUnit z * S.primaryPart z) by ring, (S.hdec hz).2.2, hc]; ring⟩⟩
lemma spec_cancel_left {R : Type*} [CommRing R] [NoZeroDivisors R] (S : PrimaryRingSpec R) {x y₁ y₂ : R} (hx : x ≠ 0) (hy1 : S.IsPrim y₁) (hy2 : S.IsPrim y₂) (heq : S.primaryPart (x * y₁) = S.primaryPart (x * y₂)) : y₁ = y₂ := by
  have d1 := S.hdec (mul_ne_zero hx (S.hprim_ne hy1)); have d2 := S.hdec (mul_ne_zero hx (S.hprim_ne hy2)); obtain ⟨v, hv⟩ := S.hunit_inv d2.1; have hu : S.normSq (S.primaryUnit (x * y₁) * v) = 1 := by have h := congrArg S.normSq hv; rw [S.hns_mul, d2.1, one_mul, S.hns1] at h; rw [S.hns_mul, d1.1, h, mul_one]
  have hrel : (S.primaryUnit (x * y₁) * v) * y₂ = y₁ := mul_left_cancel₀ hx (by rw [show x * (S.primaryUnit (x * y₁) * v * y₂) = S.primaryUnit (x * y₁) * v * (x * y₂) by ring, ← d2.2.2, ← heq, show S.primaryUnit (x * y₁) * v * (S.primaryUnit (x * y₂) * S.primaryPart (x * y₁)) = (S.primaryUnit (x * y₂) * v) * (S.primaryUnit (x * y₁) * S.primaryPart (x * y₁)) by ring, hv, one_mul, d1.2.2])
  exact (S.hprim_dvd_eq hy2 hy1 (by have h := congrArg S.normSq hrel.symm; rw [S.hns_mul, hu, one_mul] at h; exact h.symm) ⟨S.primaryUnit (x * y₁) * v, by nth_rw 1 [← hrel]; ring⟩).symm
lemma spec_kPowerAbsorber_exists_unique {R : Type*} [CommRing R] [NoZeroDivisors R] (S : PrimaryRingSpec R) {k : ℕ} (hk : 1 ≤ k) : (∀ (n : ℕ) (α : R), (S.normSq α).toNat = n → S.IsPrim α → ∃ a T : R, S.IsPrim a ∧ (∀ π, S.IsPr π → ¬ (π ^ k ∣ a)) ∧ S.IsPrim T ∧ α = S.primaryPart (a * T ^ k)) ∧ (∀ (n : ℕ) (a₁ T₁ a₂ T₂ : R), (S.normSq T₁).toNat = n → S.IsPrim a₁ → (∀ π, S.IsPr π → ¬ (π ^ k ∣ a₁)) → S.IsPrim T₁ → S.IsPrim a₂ → (∀ π, S.IsPr π → ¬ (π ^ k ∣ a₂)) → S.IsPrim T₂ → S.primaryPart (a₁ * T₁ ^ k) = S.primaryPart (a₂ * T₂ ^ k) → a₁ = a₂ ∧ T₁ = T₂) := by
  have hpr_ne : ∀ {π : R}, S.IsPr π → π ≠ 0 := fun hπ => (S.hns_pos _).mp (by linarith [S.hpr_ge2 hπ])
  have hpow_dvd_mul : ∀ {π A B : R} (m : ℕ), S.IsPr π → ¬ (π ∣ B) → π ^ m ∣ A * B → π ^ m ∣ A := fun {π A B} m hπ hnd => by induction m generalizing A with | zero => intro _; simp | succ j ih => intro h; obtain ⟨A', rfl⟩ := (S.hpr_dvd_mul hπ (dvd_trans ⟨π ^ j, by rw [pow_succ, mul_comm]⟩ h)).resolve_right hnd; rw [mul_assoc, pow_succ'] at h; obtain ⟨q, hq⟩ := h; obtain ⟨r, hr⟩ := ih ⟨q, mul_left_cancel₀ (hpr_ne hπ) (by rw [hq]; ring)⟩; exact ⟨r, by rw [hr, pow_succ']; ring⟩
  have hns_pow : ∀ (x : R) (m : ℕ), S.normSq (x ^ m) = S.normSq x ^ m := fun x m => by induction m with | zero => simpa using S.hns1 | succ j ih => rw [pow_succ, S.hns_mul, ih, pow_succ]
  constructor
  · intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro α hn hα
      by_cases hkf : ∀ π, S.IsPr π → ¬ (π ^ k ∣ α)
      · exact ⟨α, 1, hα, hkf, S.hprim1, by rw [one_pow, mul_one, spec_prim_self S hα]⟩
      · push Not at hkf
        obtain ⟨π, hπ, ⟨β', hαeq⟩⟩ := hkf; have hβ'_ne : β' ≠ 0 := fun h0 => S.hprim_ne hα (by rw [hαeq, h0, mul_zero])
        have hπk_ge2 : 2 ≤ S.normSq (π ^ k) := by rw [hns_pow]; exact (show (2 : ℤ) ≤ S.normSq π ^ 1 by simpa using S.hpr_ge2 hπ).trans (pow_le_pow_right₀ (by linarith [S.hpr_ge2 hπ]) hk)
        have hlt_n : (S.normSq (S.primaryPart β')).toNat < n := by rw [← hn, ← Int.ofNat_lt, Int.toNat_of_nonneg (by rw [spec_part_norm S hβ'_ne]; exact ((S.hns_pos _).mpr hβ'_ne).le), Int.toNat_of_nonneg ((S.hns_pos _).mpr (S.hprim_ne hα)).le, spec_part_norm S hβ'_ne, hαeq, S.hns_mul]; nlinarith [(S.hns_pos _).mpr hβ'_ne]
        obtain ⟨a, T', ha, haf, hT', hβ_eq⟩ := ih _ hlt_n (S.primaryPart β') rfl (S.hdec hβ'_ne).2.1; have hπT_ne := mul_ne_zero (hpr_ne hπ) (S.hprim_ne hT'); refine ⟨a, S.primaryPart (π * T'), ha, haf, (S.hdec hπT_ne).2.1, ?_⟩
        calc α = S.primaryPart α := (spec_prim_self S hα).symm
          _ = S.primaryPart (π ^ k * β') := by rw [hαeq]
          _ = S.primaryPart (π ^ k * S.primaryPart β') := (spec_part_mul_right S (pow_ne_zero k (hpr_ne hπ)) hβ'_ne).symm
          _ = S.primaryPart (π ^ k * S.primaryPart (a * T' ^ k)) := by rw [← hβ_eq]
          _ = S.primaryPart (π ^ k * (a * T' ^ k)) := spec_part_mul_right S (pow_ne_zero k (hpr_ne hπ)) (mul_ne_zero (S.hprim_ne ha) (pow_ne_zero k (S.hprim_ne hT')))
          _ = S.primaryPart (a * (π * T') ^ k) := by rw [show π ^ k * (a * T' ^ k) = a * (π * T') ^ k by ring]
          _ = S.primaryPart (a * S.primaryPart ((π * T') ^ k)) := (spec_part_mul_right S (S.hprim_ne ha) (pow_ne_zero k hπT_ne)).symm
          _ = S.primaryPart (a * S.primaryPart (S.primaryPart (π * T') ^ k)) := by rw [spec_part_pow S k hπT_ne]
          _ = S.primaryPart (a * S.primaryPart (π * T') ^ k) := spec_part_mul_right S (S.hprim_ne ha) (pow_ne_zero k (S.hprim_ne (S.hdec hπT_ne).2.1))
  · intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro a₁ T₁ a₂ T₂ hn ha1 ha1f hT1 ha2 ha2f hT2 heq
      have hT1_pos := Int.add_one_le_of_lt ((S.hns_pos T₁).mpr (S.hprim_ne hT1)); have hT2_pos := Int.add_one_le_of_lt ((S.hns_pos T₂).mpr (S.hprim_ne hT2)); rcases eq_or_lt_of_le hT1_pos with h1 | hgt1
      · have hT1_1 := S.hprim_one hT1 h1.symm; by_cases h2 : S.normSq T₂ = 1
        · have hT2_1 := S.hprim_one hT2 h2; refine ⟨?_, hT1_1.trans hT2_1.symm⟩; rw [hT1_1, hT2_1, one_pow, mul_one, mul_one, spec_prim_self S ha1, spec_prim_self S ha2] at heq; exact heq
        · exfalso; obtain ⟨π, hπ, hdvd⟩ := S.hpr_exists hT2 (Int.add_one_le_of_lt (lt_of_le_of_ne hT2_pos (Ne.symm h2))); exact ha1f π hπ (by rw [show a₁ = S.primaryPart (a₁ * T₁ ^ k) by rw [hT1_1, one_pow, mul_one, spec_prim_self S ha1], heq, spec_part_dvd S (mul_ne_zero (S.hprim_ne ha2) (pow_ne_zero k (S.hprim_ne hT2)))]; exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hdvd k) a₂)
      · obtain ⟨π, hπ, ⟨S₁', hT1_eq⟩⟩ := S.hpr_exists hT1 (by linarith)
        have hπk_dvd : π ^ k ∣ a₂ * T₂ ^ k := (spec_part_dvd S (mul_ne_zero (S.hprim_ne ha2) (pow_ne_zero k (S.hprim_ne hT2)))).mp (heq ▸ (spec_part_dvd S (mul_ne_zero (S.hprim_ne ha1) (pow_ne_zero k (S.hprim_ne hT1)))).mpr (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd ⟨S₁', hT1_eq⟩ k) a₁))
        have hpr_dvd_pow : ∀ m : ℕ, π ∣ T₂ ^ m → π ∣ T₂ := fun m hm => by induction m with | zero => simp at hm; exact absurd hm (fun ⟨c, hc⟩ => by have h1 := congrArg S.normSq hc; rw [S.hns1, S.hns_mul] at h1; nlinarith [S.hpr_ge2 hπ, (S.hns_pos c).mpr (fun h0 => by rw [h0, mul_zero] at hc; exact S.hprim_ne S.hprim1 hc)]) | succ j ihj => exact (S.hpr_dvd_mul hπ (by rwa [pow_succ] at hm)).elim ihj id
        obtain ⟨S₂', hT2_eq⟩ : π ∣ T₂ := by by_contra hnd; exact ha2f π hπ (hpow_dvd_mul k hπ (fun hpow => hnd (hpr_dvd_pow k hpow)) hπk_dvd)
        have hS1'_ne : S₁' ≠ 0 := fun h0 => S.hprim_ne hT1 (by rw [hT1_eq, h0, mul_zero]); have hS2'_ne : S₂' ≠ 0 := fun h0 => S.hprim_ne hT2 (by rw [hT2_eq, h0, mul_zero]); set S₁ := S.primaryPart S₁'; set S₂ := S.primaryPart S₂'; have hS1 := (S.hdec hS1'_ne).2.1; have hS2 := (S.hdec hS2'_ne).2.1
        have hrew : ∀ (a T s s' : R), S.IsPrim a → S.IsPrim T → S.IsPrim s → s = S.primaryPart s' → s' ≠ 0 → T = π * s' → S.primaryPart (a * T ^ k) = S.primaryPart (π ^ k * S.primaryPart (a * s ^ k)) := fun a T s s' ha hT hs hss' hs'ne hTs' => by
          rw [spec_part_mul_right S (pow_ne_zero k (hpr_ne hπ)) (mul_ne_zero (S.hprim_ne ha) (pow_ne_zero k (S.hprim_ne hs))), show π ^ k * (a * s ^ k) = a * (π * s) ^ k by ring, ← spec_part_mul_right S (S.hprim_ne ha) (pow_ne_zero k (mul_ne_zero (hpr_ne hπ) (S.hprim_ne hs))), ← spec_part_pow S k (mul_ne_zero (hpr_ne hπ) (S.hprim_ne hs)), hss', spec_part_mul_right S (hpr_ne hπ) hs'ne, ← hTs', spec_part_pow S k (S.hprim_ne hT), spec_part_mul_right S (S.hprim_ne ha) (pow_ne_zero k (S.hprim_ne hT))]
        have hsub_eq := spec_cancel_left S (pow_ne_zero k (hpr_ne hπ)) (S.hdec (mul_ne_zero (S.hprim_ne ha1) (pow_ne_zero k (S.hprim_ne hS1)))).2.1 (S.hdec (mul_ne_zero (S.hprim_ne ha2) (pow_ne_zero k (S.hprim_ne hS2)))).2.1 ((hrew a₁ T₁ S₁ S₁' ha1 hT1 hS1 rfl hS1'_ne hT1_eq).symm.trans (heq.trans (hrew a₂ T₂ S₂ S₂' ha2 hT2 hS2 rfl hS2'_ne hT2_eq)))
        have hlt_n : (S.normSq S₁).toNat < n := by rw [← hn, ← Int.ofNat_lt, Int.toNat_of_nonneg (by rw [spec_part_norm S hS1'_ne]; exact ((S.hns_pos _).mpr hS1'_ne).le), Int.toNat_of_nonneg (by linarith [hT1_pos] : 0 ≤ S.normSq T₁), spec_part_norm S hS1'_ne, hT1_eq, S.hns_mul]; nlinarith [S.hpr_ge2 hπ, (S.hns_pos S₁').mpr hS1'_ne]
        obtain ⟨ha_eq, hS_eq⟩ := ih _ hlt_n a₁ S₁ a₂ S₂ rfl ha1 ha1f hS1 ha2 ha2f hS2 hsub_eq; exact ⟨ha_eq, by rw [← spec_prim_self S hT1, hT1_eq, ← spec_part_mul_right S (hpr_ne hπ) hS1'_ne, show S.primaryPart S₁' = S₁ from rfl, hS_eq, show S₂ = S.primaryPart S₂' from rfl, spec_part_mul_right S (hpr_ne hπ) hS2'_ne, ← hT2_eq, spec_prim_self S hT2]⟩

theorem q1_kPowerAbsorber_exists_unique {k : ℕ} (hk : 1 ≤ k) : (∀ (n : ℕ) (α : GaussInt), (gaussNormSq α).toNat = n → gaussInPrimaryQ1 α → ∃ a T : GaussInt, gaussInPrimaryQ1 a ∧ (∀ π, isGaussPrimaryPrime π → ¬ (π ^ k ∣ a)) ∧ gaussInPrimaryQ1 T ∧ α = gaussPrimaryPart (a * T ^ k)) ∧ (∀ (n : ℕ) (a₁ T₁ a₂ T₂ : GaussInt), (gaussNormSq T₁).toNat = n → gaussInPrimaryQ1 a₁ → (∀ π, isGaussPrimaryPrime π → ¬ (π ^ k ∣ a₁)) → gaussInPrimaryQ1 T₁ → gaussInPrimaryQ1 a₂ → (∀ π, isGaussPrimaryPrime π → ¬ (π ^ k ∣ a₂)) → gaussInPrimaryQ1 T₂ → gaussPrimaryPart (a₁ * T₁ ^ k) = gaussPrimaryPart (a₂ * T₂ ^ k) → a₁ = a₂ ∧ T₁ = T₂) := spec_kPowerAbsorber_exists_unique q1Spec hk
theorem s6_kPowerAbsorber_exists_unique {k : ℕ} (hk : 1 ≤ k) : (∀ (n : ℕ) (α : EisenInt), (eisenNormSq α).toNat = n → eisenInPrimaryS6 α → ∃ a T : EisenInt, eisenInPrimaryS6 a ∧ (∀ π, isEisenPrimaryPrime π → ¬ (π ^ k ∣ a)) ∧ eisenInPrimaryS6 T ∧ α = eisenPrimaryPart (a * T ^ k)) ∧ (∀ (n : ℕ) (a₁ T₁ a₂ T₂ : EisenInt), (eisenNormSq T₁).toNat = n → eisenInPrimaryS6 a₁ → (∀ π, isEisenPrimaryPrime π → ¬ (π ^ k ∣ a₁)) → eisenInPrimaryS6 T₁ → eisenInPrimaryS6 a₂ → (∀ π, isEisenPrimaryPrime π → ¬ (π ^ k ∣ a₂)) → eisenInPrimaryS6 T₂ → eisenPrimaryPart (a₁ * T₁ ^ k) = eisenPrimaryPart (a₂ * T₂ ^ k) → a₁ = a₂ ∧ T₁ = T₂) := spec_kPowerAbsorber_exists_unique s6Spec hk
lemma spec_evenOmega_conv_and_modelB {R : Type*} [CommRing R] [NoZeroDivisors R] (S : PrimaryRingSpec R) (w : R → ℂ) (hw_part : ∀ {z : R}, z ≠ 0 → w (S.primaryPart z) = w z) (hw_mul : ∀ {x y : R}, x ≠ 0 → y ≠ 0 → w (x * y) = w x * w y) (φ : ℝ → ℂ) (X : ℝ) (hsum : Summable fun α : {α : R // S.IsPrim α} => ‖w α.1 * φ ((S.normSq α.1 : ℝ) / X)‖) : let f : R → ℂ := fun α => w α * φ ((S.normSq α : ℝ) / X)
    let S_Ev := ∑' α : {α : R // S.IsPrim α}, if ringEvenOmega S.normSq S.bigOmega α.1 then f α.1 else 0; let S_PS := ∑' α : {α : R // S.IsPrim α}, if ringPSSQ S.IsPrim S.normSq S.primaryPart α.1 then f α.1 else 0; let S_PB := ∑' α : {α : R // S.IsPrim α}, if ringEvenPB S.normSq S.IsPr S.bigOmega α.1 then f α.1 else 0; let S_Mx := ∑' α : {α : R // S.IsPrim α}, if ringMixedEven S.IsPrim S.normSq S.IsPr S.primaryPart S.bigOmega α.1 then f α.1 else 0
    let S_MB := ∑' α : {α : R // S.IsPrim α}, if ringEvenOmega S.normSq S.bigOmega α.1 then (if ∀ π, S.IsPr π → ¬ (π ^ 2 ∣ α.1) then (1 : ℂ) else -1) * f α.1 else 0; S_Ev = S_PS + S_PB + S_Mx ∧ S_MB + S_Ev = 2 * S_PB ∧
    S_Mx = ∑' β : {β : R // S.IsPrim β}, (if 2 ≤ S.normSq β.1 then w (β.1 ^ 2) * ∑' a : {a : R // S.IsPrim a}, (if ringEvenPB S.normSq S.IsPr S.bigOmega a.1 then w a.1 * φ ((S.normSq a.1 : ℝ) / (X / (S.normSq β.1 : ℝ) ^ 2)) else 0) else 0) ∧
    S_PS + S_Mx = ∑' β : {β : R // S.IsPrim β}, (if 2 ≤ S.normSq β.1 then w (β.1 ^ 2) * ∑' a : {a : R // S.IsPrim a}, (if (∀ π, S.IsPr π → ¬ (π ^ 2 ∣ a.1)) ∧ S.bigOmega a.1 % 2 = 0 then w a.1 * φ ((S.normSq a.1 : ℝ) / (X / (S.normSq β.1 : ℝ) ^ 2)) else 0) else 0) := by
  have hk2 := spec_kPowerAbsorber_exists_unique S (k := 2) (by norm_num); have h1f : ∀ π, S.IsPr π → ¬ (π ^ 2 ∣ (1 : R)) := fun π hπ ⟨c, hc⟩ => by have h1 := congrArg S.normSq hc; rw [S.hns1, S.hns_mul, pow_two, S.hns_mul] at h1; nlinarith [S.hpr_ge2 hπ, (S.hns_pos c).mpr (fun h0 => by rw [h0, mul_zero] at hc; exact S.hprim_ne S.hprim1 hc)]
  have hbig_sq_even : ∀ {a β : R}, S.IsPrim a → S.IsPrim β → S.bigOmega (S.primaryPart (a * β ^ 2)) % 2 = S.bigOmega a % 2 := fun {a β} ha hβ => by
    have hβ2_ne := pow_ne_zero 2 (S.hprim_ne hβ)
    have h2 : S.bigOmega (S.primaryPart (β ^ 2)) = 2 * S.bigOmega β := by rw [pow_two, S.hbig_mul hβ hβ]; ring
    rw [show S.primaryPart (a * β ^ 2) = S.primaryPart (a * S.primaryPart (β ^ 2)) from (spec_part_mul_right S (S.hprim_ne ha) hβ2_ne).symm, S.hbig_mul ha (S.hdec hβ2_ne).2.1, h2, Nat.add_mul_mod_self_left]
  have hpart_eq : ∀ α : {α : R // S.IsPrim α}, (if ringEvenOmega S.normSq S.bigOmega α.1 then w α.1 * φ ((S.normSq α.1 : ℝ) / X) else 0) =
      (if ringPSSQ S.IsPrim S.normSq S.primaryPart α.1 then w α.1 * φ ((S.normSq α.1 : ℝ) / X) else 0) + ((if ringEvenPB S.normSq S.IsPr S.bigOmega α.1 then w α.1 * φ ((S.normSq α.1 : ℝ) / X) else 0) + (if ringMixedEven S.IsPrim S.normSq S.IsPr S.primaryPart S.bigOmega α.1 then w α.1 * φ ((S.normSq α.1 : ℝ) / X) else 0)) := fun α => by
    obtain ⟨a, β, ha, haf, hβ, hαeq⟩ := hk2.1 _ α.1 rfl α.2; have hbig_a : S.bigOmega α.1 % 2 = S.bigOmega a % 2 := by rw [hαeq]; exact hbig_sq_even ha hβ
    have ha_pos := Int.add_one_le_of_lt ((S.hns_pos a).mpr (S.hprim_ne ha)); have hβ_pos := Int.add_one_le_of_lt ((S.hns_pos β).mpr (S.hprim_ne hβ)); have hnot_sf : 2 ≤ S.normSq β → ¬ (∀ π, S.IsPr π → ¬ (π ^ 2 ∣ α.1)) := fun hβ2 hsf => by obtain ⟨π, hπ, hd⟩ := S.hpr_exists hβ hβ2; exact hsf π hπ (by rw [hαeq, spec_part_dvd S (mul_ne_zero (S.hprim_ne ha) (pow_ne_zero 2 (S.hprim_ne hβ)))]; exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hd 2) a)
    by_cases hev : ringEvenOmega S.normSq S.bigOmega α.1
    · rcases eq_or_lt_of_le ha_pos with ha1 | ha2 <;> rcases eq_or_lt_of_le hβ_pos with hβ1 | hβ2
      · exfalso; have ha1' := S.hprim_one ha ha1.symm; have hβ1' := S.hprim_one hβ hβ1.symm; have hα1 : α.1 = 1 := (by rw [hαeq, ha1', hβ1', one_pow, mul_one, spec_prim_self S S.hprim1]); have := hev.1; rw [hα1, S.hns1] at this; linarith
      · have ha1' := S.hprim_one ha ha1.symm; have hps : ringPSSQ S.IsPrim S.normSq S.primaryPart α.1 := ⟨hev.1, β, hβ, by linarith, by rwa [ha1', one_mul] at hαeq⟩
        have hnpb : ¬ ringEvenPB S.normSq S.IsPr S.bigOmega α.1 := fun hpb => hnot_sf (by linarith) hpb.2.1; have hnmx : ¬ ringMixedEven S.IsPrim S.normSq S.IsPr S.primaryPart S.bigOmega α.1 := by rintro ⟨a₂, β₂, ha₂, hβ₂, ha22, ha2f, _, _, he2⟩; have := (hk2.2 _ a₂ β₂ a β rfl ha₂ ha2f hβ₂ ha haf hβ (he2.symm.trans hαeq)).1; rw [this, ha1', S.hns1] at ha22; linarith
        simp [hev, hps, hnpb, hnmx]
      · have hβ1' := S.hprim_one hβ hβ1.symm; have ha_eq : α.1 = a := by rw [hαeq, hβ1', one_pow, mul_one, spec_prim_self S ha]
        have hpb : ringEvenPB S.normSq S.IsPr S.bigOmega α.1 := ⟨hev.1, fun π hπ => ha_eq ▸ haf π hπ, hev.2⟩; have hnps : ¬ ringPSSQ S.IsPrim S.normSq S.primaryPart α.1 := by rintro ⟨_, β₂, hβ₂, hβ22, he2⟩; have := (hk2.2 _ 1 β₂ a β rfl S.hprim1 h1f hβ₂ ha haf hβ (by rw [one_mul, ← he2, hαeq])).2; rw [this, hβ1', S.hns1] at hβ22; linarith
        have hnmx : ¬ ringMixedEven S.IsPrim S.normSq S.IsPr S.primaryPart S.bigOmega α.1 := by rintro ⟨a₂, β₂, ha₂, hβ₂, _, ha2f, _, hβ22, he2⟩; have := (hk2.2 _ a₂ β₂ a β rfl ha₂ ha2f hβ₂ ha haf hβ (he2.symm.trans hαeq)).2; rw [this, hβ1', S.hns1] at hβ22; linarith
        simp [hev, hpb, hnps, hnmx]
      · have hmx : ringMixedEven S.IsPrim S.normSq S.IsPr S.primaryPart S.bigOmega α.1 := ⟨a, β, ha, hβ, by linarith, haf, by rw [← hbig_a]; exact hev.2, by linarith, hαeq⟩
        have hnpb : ¬ ringEvenPB S.normSq S.IsPr S.bigOmega α.1 := fun hpb => hnot_sf (by linarith) hpb.2.1; have hnps : ¬ ringPSSQ S.IsPrim S.normSq S.primaryPart α.1 := by rintro ⟨_, β₂, hβ₂, _, he2⟩; have := (hk2.2 _ 1 β₂ a β rfl S.hprim1 h1f hβ₂ ha haf hβ (by rw [one_mul, ← he2, hαeq])).1; rw [← this, S.hns1] at ha2; linarith
        simp [hev, hmx, hnpb, hnps]
    · have hnps : ¬ ringPSSQ S.IsPrim S.normSq S.primaryPart α.1 := by rintro ⟨h2, β₂, hβ₂, _, heq⟩; exact hev ⟨h2, by rw [heq, ← one_mul (β₂ ^ 2), hbig_sq_even S.hprim1 hβ₂, S.hbig1]⟩
      have hnpb : ¬ ringEvenPB S.normSq S.IsPr S.bigOmega α.1 := fun hpb => hev ⟨hpb.1, hpb.2.2⟩
      have hnmx : ¬ ringMixedEven S.IsPrim S.normSq S.IsPr S.primaryPart S.bigOmega α.1 := by rintro ⟨a₂, β₂, ha₂, hβ₂, ha22, _, hev2, hβ22, heq⟩; refine hev ⟨?_, by rw [heq, hbig_sq_even ha₂ hβ₂]; exact hev2⟩; rw [heq, spec_part_norm S (mul_ne_zero (S.hprim_ne ha₂) (pow_ne_zero 2 (S.hprim_ne hβ₂))), S.hns_mul, pow_two, S.hns_mul]; nlinarith
      simp [hev, hnps, hnpb, hnmx]
  have hs_sub : ∀ (P : R → Prop) [DecidablePred P], Summable fun α : {α : R // S.IsPrim α} => if P α.1 then w α.1 * φ ((S.normSq α.1 : ℝ) / X) else 0 := fun P _ => hsum.of_norm_bounded fun α => by by_cases h : P α.1 <;> simp [h]; positivity
  have hs_mb : Summable fun α : {α : R // S.IsPrim α} => if ringEvenOmega S.normSq S.bigOmega α.1 then (if ∀ π, S.IsPr π → ¬ (π ^ 2 ∣ α.1) then (1 : ℂ) else -1) * (w α.1 * φ ((S.normSq α.1 : ℝ) / X)) else 0 := hsum.of_norm_bounded fun α => by split_ifs <;> first | rw [one_mul] | rw [neg_one_mul, norm_neg] | (rw [norm_zero]; exact norm_nonneg _)
  have h1 : (∑' α : {α : R // S.IsPrim α}, if ringEvenOmega S.normSq S.bigOmega α.1 then w α.1 * φ ((S.normSq α.1 : ℝ) / X) else 0) =
      (∑' α : {α : R // S.IsPrim α}, if ringPSSQ S.IsPrim S.normSq S.primaryPart α.1 then w α.1 * φ ((S.normSq α.1 : ℝ) / X) else 0) + (∑' α : {α : R // S.IsPrim α}, if ringEvenPB S.normSq S.IsPr S.bigOmega α.1 then w α.1 * φ ((S.normSq α.1 : ℝ) / X) else 0) + (∑' α : {α : R // S.IsPrim α}, if ringMixedEven S.IsPrim S.normSq S.IsPr S.primaryPart S.bigOmega α.1 then w α.1 * φ ((S.normSq α.1 : ℝ) / X) else 0) := by
    rw [tsum_congr hpart_eq, (hs_sub _).tsum_add ((hs_sub _).add (hs_sub _)), (hs_sub _).tsum_add (hs_sub _), add_assoc]
  have h2 : (∑' α : {α : R // S.IsPrim α}, if ringEvenOmega S.normSq S.bigOmega α.1 then (if ∀ π, S.IsPr π → ¬ (π ^ 2 ∣ α.1) then (1 : ℂ) else -1) * (w α.1 * φ ((S.normSq α.1 : ℝ) / X)) else 0) + (∑' α : {α : R // S.IsPrim α}, if ringEvenOmega S.normSq S.bigOmega α.1 then w α.1 * φ ((S.normSq α.1 : ℝ) / X) else 0) =
      2 * ∑' α : {α : R // S.IsPrim α}, if ringEvenPB S.normSq S.IsPr S.bigOmega α.1 then w α.1 * φ ((S.normSq α.1 : ℝ) / X) else 0 := by
    rw [← hs_mb.tsum_add (hs_sub _), ← tsum_mul_left]; refine tsum_congr fun α => ?_; by_cases hev : ringEvenOmega S.normSq S.bigOmega α.1
    · by_cases hsf : ∀ π, S.IsPr π → ¬ (π ^ 2 ∣ α.1)
      · have hpb : ringEvenPB S.normSq S.IsPr S.bigOmega α.1 := ⟨hev.1, hsf, hev.2⟩; simp_rw [ite_true_of hev, ite_true_of hsf, ite_true_of hpb]; ring
      · have hnpb : ¬ ringEvenPB S.normSq S.IsPr S.bigOmega α.1 := fun hpb => hsf hpb.2.1; simp only [hev, hsf, hnpb, ite_true, ite_false]; ring
    · have hnpb : ¬ ringEvenPB S.normSq S.IsPr S.bigOmega α.1 := fun hpb => hev ⟨hpb.1, hpb.2.2⟩; simp [hev, hnpb]
  have hconv_aux : ∀ (P : R → Prop) [DecidablePred P], (∀ {a : R}, P a → S.IsPrim a ∧ (∀ π, S.IsPr π → ¬ (π ^ 2 ∣ a)) ∧ S.bigOmega a % 2 = 0) →
      (∑' α : {α : R // S.IsPrim α}, if ∃ a β : R, S.IsPrim a ∧ S.IsPrim β ∧ P a ∧ 2 ≤ S.normSq β ∧ α.1 = S.primaryPart (a * β ^ 2) then w α.1 * φ ((S.normSq α.1 : ℝ) / X) else 0) =
      ∑' β : {β : R // S.IsPrim β}, (if 2 ≤ S.normSq β.1 then w (β.1 ^ 2) * ∑' a : {a : R // S.IsPrim a}, (if P a.1 then w a.1 * φ ((S.normSq a.1 : ℝ) / (X / (S.normSq β.1 : ℝ) ^ 2)) else 0) else 0) := fun P _ hP => by
    let A := {a : {a : R // S.IsPrim a} // P a.1}; let B := {β : {β : R // S.IsPrim β} // 2 ≤ S.normSq β.1}; let Φ : A × B → {α : R // S.IsPrim α} := fun p => ⟨S.primaryPart (p.1.1.1 * p.2.1.1 ^ 2), (S.hdec (mul_ne_zero (S.hprim_ne p.1.1.2) (pow_ne_zero 2 (S.hprim_ne p.2.1.2)))).2.1⟩
    have hΦ_inj : Function.Injective Φ := fun p₁ p₂ h => by have hp := hk2.2 _ p₁.1.1.1 p₁.2.1.1 p₂.1.1.1 p₂.2.1.1 rfl p₁.1.1.2 (hP p₁.1.2).2.1 p₁.2.1.2 p₂.1.1.2 (hP p₂.1.2).2.1 p₂.2.1.2 (congrArg Subtype.val h); exact Prod.ext (Subtype.ext (Subtype.ext hp.1)) (Subtype.ext (Subtype.ext hp.2))
    have hterm_eq : ∀ p : A × B, w (p.2.1.1 ^ 2) * (w p.1.1.1 * φ ((S.normSq p.1.1.1 : ℝ) / (X / (S.normSq p.2.1.1 : ℝ) ^ 2))) = w (Φ p).1 * φ ((S.normSq (Φ p).1 : ℝ) / X) := fun p => by
      have ha_ne := S.hprim_ne p.1.1.2; have hβ_ne := S.hprim_ne p.2.1.2
      change w (p.2.1.1 ^ 2) * (w p.1.1.1 * φ ((S.normSq p.1.1.1 : ℝ) / (X / (S.normSq p.2.1.1 : ℝ) ^ 2))) = w (S.primaryPart (p.1.1.1 * p.2.1.1 ^ 2)) * φ ((S.normSq (S.primaryPart (p.1.1.1 * p.2.1.1 ^ 2)) : ℝ) / X)
      rw [hw_part (mul_ne_zero ha_ne (pow_ne_zero 2 hβ_ne)), hw_mul ha_ne (pow_ne_zero 2 hβ_ne), spec_part_norm S (mul_ne_zero ha_ne (pow_ne_zero 2 hβ_ne)), S.hns_mul, pow_two, S.hns_mul, hw_mul hβ_ne hβ_ne, ← pow_two]
      push_cast; rw [div_div_eq_mul_div]; ring
    have hF_sum : Summable fun p : A × B => w (p.2.1.1 ^ 2) * (w p.1.1.1 * φ ((S.normSq p.1.1.1 : ℝ) / (X / (S.normSq p.2.1.1 : ℝ) ^ 2))) :=
      ((hsum.comp_injective hΦ_inj).congr fun p => by rw [Function.comp_apply, ← hterm_eq p]).of_norm
    let G_tgt : {α : R // S.IsPrim α} → ℂ := fun α => if ∃ a β : R, S.IsPrim a ∧ S.IsPrim β ∧ P a ∧ 2 ≤ S.normSq β ∧ α.1 = S.primaryPart (a * β ^ 2) then w α.1 * φ ((S.normSq α.1 : ℝ) / X) else 0
    have hG_lhs : (∑' p : A × B, w (p.2.1.1 ^ 2) * (w p.1.1.1 * φ ((S.normSq p.1.1.1 : ℝ) / (X / (S.normSq p.2.1.1 : ℝ) ^ 2)))) = ∑' p : A × B, G_tgt (Φ p) :=
      tsum_congr fun p => (hterm_eq p).trans (ite_true_of ⟨p.1.1.1, p.2.1.1, p.1.1.2, p.2.1.2, p.1.2, p.2.2, rfl⟩).symm
    have hG_eq : (∑' α : {α : R // S.IsPrim α}, G_tgt α) = ∑' p : A × B, w (p.2.1.1 ^ 2) * (w p.1.1.1 * φ ((S.normSq p.1.1.1 : ℝ) / (X / (S.normSq p.2.1.1 : ℝ) ^ 2))) := by
      rw [hG_lhs]
      exact (hΦ_inj.tsum_eq (f := G_tgt) fun α hα => by
        rw [Function.mem_support] at hα
        by_cases hex : ∃ a β : R, S.IsPrim a ∧ S.IsPrim β ∧ P a ∧ 2 ≤ S.normSq β ∧ α.1 = S.primaryPart (a * β ^ 2)
        · rcases hex with ⟨a, β, ha, hβ, haP, hβ2, hαeq⟩; exact ⟨(⟨⟨a, ha⟩, haP⟩, ⟨⟨β, hβ⟩, hβ2⟩), Subtype.ext hαeq.symm⟩
        · exact absurd (ite_false_of hex) hα).symm
    rw [show (∑' α : {α : R // S.IsPrim α}, if ∃ a β : R, S.IsPrim a ∧ S.IsPrim β ∧ P a ∧ 2 ≤ S.normSq β ∧ α.1 = S.primaryPart (a * β ^ 2) then w α.1 * φ ((S.normSq α.1 : ℝ) / X) else 0) = ∑' p : A × B, w (p.2.1.1 ^ 2) * (w p.1.1.1 * φ ((S.normSq p.1.1.1 : ℝ) / (X / (S.normSq p.2.1.1 : ℝ) ^ 2))) from hG_eq]
    have hF_swap : Summable (fun c : B × A => w (c.1.1.1 ^ 2) * (w c.2.1.1 * φ ((S.normSq c.2.1.1 : ℝ) / (X / (S.normSq c.1.1.1 : ℝ) ^ 2)))) := (Equiv.prodComm B A).summable_iff.mpr hF_sum
    rw [← (Equiv.prodComm B A).tsum_eq (fun p : A × B => w (p.2.1.1 ^ 2) * (w p.1.1.1 * φ ((S.normSq p.1.1.1 : ℝ) / (X / (S.normSq p.2.1.1 : ℝ) ^ 2))))]; change (∑' c : B × A, w (c.1.1.1 ^ 2) * (w c.2.1.1 * φ ((S.normSq c.2.1.1 : ℝ) / (X / (S.normSq c.1.1.1 : ℝ) ^ 2)))) = _; rw [hF_swap.tsum_prod]; dsimp only [A, B]; simp_rw [tsum_mul_left]
    have hsub_a : (∑' (b : {β : {β : R // S.IsPrim β} // 2 ≤ S.normSq β.1}), w (b.1.1 ^ 2) * ∑' (x : {a : {a : R // S.IsPrim a} // P a.1}), w x.1.1 * φ ((S.normSq x.1.1 : ℝ) / (X / (S.normSq b.1.1 : ℝ) ^ 2))) = ∑' (b : {β : {β : R // S.IsPrim β} // 2 ≤ S.normSq β.1}), w (b.1.1 ^ 2) * ∑' (a : {a : R // S.IsPrim a}), (if P a.1 then w a.1 * φ ((S.normSq a.1 : ℝ) / (X / (S.normSq b.1.1 : ℝ) ^ 2)) else 0) := tsum_congr fun b => congrArg (w (b.1.1 ^ 2) * ·) (tsum_subtype_filter_eq (fun a : {a : R // S.IsPrim a} => P a.1) (fun a => w a.1 * φ ((S.normSq a.1 : ℝ) / (X / (S.normSq b.1.1 : ℝ) ^ 2))))
    exact hsub_a.trans (tsum_subtype_filter_eq (fun β : {β : R // S.IsPrim β} => 2 ≤ S.normSq β.1) (fun β => w (β.1 ^ 2) * ∑' (a : {a : R // S.IsPrim a}), if P a.1 then w a.1 * φ ((S.normSq a.1 : ℝ) / (X / (S.normSq β.1 : ℝ) ^ 2)) else 0))
  refine ⟨h1, h2, ?_, ?_⟩
  · have hmx := hconv_aux (fun a => S.IsPrim a ∧ ringEvenPB S.normSq S.IsPr S.bigOmega a) (fun ⟨ha, hpb⟩ => ⟨ha, hpb.2.1, hpb.2.2⟩)
    have hiff : ∀ α : R, ringMixedEven S.IsPrim S.normSq S.IsPr S.primaryPart S.bigOmega α ↔ ∃ a β : R, S.IsPrim a ∧ S.IsPrim β ∧ (S.IsPrim a ∧ ringEvenPB S.normSq S.IsPr S.bigOmega a) ∧ 2 ≤ S.normSq β ∧ α = S.primaryPart (a * β ^ 2) :=
      fun α => ⟨fun ⟨a, β, ha, hβ, ha2, haf, hev, hβ2, h⟩ => ⟨a, β, ha, hβ, ⟨ha, ha2, haf, hev⟩, hβ2, h⟩, fun ⟨a, β, _, hβ, ⟨ha, hpb⟩, hβ2, h⟩ => ⟨a, β, ha, hβ, hpb.1, hpb.2.1, hpb.2.2, hβ2, h⟩⟩
    rw [tsum_congr fun α : {α : R // S.IsPrim α} => if_congr (hiff α.1) rfl rfl, hmx]; exact tsum_congr fun β => by split_ifs <;> [exact congrArg (w (β.1 ^ 2) * ·) (tsum_congr fun a => if_congr (and_iff_right a.2) rfl rfl); rfl]
  · have hpm : (∑' α : {α : R // S.IsPrim α}, if ringPSSQ S.IsPrim S.normSq S.primaryPart α.1 then w α.1 * φ ((S.normSq α.1 : ℝ) / X) else 0) + (∑' α : {α : R // S.IsPrim α}, if ringMixedEven S.IsPrim S.normSq S.IsPr S.primaryPart S.bigOmega α.1 then w α.1 * φ ((S.normSq α.1 : ℝ) / X) else 0) =
        ∑' α : {α : R // S.IsPrim α}, if ∃ a β : R, S.IsPrim a ∧ S.IsPrim β ∧ (S.IsPrim a ∧ (∀ π, S.IsPr π → ¬ (π ^ 2 ∣ a)) ∧ S.bigOmega a % 2 = 0) ∧ 2 ≤ S.normSq β ∧ α.1 = S.primaryPart (a * β ^ 2) then w α.1 * φ ((S.normSq α.1 : ℝ) / X) else 0 := by
      rw [← (hs_sub _).tsum_add (hs_sub _)]; refine tsum_congr fun α => ?_; by_cases hps : ringPSSQ S.IsPrim S.normSq S.primaryPart α.1 <;> by_cases hmx : ringMixedEven S.IsPrim S.normSq S.IsPr S.primaryPart S.bigOmega α.1
      · exfalso; obtain ⟨_, β₁, hβ₁, _, hα1⟩ := hps; obtain ⟨a₂, β₂, ha₂, hβ₂, ha22, ha2f, _, _, he2⟩ := hmx; have := (hk2.2 _ 1 β₁ a₂ β₂ rfl S.hprim1 h1f hβ₁ ha₂ ha2f hβ₂ (by rw [one_mul, ← hα1, he2])).1; rw [← this, S.hns1] at ha22; linarith
      · rw [ite_true_of hps, ite_false_of hmx, add_zero]; obtain ⟨_, β, hβ, hβ2, hα1⟩ := hps; exact (ite_true_of ⟨1, β, S.hprim1, hβ, ⟨S.hprim1, h1f, by simp [S.hbig1]⟩, hβ2, by rw [one_mul]; exact hα1⟩).symm
      · rw [ite_false_of hps, ite_true_of hmx, zero_add]; obtain ⟨a, β, ha, hβ, _, haf, hev, hβ2, hα1⟩ := hmx; exact (ite_true_of ⟨a, β, ha, hβ, ⟨ha, haf, hev⟩, hβ2, hα1⟩).symm
      · have hnex : ¬ ∃ a β : R, S.IsPrim a ∧ S.IsPrim β ∧ (S.IsPrim a ∧ (∀ π, S.IsPr π → ¬ (π ^ 2 ∣ a)) ∧ S.bigOmega a % 2 = 0) ∧ 2 ≤ S.normSq β ∧ α.1 = S.primaryPart (a * β ^ 2) := by rintro ⟨a, β, ha, hβ, ⟨_, haf, hev⟩, hβ2, hα1⟩; exact (eq_or_lt_of_le (Int.add_one_le_of_lt ((S.hns_pos a).mpr (S.hprim_ne ha)))).elim (fun ha1 => let ha1' : S.normSq a = 1 := (by linarith); hps ⟨by rw [hα1, spec_part_norm S (mul_ne_zero (S.hprim_ne ha) (pow_ne_zero 2 (S.hprim_ne hβ))), S.hns_mul, ha1', one_mul, pow_two, S.hns_mul]; nlinarith, β, hβ, hβ2, by rw [hα1, S.hprim_one ha ha1', one_mul]⟩) (fun ha2 => hmx ⟨a, β, ha, hβ, by linarith, haf, hev, hβ2, hα1⟩)
        rw [ite_false_of hps, ite_false_of hmx, ite_false_of hnex, add_zero]
    rw [hpm, hconv_aux (fun a => S.IsPrim a ∧ (∀ π, S.IsPr π → ¬ (π ^ 2 ∣ a)) ∧ S.bigOmega a % 2 = 0) (fun h => h)]; exact tsum_congr fun β => by split_ifs <;> [exact congrArg (w (β.1 ^ 2) * ·) (tsum_congr fun a => if_congr (and_iff_right a.2) rfl rfl); rfl]

end

end ExactFlickerTheorem.RiemannHypothesis.Research.ComplexSmoothFlickerPrimaryPrelims

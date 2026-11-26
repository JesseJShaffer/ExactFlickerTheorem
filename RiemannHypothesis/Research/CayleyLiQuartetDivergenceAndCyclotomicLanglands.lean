module

public import Operations.ReciprocityRules.ComplexReciprocalRules
public import RiemannHypothesis.Research.UnitCircleLiLaguerreAndFlickerBridge
public import RiemannHypothesis.Research.GeneralComplexCharAbsorber
public import RiemannHypothesis.Research.UnitCircleLiGrowthCriterion
public import RiemannHypothesis.Research.GuinandWeilExplicitFormulaBridge
public import RiemannHypothesis.Research.LanglandsSelbergProductAndAdditivityBridge
public import RiemannHypothesis.Research.UniversalComplexCharAllDegGORZTheorems
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.CayleyLiQuartetDivergenceAndCyclotomicLanglands

open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators NNReal ENNReal
open ExactFlickerTheorem.Operations.ReciprocityRules.ComplexReciprocalRules
open ExactFlickerTheorem.RiemannHypothesis.SingleSourceFlickerAndGaussBurau
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.UnitCircleLiLaguerreAndFlickerBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.GeneralComplexCharAbsorber
open ExactFlickerTheorem.RiemannHypothesis.Research.UnitCircleLiGrowthCriterion
open ExactFlickerTheorem.RiemannHypothesis.Research.GuinandWeilExplicitFormulaBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.LanglandsSelbergProductAndAdditivityBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.UniversalComplexCharAllDegGORZTheorems

@[expose] public section

/-!
# `GRH29` (Lane R2): `#085` Cayley Quartet Li Divergence & Finite Cyclotomic Langlands Additivity
1. `#085` Cayley modulus reciprocity (`u(1-s) = u(s)⁻¹`) and Northern-vs-Southern hemisphere split.
2. Quartet polar formula, `RH-GUARD-20a` oscillation, 6-box Pigeonhole divergence, `limsup = ‖w‖₊ > 1`, and perturbation.
3. Universal finite `Finset ι` Langlands/Weil additivity, `RH-GUARD-20b` (`χ*` vs `χ`), and `RH-GUARD-20c` pair cancellation.
-/

-- SECTION 1: PUBLIC DEFINITIONS

/-- Real trace of a conjugate pair `(1 - u^n) + (1 - (conj u)^n) = 2 Re(1 - u^n)`. -/
noncomputable def conjPairLiTerm (u : ℂ) (n : ℕ) : ℝ := 2 * (1 - u ^ n).re

/-- Exact quartet Li trace for `(w, w⁻¹, conj w, conj (w⁻¹))`. -/
noncomputable def quartetLiTerm (w : ℂ) (n : ℕ) : ℝ := 2 * ((1 - w ^ n).re + (1 - (w⁻¹) ^ n).re)

/-- Exact Cayley–Keiper–Li rational quartet factor analytic on `Metric.ball 0 1` (`0 ↦ 1 ≠ 0`). -/
noncomputable def quartetCayleyFactor (w u : ℂ) : ℂ :=
  ((1 - w * u) / (1 - u)) * ((1 - starRingEnd ℂ w * u) / (1 - u)) *
    ((1 - w⁻¹ * u) / (1 - u)) * ((1 - starRingEnd ℂ w⁻¹ * u) / (1 - u))

/-- Schwarz conjugate dual factor `Hbar(u) = conj(H(conj u))`. -/
noncomputable def conjFactor (H : ℂ → ℂ) (u : ℂ) : ℂ := starRingEnd ℂ (H (starRingEnd ℂ u))

/-- Primitive unit-disk factor attached to `χ : DirichletCharacter ℂ m`. -/
noncomputable def primitiveCharUnitDiskFactor {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) (u : ℂ) : ℂ :=
  if χ.conductor = 1 then xiUnitDiskH u else @generalCharUnitDiskH χ.conductor ⟨χ.conductor_ne_zero⟩ χ.primitiveCharacter u

/-- Full primitive-character cyclotomic unit-disk Langlands product `∏_{χ mod m} H_{χ*}(u)`. -/
noncomputable def cyclotomicUnitDiskProd (m : ℕ) [NeZero m] (u : ℂ) : ℂ :=
  ∏ χ : DirichletCharacter ℂ m, primitiveCharUnitDiskFactor χ u

/-- Exact primitive cyclotomic prime-power weight `∑_{χ mod m} χ*(p^k)`. -/
noncomputable def primitiveCyclotomicPrimePowerWeight (m p k : ℕ) [NeZero m] : ℂ :=
  ∑ χ : DirichletCharacter ℂ m, χ.primitiveCharacter ((p ^ k : ℕ) : ZMod χ.conductor)

/-- Imprimitive cyclotomic prime-power weight `∑_{χ mod m} χ(p^k)` (`0` when `p ∣ m, k ≥ 1`). -/
noncomputable def imprimitiveCyclotomicPrimePowerWeight (m p k : ℕ) [NeZero m] : ℂ :=
  ∑ χ : DirichletCharacter ℂ m, χ ((p ^ k : ℕ) : ZMod m)

-- SECTION 2 (`GRH29.1`): EXACT `#085` CAYLEY RECIPROCITY & HEMISPHERE SPLIT

/-- **`GRH29.1a` (Exact `#085` Cayley Modulus Reciprocity & Northern-vs-Southern Hemisphere Split):** -/
theorem mobiusUnitDiskU_reciprocity_and_hemisphere_split (s₀ : ℂ) :
    (∀ s : ℂ, mobiusUnitDiskU (starRingEnd ℂ s) = starRingEnd ℂ (mobiusUnitDiskU s)) ∧
    (∀ s : ℂ, s ≠ 0 → s ≠ 1 →
      mobiusUnitDiskU s * mobiusUnitDiskU (1 - s) = 1 ∧
      mobiusUnitDiskU (1 - s) = (mobiusUnitDiskU s)⁻¹ ∧ mobiusUnitDiskU s ≠ 0) ∧
    (∀ s : ℂ, s ≠ 0 →
      Complex.normSq (mobiusUnitDiskU s) - 1 = (1 - 2 * s.re) / Complex.normSq s ∧
      ‖mobiusUnitDiskU s‖ ^ 2 - 1 = (1 - 2 * s.re) / Complex.normSq s ∧
      (s.re < 1 / 2 ↔ 1 < ‖mobiusUnitDiskU s‖) ∧
      (1 / 2 < s.re ↔ ‖mobiusUnitDiskU s‖ < 1) ∧
      (s.re = 1 / 2 ↔ ‖mobiusUnitDiskU s‖ = 1)) ∧
    (0 < s₀.re → s₀.re < 1 →
      (s₀.re = 1 / 2 →
        (∀ z : ℂ, (z = s₀ ∨ z = 1 - s₀ ∨ z = starRingEnd ℂ s₀ ∨ z = 1 - starRingEnd ℂ s₀) →
          ‖mobiusUnitDiskU z‖ = 1) ∧
        (∀ n : ℕ, 0 ≤ conjPairLiTerm (mobiusUnitDiskU s₀) n ∧ conjPairLiTerm (mobiusUnitDiskU s₀) n ≤ 4 ∧
          0 ≤ quartetLiTerm (mobiusUnitDiskU s₀) n ∧ quartetLiTerm (mobiusUnitDiskU s₀) n ≤ 8)) ∧
      (s₀.re ≠ 1 / 2 →
        let w : ℂ := if 1 / 2 < s₀.re then mobiusUnitDiskU (1 - s₀) else mobiusUnitDiskU s₀
        1 < ‖w‖ ∧ ‖w⁻¹‖ < 1 ∧ ∃ ρ : ℂ, (ρ = s₀ ∨ ρ = 1 - s₀) ∧ 0 < ρ.re ∧ ρ.re < 1 / 2 ∧
          mobiusUnitDiskU ρ = w ∧ mobiusUnitDiskU (1 - ρ) = w⁻¹)) := by
  have hconj : ∀ s : ℂ, mobiusUnitDiskU (starRingEnd ℂ s) = starRingEnd ℂ (mobiusUnitDiskU s) := fun s => by
    unfold mobiusUnitDiskU; simp only [map_sub, map_one, map_div₀]
  have hrec : ∀ s : ℂ, s ≠ 0 → s ≠ 1 → mobiusUnitDiskU s * mobiusUnitDiskU (1 - s) = 1 ∧
      mobiusUnitDiskU (1 - s) = (mobiusUnitDiskU s)⁻¹ ∧ mobiusUnitDiskU s ≠ 0 := fun s hs0 hs1 => by
    have hp : mobiusUnitDiskU s * mobiusUnitDiskU (1 - s) = 1 := by
      rw [(mobiusUnitDiskU_neg_and_absorber_eq (s := s) (u := 0)).1 hs0,
        (mobiusUnitDiskU_neg_and_absorber_eq (s := 1 - s) (u := 0)).1 (sub_ne_zero.mpr hs1.symm), neg_mul_neg]
      exact (mobiusUnitInversion_inv_and_reflection (s := s) (w := 0)).2.2 hs0 hs1
    exact ⟨hp, eq_inv_of_mul_eq_one_right hp, left_ne_zero_of_mul_eq_one hp⟩
  have hdef : ∀ s : ℂ, s ≠ 0 → Complex.normSq (mobiusUnitDiskU s) - 1 = (1 - 2 * s.re) / Complex.normSq s ∧
      ‖mobiusUnitDiskU s‖ ^ 2 - 1 = (1 - 2 * s.re) / Complex.normSq s ∧
      (s.re < 1 / 2 ↔ 1 < ‖mobiusUnitDiskU s‖) ∧ (1 / 2 < s.re ↔ ‖mobiusUnitDiskU s‖ < 1) ∧
      (s.re = 1 / 2 ↔ ‖mobiusUnitDiskU s‖ = 1) := fun s hs0 => by
    have hk := mobiusUnitInversion_kRoot_normSq_sub 1 hs0
    simp only [Complex.ofReal_one, sub_self, sub_zero, one_pow, mul_one] at hk
    have hns : Complex.normSq (mobiusUnitDiskU s) - 1 = (1 - 2 * s.re) / Complex.normSq s := by
      rw [(mobiusUnitDiskU_neg_and_absorber_eq (s := s) (u := 0)).1 hs0, Complex.normSq_neg]; exact hk
    have hcr := mobiusUnitInversion_criticalLine_iff_unitCircle hs0
    have hnp : 0 < Complex.normSq s := Complex.normSq_pos.mpr hs0
    have hlt_h : s.re < 1 / 2 ↔ 1 < Complex.normSq (mobiusUnitDiskU s) := ⟨fun h => by linarith [div_pos (by linarith : 0 < 1 - 2 * s.re) hnp],
      fun h => by linarith [(div_pos_iff.mp (by linarith : 0 < (1 - 2 * s.re) / Complex.normSq s)).resolve_right (fun h0 => by linarith) |>.1]⟩
    have hn_sq := Complex.normSq_eq_norm_sq (mobiusUnitDiskU s); have hnn := norm_nonneg (mobiusUnitDiskU s)
    exact ⟨hns, by rw [← hn_sq]; exact hns, hlt_h.trans ⟨fun h => by nlinarith, fun h => by nlinarith⟩,
      hcr.2.2.2.trans ⟨fun h => by nlinarith, fun h => by nlinarith⟩, hcr.2.2.1.symm.trans ⟨fun h => by nlinarith, fun h => by nlinarith⟩⟩
  refine ⟨hconj, hrec, hdef, fun h0 h1 => ⟨fun hh => ?_, fun hne => ?_⟩⟩
  · have hqn : ∀ z : ℂ, (z = s₀ ∨ z = 1 - s₀ ∨ z = starRingEnd ℂ s₀ ∨ z = 1 - starRingEnd ℂ s₀) → ‖mobiusUnitDiskU z‖ = 1 := fun z hz => by
      have hzr : z.re = 1 / 2 := by rcases hz with h | h | h | h <;> rw [h] <;> simp [hh] <;> norm_num
      exact (hdef z (fun h => by rw [h, Complex.zero_re] at hzr; linarith)).2.2.2.2.mp hzr
    refine ⟨hqn, fun n => ?_⟩
    set u := mobiusUnitDiskU s₀; have hu1 : ‖u‖ = 1 := hqn s₀ (Or.inl rfl)
    have hb : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ conjPairLiTerm z n ∧ conjPairLiTerm z n ≤ 4 := fun z hz1 => by
      have hle := abs_le.mp ((Complex.abs_re_le_norm (z ^ n)).trans (by rw [norm_pow, hz1, one_pow]))
      unfold conjPairLiTerm; rw [Complex.sub_re, Complex.one_re]; exact ⟨by linarith, by linarith⟩
    have hb1 := hb u hu1; have hb2 := hb u⁻¹ (by rw [norm_inv, hu1, inv_one])
    have hq_eq : quartetLiTerm u n = conjPairLiTerm u n + conjPairLiTerm u⁻¹ n := by unfold quartetLiTerm conjPairLiTerm; ring
    exact ⟨hb1.1, hb1.2, by linarith, by linarith⟩
  · have hs0 : s₀ ≠ 0 := fun h => by rw [h, Complex.zero_re] at h0; exact lt_irrefl 0 h0
    have hs1 : s₀ ≠ 1 := fun h => by rw [h, Complex.one_re] at h1; exact lt_irrefl 1 h1
    dsimp only; rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hw : 1 < ‖mobiusUnitDiskU s₀‖ := (hdef s₀ hs0).2.2.1.mp hlt
      simp only [show ¬ (1 / 2 < s₀.re) by linarith, ↓reduceIte]
      exact ⟨hw, by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hw, s₀, Or.inl rfl, h0, hlt, rfl, (hrec s₀ hs0 hs1).2.1⟩
    · have hw : 1 < ‖mobiusUnitDiskU (1 - s₀)‖ := (hdef (1 - s₀) (sub_ne_zero.mpr hs1.symm)).2.2.1.mp (by simp; linarith)
      simp only [hgt, ↓reduceIte]
      exact ⟨hw, by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hw, 1 - s₀, Or.inr rfl, by simp; linarith,
        by simp; linarith, rfl, by rw [sub_sub_cancel]; exact (inv_eq_of_mul_eq_one_left (hrec s₀ hs0 hs1).1).symm⟩

/-- **`GRH29.1b` (Actual Critical-Strip Zeros Force Interior & Exterior `#085` Cayley Partners):** -/
theorem zeta_and_char_offline_zero_forces_exterior_cayley_partner :
    (∀ s₀ : ℂ, riemannZeta s₀ = 0 → 0 < s₀.re → s₀.re < 1 → s₀.re ≠ 1 / 2 →
      ∃ w : ℂ, 1 < ‖w‖ ∧ ‖w⁻¹‖ < 1 ∧ xiUnitDiskH w⁻¹ = 0) ∧
    (∀ (N : ℕ) [NeZero N], 2 ≤ N → ∀ (χ : DirichletCharacter ℂ N), χ.IsPrimitive →
      ∀ s₀ : ℂ, DirichletCharacter.LFunction χ s₀ = 0 → 0 < s₀.re → s₀.re < 1 → s₀.re ≠ 1 / 2 →
      ∃ w : ℂ, 1 < ‖w‖ ∧ ‖w⁻¹‖ < 1 ∧ (generalCharUnitDiskH N χ w⁻¹ = 0 ∨ generalCharUnitDiskH N χ⁻¹ w⁻¹ = 0)) := by
  refine ⟨fun s₀ hz h0 h1 hne => ?_, fun N _ hN2 χ hprim s₀ hz h0 h1 hne => ?_⟩
  · obtain ⟨hw1, hwinv, ρ, hρ, _, hρh, _, h1ρw⟩ := (mobiusUnitDiskU_reciprocity_and_hemisphere_split s₀).2.2.2 h0 h1 |>.2 hne
    have h1ρ0 : 1 - ρ ≠ 0 := fun h => by have hr := congrArg Complex.re h; simp at hr; linarith
    have hs0 : s₀ ≠ 0 := fun h => by rw [h, Complex.zero_re] at h0; linarith
    have hs1 : s₀ ≠ 1 := fun h => by rw [h, Complex.one_re] at h1; linarith
    have hc0 : completedRiemannZeta s₀ = 0 := by rw [riemannZeta_def_of_ne_zero hs0] at hz; exact (div_eq_zero_iff.mp hz).resolve_right (Complex.Gammaℝ_ne_zero_of_re_pos h0)
    have hsym : (1 - ρ) * (1 - (1 - ρ)) = s₀ * (1 - s₀) := by rcases hρ with hρ | hρ <;> rw [hρ] <;> ring
    exact ⟨_, hw1, hwinv, by rw [← h1ρw, xiUnitDiskH_origin_and_circle_ray.2.1 (1 - ρ) h1ρ0, hsym, completedXiAbsorber_eq_completedRiemannZeta hs0 hs1, hc0, mul_zero]⟩
  · set w : ℂ := if 1 / 2 < s₀.re then mobiusUnitDiskU (1 - s₀) else mobiusUnitDiskU s₀
    obtain ⟨hw1, hwinv, ρ, hρ, _, hρh, _, h1ρw⟩ := (mobiusUnitDiskU_reciprocity_and_hemisphere_split s₀).2.2.2 h0 h1 |>.2 hne
    have h1ρ0 : 1 - ρ ≠ 0 := fun h => by have hr := congrArg Complex.re h; simp at hr; linarith
    have hs0 : s₀ ≠ 0 := fun h => by rw [h, Complex.zero_re] at h0; linarith
    have hc0 : DirichletCharacter.completedLFunction χ s₀ = 0 := by
      rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s₀ (Or.inl hs0)] at hz
      rcases χ.even_or_odd with he | ho
      · rw [he.gammaFactor_def] at hz; exact (div_eq_zero_iff.mp hz).resolve_right (Complex.Gammaℝ_ne_zero_of_re_pos h0)
      · rw [ho.gammaFactor_def] at hz; exact (div_eq_zero_iff.mp hz).resolve_right (Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith))
    have ha0 : generalCharAbsorber N χ s₀ = 0 := by rw [(generalCharAbsorber_eq_completedLFunction hN2 hprim s₀).1, hc0, mul_zero]
    have h1u : 1 / (1 - w⁻¹) = 1 - ρ := by rw [← h1ρw]; unfold mobiusUnitDiskU; field_simp [h1ρ0]; ring
    refine ⟨w, hw1, hwinv, ?_⟩
    rcases hρ with hρ | hρ
    · right; unfold generalCharUnitDiskH; rw [h1u, hρ]; have hfe := (generalCharAbsorber_eq_completedLFunction hN2 hprim.inv s₀).2.1; rwa [inv_inv, ha0, mul_zero] at hfe
    · left; unfold generalCharUnitDiskH; rw [h1u, hρ, sub_sub_cancel, ha0]

-- SECTION 3 (`GRH29.2`): QUARTET POLAR FORM, PIGEONHOLE, `limsup` & PERTURBATION

private theorem complex_re_pow_polar (z : ℂ) (n : ℕ) : (z ^ n).re = ‖z‖ ^ n * Real.cos ((n : ℝ) * Complex.arg z) := by
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
  rw [mul_pow, ← Complex.exp_natCast_mul, ← Complex.ofReal_pow, Complex.re_ofReal_mul,
    show (n : ℂ) * ((Complex.arg z : ℂ) * Complex.I) = (((n : ℝ) * Complex.arg z : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I_re]

private theorem complex_inv_re_pow_polar {w : ℂ} (hw : w ≠ 0) (n : ℕ) : ((w⁻¹) ^ n).re = ‖w‖⁻¹ ^ n * Real.cos ((n : ℝ) * Complex.arg w) := by
  rw [inv_pow w n, Complex.inv_re, Complex.normSq_eq_norm_sq, norm_pow, complex_re_pow_polar w n, inv_pow ‖w‖ n]
  have hwn : ‖w‖ ^ n ≠ 0 := pow_ne_zero n (norm_ne_zero_iff.mpr hw)
  field_simp [hwn]

/-- **`GRH29.2a` (Exact Polar Form & `RH-GUARD-20a` Non-Eventual-Negativity of `quartetLiTerm`):** -/
theorem quartetLiTerm_polar_and_guard20a_oscillation (w : ℂ) (n : ℕ) :
    ((1 - w ^ n) + (1 - (starRingEnd ℂ w) ^ n) + (1 - w⁻¹ ^ n) + (1 - (starRingEnd ℂ w⁻¹) ^ n) = ((quartetLiTerm w n : ℝ) : ℂ)) ∧
    ((1 - w ^ n) + (1 - (starRingEnd ℂ w) ^ n) = ((conjPairLiTerm w n : ℝ) : ℂ)) ∧
    (w ≠ 0 → quartetLiTerm w n = 4 - 2 * (‖w‖ ^ n + ‖w‖⁻¹ ^ n) * Real.cos ((n : ℝ) * Complex.arg w)) ∧
    (w ≠ 0 → Real.cos ((n : ℝ) * Complex.arg w) ≤ 0 → 4 ≤ quartetLiTerm w n) ∧
    (w ≠ 0 → ¬ (0 < w.re ∧ w.im = 0) → ∀ N₀ : ℕ, ∃ m : ℕ, N₀ ≤ m ∧ 1 ≤ m ∧ 4 ≤ quartetLiTerm w m) := by
  have hpair : ∀ u : ℂ, (1 - u ^ n) + (1 - (starRingEnd ℂ u) ^ n) = ((conjPairLiTerm u n : ℝ) : ℂ) := fun u => by
    rw [← map_pow (starRingEnd ℂ) u n, show (1 : ℂ) - starRingEnd ℂ (u ^ n) = starRingEnd ℂ (1 - u ^ n) by simp, Complex.add_conj]
    unfold conjPairLiTerm; push_cast; rfl
  have hqc : (1 - w ^ n) + (1 - (starRingEnd ℂ w) ^ n) + (1 - w⁻¹ ^ n) + (1 - (starRingEnd ℂ w⁻¹) ^ n) = ((quartetLiTerm w n : ℝ) : ℂ) := by
    rw [add_assoc ((1 - w ^ n) + (1 - (starRingEnd ℂ w) ^ n)), hpair w, hpair w⁻¹]; unfold quartetLiTerm conjPairLiTerm; push_cast; ring
  have hpol : ∀ m : ℕ, w ≠ 0 → quartetLiTerm w m = 4 - 2 * (‖w‖ ^ m + ‖w‖⁻¹ ^ m) * Real.cos ((m : ℝ) * Complex.arg w) := fun m hw => by
    unfold quartetLiTerm; rw [Complex.sub_re, Complex.sub_re, Complex.one_re, complex_re_pow_polar w m, complex_inv_re_pow_polar hw m]; ring
  refine ⟨hqc, hpair w, hpol n, fun hw hcos => by rw [hpol n hw]; linarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2 * (‖w‖ ^ n + ‖w‖⁻¹ ^ n)) hcos], fun hw hnp N₀ => ?_⟩
  have harg : Complex.arg w ≠ 0 := fun h0 => by
    have hnn := (Complex.arg_eq_zero_iff).mp h0
    rcases eq_or_lt_of_le hnn.1 with hre | hre
    · exact hw (Complex.ext hre.symm hnn.2)
    · exact hnp ⟨hre, hnn.2⟩
  set θ : ℝ := |Complex.arg w|; have hθ_pos : 0 < θ := abs_pos.mpr harg; have hθ_le : θ ≤ Real.pi := Complex.abs_arg_le_pi w
  set M : ℕ := max N₀ 1
  obtain ⟨k, hk⟩ := exists_int_gt (((M : ℝ) * θ - Real.pi / 2) / ((2 : ℝ) * Real.pi))
  have hk_b : (M : ℝ) * θ < (k : ℝ) * ((2 : ℝ) * Real.pi) + Real.pi / 2 := by linarith [(div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) * Real.pi)).mp hk]
  have hex : ∃ m : ℕ, M ≤ m ∧ (k : ℝ) * ((2 : ℝ) * Real.pi) + Real.pi / 2 ≤ (m : ℝ) * θ := by
    obtain ⟨t, ht⟩ := exists_nat_gt (((k : ℝ) * ((2 : ℝ) * Real.pi) + Real.pi / 2) / θ)
    have h1 : (k : ℝ) * ((2 : ℝ) * Real.pi) + Real.pi / 2 < (t : ℝ) * θ := (div_lt_iff₀ hθ_pos).mp ht
    have h2 : (t : ℝ) ≤ ((max M t : ℕ) : ℝ) := by exact_mod_cast le_max_right M t
    exact ⟨max M t, le_max_left M t, by nlinarith⟩
  set m : ℕ := Nat.find hex; have hms := Nat.find_spec hex
  have hm_hi : (m : ℝ) * θ ≤ (k : ℝ) * ((2 : ℝ) * Real.pi) + Real.pi + Real.pi / 2 := by
    rcases eq_or_lt_of_le hms.1 with hEq | _
    · have hEq' : m = M := hEq.symm; rw [hEq']; linarith [Real.pi_pos]
    · have hmin := Nat.find_min hex (Nat.sub_lt (by lia) one_pos)
      have hlt : ((m - 1 : ℕ) : ℝ) * θ < (k : ℝ) * ((2 : ℝ) * Real.pi) + Real.pi / 2 := by by_contra hge; exact hmin ⟨by lia, not_lt.mp hge⟩
      have hmc : (m : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (Nat.sub_add_cancel (by lia : 1 ≤ m)).symm
      rw [hmc]; linarith
  set x : ℝ := (m : ℝ) * θ - (k : ℝ) * ((2 : ℝ) * Real.pi)
  have hcos : Real.cos ((m : ℝ) * Complex.arg w) ≤ 0 := by
    have ha : Real.cos ((m : ℝ) * Complex.arg w) = Real.cos ((m : ℝ) * θ) := by rcases abs_choice (Complex.arg w) with h | h <;> simp [θ, h]
    rw [ha, show (m : ℝ) * θ = x + (k : ℤ) * ((2 : ℝ) * Real.pi) by dsimp only [x]; ring, Real.cos_add_int_mul_two_pi]
    exact Real.cos_nonpos_of_pi_div_two_le_of_le (by dsimp only [x]; linarith) (by dsimp only [x]; linarith)
  refine ⟨m, le_trans (le_max_left N₀ 1) hms.1, le_trans (le_max_right N₀ 1) hms.1, ?_⟩
  rw [hpol m hw]; linarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2 * (‖w‖ ^ m + ‖w‖⁻¹ ^ m)) hcos]

/-- **Universal 6-Box Pigeonhole (`Fin 7 → Fin 6`) Sector Lemma:** -/
theorem pigeonhole_cos_ge_half_witness (θ : ℝ) {N₀ : ℕ} (_hN₀ : 1 ≤ N₀) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 6 ∧ N₀ ≤ k * N₀ ∧ k * N₀ ≤ 6 * N₀ ∧ (1 / 2 : ℝ) ≤ Real.cos (((k * N₀ : ℕ) : ℝ) * θ) := by
  let α : ℝ := (N₀ : ℝ) * θ / ((2 : ℝ) * Real.pi); let x : Fin 7 → ℝ := fun j => Int.fract ((j.1 : ℝ) * α)
  let box : Fin 7 → Fin 6 := fun j => ⟨⌊6 * x j⌋₊, Nat.floor_lt (by positivity) |>.mpr (by have h1 : x j < 1 := Int.fract_lt_one _; norm_num; linarith)⟩
  obtain ⟨j₁, j₂, hj, hbox⟩ := Fintype.exists_ne_map_eq_of_card_lt box (by norm_num : Fintype.card (Fin 6) < Fintype.card (Fin 7))
  have hfl : ∀ a b : Fin 7, a.1 < b.1 → box a = box b → ∃ k : ℕ, 1 ≤ k ∧ k ≤ 6 ∧ (1 / 2 : ℝ) ≤ Real.cos (((k * N₀ : ℕ) : ℝ) * θ) :=
    fun a b hab hab_eq => by
      have hfe : ⌊6 * x a⌋₊ = ⌊6 * x b⌋₊ := congrArg Fin.val hab_eq
      have hxa0 := Nat.floor_le (by positivity : 0 ≤ 6 * x a); have hxa1 := Nat.lt_floor_add_one (6 * x a)
      have hxb0 : (⌊6 * x a⌋₊ : ℝ) ≤ 6 * x b := by rw [hfe]; exact Nat.floor_le (by positivity)
      have hxb1 : 6 * x b < (⌊6 * x a⌋₊ : ℝ) + 1 := by rw [hfe]; exact Nat.lt_floor_add_one _
      have hdl : |x b - x a| < 1 / 6 := by rw [abs_lt]; constructor <;> linarith
      set k : ℕ := b.1 - a.1; have hk : (k : ℝ) + (a.1 : ℝ) = (b.1 : ℝ) := by exact_mod_cast (by lia : k + a.1 = b.1)
      have hkR : (k : ℝ) = (b.1 : ℝ) - (a.1 : ℝ) := by linarith
      set m : ℤ := ⌊(b.1 : ℝ) * α⌋ - ⌊(a.1 : ℝ) * α⌋
      have hxs : x b - x a = (k : ℝ) * α - (m : ℝ) := by dsimp only [x, m]; rw [Int.fract, Int.fract, hkR]; push_cast; ring
      set δ : ℝ := ((k * N₀ : ℕ) : ℝ) * θ - (m : ℝ) * ((2 : ℝ) * Real.pi)
      have hδl : |δ| < Real.pi / 3 := by
        have hde : δ = ((2 : ℝ) * Real.pi) * ((k : ℝ) * α - (m : ℝ)) := by dsimp only [δ, α]; push_cast; field_simp [Real.pi_pos.ne']
        rw [hde, abs_mul, abs_of_pos (by positivity [Real.pi_pos])]; nlinarith [Real.pi_pos, show |(k : ℝ) * α - (m : ℝ)| < 1 / 6 from hxs ▸ hdl]
      have hcg : (1 / 2 : ℝ) ≤ Real.cos δ := by rw [← Real.cos_pi_div_three, ← Real.cos_abs δ]; exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg δ) (by linarith [Real.pi_pos]) hδl.le
      refine ⟨k, by lia, by have := Nat.lt_succ_iff.mp b.2; lia, ?_⟩
      rwa [show ((k * N₀ : ℕ) : ℝ) * θ = δ + (m : ℤ) * ((2 : ℝ) * Real.pi) by dsimp only [δ]; ring, Real.cos_add_int_mul_two_pi]
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj) with hlt | hgt
  · obtain ⟨k, h1, h6, hc⟩ := hfl j₁ j₂ hlt hbox; exact ⟨k, h1, h6, Nat.le_mul_of_pos_left N₀ h1, Nat.mul_le_mul_right N₀ h6, hc⟩
  · obtain ⟨k, h1, h6, hc⟩ := hfl j₂ j₁ hgt hbox.symm; exact ⟨k, h1, h6, Nat.le_mul_of_pos_left N₀ h1, Nat.mul_le_mul_right N₀ h6, hc⟩

private theorem pow_le_rpow_inv_iff {x a : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) {n : ℕ} (hn : 1 ≤ n) : a ≤ x ^ (1 / (n : ℝ)) ↔ a ^ n ≤ x := by
  have hnp : (0 : ℝ) < n := by exact_mod_cast hn
  exact ⟨fun h => by have p := Real.rpow_le_rpow ha h hnp.le; rwa [Real.rpow_natCast, ← Real.rpow_mul hx, one_div_mul_cancel hnp.ne', Real.rpow_one] at p,
    fun h => by have p := Real.rpow_le_rpow (pow_nonneg ha n) h (one_div_pos.mpr hnp).le; rwa [← Real.rpow_natCast a n, ← Real.rpow_mul ha, mul_one_div_cancel hnp.ne', Real.rpow_one] at p⟩

private theorem rpow_inv_le_iff {x a : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) {n : ℕ} (hn : 1 ≤ n) : x ^ (1 / (n : ℝ)) ≤ a ↔ x ≤ a ^ n := by
  have hnp : (0 : ℝ) < n := by exact_mod_cast hn
  exact ⟨fun h => by have p := Real.rpow_le_rpow (Real.rpow_nonneg hx _) h hnp.le; rwa [← Real.rpow_mul hx, one_div_mul_cancel hnp.ne', Real.rpow_one, Real.rpow_natCast] at p,
    fun h => by have p := Real.rpow_le_rpow hx h (one_div_pos.mpr hnp).le; rwa [← Real.rpow_natCast a n, ← Real.rpow_mul ha, mul_one_div_cancel hnp.ne', Real.rpow_one] at p⟩

private theorem quartetLiTerm_abs_le_eight_pow {w : ℂ} (hw : 1 < ‖w‖) (n : ℕ) : |quartetLiTerm w n| ≤ 8 * ‖w‖ ^ n := by
  have hw0 : w ≠ 0 := fun h => by rw [h, norm_zero] at hw; linarith
  rw [(quartetLiTerm_polar_and_guard20a_oscillation w n).2.2.1 hw0]
  have hp1 : 1 ≤ ‖w‖ ^ n := one_le_pow₀ hw.le; have hip : ‖w‖⁻¹ ^ n ≤ ‖w‖ ^ n := (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hw.le)).trans hp1
  have ht := mul_le_mul (by linarith : 2 * (‖w‖ ^ n + ‖w‖⁻¹ ^ n) ≤ 4 * ‖w‖ ^ n) (Real.abs_cos_le_one ((n : ℝ) * Complex.arg w)) (abs_nonneg _) (by positivity)
  have hb := abs_add_le 4 (-(2 * (‖w‖ ^ n + ‖w‖⁻¹ ^ n) * Real.cos ((n : ℝ) * Complex.arg w)))
  rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2), abs_of_nonneg (by positivity : 0 ≤ ‖w‖ ^ n + ‖w‖⁻¹ ^ n)] at hb
  simpa [sub_eq_add_neg] using hb.trans (by linarith)

/-- **`GRH29.2b` (Countercase-Proves-Forward-Case Cayley Quartet Li Divergence & `limsup = ‖w‖ > 1`):** -/
theorem quartetLiTerm_pigeonhole_divergence_and_limsup {w : ℂ} (hw : 1 < ‖w‖) :
    (∀ N₀ : ℕ, 1 ≤ N₀ → ∃ n : ℕ, N₀ ≤ n ∧ n ≤ 6 * N₀ ∧ quartetLiTerm w n ≤ 4 - ‖w‖ ^ n) ∧
    (∀ M : ℝ, ∀ N₀ : ℕ, ∃ n : ℕ, N₀ ≤ n ∧ 1 ≤ n ∧ quartetLiTerm w n < -M) ∧
    (∀ r : ℝ, |r| < ‖w‖ → ∀ C : ℝ, ∀ N₀ : ℕ, ∃ n : ℕ, N₀ ≤ n ∧ 1 ≤ n ∧ C * r ^ n < |quartetLiTerm w n|) ∧
    (¬ (∀ r : ℝ, 1 < r → ∃ C : ℝ, ∀ n : ℕ, |quartetLiTerm w n| ≤ C * r ^ n)) ∧
    (¬ (∃ C : ℝ, ∀ n : ℕ, |quartetLiTerm w n| ≤ C)) ∧
    (limsup (fun n : ℕ => ((‖(quartetLiTerm w n : ℂ)‖₊ ^ (1 / (n : ℝ)) : ℝ≥0) : ℝ≥0∞)) atTop = (‖w‖₊ : ℝ≥0∞) ∧
      ¬ (limsup (fun n : ℕ => ((‖(quartetLiTerm w n : ℂ)‖₊ ^ (1 / (n : ℝ)) : ℝ≥0) : ℝ≥0∞)) atTop ≤ 1)) := by
  have hw0 : w ≠ 0 := fun h => by rw [h, norm_zero] at hw; linarith
  have hpig : ∀ N₀ : ℕ, 1 ≤ N₀ → ∃ n : ℕ, N₀ ≤ n ∧ n ≤ 6 * N₀ ∧ quartetLiTerm w n ≤ 4 - ‖w‖ ^ n := fun N₀ hN => by
    obtain ⟨k, _, _, hlo, hhi, hcos⟩ := pigeonhole_cos_ge_half_witness (Complex.arg w) hN
    refine ⟨k * N₀, hlo, hhi, ?_⟩; rw [(quartetLiTerm_polar_and_guard20a_oscillation w (k * N₀)).2.2.1 hw0]
    have hm := mul_le_mul_of_nonneg_left hcos (by positivity : 0 ≤ ‖w‖ ^ (k * N₀) + ‖w‖⁻¹ ^ (k * N₀))
    linarith [show 0 ≤ ‖w‖⁻¹ ^ (k * N₀) by positivity]
  have hneg : ∀ M : ℝ, ∀ N₀ : ℕ, ∃ n : ℕ, N₀ ≤ n ∧ 1 ≤ n ∧ quartetLiTerm w n < -M := fun M N₀ => by
    obtain ⟨N₁, hN₁⟩ := pow_unbounded_of_one_lt (max (M + 4) 0 + 1) hw
    obtain ⟨n, hnl, _, _⟩ := hpig (max (max N₀ 1) N₁) (le_trans (le_max_right N₀ 1) (le_max_left _ N₁))
    have hp := hN₁.le.trans (pow_le_pow_right₀ hw.le (le_trans (le_max_right _ N₁) hnl))
    exact ⟨n, le_trans (le_trans (le_max_left N₀ 1) (le_max_left _ N₁)) hnl, le_trans (le_trans (le_max_right N₀ 1) (le_max_left _ N₁)) hnl, by linarith [le_max_left (M + 4) 0]⟩
  have hbeat : ∀ r : ℝ, |r| < ‖w‖ → ∀ C : ℝ, ∀ N₀ : ℕ, ∃ n : ℕ, N₀ ≤ n ∧ 1 ≤ n ∧ C * r ^ n < |quartetLiTerm w n| := fun r hr C N₀ => by
    set R₀ : ℝ := max |r| 1; have hrat : 1 < ‖w‖ / R₀ := (one_lt_div (by linarith [le_max_right |r| 1])).mpr (max_lt hr hw)
    obtain ⟨N₁, hN₁⟩ := pow_unbounded_of_one_lt (2 * (|C| + 1) + 1) hrat; obtain ⟨N₂, hN₂⟩ := pow_unbounded_of_one_lt (8 : ℝ) hw
    obtain ⟨n, hnl, _, hql⟩ := hpig (max (max N₀ 1) (max N₁ N₂)) (le_trans (le_max_right N₀ 1) (le_max_left _ _))
    have hw8 : (8 : ℝ) ≤ ‖w‖ ^ n := hN₂.le.trans (pow_le_pow_right₀ hw.le (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hnl))
    have hqa : ‖w‖ ^ n / 2 ≤ |quartetLiTerm w n| := by rw [abs_of_neg (by linarith)]; linarith
    have hrn := hN₁.le.trans (pow_le_pow_right₀ hrat.le (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hnl))
    rw [div_pow] at hrn
    have hmul := (le_div_iff₀ (by positivity : 0 < R₀ ^ n)).mp hrn; have hR1 : 1 ≤ R₀ ^ n := one_le_pow₀ (le_max_right _ 1)
    have hmain : |C| * R₀ ^ n < ‖w‖ ^ n / 2 := by nlinarith
    have hCr : C * r ^ n ≤ |C| * R₀ ^ n := (le_abs_self _).trans <| by
      rw [abs_mul, abs_pow]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg r) (le_max_left _ _) n) (abs_nonneg C)
    exact ⟨n, le_trans (le_trans (le_max_left N₀ 1) (le_max_left _ _)) hnl, le_trans (le_trans (le_max_right N₀ 1) (le_max_left _ _)) hnl, by linarith⟩
  have hno_sub : ¬ (∀ r : ℝ, 1 < r → ∃ C : ℝ, ∀ n : ℕ, |quartetLiTerm w n| ≤ C * r ^ n) := fun h => by
    obtain ⟨C, hC⟩ := h ((1 + ‖w‖) / 2) (by linarith); obtain ⟨n, _, _, hl⟩ := hbeat ((1 + ‖w‖) / 2) (by rw [abs_of_pos (by linarith)]; linarith) C 0; linarith [hC n]
  have hno_bdd : ¬ (∃ C : ℝ, ∀ n : ℕ, |quartetLiTerm w n| ≤ C) := fun ⟨C, hC⟩ => by
    obtain ⟨n, _, _, hl⟩ := hbeat 1 (by simpa using hw) C 0; have := hC n; rw [one_pow, mul_one] at hl; linarith
  set a : ℕ → ℝ≥0∞ := fun n => ((‖(quartetLiTerm w n : ℂ)‖₊ ^ (1 / (n : ℝ)) : ℝ≥0) : ℝ≥0∞)
  have hav : ∀ n : ℕ, a n = ENNReal.ofReal (|quartetLiTerm w n| ^ (1 / (n : ℝ))) := fun n => by
    dsimp only [a]; rw [← ENNReal.ofReal_coe_nnreal]; congr 1; push_cast; change ‖(quartetLiTerm w n : ℂ)‖ ^ (1 / (n : ℝ)) = _; rw [Complex.norm_real, Real.norm_eq_abs]
  have hge : (‖w‖₊ : ℝ≥0∞) ≤ limsup a atTop := ENNReal.le_of_forall_nnreal_lt fun r hr => by
    refine le_limsup_of_frequently_le (Filter.frequently_atTop.mpr fun N₀ => ?_)
    obtain ⟨n, hnl, hn1, hb⟩ := hbeat (r : ℝ) (by rw [abs_of_nonneg r.coe_nonneg]; exact_mod_cast (ENNReal.coe_lt_coe.mp hr)) 1 N₀
    refine ⟨n, hnl, ?_⟩; rw [hav n, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal ((pow_le_rpow_inv_iff (abs_nonneg _) r.coe_nonneg hn1).mpr (by linarith [one_mul ((r : ℝ) ^ n)]))
  have hle : limsup a atTop ≤ (‖w‖₊ : ℝ≥0∞) := by
    by_contra hnot; obtain ⟨c, hwc, hcl⟩ := exists_between (lt_of_not_ge hnot); lift c to ℝ≥0 using (lt_of_lt_of_le hcl le_top).ne
    have hrat : 1 < (c : ℝ) / ‖w‖ := (one_lt_div (by linarith)).mpr (by exact_mod_cast (ENNReal.coe_lt_coe.mp hwc))
    obtain ⟨N₁, hN₁⟩ := pow_unbounded_of_one_lt (8 : ℝ) hrat
    refine (not_le_of_gt hcl) (limsup_le_of_le (by isBoundedDefault) (eventually_atTop.mpr ⟨max N₁ 1, fun n hn => ?_⟩))
    have h8 := hN₁.le.trans (pow_le_pow_right₀ hrat.le (le_trans (le_max_left N₁ 1) hn)); rw [div_pow] at h8
    have hql := (quartetLiTerm_abs_le_eight_pow hw n).trans ((le_div_iff₀ (by positivity)).mp h8)
    rw [hav n, ← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal ((rpow_inv_le_iff (abs_nonneg _) c.coe_nonneg (le_trans (le_max_right N₁ 1) hn)).mpr hql)
  have heq := le_antisymm hle hge
  refine ⟨hpig, hneg, hbeat, hno_sub, hno_bdd, heq, fun hle1 => ?_⟩
  rw [heq] at hle1
  have hw1' : ‖w‖ ≤ 1 := by exact_mod_cast ENNReal.coe_le_one_iff.mp hle1
  linarith

private theorem iteratedDeriv_congr_nhdsR {f g : ℂ → ℂ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) : ∀ n : ℕ, iteratedDeriv n f z = iteratedDeriv n g z
  | 0 => by simpa [iteratedDeriv_zero] using h.self_of_nhds
  | n + 1 => by rw [iteratedDeriv_succ, iteratedDeriv_succ]; have hp : iteratedDeriv n f =ᶠ[𝓝 z] iteratedDeriv n g := by filter_upwards [h.eventually_nhds] with w hw; exact iteratedDeriv_congr_nhdsR hw n
                exact hp.deriv_eq

private theorem iteratedDeriv_mobiusLinearLogDeriv (a : ℂ) : ∀ (n : ℕ) (u : ℂ), 1 - u ≠ 0 → 1 - a * u ≠ 0 →
    iteratedDeriv n (fun z : ℂ => (1 - z)⁻¹ - a * (1 - a * z)⁻¹) u = ((Nat.factorial n : ℕ) : ℂ) * ((1 - u)⁻¹ ^ (n + 1) - a ^ (n + 1) * (1 - a * u)⁻¹ ^ (n + 1))
  | 0, u, _, _ => by simp [iteratedDeriv_zero]
  | n + 1, u, hu1, hu2 => by
    have hV : IsOpen ({z : ℂ | 1 - z ≠ 0} ∩ {z : ℂ | 1 - a * z ≠ 0}) := ((continuous_const.sub continuous_id).isOpen_preimage _ isOpen_ne).inter ((continuous_const.sub (continuous_const.mul continuous_id)).isOpen_preimage _ isOpen_ne)
    have heq : iteratedDeriv n (fun z : ℂ => (1 - z)⁻¹ - a * (1 - a * z)⁻¹) =ᶠ[𝓝 u] fun z : ℂ => ((Nat.factorial n : ℕ) : ℂ) * ((1 - z)⁻¹ ^ (n + 1) - a ^ (n + 1) * (1 - a * z)⁻¹ ^ (n + 1)) := by
      filter_upwards [hV.mem_nhds ⟨hu1, hu2⟩] with z hz; exact iteratedDeriv_mobiusLinearLogDeriv a n z hz.1 hz.2
    rw [iteratedDeriv_succ, heq.deriv_eq]
    have hd1 : HasDerivAt (fun z : ℂ => (1 - z)⁻¹) ((1 - u)⁻¹ ^ 2) u := by
      have h0 : HasDerivAt (fun z : ℂ => 1 - z) (-1) u := by simpa using (hasDerivAt_id u).const_sub (1 : ℂ)
      convert h0.inv hu1 using 1; rw [inv_pow]; ring
    have hd2 : HasDerivAt (fun z : ℂ => (1 - a * z)⁻¹) (a * (1 - a * u)⁻¹ ^ 2) u := by
      have h0 : HasDerivAt (fun z : ℂ => 1 - a * z) (-a) u := by simpa using ((hasDerivAt_id u).const_mul a).const_sub (1 : ℂ)
      convert h0.inv hu2 using 1; rw [inv_pow]; ring
    have hder := (((hd1.pow (n + 1)).sub ((hd2.pow (n + 1)).const_mul (a ^ (n + 1)))).const_mul ((Nat.factorial n : ℕ) : ℂ)).deriv
    dsimp only [Pi.sub_apply, Pi.pow_apply] at hder
    rw [hder, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, show (1 - u)⁻¹ ^ (n + 1 + 1) = (1 - u)⁻¹ ^ n * (1 - u)⁻¹ ^ 2 by ring,
      show (1 - a * u)⁻¹ ^ (n + 1 + 1) = (1 - a * u)⁻¹ ^ n * (1 - a * u)⁻¹ ^ 2 by ring, pow_succ a (n + 1)]; ring

private theorem liLogDerivCoeff_mobiusLinearZeroFactor (a : ℂ) (n : ℕ) :
    AnalyticOnNhd ℂ (fun u : ℂ => (1 - a * u) / (1 - u)) (Metric.ball 0 1) ∧
    ((1 - a * 0) / (1 - 0) : ℂ) ≠ 0 ∧ liLogDerivCoeff (fun u : ℂ => (1 - a * u) / (1 - u)) n = 1 - a ^ (n + 1) := by
  have han : AnalyticOnNhd ℂ (fun u : ℂ => (1 - a * u) / (1 - u)) (Metric.ball 0 1) :=
    DifferentiableOn.analyticOnNhd (fun u hu => by
      have h1u : 1 - u ≠ 0 := sub_ne_zero.mpr fun h => by simp [Metric.mem_ball, ← h] at hu
      exact (((differentiableAt_const (1 : ℂ)).sub ((differentiableAt_const a).mul differentiableAt_id)).div
        ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id) h1u).differentiableWithinAt) Metric.isOpen_ball
  have hV : IsOpen ({z : ℂ | 1 - z ≠ 0} ∩ {z : ℂ | 1 - a * z ≠ 0}) := ((continuous_const.sub continuous_id).isOpen_preimage _ isOpen_ne).inter ((continuous_const.sub (continuous_const.mul continuous_id)).isOpen_preimage _ isOpen_ne)
  have hg : (fun z : ℂ => deriv (fun u : ℂ => (1 - a * u) / (1 - u)) z / ((1 - a * z) / (1 - z))) =ᶠ[𝓝 (0 : ℂ)] fun z : ℂ => (1 - z)⁻¹ - a * (1 - a * z)⁻¹ := by
    filter_upwards [hV.mem_nhds ⟨by norm_num, by norm_num⟩] with z hz
    have hd : HasDerivAt (fun u : ℂ => (1 - a * u) / (1 - u)) ((1 - a) / (1 - z) ^ 2) z := by
      have hn : HasDerivAt (fun u : ℂ => 1 - a * u) (-a) z := by simpa using ((hasDerivAt_id z).const_mul a).const_sub (1 : ℂ)
      have hdn : HasDerivAt (fun u : ℂ => 1 - u) (-1) z := by simpa using (hasDerivAt_id z).const_sub (1 : ℂ)
      convert hn.div hdn hz.1 using 1; ring
    rw [hd.deriv]
    calc ((1 - a) / (1 - z) ^ 2) / ((1 - a * z) / (1 - z)) = (1 - a) / ((1 - z) * (1 - a * z)) := by field_simp [hz.1, hz.2]
      _ = 1 / (1 - z) - a / (1 - a * z) := by rw [div_sub_div _ _ hz.1 hz.2]; congr 1; ring
      _ = (1 - z)⁻¹ - a * (1 - a * z)⁻¹ := by rw [one_div, div_eq_mul_inv]
  refine ⟨han, by norm_num, ?_⟩
  unfold liLogDerivCoeff; rw [iteratedDeriv_congr_nhdsR hg n, iteratedDeriv_mobiusLinearLogDeriv a n 0 (by norm_num) (by norm_num)]
  have hfac : ((Nat.factorial n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  simp only [sub_zero, inv_one, one_pow, mul_zero]; field_simp [hfac]

/-- **`GRH29.2c` (Countercase-Proves-Forward-Case Perturbation of Disk-Analytic `H` by `quartetCayleyFactor w`):** -/
theorem quartetCayleyFactor_li_coeff_and_countercase_perturbation (w : ℂ) :
    AnalyticOnNhd ℂ (quartetCayleyFactor w) (Metric.ball 0 1) ∧
    quartetCayleyFactor w 0 = 1 ∧ quartetCayleyFactor w 0 ≠ 0 ∧
    (∀ n : ℕ, liLogDerivCoeff (quartetCayleyFactor w) n = (quartetLiTerm w (n + 1) : ℂ)) ∧
    (1 < ‖w‖ → ∀ {H : ℂ → ℂ}, AnalyticOnNhd ℂ H (Metric.ball 0 1) → H 0 ≠ 0 →
      let H_pert : ℂ → ℂ := fun u => H u * quartetCayleyFactor w u
      AnalyticOnNhd ℂ H_pert (Metric.ball 0 1) ∧ H_pert 0 ≠ 0 ∧ ‖w⁻¹‖ < 1 ∧ H_pert w⁻¹ = 0 ∧
      (∀ n : ℕ, liLogDerivCoeff H_pert n = liLogDerivCoeff H n + (quartetLiTerm w (n + 1) : ℂ)) ∧
      ¬ (limsup (fun n : ℕ => ((‖liLogDerivCoeff H_pert n‖₊ ^ (1 / (n : ℝ)) : ℝ≥0) : ℝ≥0∞)) atTop ≤ 1) ∧
      (limsup (fun n : ℕ => ((‖liLogDerivCoeff H n‖₊ ^ (1 / (n : ℝ)) : ℝ≥0) : ℝ≥0∞)) atTop ≤ 1 →
        ∀ M : ℝ, ∀ N₀ : ℕ, ∃ n : ℕ, N₀ ≤ n ∧ (liLogDerivCoeff H_pert n).re < -M)) := by
  have h1 := liLogDerivCoeff_mobiusLinearZeroFactor w; have h2 := liLogDerivCoeff_mobiusLinearZeroFactor (starRingEnd ℂ w)
  have h3 := liLogDerivCoeff_mobiusLinearZeroFactor w⁻¹; have h4 := liLogDerivCoeff_mobiusLinearZeroFactor (starRingEnd ℂ w⁻¹)
  have h12 := langlands_product_li_additivity_and_disk_iff.1 (h1 0).1 (h2 0).1 (h1 0).2.1 (h2 0).2.1
  have h123 := langlands_product_li_additivity_and_disk_iff.1 h12.1 (h3 0).1 h12.2.1 (h3 0).2.1
  have h1234 := langlands_product_li_additivity_and_disk_iff.1 h123.1 (h4 0).1 h123.2.1 (h4 0).2.1
  have hq_an : AnalyticOnNhd ℂ (quartetCayleyFactor w) (Metric.ball 0 1) := h1234.1
  have hq0 : quartetCayleyFactor w 0 = 1 := by unfold quartetCayleyFactor; norm_num
  have hq_ne0 : quartetCayleyFactor w 0 ≠ 0 := by rw [hq0]; norm_num
  have hcf : ∀ n : ℕ, liLogDerivCoeff (quartetCayleyFactor w) n = (quartetLiTerm w (n + 1) : ℂ) := fun n => by
    change liLogDerivCoeff (fun u => ((1 - w * u) / (1 - u)) * ((1 - starRingEnd ℂ w * u) / (1 - u)) * ((1 - w⁻¹ * u) / (1 - u)) * ((1 - starRingEnd ℂ w⁻¹ * u) / (1 - u))) n = _
    rw [h1234.2.2.2 n, h123.2.2.2 n, h12.2.2.2 n, (h1 n).2.2, (h2 n).2.2, (h3 n).2.2, (h4 n).2.2]; exact (quartetLiTerm_polar_and_guard20a_oscillation w (n + 1)).1
  refine ⟨hq_an, hq0, hq_ne0, hcf, fun hw1 {H} hHan hH0 => ?_⟩
  have hpr := langlands_product_li_additivity_and_disk_iff.1 hHan hq_an hH0 hq_ne0
  have hw0 : w ≠ 0 := fun h => by rw [h, norm_zero] at hw1; linarith
  have hz0 : H w⁻¹ * quartetCayleyFactor w w⁻¹ = 0 := by simp only [quartetCayleyFactor, mul_inv_cancel₀ hw0, sub_self, zero_div, zero_mul, mul_zero]
  have hadd : ∀ n : ℕ, liLogDerivCoeff (fun u => H u * quartetCayleyFactor w u) n = liLogDerivCoeff H n + (quartetLiTerm w (n + 1) : ℂ) := fun n => by rw [hpr.2.2.2 n, hcf n]
  refine ⟨hpr.1, hpr.2.1, by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hw1, hz0, hadd,
    fun hle => (unitDisk_nonzero_iff_li_limsup_le_one hpr.1 hpr.2.1).mpr hle w⁻¹ (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hw1) hz0, fun hHl M N₀ => ?_⟩
  set r₀ : ℝ := (1 + ‖w‖) / 2; have hr₀1 : 1 < r₀ := by dsimp only [r₀]; linarith
  let rNN : ℝ≥0 := ⟨r₀, by linarith⟩; have hrl : (1 : ℝ≥0∞) < (rNN : ℝ≥0∞) := by exact_mod_cast (ENNReal.one_lt_coe_iff.mpr hr₀1)
  obtain ⟨N_H, hNH⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt (lt_of_le_of_lt hHl hrl) (by isBoundedDefault))
  have hrat : 1 < ‖w‖ / r₀ := (one_lt_div (by linarith)).mpr (by dsimp only [r₀]; linarith)
  obtain ⟨N₁, hN₁⟩ := pow_unbounded_of_one_lt (4 * r₀ + 2 * |M| + 16) hrat
  obtain ⟨m, hml, _, hqm⟩ := (quartetLiTerm_pigeonhole_divergence_and_limsup hw1).1 (max (max (N₀ + 2) (N_H + 2)) N₁) (by lia)
  set n : ℕ := m - 1; have hnm : n + 1 = m := Nat.sub_add_cancel (by lia : 1 ≤ m)
  have hHnn : ‖liLogDerivCoeff H n‖ ≤ r₀ ^ n := by
    have hc' : ((‖liLogDerivCoeff H n‖₊ ^ (1 / (n : ℝ)) : ℝ≥0) : ℝ) < (rNN : ℝ) :=
      NNReal.coe_lt_coe.mpr (ENNReal.coe_lt_coe.mp (hNH n (by lia)))
    rw [NNReal.coe_rpow] at hc'
    change ‖liLogDerivCoeff H n‖ ^ (1 / (n : ℝ)) < r₀ at hc'
    exact (rpow_inv_le_iff (norm_nonneg _) (by linarith : 0 ≤ r₀) (by lia : 1 ≤ n)).mp hc'.le
  have hHnr : (liLogDerivCoeff H n).re ≤ r₀ ^ m := ((Complex.re_le_norm _).trans hHnn).trans (by rw [← hnm]; exact pow_le_pow_right₀ hr₀1.le (Nat.le_succ n))
  have hrm := hN₁.le.trans (pow_le_pow_right₀ hrat.le (le_trans (le_max_right _ _) hml)); rw [div_pow] at hrm
  have hmul := (le_div_iff₀ (by positivity : 0 < r₀ ^ m)).mp hrm; have hr0m : 1 ≤ r₀ ^ m := one_le_pow₀ hr₀1.le
  have hsplit : r₀ ^ m + (2 * |M| + 16) * r₀ ^ m ≤ ‖w‖ ^ m := le_trans (by nlinarith) hmul
  have hlow : 2 * |M| + 16 ≤ (2 * |M| + 16) * r₀ ^ m := le_mul_of_one_le_right (by positivity [abs_nonneg M]) hr0m
  refine ⟨n, by lia, ?_⟩; rw [hadd n, Complex.add_re, Complex.ofReal_re, hnm]; linarith [le_abs_self M, abs_nonneg M]

-- SECTION 4 (`GRH29.3`): UNIVERSAL FINITE LANGLANDS ADDITIVITY & CYCLOTOMICS

private theorem hasDerivAt_conj_comp_conjR {f : ℂ → ℂ} {d z : ℂ} (hf : HasDerivAt f d (starRingEnd ℂ z)) :
    HasDerivAt (fun w : ℂ => starRingEnd ℂ (f (starRingEnd ℂ w))) (starRingEnd ℂ d) z := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hf ⊢
  have ht : Tendsto (fun t : ℂ => starRingEnd ℂ t) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa [map_zero] using (Complex.continuous_conj.continuousAt (x := (0 : ℂ))).tendsto.mono_left nhdsWithin_le_nhds,
      by filter_upwards [self_mem_nhdsWithin] with t ht h0; exact ht ((map_eq_zero (starRingEnd ℂ)).mp h0)⟩
  refine ((Complex.continuous_conj.continuousAt (x := d)).tendsto.comp (hf.comp ht)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t _; dsimp only [Function.comp_apply, smul_eq_mul]; rw [map_mul, map_inv₀, map_sub, Complex.conj_conj, map_add]

private theorem analyticOnNhd_iteratedDerivR {f : ℂ → ℂ} {U : Set ℂ} (hf : AnalyticOnNhd ℂ f U) : ∀ n : ℕ, AnalyticOnNhd ℂ (iteratedDeriv n f) U
  | 0 => by simpa [iteratedDeriv_zero] using hf
  | n + 1 => by rw [iteratedDeriv_succ]; exact (analyticOnNhd_iteratedDerivR hf n).deriv

private theorem iteratedDeriv_conjFactor_on_ball {g : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hg : AnalyticOnNhd ℂ g (Metric.ball 0 r)) :
    ∀ (n : ℕ) (u : ℂ), u ∈ Metric.ball (0 : ℂ) r → iteratedDeriv n (fun z => starRingEnd ℂ (g (starRingEnd ℂ z))) u = starRingEnd ℂ (iteratedDeriv n g (starRingEnd ℂ u))
  | 0, u, _ => by simp [iteratedDeriv_zero]
  | n + 1, u, hu => by
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have heq : iteratedDeriv n (fun z => starRingEnd ℂ (g (starRingEnd ℂ z))) =ᶠ[𝓝 u] fun z => starRingEnd ℂ (iteratedDeriv n g (starRingEnd ℂ z)) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hu] with z hz; exact iteratedDeriv_conjFactor_on_ball hr hg n z hz
    rw [heq.deriv_eq]; exact (hasDerivAt_conj_comp_conjR ((analyticOnNhd_iteratedDerivR hg n) _ (by simpa [Metric.mem_ball, Complex.norm_conj] using hu)).differentiableAt.hasDerivAt).deriv

private theorem conjFactor_analytic_and_li_coeff {H : ℂ → ℂ} (hH : AnalyticOnNhd ℂ H (Metric.ball 0 1)) (hH0 : H 0 ≠ 0) :
    AnalyticOnNhd ℂ (conjFactor H) (Metric.ball 0 1) ∧ conjFactor H 0 ≠ 0 ∧
    (∀ u : ℂ, ‖u‖ < 1 → (conjFactor H u ≠ 0 ↔ H (starRingEnd ℂ u) ≠ 0)) ∧
    (∀ n : ℕ, liLogDerivCoeff (conjFactor H) n = starRingEnd ℂ (liLogDerivCoeff H n)) := by
  have han : AnalyticOnNhd ℂ (conjFactor H) (Metric.ball 0 1) := DifferentiableOn.analyticOnNhd (fun u hu =>
    (hasDerivAt_conj_comp_conjR (hH _ (by simpa [Metric.mem_ball, Complex.norm_conj] using hu)).differentiableAt.hasDerivAt).differentiableAt.differentiableWithinAt) Metric.isOpen_ball
  refine ⟨han, by simpa [conjFactor] using hH0, fun u _ => ⟨fun h h0 => h (by simp [conjFactor, h0]), fun h h0 => h ((map_eq_zero (starRingEnd ℂ)).mp h0)⟩, fun n => ?_⟩
  obtain ⟨ε₁, hε₁, hε⟩ := Metric.eventually_nhds_iff.mp ((hH 0 (Metric.mem_ball_self zero_lt_one)).continuousAt.eventually_ne hH0)
  set r : ℝ := min ε₁ 1; have hr : 0 < r := lt_min hε₁ zero_lt_one; have hr_sub : Metric.ball (0 : ℂ) r ⊆ Metric.ball (0 : ℂ) 1 := Metric.ball_subset_ball (min_le_right _ _)
  have hg : AnalyticOnNhd ℂ (fun z => deriv H z / H z) (Metric.ball 0 r) := (hH.deriv.mono hr_sub).div (hH.mono hr_sub) fun z hz => hε (lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_left _ _))
  have heq : (fun z => deriv (conjFactor H) z / conjFactor H z) =ᶠ[𝓝 (0 : ℂ)] fun z => starRingEnd ℂ (deriv H (starRingEnd ℂ z) / H (starRingEnd ℂ z)) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with z hz
    have hzr : ‖z‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hcz : starRingEnd ℂ z ∈ Metric.ball (0 : ℂ) 1 := by rw [Metric.mem_ball, dist_zero_right, Complex.norm_conj]; exact lt_of_lt_of_le hzr (min_le_right _ _)
    unfold conjFactor; rw [(hasDerivAt_conj_comp_conjR (hH _ hcz).differentiableAt.hasDerivAt).deriv, map_div₀]
  unfold liLogDerivCoeff; rw [iteratedDeriv_congr_nhdsR heq n, iteratedDeriv_conjFactor_on_ball hr hg n 0 (Metric.mem_ball_self hr), map_zero, map_mul, map_inv₀, map_natCast]

private theorem finset_prod_li_additivity {ι : Type*} (s : Finset ι) (F : ι → ℂ → ℂ)
    (hFan : ∀ i ∈ s, AnalyticOnNhd ℂ (F i) (Metric.ball 0 1)) (hF0 : ∀ i ∈ s, F i 0 ≠ 0) :
    AnalyticOnNhd ℂ (fun u => ∏ i ∈ s, F i u) (Metric.ball 0 1) ∧ (∏ i ∈ s, F i 0) ≠ 0 ∧
    ((∀ u : ℂ, ‖u‖ < 1 → (∏ i ∈ s, F i u) ≠ 0) ↔ ∀ i ∈ s, ∀ u : ℂ, ‖u‖ < 1 → F i u ≠ 0) ∧
    (∀ n : ℕ, liLogDerivCoeff (fun u => ∏ i ∈ s, F i u) n = ∑ i ∈ s, liLogDerivCoeff (F i) n) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨analyticOnNhd_const, by simp, ⟨fun _ _ hi => False.elim (Finset.notMem_empty _ hi), fun _ _ _ => by simp⟩, fun n => ?_⟩
    simp only [Finset.prod_empty, Finset.sum_empty]; unfold liLogDerivCoeff
    have h0 : ∀ m : ℕ, ∀ x : ℂ, iteratedDeriv m (fun _ : ℂ => (0 : ℂ)) x = 0 := fun m => by
      induction m with | zero => intro _; simp | succ m ihm => intro _; rw [iteratedDeriv_succ, show iteratedDeriv m (fun _ : ℂ => (0 : ℂ)) = fun _ => 0 from funext ihm, deriv_const]
    rw [show (fun u : ℂ => deriv (fun _ : ℂ => (1 : ℂ)) u / (1 : ℂ)) = fun _ => 0 by funext u; simp, h0 n 0, mul_zero]
  | @insert a t ha ih =>
    obtain ⟨iha, ih0, ihnz, ihli⟩ := ih (fun i hi => hFan i (Finset.mem_insert_of_mem hi)) (fun i hi => hF0 i (Finset.mem_insert_of_mem hi))
    have hs := langlands_product_li_additivity_and_disk_iff.1 (hFan a (Finset.mem_insert_self a t)) iha (hF0 a (Finset.mem_insert_self a t)) ih0
    have hpf : (fun u : ℂ => ∏ i ∈ insert a t, F i u) = fun u => F a u * ∏ i ∈ t, F i u := funext fun u => Finset.prod_insert ha
    refine ⟨hpf ▸ hs.1, by rw [Finset.prod_insert ha]; exact hs.2.1, ?_, fun n => by rw [hpf, hs.2.2.2 n, ihli n, Finset.sum_insert ha]⟩
    refine ⟨fun hp i hi u hu => ?_, fun hall u hu => ?_⟩
    · have h2 := hs.2.2.1.mp fun z hz => by simpa only [Finset.prod_insert ha] using hp z hz
      rcases Finset.mem_insert.mp hi with rfl | hit
      · exact h2.1 u hu
      · exact ihnz.mp h2.2 i hit u hu
    · rw [Finset.prod_insert ha]; exact hs.2.2.1.mpr ⟨fun z hz => hall a (Finset.mem_insert_self a t) z hz, ihnz.mpr fun i hit z hz => hall i (Finset.mem_insert_of_mem hit) z hz⟩ u hu

/-- **`GRH29.3a` (Universal Finite Artin/Langlands Product Li Additivity & Conjugate-Pair Reality):** -/
theorem universal_finite_langlands_product_li_additivity {ι : Type*} (s : Finset ι)
    (H : ι → ℂ → ℂ) (hH_an : ∀ i ∈ s, AnalyticOnNhd ℂ (H i) (Metric.ball 0 1)) (hH_ne0 : ∀ i ∈ s, H i 0 ≠ 0) :
    AnalyticOnNhd ℂ (fun u => ∏ i ∈ s, H i u) (Metric.ball 0 1) ∧ (∏ i ∈ s, H i 0) ≠ 0 ∧
    ((∀ u : ℂ, ‖u‖ < 1 → (∏ i ∈ s, H i u) ≠ 0) ↔ ∀ i ∈ s, ∀ u : ℂ, ‖u‖ < 1 → H i u ≠ 0) ∧
    (∀ n : ℕ, liLogDerivCoeff (fun u => ∏ i ∈ s, H i u) n = ∑ i ∈ s, liLogDerivCoeff (H i) n) ∧
    ((limsup (fun n : ℕ => ((‖liLogDerivCoeff (fun u => ∏ i ∈ s, H i u) n‖₊ ^ (1 / (n : ℝ)) : ℝ≥0) : ℝ≥0∞)) atTop ≤ 1) ↔
      ∀ i ∈ s, limsup (fun n : ℕ => ((‖liLogDerivCoeff (H i) n‖₊ ^ (1 / (n : ℝ)) : ℝ≥0) : ℝ≥0∞)) atTop ≤ 1) ∧
    (AnalyticOnNhd ℂ (fun u => ∏ i ∈ s, (H i u * conjFactor (H i) u)) (Metric.ball 0 1) ∧
      (∀ n : ℕ, liLogDerivCoeff (fun u => ∏ i ∈ s, (H i u * conjFactor (H i) u)) n = ((2 * ∑ i ∈ s, (liLogDerivCoeff (H i) n).re : ℝ) : ℂ)) ∧
      (∀ n : ℕ, (liLogDerivCoeff (fun u => ∏ i ∈ s, (H i u * conjFactor (H i) u)) n).im = 0) ∧
      ((∀ u : ℂ, ‖u‖ < 1 → (∏ i ∈ s, (H i u * conjFactor (H i) u)) ≠ 0) ↔ ∀ i ∈ s, ∀ u : ℂ, ‖u‖ < 1 → H i u ≠ 0)) := by
  obtain ⟨hpan, hp0, hpnz, hpli⟩ := finset_prod_li_additivity s H hH_an hH_ne0
  have hlim : (limsup (fun n : ℕ => ((‖liLogDerivCoeff (fun u => ∏ i ∈ s, H i u) n‖₊ ^ (1 / (n : ℝ)) : ℝ≥0) : ℝ≥0∞)) atTop ≤ 1) ↔
      ∀ i ∈ s, limsup (fun n : ℕ => ((‖liLogDerivCoeff (H i) n‖₊ ^ (1 / (n : ℝ)) : ℝ≥0) : ℝ≥0∞)) atTop ≤ 1 := by
    rw [← unitDisk_nonzero_iff_li_limsup_le_one hpan hp0, hpnz]; exact forall₂_congr fun i hi => unitDisk_nonzero_iff_li_limsup_le_one (hH_an i hi) (hH_ne0 i hi)
  obtain ⟨hp_an, _, hp_nz, hp_li⟩ := finset_prod_li_additivity s (fun i u => H i u * conjFactor (H i) u)
    (fun i hi => (hH_an i hi).mul (conjFactor_analytic_and_li_coeff (hH_an i hi) (hH_ne0 i hi)).1)
    (fun i hi => mul_ne_zero (hH_ne0 i hi) (conjFactor_analytic_and_li_coeff (hH_an i hi) (hH_ne0 i hi)).2.1)
  have hpair_re : ∀ n : ℕ, liLogDerivCoeff (fun u => ∏ i ∈ s, (H i u * conjFactor (H i) u)) n = ((2 * ∑ i ∈ s, (liLogDerivCoeff (H i) n).re : ℝ) : ℂ) := fun n => by
    rw [hp_li n]
    have ht : ∀ i ∈ s, liLogDerivCoeff (fun u => H i u * conjFactor (H i) u) n = ((2 * (liLogDerivCoeff (H i) n).re : ℝ) : ℂ) := fun i hi => by
      have hcf := conjFactor_analytic_and_li_coeff (hH_an i hi) (hH_ne0 i hi)
      rw [(langlands_product_li_additivity_and_disk_iff.1 (hH_an i hi) hcf.1 (hH_ne0 i hi) hcf.2.1).2.2.2 n, hcf.2.2.2 n, Complex.add_conj]
    rw [Finset.sum_congr rfl ht, ← Complex.ofReal_sum, ← Finset.mul_sum, Complex.ofReal_mul]
  have hpair_nz : (∀ u : ℂ, ‖u‖ < 1 → (∏ i ∈ s, (H i u * conjFactor (H i) u)) ≠ 0) ↔ ∀ i ∈ s, ∀ u : ℂ, ‖u‖ < 1 → H i u ≠ 0 := by
    rw [hp_nz]; refine ⟨fun h i hi u hu => (mul_ne_zero_iff.mp (h i hi u hu)).1, fun h i hi u hu => ?_⟩
    exact mul_ne_zero (h i hi u hu) (((conjFactor_analytic_and_li_coeff (hH_an i hi) (hH_ne0 i hi)).2.2.1 u hu).mpr (h i hi _ (by simpa [Complex.norm_conj] using hu)))
  exact ⟨hpan, hp0, hpnz, hpli, hlim, hp_an, hpair_re, fun n => by rw [hpair_re n, Complex.ofReal_im], hpair_nz⟩

/-- **`GRH29.3b` (Universal Finite-Sum Guinand–Weil Prime-Power Additivity without `‖∑ w_i‖ ≤ 1`):** -/
theorem universal_finite_weil_sum_additivity {ι : Type*} (s : Finset ι)
    {κ : Type*} (S : Finset κ) {α : ℝ} (hα : 0 < α) (t₀ : ℝ) (x : κ → ℝ) (c : κ → ℂ)
    (w : ι → ℕ → ℂ) (hw : ∀ i ∈ s, ∀ n : ℕ, ‖w i n‖ ≤ 1) :
    let g := shiftedGaussianConv S α t₀ x c
    Summable (fun n : ℕ => ‖primePowerWeilTerm (fun k => ∑ i ∈ s, w i k) g n‖) ∧
    primePowerWeilSum (fun k => ∑ i ∈ s, w i k) g = ∑ i ∈ s, primePowerWeilSum (w i) g ∧
    primePowerWeilPrefix720 (fun k => ∑ i ∈ s, w i k) g = ∑ i ∈ s, primePowerWeilPrefix720 (w i) g ∧
    primePowerWeilWave720 (fun k => ∑ i ∈ s, w i k) g = ∑ i ∈ s, primePowerWeilWave720 (w i) g := by
  intro g
  have ht : ∀ n : ℕ, primePowerWeilTerm (fun k => ∑ i ∈ s, w i k) g n = ∑ i ∈ s, primePowerWeilTerm (w i) g n := fun n => by
    unfold primePowerWeilTerm
    split_ifs with h
    · rw [map_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
    · simp
  have hni : ∀ i ∈ s, Summable (fun n : ℕ => ‖primePowerWeilTerm (w i) g n‖) := fun i hi => (primePowerWeilSum_summable_and_6fact_bisection S hα t₀ x c (w i) (hw i hi)).2.1
  have hsi : ∀ i ∈ s, Summable (primePowerWeilTerm (w i) g) := fun i hi => Summable.of_norm (hni i hi)
  exact ⟨Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => by rw [ht n]; exact norm_sum_le s _) (summable_sum hni),
    by unfold primePowerWeilSum; simp_rw [ht]; exact Summable.tsum_finsetSum hsi,
    by unfold primePowerWeilPrefix720; simp_rw [ht]; exact Finset.sum_comm,
    by unfold primePowerWeilWave720; simp_rw [ht]; exact Summable.tsum_finsetSum fun i hi => (summable_nat_add_iff lighthouseFactorial6Anchor).mpr (hsi i hi)⟩

/-- **`GRH29.3c` (`RH-GUARD-20b` Universal Primitive `χ*` vs. Imprimitive `χ` Cyclotomic Prime-Power Law):** -/
theorem cyclotomic_primitive_vs_imprimitive_primePow_weight :
    (∀ (m p k : ℕ) [NeZero m], p.Prime → 1 ≤ k →
      primitiveCyclotomicPrimePowerWeight m p k =
        if ((p ^ k : ℕ) : ZMod (ordCompl[p] m)) = 1 then ((ordCompl[p] m).totient : ℂ) else 0) ∧
    (∀ (m p k : ℕ) [NeZero m], p.Prime → p ∣ m → 1 ≤ k → imprimitiveCyclotomicPrimePowerWeight m p k = 0) ∧
    (∀ (m p : ℕ) [NeZero m], p.Prime → p ∣ m → let k := (ordCompl[p] m).totient
      1 ≤ k ∧ primitiveCyclotomicPrimePowerWeight m p k = ((ordCompl[p] m).totient : ℂ) ∧
      ((ordCompl[p] m).totient : ℂ) ≠ 0 ∧ imprimitiveCyclotomicPrimePowerWeight m p k = 0) ∧
    (primitiveCyclotomicPrimePowerWeight 8 2 1 = 1 ∧ imprimitiveCyclotomicPrimePowerWeight 8 2 1 = 0 ∧
      primitiveCyclotomicPrimePowerWeight 12 2 2 = 2 ∧ imprimitiveCyclotomicPrimePowerWeight 12 2 2 = 0 ∧
      primitiveCyclotomicPrimePowerWeight 12 3 2 = 2 ∧ imprimitiveCyclotomicPrimePowerWeight 12 3 2 = 0) := by
  have hnc : ∀ {p k d : ℕ}, p.Prime → 1 ≤ k → p ∣ d → ¬ IsCoprime ((p ^ k : ℕ) : ℤ) (d : ℤ) := fun {p k d} hp hk hpd hcp => by
    obtain ⟨a, b, hab⟩ := hcp
    have h1 : (p : ℤ) ∣ 1 := hab ▸ dvd_add (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (dvd_pow_self p (by lia))) a)
      (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hpd) b)
    exact absurd (Nat.le_of_dvd zero_lt_one (Int.natCast_dvd_natCast.mp h1)) hp.one_lt.not_ge
  have hpw : ∀ (m p k : ℕ) [NeZero m], p.Prime → 1 ≤ k →
      primitiveCyclotomicPrimePowerWeight m p k = if ((p ^ k : ℕ) : ZMod (ordCompl[p] m)) = 1 then ((ordCompl[p] m).totient : ℂ) else 0 := by
    intro m p k _ hp hk; set mp : ℕ := ordCompl[p] m; have hmp_nz : NeZero mp := ⟨(Nat.ordCompl_pos p (NeZero.ne m)).ne'⟩
    have hdvd : mp ∣ m := Nat.ordCompl_dvd m p; have hcop : IsCoprime ((p ^ k : ℕ) : ℤ) (mp : ℤ) := by simpa only [mp] using ((Nat.coprime_ordCompl hp (NeZero.ne m)).pow_left k).isCoprime
    unfold primitiveCyclotomicPrimePowerWeight
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (DirichletCharacter ℂ m)) (fun χ => ¬ p ∣ χ.conductor)]
    have hvan : ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ m)).filter (fun χ => ¬ ¬ p ∣ χ.conductor), χ.primitiveCharacter ((p ^ k : ℕ) : ZMod χ.conductor) = 0 :=
      Finset.sum_eq_zero fun χ hχ => by simpa only [Int.cast_natCast] using (DirichletCharacter.apply_eq_zero_iff χ.primitiveCharacter ((p ^ k : ℕ) : ℤ)).mpr (hnc hp hk (not_not.mp (Finset.mem_filter.mp hχ).2))
    rw [hvan, add_zero]
    have hbij : ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ m)).filter (fun χ => ¬ p ∣ χ.conductor),
          χ.primitiveCharacter ((p ^ k : ℕ) : ZMod χ.conductor) = ∑ ψ : DirichletCharacter ℂ mp, ψ ((p ^ k : ℕ) : ZMod mp) := by
      symm; refine Finset.sum_bij (fun ψ _ => DirichletCharacter.changeLevel hdvd ψ) ?_ ?_ ?_ ?_
      · intro ψ _; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩; rw [DirichletCharacter.conductor_changeLevel ψ hdvd]
        exact fun hpd => Nat.not_dvd_ordCompl hp (NeZero.ne m) (hpd.trans (DirichletCharacter.conductor_dvd_level ψ))
      · exact fun _ _ _ _ h => DirichletCharacter.changeLevel_injective hdvd h
      · intro χ hχ; obtain ⟨_, ψ, hψ⟩ := (DirichletCharacter.mem_conductorSet_iff_conductor_dvd χ hdvd).mpr
          (Nat.dvd_ordCompl_of_dvd_not_dvd χ.conductor_dvd_level (Finset.mem_filter.mp hχ).2); exact ⟨ψ, Finset.mem_univ _, hψ.symm⟩
      · intro ψ _; simpa only [Int.cast_natCast] using ((DirichletCharacter.primitiveCharacter_changeLevel_apply hdvd ψ ((p ^ k : ℕ) : ℤ)).trans
          (DirichletCharacter.primitiveCharacter_apply_of_isCoprime ψ hcop)).symm
    rw [hbij]; exact DirichletCharacter.sum_characters_eq ℂ ((p ^ k : ℕ) : ZMod mp)
  have hiw : ∀ (m p k : ℕ) [NeZero m], p.Prime → p ∣ m → 1 ≤ k → imprimitiveCyclotomicPrimePowerWeight m p k = 0 :=
    fun m p k _ hp hpm hk => Finset.sum_eq_zero fun χ _ => by simpa only [Int.cast_natCast] using (DirichletCharacter.apply_eq_zero_iff χ ((p ^ k : ℕ) : ℤ)).mpr (hnc hp hk hpm)
  have hram : ∀ (m p : ℕ) [NeZero m], p.Prime → p ∣ m → let k := (ordCompl[p] m).totient
      1 ≤ k ∧ primitiveCyclotomicPrimePowerWeight m p k = ((ordCompl[p] m).totient : ℂ) ∧
      ((ordCompl[p] m).totient : ℂ) ≠ 0 ∧ imprimitiveCyclotomicPrimePowerWeight m p k = 0 := fun m p _ hp hpm => by
    dsimp only; have hk_pos : 1 ≤ (ordCompl[p] m).totient := Nat.totient_pos.mpr (Nat.ordCompl_pos p (NeZero.ne m))
    have hmod : ((p ^ (ordCompl[p] m).totient : ℕ) : ZMod (ordCompl[p] m)) = 1 := by
      rw [← Nat.cast_one (R := ZMod (ordCompl[p] m)), ZMod.natCast_eq_natCast_iff]; exact Nat.ModEq.pow_totient (Nat.coprime_ordCompl hp (NeZero.ne m))
    refine ⟨hk_pos, ?_, Nat.cast_ne_zero.mpr (by lia), hiw m p _ hp hpm hk_pos⟩; rw [hpw m p _ hp hk_pos, hmod]; simp only [↓reduceIte]
  have hw8 : primitiveCyclotomicPrimePowerWeight 8 2 1 = 1 ∧ imprimitiveCyclotomicPrimePowerWeight 8 2 1 = 0 := by
    have hp := hpw 8 2 1 (by norm_num) (by norm_num)
    rw [show ordCompl[2] 8 = 1 by rw [show (8 : ℕ) = 2 ^ 3 * 1 by norm_num]; exact Nat.ordCompl_pow_mul_of_not_dvd 3 (by norm_num) (by norm_num)] at hp
    simp only [Subsingleton.elim ((2 ^ 1 : ℕ) : ZMod 1) 1, ↓reduceIte, Nat.totient_one, Nat.cast_one] at hp
    exact ⟨hp, hiw 8 2 1 (by norm_num) (by norm_num) (by norm_num)⟩
  have hw12_2 : primitiveCyclotomicPrimePowerWeight 12 2 2 = 2 ∧ imprimitiveCyclotomicPrimePowerWeight 12 2 2 = 0 := by
    have hp := hpw 12 2 2 (by norm_num) (by norm_num)
    have hm : ((2 ^ 2 : ℕ) : ZMod 3) = 1 := by rw [← Nat.cast_one (R := ZMod 3), ZMod.natCast_eq_natCast_iff, Nat.ModEq]; norm_num
    rw [show ordCompl[2] 12 = 3 by rw [show (12 : ℕ) = 2 ^ 2 * 3 by norm_num]; exact Nat.ordCompl_pow_mul_of_not_dvd 2 (by norm_num) (by norm_num), hm, Nat.totient_prime (by norm_num)] at hp
    simp only [↓reduceIte, show (3 - 1 : ℕ) = 2 by norm_num, Nat.cast_ofNat] at hp; exact ⟨hp, hiw 12 2 2 (by norm_num) (by norm_num) (by norm_num)⟩
  have hw12_3 : primitiveCyclotomicPrimePowerWeight 12 3 2 = 2 ∧ imprimitiveCyclotomicPrimePowerWeight 12 3 2 = 0 := by
    have hp := hpw 12 3 2 (by norm_num) (by norm_num)
    have hm : ((3 ^ 2 : ℕ) : ZMod 4) = 1 := by rw [← Nat.cast_one (R := ZMod 4), ZMod.natCast_eq_natCast_iff, Nat.ModEq]; norm_num
    have ht4 : Nat.totient 4 = 2 := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num
    rw [show ordCompl[3] 12 = 4 by rw [show (12 : ℕ) = 3 ^ 1 * 4 by norm_num]; exact Nat.ordCompl_pow_mul_of_not_dvd 1 (by norm_num) (by norm_num), hm, ht4] at hp
    simp only [↓reduceIte, Nat.cast_ofNat] at hp; exact ⟨hp, hiw 12 3 2 (by norm_num) (by norm_num) (by norm_num)⟩
  exact ⟨hpw, hiw, hram, hw8.1, hw8.2, hw12_2.1, hw12_2.2, hw12_3.1, hw12_3.2⟩

private theorem generalCharAbsorber_conj_eq_inv {N : ℕ} [NeZero N] (hN2 : 2 ≤ N) {χ : DirichletCharacter ℂ N} (hprim : χ.IsPrimitive) (s : ℂ) :
    starRingEnd ℂ (generalCharAbsorber N χ (starRingEnd ℂ s)) = generalCharAbsorber N χ⁻¹ s := by
  have hχ1 : χ ≠ 1 := fun h => by rw [DirichletCharacter.IsPrimitive, h, DirichletCharacter.conductor_one] at hprim; linarith
  have hχi1 : χ⁻¹ ≠ 1 := fun h => hχ1 (by rw [← inv_inv χ, h, inv_one])
  have hconj_nat : ∀ {a : ℕ}, a ≠ 0 → ∀ u : ℂ, starRingEnd ℂ ((a : ℂ) ^ (starRingEnd ℂ u)) = (a : ℂ) ^ u := fun {a} ha u => by
    have hac : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ha
    rw [Complex.cpow_def_of_ne_zero hac, Complex.cpow_def_of_ne_zero hac, ← Complex.exp_conj, map_mul, Complex.conj_conj,
      show (a : ℂ) = ((a : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_log (Nat.cast_nonneg a), Complex.conj_ofReal]
  have hdL : Differentiable ℂ (fun z => starRingEnd ℂ (generalCharAbsorber N χ (starRingEnd ℂ z))) := fun z =>
    (hasDerivAt_conj_comp_conjR ((generalCharAbsorber_differentiable_and_unitDisk_analytic hN2 hprim).1 (starRingEnd ℂ z)).hasDerivAt).differentiableAt
  have hdR : Differentiable ℂ (generalCharAbsorber N χ⁻¹) := (generalCharAbsorber_differentiable_and_unitDisk_analytic hN2 hprim.inv).1
  have heq : ∀ z : ℂ, 1 < z.re → starRingEnd ℂ (generalCharAbsorber N χ (starRingEnd ℂ z)) = generalCharAbsorber N χ⁻¹ z := fun z hz => by
    have hLs : starRingEnd ℂ (DirichletCharacter.LFunction χ (starRingEnd ℂ z)) = DirichletCharacter.LFunction χ⁻¹ z := by
      have d1 : Differentiable ℂ (fun w => starRingEnd ℂ (DirichletCharacter.LFunction χ (starRingEnd ℂ w))) := fun w =>
        (hasDerivAt_conj_comp_conjR (DirichletCharacter.differentiable_LFunction hχ1 (starRingEnd ℂ w)).hasDerivAt).differentiableAt
      have d2 : Differentiable ℂ (DirichletCharacter.LFunction χ⁻¹) := DirichletCharacter.differentiable_LFunction hχi1
      rw [← analyticOnNhd_univ_iff_differentiable] at d1 d2
      refine congr_fun (d1.eq_of_eventuallyEq d2 (eventually_of_mem ((Complex.continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)) fun w hw => ?_)) z
      dsimp only; have hw' : 1 < (starRingEnd ℂ w).re := by simpa using hw
      rw [DirichletCharacter.LFunction_eq_LSeries χ hw', DirichletCharacter.LFunction_eq_LSeries χ⁻¹ hw]; unfold LSeries
      refine Eq.trans (((DirichletCharacter.LSeriesSummable_of_one_lt_re χ hw').hasSum.map (starRingEnd ℂ).toAddMonoidHom Complex.continuous_conj).tsum_eq.symm)
        (tsum_congr fun n => ?_)
      change starRingEnd ℂ (LSeries.term (fun x => χ x) (starRingEnd ℂ w) n) = LSeries.term (fun x => χ⁻¹ x) w n
      unfold LSeries.term
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · simp only [hn, ↓reduceIte, map_div₀, ← char_inv_eq_conj χ n, hconj_nat hn w]
    have hsq : χ (-1 : ZMod N) * χ (-1 : ZMod N) = 1 := by rw [← map_mul]; norm_num
    have hmul1 : χ⁻¹ (-1 : ZMod N) * χ (-1 : ZMod N) = 1 := by rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply isUnit_one.neg]
    have hneg1 : χ⁻¹ (-1 : ZMod N) = χ (-1 : ZMod N) := mul_right_cancel₀ (left_ne_zero_of_mul_eq_one hsq) (hmul1.trans hsq.symm)
    have hie : χ⁻¹.Even ↔ χ.Even := by change χ⁻¹ (-1 : ZMod N) = 1 ↔ χ (-1 : ZMod N) = 1; rw [hneg1]
    have hz0 : z ≠ 0 := fun h => by rw [h, Complex.zero_re] at hz; linarith
    have hcz0 : starRingEnd ℂ z ≠ 0 := fun h => hz0 (by simpa using congrArg (starRingEnd ℂ) h)
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ (starRingEnd ℂ z) (Or.inl hcz0),
      DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ⁻¹ z (Or.inl hz0), map_div₀] at hLs
    have hgam : starRingEnd ℂ (χ.gammaFactor (starRingEnd ℂ z)) = χ⁻¹.gammaFactor z := by
      rcases χ.even_or_odd with he | ho
      · rw [he.gammaFactor_def, (hie.mpr he).gammaFactor_def, Complex.Gammaℝ_conj, Complex.conj_conj]
      · have hoi : χ⁻¹.Odd := by change χ⁻¹ (-1 : ZMod N) = -1; rw [hneg1]; exact ho
        rw [ho.gammaFactor_def, hoi.gammaFactor_def, show starRingEnd ℂ z + 1 = starRingEnd ℂ (z + 1) by simp, Complex.Gammaℝ_conj, Complex.conj_conj]
    have hgne : χ⁻¹.gammaFactor z ≠ 0 := by
      rcases χ⁻¹.even_or_odd with he | ho
      · rw [he.gammaFactor_def]; exact Complex.Gammaℝ_ne_zero_of_re_pos (by linarith)
      · rw [ho.gammaFactor_def]; exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
    rw [hgam] at hLs
    have hc_eq : starRingEnd ℂ (DirichletCharacter.completedLFunction χ (starRingEnd ℂ z)) = DirichletCharacter.completedLFunction χ⁻¹ z := by
      have hm := congrArg (· * χ⁻¹.gammaFactor z) hLs; rwa [div_mul_cancel₀ _ hgne, div_mul_cancel₀ _ hgne] at hm
    have hNcp : starRingEnd ℂ ((N : ℂ) ^ ((starRingEnd ℂ z + (if χ.Even then (0 : ℂ) else 1)) / 2)) = (N : ℂ) ^ ((z + (if χ⁻¹.Even then (0 : ℂ) else 1)) / 2) := by
      have hif : (if χ⁻¹.Even then (0 : ℂ) else 1) = (if χ.Even then (0 : ℂ) else 1) := by simp only [hie]
      have harg : (starRingEnd ℂ z + (if χ.Even then (0 : ℂ) else 1)) / 2 = starRingEnd ℂ ((z + (if χ.Even then (0 : ℂ) else 1)) / 2) := by
        rcases χ.even_or_odd with he | ho
        · simp [he, map_ofNat]
        · have hne : ¬ χ.Even := fun he => χ.not_even_and_odd ⟨he, ho⟩; simp [hne, map_ofNat]
      rw [hif, harg]; exact hconj_nat (by linarith) _
    rw [(generalCharAbsorber_eq_completedLFunction hN2 hprim (starRingEnd ℂ z)).1, (generalCharAbsorber_eq_completedLFunction hN2 hprim.inv z).1, map_mul, hNcp, hc_eq]
  rw [← analyticOnNhd_univ_iff_differentiable] at hdL hdR
  exact congr_fun (hdL.eq_of_eventuallyEq hdR (eventually_of_mem ((Complex.continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)) heq)) s

private theorem generalCharUnitDiskH_congr_level {M₁ M₂ : ℕ} [NeZero M₁] [NeZero M₂] (hM : M₁ = M₂) {ψ₁ : DirichletCharacter ℂ M₁}
    {ψ₂ : DirichletCharacter ℂ M₂} {m : ℕ} [NeZero m] (h₁ : M₁ ∣ m) (h₂ : M₂ ∣ m) (hchg : DirichletCharacter.changeLevel h₁ ψ₁ = DirichletCharacter.changeLevel h₂ ψ₂) (u : ℂ) :
    generalCharUnitDiskH M₁ ψ₁ u = generalCharUnitDiskH M₂ ψ₂ u := by subst hM; have hψ : ψ₁ = ψ₂ := DirichletCharacter.changeLevel_injective h₁ hchg; subst hψ; rfl

private theorem generalCharUnitDiskH_li_conj {N : ℕ} [NeZero N] (hN2 : 2 ≤ N) {χ : DirichletCharacter ℂ N} (hprim : χ.IsPrimitive) (n : ℕ) :
    liLogDerivCoeff (generalCharUnitDiskH N χ⁻¹) n = starRingEnd ℂ (liLogDerivCoeff (generalCharUnitDiskH N χ) n) := by
  have han := generalCharAbsorber_differentiable_and_unitDisk_analytic hN2 hprim
  have heq : (fun u => deriv (generalCharUnitDiskH N χ⁻¹) u / generalCharUnitDiskH N χ⁻¹ u) =ᶠ[𝓝 (0 : ℂ)] fun u => deriv (conjFactor (generalCharUnitDiskH N χ)) u / conjFactor (generalCharUnitDiskH N χ) u := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with u hu
    have hfn : generalCharUnitDiskH N χ⁻¹ =ᶠ[𝓝 u] conjFactor (generalCharUnitDiskH N χ) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hu] with z _; unfold conjFactor generalCharUnitDiskH
      rw [show 1 / (1 - starRingEnd ℂ z) = starRingEnd ℂ (1 / (1 - z)) by simp, generalCharAbsorber_conj_eq_inv hN2 hprim]
    rw [hfn.deriv_eq]; unfold conjFactor generalCharUnitDiskH; rw [show 1 / (1 - starRingEnd ℂ u) = starRingEnd ℂ (1 / (1 - u)) by simp, generalCharAbsorber_conj_eq_inv hN2 hprim]
  rw [show liLogDerivCoeff (generalCharUnitDiskH N χ⁻¹) n = liLogDerivCoeff (conjFactor (generalCharUnitDiskH N χ)) n by unfold liLogDerivCoeff; rw [iteratedDeriv_congr_nhdsR heq n]]
  exact (conjFactor_analytic_and_li_coeff han.2.1 han.2.2).2.2.2 n

private theorem primitiveCharUnitDiskFactor_analytic_and_conj {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) :
    AnalyticOnNhd ℂ (primitiveCharUnitDiskFactor χ) (Metric.ball 0 1) ∧ primitiveCharUnitDiskFactor χ 0 ≠ 0 ∧
    (∀ n : ℕ, liLogDerivCoeff (primitiveCharUnitDiskFactor χ⁻¹) n = starRingEnd ℂ (liLogDerivCoeff (primitiveCharUnitDiskFactor χ) n)) := by
  have han0 : AnalyticOnNhd ℂ (primitiveCharUnitDiskFactor χ) (Metric.ball 0 1) ∧ primitiveCharUnitDiskFactor χ 0 ≠ 0 := by
    unfold primitiveCharUnitDiskFactor; split_ifs with hc1
    · exact ⟨xiUnitDiskH_analyticOn_unitDisk.2.1, xiUnitDiskH_analyticOn_unitDisk.2.2.2⟩
    · have han := @generalCharAbsorber_differentiable_and_unitDisk_analytic χ.conductor ⟨χ.conductor_ne_zero⟩
        (by have := Nat.pos_of_ne_zero χ.conductor_ne_zero; lia) χ.primitiveCharacter χ.primitiveCharacter_isPrimitive
      exact ⟨han.2.1, han.2.2⟩
  refine ⟨han0.1, han0.2, fun n => ?_⟩
  have hci : χ⁻¹.conductor = χ.conductor := DirichletCharacter.conductor_inv χ
  have hpt : ∀ u ∈ Metric.ball (0 : ℂ) 1, conjFactor (primitiveCharUnitDiskFactor χ) u = primitiveCharUnitDiskFactor χ⁻¹ u := fun u hu => by
    have hu1 : u ≠ 1 := fun h => by rw [Metric.mem_ball, dist_zero_right, h, norm_one] at hu; exact lt_irrefl 1 hu
    unfold conjFactor primitiveCharUnitDiskFactor; by_cases hc1 : χ.conductor = 1
    · have hc1' : χ⁻¹.conductor = 1 := hci.trans hc1; simp only [hc1, hc1', ↓reduceIte]
      by_cases hu0 : u = 0
      · subst hu0; rw [map_zero, xiUnitDiskH_origin_and_circle_ray.1]; simp [map_ofNat]
      · set s : ℂ := 1 / (1 - u); have hs0 : s ≠ 0 := div_ne_zero one_ne_zero (sub_ne_zero.mpr hu1.symm)
        have hs1 : s ≠ 1 := fun h => hu0 (by have := congrArg (· * (1 - u)) h; dsimp only [s] at this; rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hu1.symm), one_mul] at this; linear_combination this)
        have hcs0 : starRingEnd ℂ s ≠ 0 := fun h => hs0 (by simpa using congrArg (starRingEnd ℂ) h); have hcs1 : starRingEnd ℂ s ≠ 1 := fun h => hs1 (by simpa using congrArg (starRingEnd ℂ) h)
        have hmu : mobiusUnitDiskU s = u := by unfold mobiusUnitDiskU; dsimp only [s]; field_simp [sub_ne_zero.mpr hu1.symm]; ring
        have hmcu : mobiusUnitDiskU (starRingEnd ℂ s) = starRingEnd ℂ u := by rw [(mobiusUnitDiskU_reciprocity_and_hemisphere_split 0).1 s, hmu]
        rw [← hmcu, ← hmu, xiUnitDiskH_origin_and_circle_ray.2.1 _ hcs0, xiUnitDiskH_origin_and_circle_ray.2.1 _ hs0,
          completedXiAbsorber_eq_completedRiemannZeta hcs0 hcs1, completedXiAbsorber_eq_completedRiemannZeta hs0 hs1,
          map_mul, map_mul, map_mul, map_sub, map_one, completedRiemannZeta_conj, Complex.conj_conj, Complex.conj_conj, map_div₀, map_one, map_ofNat]
    · have hc1' : χ⁻¹.conductor ≠ 1 := fun h => hc1 (hci.symm.trans h); simp only [hc1, hc1', ↓reduceIte]
      have h2 : 2 ≤ χ.conductor := by have := Nat.pos_of_ne_zero χ.conductor_ne_zero; lia
      have hchg : DirichletCharacter.changeLevel χ⁻¹.conductor_dvd_level χ⁻¹.primitiveCharacter = DirichletCharacter.changeLevel χ.conductor_dvd_level (χ.primitiveCharacter)⁻¹ := by
        rw [DirichletCharacter.changeLevel_primitiveCharacter, MonoidHom.map_inv, DirichletCharacter.changeLevel_primitiveCharacter]
      rw [@generalCharUnitDiskH_congr_level χ⁻¹.conductor χ.conductor ⟨χ⁻¹.conductor_ne_zero⟩ ⟨χ.conductor_ne_zero⟩ hci χ⁻¹.primitiveCharacter (χ.primitiveCharacter)⁻¹ m _ χ⁻¹.conductor_dvd_level χ.conductor_dvd_level hchg u]
      unfold generalCharUnitDiskH; rw [show 1 / (1 - starRingEnd ℂ u) = starRingEnd ℂ (1 / (1 - u)) by simp]
      exact @generalCharAbsorber_conj_eq_inv χ.conductor ⟨χ.conductor_ne_zero⟩ h2 χ.primitiveCharacter χ.primitiveCharacter_isPrimitive (1 / (1 - u))
  have heq : (fun u => deriv (primitiveCharUnitDiskFactor χ⁻¹) u / primitiveCharUnitDiskFactor χ⁻¹ u) =ᶠ[𝓝 (0 : ℂ)] fun u => deriv (conjFactor (primitiveCharUnitDiskFactor χ)) u / conjFactor (primitiveCharUnitDiskFactor χ) u := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with u hu
    have hfn : primitiveCharUnitDiskFactor χ⁻¹ =ᶠ[𝓝 u] conjFactor (primitiveCharUnitDiskFactor χ) := by filter_upwards [Metric.isOpen_ball.mem_nhds hu] with z hz; exact (hpt z hz).symm
    rw [hfn.deriv_eq, hpt u hu]
  rw [show liLogDerivCoeff (primitiveCharUnitDiskFactor χ⁻¹) n = liLogDerivCoeff (conjFactor (primitiveCharUnitDiskFactor χ)) n by unfold liLogDerivCoeff; rw [iteratedDeriv_congr_nhdsR heq n]]
  exact (conjFactor_analytic_and_li_coeff han0.1 han0.2).2.2.2 n

private theorem eulerFactor_ne_zero_of_re_posR {p : ℕ} (hp : p.Prime) {c s : ℂ} (hc : ‖c‖ ≤ 1) (hs : 0 < s.re) : 1 - c * (p : ℂ) ^ (-s) ≠ 0 := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hnorm : ‖c * (p : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_mul, show (p : ℂ) = ((p : ℝ) : ℂ) from rfl, Complex.norm_cpow_eq_rpow_re_of_pos (lt_trans zero_lt_one hp1), Complex.neg_re]
    exact (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg (by linarith) _)).trans_lt (by rw [one_mul]; exact Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith))
  intro h
  have h1 : c * (p : ℂ) ^ (-s) = 1 := by linear_combination -h
  rw [h1, norm_one] at hnorm; exact lt_irrefl 1 hnorm

/-- **`GRH29.3d` (`RH-GUARD-20c` Cyclotomic Finite Langlands Additivity, Conjugate-Pair Cancellation & `chi5Order4`):** -/
theorem cyclotomic_langlands_product_li_weil_and_pair_cancellation (m : ℕ) [NeZero m] :
    AnalyticOnNhd ℂ (cyclotomicUnitDiskProd m) (Metric.ball 0 1) ∧ cyclotomicUnitDiskProd m 0 ≠ 0 ∧
    (∀ n : ℕ, liLogDerivCoeff (cyclotomicUnitDiskProd m) n = ∑ χ : DirichletCharacter ℂ m, liLogDerivCoeff (primitiveCharUnitDiskFactor χ) n) ∧
    (∀ n : ℕ, (liLogDerivCoeff (cyclotomicUnitDiskProd m) n).im = 0 ∧
      liLogDerivCoeff (cyclotomicUnitDiskProd m) n = ((∑ χ : DirichletCharacter ℂ m, (liLogDerivCoeff (primitiveCharUnitDiskFactor χ) n).re : ℝ) : ℂ)) ∧
    ((∀ u : ℂ, ‖u‖ < 1 → cyclotomicUnitDiskProd m u ≠ 0) ↔
      RiemannHypothesisTarget ∧ ∀ χ : DirichletCharacter ℂ m, ∀ s : ℂ, DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2) ∧
    ((limsup (fun n : ℕ => ((‖liLogDerivCoeff (cyclotomicUnitDiskProd m) n‖₊ ^ (1 / (n : ℝ)) : ℝ≥0) : ℝ≥0∞)) atTop ≤ 1) ↔
      RiemannHypothesisTarget ∧ ∀ χ : DirichletCharacter ℂ m, ∀ s : ℂ, DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2) ∧
    (∀ {κ : Type*} (S : Finset κ) {α : ℝ}, 0 < α → ∀ (t₀ : ℝ) (x : κ → ℝ) (c : κ → ℂ), let g := shiftedGaussianConv S α t₀ x c
      primePowerWeilSum (fun k => ∑ χ : DirichletCharacter ℂ m, χ.primitiveCharacter (k : ZMod χ.conductor)) g =
        ∑ χ : DirichletCharacter ℂ m, primePowerWeilSum (fun k => χ.primitiveCharacter (k : ZMod χ.conductor)) g) ∧
    (chi5Order4⁻¹ ≠ chi5Order4 ∧
      (∀ n : ℕ, liLogDerivCoeff (fun u => generalCharUnitDiskH 5 chi5Order4 u * generalCharUnitDiskH 5 chi5Order4⁻¹ u) n =
        ((2 * (liLogDerivCoeff (generalCharUnitDiskH 5 chi5Order4) n).re : ℝ) : ℂ)) ∧
      (∀ n : ℕ, (liLogDerivCoeff (fun u => generalCharUnitDiskH 5 chi5Order4 u * generalCharUnitDiskH 5 chi5Order4⁻¹ u) n).im = 0) ∧
      (∀ u : ℂ, ‖u‖ = 1 → ∀ n : ℕ, (1 - u ^ n) + (1 - (starRingEnd ℂ u) ^ n) = ((conjPairLiTerm u n : ℝ) : ℂ) ∧
        0 ≤ conjPairLiTerm u n ∧ conjPairLiTerm u n ≤ 4)) := by
  have hfam := universal_finite_langlands_product_li_additivity (Finset.univ : Finset (DirichletCharacter ℂ m))
    primitiveCharUnitDiskFactor (fun χ _ => (primitiveCharUnitDiskFactor_analytic_and_conj χ).1) (fun χ _ => (primitiveCharUnitDiskFactor_analytic_and_conj χ).2.1)
  have hcan : AnalyticOnNhd ℂ (cyclotomicUnitDiskProd m) (Metric.ball 0 1) := hfam.1; have hc0 : cyclotomicUnitDiskProd m 0 ≠ 0 := hfam.2.1
  have hcli : ∀ n : ℕ, liLogDerivCoeff (cyclotomicUnitDiskProd m) n = ∑ χ : DirichletCharacter ℂ m, liLogDerivCoeff (primitiveCharUnitDiskFactor χ) n := hfam.2.2.2.1
  have hreal : ∀ n : ℕ, (liLogDerivCoeff (cyclotomicUnitDiskProd m) n).im = 0 ∧
      liLogDerivCoeff (cyclotomicUnitDiskProd m) n = ((∑ χ : DirichletCharacter ℂ m, (liLogDerivCoeff (primitiveCharUnitDiskFactor χ) n).re : ℝ) : ℂ) := fun n => by
    have his : ∑ χ : DirichletCharacter ℂ m, liLogDerivCoeff (primitiveCharUnitDiskFactor χ⁻¹) n = ∑ χ : DirichletCharacter ℂ m, liLogDerivCoeff (primitiveCharUnitDiskFactor χ) n := by
      simpa using Equiv.sum_comp (Equiv.inv (DirichletCharacter ℂ m)) (fun χ => liLogDerivCoeff (primitiveCharUnitDiskFactor χ) n)
    have hcs : ∑ χ : DirichletCharacter ℂ m, liLogDerivCoeff (primitiveCharUnitDiskFactor χ⁻¹) n = ∑ χ : DirichletCharacter ℂ m, starRingEnd ℂ (liLogDerivCoeff (primitiveCharUnitDiskFactor χ) n) :=
      Finset.sum_congr rfl fun χ _ => (primitiveCharUnitDiskFactor_analytic_and_conj χ).2.2 n
    have h2 : (2 : ℂ) * liLogDerivCoeff (cyclotomicUnitDiskProd m) n = ((2 * ∑ χ : DirichletCharacter ℂ m, (liLogDerivCoeff (primitiveCharUnitDiskFactor χ) n).re : ℝ) : ℂ) := by
      calc (2 : ℂ) * liLogDerivCoeff (cyclotomicUnitDiskProd m) n = (∑ χ, liLogDerivCoeff (primitiveCharUnitDiskFactor χ) n) + (∑ χ, liLogDerivCoeff (primitiveCharUnitDiskFactor χ⁻¹) n) := by rw [hcli n, his]; ring
        _ = ∑ χ, (liLogDerivCoeff (primitiveCharUnitDiskFactor χ) n + starRingEnd ℂ (liLogDerivCoeff (primitiveCharUnitDiskFactor χ) n)) := by rw [hcs, ← Finset.sum_add_distrib]
        _ = ∑ χ, ((2 * (liLogDerivCoeff (primitiveCharUnitDiskFactor χ) n).re : ℝ) : ℂ) := Finset.sum_congr rfl fun χ _ => Complex.add_conj _
        _ = ((2 * ∑ χ, (liLogDerivCoeff (primitiveCharUnitDiskFactor χ) n).re : ℝ) : ℂ) := by rw [← Complex.ofReal_sum, ← Finset.mul_sum, Complex.ofReal_mul]
    have heq : liLogDerivCoeff (cyclotomicUnitDiskProd m) n = ((∑ χ : DirichletCharacter ℂ m, (liLogDerivCoeff (primitiveCharUnitDiskFactor χ) n).re : ℝ) : ℂ) := by
      apply mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0); rw [h2]; push_cast; ring
    exact ⟨by rw [heq, Complex.ofReal_im], heq⟩
  have hdisk : (∀ u : ℂ, ‖u‖ < 1 → cyclotomicUnitDiskProd m u ≠ 0) ↔
      RiemannHypothesisTarget ∧ ∀ χ : DirichletCharacter ℂ m, ∀ s : ℂ, DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2 := by
    rw [show (∀ u : ℂ, ‖u‖ < 1 → cyclotomicUnitDiskProd m u ≠ 0) ↔ ∀ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ m)), ∀ u : ℂ, ‖u‖ < 1 → primitiveCharUnitDiskFactor χ u ≠ 0 from hfam.2.2.1]
    refine ⟨fun hall => ?_, fun ⟨hRH, hGRH⟩ χ _ u hu => ?_⟩
    · have hxi : ∀ u : ℂ, ‖u‖ < 1 → xiUnitDiskH u ≠ 0 := fun u hu => by simpa [primitiveCharUnitDiskFactor, DirichletCharacter.conductor_one] using hall 1 (Finset.mem_univ _) u hu
      refine ⟨riemannHypothesisTarget_iff_unitDisk_nonzero.mpr hxi, fun χ s hz h0 h1 => ?_⟩
      have hs1 : s ≠ 1 := fun h => by rw [h, Complex.one_re] at h1; exact lt_irrefl 1 h1
      by_cases hc1 : χ.conductor = 1
      · rw [DirichletCharacter.eq_one_iff_conductor_eq_one.mpr hc1] at hz; change DirichletCharacter.LFunctionTrivChar m s = 0 at hz
        rw [@DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta m _ s hs1] at hz
        have htriv : (∏ p ∈ m.primeFactors, (1 - (p : ℂ) ^ (-s))) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => by
          simpa only [one_mul] using eulerFactor_ne_zero_of_re_posR (Nat.prime_of_mem_primeFactors hp) (c := 1) (by simp) h0
        exact (riemannHypothesisTarget_iff_unitDisk_nonzero.mpr hxi) s ((mul_eq_zero.mp hz).resolve_left htriv) h0 h1
      · have h2 : 2 ≤ χ.conductor := by have := Nat.pos_of_ne_zero χ.conductor_ne_zero; lia
        have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
        have hpnz : ∀ u : ℂ, ‖u‖ < 1 → generalCharUnitDiskH χ.conductor χ.primitiveCharacter u ≠ 0 := fun u hu => by simpa [primitiveCharUnitDiskFactor, hc1] using hall χ (Finset.mem_univ _) u hu
        have hchg := DirichletCharacter.LFunction_changeLevel χ.conductor_dvd_level χ.primitiveCharacter (Or.inr hs1); rw [χ.changeLevel_primitiveCharacter] at hchg; rw [hchg] at hz
        have hp0 := (mul_eq_zero.mp hz).resolve_right (Finset.prod_ne_zero_iff.mpr fun p hp => eulerFactor_ne_zero_of_re_posR (Nat.prime_of_mem_primeFactors hp) (χ.primitiveCharacter.norm_le_one _) h0)
        exact ((generalizedRiemannHypothesisTarget_iff_all_primitive_unitDisk_nonzero.1 χ.conductor h2 χ.primitiveCharacter χ.primitiveCharacter_isPrimitive).mpr hpnz) s hp0 h0 h1
    · unfold primitiveCharUnitDiskFactor; split_ifs with hc1
      · exact riemannHypothesisTarget_iff_unitDisk_nonzero.mp hRH u hu
      · have h2 : 2 ≤ χ.conductor := by have := Nat.pos_of_ne_zero χ.conductor_ne_zero; lia
        have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
        refine (generalizedRiemannHypothesisTarget_iff_all_primitive_unitDisk_nonzero.1 χ.conductor h2 χ.primitiveCharacter χ.primitiveCharacter_isPrimitive).mp (fun s hz0 h0 h1 => ?_) u hu
        have hs1 : s ≠ 1 := fun h => by rw [h, Complex.one_re] at h1; exact lt_irrefl 1 h1
        have hchg := DirichletCharacter.LFunction_changeLevel χ.conductor_dvd_level χ.primitiveCharacter (Or.inr hs1); rw [χ.changeLevel_primitiveCharacter, hz0, zero_mul] at hchg; exact hGRH χ s hchg h0 h1
  have hlim : (limsup (fun n : ℕ => ((‖liLogDerivCoeff (cyclotomicUnitDiskProd m) n‖₊ ^ (1 / (n : ℝ)) : ℝ≥0) : ℝ≥0∞)) atTop ≤ 1) ↔
      RiemannHypothesisTarget ∧ ∀ χ : DirichletCharacter ℂ m, ∀ s : ℂ, DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2 := by
    rw [← unitDisk_nonzero_iff_li_limsup_le_one hcan hc0]; exact hdisk
  have hc5a := generalCharAbsorber_differentiable_and_unitDisk_analytic (by norm_num : 2 ≤ 5) chi5Order4_isPrimitive_and_nonreal.1
  have hc5ia := generalCharAbsorber_differentiable_and_unitDisk_analytic (by norm_num : 2 ≤ 5) chi5Order4_isPrimitive_and_nonreal.1.inv
  have hc5re : ∀ n : ℕ, liLogDerivCoeff (fun u => generalCharUnitDiskH 5 chi5Order4 u * generalCharUnitDiskH 5 chi5Order4⁻¹ u) n =
      ((2 * (liLogDerivCoeff (generalCharUnitDiskH 5 chi5Order4) n).re : ℝ) : ℂ) := fun n => by
    rw [(langlands_product_li_additivity_and_disk_iff.1 hc5a.2.1 hc5ia.2.1 hc5a.2.2 hc5ia.2.2).2.2.2 n, generalCharUnitDiskH_li_conj (by norm_num : 2 ≤ 5) chi5Order4_isPrimitive_and_nonreal.1 n, Complex.add_conj]
  refine ⟨hcan, hc0, hcli, hreal, hdisk, hlim, ?_, chi5Order4_isPrimitive_and_nonreal.2.1, hc5re, fun n => by rw [hc5re n, Complex.ofReal_im], ?_⟩
  · intro κ S α hα t₀ x c; exact (universal_finite_weil_sum_additivity (Finset.univ : Finset (DirichletCharacter ℂ m)) S hα t₀ x c
      (fun χ k => χ.primitiveCharacter (k : ZMod χ.conductor)) (fun χ _ k => χ.primitiveCharacter.norm_le_one _)).2.1
  · intro u hu1 n; have hle := abs_le.mp ((Complex.abs_re_le_norm (u ^ n)).trans (by rw [norm_pow, hu1, one_pow]))
    refine ⟨(quartetLiTerm_polar_and_guard20a_oscillation u n).2.1, ?_, ?_⟩ <;> · unfold conjPairLiTerm; rw [Complex.sub_re, Complex.one_re]; linarith

end

#print axioms mobiusUnitDiskU_reciprocity_and_hemisphere_split
#print axioms zeta_and_char_offline_zero_forces_exterior_cayley_partner
#print axioms quartetLiTerm_polar_and_guard20a_oscillation
#print axioms pigeonhole_cos_ge_half_witness
#print axioms quartetLiTerm_pigeonhole_divergence_and_limsup
#print axioms quartetCayleyFactor_li_coeff_and_countercase_perturbation
#print axioms universal_finite_langlands_product_li_additivity
#print axioms universal_finite_weil_sum_additivity
#print axioms cyclotomic_primitive_vs_imprimitive_primePow_weight
#print axioms cyclotomic_langlands_product_li_weil_and_pair_cancellation

end ExactFlickerTheorem.RiemannHypothesis.Research.CayleyLiQuartetDivergenceAndCyclotomicLanglands

module

public import RiemannHypothesis.Research.GaussianNineChannelFPSKAndHRegBridge
public import RiemannHypothesis.Research.ZetaZeroFreeStrip
public import RiemannHypothesis.Research.RealThetaKernelAndAntiderivFTC
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.Calculus.SmoothSeries

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.HeckeAllKGaussLatticeAndGrowthPrelims

open Complex MeasureTheory Filter Set Topology Metric
open scoped Classical BigOperators
open ExactFlickerTheorem.Topologies.Domains.SignedIntegerDomains
open ExactFlickerTheorem.Topologies.ComplexExtensionTopology
open ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryModularSignatureAndSpeciesBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.GaussianSpeciesRSCAndHNFBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryCubePhaseFTDMAndExactFlickerBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryLPFGPFOwnershipRulesBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryPrimePulseGeneratorBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.GaussianNineChannelFPSKAndHRegBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.AbelSummationGrowthEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.RealThetaKernelAndAntiderivFTC

@[expose] public section

/-! # All-`k` Gaussian Lattice Prelims, Annulus Cancellation & Analytic Growth (`H1`) -/

/-- Summatory function `S_k(X) = ∑_{1 ≤ n ≤ X} c_{4k}(n) / n^{2k}` over primary `Q₁` ideals. -/
noncomputable def heckePsiSum (k : ℕ) (X : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 (Nat.floor X), heckeHarmonicCoeff k n / (n : ℝ) ^ (2 * k)

/-- Normalized `Q₁` lattice coefficient `a_k(n) = c_{4k}(n) / n^{2k}` (`0` at `n = 0`). -/
noncomputable def heckeCoeff (k n : ℕ) : ℝ := if n = 0 then 0 else heckeHarmonicCoeff k n / (n : ℝ) ^ (2 * k)

/-- Complex lattice sum `∑_{α ∈ Q₁, N(α) = n} ψ_k(α)` (`0` at `n = 0`). -/
noncomputable def heckeCoeffC (k n : ℕ) : ℂ := if n = 0 then 0 else ∑ α ∈ q1NormFinset n, heckePsi k α

lemma g2c_eq (z : GaussInt) : gaussIntToComplex z = (z.re : ℂ) + Complex.I * (z.im : ℂ) := rfl
lemma g2c_norm_sq (z : GaussInt) : ‖gaussIntToComplex z‖ ^ 2 = (gaussNormSq z : ℝ) := by
  rw [← Complex.normSq_eq_norm_sq, g2c_eq]; simp [Complex.normSq_apply, gaussNormSq]
lemma q1_ne_zero {z : GaussInt} (hz : gaussInPrimaryQ1 z) : z ≠ 0 := fun h0 => by
  have := hz.1; rw [h0] at this; simp at this

lemma gaussUnit_cases {u : GaussInt} (hu : gaussNormSq u = 1) :
    u = ⟨1, 0⟩ ∨ u = ⟨-1, 0⟩ ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩ := by
  have hrb : -1 ≤ u.re ∧ u.re ≤ 1 := ⟨by unfold gaussNormSq at hu; nlinarith [mul_self_nonneg u.im], by unfold gaussNormSq at hu; nlinarith [mul_self_nonneg u.im]⟩
  have hib : -1 ≤ u.im ∧ u.im ≤ 1 := ⟨by unfold gaussNormSq at hu; nlinarith [mul_self_nonneg u.re], by unfold gaussNormSq at hu; nlinarith [mul_self_nonneg u.re]⟩
  rcases Int.lt_trichotomy u.re 0 with hrn | hrz | hrp
  · exact Or.inr (Or.inl (GaussInt.ext (by linarith) (by unfold gaussNormSq at hu; nlinarith)))
  · rcases Int.lt_trichotomy u.im 0 with hin | hiz | hip <;>
      [exact Or.inr (Or.inr (Or.inr (GaussInt.ext hrz (by linarith))));
       exact False.elim (by unfold gaussNormSq at hu; rw [hrz, hiz] at hu; norm_num at hu);
       exact Or.inr (Or.inr (Or.inl (GaussInt.ext hrz (by linarith))))]
  · exact Or.inl (GaussInt.ext (by linarith) (by unfold gaussNormSq at hu; nlinarith))

lemma gaussUnit_mul_conj {u : GaussInt} (hu : gaussNormSq u = 1) : u * gaussConj u = 1 := by
  ext <;> [ (change (u * gaussConj u).re = 1; rw [gauss_mul_re]; dsimp only [gaussConj]; unfold gaussNormSq at hu; linarith);
    (change (u * gaussConj u).im = 0; rw [gauss_mul_im]; dsimp only [gaussConj]; ring) ]

lemma gauss_q1_eq_of_dvd_same_normSq {α₁ α₂ : GaussInt} (h1 : gaussInPrimaryQ1 α₁)
    (h2 : gaussInPrimaryQ1 α₂) (hns : gaussNormSq α₁ = gaussNormSq α₂) (hd : α₁ ∣ α₂) : α₁ = α₂ := by
  rcases hd with ⟨u, hu⟩; have hpos := (gaussNormSq_pos_iff α₁).mpr (q1_ne_zero h1)
  have hu_ns : gaussNormSq u = 1 := by have h := congrArg gaussNormSq hu; rw [gaussNormSq_mul, ← hns] at h; nlinarith
  rcases gaussUnit_cases hu_ns with rfl | rfl | rfl | rfl
  · rw [hu]; exact (GaussInt.ext (by simp [gauss_mul_re]) (by simp [gauss_mul_im])).symm
  · exfalso; have := h2.1; rw [hu, gauss_mul_re] at this; simp at this; linarith [h1.1]
  · exfalso; have := h2.1; rw [hu, gauss_mul_re] at this; simp at this; linarith [h1.2]
  · exfalso; have := h2.2; rw [hu, gauss_mul_im] at this; simp at this; linarith [h1.1]

lemma gaussPrimaryPart_normSq {x : GaussInt} (hx : x ≠ 0) : gaussNormSq (gaussPrimaryPart x) = gaussNormSq x := by
  have hdec := gaussPrimaryDecompose hx; have h := congrArg gaussNormSq hdec.2.2; rw [gaussNormSq_mul, hdec.1, one_mul] at h; exact h

lemma gaussPrimaryPart_unit_mul {u z : GaussInt} (hu : gaussNormSq u = 1) (hz : z ≠ 0) :
    gaussPrimaryPart (u * z) = gaussPrimaryPart z := by
  have huz : u * z ≠ 0 := mul_ne_zero ((gaussNormSq_pos_iff u).mp (by linarith)) hz
  have d1 := gaussPrimaryDecompose huz; have d2 := gaussPrimaryDecompose hz
  have hu_mul : u * gaussConj u = 1 := gaussUnit_mul_conj hu
  have hd2_mul : gaussPrimaryUnit z * gaussConj (gaussPrimaryUnit z) = 1 := gaussUnit_mul_conj d2.1
  exact gauss_q1_eq_of_dvd_same_normSq d1.2.1 d2.2.1 (by rw [gaussPrimaryPart_normSq huz, gaussPrimaryPart_normSq hz, gaussNormSq_mul, hu, one_mul])
    ⟨gaussPrimaryUnit (u * z) * gaussConj u * gaussConj (gaussPrimaryUnit z), by
      have hl : gaussPrimaryPart (u * z) * (gaussPrimaryUnit (u * z) * gaussConj u * gaussConj (gaussPrimaryUnit z)) = gaussPrimaryPart z := by
        calc _ = (gaussPrimaryUnit (u * z) * gaussPrimaryPart (u * z)) * gaussConj u * gaussConj (gaussPrimaryUnit z) := by ring
          _ = (u * gaussConj u) * (gaussPrimaryUnit z * gaussPrimaryPart z) * gaussConj (gaussPrimaryUnit z) := by rw [d1.2.2, d2.2.2]; ring
          _ = (gaussPrimaryUnit z * gaussConj (gaussPrimaryUnit z)) * gaussPrimaryPart z := by rw [hu_mul, one_mul]; ring
          _ = gaussPrimaryPart z := by rw [hd2_mul, one_mul]
      exact hl.symm⟩

lemma gaussPrimaryPart_mul_primaryPart {x y : GaussInt} (hx : x ≠ 0) (hy : y ≠ 0) :
    gaussPrimaryPart (gaussPrimaryPart x * y) = gaussPrimaryPart (x * y) := by
  have hdec := gaussPrimaryDecompose hx
  have hns_c : gaussNormSq (gaussConj (gaussPrimaryUnit x)) = 1 := by unfold gaussNormSq gaussConj; simpa [gaussNormSq] using hdec.1
  rw [show gaussPrimaryPart x * y = gaussConj (gaussPrimaryUnit x) * (x * y) by
    calc _ = (gaussPrimaryUnit x * gaussConj (gaussPrimaryUnit x)) * (gaussPrimaryPart x * y) := by rw [gaussUnit_mul_conj hdec.1, one_mul]
      _ = gaussConj (gaussPrimaryUnit x) * ((gaussPrimaryUnit x * gaussPrimaryPart x) * y) := by ring
      _ = _ := by rw [hdec.2.2]]
  exact gaussPrimaryPart_unit_mul hns_c (mul_ne_zero hx hy)

lemma heckePsi_norm {k : ℕ} {α : GaussInt} (hα : α ≠ 0) : ‖heckePsi k α‖ = 1 := by
  have hpos : (0 : ℝ) < (gaussNormSq α : ℝ) := by exact_mod_cast (gaussNormSq_pos_iff α).mpr hα
  unfold heckePsi; rw [norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hpos.le,
    show 4 * k = 2 * (2 * k) by ring, pow_mul, g2c_norm_sq, div_self (pow_ne_zero _ hpos.ne')]

lemma heckePsi_sq (k : ℕ) (α : GaussInt) : (heckePsi k α) ^ 2 = heckePsi (2 * k) α := by
  unfold heckePsi; rw [div_pow, ← pow_mul, ← pow_mul]; congr 2 <;> ring

lemma heckePsi_unit {u : GaussInt} (hu : gaussNormSq u = 1) (k : ℕ) : heckePsi k u = 1 := by
  have h4 : (gaussIntToComplex u) ^ 4 = 1 := by
    rcases gaussUnit_cases hu with rfl | rfl | rfl | rfl <;>
      [simp [g2c_eq]; (rw [g2c_eq]; norm_num); simp [g2c_eq, Complex.I_pow_four];
       (rw [g2c_eq]; norm_num; rw [show (-Complex.I) ^ 4 = Complex.I ^ 4 by ring, Complex.I_pow_four])]
  unfold heckePsi; rw [hu, pow_mul, h4, one_pow]; simp

lemma heckePsi_mul (k : ℕ) {α β : GaussInt} (_ : α ≠ 0) (_ : β ≠ 0) :
    heckePsi k (α * β) = heckePsi k α * heckePsi k β := by
  unfold heckePsi; rw [map_mul, gaussNormSq_mul, mul_pow]; push_cast; rw [mul_pow]; ring

lemma heckePsi_primaryPart (k : ℕ) {α : GaussInt} (hα : α ≠ 0) :
    heckePsi k (gaussPrimaryPart α) = heckePsi k α := by
  have hdec := gaussPrimaryDecompose hα; have h1 := congrArg (heckePsi k) hdec.2.2
  rw [heckePsi_mul k ((gaussNormSq_pos_iff _).mp (by linarith [hdec.1])) (q1_ne_zero hdec.2.1), heckePsi_unit hdec.1, one_mul] at h1
  exact h1

lemma heckePsi_pow (k : ℕ) {α : GaussInt} (hα : α ≠ 0) (a : ℕ) : heckePsi k (α ^ a) = heckePsi k α ^ a := by
  induction a with
  | zero => rw [pow_zero, pow_zero]; exact heckePsi_unit (by unfold gaussNormSq; rfl) k
  | succ m ih => rw [pow_succ, heckePsi_mul k (pow_ne_zero m hα) hα, ih, pow_succ]

private noncomputable def fHecke (k : ℕ) (z : ℂ) : ℂ := (z / (‖z‖ : ℂ)) ^ (4 * k)
private noncomputable def unitSq (p : ℕ × ℕ) : Set ℂ :=
  Complex.measurableEquivRealProd ⁻¹' (Set.Ico (p.1 : ℝ) ((p.1 : ℝ) + 1) ×ˢ Set.Ico (p.2 : ℝ) ((p.2 : ℝ) + 1))

private lemma norm_fHecke_le_one (k : ℕ) (z : ℂ) : ‖fHecke k z‖ ≤ 1 := by
  unfold fHecke; rw [norm_pow]; refine pow_le_one₀ (norm_nonneg _) ?_
  by_cases hz : z = 0 <;> [simp [hz]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z), div_self (norm_ne_zero_iff.mpr hz)]]

private lemma norm_pow_sub_pow_le {u v : ℂ} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) : ∀ m : ℕ, ‖v ^ m - u ^ m‖ ≤ (m : ℝ) * ‖v - u‖
  | 0 => by simp
  | m + 1 => by
      rw [show v ^ (m + 1) - u ^ (m + 1) = (v - u) * v ^ m + u * (v ^ m - u ^ m) by ring]
      exact (norm_add_le _ _).trans (by
        rw [norm_mul, norm_mul, norm_pow]
        exact (add_le_add (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hv) (norm_nonneg _))
          (mul_le_mul hu (norm_pow_sub_pow_le hu hv m) (norm_nonneg _) (by positivity))).trans_eq (by push_cast; ring))

private lemma fHecke_integrableOn {k : ℕ} {S : Set ℂ} (hS : volume S < ⊤) : IntegrableOn (fHecke k) S :=
  (integrableOn_const (C := (1 : ℝ)) hS.ne).mono'
    ((measurable_id.div (Complex.continuous_ofReal.comp continuous_norm).measurable).pow_const _).aestronglyMeasurable
    (ae_of_all _ (norm_fHecke_le_one k))

private lemma fHecke_re_integrableOn {k : ℕ} {S : Set ℂ} (hS : volume S < ⊤) :
    IntegrableOn (fun z => (fHecke k z).re) S :=
  (fHecke_integrableOn hS).re

private lemma unitSq_props (p : ℕ × ℕ) : MeasurableSet (unitSq p) ∧ volume (unitSq p) = 1 ∧ volume.real (unitSq p) = 1 := by
  have hm := measurableSet_Ico.prod measurableSet_Ico (s := Set.Ico (p.1 : ℝ) ((p.1 : ℝ) + 1)) (t := Set.Ico (p.2 : ℝ) ((p.2 : ℝ) + 1))
  have hv : volume (unitSq p) = 1 := by
    unfold unitSq; rw [Complex.volume_preserving_equiv_real_prod.measure_preimage hm.nullMeasurableSet, Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico]; simp
  exact ⟨hm.preimage Complex.measurableEquivRealProd.measurable, hv, by simp [Measure.real_def, hv]⟩

private lemma mem_unitSq_iff {p : ℕ × ℕ} {z : ℂ} :
    z ∈ unitSq p ↔ ((p.1 : ℝ) ≤ z.re ∧ z.re < (p.1 : ℝ) + 1) ∧ ((p.2 : ℝ) ≤ z.im ∧ z.im < (p.2 : ℝ) + 1) := by
  simp [unitSq]

private lemma heckePsiSum_integral_Q1_ball_zero {k : ℕ} (hk : 1 ≤ k) {R : ℝ} (hR : 1 ≤ R) :
    ∫ z in Metric.closedBall (0 : ℂ) R ∩ {z : ℂ | 0 < z.re ∧ 0 ≤ z.im}, (fHecke k z).re = 0 := by
  let B : Set ℂ := Metric.closedBall (0 : ℂ) R; let A : Set ℂ := B \ {0}
  let Q1s : Set ℂ := {z : ℂ | 0 < z.re} ∩ {z : ℂ | 0 ≤ z.im}
  let Q2s : Set ℂ := {z : ℂ | z.re ≤ 0} ∩ {z : ℂ | 0 < z.im}
  let Q3s : Set ℂ := {z : ℂ | z.re < 0} ∩ {z : ℂ | z.im ≤ 0}
  let Q4s : Set ℂ := {z : ℂ | 0 ≤ z.re} ∩ {z : ℂ | z.im < 0}
  have hmB : MeasurableSet B := measurableSet_closedBall; have hmA : MeasurableSet A := hmB.diff (measurableSet_singleton 0)
  have hB_lt : volume B < ⊤ := (isCompact_closedBall (0 : ℂ) R).measure_lt_top
  have hmQ2 : MeasurableSet (A ∩ Q2s) := hmA.inter ((measurableSet_le Complex.continuous_re.measurable measurable_const).inter (measurableSet_lt measurable_const Complex.continuous_im.measurable))
  have hmQ3 : MeasurableSet (A ∩ Q3s) := hmA.inter ((measurableSet_lt Complex.continuous_re.measurable measurable_const).inter (measurableSet_le Complex.continuous_im.measurable measurable_const))
  have hmQ4 : MeasurableSet (A ∩ Q4s) := hmA.inter ((measurableSet_le measurable_const Complex.continuous_re.measurable).inter (measurableSet_lt Complex.continuous_im.measurable measurable_const))
  have hζ_pow : ((Circle.exp (Real.pi / (4 * k : ℝ)) : Circle) : ℂ) ^ (4 * k) = -1 := by
    have hk_ne : (4 : ℂ) * (k : ℂ) ≠ 0 := mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (by linarith))
    rw [Circle.coe_exp, ← Complex.exp_natCast_mul, show ((4 * k : ℕ) : ℂ) * ((↑(Real.pi / (4 * k : ℝ)) : ℂ) * Complex.I) = Real.pi * Complex.I by push_cast; rw [← mul_assoc, mul_div_cancel₀ _ hk_ne], Complex.exp_pi_mul_I]
  have hA_zero : ∫ z in A, fHecke k z = 0 := by
    let rotZ := rotation (Circle.exp (Real.pi / (4 * k : ℝ))); have hcomp := rotZ.measurePreserving.setIntegral_preimage_emb rotZ.toHomeomorph.measurableEmbedding (fHecke k) B
    rw [show rotZ ⁻¹' B = B by ext z; simp only [Set.mem_preimage, B, Metric.mem_closedBall, dist_zero_right, rotZ.norm_map]] at hcomp
    have hneg : ∫ z in B, fHecke k (rotZ z) = -∫ z in B, fHecke k z := by
      rw [← integral_neg]; refine setIntegral_congr_fun hmB fun z _ => ?_
      change fHecke k ((Circle.exp (Real.pi / (4 * k : ℝ)) : ℂ) * z) = -fHecke k z
      unfold fHecke; rw [norm_mul, Circle.norm_coe, one_mul, mul_div_assoc, mul_pow, hζ_pow, neg_one_mul]
    have hB_zero : ∫ z in B, fHecke k z = 0 := by linear_combination (hcomp.symm.trans hneg) / 2
    rw [show A = B \ {0} from rfl, setIntegral_sdiff (measurableSet_singleton 0) (fHecke_integrableOn hB_lt) (Set.singleton_subset_iff.mpr (Metric.mem_closedBall_self (by linarith))),
      show ∫ z in ({0} : Set ℂ), fHecke k z = 0 by simp [Measure.restrict_eq_zero.mpr (measure_singleton (0 : ℂ))], sub_zero, hB_zero]
  let rotI := rotation (⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩ : Circle)
  have hrotI : ∀ z : ℂ, rotI z = Complex.I * z := fun z => _root_.rotation_apply _ z
  have hQ_eq : ∀ S : Set ℂ, (∫ z in A ∩ rotI ⁻¹' S, fHecke k z) = ∫ z in A ∩ S, fHecke k z := fun S => by
    have hc := rotI.measurePreserving.setIntegral_preimage_emb rotI.toHomeomorph.measurableEmbedding (fHecke k) (A ∩ S)
    rw [show rotI ⁻¹' (A ∩ S) = A ∩ rotI ⁻¹' S by ext z; simp only [Set.mem_preimage, Set.mem_inter_iff, A, Set.mem_sdiff, Set.mem_singleton_iff, B, Metric.mem_closedBall, dist_zero_right, hrotI, norm_mul, Complex.norm_I, one_mul, mul_eq_zero, Complex.I_ne_zero, false_or]] at hc
    simpa only [show ∀ z, fHecke k (rotI z) = fHecke k z from fun z => by rw [hrotI]; unfold fHecke; rw [norm_mul, Complex.norm_I, one_mul, mul_div_assoc, mul_pow, pow_mul, Complex.I_pow_four, one_pow, one_mul]] using hc
  have h12 : rotI ⁻¹' Q2s = Q1s := by ext z; simp only [Set.mem_preimage, Q1s, Q2s, Set.mem_inter_iff, Set.mem_ofPred_eq, hrotI, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, zero_add]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have h23 : rotI ⁻¹' Q3s = Q2s := by ext z; simp only [Set.mem_preimage, Q2s, Q3s, Set.mem_inter_iff, Set.mem_ofPred_eq, hrotI, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, zero_add]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have h34 : rotI ⁻¹' Q4s = Q3s := by ext z; simp only [Set.mem_preimage, Q3s, Q4s, Set.mem_inter_iff, Set.mem_ofPred_eq, hrotI, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, zero_add]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have huni : A = ((A ∩ Q1s) ∪ (A ∩ Q2s)) ∪ ((A ∩ Q3s) ∪ (A ∩ Q4s)) := by
    ext z; refine ⟨fun ⟨hzB, hz0⟩ => ?_, fun hz => by rcases hz with (h | h) | (h | h) <;> exact h.1⟩
    by_cases hre : 0 < z.re
    · by_cases him : 0 ≤ z.im
      · exact Or.inl (Or.inl ⟨⟨hzB, hz0⟩, hre, him⟩)
      · exact Or.inr (Or.inr ⟨⟨hzB, hz0⟩, hre.le, not_le.mp him⟩)
    · by_cases him : 0 < z.im
      · exact Or.inl (Or.inr ⟨⟨hzB, hz0⟩, not_lt.mp hre, him⟩)
      · by_cases h0 : z.re = 0
        · rcases lt_or_eq_of_le (not_lt.mp him) with him_lt | him_eq
          · exact Or.inr (Or.inr ⟨⟨hzB, hz0⟩, le_of_eq h0.symm, him_lt⟩)
          · exact False.elim (hz0 (Complex.ext h0 him_eq))
        · exact Or.inr (Or.inl ⟨⟨hzB, hz0⟩, lt_of_le_of_ne (not_lt.mp hre) h0, not_lt.mp him⟩)
  have hi_eq : ∫ z in A, fHecke k z = 4 * ∫ z in A ∩ Q1s, fHecke k z := by
    have hdisj12 : Disjoint ((A ∩ Q1s) ∪ (A ∩ Q2s)) ((A ∩ Q3s) ∪ (A ∩ Q4s)) :=
      Set.disjoint_left.mpr fun z (h1 : z ∈ (A ∩ Q1s) ∪ (A ∩ Q2s)) (h2 : z ∈ (A ∩ Q3s) ∪ (A ∩ Q4s)) => by
        simp only [Set.mem_union, Set.mem_inter_iff, Q1s, Q2s, Q3s, Q4s, Set.mem_ofPred_eq] at h1 h2
        rcases h1 with ⟨_, h1re, h1im⟩ | ⟨_, h1re, h1im⟩ <;>
          rcases h2 with ⟨_, h2re, h2im⟩ | ⟨_, h2re, h2im⟩ <;> linarith
    have hU12 := setIntegral_union hdisj12 (hmQ3.union hmQ4)
      (fHecke_integrableOn (k := k) ((measure_mono (Set.union_subset (inter_subset_left.trans Set.sdiff_subset) (inter_subset_left.trans Set.sdiff_subset))).trans_lt hB_lt))
      (fHecke_integrableOn (k := k) ((measure_mono (Set.union_subset (inter_subset_left.trans Set.sdiff_subset) (inter_subset_left.trans Set.sdiff_subset))).trans_lt hB_lt))
    have hdisj1 : Disjoint (A ∩ Q1s) (A ∩ Q2s) := Set.disjoint_left.mpr fun z h1 h2 => by
      simp only [Set.mem_inter_iff, Q1s, Q2s, Set.mem_ofPred_eq] at h1 h2; linarith [h1.2.1, h2.2.1]
    have hU1 := setIntegral_union hdisj1 hmQ2
      (fHecke_integrableOn (k := k) ((measure_mono (inter_subset_left.trans Set.sdiff_subset)).trans_lt hB_lt))
      (fHecke_integrableOn (k := k) ((measure_mono (inter_subset_left.trans Set.sdiff_subset)).trans_lt hB_lt))
    have hdisj3 : Disjoint (A ∩ Q3s) (A ∩ Q4s) := Set.disjoint_left.mpr fun z h1 h2 => by
      simp only [Set.mem_inter_iff, Q3s, Q4s, Set.mem_ofPred_eq] at h1 h2; linarith [h1.2.1, h2.2.1]
    have hU3 := setIntegral_union hdisj3 hmQ4
      (fHecke_integrableOn (k := k) ((measure_mono (inter_subset_left.trans Set.sdiff_subset)).trans_lt hB_lt))
      (fHecke_integrableOn (k := k) ((measure_mono (inter_subset_left.trans Set.sdiff_subset)).trans_lt hB_lt))
    calc ∫ z in A, fHecke k z = ∫ z in ((A ∩ Q1s) ∪ (A ∩ Q2s)) ∪ ((A ∩ Q3s) ∪ (A ∩ Q4s)), fHecke k z := by rw [← huni]
      _ = ((∫ z in A ∩ Q1s, fHecke k z) + ∫ z in A ∩ Q2s, fHecke k z) + ((∫ z in A ∩ Q3s, fHecke k z) + ∫ z in A ∩ Q4s, fHecke k z) := by rw [hU12, hU1, hU3]
      _ = 4 * ∫ z in A ∩ Q1s, fHecke k z := by
        have h21 : ∫ z in A ∩ Q2s, fHecke k z = ∫ z in A ∩ Q1s, fHecke k z := by rw [← hQ_eq Q2s, h12]
        have h32 : ∫ z in A ∩ Q3s, fHecke k z = ∫ z in A ∩ Q2s, fHecke k z := by rw [← hQ_eq Q3s, h23]
        have h43 : ∫ z in A ∩ Q4s, fHecke k z = ∫ z in A ∩ Q3s, fHecke k z := by rw [← hQ_eq Q4s, h34]
        rw [h43, h32, h21]; ring
  rw [show A ∩ Q1s = B ∩ Q1s from by ext z; exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun h0 => by have := h.2.1; rw [h0] at this; simp at this⟩, h.2⟩⟩] at hi_eq
  have hBQ_eq : B ∩ Q1s = Metric.closedBall (0 : ℂ) R ∩ {z : ℂ | 0 < z.re ∧ 0 ≤ z.im} := Set.ext fun _ => Iff.rfl
  rw [hBQ_eq] at hi_eq
  have hzero_c : ∫ z in Metric.closedBall (0 : ℂ) R ∩ {z : ℂ | 0 < z.re ∧ 0 ≤ z.im}, fHecke k z = 0 := (mul_eq_zero.mp (hi_eq.symm.trans hA_zero)).resolve_left (by norm_num)
  exact (integral_re (fHecke_integrableOn ((measure_mono inter_subset_left).trans_lt hB_lt))).trans (by rw [hzero_c]; rfl)

/-- **Elementary `O(k √X)` Annulus Cancellation:** `|heckePsiSum k X| ≤ 96 * k * √X` for all `k ≥ 1, X ≥ 1`. -/
theorem heckePsiSum_abs_le (k : ℕ) (hk : 1 ≤ k) {X : ℝ} (hX : 1 ≤ X) : |heckePsiSum k X| ≤ 96 * (k : ℝ) * Real.sqrt X := by
  set R : ℝ := Real.sqrt X; have hR1 : 1 ≤ R := Real.one_le_sqrt.mpr hX; have hR2 : R ^ 2 = X := Real.sq_sqrt (by linarith)
  let L : Finset (ℕ × ℕ) := (Finset.Icc 1 ⌊R⌋₊ ×ˢ Finset.Icc 0 ⌊R⌋₊).filter (fun p => p.1 ^ 2 + p.2 ^ 2 ≤ ⌊X⌋₊)
  let zp : ℕ × ℕ → ℂ := fun p => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I
  have hsum_L : heckePsiSum k X = ∑ p ∈ L, (fHecke k (zp p)).re := by
    unfold heckePsiSum heckeHarmonicCoeff
    have hterm : ∀ n ∈ Finset.Icc 1 ⌊X⌋₊, (∑ α ∈ q1NormFinset n, ((gaussIntToComplex α) ^ (4 * k)).re) / (n : ℝ) ^ (2 * k) = ∑ α ∈ q1NormFinset n, (fHecke k (gaussIntToComplex α)).re := fun n _ => by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun α hα => ?_
      have hnr : ‖gaussIntToComplex α‖ ^ 2 = (n : ℝ) := by rw [g2c_norm_sq]; exact_mod_cast ((mem_q1NormFinset_iff n α).mp hα).2
      unfold fHecke
      rw [div_pow, show (‖gaussIntToComplex α‖ : ℂ) ^ (4 * k) = (((n : ℝ) ^ (2 * k) : ℝ) : ℂ) by
          rw [show 4 * k = 2 * (2 * k) by ring, pow_mul, ← Complex.ofReal_pow, hnr, Complex.ofReal_pow],
        show ((gaussIntToComplex α) ^ (4 * k) / (((n : ℝ) ^ (2 * k) : ℝ) : ℂ)).re =
            ((((n : ℝ) ^ (2 * k))⁻¹ : ℝ) * (gaussIntToComplex α) ^ (4 * k)).re by
          rw [div_eq_inv_mul, ← Complex.ofReal_inv],
        Complex.re_ofReal_mul, inv_mul_eq_div]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sigma' (s := Finset.Icc 1 ⌊X⌋₊) (t := q1NormFinset) (f := fun _ α => (fHecke k (gaussIntToComplex α)).re)]
    refine Finset.sum_bij (fun (q : Σ _ : ℕ, GaussInt) _ => (q.2.re.toNat, q.2.im.toNat)) ?_ ?_ ?_ ?_
    · rintro ⟨n, α⟩ hq; obtain ⟨hn, hα⟩ := Finset.mem_sigma.mp hq; obtain ⟨⟨hre, him⟩, hns⟩ := (mem_q1NormFinset_iff n α).mp hα
      have ha1 : 1 ≤ α.re.toNat := by rw [← Int.ofNat_le, Int.toNat_of_nonneg hre.le]; exact Int.add_one_le_of_lt hre
      have hsum_eq : α.re.toNat ^ 2 + α.im.toNat ^ 2 = n := by zify; rw [Int.toNat_of_nonneg hre.le, Int.toNat_of_nonneg him]; simpa [sq, gaussNormSq] using hns
      have hnX : (n : ℝ) ≤ X := (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans (Nat.floor_le (by linarith))
      have hsqR : (α.re.toNat : ℝ) ^ 2 + (α.im.toNat : ℝ) ^ 2 = (n : ℝ) := by exact_mod_cast hsum_eq
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, Nat.le_floor <| by rw [← sq_le_sq₀ (Nat.cast_nonneg _) (by linarith), hR2]; nlinarith [sq_nonneg (α.im.toNat : ℝ)]⟩,
        Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.le_floor <| by rw [← sq_le_sq₀ (Nat.cast_nonneg _) (by linarith), hR2]; nlinarith [sq_nonneg (α.re.toNat : ℝ)]⟩⟩, hsum_eq ▸ (Finset.mem_Icc.mp hn).2⟩
    · rintro ⟨n₁, α₁⟩ h1 ⟨n₂, α₂⟩ h2 heq; obtain ⟨_, hα₁⟩ := Finset.mem_sigma.mp h1; obtain ⟨_, hα₂⟩ := Finset.mem_sigma.mp h2; obtain ⟨⟨hr₁, hi₁⟩, hns₁⟩ := (mem_q1NormFinset_iff n₁ α₁).mp hα₁; obtain ⟨⟨hr₂, hi₂⟩, hns₂⟩ := (mem_q1NormFinset_iff n₂ α₂).mp hα₂
      dsimp only at heq
      have hα_eq : α₁ = α₂ := GaussInt.ext (by rw [← Int.toNat_of_nonneg hr₁.le, ← Int.toNat_of_nonneg hr₂.le, (Prod.mk.inj heq).1]) (by rw [← Int.toNat_of_nonneg hi₁, ← Int.toNat_of_nonneg hi₂, (Prod.mk.inj heq).2])
      subst hα_eq; obtain rfl : n₁ = n₂ := Int.ofNat.inj (hns₁.symm.trans hns₂); rfl
    · rintro ⟨a, b⟩ hp; obtain ⟨hab, hle⟩ := Finset.mem_filter.mp hp; exact ⟨⟨a ^ 2 + b ^ 2, ⟨(a : ℤ), (b : ℤ)⟩⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith [(Finset.mem_Icc.mp (Finset.mem_product.mp hab).1).1], hle⟩, (mem_q1NormFinset_iff _ _).mpr ⟨⟨Int.natCast_pos.mpr (Finset.mem_Icc.mp (Finset.mem_product.mp hab).1).1, Int.natCast_nonneg b⟩, by unfold gaussNormSq; push_cast; ring⟩⟩, by simp⟩
    · rintro ⟨n, α⟩ hq; obtain ⟨⟨hre, him⟩, _⟩ := (mem_q1NormFinset_iff n α).mp (Finset.mem_sigma.mp hq).2; congr 1; rw [g2c_eq]; dsimp only [zp]
      rw [show (α.re : ℂ) = ((α.re.toNat : ℕ) : ℂ) by rw [← Int.cast_natCast, Int.toNat_of_nonneg hre.le], show (α.im : ℂ) = ((α.im.toNat : ℕ) : ℂ) by rw [← Int.cast_natCast, Int.toNat_of_nonneg him]]; ring
  let U : Set ℂ := ⋃ p ∈ L, unitSq p; let B : Set ℂ := Metric.closedBall (0 : ℂ) R; let Q1s : Set ℂ := {z : ℂ | 0 < z.re ∧ 0 ≤ z.im}
  have hdisj : Set.Pairwise (↑L) (fun p₁ p₂ => Disjoint (unitSq p₁) (unitSq p₂)) := fun p₁ _ p₂ _ hne => Set.disjoint_left.mpr fun z hz₁ hz₂ => hne <| by
    obtain ⟨⟨hx1, hx1'⟩, ⟨hy1, hy1'⟩⟩ := mem_unitSq_iff.mp hz₁
    obtain ⟨⟨hx2, hx2'⟩, ⟨hy2, hy2'⟩⟩ := mem_unitSq_iff.mp hz₂
    have h1x : Nat.floor z.re = p₁.1 := (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg _) hx1)).mpr ⟨hx1, hx1'⟩
    have h2x : Nat.floor z.re = p₂.1 := (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg _) hx2)).mpr ⟨hx2, hx2'⟩
    have h1y : Nat.floor z.im = p₁.2 := (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg _) hy1)).mpr ⟨hy1, hy1'⟩
    have h2y : Nat.floor z.im = p₂.2 := (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg _) hy2)).mpr ⟨hy2, hy2'⟩
    exact Prod.ext (h1x.symm.trans h2x) (h1y.symm.trans h2y)
  have hzp_dist : ∀ {p : ℕ × ℕ} {z : ℂ}, z ∈ unitSq p → ‖z - zp p‖ ≤ 2 := fun {p z} hz => by
    obtain ⟨⟨hx1, hx1'⟩, ⟨hy1, hy1'⟩⟩ := mem_unitSq_iff.mp hz
    rw [show z - zp p = ((z.re - p.1 : ℝ) : ℂ) + ((z.im - p.2 : ℝ) : ℂ) * Complex.I by apply Complex.ext <;> simp [zp]]
    have hx_le : |z.re - (p.1 : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hy_le : |z.im - (p.2 : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    exact (norm_add_le _ _).trans (by rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]; linarith)
  have hp_diff : ∀ p ∈ L, |(fHecke k (zp p)).re - ∫ z in unitSq p, (fHecke k z).re| ≤ 16 * (k : ℝ) / ‖zp p‖ := fun p hp => by
    have hvol := (unitSq_props p).2
    have hconst_int : (fHecke k (zp p)).re = ∫ _z in unitSq p, (fHecke k (zp p)).re := by rw [setIntegral_const, hvol.2, smul_eq_mul, one_mul]
    rw [hconst_int, ← integral_sub (integrableOn_const (by rw [hvol.1]; exact ENNReal.one_ne_top)) (fHecke_re_integrableOn (by rw [hvol.1]; exact ENNReal.one_lt_top))]
    refine (Real.norm_eq_abs _).symm.trans_le ((norm_setIntegral_le_of_norm_le_const_ae (C := 16 * (k : ℝ) / ‖zp p‖) (by rw [hvol.1]; exact ENNReal.one_lt_top) ?_).trans (by rw [hvol.2, mul_one]))
    filter_upwards [ae_restrict_mem (unitSq_props p).1] with z hz
    obtain ⟨⟨hx1, _⟩, ⟨hy1, _⟩⟩ := mem_unitSq_iff.mp hz
    have hzp_pos : 0 < ‖zp p‖ := lt_of_lt_of_le zero_lt_one ((by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).1 : (1 : ℝ) ≤ p.1).trans (by simpa [zp] using Complex.abs_re_le_norm (zp p)))
    have hz_ge : ‖zp p‖ ≤ ‖z‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
      have : (0 : ℝ) ≤ p.1 := Nat.cast_nonneg _; have : (0 : ℝ) ≤ p.2 := Nat.cast_nonneg _
      simp only [zp, Complex.add_re, Complex.natCast_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.natCast_im, mul_zero, add_zero, Complex.add_im, Complex.mul_im, zero_add]
      nlinarith
    have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le hzp_pos hz_ge
    have hsub_n : ‖z / (‖z‖ : ℂ) - zp p / (‖zp p‖ : ℂ)‖ ≤ 4 / ‖zp p‖ := by
      rw [show z / (‖z‖ : ℂ) - zp p / (‖zp p‖ : ℂ) = (z - zp p) / (‖zp p‖ : ℂ) + (z / (‖z‖ : ℂ)) * (((‖zp p‖ - ‖z‖ : ℝ) : ℂ) / (‖zp p‖ : ℂ)) by push_cast; field_simp [hz_pos.ne', hzp_pos.ne']; ring]
      have h_t1 : ‖(z - zp p) / (‖zp p‖ : ℂ)‖ ≤ 2 / ‖zp p‖ := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hzp_pos.le]
        exact div_le_div_of_nonneg_right (hzp_dist hz) hzp_pos.le
      have h_u1 : ‖z / (‖z‖ : ℂ)‖ = 1 := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hz_pos.le, div_self hz_pos.ne']
      have h_t2 : ‖(z / (‖z‖ : ℂ)) * (((‖zp p‖ - ‖z‖ : ℝ) : ℂ) / (‖zp p‖ : ℂ))‖ ≤ 2 / ‖zp p‖ := by
        rw [norm_mul, h_u1, one_mul, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hzp_pos.le, Real.norm_eq_abs]
        exact div_le_div_of_nonneg_right ((abs_norm_sub_norm_le (zp p) z).trans (by rw [norm_sub_rev]; exact hzp_dist hz)) hzp_pos.le
      have h_sum4 : 2 / ‖zp p‖ + 2 / ‖zp p‖ = 4 / ‖zp p‖ := by ring
      exact (norm_add_le _ _).trans (by linarith)
    refine (by rw [abs_sub_comm, ← Complex.sub_re]; exact Complex.abs_re_le_norm _ : |(fHecke k (zp p)).re - (fHecke k z).re| ≤ ‖fHecke k z - fHecke k (zp p)‖).trans ?_
    refine (norm_pow_sub_pow_le (by rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hzp_pos.le, div_self hzp_pos.ne']) (by rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hz_pos.le, div_self hz_pos.ne']) (4 * k)).trans ?_
    push_cast; exact (mul_le_mul_of_nonneg_left hsub_n (by positivity)).trans_eq (by ring)
  have hinv_sum : ∑ p ∈ L, 1 / ‖zp p‖ ≤ 3 * R := by
    let g₁ : ℕ × ℕ → ℝ := fun p => if p.2 ≤ p.1 then 1 / (p.1 : ℝ) else 0; let g₂ : ℕ × ℕ → ℝ := fun p => if p.1 < p.2 then 1 / (p.2 : ℝ) else 0
    have hL_le : ∑ p ∈ L, 1 / ‖zp p‖ ≤ ∑ p ∈ Finset.Icc 1 ⌊R⌋₊ ×ˢ Finset.Icc 0 ⌊R⌋₊, (g₁ p + g₂ p) := by
      refine (Finset.sum_le_sum fun p hp => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by dsimp only [g₁, g₂]; split_ifs <;> positivity)
      have ha1 : (1 : ℝ) ≤ p.1 := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).1
      by_cases hba : p.2 ≤ p.1
      · simp only [g₁, g₂, ite_eq_left hba, ite_eq_right (not_lt.mpr hba), add_zero]; exact div_le_div_of_nonneg_left zero_le_one (by linarith) (by simpa [zp] using Complex.abs_re_le_norm (zp p))
      · have hab : p.1 < p.2 := not_le.mp hba; have hb1 : (1 : ℝ) ≤ p.2 := by exact_mod_cast (by linarith : 1 ≤ p.2)
        simp only [g₁, g₂, ite_eq_right hba, ite_eq_left hab, zero_add]; exact div_le_div_of_nonneg_left zero_le_one (by linarith) (by simpa [zp] using Complex.abs_im_le_norm (zp p))
    have hS1 : ∑ p ∈ Finset.Icc 1 ⌊R⌋₊ ×ˢ Finset.Icc 0 ⌊R⌋₊, g₁ p ≤ 2 * R := by
      rw [Finset.sum_product]
      refine (Finset.sum_le_sum (g := fun _ => (2 : ℝ)) fun a ha => ?_).trans (by simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; nlinarith [Nat.floor_le (by linarith : 0 ≤ R)])
      have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast (Finset.mem_Icc.mp ha).1
      calc ∑ b ∈ Finset.Icc 0 ⌊R⌋₊, g₁ (a, b) = ∑ _ ∈ (Finset.Icc 0 ⌊R⌋₊).filter (· ≤ a), (1 / (a : ℝ)) := by dsimp only [g₁]; rw [← Finset.sum_filter]
        _ ≤ ∑ _ ∈ Finset.Icc 0 a, (1 / (a : ℝ)) := Finset.sum_le_sum_of_subset_of_nonneg (fun b hb => Finset.mem_Icc.mpr ⟨Nat.zero_le _, (Finset.mem_filter.mp hb).2⟩) (fun _ _ _ => by positivity)
        _ ≤ 2 := by simp only [Finset.sum_const, Nat.card_Icc, Nat.sub_zero, nsmul_eq_mul]; rw [← mul_div_assoc, mul_one, div_le_iff₀ (by linarith)]; push_cast; linarith
    have hS2 : ∑ p ∈ Finset.Icc 1 ⌊R⌋₊ ×ˢ Finset.Icc 0 ⌊R⌋₊, g₂ p ≤ R := by
      rw [Finset.sum_product_right]
      refine (Finset.sum_le_sum (g := fun b => if b = 0 then (0 : ℝ) else 1) fun b _ => ?_).trans ?_
      · by_cases hb0 : b = 0
        · subst hb0; simp [g₂]
        · rw [ite_eq_right hb0]; calc ∑ a ∈ Finset.Icc 1 ⌊R⌋₊, g₂ (a, b) = ∑ _ ∈ (Finset.Icc 1 ⌊R⌋₊).filter (· < b), (1 / (b : ℝ)) := by dsimp only [g₂]; rw [← Finset.sum_filter]
            _ ≤ ∑ _ ∈ Finset.Icc 1 b, (1 / (b : ℝ)) := Finset.sum_le_sum_of_subset_of_nonneg (fun a ha => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1, (Finset.mem_filter.mp ha).2.le⟩) (fun _ _ _ => by positivity)
            _ = 1 := by simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; rw [← mul_div_assoc, mul_one, div_self (Nat.cast_ne_zero.mpr hb0)]
      · rw [← Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le _), Finset.sum_insert (by simp), ite_eq_left rfl, zero_add]
        have hsum_eq : ∑ b ∈ Finset.Icc 1 ⌊R⌋₊, (if b = 0 then (0 : ℝ) else 1) = (⌊R⌋₊ : ℝ) :=
          (Finset.sum_congr rfl fun b hb => ite_eq_right (Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp hb).1)).trans (by simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one])
        exact hsum_eq.le.trans (Nat.floor_le (by linarith))
    rw [Finset.sum_add_distrib] at hL_le; linarith
  have hdiff_U : |heckePsiSum k X - ∫ z in U, (fHecke k z).re| ≤ 48 * (k : ℝ) * R := by
    dsimp only [U]
    rw [hsum_L, integral_biUnion_finset L (fun p _ => (unitSq_props p).1) hdisj (fun p _ => fHecke_re_integrableOn (by rw [(unitSq_props p).2.1]; exact ENNReal.one_lt_top)), ← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun p => 16 * (k : ℝ) * (1 / ‖zp p‖)) fun p hp => (hp_diff p hp).trans_eq (by ring)).trans (by rw [← Finset.mul_sum]; nlinarith [hinv_sum, Nat.cast_nonneg (α := ℝ) k]))
  have hU_vol : volume U < ⊤ := (measure_biUnion_finset_le _ _).trans_lt (ENNReal.sum_lt_top.mpr fun p _ => by rw [(unitSq_props p).2.1]; exact ENNReal.one_lt_top)
  have hBQ_vol : volume (B ∩ Q1s) < ⊤ := (measure_mono inter_subset_left).trans_lt (isCompact_closedBall (0 : ℂ) R).measure_lt_top
  have hmU : MeasurableSet U := Finset.measurableSet_biUnion L fun p _ => (unitSq_props p).1
  have hmBQ : MeasurableSet (B ∩ Q1s) := measurableSet_closedBall.inter ((measurableSet_lt measurable_const Complex.continuous_re.measurable).inter (measurableSet_le measurable_const Complex.continuous_im.measurable))
  have hsub_BQ : (B ∩ Q1s) \ U ⊆ Complex.measurableEquivRealProd ⁻¹' (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) R) := fun z ⟨⟨hzB, hzre, hzim⟩, hzU⟩ => by
    have hzR : ‖z‖ ≤ R := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hzB
    refine ⟨⟨hzre.le, ?_⟩, hzim, ?_⟩
    · by_contra hge1; have h1 : (1 : ℝ) ≤ z.re := not_lt.mp hge1; have hfl1 := Nat.floor_le hzre.le; have hfl2 := Nat.floor_le hzim
      have hns : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      have hz_ns : (⌊z.re⌋₊ : ℝ) ^ 2 + (⌊z.im⌋₊ : ℝ) ^ 2 ≤ R ^ 2 := by linarith [pow_le_pow_left₀ (Nat.cast_nonneg _) hfl1 2, pow_le_pow_left₀ (Nat.cast_nonneg _) hfl2 2, pow_le_pow_left₀ (norm_nonneg _) hzR 2]
      have hsq_nat : ⌊z.re⌋₊ ^ 2 + ⌊z.im⌋₊ ^ 2 ≤ ⌊X⌋₊ := Nat.le_floor (by rw [← hR2]; exact_mod_cast hz_ns)
      have hp_mem : (⌊z.re⌋₊, ⌊z.im⌋₊) ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨(Nat.one_le_floor_iff z.re).mpr h1, Nat.le_floor (by nlinarith [Nat.cast_nonneg (α := ℝ) ⌊z.im⌋₊])⟩, Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.le_floor (by nlinarith [Nat.cast_nonneg (α := ℝ) ⌊z.re⌋₊])⟩⟩, hsq_nat⟩
      exact hzU (Set.mem_iUnion₂.mpr ⟨(⌊z.re⌋₊, ⌊z.im⌋₊), hp_mem, ⟨⟨Nat.floor_le hzre.le, Nat.lt_floor_add_one z.re⟩, ⟨Nat.floor_le hzim, Nat.lt_floor_add_one z.im⟩⟩⟩)
    · by_contra hgeR
      have hgeR' : R ≤ z.im := not_lt.mp (by simpa only [Complex.measurableEquivRealProd_apply] using hgeR)
      have hns : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      nlinarith [sq_pos_of_pos hzre, pow_le_pow_left₀ (by linarith) hgeR' 2, pow_le_pow_left₀ (norm_nonneg _) hzR 2]
  have hsub_U : U \ (B ∩ Q1s) ⊆ Metric.closedBall (0 : ℂ) (R + 2) \ Metric.closedBall (0 : ℂ) R := fun z ⟨hzU, hzBQ⟩ => by
    rcases Set.mem_iUnion₂.mp hzU with ⟨p, hpL, hzp⟩
    obtain ⟨⟨hx1, _⟩, ⟨hy1, _⟩⟩ := mem_unitSq_iff.mp hzp
    have hre1 : (1 : ℝ) ≤ z.re := le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hpL).1).1).1) hx1
    have hnot_le : ¬ ‖z‖ ≤ R := fun hle => hzBQ ⟨by simpa [B, Metric.mem_closedBall, dist_zero_right] using hle, by linarith, le_trans (Nat.cast_nonneg _) hy1⟩
    have hzp_le : ‖zp p‖ ≤ R := by
      rw [← sq_le_sq₀ (norm_nonneg _) (by linarith), show ‖zp p‖ ^ 2 = ((p.1 ^ 2 + p.2 ^ 2 : ℕ) : ℝ) by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [zp]; ring, hR2]
      exact (Nat.cast_le.mpr (Finset.mem_filter.mp hpL).2).trans (Nat.floor_le (by linarith))
    have hzn : ‖z‖ ≤ R + 2 := by rw [show z = (z - zp p) + zp p by ring]; exact (norm_add_le _ _).trans (by linarith [hzp_dist hzp])
    exact ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hzn, by simpa [Metric.mem_closedBall, dist_zero_right] using not_le.mp hnot_le⟩
  have hvol_BQ : volume.real ((B ∩ Q1s) \ U) ≤ R := by
    have hm1 := measurableSet_Ico.prod measurableSet_Ico (s := Set.Ico (0 : ℝ) 1) (t := Set.Ico (0 : ℝ) R)
    have hv1 : volume (Complex.measurableEquivRealProd ⁻¹' (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) R)) = ENNReal.ofReal R := by rw [Complex.volume_preserving_equiv_real_prod.measure_preimage hm1.nullMeasurableSet, Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico, sub_zero, sub_zero, ENNReal.ofReal_one, one_mul]
    rw [Measure.real_def]; exact (ENNReal.toReal_mono (by rw [hv1]; exact ENNReal.ofReal_ne_top) (measure_mono hsub_BQ)).trans_eq (by rw [hv1, ENNReal.toReal_ofReal (by linarith)])
  have hvol_U : volume.real (U \ (B ∩ Q1s)) ≤ 32 * R := by
    have hvb : ∀ r : ℝ, 0 ≤ r → volume (Metric.closedBall (0 : ℂ) r) = ENNReal.ofReal (r ^ 2 * Real.pi) := fun r hr => by rw [InnerProductSpace.volume_closedBall_of_dim_even (k := 1) Complex.finrank_real_complex (0 : ℂ) r, Complex.finrank_real_complex, pow_one, Nat.factorial_one, Nat.cast_one, div_one, ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (pow_nonneg hr 2)]
    have hdiff_vol : volume (Metric.closedBall (0 : ℂ) (R + 2) \ Metric.closedBall (0 : ℂ) R) = ENNReal.ofReal ((R + 2) ^ 2 * Real.pi) - ENNReal.ofReal (R ^ 2 * Real.pi) := by rw [measure_sdiff (Metric.closedBall_subset_closedBall (by linarith)) measurableSet_closedBall.nullMeasurableSet (isCompact_closedBall (0 : ℂ) R).measure_lt_top.ne, hvb (R + 2) (by linarith), hvb R (by linarith)]
    rw [Measure.real_def]; refine (ENNReal.toReal_mono ((measure_mono Set.sdiff_subset).trans_lt (isCompact_closedBall (0 : ℂ) (R + 2)).measure_lt_top).ne (measure_mono hsub_U)).trans ?_
    rw [hdiff_vol, ENNReal.toReal_sub_of_le (ENNReal.ofReal_le_ofReal (by nlinarith [Real.pi_pos])) ENNReal.ofReal_lt_top.ne, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
    have hmul4 : (R + 2) ^ 2 * Real.pi - R ^ 2 * Real.pi = (4 * R + 4) * Real.pi := by ring
    rw [hmul4]; have := mul_le_mul_of_nonneg_left Real.pi_lt_four.le (by linarith : 0 ≤ 4 * R + 4); linarith
  have hdiff_BQ : |(∫ z in U, (fHecke k z).re) - ∫ z in B ∩ Q1s, (fHecke k z).re| ≤ 33 * R := by
    have heq : (∫ z in U, (fHecke k z).re) - (∫ z in B ∩ Q1s, (fHecke k z).re) = (∫ z in U \ (B ∩ Q1s), (fHecke k z).re) - (∫ z in (B ∩ Q1s) \ U, (fHecke k z).re) := by
      have h1 := integral_inter_add_sdiff hmBQ (fHecke_re_integrableOn (k := k) hU_vol)
      have h2 := integral_inter_add_sdiff hmU (fHecke_re_integrableOn (k := k) hBQ_vol)
      rw [Set.inter_comm U (B ∩ Q1s)] at h1; linarith
    have hb1 : |∫ z in U \ (B ∩ Q1s), (fHecke k z).re| ≤ 32 * R := by
      have hle : ‖∫ z in U \ (B ∩ Q1s), (fHecke k z).re‖ ≤ 1 * volume.real (U \ (B ∩ Q1s)) :=
        norm_setIntegral_le_of_norm_le_const_ae ((measure_mono Set.sdiff_subset).trans_lt hU_vol)
          (ae_of_all _ fun z => (Real.norm_eq_abs _).trans_le ((Complex.abs_re_le_norm _).trans (norm_fHecke_le_one k z)))
      rw [Real.norm_eq_abs, one_mul] at hle
      exact hle.trans hvol_U
    have hb2 : |∫ z in (B ∩ Q1s) \ U, (fHecke k z).re| ≤ R := by
      have hle : ‖∫ z in (B ∩ Q1s) \ U, (fHecke k z).re‖ ≤ 1 * volume.real ((B ∩ Q1s) \ U) :=
        norm_setIntegral_le_of_norm_le_const_ae ((measure_mono Set.sdiff_subset).trans_lt hBQ_vol)
          (ae_of_all _ fun z => (Real.norm_eq_abs _).trans_le ((Complex.abs_re_le_norm _).trans (norm_fHecke_le_one k z)))
      rw [Real.norm_eq_abs, one_mul] at hle
      exact hle.trans hvol_BQ
    rw [heq]; exact (abs_sub _ _).trans (by linarith)
  have hzero : ∫ z in B ∩ Q1s, (fHecke k z).re = 0 := heckePsiSum_integral_Q1_ball_zero hk hR1
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  calc |heckePsiSum k X| ≤ |heckePsiSum k X - ∫ z in U, (fHecke k z).re| + |(∫ z in U, (fHecke k z).re) - ∫ z in B ∩ Q1s, (fHecke k z).re| := by
        rw [hzero, sub_zero]
        exact abs_le.mpr ⟨by linarith [neg_abs_le (heckePsiSum k X - ∫ z in U, (fHecke k z).re), neg_abs_le (∫ z in U, (fHecke k z).re)],
          by linarith [le_abs_self (heckePsiSum k X - ∫ z in U, (fHecke k z).re), le_abs_self (∫ z in U, (fHecke k z).re)]⟩
    _ ≤ 48 * (k : ℝ) * R + 33 * (k : ℝ) * R := by
        have h33 : 33 * R ≤ 33 * (k : ℝ) * R := by nlinarith
        linarith
    _ ≤ 96 * (k : ℝ) * Real.sqrt X := by dsimp only [R]; linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (Real.sqrt_nonneg X)]

/-- Analytic Hecke L-function `L(s, ψ_k)` continued to `1/2 < Re(s)` by Abel summation. -/
noncomputable def heckeLFunction (k : ℕ) (s : ℂ) : ℂ := s * ∫ x in Set.Ioi (1 : ℝ), (heckePsiSum k x : ℂ) * (x : ℂ) ^ (-(s + 1))

lemma heckeCoeffC_eq_ofReal (k n : ℕ) : heckeCoeffC k n = ((heckeCoeff k n : ℝ) : ℂ) := by
  rcases eq_or_ne n 0 with rfl | hn; · simp [heckeCoeffC, heckeCoeff]
  · unfold heckeCoeffC heckeCoeff; rw [ite_eq_right hn, ite_eq_right hn]
    have hsum : ∑ α ∈ q1NormFinset n, heckePsi k α = (∑ α ∈ q1NormFinset n, (gaussIntToComplex α) ^ (4 * k)) / (((n : ℝ) ^ (2 * k) : ℝ) : ℂ) := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun α hα => ?_
      unfold heckePsi; rw [((mem_q1NormFinset_iff n α).mp hα).2, Int.cast_natCast, Complex.ofReal_pow, Complex.ofReal_natCast]
    rw [hsum, (hecke_harmonic_lattice_reality k n).2, ← Complex.ofReal_div]

private lemma q1_partial_card_le (n : ℕ) : ∑ m ∈ Finset.Icc 1 n, (q1NormFinset m).card ≤ 2 * n := by
  have h1 : ∑ m ∈ Finset.Icc 1 n, (q1NormFinset m).card ≤ ((Finset.Icc 1 (Nat.sqrt n) ×ˢ Finset.Icc 0 (Nat.sqrt n))).card := by
    rw [← Finset.card_sigma]; refine Finset.card_le_card_of_injOn (fun q => (q.2.re.toNat, q.2.im.toNat)) (fun q hq => ?_) (fun q₁ h₁ q₂ h₂ heq => ?_)
    · obtain ⟨hm, hα⟩ := Finset.mem_sigma.mp hq; obtain ⟨⟨hre, him⟩, hns⟩ := (mem_q1NormFinset_iff q.1 q.2).mp hα
      have ha1 : 1 ≤ q.2.re.toNat := by rw [← Int.ofNat_le, Int.toNat_of_nonneg hre.le]; exact Int.add_one_le_of_lt hre
      have hsq : q.2.re.toNat ^ 2 + q.2.im.toNat ^ 2 = q.1 := by zify; rw [Int.toNat_of_nonneg hre.le, Int.toNat_of_nonneg him]; simpa [sq, gaussNormSq] using hns
      have := (Finset.mem_Icc.mp hm).2; exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, Nat.le_sqrt.mpr (by nlinarith)⟩, Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.le_sqrt.mpr (by nlinarith)⟩⟩)
    · obtain ⟨_, hα₁⟩ := Finset.mem_sigma.mp (Finset.mem_coe.mp h₁); obtain ⟨_, hα₂⟩ := Finset.mem_sigma.mp (Finset.mem_coe.mp h₂)
      obtain ⟨⟨hr₁, hi₁⟩, hns₁⟩ := (mem_q1NormFinset_iff q₁.1 q₁.2).mp hα₁; obtain ⟨⟨hr₂, hi₂⟩, hns₂⟩ := (mem_q1NormFinset_iff q₂.1 q₂.2).mp hα₂
      dsimp only at heq
      have hα_eq : q₁.2 = q₂.2 := GaussInt.ext (by rw [← Int.toNat_of_nonneg hr₁.le, ← Int.toNat_of_nonneg hr₂.le, (Prod.mk.inj heq).1]) (by rw [← Int.toNat_of_nonneg hi₁, ← Int.toNat_of_nonneg hi₂, (Prod.mk.inj heq).2])
      rcases q₁ with ⟨m₁, α₁⟩; rcases q₂ with ⟨m₂, α₂⟩; dsimp only at hα_eq; subst hα_eq; obtain rfl : m₁ = m₂ := Int.ofNat.inj (hns₁.symm.trans hns₂); rfl
  refine h1.trans ?_; rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc]; simp only [Nat.add_sub_cancel, Nat.sub_zero]; nlinarith [Nat.sqrt_le n, Nat.sqrt_le_self n]

/-- Dirichlet series agreement `L(s, ψ_k) = ∑' n ≥ 1, (c_{4k}(n)/n^{2k}) n^{-s}` on `1 < Re(s)`. -/
theorem heckeLFunction_eq_tsum_of_one_lt_re (k : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (heckeCoeffC k) s ∧ heckeLFunction k s = LSeries (heckeCoeffC k) s ∧
    heckeLFunction k s = ∑' n : ℕ, ((heckeHarmonicCoeff k (n + 1) / ((n + 1 : ℕ) : ℝ) ^ (2 * k) : ℝ) : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-s) := by
  have hO : (fun n : ℕ => ∑ m ∈ Finset.Icc 1 n, ‖heckeCoeffC k m‖) =O[atTop] fun n => (n : ℝ) ^ (1 : ℝ) := by
    refine Asymptotics.isBigO_iff.mpr ⟨2, Filter.eventually_atTop.mpr ⟨0, fun n _ => ?_⟩⟩
    rw [Real.rpow_one, Real.norm_of_nonneg (Nat.cast_nonneg n), Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
    calc ∑ m ∈ Finset.Icc 1 n, ‖heckeCoeffC k m‖
        ≤ ∑ m ∈ Finset.Icc 1 n, ((q1NormFinset m).card : ℝ) := Finset.sum_le_sum fun m hm => by
          unfold heckeCoeffC; rw [ite_eq_right (Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp hm).1)]
          exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun α hα => (heckePsi_norm (q1_ne_zero ((mem_q1NormFinset_iff m α).mp hα).1)).le).trans (by simp))
      _ = ((∑ m ∈ Finset.Icc 1 n, (q1NormFinset m).card : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ ((2 * n : ℕ) : ℝ) := by exact_mod_cast q1_partial_card_le n
      _ = 2 * (n : ℝ) := by push_cast; rfl
  have hS := LSeriesSummable_of_sum_norm_bigO hO zero_le_one hs
  have hL := LSeries_eq_mul_integral (heckeCoeffC k) zero_le_one hs hS ((Asymptotics.isBigO_of_le _ fun n => (norm_sum_le _ _).trans (Real.le_norm_self _)).trans hO)
  have heq : heckeLFunction k s = LSeries (heckeCoeffC k) s := by
    rw [hL]; unfold heckeLFunction; congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_; congr 1
    unfold heckePsiSum; rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun m hm => by rw [heckeCoeffC_eq_ofReal, heckeCoeff, ite_eq_right (Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp hm).1)]
  have htsum : LSeries (heckeCoeffC k) s = ∑' n : ℕ, ((heckeHarmonicCoeff k (n + 1) / ((n + 1 : ℕ) : ℝ) ^ (2 * k) : ℝ) : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-s) := by
    unfold LSeries; rw [hS.tsum_eq_zero_add, LSeries.term_zero, zero_add]; exact tsum_congr fun n => by rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n), heckeCoeffC_eq_ofReal, heckeCoeff, ite_eq_right (Nat.succ_ne_zero n), div_eq_mul_inv, ← Complex.cpow_neg]
  exact ⟨hS, heq, heq.trans htsum⟩

/-- **Analyticity of `L(s, ψ_k)` on `1/2 < Re(s)`:** via dominated differentiation of `heckePsiSum`. -/
theorem heckeLFunction_analyticOnNhd {k : ℕ} (hk : 1 ≤ k) : AnalyticOnNhd ℂ (heckeLFunction k) {s : ℂ | 1 / 2 < s.re} := by
  refine DifferentiableOn.analyticOnNhd (differentiableOn_id.mul fun s₀ hs₀ => ?_) (isOpen_lt continuous_const Complex.continuous_re)
  have hs₀_gt : 1 / 2 < s₀.re := hs₀; set δ : ℝ := (s₀.re - 1 / 2) / 2; have hδ : 0 < δ := by positivity
  have hmeas_S : AEStronglyMeasurable (fun x : ℝ => (heckePsiSum k x : ℂ)) (volume.restrict (Set.Ioi (1 : ℝ))) :=
    (Complex.continuous_ofReal.measurable.comp ((Measurable.of_discrete : Measurable fun n : ℕ => ∑ m ∈ Finset.Icc 1 n, heckeHarmonicCoeff k m / (m : ℝ) ^ (2 * k)).comp Nat.measurable_floor)).aestronglyMeasurable
  let F : ℂ → ℝ → ℂ := fun z x => (heckePsiSum k x : ℂ) * (x : ℂ) ^ (-(z + 1)); let F' : ℂ → ℝ → ℂ := fun z x => (heckePsiSum k x : ℂ) * (-(Real.log x : ℂ) * (x : ℂ) ^ (-(z + 1)))
  have hF_meas : ∀ᶠ z in 𝓝 s₀, AEStronglyMeasurable (F z) (volume.restrict (Set.Ioi (1 : ℝ))) := by
    filter_upwards [Metric.ball_mem_nhds s₀ hδ] with z _; exact hmeas_S.mul (ContinuousOn.aestronglyMeasurable (fun x hx => (Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr (zero_lt_one.trans hx).ne')).continuousWithinAt) measurableSet_Ioi)
  have hF_int : Integrable (F s₀) (volume.restrict (Set.Ioi (1 : ℝ))) := by
    refine ((integrableOn_Ioi_rpow_of_lt (by linarith : -((s₀.re - 1 / 2) + 1) < -1) zero_lt_one).const_mul (96 * (k : ℝ))).mono'
      (hmeas_S.mul (ContinuousOn.aestronglyMeasurable (fun x hx => (Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr (zero_lt_one.trans hx).ne')).continuousWithinAt) measurableSet_Ioi)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx; have hx_pos : (0 : ℝ) < x := zero_lt_one.trans hx; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, Complex.neg_re, Complex.add_re, Complex.one_re]
    have hS := heckePsiSum_abs_le k hk hx.le; rw [Real.sqrt_eq_rpow] at hS
    exact (mul_le_mul_of_nonneg_right hS (by positivity)).trans_eq (by rw [mul_assoc, ← Real.rpow_add hx_pos]; congr 2; ring)
  have hF'_meas : AEStronglyMeasurable (F' s₀) (volume.restrict (Set.Ioi (1 : ℝ))) := hmeas_S.mul (ContinuousOn.aestronglyMeasurable (fun x hx => by have hx_ne := (zero_lt_one.trans hx).ne'; exact ((Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_log hx_ne)).neg.mul (Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr hx_ne))).continuousWithinAt) measurableSet_Ioi)
  have h_bound : ∀ᵐ x ∂(volume.restrict (Set.Ioi (1 : ℝ))), ∀ z ∈ Metric.ball s₀ δ, ‖F' z x‖ ≤ (96 * (k : ℝ)) * (2 / δ) * x ^ (-(δ / 2 + 1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx z hz; have hx1 : 1 < x := hx; have hx_pos : 0 < x := zero_lt_one.trans hx1
    have hz_re : 1 / 2 + δ < z.re := by have h1 := (abs_lt.mp ((Complex.abs_re_le_norm (z - s₀)).trans_lt (by simpa [dist_eq_norm] using Metric.mem_ball.mp hz))).1; rw [Complex.sub_re] at h1; dsimp only [δ] at h1 ⊢; linarith
    have hlog_le : Real.log x ≤ (2 / δ) * x ^ (δ / 2) := by have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos (δ / 2)); rw [Real.log_rpow hx_pos] at h; rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
    rw [show F' z x = (heckePsiSum k x : ℂ) * (-(Real.log x : ℂ) * (x : ℂ) ^ (-(z + 1))) from rfl, norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg hx1.le), Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, Complex.neg_re, Complex.add_re, Complex.one_re]
    have hS := heckePsiSum_abs_le k hk hx1.le; rw [Real.sqrt_eq_rpow] at hS
    have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx1.le
    exact (mul_le_mul hS (mul_le_mul hlog_le (Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith : -(z.re + 1) ≤ -(1 / 2 + δ + 1))) (Real.rpow_nonneg hx_pos.le _) (by positivity)) (by positivity) (by positivity)).trans_eq (by rw [show (96 * (k : ℝ) * x ^ (1 / 2 : ℝ)) * (((2 / δ) * x ^ (δ / 2)) * x ^ (-(1 / 2 + δ + 1))) = (96 * (k : ℝ)) * (2 / δ) * (x ^ (1 / 2 : ℝ) * x ^ (δ / 2) * x ^ (-(1 / 2 + δ + 1))) by ring, ← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]; congr 2; ring)
  have h_diff : ∀ᵐ x ∂(volume.restrict (Set.Ioi (1 : ℝ))), ∀ z ∈ Metric.ball s₀ δ, HasDerivAt (fun w => F w x) (F' z x) z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx z _; have hx_pos : 0 < x := zero_lt_one.trans hx
    have hexp : HasDerivAt (fun w : ℂ => -(w + 1)) (-1) z := ((hasDerivAt_neg (z + 1)).comp z ((hasDerivAt_id z).add_const (1 : ℂ))).congr_deriv (by ring)
    refine ((hexp.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx_pos.ne'))).const_mul _).congr_deriv ?_
    dsimp only [F']; rw [← Complex.ofReal_log hx_pos.le]; ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s₀ hδ) hF_meas hF_int hF'_meas h_bound ((integrableOn_Ioi_rpow_of_lt (by linarith : -(δ / 2 + 1) < -1) zero_lt_one).const_mul _) h_diff).2.differentiableAt.differentiableWithinAt

/-- **Polynomial Growth on `Re(s) > 1/2`:** `‖heckeLFunction k z‖ ≤ 96 * k * ‖z‖ / (Re(z) - 1/2)`. -/
theorem heckeLFunction_norm_le_of_half_lt_re {k : ℕ} (hk : 1 ≤ k) {z : ℂ} (hz : 1 / 2 < z.re) : ‖heckeLFunction k z‖ ≤ 96 * (k : ℝ) * ‖z‖ / (z.re - 1 / 2) := by
  unfold heckeLFunction; rw [norm_mul]
  have hint_bd : ‖∫ x in Set.Ioi (1 : ℝ), (heckePsiSum k x : ℂ) * (x : ℂ) ^ (-(z + 1))‖ ≤ 96 * (k : ℝ) / (z.re - 1 / 2) := by
    by_cases hint : IntegrableOn (fun x : ℝ => (heckePsiSum k x : ℂ) * (x : ℂ) ^ (-(z + 1))) (Set.Ioi (1 : ℝ))
    · have hdom : IntegrableOn (fun x : ℝ => (96 * (k : ℝ)) * x ^ (-((z.re - 1 / 2) + 1))) (Set.Ioi (1 : ℝ)) := (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul _
      refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on hint.norm hdom measurableSet_Ioi fun x hx => ?_).trans_eq ?_)
      · have hx_pos : (0 : ℝ) < x := zero_lt_one.trans hx; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, Complex.neg_re, Complex.add_re, Complex.one_re]
        exact (mul_le_mul_of_nonneg_right (heckePsiSum_abs_le k hk hx.le) (by positivity)).trans_eq (by rw [Real.sqrt_eq_rpow, mul_assoc, ← Real.rpow_add hx_pos]; congr 2; ring)
      · rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) zero_lt_one, Real.one_rpow, show -((z.re - 1 / 2) + 1) + 1 = -(z.re - 1 / 2) by ring]; field_simp [show z.re - 1 / 2 ≠ 0 by linarith]
    · rw [integral_undef hint, norm_zero]; positivity
  exact (mul_le_mul_of_nonneg_left hint_bd (norm_nonneg _)).trans_eq (by ring)

/-- Dedekind zeta of `ℚ(i)`: `ζ_{ℚ(i)}(s) = ζ(s) * L(s, χ₋₄)`. -/
noncomputable def zetaQi (s : ℂ) : ℂ := riemannZeta s * DirichletCharacter.LFunction char4C s

lemma char4C_ne_one : char4C ≠ 1 := fun h => by
  have h3 := congrArg (fun f : DirichletCharacter ℂ 4 => f (3 : ZMod 4)) h
  have h3m1 : (3 : ZMod 4) = -1 := eq_neg_of_add_eq_zero_left (by exact_mod_cast ZMod.natCast_self 4)
  have hu3 : IsUnit (3 : ZMod 4) := IsUnit.of_mul_eq_one (a := (3 : ZMod 4)) 3 (by rw [h3m1]; ring)
  rw [MulChar.one_apply hu3] at h3
  change (ZMod.χ₄ ((3 : ℕ) : ZMod 4) : ℂ) = 1 at h3
  rw [ZMod.χ₄_nat_three_mod_four (by norm_num : 3 % 4 = 3)] at h3; norm_num at h3

lemma prime_pow_dvd_mul_either {r m a b : ℕ} (hr : Nat.Prime r) (hm : 1 ≤ m) (hcop : Nat.Coprime a b) (hdvd : r ^ m ∣ a * b) : r ^ m ∣ a ∨ r ^ m ∣ b := by
  have hd1 : r ∣ a * b := dvd_trans ⟨r ^ (m - 1), by rw [← pow_succ', Nat.sub_add_cancel hm]⟩ hdvd
  rcases hr.dvd_mul.mp hd1 with h | h <;> [exact Or.inl ((hcop.coprime_dvd_left h).pow_left m |>.dvd_of_dvd_mul_right hdvd); exact Or.inr ((hcop.symm.coprime_dvd_left h).pow_left m |>.dvd_of_dvd_mul_right (mul_comm a b ▸ hdvd))]

lemma gaussPrime_normSq_classify {π : GaussInt} (hπ : isGaussPrimaryPrime π) :
    π = ⟨1, 1⟩ ∨ (∃ p : ℕ, Nat.Prime p ∧ p % 4 = 3 ∧ π = ⟨(p : ℤ), 0⟩) ∨ (∃ p : ℕ, Nat.Prime p ∧ p % 4 = 1 ∧ gaussNormSq π = (p : ℤ)) :=
  ((Set.ext_iff.mp gauss_five_way_law1_single_carrier_lock.2.2.2.2 π).mpr hπ).2

lemma gaussInt_ofNat_pow (a e : ℕ) : (⟨(a : ℤ), 0⟩ : GaussInt) ^ e = ⟨((a ^ e : ℕ) : ℤ), 0⟩ := by
  induction e with | zero => simp; rfl | succ m ih => rw [pow_succ, ih]; ext <;> simp [pow_succ, gauss_mul_re, gauss_mul_im]

lemma gauss_dvd_coprime : ∀ (n : ℕ) (a b c : GaussInt), (gaussNormSq a).toNat = n → a ≠ 0 → Nat.Coprime (gaussNormSq a).toNat (gaussNormSq c).toNat → a ∣ b * c → a ∣ b := by
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
    intro a b c hn ha hcop hd; have hns_pos : 0 < gaussNormSq a := (gaussNormSq_pos_iff a).mpr ha
    rcases eq_or_lt_of_le (by linarith : 1 ≤ gaussNormSq a) with ha1 | ha2
    · exact ⟨gaussConj a * b, by rw [← mul_assoc, show a * gaussConj a = ⟨gaussNormSq a, 0⟩ from GaussInt.ext (by simp [gaussConj, gaussNormSq]) (by simp [gaussConj]; ring), ← ha1]; exact (GaussInt.ext (by simp [gauss_mul_re]) (by simp [gauss_mul_im])).symm⟩
    · have hdec := gaussPrimaryDecompose ha; have hpa_ns : 2 ≤ gaussNormSq (gaussPrimaryPart a) := by rw [gaussPrimaryPart_normSq ha]; linarith
      obtain ⟨fs, _, hspec, u, hu, hpa_fac⟩ := exists_isGaussPrimaryFactorization _ (gaussPrimaryPart a) rfl (by linarith : 1 ≤ gaussNormSq (gaussPrimaryPart a))
      rcases fs with _ | ⟨pe, rest⟩
      · exfalso; have h0 := congrArg gaussNormSq hpa_fac; rw [gaussNormSq_mul, hu, one_mul] at h0; unfold gaussSigProd at h0; simp [gaussNormSq] at h0; unfold gaussNormSq at hpa_ns; linarith
      have hpe_pr := (hspec pe List.mem_cons_self).1; have hpe_ne : pe.1 ≠ 0 := (gaussNormSq_pos_iff _).mp (by linarith [hpe_pr.2.1]); have hpe_nn : 0 ≤ gaussNormSq pe.1 := by linarith [hpe_pr.2.1]
      have hpe_2n : 2 ≤ (gaussNormSq pe.1).toNat := by zify; rw [Int.toNat_of_nonneg hpe_nn]; exact hpe_pr.2.1
      have hpe_dvd_pa : pe.1 ∣ gaussPrimaryPart a := ⟨u * pe.1 ^ (pe.2 - 1) * gaussSigProd rest, by rw [hpa_fac]; unfold gaussSigProd; simp only [List.map_cons, List.prod_cons]; rw [show pe.1 ^ pe.2 = pe.1 * pe.1 ^ (pe.2 - 1) by rw [← pow_succ', Nat.sub_add_cancel (hspec pe List.mem_cons_self).2]]; ring⟩
      have hpe_dvd_a : pe.1 ∣ a := by
        obtain ⟨w, hw⟩ := hpe_dvd_pa
        have ha_eq : a = pe.1 * (gaussPrimaryUnit a * w) := by
          calc a = gaussPrimaryUnit a * gaussPrimaryPart a := hdec.2.2.symm
            _ = gaussPrimaryUnit a * (pe.1 * w) := by rw [hw]
            _ = pe.1 * (gaussPrimaryUnit a * w) := by ring
        exact ⟨gaussPrimaryUnit a * w, ha_eq⟩
      rcases hpe_dvd_a with ⟨γ, hγ⟩; have hγ_ne : γ ≠ 0 := fun h0 => ha (by rw [hγ, h0, mul_zero])
      have hpe_dvd_b : pe.1 ∣ b := (isGaussPrimaryPrime_dvd_mul hpe_pr (dvd_trans ⟨γ, hγ⟩ hd)).resolve_right fun hc => by
        have h1 : (gaussNormSq pe.1).toNat ∣ Nat.gcd (gaussNormSq a).toNat (gaussNormSq c).toNat := Nat.dvd_gcd ⟨(gaussNormSq γ).toNat, by zify; rw [Int.toNat_of_nonneg hpe_nn, Int.toNat_of_nonneg (gaussNormSq_nonneg γ), ← gaussNormSq_mul, ← hγ, Int.toNat_of_nonneg hns_pos.le]⟩ (by rcases hc with ⟨w, hw⟩; exact ⟨(gaussNormSq w).toNat, by zify; rw [Int.toNat_of_nonneg hpe_nn, Int.toNat_of_nonneg (gaussNormSq_nonneg w), ← gaussNormSq_mul, ← hw, Int.toNat_of_nonneg (gaussNormSq_nonneg c)]⟩)
        rw [hcop.gcd_eq_one, Nat.dvd_one] at h1; linarith
      rcases hpe_dvd_b with ⟨b', hb'⟩
      have hγ_lt : (gaussNormSq γ).toNat < n := by rw [← hn, hγ, gaussNormSq_mul, Int.toNat_mul hpe_nn (gaussNormSq_nonneg γ)]; exact lt_mul_of_one_lt_left (Int.natCast_pos.mp (by rw [Int.toNat_of_nonneg ((gaussNormSq_pos_iff γ).mpr hγ_ne).le]; exact (gaussNormSq_pos_iff γ).mpr hγ_ne)) (by linarith)
      have hγ_dvd : γ ∣ b' * c := by rcases hd with ⟨w, hw⟩; exact ⟨w, sub_eq_zero.mp ((eq_zero_or_eq_zero_of_mul_eq_zero (by rw [mul_sub, show pe.1 * (b' * c) = b * c by rw [hb']; ring, show pe.1 * (γ * w) = a * w by rw [hγ]; ring, hw, sub_self])).resolve_left hpe_ne)⟩
      have hcop_γ : Nat.Coprime (gaussNormSq γ).toNat (gaussNormSq c).toNat := hcop.coprime_dvd_left ⟨(gaussNormSq pe.1).toNat, by zify; rw [Int.toNat_of_nonneg (gaussNormSq_nonneg γ), Int.toNat_of_nonneg hpe_nn, Int.toNat_of_nonneg hns_pos.le, hγ, gaussNormSq_mul, mul_comm]⟩
      obtain ⟨k, hk⟩ := ih _ hγ_lt γ b' c rfl hγ_ne hcop_γ hγ_dvd; exact ⟨k, by rw [hb', hγ, hk]; ring⟩

noncomputable def splitPrimePair (p : ℕ) (hp : Nat.Prime p) (hp1 : p % 4 = 1) : GaussInt × GaussInt :=
  let π₁ := Classical.choose (fermat_two_squares_of_prime_mod4_eq1 hp hp1); (π₁, gaussPrimaryPart (gaussConj π₁))

lemma splitPrimePair_spec {p : ℕ} (hp : Nat.Prime p) (hp1 : p % 4 = 1) :
    let pr := splitPrimePair p hp hp1; isGaussPrimaryPrime pr.1 ∧ isGaussPrimaryPrime pr.2 ∧ gaussNormSq pr.1 = (p : ℤ) ∧ gaussNormSq pr.2 = (p : ℤ) ∧ pr.1 ≠ pr.2 ∧ (⟨(p : ℤ), 0⟩ : GaussInt) = gaussPrimaryUnit (gaussConj pr.1) * (pr.1 * pr.2) := by
  dsimp only [splitPrimePair]; set π₁ := Classical.choose (fermat_two_squares_of_prime_mod4_eq1 hp hp1); obtain ⟨hπ₁, hπ₁_ns⟩ := Classical.choose_spec (fermat_two_squares_of_prime_mod4_eq1 hp hp1)
  have hπc_ne : gaussConj π₁ ≠ 0 := fun h0 => by have := congrArg gaussNormSq h0; rw [show gaussNormSq (gaussConj π₁) = gaussNormSq π₁ by unfold gaussNormSq gaussConj; ring, hπ₁_ns] at this; simp [gaussNormSq] at this; linarith [hp.pos]
  have hdec := gaussPrimaryDecompose hπc_ne; set π₂ := gaussPrimaryPart (gaussConj π₁)
  have hπ₂_ns : gaussNormSq π₂ = (p : ℤ) := by rw [gaussPrimaryPart_normSq hπc_ne, show gaussNormSq (gaussConj π₁) = gaussNormSq π₁ by unfold gaussNormSq gaussConj; ring, hπ₁_ns]
  have hπ₂ : isGaussPrimaryPrime π₂ := by
    rw [gaussPrime_iff_squareCutoff hdec.2.1 (by rw [hπ₂_ns]; exact_mod_cast hp.two_le)]; intro δ hδQ hδ2 hsq hdvd
    obtain ⟨k, hk⟩ := (by rcases hdvd with ⟨c, hc⟩; exact ⟨gaussNormSq c, by rw [hc, gaussNormSq_mul]⟩ : gaussNormSq δ ∣ gaussNormSq π₂); rw [hπ₂_ns] at hk hsq
    have hk_nn : 0 ≤ k := by nlinarith
    rcases hp.eq_one_or_self_of_dvd (gaussNormSq δ).toNat ⟨k.toNat, by zify; rw [Int.toNat_of_nonneg (show 0 ≤ gaussNormSq δ by linarith), Int.toNat_of_nonneg hk_nn]; linarith⟩ with h1 | hp'
    · have hδ1 : gaussNormSq δ = 1 := by rw [← Int.toNat_of_nonneg (show 0 ≤ gaussNormSq δ by linarith), h1]; rfl
      linarith
    · have hδp : gaussNormSq δ = (p : ℤ) := by rw [← Int.toNat_of_nonneg (show 0 ≤ gaussNormSq δ by linarith), hp']
      nlinarith
  have hne : π₁ ≠ π₂ := fun heq => by
    have h1 := hdec.2.2; rw [← heq] at h1; rcases gaussUnit_cases hdec.1 with h | h | h | h
    · rw [h] at h1; have him := congrArg GaussInt.im h1; simp [gaussConj, gauss_mul_im] at him
      have hπ₁_ns' : gaussNormSq π₁ = (p : ℤ) := hπ₁_ns
      have hre_sq : π₁.re * π₁.re = (p : ℤ) := by unfold gaussNormSq at hπ₁_ns'; rw [(by linarith : π₁.im = 0)] at hπ₁_ns'; linarith
      rcases hp.eq_one_or_self_of_dvd _ ⟨π₁.re.toNat, by zify; rw [Int.toNat_of_nonneg hπ₁.1.1.le, hre_sq]⟩ with h_1 | h_p
      · have hre1 : π₁.re = 1 := by rw [← Int.toNat_of_nonneg hπ₁.1.1.le, h_1]; rfl
        rw [hre1] at hre_sq; linarith [hp.two_le]
      · have hrep : π₁.re = (p : ℤ) := by rw [← Int.toNat_of_nonneg hπ₁.1.1.le, h_p]
        rw [hrep] at hre_sq; nlinarith [hp.two_le]
    · rw [h] at h1; have hre := congrArg GaussInt.re h1; simp [gaussConj, gauss_mul_re] at hre; linarith [hπ₁.1.1]
    · rw [h] at h1; have hre := congrArg GaussInt.re h1; simp [gaussConj, gauss_mul_re] at hre; linarith [hπ₁.1.1, hπ₁.1.2]
    · rw [h] at h1; have hre := congrArg GaussInt.re h1; simp [gaussConj, gauss_mul_re] at hre
      have hπ₁_ns' : gaussNormSq π₁ = (p : ℤ) := hπ₁_ns
      have hsq2 : (2 : ℤ) * (π₁.re * π₁.re) = (p : ℤ) := by unfold gaussNormSq at hπ₁_ns'; rw [hre] at hπ₁_ns'; linarith
      have hp2 := (Nat.Prime.eq_two_or_odd hp).resolve_right (fun hodd => by have h2p : 2 ∣ p := ⟨π₁.re.toNat * π₁.re.toNat, by zify; rw [Int.toNat_of_nonneg hπ₁.1.1.le, hsq2]⟩; rw [Nat.dvd_iff_mod_eq_zero] at h2p; linarith); rw [hp2] at hp1; norm_num at hp1
  exact ⟨hπ₁, hπ₂, hπ₁_ns, hπ₂_ns, hne, by
    have hmc : π₁ * gaussConj π₁ = ⟨gaussNormSq π₁, 0⟩ := GaussInt.ext (by simp [gaussConj, gaussNormSq]) (by simp [gaussConj]; ring)
    calc (⟨(p : ℤ), 0⟩ : GaussInt) = ⟨gaussNormSq π₁, 0⟩ := by rw [hπ₁_ns]
      _ = π₁ * gaussConj π₁ := hmc.symm
      _ = π₁ * (gaussPrimaryUnit (gaussConj π₁) * π₂) := by rw [hdec.2.2]
      _ = gaussPrimaryUnit (gaussConj π₁) * (π₁ * π₂) := by ring⟩

lemma gaussNormSq_pow_eq (z : GaussInt) (e : ℕ) : gaussNormSq (z ^ e) = gaussNormSq z ^ e := by
  induction e with | zero => simp [gaussNormSq] | succ j ih => rw [pow_succ, gaussNormSq_mul, ih, pow_succ]

end

end ExactFlickerTheorem.RiemannHypothesis.Research.HeckeAllKGaussLatticeAndGrowthPrelims

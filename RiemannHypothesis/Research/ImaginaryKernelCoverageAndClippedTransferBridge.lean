module

public import RiemannHypothesis.Research.ImaginaryModularSignatureAndSpeciesBridge
public import RiemannHypothesis.Research.ImaginaryPrimePulseGeneratorBridge
public import RiemannHypothesis.Research.GaussianAnchorBisectionBridge
public import RiemannHypothesis.Research.BilateralBurauMUREnergyBridge
public import RiemannHypothesis.Research.GaussianSpeciesRSCAndHNFBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryKernelCoverageAndClippedTransferBridge

@[expose] public section

open ExactFlickerTheorem.Topologies.Domains.SignedIntegerDomains ExactFlickerTheorem.Topologies.ModularTopologies
open ExactFlickerTheorem.FlickerWaveform.PrefixCoset_Definition ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.BurauGapRepresentation
open ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryModularSignatureAndSpeciesBridge ExactFlickerTheorem.RiemannHypothesis.Research.GaussianSpeciesRSCAndHNFBridge ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryPrimePulseGeneratorBridge ExactFlickerTheorem.RiemannHypothesis.Research.GaussianAnchorBisectionBridge ExactFlickerTheorem.RiemannHypothesis.Research.BilateralBurauMUREnergyBridge
/-! # Imaginary Kernel Coverage, Clipped `ℚ` Prime-Step Transfer & Mixed Cyclic Burau (`LAW-4`) -/
-- SECTION 1: EXACT `ℚ` CLIPPED SINGLE-PRIME TRACE TRANSFER & `V4-GUARD-8`
def primaryDiskFinset (U : ℕ) : Finset GaussInt :=
  (((Finset.Icc (1 : ℤ) (U : ℤ)) ×ˢ (Finset.Icc (0 : ℤ) (U : ℤ))).image
    (fun p => (⟨p.1, p.2⟩ : GaussInt))).filter (fun z => gaussNormSq z ≤ (U : ℤ))

theorem mem_primaryDiskFinset_iff {U : ℕ} {z : GaussInt} :
    z ∈ primaryDiskFinset U ↔ gaussInPrimaryQ1 z ∧ gaussNormSq z ≤ (U : ℤ) := by
  constructor
  · intro hz; rw [primaryDiskFinset, Finset.mem_filter, Finset.mem_image] at hz
    obtain ⟨⟨⟨a, b⟩, hab, rfl⟩, hle⟩ := hz; rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hab
    exact ⟨⟨by linarith, hab.2.1⟩, hle⟩
  · rintro ⟨⟨hre, him⟩, hle⟩; rw [primaryDiskFinset, Finset.mem_filter, Finset.mem_image]
    have hre1 : 1 ≤ z.re := Int.add_one_le_of_lt hre
    have hreU : z.re ≤ (U : ℤ) := by unfold gaussNormSq at hle; nlinarith [mul_self_nonneg z.im]
    have himU : z.im ≤ (U : ℤ) := by
      unfold gaussNormSq at hle; by_cases him0 : z.im = 0
      · nlinarith
      · have him1 : 1 ≤ z.im := Int.add_one_le_of_lt (lt_of_le_of_ne him (Ne.symm him0)); nlinarith
    exact ⟨⟨(z.re, z.im), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hre1, hreU⟩, Finset.mem_Icc.mpr ⟨him, himU⟩⟩, rfl⟩, hle⟩

def gaussRadialKernelQ (R : ℚ) (z : GaussInt) : ℚ := R ^ 2 / ((gaussNormSq z : ℚ) ^ 2 + R ^ 2)
def gaussLocalOrderTraceQ (v : ℤ) (ps : List GaussInt) (U : ℕ) (R : ℚ) : ℚ :=
  ∑ z ∈ primaryDiskFinset U, (gaussLocalOrderSum v ps z : ℚ) * gaussRadialKernelQ R z
private lemma gaussConj_normSq (z : GaussInt) : gaussNormSq (gaussConj z) = gaussNormSq z := by unfold gaussNormSq gaussConj; ring
private lemma gaussPrimaryPart_normSq (w : GaussInt) : gaussNormSq (gaussPrimaryPart w) = gaussNormSq w := by
  by_cases hw : w = 0
  · subst hw; simp [gaussPrimaryPart]
  · have hdec := gaussPrimaryDecompose hw; have hns := congrArg gaussNormSq hdec.2.2; rw [gaussNormSq_mul, hdec.1, one_mul] at hns; exact hns
private lemma gaussPrimaryQ1_unit_eq_one {u w₁ w₂ : GaussInt}
    (hu : gaussNormSq u = 1) (hw₁ : gaussInPrimaryQ1 w₁) (hw₂ : gaussInPrimaryQ1 w₂) (heq : u * w₁ = w₂) : u = 1 := by
  rcases (gaussNormSq_eq_one_iff u).mp hu with rfl | rfl | rfl | rfl
  · rfl
  · exfalso; have hre := hw₂.1; rw [← heq] at hre; simp only [gauss_neg_re, one_mul, neg_mul] at hre; linarith [hw₁.1]
  · exfalso; have hre := hw₂.1; rw [← heq] at hre; simp only [gaussI, gauss_mul_re, zero_mul, one_mul, zero_sub] at hre; linarith [hw₁.2]
  · exfalso; have him := hw₂.2; rw [← heq] at him; simp only [gaussI, gauss_neg_im, gauss_mul_im, zero_mul, neg_mul, one_mul] at him; linarith [hw₁.1]
private lemma gaussUnit_mul_conj {u : GaussInt} (hu : gaussNormSq u = 1) : gaussConj u * u = 1 := by
  ext; (unfold gaussNormSq at hu; simp only [gauss_mul_re, gaussConj, gauss_one_re]; linarith); simp only [gauss_mul_im, gaussConj, gauss_one_im]; ring
private lemma gaussPrimaryPart_unit_mul {u w : GaussInt} (hu : gaussNormSq u = 1) (hw : gaussInPrimaryQ1 w) :
    gaussPrimaryPart (u * w) = w := by
  have hdec := gaussPrimaryDecompose (mul_ne_zero ((gaussNormSq_pos_iff u).mp (by linarith)) ((gaussNormSq_pos_iff w).mp (by unfold gaussNormSq; nlinarith [hw.1])))
  have hc_ns : gaussNormSq (gaussConj u * gaussPrimaryUnit (u * w)) = 1 := by rw [gaussNormSq_mul, gaussConj_normSq, hu, hdec.1, mul_one]
  have heq : (gaussConj u * gaussPrimaryUnit (u * w)) * gaussPrimaryPart (u * w) = w := by
    calc (gaussConj u * gaussPrimaryUnit (u * w)) * gaussPrimaryPart (u * w) = gaussConj u * (gaussPrimaryUnit (u * w) * gaussPrimaryPart (u * w)) := by ring
      _ = (gaussConj u * u) * w := by rw [hdec.2.2]; ring
      _ = w := by rw [gaussUnit_mul_conj hu, one_mul]
  rw [gaussPrimaryQ1_unit_eq_one hc_ns hdec.2.1 hw heq, one_mul] at heq; exact heq
private lemma gaussRadialKernelQ_scale {R : ℚ} {d z : GaussInt} (hd : (gaussNormSq d : ℚ) ≠ 0) :
    gaussRadialKernelQ R (gaussPrimaryPart (d * z)) = gaussRadialKernelQ (R / (gaussNormSq d : ℚ)) z := by
  unfold gaussRadialKernelQ; rw [gaussPrimaryPart_normSq, gaussNormSq_mul, Int.cast_mul]
  by_cases hR : R = 0
  · subst hR; simp
  · have h1 : 0 < ((gaussNormSq d : ℚ) * (gaussNormSq z : ℚ)) ^ 2 + R ^ 2 := by positivity
    have h2 : 0 < (gaussNormSq z : ℚ) ^ 2 + (R / (gaussNormSq d : ℚ)) ^ 2 := by positivity
    field_simp [hd, h1.ne', h2.ne']
private lemma bPulseGauss_eq_of_iff {d₁ d₂ α₁ α₂ : GaussInt} (h₁ : d₁ ≠ 0) (h₂ : d₂ ≠ 0) (hiff : d₁ ∣ α₁ ↔ d₂ ∣ α₂) :
    bPulseGauss d₁ α₁ = bPulseGauss d₂ α₂ := by
  rcases bPulseGauss_eq_zero_or_one h₁ (α := α₁) with h0 | h1
  · rw [h0, eq_comm, bPulseGauss_eq_zero_iff_not_dvd h₂]; exact fun h => (bPulseGauss_eq_zero_iff_not_dvd h₁).mp h0 (hiff.mpr h)
  · rw [h1, eq_comm, bPulseGauss_eq_one_iff_dvd h₂]; exact hiff.mp ((bPulseGauss_eq_one_iff_dvd h₁).mp h1)

private lemma bPulseGauss_unit_mul_left {u π α : GaussInt} (hu : gaussNormSq u = 1) (hπ : π ≠ 0) : bPulseGauss (u * π) α = bPulseGauss π α :=
  bPulseGauss_eq_of_iff (mul_ne_zero ((gaussNormSq_pos_iff u).mp (by linarith)) hπ) hπ
    ⟨fun ⟨q, hq⟩ => ⟨u * q, by rw [hq]; ring⟩, fun ⟨q, hq⟩ => ⟨gaussConj u * q, by rw [show (u * π) * (gaussConj u * q) = (gaussConj u * u) * (π * q) by ring, gaussUnit_mul_conj hu, one_mul, hq]⟩⟩

private lemma bPulseGauss_unit_mul_right (d : GaussInt) {u α : GaussInt} (hu : gaussNormSq u = 1) : bPulseGauss d (u * α) = bPulseGauss d α := by
  by_cases hd : d = 0
  · subst hd; unfold bPulseGauss bPulseℤ gaussNormSq; simp
  · exact bPulseGauss_eq_of_iff hd hd ⟨fun ⟨k, hk⟩ => ⟨gaussConj u * k, by calc α = (gaussConj u * u) * α := by rw [gaussUnit_mul_conj hu, one_mul]
      _ = d * (gaussConj u * k) := by rw [← mul_assoc, mul_assoc (gaussConj u), hk]; ring⟩, fun ⟨k, hk⟩ => ⟨u * k, by rw [hk]; ring⟩⟩

private lemma gaussLocalOrderSum_unit_mul_right (v : ℤ) (ps : List GaussInt) {u α : GaussInt} (hu : gaussNormSq u = 1) :
    gaussLocalOrderSum v ps (u * α) = gaussLocalOrderSum v ps α := by
  have hfold : ∀ (l : List (GaussInt × ℤ)) (init : ℤ), l.foldl (fun acc p => acc + p.2 * bPulseGauss p.1 (u * α)) init =
      l.foldl (fun acc p => acc + p.2 * bPulseGauss p.1 α) init := fun l => by
    induction l with | nil => intro _; rfl | cons p _ ih => intro _; simp only [List.foldl_cons, bPulseGauss_unit_mul_right p.1 hu]; exact ih _
  exact hfold (gaussStepList v ps) 0

private lemma gaussLocalOrderSum_mul_prime_of_not_mem (v : ℤ) {π : GaussInt} (hπ : isGaussPrimaryPrime π)
    {ps : List GaussInt} (hpw : ps.Pairwise (· ≠ ·)) (hpr : ∀ q ∈ ps, isGaussPrimaryPrime q) (hnm : π ∉ ps) (z : GaussInt) :
    gaussLocalOrderSum v ps (π * z) = gaussLocalOrderSum v ps z := by
  rw [gaussLocalOrderSum_eq_spec v hpw hpr (π * z), gaussLocalOrderSum_eq_spec v hpw hpr z]
  have hdvd_iff : ∀ q ∈ ps, ∀ y : GaussInt, q ∣ π * y ↔ q ∣ y := fun q hq y =>
    ⟨fun h => (gaussPrimaryPrime_dvd_mul (hpr q hq) h).elim (fun hqπ => False.elim (hnm ((hπ.2.2 q (hpr q hq).1 (hpr q hq).2.1 hqπ) ▸ hq))) id, fun h => dvd_mul_of_dvd_right h π⟩
  have hsq_iff : ∀ q ∈ ps, q * q ∣ π * z ↔ q * q ∣ z := fun q hq => ⟨fun h => by
    have hq_ne : q ≠ 0 := (gaussNormSq_pos_iff q).mp (by linarith [(hpr q hq).2.1])
    obtain ⟨k, hk⟩ := (hdvd_iff q hq z).mp (dvd_trans (dvd_mul_left q q) h); obtain ⟨m, hm⟩ := h
    have hqm : q ∣ π * k := ⟨m, mul_left_cancel₀ hq_ne (calc q * (π * k) = π * (q * k) := by ring
      _ = π * z := by rw [← hk]
      _ = (q * q) * m := hm
      _ = q * (q * m) := by ring)⟩
    obtain ⟨r, hr⟩ := (hdvd_iff q hq k).mp hqm; exact ⟨r, by rw [hk, hr]; ring⟩, fun h => dvd_mul_of_dvd_right h π⟩
  have hbp : ∀ q ∈ ps, bPulseGauss q (π * z) = bPulseGauss q z := fun q hq =>
    bPulseGauss_eq_of_iff ((gaussNormSq_pos_iff q).mp (by linarith [(hpr q hq).2.1])) ((gaussNormSq_pos_iff q).mp (by linarith [(hpr q hq).2.1])) (hdvd_iff q hq z)
  have hex_iff : (∃ q ∈ ps, q * q ∣ π * z) ↔ (∃ q ∈ ps, q * q ∣ z) := exists_congr fun q => and_congr_right fun hq => hsq_iff q hq
  rw [List.map_congr_left fun q hq => by rw [hbp q hq]]
  by_cases hex : ∃ q ∈ ps, q * q ∣ z
  · rw [ite_eq_left (hex_iff.mpr hex), ite_eq_left hex]
  · rw [ite_eq_right (fun h => hex (hex_iff.mp h)), ite_eq_right hex]

private lemma gaussLocalOrderSum_cons (v : ℤ) {π : GaussInt} (hπ : isGaussPrimaryPrime π)
    {ps : List GaussInt} (hpw : ps.Pairwise (· ≠ ·)) (hpr : ∀ q ∈ ps, isGaussPrimaryPrime q) (hnm : π ∉ ps) (z : GaussInt) :
    gaussLocalOrderSum v (π :: ps) z = gaussLocalOrderSum v ps z +
      (v - 1) * (bPulseGauss π z * gaussLocalOrderSum v ps z) - v * (bPulseGauss (π * π) z * gaussLocalOrderSum v ps z) := by
  have hπ_ne : π ≠ 0 := (gaussNormSq_pos_iff π).mp (by linarith [hπ.2.1])
  rw [gaussLocalOrderSum_eq_spec v (List.pairwise_cons.mpr ⟨fun q hq heq => hnm (by rw [heq]; exact hq), hpw⟩)
      (fun q hq => (List.mem_cons.mp hq).elim (fun h => h ▸ hπ) (hpr q)) z, gaussLocalOrderSum_eq_spec v hpw hpr z]
  by_cases hsq : π * π ∣ z
  · rw [ite_eq_left (⟨π, List.mem_cons_self, hsq⟩ : ∃ q ∈ π :: ps, q * q ∣ z),
      (bPulseGauss_eq_one_iff_dvd hπ_ne).mpr (dvd_trans (dvd_mul_left π π) hsq), (bPulseGauss_eq_one_iff_dvd (mul_ne_zero hπ_ne hπ_ne)).mpr hsq]; ring
  · have hbp2 := (bPulseGauss_eq_zero_iff_not_dvd (mul_ne_zero hπ_ne hπ_ne)).mpr hsq
    by_cases hex : ∃ q ∈ ps, q * q ∣ z
    · rcases hex with ⟨q, hq, hqd⟩; rw [ite_eq_left ⟨q, List.mem_cons_of_mem π hq, hqd⟩, ite_eq_left ⟨q, hq, hqd⟩]; ring
    · have hex' : ¬ ∃ q ∈ π :: ps, q * q ∣ z := fun ⟨q, hm, hqd⟩ => (List.mem_cons.mp hm).elim (fun h => hsq (h ▸ hqd)) (fun h => hex ⟨q, h, hqd⟩)
      rw [ite_eq_right hex', ite_eq_right hex]; simp only [List.map_cons, List.sum_cons]
      by_cases hdvd : π ∣ z
      · rw [(bPulseGauss_eq_one_iff_dvd hπ_ne).mpr hdvd, ite_eq_left rfl, hbp2, pow_add, pow_one]; ring
      · rw [(bPulseGauss_eq_zero_iff_not_dvd hπ_ne).mpr hdvd, ite_eq_right (by norm_num), hbp2, zero_add]; ring

private lemma primaryDiskFinset_mul_sum {d : GaussInt} (hd : 1 ≤ gaussNormSq d) (U : ℕ) (f : GaussInt → ℚ) :
    ∑ z ∈ (primaryDiskFinset U).filter (fun w => d ∣ w), f z = ∑ z ∈ primaryDiskFinset (U / (gaussNormSq d).toNat), f (gaussPrimaryPart (d * z)) := by
  have hd_pos : 0 < gaussNormSq d := by linarith
  have hd_ne : d ≠ 0 := (gaussNormSq_pos_iff d).mp hd_pos
  set Nd : ℕ := (gaussNormSq d).toNat; have hNd_cast : (Nd : ℤ) = gaussNormSq d := Int.toNat_of_nonneg hd_pos.le
  have hNd_pos : 0 < Nd := by exact_mod_cast (hNd_cast ▸ hd_pos)
  refine (Finset.sum_bij (fun z _ => gaussPrimaryPart (d * z)) ?_ ?_ ?_ (fun _ _ => rfl)).symm
  · intro z hz; rw [mem_primaryDiskFinset_iff] at hz
    have hdec := gaussPrimaryDecompose (mul_ne_zero hd_ne ((gaussNormSq_pos_iff z).mp (by unfold gaussNormSq; nlinarith [hz.1.1])))
    have hle_nat : (gaussNormSq z).toNat ≤ U / Nd := Int.ofNat_le.mp (by rw [Int.toNat_of_nonneg (gaussNormSq_nonneg z)]; exact hz.2)
    have hns_le : gaussNormSq (gaussPrimaryPart (d * z)) ≤ (U : ℤ) := by
      rw [gaussPrimaryPart_normSq, gaussNormSq_mul, ← hNd_cast, ← Int.toNat_of_nonneg (gaussNormSq_nonneg z), ← Nat.cast_mul]
      exact_mod_cast (by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hNd_pos).mp hle_nat : Nd * (gaussNormSq z).toNat ≤ U)
    exact Finset.mem_filter.mpr ⟨mem_primaryDiskFinset_iff.mpr ⟨hdec.2.1, hns_le⟩, ⟨gaussConj (gaussPrimaryUnit (d * z)) * z, by unfold gaussPrimaryPart; ring⟩⟩
  · intro z₁ hz₁ z₂ hz₂ heq; rw [mem_primaryDiskFinset_iff] at hz₁ hz₂
    have hdec₁ := gaussPrimaryDecompose (mul_ne_zero hd_ne ((gaussNormSq_pos_iff z₁).mp (by unfold gaussNormSq; nlinarith [hz₁.1.1])))
    have hdec₂ := gaussPrimaryDecompose (mul_ne_zero hd_ne ((gaussNormSq_pos_iff z₂).mp (by unfold gaussNormSq; nlinarith [hz₂.1.1])))
    have hdz_eq : d * z₁ = gaussPrimaryUnit (d * z₁) * gaussPrimaryPart (d * z₂) := by
      calc d * z₁ = gaussPrimaryUnit (d * z₁) * gaussPrimaryPart (d * z₁) := hdec₁.2.2.symm
        _ = gaussPrimaryUnit (d * z₁) * gaussPrimaryPart (d * z₂) := by rw [heq]
    set u := gaussPrimaryUnit (d * z₁) * gaussConj (gaussPrimaryUnit (d * z₂))
    have hu_ns : gaussNormSq u = 1 := by rw [gaussNormSq_mul, hdec₁.1, gaussConj_normSq, hdec₂.1, mul_one]
    have hz_eq : u * z₂ = z₁ := mul_left_cancel₀ hd_ne (by rw [hdz_eq]; dsimp only [u]; unfold gaussPrimaryPart; ring)
    rw [gaussPrimaryQ1_unit_eq_one hu_ns hz₂.1 hz₁.1 hz_eq, one_mul] at hz_eq; exact hz_eq.symm
  · intro w hw; rw [Finset.mem_filter, mem_primaryDiskFinset_iff] at hw; rcases hw with ⟨⟨hwQ, hwU⟩, ⟨c, hwc⟩⟩
    have hc_ne : c ≠ 0 := fun h0 => ((gaussNormSq_pos_iff w).mp (by unfold gaussNormSq; nlinarith [hwQ.1])) (by rw [hwc, h0, mul_zero])
    have hdec := gaussPrimaryDecompose hc_ne; set z := gaussPrimaryPart c
    have hdz_le : Nd * (gaussNormSq z).toNat ≤ U := Int.ofNat_le.mp (by rw [Nat.cast_mul, hNd_cast, gaussPrimaryPart_normSq, Int.toNat_of_nonneg (gaussNormSq_nonneg c), ← gaussNormSq_mul, ← hwc]; exact hwU)
    have hconj_ns : gaussNormSq (gaussConj (gaussPrimaryUnit c)) = 1 := by rw [gaussConj_normSq, hdec.1]
    refine ⟨z, mem_primaryDiskFinset_iff.mpr ⟨hdec.2.1, by rw [← Int.toNat_of_nonneg (gaussNormSq_nonneg z)]; exact Int.ofNat_le.mpr ((Nat.le_div_iff_mul_le hNd_pos).mpr (by rw [mul_comm]; exact hdz_le))⟩, ?_⟩
    rw [show d * z = gaussConj (gaussPrimaryUnit c) * w by (rw [hwc]; dsimp only [z]; unfold gaussPrimaryPart; ring), gaussPrimaryPart_unit_mul hconj_ns hwQ]

/-- **Exact `ℚ` Clipped 3-Scale Single-Prime Trace Transfer:**
    `T_{S ∪ {π}, U}(R) = T_{S, U}(R) + (v - 1) T_{S, U/N(π)}(R/N(π)) - v T_{S, U/N(π)²}(R/N(π)²)`. -/
theorem gaussLocalOrderTraceQ_prime_step_transfer (v : ℤ) {π : GaussInt}
    (hπ : isGaussPrimaryPrime π) {ps : List GaussInt} (hpw : ps.Pairwise (· ≠ ·))
    (hpr : ∀ q ∈ ps, isGaussPrimaryPrime q) (hnm : π ∉ ps) (U : ℕ) (R : ℚ) :
    gaussLocalOrderTraceQ v (π :: ps) U R = gaussLocalOrderTraceQ v ps U R +
      ((v - 1 : ℤ) : ℚ) * gaussLocalOrderTraceQ v ps (U / (gaussNormSq π).toNat) (R / (gaussNormSq π : ℚ)) -
      (v : ℚ) * gaussLocalOrderTraceQ v ps (U / ((gaussNormSq π).toNat ^ 2)) (R / (gaussNormSq π : ℚ) ^ 2) := by
  have hπ_pos : 0 < gaussNormSq π := by linarith [hπ.2.1]
  have hπ_ne : π ≠ 0 := (gaussNormSq_pos_iff π).mp hπ_pos
  have hπQ_ne : (gaussNormSq π : ℚ) ≠ 0 := by exact_mod_cast hπ_pos.ne'
  have hπ2_ne : (gaussNormSq (π * π) : ℚ) ≠ 0 := by rw [gaussNormSq_mul]; positivity
  have hterm : ∀ z : GaussInt, (gaussLocalOrderSum v (π :: ps) z : ℚ) * gaussRadialKernelQ R z = (gaussLocalOrderSum v ps z : ℚ) * gaussRadialKernelQ R z +
      ((v - 1 : ℤ) : ℚ) * ((bPulseGauss π z : ℚ) * ((gaussLocalOrderSum v ps z : ℚ) * gaussRadialKernelQ R z)) -
      (v : ℚ) * ((bPulseGauss (π * π) z : ℚ) * ((gaussLocalOrderSum v ps z : ℚ) * gaussRadialKernelQ R z)) := fun z => by
    have hc := congrArg (Int.cast : ℤ → ℚ) (gaussLocalOrderSum_cons v hπ hpw hpr hnm z); push_cast at hc ⊢; rw [hc]; ring
  have hfilt : ∀ d : GaussInt, d ≠ 0 → ∑ z ∈ primaryDiskFinset U, (bPulseGauss d z : ℚ) * ((gaussLocalOrderSum v ps z : ℚ) * gaussRadialKernelQ R z) =
      ∑ z ∈ (primaryDiskFinset U).filter (fun z => d ∣ z), ((gaussLocalOrderSum v ps z : ℚ) * gaussRadialKernelQ R z) := fun d hd => by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun z _ => ?_
    rcases bPulseGauss_eq_zero_or_one hd (α := z) with h0 | h1
    · rw [h0, ite_eq_right (fun h => by rw [(bPulseGauss_eq_one_iff_dvd hd).mpr h] at h0; norm_num at h0)]; norm_num
    · rw [h1, ite_eq_left ((bPulseGauss_eq_one_iff_dvd hd).mp h1)]; norm_num
  have hloc_unit : ∀ d z : GaussInt, gaussLocalOrderSum v ps (gaussPrimaryPart (d * z)) = gaussLocalOrderSum v ps (d * z) := fun d z => by
    by_cases hdz : d * z = 0
    · rw [hdz]; simp [gaussPrimaryPart]
    · have hdec := gaussPrimaryDecompose hdz
      rw [show gaussPrimaryPart (d * z) = gaussConj (gaussPrimaryUnit (d * z)) * (d * z) by unfold gaussPrimaryPart; rfl]
      exact gaussLocalOrderSum_unit_mul_right v ps (by rw [gaussConj_normSq, hdec.1])
  have hpi_sum : ∑ z ∈ primaryDiskFinset U, (bPulseGauss π z : ℚ) * ((gaussLocalOrderSum v ps z : ℚ) * gaussRadialKernelQ R z) =
      gaussLocalOrderTraceQ v ps (U / (gaussNormSq π).toNat) (R / (gaussNormSq π : ℚ)) := by
    rw [hfilt π hπ_ne, primaryDiskFinset_mul_sum (by linarith [hπ.2.1]) U]; refine Finset.sum_congr rfl fun z _ => ?_
    rw [hloc_unit π z, gaussLocalOrderSum_mul_prime_of_not_mem v hπ hpw hpr hnm z, gaussRadialKernelQ_scale hπQ_ne]
  have hpi2_sum : ∑ z ∈ primaryDiskFinset U, (bPulseGauss (π * π) z : ℚ) * ((gaussLocalOrderSum v ps z : ℚ) * gaussRadialKernelQ R z) =
      gaussLocalOrderTraceQ v ps (U / ((gaussNormSq π).toNat ^ 2)) (R / (gaussNormSq π : ℚ) ^ 2) := by
    rw [hfilt (π * π) (mul_ne_zero hπ_ne hπ_ne), primaryDiskFinset_mul_sum (by rw [gaussNormSq_mul]; nlinarith [hπ.2.1]) U,
      show (gaussNormSq (π * π)).toNat = (gaussNormSq π).toNat ^ 2 by (rw [gaussNormSq_mul, Int.toNat_mul hπ_pos.le hπ_pos.le, sq])]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [hloc_unit (π * π) z, gaussRadialKernelQ_scale hπ2_ne,
      show (gaussNormSq (π * π) : ℚ) = (gaussNormSq π : ℚ) ^ 2 by rw [gaussNormSq_mul, Int.cast_mul, sq],
      show (π * π) * z = π * (π * z) by ring, gaussLocalOrderSum_mul_prime_of_not_mem v hπ hpw hpr hnm (π * z),
      gaussLocalOrderSum_mul_prime_of_not_mem v hπ hpw hpr hnm z]
  have hlhs : gaussLocalOrderTraceQ v (π :: ps) U R = ∑ z ∈ primaryDiskFinset U, (gaussLocalOrderSum v (π :: ps) z : ℚ) * gaussRadialKernelQ R z := rfl
  rw [hlhs]; simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hpi_sum, hpi2_sum]; rfl

private lemma prime_11_12_21_30_spec : isGaussPrimaryPrime ⟨1, 1⟩ ∧ isGaussPrimaryPrime ⟨1, 2⟩ ∧ isGaussPrimaryPrime ⟨2, 1⟩ ∧ isGaussPrimaryPrime ⟨3, 0⟩ := by
  have hz2 : (0 : ℤ) ≤ 2 := (by exact Int.natCast_nonneg 2 : (0 : ℤ) ≤ 2)
  have hz3 : (0 : ℤ) ≤ 3 := (by exact Int.natCast_nonneg 3 : (0 : ℤ) ≤ 3)
  have hz4 : (0 : ℤ) ≤ 4 := (by exact Int.natCast_nonneg 4 : (0 : ℤ) ≤ 4)
  have hsq4 : ∀ x : ℤ, 2 ≤ x → 4 ≤ x * x := fun x hx => Int.mul_le_mul hx hx hz2 (Int.le_trans hz2 hx)
  have hle1_pos : ∀ x : ℤ, 0 ≤ x → x * x ≤ 3 → x = 0 ∨ x = 1 := fun x hx0 hx3 => by
    rcases Int.lt_or_eq_of_le hx0 with hxpos | hxzero
    · have hx1 : 1 ≤ x := by have h := Int.add_one_le_of_lt hxpos; rwa [show (0 : ℤ) + 1 = 1 by rfl] at h
      rcases Int.lt_or_eq_of_le hx1 with hxgt | hxone
      · have hx2 : 2 ≤ x := by have h := Int.add_one_le_of_lt hxgt; rwa [show (1 : ℤ) + 1 = 2 by rfl] at h
        have hc := Int.le_trans (hsq4 x hx2) hx3
        cases hc
      · exact Or.inr hxone.symm
    · exact Or.inl hxzero.symm
  have hnorm2 : ∀ δ : GaussInt, gaussInPrimaryQ1 δ → gaussNormSq δ = 2 → δ = ⟨1, 1⟩ := fun δ hQ hns => by
    unfold gaussNormSq at hns
    have him_nn : 0 ≤ δ.im * δ.im := Int.mul_nonneg hQ.2 hQ.2
    have hre_le3 : δ.re * δ.re ≤ 3 := by
      have ha := Int.add_le_add_left him_nn (δ.re * δ.re)
      rw [Int.add_zero, hns] at ha
      exact Int.le_trans ha (by exact Int.ofNat_le.mpr (Nat.le_succ 2))
    have hre1 : δ.re = 1 := by
      rcases hle1_pos δ.re (Int.le_of_lt hQ.1) hre_le3 with h0 | h1
      · exact False.elim (Int.lt_irrefl 0 (h0 ▸ hQ.1))
      · exact h1
    have him_sq : δ.im * δ.im = 1 := by
      rw [hre1] at hns
      have h := congrArg (· - 1) hns
      rwa [show (1 : ℤ) * 1 + δ.im * δ.im - 1 = δ.im * δ.im by ring, show (2 : ℤ) - 1 = 1 by rfl] at h
    have him1 : δ.im = 1 := by
      rcases hle1_pos δ.im hQ.2 (by rw [him_sq]; exact (by exact Int.ofNat_le.mpr (Nat.le_trans (Nat.le_succ 1) (Nat.le_succ 2)))) with h0 | h1
      · rw [h0] at him_sq; cases him_sq
      · exact h1
    ext <;> [exact hre1; exact him1]
  have hnorm3_abs : ∀ δ : GaussInt, gaussInPrimaryQ1 δ → gaussNormSq δ ≠ 3 := fun δ hQ hns => by
    unfold gaussNormSq at hns
    have hre_le3 : δ.re * δ.re ≤ 3 := by
      have ha := Int.add_le_add_left (Int.mul_nonneg hQ.2 hQ.2) (δ.re * δ.re)
      rwa [Int.add_zero, hns] at ha
    have hre1 : δ.re = 1 := by
      rcases hle1_pos δ.re (Int.le_of_lt hQ.1) hre_le3 with h0 | h1
      · exact False.elim (Int.lt_irrefl 0 (h0 ▸ hQ.1))
      · exact h1
    have him_sq : δ.im * δ.im = 2 := by
      rw [hre1] at hns
      have h := congrArg (· - 1) hns
      rwa [show (1 : ℤ) * 1 + δ.im * δ.im - 1 = δ.im * δ.im by ring, show (3 : ℤ) - 1 = 2 by rfl] at h
    rcases hle1_pos δ.im hQ.2 (by rw [him_sq]; exact (by exact Int.ofNat_le.mpr (Nat.le_succ 2))) with h0 | h1
    · rw [h0] at him_sq; cases him_sq
    · rw [h1] at him_sq; cases him_sq
  have h11_ne : (⟨1, 1⟩ : GaussInt) ≠ 0 := fun h => by cases (congrArg GaussInt.re h)
  have hp11 : isGaussPrimaryPrime ⟨1, 1⟩ :=
    (gaussPrime_iff_squareCutoff (α := ⟨1, 1⟩) ⟨Int.ofNat_lt.mpr (Nat.succ_pos 0), Int.natCast_nonneg 1⟩ (Int.le_refl 2)).mpr
      (fun δ _ hδ2 hsq => by
        have hc := Int.le_trans (hsq4 (gaussNormSq δ) hδ2) hsq
        cases hc)
  have hp12 : isGaussPrimaryPrime ⟨1, 2⟩ :=
    (gaussPrime_iff_squareCutoff (α := ⟨1, 2⟩) ⟨Int.ofNat_lt.mpr (Nat.succ_pos 0), Int.natCast_nonneg 2⟩ (by exact Int.ofNat_le.mpr (Nat.le_add_right 2 3))).mpr
      (fun δ hQ hδ2 hsq hdvd => by
        have hδeq2 : gaussNormSq δ = 2 := by
          rcases Int.le_total (gaussNormSq δ) 2 with hle2 | hge2
          · exact Int.le_antisymm hle2 hδ2
          · rcases Int.lt_or_eq_of_le hge2 with hgt2 | h2eq
            · have h3 : 3 ≤ gaussNormSq δ := by have h := Int.add_one_le_of_lt hgt2; rwa [show (2 : ℤ) + 1 = 3 by rfl] at h
              have hc := Int.le_trans (Int.mul_le_mul h3 h3 hz3 (Int.le_trans hz3 h3)) hsq
              cases hc
            · exact h2eq.symm
        have h11_dvd : (⟨1, 1⟩ : GaussInt) ∣ ⟨1, 2⟩ := (hnorm2 δ hQ hδeq2) ▸ hdvd
        have hb1 := (bPulseGauss_eq_one_iff_dvd h11_ne).mpr h11_dvd
        cases hb1)
  have hp21 : isGaussPrimaryPrime ⟨2, 1⟩ :=
    (gaussPrime_iff_squareCutoff (α := ⟨2, 1⟩) ⟨Int.ofNat_lt.mpr (Nat.succ_pos 1), Int.natCast_nonneg 1⟩ (by exact Int.ofNat_le.mpr (Nat.le_add_right 2 3))).mpr
      (fun δ hQ hδ2 hsq hdvd => by
        have hδeq2 : gaussNormSq δ = 2 := by
          rcases Int.le_total (gaussNormSq δ) 2 with hle2 | hge2
          · exact Int.le_antisymm hle2 hδ2
          · rcases Int.lt_or_eq_of_le hge2 with hgt2 | h2eq
            · have h3 : 3 ≤ gaussNormSq δ := by have h := Int.add_one_le_of_lt hgt2; rwa [show (2 : ℤ) + 1 = 3 by rfl] at h
              have hc := Int.le_trans (Int.mul_le_mul h3 h3 hz3 (Int.le_trans hz3 h3)) hsq
              cases hc
            · exact h2eq.symm
        have h11_dvd : (⟨1, 1⟩ : GaussInt) ∣ ⟨2, 1⟩ := (hnorm2 δ hQ hδeq2) ▸ hdvd
        have hb1 := (bPulseGauss_eq_one_iff_dvd h11_ne).mpr h11_dvd
        cases hb1)
  have hp30 : isGaussPrimaryPrime ⟨3, 0⟩ :=
    (gaussPrime_iff_squareCutoff (α := ⟨3, 0⟩) ⟨Int.ofNat_lt.mpr (Nat.succ_pos 2), Int.natCast_nonneg 0⟩ (by exact Int.ofNat_le.mpr (Nat.le_add_right 2 7))).mpr
      (fun δ hQ hδ2 hsq hdvd => by
        have hδeq2 : gaussNormSq δ = 2 := by
          rcases Int.le_total (gaussNormSq δ) 2 with hle2 | hge2
          · exact Int.le_antisymm hle2 hδ2
          · rcases Int.lt_or_eq_of_le hge2 with hgt2 | h2eq
            · have h3 : 3 ≤ gaussNormSq δ := by have h := Int.add_one_le_of_lt hgt2; rwa [show (2 : ℤ) + 1 = 3 by rfl] at h
              rcases Int.lt_or_eq_of_le h3 with hgt3 | h3eq
              · have h4 : 4 ≤ gaussNormSq δ := by have h := Int.add_one_le_of_lt hgt3; rwa [show (3 : ℤ) + 1 = 4 by rfl] at h
                have hc := Int.le_trans (Int.mul_le_mul h4 h4 hz4 (Int.le_trans hz4 h4)) hsq
                cases hc
              · exact False.elim (hnorm3_abs δ hQ h3eq.symm)
            · exact h2eq.symm
        have h11_dvd : (⟨1, 1⟩ : GaussInt) ∣ ⟨3, 0⟩ := (hnorm2 δ hQ hδeq2) ▸ hdvd
        have hb1 := (bPulseGauss_eq_one_iff_dvd h11_ne).mpr h11_dvd
        cases hb1)
  exact ⟨hp11, hp12, hp21, hp30⟩

private lemma pw_11_12 : ([⟨1, 1⟩, ⟨1, 2⟩] : List GaussInt).Pairwise (· ≠ ·) := List.pairwise_cons.mpr
  ⟨fun p hp h0 => by (rw [List.mem_singleton.mp hp] at h0; cases (congrArg GaussInt.im h0)), List.pairwise_singleton _ _⟩

/-- `C4_v2`/`C4_v4` concrete instantiation at `U = 500`, `R = 4`, `π = ⟨2, 1⟩`. -/
theorem v4_clipped_transfer_500_witness (v : ℤ) :
    gaussNormSq ⟨2, 1⟩ = 5 ∧ (500 / (gaussNormSq ⟨2, 1⟩).toNat = 100) ∧ (500 / ((gaussNormSq ⟨2, 1⟩).toNat ^ 2) = 20) ∧
    ((4 : ℚ) / (gaussNormSq ⟨2, 1⟩ : ℚ) = 4 / 5) ∧ ((4 : ℚ) / (gaussNormSq ⟨2, 1⟩ : ℚ) ^ 2 = 4 / 25) ∧
    gaussLocalOrderTraceQ v [⟨2, 1⟩, ⟨1, 1⟩, ⟨1, 2⟩] 500 4 = gaussLocalOrderTraceQ v [⟨1, 1⟩, ⟨1, 2⟩] 500 4 +
      ((v - 1 : ℤ) : ℚ) * gaussLocalOrderTraceQ v [⟨1, 1⟩, ⟨1, 2⟩] 100 (4 / 5) - (v : ℚ) * gaussLocalOrderTraceQ v [⟨1, 1⟩, ⟨1, 2⟩] 20 (4 / 25) := by
  have hpr := prime_11_12_21_30_spec; have hns : gaussNormSq ⟨2, 1⟩ = 5 := by unfold gaussNormSq; norm_num
  have htr := gaussLocalOrderTraceQ_prime_step_transfer v hpr.2.2.1 pw_11_12
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl; exact hpr.1; exact hpr.2.1)
    (fun hm => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with h | h <;> exact absurd (congrArg GaussInt.re h) (by norm_num)) 500 4
  rw [hns] at htr; refine ⟨hns, by rw [hns]; norm_num, by rw [hns]; norm_num, by rw [hns]; norm_num, by rw [hns]; norm_num, by simpa [show (4 : ℚ) / 5 ^ 2 = 4 / 25 by norm_num] using htr⟩

private lemma v4_guard_8_trace_eq (v : ℤ) (U : ℕ) (R : ℚ) :
    gaussLocalOrderTraceQ v [⟨1, 1⟩, ⟨1, 2⟩] U R = gaussLocalOrderTraceQ v [⟨1, 1⟩, ⟨2, 1⟩] U R := by
  have hpr := prime_11_12_21_30_spec
  have hpwB : ([⟨1, 1⟩, ⟨2, 1⟩] : List GaussInt).Pairwise (· ≠ ·) := List.pairwise_cons.mpr ⟨fun p hp h0 => by (rw [List.mem_singleton.mp hp] at h0; exact absurd (congrArg GaussInt.re h0) (by norm_num)), List.pairwise_singleton _ _⟩
  have hprA : ∀ q ∈ ([⟨1, 1⟩, ⟨1, 2⟩] : List GaussInt), isGaussPrimaryPrime q := fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl; exact hpr.1; exact hpr.2.1
  have hprB : ∀ q ∈ ([⟨1, 1⟩, ⟨2, 1⟩] : List GaussInt), isGaussPrimaryPrime q := fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl; exact hpr.1; exact hpr.2.2.1
  have hcz : ∀ z : GaussInt, gaussInPrimaryQ1 z → gaussConj z ≠ 0 := fun z hz h => ((gaussNormSq_pos_iff z).mp (by unfold gaussNormSq; nlinarith [hz.1])) (by rw [← gaussConj_involutive z, h]; ext <;> simp [gaussConj])
  have hinv : ∀ {z : GaussInt}, gaussInPrimaryQ1 z → gaussPrimaryPart (gaussConj (gaussPrimaryPart (gaussConj z))) = z := fun {z} hz => by
    have hdec := gaussPrimaryDecompose (hcz z hz)
    have hcw : gaussConj (gaussPrimaryPart (gaussConj z)) = gaussPrimaryUnit (gaussConj z) * z := by
      have h1 := congrArg gaussConj hdec.2.2; rw [gaussConj_mul, gaussConj_involutive] at h1
      calc gaussConj (gaussPrimaryPart (gaussConj z)) = (gaussPrimaryUnit (gaussConj z) * gaussConj (gaussPrimaryUnit (gaussConj z))) * gaussConj (gaussPrimaryPart (gaussConj z)) := by rw [mul_comm (gaussPrimaryUnit _), gaussUnit_mul_conj hdec.1, one_mul]
        _ = gaussPrimaryUnit (gaussConj z) * (gaussConj (gaussPrimaryUnit (gaussConj z)) * gaussConj (gaussPrimaryPart (gaussConj z))) := by ring
        _ = gaussPrimaryUnit (gaussConj z) * z := by rw [h1]
    rw [hcw, gaussPrimaryPart_unit_mul hdec.1 hz]
  unfold gaussLocalOrderTraceQ; refine Finset.sum_bij (fun z _ => gaussPrimaryPart (gaussConj z)) ?_ ?_ ?_ ?_
  · intro z hz; rw [mem_primaryDiskFinset_iff] at hz; exact mem_primaryDiskFinset_iff.mpr ⟨(gaussPrimaryDecompose (hcz z hz.1)).2.1, by rw [gaussPrimaryPart_normSq, gaussConj_normSq]; exact hz.2⟩
  · intro z₁ hz₁ z₂ hz₂ heq; rw [mem_primaryDiskFinset_iff] at hz₁ hz₂; have h1 := congrArg (fun w => gaussPrimaryPart (gaussConj w)) heq; rwa [hinv hz₁.1, hinv hz₂.1] at h1
  · intro w hw; rw [mem_primaryDiskFinset_iff] at hw; exact ⟨gaussPrimaryPart (gaussConj w), mem_primaryDiskFinset_iff.mpr ⟨(gaussPrimaryDecompose (hcz w hw.1)).2.1, by rw [gaussPrimaryPart_normSq, gaussConj_normSq]; exact hw.2⟩, hinv hw.1⟩
  · intro z hz; rw [mem_primaryDiskFinset_iff] at hz; have hdec := gaussPrimaryDecompose (hcz z hz.1)
    have hker : gaussRadialKernelQ R (gaussPrimaryPart (gaussConj z)) = gaussRadialKernelQ R z := by unfold gaussRadialKernelQ; rw [gaussPrimaryPart_normSq, gaussConj_normSq]
    have hwt : gaussLocalOrderSum v [⟨1, 1⟩, ⟨2, 1⟩] (gaussPrimaryPart (gaussConj z)) = gaussLocalOrderSum v [⟨1, 1⟩, ⟨1, 2⟩] z := by
      change gaussLocalOrderSum v [⟨1, 1⟩, ⟨2, 1⟩] (gaussConj (gaussPrimaryUnit (gaussConj z)) * gaussConj z) = _
      rw [gaussLocalOrderSum_unit_mul_right v [⟨1, 1⟩, ⟨2, 1⟩] (by rw [gaussConj_normSq]; exact hdec.1), gaussLocalOrderSum_eq_spec v hpwB hprB (gaussConj z), gaussLocalOrderSum_eq_spec v pw_11_12 hprA z]
      have h11_c : gaussConj (⟨1, 1⟩ : GaussInt) = (-gaussI) * ⟨1, 1⟩ := by ext <;> simp [gaussConj, gaussI]
      have h21_c : gaussConj (⟨2, 1⟩ : GaussInt) = (-gaussI) * ⟨1, 2⟩ := by ext <;> simp [gaussConj, gaussI]
      have huni : gaussNormSq (-gaussI) = 1 := by unfold gaussNormSq gaussI; norm_num
      have hbp11 : bPulseGauss ⟨1, 1⟩ (gaussConj z) = bPulseGauss ⟨1, 1⟩ z := by rw [← bPulseGauss_conj_symm ⟨1, 1⟩ (gaussConj z), gaussConj_involutive, h11_c, bPulseGauss_unit_mul_left huni (fun h => by have := congrArg GaussInt.re h; norm_num at this)]
      have hbp21 : bPulseGauss ⟨2, 1⟩ (gaussConj z) = bPulseGauss ⟨1, 2⟩ z := by rw [← bPulseGauss_conj_symm ⟨2, 1⟩ (gaussConj z), gaussConj_involutive, h21_c, bPulseGauss_unit_mul_left huni (fun h => by have := congrArg GaussInt.re h; norm_num at this)]
      have hsq_c : ∀ π₁ π₂ : GaussInt, gaussConj π₁ = (-gaussI) * π₂ → (π₁ * π₁ ∣ gaussConj z ↔ π₂ * π₂ ∣ z) := fun π₁ π₂ heq => by
        have h1 : π₁ * π₁ ∣ gaussConj z ↔ gaussConj π₁ * gaussConj π₁ ∣ z := by rw [← gaussConj_mul]; exact ⟨fun ⟨q, hq⟩ => ⟨gaussConj q, by rw [← gaussConj_involutive z, hq, gaussConj_mul]⟩, fun ⟨q, hq⟩ => ⟨gaussConj q, by rw [← gaussConj_involutive (π₁ * π₁), ← gaussConj_mul, ← hq]⟩⟩
        rw [h1, heq, show (-gaussI) * π₂ * ((-gaussI) * π₂) = -(π₂ * π₂) by (rw [show (-gaussI) * π₂ * ((-gaussI) * π₂) = (gaussI * gaussI) * (π₂ * π₂) by ring, gaussI_sq]; ring)]
        exact ⟨fun ⟨q, hq⟩ => ⟨-q, by linear_combination hq⟩, fun ⟨q, hq⟩ => ⟨-q, by linear_combination hq⟩⟩
      have hsq_iff : (∃ π ∈ ([⟨1, 1⟩, ⟨2, 1⟩] : List GaussInt), π * π ∣ gaussConj z) ↔ (∃ π ∈ ([⟨1, 1⟩, ⟨1, 2⟩] : List GaussInt), π * π ∣ z) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]; rw [hsq_c ⟨1, 1⟩ ⟨1, 1⟩ h11_c, hsq_c ⟨2, 1⟩ ⟨1, 2⟩ h21_c]
      rw [show ([⟨1, 1⟩, ⟨2, 1⟩].map (fun π => if bPulseGauss π (gaussConj z) = 1 then 1 else 0)).sum = ([⟨1, 1⟩, ⟨1, 2⟩].map (fun π => if bPulseGauss π z = 1 then 1 else 0)).sum by (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hbp11, hbp21])]
      by_cases hex : ∃ π ∈ ([⟨1, 1⟩, ⟨1, 2⟩] : List GaussInt), π * π ∣ z
      · rw [ite_eq_left (hsq_iff.mpr hex), ite_eq_left hex]
      · rw [ite_eq_right (fun h => hex (hsq_iff.mp h)), ite_eq_right hex]
    rw [hwt, hker]

private lemma v4_guard_8_mem : (⟨2, 1⟩ : GaussInt) ∈ primaryDiskFinset 500 ∧ (⟨1, 2⟩ : GaussInt) ∈ primaryDiskFinset 500 := by
  refine ⟨?_, ?_⟩ <;> (rw [mem_primaryDiskFinset_iff (U := 500)]; exact ⟨⟨by norm_num, by norm_num⟩, by unfold gaussNormSq; norm_num⟩)

/-- **`V4-GUARD-8` (Conjugate Split-Source Radial Blindness):** -/
theorem v4_guard_8_conjugate_split_radial_blindness :
    (∀ (v : ℤ) (U : ℕ) (R : ℚ), gaussLocalOrderTraceQ v [⟨1, 1⟩, ⟨1, 2⟩] U R = gaussLocalOrderTraceQ v [⟨1, 1⟩, ⟨2, 1⟩] U R) ∧
    (⟨2, 1⟩ ∈ primaryDiskFinset 500 ∧ ⟨1, 2⟩ ∈ primaryDiskFinset 500) ∧
    (gaussLocalOrderSum (-1) [⟨1, 1⟩, ⟨1, 2⟩] ⟨2, 1⟩ = 1 ∧ gaussLocalOrderSum (-1) [⟨1, 1⟩, ⟨2, 1⟩] ⟨2, 1⟩ = -1) := by
  have hpr := prime_11_12_21_30_spec
  have hpwB : ([⟨1, 1⟩, ⟨2, 1⟩] : List GaussInt).Pairwise (· ≠ ·) := List.pairwise_cons.mpr ⟨fun p hp h0 => by (rw [List.mem_singleton.mp hp] at h0; exact absurd (congrArg GaussInt.re h0) (by norm_num)), List.pairwise_singleton _ _⟩
  have hprA : ∀ q ∈ ([⟨1, 1⟩, ⟨1, 2⟩] : List GaussInt), isGaussPrimaryPrime q := fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl; exact hpr.1; exact hpr.2.1
  have hprB : ∀ q ∈ ([⟨1, 1⟩, ⟨2, 1⟩] : List GaussInt), isGaussPrimaryPrime q := fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl; exact hpr.1; exact hpr.2.2.1
  refine ⟨v4_guard_8_trace_eq, v4_guard_8_mem, ?_⟩
  · have hnd11 : ¬ (⟨1, 1⟩ : GaussInt) ∣ ⟨2, 1⟩ := fun ⟨k, hk⟩ => by have h := congrArg gaussNormSq hk; rw [gaussNormSq_mul] at h; unfold gaussNormSq at h; norm_num at h; have h5 : (5 : ℤ) % 2 = 1 := (by norm_num); rw [h, Int.mul_emod_right] at h5; norm_num at h5
    have hnd12 : ¬ (⟨1, 2⟩ : GaussInt) ∣ ⟨2, 1⟩ := fun ⟨k, hk⟩ => by have hr := congrArg GaussInt.re hk; have hi := congrArg GaussInt.im hk; simp only [gauss_mul_re, gauss_mul_im] at hr hi; have h5 : 5 * k.re = 4 := (by linarith); rcases le_or_gt k.re 0 with hk0 | hk1 <;> [linarith; linarith [Int.add_one_le_of_lt hk1]]
    have hne11 : (⟨1, 1⟩ : GaussInt) ≠ 0 := fun h => by have := congrArg GaussInt.re h; norm_num at this
    have hne12 : (⟨1, 2⟩ : GaussInt) ≠ 0 := fun h => by have := congrArg GaussInt.re h; norm_num at this
    have hne21 : (⟨2, 1⟩ : GaussInt) ≠ 0 := fun h => by have := congrArg GaussInt.re h; norm_num at this
    have hnsq : ∀ (ps : List GaussInt), (∀ q ∈ ps, q = ⟨1, 1⟩ ∨ q = ⟨1, 2⟩ ∨ q = ⟨2, 1⟩) → ¬ ∃ q ∈ ps, q * q ∣ ⟨2, 1⟩ := fun ps hps ⟨q, hq, ⟨k, hk⟩⟩ => by
      have h := congrArg gaussNormSq hk; rw [gaussNormSq_mul, gaussNormSq_mul] at h; rcases hps q hq with rfl | rfl | rfl
      · unfold gaussNormSq at h; norm_num at h; have h5 : (5 : ℤ) % 2 = 1 := (by norm_num); rw [h, show (4 : ℤ) * (k.re * k.re + k.im * k.im) = 2 * (2 * (k.re * k.re + k.im * k.im)) by ring, Int.mul_emod_right] at h5; norm_num at h5
      all_goals unfold gaussNormSq at h; norm_num at h; rcases le_or_gt (gaussNormSq k) 0 with hk0 | hk1 <;> first | (unfold gaussNormSq at hk0; nlinarith [mul_self_nonneg k.re, mul_self_nonneg k.im]) | (unfold gaussNormSq at hk1; nlinarith [mul_self_nonneg k.re, mul_self_nonneg k.im])
    have hexA : ¬ ∃ q ∈ ([⟨1, 1⟩, ⟨1, 2⟩] : List GaussInt), q * q ∣ ⟨2, 1⟩ := hnsq _ fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)
    have hexB : ¬ ∃ q ∈ ([⟨1, 1⟩, ⟨2, 1⟩] : List GaussInt), q * q ∣ ⟨2, 1⟩ := hnsq _ fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr rfl)
    refine ⟨?_, ?_⟩
    · rw [gaussLocalOrderSum_eq_spec (-1) pw_11_12 hprA ⟨2, 1⟩, ite_eq_right hexA]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, (bPulseGauss_eq_zero_iff_not_dvd hne11).mpr hnd11, (bPulseGauss_eq_zero_iff_not_dvd hne12).mpr hnd12]; norm_num
    · rw [gaussLocalOrderSum_eq_spec (-1) hpwB hprB ⟨2, 1⟩, ite_eq_right hexB]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, (bPulseGauss_eq_zero_iff_not_dvd hne11).mpr hnd11, (bPulseGauss_eq_one_iff_dvd hne21).mpr (dvd_refl _)]; norm_num

-- SECTION 2: SECOND-CLOCK QUOTIENT CARRY & `V4-GUARD-7`
theorem gaussQRSignature_dvd_iff_remainder_eq_zero {α π : GaussInt} (hπ : π ≠ 0) : π ∣ α ↔ (gaussQRSignature α π).remainder = 0 := by
  have hrec := gaussQRSignature_reconstruct hπ (α := α); constructor
  · rintro ⟨k, rfl⟩
    have hdiff : (k - (gaussQRSignature (π * k) π).quotient) * π = (gaussQRSignature (π * k) π).remainder :=
      Eq.trans (by ring) (Eq.trans (congrArg (· - (gaussQRSignature (π * k) π).quotient * π) hrec.symm) (by ring))
    have hns : gaussNormSq (k - (gaussQRSignature (π * k) π).quotient) * gaussNormSq π = gaussNormSq (gaussQRSignature (π * k) π).remainder := by rw [← gaussNormSq_mul, hdiff]
    have hq0 : k - (gaussQRSignature (π * k) π).quotient = 0 := by
      have hπ_pos := (gaussNormSq_pos_iff π).mpr hπ
      by_cases hne : k - (gaussQRSignature (π * k) π).quotient = 0
      · exact hne
      · have h1 : 1 ≤ gaussNormSq (k - (gaussQRSignature (π * k) π).quotient) := (gaussNormSq_pos_iff _).mpr hne
        have hle : gaussNormSq π ≤ gaussNormSq (gaussQRSignature (π * k) π).remainder := by
          rw [← hns]; have hm := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hπ_pos); rwa [Int.one_mul] at hm
        have h2 := Int.mul_le_mul_of_nonneg_left hle (by exact Int.natCast_nonneg 2 : (0 : ℤ) ≤ 2)
        have hbd := Int.le_trans h2 (gaussQRSignature_normSq_bound (π * k) π)
        have hlt := Int.add_lt_add_left hπ_pos (gaussNormSq π)
        rw [Int.add_zero, show gaussNormSq π + gaussNormSq π = 2 * gaussNormSq π by ring] at hlt
        exact False.elim (Int.lt_irrefl _ (Int.lt_of_lt_of_le hlt hbd))
    rw [← hdiff, hq0, zero_mul]
  · intro hr0; exact ⟨(gaussQRSignature α π).quotient, by conv_lhs => rw [← hrec]; rw [hr0, add_zero, mul_comm]⟩

/-- Complete 2D square-clock projection carry law extending `gaussQRSignature_second_clock_proj`:
    `z = π² q₂ + r₂`, `r₂ = π carry + carry_rem`, `π ∣ z ↔ carry_rem = 0`, and `q = π q₂ + carry`. -/
theorem gaussSecondClock_carry_law {α π : GaussInt} (hπ : π ≠ 0) :
    let sig2 := gaussQRSignature α (π * π); let sig1 := gaussQRSignature α π; let r2_div := gaussQRSignature sig2.remainder π
    sig2.quotient * (π * π) + sig2.remainder = α ∧ r2_div.quotient * π + r2_div.remainder = sig2.remainder ∧
    (sig2.quotient * π + r2_div.quotient) * π + r2_div.remainder = α ∧ (π ∣ α ↔ r2_div.remainder = 0) ∧
    (π ∣ α → sig1.remainder = 0 ∧ r2_div.remainder = 0 ∧ sig1.quotient = sig2.quotient * π + r2_div.quotient) := by
  dsimp only; have hproj := gaussQRSignature_second_clock_proj (α := α) hπ; have hrec2 := gaussQRSignature_reconstruct (mul_ne_zero hπ hπ) (α := α)
  have hiff : π ∣ α ↔ (gaussQRSignature (gaussQRSignature α (π * π)).remainder π).remainder = 0 := by
    rw [← gaussQRSignature_dvd_iff_remainder_eq_zero hπ]
    exact ⟨fun ⟨k, hk⟩ => ⟨k - (gaussQRSignature α (π * π)).quotient * π,
        Eq.trans (Eq.trans (by ring) (congrArg (· - (gaussQRSignature α (π * π)).quotient * (π * π)) (hrec2.trans hk))) (by ring)⟩,
      fun ⟨k, hk⟩ => ⟨(gaussQRSignature α (π * π)).quotient * π + k,
        Eq.trans hrec2.symm (Eq.trans (congrArg ((gaussQRSignature α (π * π)).quotient * (π * π) + ·) hk) (by ring))⟩⟩
  refine ⟨hrec2, hproj.1.symm, hproj.2.1, hiff, fun hdvd => ?_⟩; have hr0 := hiff.mp hdvd; have hpr := hproj.2.2.2 hr0; exact ⟨hpr.1, hr0, hpr.2⟩

/-- Nonzero second-clock carry witness (`⟨9, 9⟩` modulo `⟨1, 1⟩² = ⟨0, 2⟩`, `carry = -i ≠ 0`). -/
theorem secondClock_nonzero_carry_witness :
    let π : GaussInt := ⟨1, 1⟩; let α : GaussInt := ⟨9, 9⟩; let sig2 := gaussQRSignature α (π * π); let r2_div := gaussQRSignature sig2.remainder π
    sig2.quotient = ⟨5, -4⟩ ∧ sig2.remainder = ⟨1, -1⟩ ∧ r2_div.quotient = ⟨0, -1⟩ ∧ r2_div.quotient ≠ 0 ∧ r2_div.remainder = 0 ∧
    (gaussQRSignature α π).quotient = sig2.quotient * π + r2_div.quotient := by
  dsimp only
  have h11 : (⟨1, 1⟩ : GaussInt) ≠ 0 := fun h => by cases (congrArg GaussInt.re h)
  have h2 : (⟨1, 1⟩ * ⟨1, 1⟩ : GaussInt) ≠ 0 := fun h => by cases (congrArg GaussInt.im h)
  have hq2 : (gaussQRSignature ⟨9, 9⟩ (⟨1, 1⟩ * ⟨1, 1⟩)).quotient = ⟨5, -4⟩ := by unfold gaussQRSignature; rw [ite_eq_right h2]; rfl
  have hr2 : (gaussQRSignature ⟨9, 9⟩ (⟨1, 1⟩ * ⟨1, 1⟩)).remainder = ⟨1, -1⟩ := by unfold gaussQRSignature; rw [ite_eq_right h2]; rfl
  have hc : (gaussQRSignature ⟨1, -1⟩ ⟨1, 1⟩).quotient = ⟨0, -1⟩ := by unfold gaussQRSignature; rw [ite_eq_right h11]; rfl
  have hcr : (gaussQRSignature ⟨1, -1⟩ ⟨1, 1⟩).remainder = 0 := by unfold gaussQRSignature; rw [ite_eq_right h11]; rfl
  have hq1 : (gaussQRSignature ⟨9, 9⟩ ⟨1, 1⟩).quotient = ⟨9, 0⟩ := by unfold gaussQRSignature; rw [ite_eq_right h11]; rfl
  exact ⟨hq2, hr2, by rw [hr2, hc], (fun h0 => by rw [hr2, hc] at h0; cases (congrArg GaussInt.im h0)), by rw [hr2, hcr], by rw [hq1, hq2, hr2, hc]; rfl⟩

/-- **`V4-GUARD-7` (`⟨9, 9⟩ = ⟨1, 1⟩ * ⟨3, 0⟩²`):**
    Local-odd (`-1`) under prefix `N ≤ 6` (`ps50`), yet globally square-bearing with `μ_G = 0`. -/
theorem v4_guard_7_local_odd_vs_global_square_bearing_9p9i :
    (gaussInPrimaryQ1 ⟨9, 9⟩ ∧ gaussNormSq ⟨9, 9⟩ = 162) ∧ (⟨9, 9⟩ : GaussInt) = ⟨1, 1⟩ * (⟨3, 0⟩ * ⟨3, 0⟩) ∧
    (∀ π ∈ ps50, isGaussPrimaryPrime π ∧ gaussNormSq π ≤ 6) ∧ (isGaussPrimaryPrime ⟨3, 0⟩ ∧ 6 < gaussNormSq ⟨3, 0⟩) ∧
    (gaussLocalOrderSum (-1) ps50 ⟨9, 9⟩ = -1 ∧ gaussLocalOrderSum 1 ps50 ⟨9, 9⟩ = 1) ∧
    (∀ ps : List GaussInt, ps.Pairwise (· ≠ ·) → (∀ q ∈ ps, isGaussPrimaryPrime q) → (⟨3, 0⟩ : GaussInt) ∈ ps → gaussLocalOrderSum (-1) ps ⟨9, 9⟩ = 0) := by
  have hpr := prime_11_12_21_30_spec
  have hpw50 : ps50.Pairwise (· ≠ ·) := by
    unfold ps50; refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, List.pairwise_singleton _ _⟩⟩
    · rintro p hp h0; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> [cases (congrArg GaussInt.im h0); cases (congrArg GaussInt.re h0)]
    · rintro p hp h0; rw [List.mem_singleton.mp hp] at h0; cases (congrArg GaussInt.re h0)
  have hpr50 : ∀ q ∈ ps50, isGaussPrimaryPrime q := fun π hπ => by simp only [ps50, List.mem_cons, List.not_mem_nil, or_false] at hπ; rcases hπ with rfl | rfl | rfl; exact hpr.1; exact hpr.2.1; exact hpr.2.2.1
  have h6lt9 : (6 : ℤ) < gaussNormSq ⟨3, 0⟩ := Int.lt_iff_add_one_le.mpr (by rw [show (6 : ℤ) + 1 = 7 by rfl]; exact Int.ofNat_le.mpr (Nat.le_add_right 7 2))
  refine ⟨⟨⟨Int.ofNat_lt.mpr (Nat.succ_pos 8), (by exact Int.natCast_nonneg 9 : (0 : ℤ) ≤ 9)⟩, rfl⟩, rfl,
    fun π hπ => by
      simp only [ps50, List.mem_cons, List.not_mem_nil, or_false] at hπ
      rcases hπ with rfl | rfl | rfl
      · exact ⟨hpr.1, (by exact Int.ofNat_le.mpr (Nat.le_add_right 2 4))⟩
      · exact ⟨hpr.2.1, (by exact Int.ofNat_le.mpr (Nat.le_add_right 5 1))⟩
      · exact ⟨hpr.2.2.1, (by exact Int.ofNat_le.mpr (Nat.le_add_right 5 1))⟩,
    ⟨hpr.2.2.2, h6lt9⟩, ?_, fun ps hpw hq hmem => by rw [gaussLocalOrderSum_eq_spec (-1) hpw hq ⟨9, 9⟩, ite_eq_left ⟨⟨3, 0⟩, hmem, ⟨⟨1, 1⟩, rfl⟩⟩]⟩
  have hex : ¬ ∃ π ∈ ps50, π * π ∣ ⟨9, 9⟩ := fun ⟨π, hm, hd⟩ => by
    simp only [ps50, List.mem_cons, List.not_mem_nil, or_false] at hm
    have hns : gaussNormSq (π * π) ∣ 162 := by obtain ⟨k, hk⟩ := hd; exact ⟨gaussNormSq k, by rw [← gaussNormSq_mul, ← hk]; rfl⟩
    rcases hm with rfl | rfl | rfl
    · rcases hns with ⟨k, hk⟩
      have hm4 := congrArg (· % (4 : ℤ)) hk
      rw [show (162 : ℤ) % 4 = 2 by rfl, show gaussNormSq (⟨1, 1⟩ * ⟨1, 1⟩) = 4 by rfl, Int.mul_emod_right] at hm4
      cases hm4
    · rcases hns with ⟨k, hk⟩
      have hm25 := congrArg (· % (25 : ℤ)) hk
      rw [show (162 : ℤ) % 25 = 12 by rfl, show gaussNormSq (⟨1, 2⟩ * ⟨1, 2⟩) = 25 by rfl, Int.mul_emod_right] at hm25
      cases hm25
    · rcases hns with ⟨k, hk⟩
      have hm25 := congrArg (· % (25 : ℤ)) hk
      rw [show (162 : ℤ) % 25 = 12 by rfl, show gaussNormSq (⟨2, 1⟩ * ⟨2, 1⟩) = 25 by rfl, Int.mul_emod_right] at hm25
      cases hm25
  have hsum1 : (ps50.map (fun π => if bPulseGauss π ⟨9, 9⟩ = 1 then 1 else 0)).sum = 1 := rfl
  exact ⟨by rw [gaussLocalOrderSum_eq_spec (-1) hpw50 hpr50 ⟨9, 9⟩, ite_eq_right hex, hsum1, pow_one],
    by rw [gaussLocalOrderSum_eq_spec 1 hpw50 hpr50 ⟨9, 9⟩, ite_eq_right hex, hsum1, pow_one]⟩
-- SECTION 3: EISENSTEIN 4-CORNER BOUND & ALL-6-RAIL CYCLIC BURAU
theorem eisenQRSignature_dvd_iff_remainder_eq_zero {α β : EisenInt} (hβ : β ≠ 0) : β ∣ α ↔ (eisenQRSignature α β).remainder = 0 := by
  have hrec := eisenQRSignature_reconstruct hβ (α := α); constructor
  · rintro ⟨k, rfl⟩
    have hdiff : (k - (eisenQRSignature (β * k) β).quotient) * β = (eisenQRSignature (β * k) β).remainder :=
      Eq.trans (by ring) (Eq.trans (congrArg (· - (eisenQRSignature (β * k) β).quotient * β) hrec.symm) (by ring))
    have hns : eisenNormSq (k - (eisenQRSignature (β * k) β).quotient) * eisenNormSq β = eisenNormSq (eisenQRSignature (β * k) β).remainder := by rw [← eisenNormSq_mul, hdiff]
    have hq0 : k - (eisenQRSignature (β * k) β).quotient = 0 := by
      have hβ_pos := (eisenNormSq_pos_iff β).mpr hβ
      by_cases hne : k - (eisenQRSignature (β * k) β).quotient = 0
      · exact hne
      · have h1 : 1 ≤ eisenNormSq (k - (eisenQRSignature (β * k) β).quotient) := (eisenNormSq_pos_iff _).mpr hne
        have hle : eisenNormSq β ≤ eisenNormSq (eisenQRSignature (β * k) β).remainder := by
          rw [← hns]; have hm := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hβ_pos); rwa [Int.one_mul] at hm
        have h3 := Int.mul_le_mul_of_nonneg_left hle (by exact Int.natCast_nonneg 3 : (0 : ℤ) ≤ 3)
        have hbd := Int.le_trans h3 (eisenQRSignature_normSq_bound (β * k) β)
        have hlt : eisenNormSq β < 3 * eisenNormSq β := by
          have ha := Int.add_lt_add_left (Int.mul_pos (by exact Int.ofNat_lt.mpr (Nat.succ_pos 1) : (0 : ℤ) < 2) hβ_pos) (eisenNormSq β)
          rwa [Int.add_zero, show eisenNormSq β + 2 * eisenNormSq β = 3 * eisenNormSq β by ring] at ha
        exact False.elim (Int.lt_irrefl _ (Int.lt_of_lt_of_le hlt hbd))
    rw [← hdiff, hq0, zero_mul]
  · intro hr0; exact ⟨(eisenQRSignature α β).quotient, by conv_lhs => rw [← hrec]; rw [hr0, add_zero, mul_comm]⟩

/-- Naive coordinate-wise square rounding in `ℤ[ω]` (violates `3 * N(r) ≤ N(β)`). -/
def eisenSquareRoundQR (α β : EisenInt) : EisenQRSignature β :=
  if β = 0 then ⟨0, 0⟩ else let D := eisenNormSq β; let p := α * eisenConj β; ⟨⟨roundHalfOpenZ p.re D, roundHalfOpenZ p.om D⟩, α - ⟨roundHalfOpenZ p.re D, roundHalfOpenZ p.om D⟩ * β⟩

/-- Constructive 4-corner hexagonal bound `3 * N(r) ≤ N(β)` + `kernel_coverage.json`
    square-rounding failure witness at `(z = ⟨-3, -2⟩, β = ⟨5, 0⟩)` (`21 ≤ 25 < 36`). -/
theorem eisenstein_hex_vs_square_rounding_witness :
    (∀ α β : EisenInt, (β ≠ 0 → (eisenQRSignature α β).quotient * β + (eisenQRSignature α β).remainder = α) ∧
      3 * eisenNormSq (eisenQRSignature α β).remainder ≤ eisenNormSq β) ∧
    ((eisenQRSignature ⟨-3, -2⟩ ⟨5, 0⟩).remainder = ⟨2, 3⟩ ∧ 3 * eisenNormSq (eisenQRSignature ⟨-3, -2⟩ ⟨5, 0⟩).remainder = 21 ∧
      eisenNormSq (⟨5, 0⟩ : EisenInt) = 25 ∧ (eisenSquareRoundQR ⟨-3, -2⟩ ⟨5, 0⟩).remainder = ⟨2, -2⟩ ∧
      eisenNormSq (⟨5, 0⟩ : EisenInt) < 3 * eisenNormSq (eisenSquareRoundQR ⟨-3, -2⟩ ⟨5, 0⟩).remainder) := by
  refine ⟨fun α β => ⟨fun hβ => eisenQRSignature_reconstruct hβ, eisenQRSignature_normSq_bound α β⟩, ?_⟩
  have h50 : (⟨5, 0⟩ : EisenInt) ≠ 0 := fun h => by cases (congrArg EisenInt.re h)
  have hhex : (eisenQRSignature ⟨-3, -2⟩ ⟨5, 0⟩).remainder = ⟨2, 3⟩ := by unfold eisenQRSignature; rw [ite_eq_right h50]; rfl
  have hsq : (eisenSquareRoundQR ⟨-3, -2⟩ ⟨5, 0⟩).remainder = ⟨2, -2⟩ := by unfold eisenSquareRoundQR; rw [ite_eq_right h50]; rfl
  exact ⟨hhex, by rw [hhex]; rfl, rfl, hsq, by rw [hsq]; exact Int.ofNat_lt.mpr (Nat.lt_of_lt_of_le (Nat.lt_succ_self 25) (Nat.le_add_right 26 10))⟩

private lemma mod_add_right_cancel {a b c D : ℕ} (ha : a < D) (hb : b < D) (hc : c < D) (heq : (a + c) % D = (b + c) % D) : a = b := by
  by_cases hac : a + c < D <;> by_cases hbc : b + c < D
  · rw [Nat.mod_eq_of_lt hac, Nat.mod_eq_of_lt hbc] at heq; exact Nat.add_right_cancel heq
  · have hD : D ≤ b + c := Nat.le_of_not_lt hbc; rw [Nat.mod_eq_of_lt hac, Nat.mod_eq_sub_mod hD, Nat.mod_eq_of_lt (by rw [Nat.sub_lt_iff_lt_add hD]; linarith)] at heq
    exfalso; have := Nat.sub_add_cancel hD; rw [← heq] at this; linarith
  · have hD : D ≤ a + c := Nat.le_of_not_lt hac; rw [Nat.mod_eq_sub_mod hD, Nat.mod_eq_of_lt (by rw [Nat.sub_lt_iff_lt_add hD]; linarith), Nat.mod_eq_of_lt hbc] at heq
    exfalso; have := Nat.sub_add_cancel hD; rw [heq] at this; linarith
  · have hD1 : D ≤ a + c := Nat.le_of_not_lt hac; have hD2 : D ≤ b + c := Nat.le_of_not_lt hbc
    rw [Nat.mod_eq_sub_mod hD1, Nat.mod_eq_sub_mod hD2, Nat.mod_eq_of_lt (by rw [Nat.sub_lt_iff_lt_add hD1]; linarith), Nat.mod_eq_of_lt (by rw [Nat.sub_lt_iff_lt_add hD2]; linarith)] at heq
    have := Nat.sub_add_cancel hD1; have := Nat.sub_add_cancel hD2; linarith

private lemma modularReflect_mod_dvd {M D E x : ℕ} (hD : 0 < D) (hM : 0 < M) (hDM : D ∣ M) : modularReflect M E x % D = modularReflect D E (x % D) := by
  unfold modularReflect
  rw [Nat.mod_mod_of_dvd _ hDM]; set u := E % M + M - x % M; set v := E % D + D - (x % D) % D
  have hux : (u + x % M) % D = E % D := by rw [Nat.sub_add_cancel (le_trans (Nat.mod_lt x hM).le (Nat.le_add_left M (E % M))), Nat.add_mod, Nat.mod_mod_of_dvd E hDM, Nat.mod_eq_zero_of_dvd hDM, add_zero, Nat.mod_mod]
  have hvx : (v + x % D) % D = E % D := by
    have h1 : (x % D) % D ≤ E % D + D := by rw [Nat.mod_mod]; exact le_trans (Nat.mod_lt x hD).le (Nat.le_add_left D (E % D))
    rw [show v + x % D = v + (x % D) % D by rw [Nat.mod_mod], Nat.sub_add_cancel h1, Nat.add_mod, Nat.mod_self, add_zero]; simp only [Nat.mod_mod]
  have hux' : (u % D + x % D) % D = (v % D + x % D) % D := by
    calc (u % D + x % D) % D = (u + x) % D := (Nat.add_mod u x D).symm
      _ = (u + x % M) % D := by rw [Nat.add_mod u x D, ← Nat.mod_mod_of_dvd x hDM, ← Nat.add_mod u (x % M) D]
      _ = (v + x % D) % D := hux.trans hvx.symm
      _ = (v % D + x % D) % D := by rw [Nat.add_mod, Nat.mod_mod]
  exact mod_add_right_cancel (Nat.mod_lt u hD) (Nat.mod_lt v hD) (Nat.mod_lt x hD) hux'

private lemma bilateralPrefixCoset_one (E : ℕ) : (bilateralPrefixCoset 1 E).card = 1 := by
  have h1 : bilateralPrefixCoset 1 E = {0} := by ext r; simp only [bilateralPrefixCoset, unitResidueFinset, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, Nat.lt_one_iff]; exact ⟨fun ⟨⟨hr, _⟩, _⟩ => hr, fun hr => by subst hr; simp [modularReflect]⟩
  rw [h1, Finset.card_singleton]

private lemma bilateralPrefixCoset_prime {p : ℕ} (hp : Nat.Prime p) (E : ℕ) : (bilateralPrefixCoset p E).card = p - (if p ∣ E then 1 else 2) := by
  have hcop_lt : ∀ m < p, Nat.Coprime m p ↔ m ≠ 0 := fun m hm => ⟨fun hc h0 => by (subst h0; exact hp.ne_one (by simpa using hc)), fun hm0 => (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hm0) hm)).symm⟩
  have hfilt : bilateralPrefixCoset p E = (unitResidueFinset p).filter (fun r => r ≠ E % p) := by
    ext r; simp only [bilateralPrefixCoset, unitResidueFinset, Finset.mem_filter, Finset.mem_range]
    refine ⟨fun ⟨⟨hlt, hc⟩, href⟩ => ⟨⟨hlt, hc⟩, fun hEq => by (dsimp only [modularReflect] at href; rw [Nat.mod_eq_of_lt hlt, hEq, Nat.add_sub_cancel_left, Nat.mod_self] at href; exact hp.ne_one (by simpa using href))⟩,
      fun ⟨⟨hlt, hc⟩, hne⟩ => ⟨⟨hlt, hc⟩, (hcop_lt _ (Nat.mod_lt _ hp.pos)).mpr fun h0 => by
        rw [Nat.mod_eq_of_lt hlt] at h0; have hr_pos : 0 < r := Nat.pos_of_ne_zero ((hcop_lt r hlt).mp hc); have hEm : E % p < p := Nat.mod_lt E hp.pos
        obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h0
        have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero fun h => by have h0' : E % p + p - r = 0 := (by rw [hk, h, mul_zero]); linarith [Nat.sub_eq_zero_iff_le.mp h0', Nat.zero_le (E % p)]
        have hle : E % p + p - r ≤ E % p + p := Nat.sub_le _ _
        have hk1 : k = 1 := by have hlt2 : k < 2 := (by nlinarith [hp.pos]); linarith
        rw [hk1, mul_one] at hk; rw [Nat.sub_eq_iff_eq_add (by linarith)] at hk; exact hne (by linarith)⟩⟩
  rw [hfilt]; by_cases hd : p ∣ E
  · rw [ite_eq_left hd, show (unitResidueFinset p).filter (fun r => r ≠ E % p) = unitResidueFinset p by (rw [Nat.mod_eq_zero_of_dvd hd]; exact Finset.filter_true_of_mem fun r hr => (hcop_lt r (Finset.mem_range.mp (Finset.mem_filter.mp hr).1)).mp (Finset.mem_filter.mp hr).2),
      unitResidueFinset_card_eq_totient, Nat.totient_prime hp]
  · rw [ite_eq_right hd]
    have hmem : E % p ∈ unitResidueFinset p := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt E hp.pos), (hcop_lt _ (Nat.mod_lt E hp.pos)).mpr fun h => hd (Nat.dvd_of_mod_eq_zero h)⟩
    have her : (unitResidueFinset p).filter (fun r => r ≠ E % p) = (unitResidueFinset p).erase (E % p) := by ext r; simp only [Finset.mem_filter, Finset.mem_erase]; exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
    rw [her, Finset.card_erase_of_mem hmem, unitResidueFinset_card_eq_totient, Nat.totient_prime hp, Nat.sub_sub]

private lemma bilateralPrefixCoset_mul_coprime {A B : ℕ} (hA : 0 < A) (hB : 0 < B) (hcop : Nat.Coprime A B) (E : ℕ) :
    (bilateralPrefixCoset (A * B) E).card = (bilateralPrefixCoset A E).card * (bilateralPrefixCoset B E).card := by
  have hcop_mod : ∀ {D z : ℕ}, Nat.Coprime (z % D) D ↔ Nat.Coprime z D := fun {D z} => by rw [Nat.Coprime, Nat.Coprime, ← Nat.gcd_rec D z, Nat.gcd_comm]
  rw [← Finset.card_product]; refine Finset.card_bij (fun x _ => (x % A, x % B)) ?_ ?_ ?_
  · intro x hx; simp only [bilateralPrefixCoset, unitResidueFinset, Finset.mem_filter, Finset.mem_range] at hx; rcases hx with ⟨⟨_, hx_cop⟩, href⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt x hA), hcop_mod.mpr (Nat.coprime_mul_iff_right.mp hx_cop).1⟩, by rw [← modularReflect_mod_dvd hA (Nat.mul_pos hA hB) (dvd_mul_right A B)]; exact hcop_mod.mpr (Nat.coprime_mul_iff_right.mp href).1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt x hB), hcop_mod.mpr (Nat.coprime_mul_iff_right.mp hx_cop).2⟩, by rw [← modularReflect_mod_dvd hB (Nat.mul_pos hA hB) (dvd_mul_left B A)]; exact hcop_mod.mpr (Nat.coprime_mul_iff_right.mp href).2⟩⟩
  · intro x₁ hx₁ x₂ hx₂ heq
    have hlt₁ : x₁ < A * B := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx₁).1).1
    have hlt₂ : x₂ < A * B := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx₂).1).1
    have hmod : x₁ ≡ x₂ [MOD A * B] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
    change x₁ % (A * B) = x₂ % (A * B) at hmod; rwa [Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_of_lt hlt₂] at hmod
  · rintro ⟨rA, rB⟩ hmem; rw [Finset.mem_product] at hmem; simp only [bilateralPrefixCoset, unitResidueFinset, Finset.mem_filter, Finset.mem_range] at hmem
    rcases hmem with ⟨⟨⟨hrA_lt, hrA_cop⟩, hrA_ref⟩, ⟨⟨hrB_lt, hrB_cop⟩, hrB_ref⟩⟩; let crt := Nat.chineseRemainder hcop rA rB; let x := crt.val % (A * B)
    have hxA : x % A = rA := by dsimp only [x]; rw [Nat.mod_mod_of_dvd _ (dvd_mul_right A B), crt.property.1, Nat.mod_eq_of_lt hrA_lt]
    have hxB : x % B = rB := by dsimp only [x]; rw [Nat.mod_mod_of_dvd _ (dvd_mul_left B A), crt.property.2, Nat.mod_eq_of_lt hrB_lt]
    refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos hA hB)), Nat.coprime_mul_iff_right.mpr ⟨hcop_mod.mp (hxA ▸ hrA_cop), hcop_mod.mp (hxB ▸ hrB_cop)⟩⟩,
      Nat.coprime_mul_iff_right.mpr ⟨by (rw [← hcop_mod, modularReflect_mod_dvd hA (Nat.mul_pos hA hB) (dvd_mul_right A B), hxA]; exact hrA_ref), by (rw [← hcop_mod, modularReflect_mod_dvd hB (Nat.mul_pos hA hB) (dvd_mul_left B A), hxB]; exact hrB_ref)⟩⟩, Prod.ext hxA hxB⟩

/-- **All-Even-Rail Cyclic Burau Survivor Formula:** `K(W, E) = ∏_{p ∈ W.primeFactors} (p - if p ∣ E then 1 else 2)` for squarefree `W`. -/
theorem bilateralPrefixCoset_card_squarefree {W : ℕ} (hsq : Squarefree W) (E : ℕ) :
    (bilateralPrefixCoset W E).card = ∏ p ∈ W.primeFactors, (p - if p ∣ E then 1 else 2) := by
  have hW_pos : 1 ≤ W := Nat.pos_of_ne_zero hsq.ne_zero
  induction W using Nat.strongRecOn with
  | _ W ih =>
    rcases eq_or_lt_of_le hW_pos with rfl | hW1
    · simp [bilateralPrefixCoset_one]
    · set p := W.minFac; have hp : Nat.Prime p := Nat.minFac_prime (by linarith); have hpW : p ∣ W := Nat.minFac_dvd W
      have hp2 : ¬ p ^ 2 ∣ W := fun h => hp.ne_one (Nat.isUnit_iff.mp (hsq p (pow_two p ▸ h)))
      set M := W / p; have hMp : M * p = W := Nat.div_mul_cancel hpW; have hM1 : 1 ≤ M := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at hMp; linarith
      have hpM : ¬ p ∣ M := fun h => hp2 (by rw [← hMp, pow_two]; exact mul_dvd_mul_right h p)
      rw [← hMp, bilateralPrefixCoset_mul_coprime hM1 hp.pos (hp.coprime_iff_not_dvd.mpr hpM).symm, ih M (Nat.div_lt_self (by linarith) hp.one_lt) (hsq.squarefree_of_dvd (Nat.div_dvd_of_dvd hpW)) hM1,
        bilateralPrefixCoset_prime hp, Nat.primeFactors_mul (Nat.ne_of_gt hM1) hp.ne_zero, hp.primeFactors, Finset.union_comm, Finset.singleton_union, Finset.prod_insert (fun h => hpM (Nat.dvd_of_mem_primeFactors h)), mul_comm]

private def isStrictlySortedNat : List ℕ → Bool | [] => true | [_] => true | a :: b :: rest => Nat.ble (a + 1) b && isStrictlySortedNat (b :: rest)
private lemma pairwise_lt_of_sorted : ∀ l : List ℕ, isStrictlySortedNat l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil | [x], _ => List.pairwise_singleton _ x
  | a :: b :: rest, h => by simp only [isStrictlySortedNat, Bool.and_eq_true, Nat.ble_eq] at h; have ih := pairwise_lt_of_sorted (b :: rest) h.2; exact List.pairwise_cons.mpr ⟨fun z hz => (List.mem_cons.mp hz).elim (fun hm => hm ▸ h.1) (fun hm => lt_trans h.1 ((List.pairwise_cons.mp ih).1 z hm)), ih⟩
private lemma toFinset_card_of_pairwise_lt : ∀ {l : List ℕ}, l.Pairwise (· < ·) → l.toFinset.card = l.length
  | [], _ => rfl | x :: xs, h => by rw [List.pairwise_cons] at h; rw [List.toFinset_cons, Finset.card_insert_of_notMem (by simp only [List.mem_toFinset]; exact fun hm => absurd (h.1 x hm) (lt_irrefl x)), toFinset_card_of_pairwise_lt h.2, List.length_cons]

private lemma sf_mul {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) (hc : Nat.Coprime a b) : Squarefree (a * b) := fun x hx => by
  set da := x.gcd a
  have hda : da * da ∣ a := ((hc.coprime_dvd_left (Nat.gcd_dvd_right x a)).mul_left (hc.coprime_dvd_left (Nat.gcd_dvd_right x a))).dvd_of_dvd_mul_right (dvd_trans (Nat.mul_dvd_mul (Nat.gcd_dvd_left x a) (Nat.gcd_dvd_left x a)) hx)
  have hxa : Nat.Coprime x a := Nat.isUnit_iff.mp (ha da hda)
  exact hb x ((hxa.mul_left hxa).dvd_of_dvd_mul_left hx)

/-- All-6-rail cyclic Burau survivor counts on `W = 30` and `W = 210` plus exact mixed-rail quadratic energy witnesses (`E = 32 → K = 3, E_quad = 324`; `E = 212 → K = 15, E_quad = 3708`). -/
theorem cyclic_burau_all_even_rails_and_mixed_witnesses :
    let surv30_32 : List ℕ := [1, 13, 19]; let surv210_212 : List ℕ := [1, 13, 19, 31, 43, 61, 73, 103, 109, 139, 151, 169, 181, 193, 199]
    ((bilateralPrefixCoset 30 30).card = 8 ∧ (bilateralPrefixCoset 30 32).card = 3 ∧ (bilateralPrefixCoset 30 34).card = 3 ∧ (bilateralPrefixCoset 30 36).card = 6 ∧ (bilateralPrefixCoset 30 38).card = 3 ∧ (bilateralPrefixCoset 30 40).card = 4) ∧
    ((bilateralPrefixCoset 210 210).card = 48 ∧ (bilateralPrefixCoset 210 212).card = 15 ∧ (bilateralPrefixCoset 210 214).card = 15 ∧ (bilateralPrefixCoset 210 216).card = 30 ∧ (bilateralPrefixCoset 210 218).card = 15 ∧ (bilateralPrefixCoset 210 220).card = 20) ∧
    (surv30_32.toFinset = bilateralPrefixCoset 30 32 ∧ listQuadraticEnergy (cyclicGapsFromIndices 30 surv30_32) = 324 ∧ surv210_212.toFinset = bilateralPrefixCoset 210 212 ∧ listQuadraticEnergy (cyclicGapsFromIndices 210 surv210_212) = 3708) := by
  dsimp only; have hp2 : Nat.Prime 2 := (by norm_num); have hp3 : Nat.Prime 3 := (by norm_num); have hp5 : Nat.Prime 5 := (by norm_num); have hp7 : Nat.Prime 7 := (by norm_num)
  have hsf30 : Squarefree 30 := by rw [show (30 : ℕ) = 2 * (3 * 5) by norm_num]; exact sf_mul hp2.squarefree (sf_mul hp3.squarefree hp5.squarefree (by norm_num)) (by norm_num)
  have hpf30 : (30 : ℕ).primeFactors = {2, 3, 5} := by rw [show (30 : ℕ) = 2 * (3 * 5) by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_mul (by norm_num) (by norm_num), hp2.primeFactors, hp3.primeFactors, hp5.primeFactors]; ext p; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
  have hsf210 : Squarefree 210 := by rw [show (210 : ℕ) = 30 * 7 by norm_num]; exact sf_mul hsf30 hp7.squarefree (by norm_num)
  have hpf210 : (210 : ℕ).primeFactors = {2, 3, 5, 7} := by rw [show (210 : ℕ) = 30 * 7 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num), hpf30, hp7.primeFactors]; ext p; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]; exact ⟨fun h => by rcases h with (h | h | h) | h <;> simp [h], fun h => by rcases h with h | h | h | h <;> simp [h]⟩
  have hcard30 : ∀ E : ℕ, (bilateralPrefixCoset 30 E).card = (2 - if 2 ∣ E then 1 else 2) * ((3 - if 3 ∣ E then 1 else 2) * (5 - if 5 ∣ E then 1 else 2)) := fun E => by rw [bilateralPrefixCoset_card_squarefree hsf30, hpf30, Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_singleton]
  have hcard210 : ∀ E : ℕ, (bilateralPrefixCoset 210 E).card = (2 - if 2 ∣ E then 1 else 2) * ((3 - if 3 ∣ E then 1 else 2) * ((5 - if 5 ∣ E then 1 else 2) * (7 - if 7 ∣ E then 1 else 2))) := fun E => by rw [bilateralPrefixCoset_card_squarefree hsf210, hpf210, Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_singleton]
  have hcop_p : ∀ {x p : ℕ}, Nat.Prime p → x % p ≠ 0 → Nat.Coprime x p := fun hp h => (hp.coprime_iff_not_dvd.mpr (by rwa [Nat.dvd_iff_mod_eq_zero])).symm
  have hmem30 : ∀ a, a < 30 → a % 2 ≠ 0 → a % 3 ≠ 0 → a % 5 ≠ 0 → (modularReflect 30 32 a) % 2 ≠ 0 → (modularReflect 30 32 a) % 3 ≠ 0 → (modularReflect 30 32 a) % 5 ≠ 0 → a ∈ bilateralPrefixCoset 30 32 :=
    fun a hlt h2 h3 h5 r2 r3 r5 => Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, by (rw [show (30 : ℕ) = 2 * (3 * 5) by norm_num]; exact (hcop_p hp2 h2).mul_right ((hcop_p hp3 h3).mul_right (hcop_p hp5 h5)))⟩, by (rw [show (30 : ℕ) = 2 * (3 * 5) by norm_num]; exact (hcop_p hp2 r2).mul_right ((hcop_p hp3 r3).mul_right (hcop_p hp5 r5)))⟩
  have hmem210 : ∀ a, a < 210 → a % 2 ≠ 0 → a % 3 ≠ 0 → a % 5 ≠ 0 → a % 7 ≠ 0 → (modularReflect 210 212 a) % 2 ≠ 0 → (modularReflect 210 212 a) % 3 ≠ 0 → (modularReflect 210 212 a) % 5 ≠ 0 → (modularReflect 210 212 a) % 7 ≠ 0 → a ∈ bilateralPrefixCoset 210 212 :=
    fun a hlt h2 h3 h5 h7 r2 r3 r5 r7 => Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, by (rw [show (210 : ℕ) = 2 * (3 * (5 * 7)) by norm_num]; exact (hcop_p hp2 h2).mul_right ((hcop_p hp3 h3).mul_right ((hcop_p hp5 h5).mul_right (hcop_p hp7 h7))))⟩, by (rw [show (210 : ℕ) = 2 * (3 * (5 * 7)) by norm_num]; exact (hcop_p hp2 r2).mul_right ((hcop_p hp3 r3).mul_right ((hcop_p hp5 r5).mul_right (hcop_p hp7 r7))))⟩
  have hs30 : ([1, 13, 19] : List ℕ).toFinset = bilateralPrefixCoset 30 32 := Finset.eq_of_subset_of_card_le (fun a ha => by simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at ha; rcases ha with rfl | rfl | rfl <;> exact hmem30 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by unfold modularReflect; norm_num) (by unfold modularReflect; norm_num) (by unfold modularReflect; norm_num)) (by rw [toFinset_card_of_pairwise_lt (pairwise_lt_of_sorted _ rfl), hcard30 32]; norm_num)
  have hs210 : ([1, 13, 19, 31, 43, 61, 73, 103, 109, 139, 151, 169, 181, 193, 199] : List ℕ).toFinset = bilateralPrefixCoset 210 212 := Finset.eq_of_subset_of_card_le (fun a ha => by simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at ha; rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hmem210 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by unfold modularReflect; norm_num) (by unfold modularReflect; norm_num) (by unfold modularReflect; norm_num) (by unfold modularReflect; norm_num)) (by rw [toFinset_card_of_pairwise_lt (pairwise_lt_of_sorted _ rfl), hcard210 212]; norm_num)
  refine ⟨⟨by rw [hcard30]; norm_num, by rw [hcard30]; norm_num, by rw [hcard30]; norm_num, by rw [hcard30]; norm_num, by rw [hcard30]; norm_num, by rw [hcard30]; norm_num⟩,
    ⟨by rw [hcard210]; norm_num, by rw [hcard210]; norm_num, by rw [hcard210]; norm_num, by rw [hcard210]; norm_num, by rw [hcard210]; norm_num, by rw [hcard210]; norm_num⟩,
    hs30, by (simp only [cyclicGapsFromIndices, linearAdjGaps, listQuadraticEnergy, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil]; norm_num),
    hs210, by (simp only [cyclicGapsFromIndices, linearAdjGaps, listQuadraticEnergy, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil]; norm_num)⟩

-- SECTION 4: SUMMARY THEOREM FOR `Run4FPSKAndPvenClosureHub`
theorem imaginary_kernel_coverage_and_clipped_transfer_summary :
    (∀ (v : ℤ) {π : GaussInt} (_hπ : isGaussPrimaryPrime π) {ps : List GaussInt} (_hpw : ps.Pairwise (· ≠ ·)) (_hpr : ∀ q ∈ ps, isGaussPrimaryPrime q) (_hnm : π ∉ ps) (U : ℕ) (R : ℚ),
      gaussLocalOrderTraceQ v (π :: ps) U R = gaussLocalOrderTraceQ v ps U R + ((v - 1 : ℤ) : ℚ) * gaussLocalOrderTraceQ v ps (U / (gaussNormSq π).toNat) (R / (gaussNormSq π : ℚ)) -
        (v : ℚ) * gaussLocalOrderTraceQ v ps (U / ((gaussNormSq π).toNat ^ 2)) (R / (gaussNormSq π : ℚ) ^ 2)) ∧
    ((∀ (v : ℤ) (U : ℕ) (R : ℚ), gaussLocalOrderTraceQ v [⟨1, 1⟩, ⟨1, 2⟩] U R = gaussLocalOrderTraceQ v [⟨1, 1⟩, ⟨2, 1⟩] U R) ∧
      gaussLocalOrderSum (-1) [⟨1, 1⟩, ⟨1, 2⟩] ⟨2, 1⟩ = 1 ∧ gaussLocalOrderSum (-1) [⟨1, 1⟩, ⟨2, 1⟩] ⟨2, 1⟩ = -1) ∧
    (∀ {α π : GaussInt} (_hπ : π ≠ 0), let sig2 := gaussQRSignature α (π * π); let sig1 := gaussQRSignature α π; let r2_div := gaussQRSignature sig2.remainder π
      (sig2.quotient * π + r2_div.quotient) * π + r2_div.remainder = α ∧ (π ∣ α ↔ r2_div.remainder = 0) ∧
      (π ∣ α → sig1.remainder = 0 ∧ sig1.quotient = sig2.quotient * π + r2_div.quotient)) ∧
    (gaussLocalOrderSum (-1) ps50 ⟨9, 9⟩ = -1 ∧ (∀ ps : List GaussInt, ps.Pairwise (· ≠ ·) → (∀ q ∈ ps, isGaussPrimaryPrime q) → (⟨3, 0⟩ : GaussInt) ∈ ps → gaussLocalOrderSum (-1) ps ⟨9, 9⟩ = 0)) ∧
    ((∀ α β : EisenInt, 3 * eisenNormSq (eisenQRSignature α β).remainder ≤ eisenNormSq β) ∧ eisenNormSq (⟨5, 0⟩ : EisenInt) < 3 * eisenNormSq (eisenSquareRoundQR ⟨-3, -2⟩ ⟨5, 0⟩).remainder) ∧
    ((∀ {W : ℕ}, Squarefree W → ∀ E : ℕ, (bilateralPrefixCoset W E).card = ∏ p ∈ W.primeFactors, (p - if p ∣ E then 1 else 2)) ∧
      (bilateralPrefixCoset 30 32).card = 3 ∧ listQuadraticEnergy (cyclicGapsFromIndices 30 [1, 13, 19]) = 324 ∧
      (bilateralPrefixCoset 210 212).card = 15 ∧ listQuadraticEnergy (cyclicGapsFromIndices 210 [1, 13, 19, 31, 43, 61, 73, 103, 109, 139, 151, 169, 181, 193, 199]) = 3708) := by
  have hg8 := v4_guard_8_conjugate_split_radial_blindness; have hg7 := v4_guard_7_local_odd_vs_global_square_bearing_9p9i
  have heis := eisenstein_hex_vs_square_rounding_witness; have hbur := cyclic_burau_all_even_rails_and_mixed_witnesses
  refine ⟨fun v {π} hπ {ps} hpw hpr hnm U R => gaussLocalOrderTraceQ_prime_step_transfer v hπ hpw hpr hnm U R, ⟨hg8.1, hg8.2.2⟩,
    fun hπ => let sc := gaussSecondClock_carry_law hπ; ⟨sc.2.2.1, sc.2.2.2.1, fun hd => ⟨(sc.2.2.2.2 hd).1, (sc.2.2.2.2 hd).2.2⟩⟩,
    ⟨hg7.2.2.2.2.1.1, hg7.2.2.2.2.2⟩, ⟨fun α β => (heis.1 α β).2, heis.2.2.2.2.2⟩,
    ⟨fun hsq E => bilateralPrefixCoset_card_squarefree hsq E, hbur.1.2.1, hbur.2.2.2.1, hbur.2.1.2.1, hbur.2.2.2.2.2⟩⟩

end

end ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryKernelCoverageAndClippedTransferBridge
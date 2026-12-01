module

public import RiemannHypothesis.Research.KatzSarnakGRH8SymplecticFamilyBridge
public import RiemannHypothesis.Research.ImaginaryPvenWellOrderAndBurauGapBridge
public import Mathlib.Analysis.Fourier.PoissonSummation
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.Eisenstein6KAndSmoothHannPoissonBridge

open Complex MeasureTheory Filter Set Topology Metric
open scoped Classical BigOperators Real FourierTransform
open ExactFlickerTheorem.Topologies.Domains.SignedIntegerDomains
open ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryModularSignatureAndSpeciesBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryNativeOmegaAndFlatteningBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryQuarterTurnEulerAndBiasBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryPvenWellOrderAndBurauGapBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.HeckeAllKGaussLatticeAndGrowthPrelims
open ExactFlickerTheorem.RiemannHypothesis.Research.HeckeAllKEulerProductAndGrowthPrelims
open ExactFlickerTheorem.RiemannHypothesis.Research.KatzSarnakGRH8SymplecticFamilyBridge

@[expose] public section

/-!
# Eisenstein `ℤ[ω]` Weight-`6k` Hecke Character, Smooth Hann Poisson Summation & `R6-GUARD-KS2`

1. **Eisenstein `ℤ[ω]` Weight-`6k` Hecke Character `eisenHeckePsi k α` & 3-Channel `-L'/L(s, ψ^{(6)}_k)`:**
   Reuses `eisenIntToComplex`, defines `eisenHeckePsi k α`, proves unit-norm, `μ₆` unit
   invariance (`eisenZeta6 = ⟨1, 1⟩`), multiplicativity, ramified `p = 3` (`eisenHeckePsi k ⟨2, 1⟩ = (-1)^k`),
   and the exact 3-channel `-L'/L(s, ψ^{(6)}_k)` decomposition (`p = 3`, `p ≡ 1 (mod 3)`, `q ≡ 2 (mod 3)` incl. `q = 2`).
2. **Smooth Hann Zero-Mode Vanishing, Poisson Summation & `R6-GUARD-KS2`:**
   Formalizes `hannCont`, `hannAvg_zero_mode_vanishes`, Gaussian-regularized Hann Poisson summation
   via `Real.tsum_eq_tsum_fourier_of_rpow_decay` + `O(1/N²)` pole cancellation, `R6-GUARD-KS2`
   (`alphaThresh L_avg`, `inertTwoOffset L_avg`), and split-prime pair-collision variance decomposition.
3. **Master Summary:** `eisenstein_6k_and_smooth_hann_poisson_summary`.
-/

-- ============================================================================
-- SECTION 1: EISENSTEIN WEIGHT-`6k` HECKE CHARACTER & 3-CHANNEL `-L'/L`
-- ============================================================================

private lemma e2c_eq (z : EisenInt) :
    eisenIntToComplex z = (z.re : ℂ) + (z.om : ℂ) * ((-1 + Complex.I * Real.sqrt 3) / 2) := by
  change (z.re : ℂ) + (z.om : ℂ) * (((-1 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I) = _
  push_cast; ring

private lemma e2c_re_im (z : EisenInt) :
    (eisenIntToComplex z).re = (z.re : ℝ) - (z.om : ℝ) / 2 ∧
    (eisenIntToComplex z).im = (z.om : ℝ) * (Real.sqrt 3 / 2) := by
  have h : eisenIntToComplex z =
      (((z.re : ℝ) - (z.om : ℝ) / 2 : ℝ) : ℂ) + (((z.om : ℝ) * (Real.sqrt 3 / 2) : ℝ) : ℂ) * Complex.I := by
    change (z.re : ℂ) + (z.om : ℂ) * (((-1 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I) = _
    push_cast; ring
  rw [h]; simp

private lemma e2c_norm_sq (z : EisenInt) : ‖eisenIntToComplex z‖ ^ 2 = (eisenNormSq z : ℝ) := by
  rw [← Complex.normSq_eq_norm_sq, eisenIntToComplex_normSq]

private lemma s6_ne_zero {z : EisenInt} (hz : eisenInPrimaryS6 z) : z ≠ 0 := fun h0 => by
  have h := hz.1; rw [h0] at h; simp at h

/-- Weight-`6k` Eisenstein Hecke Grössencharakter `ψ^{(6)}_k(α) = α^{6k} / N(α)^{3k}` on `ℤ[ω]`. -/
noncomputable def eisenHeckePsi (k : ℕ) (α : EisenInt) : ℂ :=
  (eisenIntToComplex α) ^ (6 * k) / ((eisenNormSq α : ℝ) : ℂ) ^ (3 * k)

lemma eisenHeckePsi_eq_unit_pow (k : ℕ) (α : EisenInt) :
    eisenHeckePsi k α = (eisenIntToComplex α / (‖eisenIntToComplex α‖ : ℂ)) ^ (6 * k) := by
  unfold eisenHeckePsi
  have hden : ((‖eisenIntToComplex α‖ : ℂ) ^ 2) = ((eisenNormSq α : ℝ) : ℂ) := by
    exact_mod_cast e2c_norm_sq α
  rw [div_pow, show 6 * k = 2 * (3 * k) by ring, pow_mul (eisenIntToComplex α) 2 (3 * k),
    pow_mul ((‖eisenIntToComplex α‖ : ℂ)) 2 (3 * k), hden]

lemma eisenHeckePsi_norm {k : ℕ} {α : EisenInt} (hα : α ≠ 0) : ‖eisenHeckePsi k α‖ = 1 := by
  have hpos : (0 : ℝ) < (eisenNormSq α : ℝ) := by exact_mod_cast (eisenNormSq_pos_iff α).mpr hα
  unfold eisenHeckePsi
  rw [norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hpos.le,
    show 6 * k = 2 * (3 * k) by ring, pow_mul, e2c_norm_sq, div_self (pow_ne_zero _ hpos.ne')]

lemma eisenHeckePsi_sq (k : ℕ) (α : EisenInt) : (eisenHeckePsi k α) ^ 2 = eisenHeckePsi (2 * k) α := by
  unfold eisenHeckePsi; rw [div_pow, ← pow_mul, ← pow_mul]; congr 2 <;> ring

lemma eisenHeckePsi_unit {u : EisenInt} (hu : eisenNormSq u = 1) (k : ℕ) : eisenHeckePsi k u = 1 := by
  have hu6 : u ^ 6 = 1 := by
    have hpow6 : ∀ x : EisenInt, x ^ 6 = (x ^ 3) ^ 2 := fun x => by rw [← pow_mul]
    rcases (eisenNormSq_eq_one_iff u).mp hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [hpow6, pow_two, pow_three]; ext <;> simp [eisenZeta6])
  unfold eisenHeckePsi; rw [hu, pow_mul, ← map_pow, hu6, map_one, one_pow]; simp

lemma eisenHeckePsi_mul (k : ℕ) (α β : EisenInt) :
    eisenHeckePsi k (α * β) = eisenHeckePsi k α * eisenHeckePsi k β := by
  unfold eisenHeckePsi; rw [map_mul, eisenNormSq_mul, mul_pow]; push_cast; rw [mul_pow]; ring

lemma eisenHeckePsi_zeta6_mul (k : ℕ) (α : EisenInt) :
    eisenHeckePsi k (eisenZeta6 * α) = eisenHeckePsi k α := by
  rw [eisenHeckePsi_mul, eisenHeckePsi_unit (by simp [eisenNormSq, eisenZeta6]), one_mul]

lemma eisenHeckePsi_primaryPart (k : ℕ) {α : EisenInt} (hα : α ≠ 0) :
    eisenHeckePsi k (eisenPrimaryPart α) = eisenHeckePsi k α := by
  have hdec := eisenPrimaryDecompose hα; have h1 := congrArg (eisenHeckePsi k) hdec.2.2
  rw [eisenHeckePsi_mul, eisenHeckePsi_unit hdec.1, one_mul] at h1; exact h1

/-- Ramified prime `p = 3` Eisenstein Grössencharakter value `ψ^{(6)}_k(2 + ω) = (-1)^k`. -/
lemma eisenHeckePsi_ramified_three (k : ℕ) : eisenHeckePsi k ⟨2, 1⟩ = (-1 : ℂ) ^ k := by
  have h6 : (⟨2, 1⟩ : EisenInt) ^ 6 = ⟨-27, 0⟩ := by
    rw [show (6 : ℕ) = 3 * 2 by norm_num, pow_mul, pow_three, pow_two]; ext <;> simp
  have hc6 : (eisenIntToComplex ⟨2, 1⟩) ^ 6 = (-27 : ℂ) := by rw [← map_pow, h6, e2c_eq]; norm_num
  unfold eisenHeckePsi; rw [show eisenNormSq ⟨2, 1⟩ = 3 by norm_num [eisenNormSq]]
  calc (eisenIntToComplex ⟨2, 1⟩) ^ (6 * k) / (((3 : ℤ) : ℝ) : ℂ) ^ (3 * k)
      = ((eisenIntToComplex ⟨2, 1⟩) ^ 6) ^ k / ((3 : ℂ) ^ 3) ^ k := by rw [pow_mul, pow_mul]; push_cast; rfl
    _ = ((-1 : ℂ) * (3 : ℂ) ^ 3) ^ k / ((3 : ℂ) ^ 3) ^ k := by rw [hc6]; norm_num
    _ = ((-1 : ℂ) ^ k * ((3 : ℂ) ^ 3) ^ k) / ((3 : ℂ) ^ 3) ^ k := by rw [mul_pow]
    _ = (-1 : ℂ) ^ k := mul_div_cancel_right₀ _ (pow_ne_zero _ (by norm_num))

lemma eisenHeckePsi_eisenConj (k : ℕ) (α : EisenInt) :
    eisenHeckePsi k (eisenConj α) = starRingEnd ℂ (eisenHeckePsi k α) := by
  have hec : eisenIntToComplex (eisenConj α) = starRingEnd ℂ (eisenIntToComplex α) := Complex.ext
    (by rw [(e2c_re_im (eisenConj α)).1, Complex.conj_re, (e2c_re_im α).1]; simp [eisenConj]; ring)
    (by rw [(e2c_re_im (eisenConj α)).2, Complex.conj_im, (e2c_re_im α).2]; simp [eisenConj])
  have hens : eisenNormSq (eisenConj α) = eisenNormSq α := by unfold eisenNormSq eisenConj; ring
  unfold eisenHeckePsi; rw [hec, hens, map_div₀, map_pow, map_pow, Complex.conj_ofReal]

private lemma eisen_dvd_prime_sq_eq_prime {p : ℕ} (hp : Nat.Prime p) {δ : EisenInt}
    (hδ2 : 2 ≤ eisenNormSq δ) (hsq : eisenNormSq δ * eisenNormSq δ ≤ (p : ℤ) * (p : ℤ))
    (hdvd : δ ∣ ⟨(p : ℤ), 0⟩) : eisenNormSq δ = (p : ℤ) := by
  rcases hdvd with ⟨γ, hγ⟩
  have hmul : (p : ℤ) * (p : ℤ) = eisenNormSq δ * eisenNormSq γ := by
    rw [show (p : ℤ) * (p : ℤ) = eisenNormSq ⟨(p : ℤ), 0⟩ by unfold eisenNormSq; ring, hγ, eisenNormSq_mul]
  set d := (eisenNormSq δ).toNat
  have hd_eq : (d : ℤ) = eisenNormSq δ := Int.toNat_of_nonneg (by linarith)
  have hd2 : 2 ≤ d := by exact_mod_cast (by rwa [hd_eq] : 2 ≤ (d : ℤ))
  have hd_le : d ≤ p := by
    have hdd : d * d ≤ p * p := by zify; rw [hd_eq]; exact hsq
    nlinarith
  have hd_dvd : d ∣ p * p := Int.ofNat_dvd.mp (by rw [hd_eq]; exact ⟨eisenNormSq γ, by push_cast; exact hmul⟩)
  have hm := Nat.minFac_prime (by linarith : d ≠ 1)
  have hdp : d = p := le_antisymm hd_le (((hp.eq_one_or_self_of_dvd d.minFac ((hm.dvd_mul.mp (dvd_trans (Nat.minFac_dvd d) hd_dvd)).elim id id)).resolve_left hm.ne_one) ▸ Nat.minFac_le (by linarith))
  rw [← hd_eq]; exact congrArg Nat.cast hdp

private lemma eisenPrime_of_normSq_prime {piE : EisenInt} (hS : eisenInPrimaryS6 piE)
    {p : ℕ} (hp : Nat.Prime p) (hns : eisenNormSq piE = (p : ℤ)) : isEisenPrimaryPrime piE := by
  rw [eisenPrime_iff_squareCutoff hS (by rw [hns]; exact_mod_cast hp.two_le)]
  intro δ _ hδ2 hsq ⟨γ, hγ⟩; have hmul : (p : ℤ) = eisenNormSq δ * eisenNormSq γ := by rw [← hns, hγ, eisenNormSq_mul]
  rcases hp.eq_one_or_self_of_dvd _ ⟨(eisenNormSq γ).toNat, by rw [← Int.ofNat_inj, Nat.cast_mul, Int.toNat_of_nonneg (eisenNormSq_nonneg δ), Int.toNat_of_nonneg (eisenNormSq_nonneg γ), ← hmul]⟩ with h1 | hp_eq
  · linarith [show eisenNormSq δ = 1 by rw [← Int.toNat_of_nonneg (eisenNormSq_nonneg δ), h1]; rfl]
  · have hδ_eq : eisenNormSq δ = (p : ℤ) := by rw [← Int.toNat_of_nonneg (eisenNormSq_nonneg δ), hp_eq]
    have hp2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
    rw [hns, hδ_eq] at hsq
    nlinarith

lemma eisen_split_prime_exists {p : ℕ} (hp : Nat.Prime p) (hp1 : p % 3 = 1) :
    ∃ piE : EisenInt, isEisenPrimaryPrime piE ∧ eisenNormSq piE = (p : ℤ) := by
  have hp_nd3 : ¬ (3 ∣ p) := fun hd => by rw [Nat.dvd_iff_mod_eq_zero.mp hd] at hp1; norm_num at hp1
  have hlock := eisenRotor_realAxis_chi3_lock p hp.pos hp_nd3
  have hchi : chi3Int (p : ℤ) = 1 := by unfold chi3Int; rw [show ((p : ℤ) % 3) = 1 by exact_mod_cast hp1]; norm_num
  have heven : (-1 : ℤ) ^ eisenBigOmega ⟨(p : ℤ), 0⟩ = 1 := by simpa [hchi] using congrArg EisenInt.re (hlock.1.symm.trans hlock.2)
  have hnot_pr : ¬ isEisenPrimaryPrime ⟨(p : ℤ), 0⟩ := fun hpr => by rw [eisenBigOmega_prime hpr] at heven; norm_num at heven
  have hnot : ¬ ∀ δ, eisenInPrimaryS6 δ → 2 ≤ eisenNormSq δ → eisenNormSq δ * eisenNormSq δ ≤ eisenNormSq ⟨(p : ℤ), 0⟩ → ¬ (δ ∣ ⟨(p : ℤ), 0⟩) := fun hall =>
    hnot_pr ((eisenPrime_iff_squareCutoff (α := ⟨(p : ℤ), 0⟩) ⟨Int.natCast_pos.mpr hp.pos, le_rfl⟩ (by unfold eisenNormSq; nlinarith [hp.two_le])).mpr hall)
  push Not at hnot; obtain ⟨piE, hpiS, hpi2, hpisq, hdvd⟩ := hnot
  have hns := eisen_dvd_prime_sq_eq_prime hp hpi2 (by rwa [show eisenNormSq ⟨(p : ℤ), 0⟩ = (p : ℤ) * (p : ℤ) by unfold eisenNormSq; ring] at hpisq) hdvd
  exact ⟨piE, eisenPrime_of_normSq_prime hpiS hp hns, hns⟩

/-- Canonical split Eisenstein prime pair `(π₁, π₂)` in `S₆` for `p ≡ 1 (mod 3)`. -/
noncomputable def eisenSplitPrimePair (p : ℕ) (hp : Nat.Prime p) (hp1 : p % 3 = 1) : EisenInt × EisenInt :=
  let pi1 := Classical.choose (eisen_split_prime_exists hp hp1); (pi1, eisenNormConj pi1)

lemma eisenSplitPrimePair_spec {p : ℕ} (hp : Nat.Prime p) (hp1 : p % 3 = 1) :
    let pr := eisenSplitPrimePair p hp hp1
    isEisenPrimaryPrime pr.1 ∧ isEisenPrimaryPrime pr.2 ∧ eisenNormSq pr.1 = (p : ℤ) ∧ eisenNormSq pr.2 = (p : ℤ) ∧ pr.1 ≠ pr.2 := by
  dsimp only [eisenSplitPrimePair]; let pi1 := Classical.choose (eisen_split_prime_exists hp hp1)
  obtain ⟨hpi1, hpi1_ns⟩ := Classical.choose_spec (eisen_split_prime_exists hp hp1)
  change isEisenPrimaryPrime pi1 at hpi1; change eisenNormSq pi1 = (p : ℤ) at hpi1_ns
  have hpic_ne : eisenConj pi1 ≠ 0 := fun h0 => by
    have h := congrArg eisenNormSq h0; rw [show eisenNormSq (eisenConj pi1) = eisenNormSq pi1 by unfold eisenNormSq eisenConj; ring, hpi1_ns] at h
    simp [eisenNormSq] at h; linarith [hp.pos]
  have hdec := eisenPrimaryDecompose hpic_ne; set pi2 := eisenNormConj pi1
  have hpi2_ns : eisenNormSq pi2 = (p : ℤ) := by
    have h := congrArg eisenNormSq hdec.2.2; rw [eisenNormSq_mul, hdec.1, one_mul] at h
    have hpr2 : pi2 = eisenPrimaryPart (eisenConj pi1) := rfl
    rw [← hpr2, show eisenNormSq (eisenConj pi1) = eisenNormSq pi1 by unfold eisenNormSq eisenConj; ring, hpi1_ns] at h; exact h
  have hpi2 : isEisenPrimaryPrime pi2 := eisenPrime_of_normSq_prime hdec.2.1 hp hpi2_ns
  have hne : pi1 ≠ pi2 := fun heq => by
    have h1 : eisenPrimaryUnit (eisenConj pi1) * pi1 = eisenConj pi1 := by
      nth_rw 2 [show pi1 = eisenPrimaryPart (eisenConj pi1) from heq]; exact hdec.2.2
    have hre_nn : 0 ≤ pi1.re := by linarith [hpi1.1.1, hpi1.1.2]
    rcases (eisenNormSq_eq_one_iff _).mp hdec.1 with h | h | h | h | h | h <;> rw [h] at h1
    · have him := congrArg EisenInt.om h1; simp [eisenConj] at him
      have hsq : pi1.re * pi1.re = (p : ℤ) := by unfold eisenNormSq at hpi1_ns; rw [(by linarith : pi1.om = 0)] at hpi1_ns; linarith
      rcases hp.eq_one_or_self_of_dvd _ ⟨pi1.re.toNat, by zify; rw [Int.toNat_of_nonneg hre_nn, hsq]⟩ with h_1 | h_p
      · have hre1 : pi1.re = 1 := by rw [← Int.toNat_of_nonneg hre_nn, h_1]; rfl
        rw [hre1] at hsq; linarith [hp.two_le]
      · have hrep : pi1.re = (p : ℤ) := by rw [← Int.toNat_of_nonneg hre_nn, h_p]
        rw [hrep] at hsq; nlinarith [hp.two_le]
    · have him := congrArg EisenInt.om h1; simp [eisenConj, eisenZeta6] at him; linarith [hpi1.1.1, hpi1.1.2]
    · have hre := congrArg EisenInt.re h1; simp [eisenConj] at hre; linarith [hpi1.1.1, hpi1.1.2]
    · have hre := congrArg EisenInt.re h1; simp [eisenConj] at hre; linarith [hpi1.1.1, hpi1.1.2]
    · have hre := congrArg EisenInt.re h1; simp [eisenConj] at hre; linarith [hpi1.1.1]
    · have hre := congrArg EisenInt.re h1; simp [eisenConj] at hre
      have h3 : (3 : ℤ) * (pi1.om * pi1.om) = (p : ℤ) := by unfold eisenNormSq at hpi1_ns; rw [(by linarith : pi1.re = 2 * pi1.om)] at hpi1_ns; linarith
      have hd3 : 3 ∣ p := ⟨pi1.om.toNat * pi1.om.toNat, by zify; rw [Int.toNat_of_nonneg hpi1.1.2, h3]⟩
      rw [Nat.dvd_iff_mod_eq_zero.mp hd3] at hp1; norm_num at hp1
  exact ⟨hpi1, hpi2, hpi1_ns, hpi2_ns, hne⟩

/-- Exact split-prime phase representation `ψ^{(6)}_k(π₁) = exp(6 k θ_p i)` for `p ≡ 1 (mod 3)`. -/
lemma eisenHeckePsi_split_eq_exp (k : ℕ) {p : Nat.Primes} (hp1 : p.1 % 3 = 1) :
    let pr := eisenSplitPrimePair p.1 p.2 hp1; let θ_p := (eisenIntToComplex pr.1).arg
    eisenHeckePsi k pr.1 = Complex.exp ((6 * (k : ℝ) * θ_p : ℝ) * Complex.I) ∧
    eisenHeckePsi k pr.2 = starRingEnd ℂ (eisenHeckePsi k pr.1) ∧
    (∀ m : ℕ, (eisenHeckePsi k pr.1) ^ m + (eisenHeckePsi k pr.2) ^ m = ((2 * Real.cos (6 * (k : ℝ) * (m : ℝ) * θ_p) : ℝ) : ℂ)) := by
  dsimp only; set pr := eisenSplitPrimePair p.1 p.2 hp1; set θ_p := (eisenIntToComplex pr.1).arg; have hsp := eisenSplitPrimePair_spec p.2 hp1
  have hnorm_sq : (‖eisenIntToComplex pr.1‖ : ℂ) ^ 2 = ((eisenNormSq pr.1 : ℝ) : ℂ) := by rw [← Complex.ofReal_pow, e2c_norm_sq]
  have hden_ne : ((eisenNormSq pr.1 : ℝ) : ℂ) ^ (3 * k) ≠ 0 := by rw [hsp.2.2.1]; exact pow_ne_zero _ (by exact_mod_cast p.2.ne_zero)
  have hpsi1 : eisenHeckePsi k pr.1 = Complex.exp ((6 * (k : ℝ) * θ_p : ℝ) * Complex.I) := by
    unfold eisenHeckePsi; conv_lhs => arg 1; arg 1; rw [← Complex.norm_mul_exp_arg_mul_I (eisenIntToComplex pr.1)]
    rw [mul_pow, ← Complex.exp_natCast_mul, show 6 * k = 2 * (3 * k) by ring, pow_mul, hnorm_sq, mul_div_cancel_left₀ _ hden_ne]; congr 1; push_cast; ring
  have hπc_ne : eisenConj pr.1 ≠ 0 := fun h0 => by
    have h0ns := congrArg eisenNormSq h0; rw [show eisenNormSq (eisenConj pr.1) = eisenNormSq pr.1 by unfold eisenNormSq eisenConj; ring, hsp.2.2.1] at h0ns
    exact p.2.ne_zero (Int.ofNat.inj (by simpa [eisenNormSq] using h0ns))
  have hpsi2 : eisenHeckePsi k pr.2 = starRingEnd ℂ (eisenHeckePsi k pr.1) := by
    have hpr2 : (eisenSplitPrimePair p.1 p.2 hp1).2 = eisenPrimaryPart (eisenConj (eisenSplitPrimePair p.1 p.2 hp1).1) := rfl
    change eisenHeckePsi k (eisenSplitPrimePair p.1 p.2 hp1).2 = _
    rw [hpr2, eisenHeckePsi_primaryPart k hπc_ne, eisenHeckePsi_eisenConj]
  refine ⟨hpsi1, hpsi2, fun m => ?_⟩; rw [hpsi2, ← map_pow]
  have hpow1 : (eisenHeckePsi k pr.1) ^ m = Complex.exp (((6 * (k : ℝ) * (m : ℝ) * θ_p : ℝ) : ℂ) * Complex.I) := by
    rw [hpsi1, ← Complex.exp_natCast_mul]; congr 1; push_cast; ring
  have hadd_conj : ∀ w : ℂ, w + starRingEnd ℂ w = ((2 * w.re : ℝ) : ℂ) := fun w => Complex.ext (by simp; ring) (by simp)
  rw [hadd_conj, hpow1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero]; congr 2; ring

private lemma prime_mod3_trichotomy (p : Nat.Primes) : p.1 = 3 ∨ p.1 % 3 = 1 ∨ p.1 % 3 = 2 := by
  have hlt := Nat.mod_lt p.1 (by norm_num : 0 < 3)
  match hm : p.1 % 3 with
  | 0 => exact Or.inl ((p.2.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero hm)).resolve_left (by norm_num)).symm
  | 1 => exact Or.inr (Or.inl rfl)
  | 2 => exact Or.inr (Or.inr rfl)
  | _ + 3 => rw [hm] at hlt; linarith

/-- Local prime factors, log terms, and Euler-product `L`-function `L(s, ψ^{(6)}_k)` over `ℤ[ω]`. -/
noncomputable def eisenHeckePrimeFactors (k : ℕ) (p : Nat.Primes) : List (ℂ × ℕ) :=
  if p.1 = 3 then [(eisenHeckePsi k ⟨2, 1⟩, 3)]
  else if hp1 : p.1 % 3 = 1 then let pr := eisenSplitPrimePair p.1 p.2 hp1; [(eisenHeckePsi k pr.1, p.1), (eisenHeckePsi k pr.2, p.1)]
  else [(1, p.1 ^ 2)]
noncomputable def eisenHeckeLogTerm (k : ℕ) (p : Nat.Primes) (s : ℂ) : ℂ := ((eisenHeckePrimeFactors k p).map fun cq => negLogTerm cq.1 cq.2 s).sum
noncomputable def eisenHeckeLogTermDeriv (k : ℕ) (p : Nat.Primes) (s : ℂ) : ℂ := ((eisenHeckePrimeFactors k p).map fun cq => negLogTermDeriv cq.1 cq.2 s).sum
noncomputable def eisenHeckeLFunction (k : ℕ) (s : ℂ) : ℂ := Complex.exp (∑' p : Nat.Primes, eisenHeckeLogTerm k p s)

lemma eisenHeckePrimeFactors_specs (k : ℕ) (p : Nat.Primes) :
    (eisenHeckePrimeFactors k p).length ≤ 2 ∧ (∀ cq ∈ eisenHeckePrimeFactors k p, ‖cq.1‖ = 1 ∧ 2 ≤ cq.2 ∧ p.1 ≤ cq.2 ∧ cq.2 ≤ p.1 ^ 2) := by
  have h21_ne : (⟨2, 1⟩ : EisenInt) ≠ 0 := fun h0 => by have := congrArg EisenInt.re h0; norm_num at this
  unfold eisenHeckePrimeFactors; rcases prime_mod3_trichotomy p with hp3 | hp1 | hp2
  · simp only [hp3, ↓reduceIte, List.length_cons, List.length_nil, Nat.reduceAdd, List.mem_singleton]
    exact ⟨by norm_num, fun cq h => by rw [h]; exact ⟨eisenHeckePsi_norm h21_ne, by norm_num, by norm_num, by norm_num⟩⟩
  · have hne3 : p.1 ≠ 3 := fun h => by rw [h] at hp1; norm_num at hp1
    have hsp := eisenSplitPrimePair_spec p.2 hp1
    simp only [hne3, ↓reduceIte, hp1, ↓reduceDIte, List.length_cons, List.length_nil, Nat.reduceAdd, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨by norm_num, by rintro cq (rfl | rfl) <;> [exact ⟨eisenHeckePsi_norm (s6_ne_zero hsp.1.1), p.2.two_le, le_rfl, by nlinarith [p.2.two_le]⟩; exact ⟨eisenHeckePsi_norm (s6_ne_zero hsp.2.1.1), p.2.two_le, le_rfl, by nlinarith [p.2.two_le]⟩]⟩
  · have hne3 : p.1 ≠ 3 := fun h => by rw [h] at hp2; norm_num at hp2
    have hne1 : ¬ p.1 % 3 = 1 := fun h => by rw [h] at hp2; norm_num at hp2
    simp only [hne3, ↓reduceIte, hne1, ↓reduceDIte, List.length_cons, List.length_nil, Nat.reduceAdd, List.mem_singleton]
    exact ⟨by norm_num, fun cq h => by rw [h]; exact ⟨norm_one, by nlinarith [p.2.two_le], by nlinarith [p.2.two_le], le_rfl⟩⟩

private lemma eisenHeckeLogTerm_summable {k : ℕ} {s : ℂ} (hs : 1 < s.re) : Summable (fun p : Nat.Primes => eisenHeckeLogTerm k p s) := by
  have h2_lt : (2 : ℝ) ^ (-s.re) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hlog_bd : ∀ {c : ℂ} (hc : ‖c‖ = 1) {q : ℕ} (hq : 2 ≤ q), ‖negLogTerm c q s‖ ≤ (q : ℝ) ^ (-s.re) / (1 - (2 : ℝ) ^ (-s.re)) := fun {c} hc {q} hq => by
    obtain ⟨hnorm, hlt1, _, hhas, _, _, _⟩ := negLogTerm_props hc hq hs
    have hgeom : HasSum (fun m : ℕ => ((q : ℝ) ^ (-s.re)) ^ (m + 1)) ((q : ℝ) ^ (-s.re) / (1 - (q : ℝ) ^ (-s.re))) := by
      convert (hasSum_geometric_of_lt_one (Real.rpow_nonneg (Nat.cast_nonneg q) _) (hnorm ▸ hlt1)).mul_left ((q : ℝ) ^ (-s.re)) using 1 <;> [ (ext m; rw [pow_succ]; ring); rw [div_eq_mul_inv] ]
    have hsm : Summable (fun m : ℕ => ‖(c * (q : ℂ) ^ (-s)) ^ (m + 1) / ((m + 1 : ℕ) : ℂ)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => by rw [norm_div, norm_pow, hnorm, Complex.norm_natCast]; exact div_le_self (pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg q) _) _) (by exact_mod_cast Nat.succ_pos m)) hgeom.summable
    have hle := (norm_tsum_le_tsum_norm hsm).trans (Summable.tsum_le_tsum (fun m => by rw [norm_div, norm_pow, hnorm, Complex.norm_natCast]; exact div_le_self (pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg q) _) _) (by exact_mod_cast Nat.succ_pos m)) hsm hgeom.summable)
    rw [hhas.tsum_eq, hgeom.tsum_eq] at hle
    exact hle.trans (div_le_div_of_nonneg_left (Real.rpow_nonneg (Nat.cast_nonneg q) _) (by linarith) (by linarith [Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 2) (by exact_mod_cast hq : (2 : ℝ) ≤ q) (by linarith : -s.re ≤ 0)]))
  have hmaj : Summable (fun p : Nat.Primes => (2 : ℝ) * (p.1 : ℝ) ^ (-s.re) / (1 - (2 : ℝ) ^ (-s.re))) :=
    ((((Real.summable_nat_rpow_inv.mpr hs).subtype Nat.Prime).congr fun p => by dsimp only [Function.comp_def]; rw [Real.rpow_neg (Nat.cast_nonneg p.1)]).mul_left 2).div_const (1 - (2 : ℝ) ^ (-s.re))
  refine (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_) hmaj).of_norm
  obtain ⟨hlen, hmem⟩ := eisenHeckePrimeFactors_specs k p; have hlenR : ((eisenHeckePrimeFactors k p).length : ℝ) ≤ 2 := by exact_mod_cast hlen
  refine (list_map_norm_sum_le _ _ ((p.1 : ℝ) ^ (-s.re) / (1 - (2 : ℝ) ^ (-s.re))) fun cq hcq => ?_).trans ((mul_le_mul_of_nonneg_right hlenR (by positivity)).trans_eq (by ring))
  obtain ⟨hc1, hq2, hpq, _⟩ := hmem cq hcq
  exact (hlog_bd hc1 hq2).trans (div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (by exact_mod_cast p.2.pos) (by exact_mod_cast hpq) (by linarith)) (by linarith))

private lemma eisenHeckeLogTermDeriv_bound {m : ℕ} {s₀ : ℝ} (hs₀ : 1 < s₀) {y : ℂ} (hy : s₀ ≤ y.re) (p : Nat.Primes) :
    let ε := (s₀ - 1) / 2
    ‖eisenHeckeLogTermDeriv m p y‖ ≤ (4 / (1 - (2 : ℝ) ^ (-s₀))) * ((1 / ε) * ((p.1 : ℝ) ^ (1 + ε))⁻¹) := by
  dsimp only
  set ε := (s₀ - 1) / 2
  have hε : 0 < ε := by positivity
  obtain ⟨hlen, hmem⟩ := eisenHeckePrimeFactors_specs m p
  have h2_lt : (2 : ℝ) ^ (-s₀) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h1 : 1 < y.re := hs₀.trans_le hy; have hp_pos : (0 : ℝ) < (p.1 : ℝ) := Nat.cast_pos.mpr p.2.pos
  have hbd1 : ‖eisenHeckeLogTermDeriv m p y‖ ≤ (4 / (1 - (2 : ℝ) ^ (-s₀))) * (Real.log (p.1 : ℝ) * (p.1 : ℝ) ^ (-s₀)) := by
    refine (list_map_norm_sum_le _ _ (2 * Real.log (p.1 : ℝ) * (p.1 : ℝ) ^ (-s₀) / (1 - (2 : ℝ) ^ (-s₀))) fun cq hcq => ?_).trans ?_
    · obtain ⟨hc1, hq2, hpq, hqp2⟩ := hmem cq hcq
      have hlog_le : Real.log (cq.2 : ℝ) ≤ 2 * Real.log (p.1 : ℝ) := (Real.log_le_log (by exact_mod_cast (by linarith : 0 < cq.2)) (by exact_mod_cast hqp2 : (cq.2 : ℝ) ≤ (p.1 : ℝ) ^ 2)).trans_eq (by rw [Real.log_pow, Nat.cast_ofNat])
      have hpow_le : (cq.2 : ℝ) ^ (-s₀) ≤ (p.1 : ℝ) ^ (-s₀) := Real.rpow_le_rpow_of_nonpos (by exact_mod_cast p.2.pos) (by exact_mod_cast hpq) (by linarith)
      exact ((negLogTerm_props hc1 hq2 h1).2.2.2.2.2.2 hs₀ hy).trans (div_le_div_of_nonneg_right ((mul_le_mul hlog_le hpow_le (by positivity) (by positivity)).trans_eq (by ring)) (by linarith))
    · have hnn : 0 ≤ 2 * Real.log (p.1 : ℝ) * (p.1 : ℝ) ^ (-s₀) / (1 - (2 : ℝ) ^ (-s₀)) := by have := Real.log_nonneg (by exact_mod_cast p.2.one_lt.le : (1 : ℝ) ≤ p.1); positivity
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hlen : ((eisenHeckePrimeFactors m p).length : ℝ) ≤ 2) hnn).trans_eq (by ring)
  have hlog : Real.log (p.1 : ℝ) ≤ (1 / ε) * (p.1 : ℝ) ^ ε := by
    have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hp_pos ε); rw [Real.log_rpow hp_pos] at h
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hε]; linarith
  have hpow : (p.1 : ℝ) ^ ε * (p.1 : ℝ) ^ (-s₀) = ((p.1 : ℝ) ^ (1 + ε))⁻¹ := by rw [← Real.rpow_add hp_pos, ← Real.rpow_neg hp_pos.le]; congr 1; ring
  have hC0 : 0 ≤ 4 / (1 - (2 : ℝ) ^ (-s₀)) := div_nonneg (by norm_num) (by linarith)
  exact hbd1.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlog (by positivity)) hC0).trans_eq (by rw [mul_assoc _ ((p.1 : ℝ) ^ ε), hpow]))

/-- **Exact 3-Channel `-L'/L(s, ψ^{(6)}_k)` Prime-Power Decomposition (`Re(s) > 1`):**
    1. `p = 3` (ramified): `(-1)^((m+1)k) * log 3 * 3^{-((m+1)s)}`;
    2. `p % 3 = 1` (split): `2 cos(6 k (m+1) θ_p) * log p * p^{-((m+1)s)}`;
    3. `p % 3 = 2` (inert, including **`q = 2`**): constant `2 log q * q^{-2(m+1)s}` independent of `k`. -/
theorem eisenHecke_threeChannel_logDeriv (k : ℕ) {s : ℂ} (hs : 1 < s.re) :
    (-deriv (eisenHeckeLFunction k) s / eisenHeckeLFunction k s = -∑' p : Nat.Primes, eisenHeckeLogTermDeriv k p s) ∧
    (∀ p : Nat.Primes,
      (p.1 = 3 → HasSum (fun m : ℕ => (-1 : ℂ) ^ ((m + 1) * k) * (Real.log (3 : ℝ) : ℂ) * (3 : ℂ) ^ (-(((m + 1 : ℕ) : ℂ) * s))) (-eisenHeckeLogTermDeriv k p s)) ∧
      (∀ hp1 : p.1 % 3 = 1, let pr := eisenSplitPrimePair p.1 p.2 hp1; let θ_p := (eisenIntToComplex pr.1).arg
        HasSum (fun m : ℕ => ((2 * Real.cos (6 * (k : ℝ) * ((m + 1 : ℕ) : ℝ) * θ_p) : ℝ) : ℂ) * (Real.log (p.1 : ℝ) : ℂ) * (p.1 : ℂ) ^ (-(((m + 1 : ℕ) : ℂ) * s))) (-eisenHeckeLogTermDeriv k p s)) ∧
      (p.1 % 3 = 2 → (∀ k' : ℕ, -eisenHeckeLogTermDeriv k p s = -eisenHeckeLogTermDeriv k' p s) ∧
        HasSum (fun m : ℕ => (2 : ℂ) * (Real.log (p.1 : ℝ) : ℂ) * (p.1 : ℂ) ^ (-(2 * ((m + 1 : ℕ) : ℂ) * s))) (-eisenHeckeLogTermDeriv k p s))) ∧
    ((-eisenHeckeLogTermDeriv k ⟨2, Nat.prime_two⟩ s = -eisenHeckeLogTermDeriv 0 ⟨2, Nat.prime_two⟩ s) ∧
      -eisenHeckeLogTermDeriv k ⟨2, Nat.prime_two⟩ s = ∑' m : ℕ, (2 : ℂ) * (Real.log (2 : ℝ) : ℂ) * (2 : ℂ) ^ (-(2 * ((m + 1 : ℕ) : ℂ) * s))) := by
  have hlogd : -deriv (eisenHeckeLFunction k) s / eisenHeckeLFunction k s = -∑' p : Nat.Primes, eisenHeckeLogTermDeriv k p s := by
    let s₀ : ℝ := (1 + s.re) / 2; have hs₀_def : s₀ = (1 + s.re) / 2 := rfl
    have hs₀ : 1 < s₀ := by linarith [hs₀_def]
    have hs₀_s : s₀ < s.re := by linarith [hs₀_def]
    let ε : ℝ := (s₀ - 1) / 2; have hε_def : ε = (s₀ - 1) / 2 := rfl
    have hu : Summable (fun p : Nat.Primes => (4 / (1 - (2 : ℝ) ^ (-s₀))) * ((1 / ε) * ((p.1 : ℝ) ^ (1 + ε))⁻¹)) :=
      (((Real.summable_nat_rpow_inv.mpr (by linarith [hs₀, hε_def] : 1 < 1 + ε)).subtype Nat.Prime).mul_left (1 / ε)).mul_left _
    have hhas : HasDerivAt (fun z : ℂ => ∑' p : Nat.Primes, eisenHeckeLogTerm k p z) (∑' p : Nat.Primes, eisenHeckeLogTermDeriv k p s) s :=
      hasDerivAt_tsum_of_isPreconnected hu (isOpen_lt continuous_const Complex.continuous_re) (convex_halfSpace_re_gt s₀).isPreconnected
        (fun p y hy => by
          have hhd : ∀ (l : List (ℂ × ℕ)), (∀ cq ∈ l, ‖cq.1‖ = 1 ∧ 2 ≤ cq.2) →
              HasDerivAt (fun z => (l.map fun cq => negLogTerm cq.1 cq.2 z).sum) ((l.map fun cq => negLogTermDeriv cq.1 cq.2 y).sum) y := fun l hl => by
            induction l with | nil => simp [hasDerivAt_const] | cons x xs ih =>
              simp only [List.map_cons, List.sum_cons]
              exact (negLogTerm_props (hl x List.mem_cons_self).1 (hl x List.mem_cons_self).2 (hs₀.trans hy)).2.2.2.2.1.add (ih fun q hq => hl q (List.mem_cons_of_mem _ hq))
          exact hhd _ fun cq hcq => let ⟨hc1, hq2, _⟩ := (eisenHeckePrimeFactors_specs k p).2 cq hcq; ⟨hc1, hq2⟩)
        (fun p y hy => eisenHeckeLogTermDeriv_bound hs₀ (hy : s₀ < y.re).le p) hs₀_s (eisenHeckeLogTerm_summable hs) hs₀_s
    have hd := (hhas.cexp).congr_of_eventuallyEq (Filter.eventually_of_mem ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs) fun _ _ => rfl)
    change -deriv (fun z => Complex.exp (∑' p : Nat.Primes, eisenHeckeLogTerm k p z)) s / Complex.exp (∑' p : Nat.Primes, eisenHeckeLogTerm k p s) = _
    rw [hd.deriv]; field_simp [Complex.exp_ne_zero _]
  have hchan : ∀ p : Nat.Primes,
      (p.1 = 3 → HasSum (fun m : ℕ => (-1 : ℂ) ^ ((m + 1) * k) * (Real.log (3 : ℝ) : ℂ) * (3 : ℂ) ^ (-(((m + 1 : ℕ) : ℂ) * s))) (-eisenHeckeLogTermDeriv k p s)) ∧
      (∀ hp1 : p.1 % 3 = 1, let pr := eisenSplitPrimePair p.1 p.2 hp1; let θ_p := (eisenIntToComplex pr.1).arg
        HasSum (fun m : ℕ => ((2 * Real.cos (6 * (k : ℝ) * ((m + 1 : ℕ) : ℝ) * θ_p) : ℝ) : ℂ) * (Real.log (p.1 : ℝ) : ℂ) * (p.1 : ℂ) ^ (-(((m + 1 : ℕ) : ℂ) * s))) (-eisenHeckeLogTermDeriv k p s)) ∧
      (p.1 % 3 = 2 → (∀ k' : ℕ, -eisenHeckeLogTermDeriv k p s = -eisenHeckeLogTermDeriv k' p s) ∧
        HasSum (fun m : ℕ => (2 : ℂ) * (Real.log (p.1 : ℝ) : ℂ) * (p.1 : ℂ) ^ (-(2 * ((m + 1 : ℕ) : ℂ) * s))) (-eisenHeckeLogTermDeriv k p s)) := by
    intro p; refine ⟨fun hp3 => ?_, fun hp1 => ?_, fun hp2 => ?_⟩
    · have htd : eisenHeckeLogTermDeriv k p s = negLogTermDeriv ((-1 : ℂ) ^ k) 3 s := by
        unfold eisenHeckeLogTermDeriv eisenHeckePrimeFactors; simp only [hp3, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, eisenHeckePsi_ramified_three]
      rw [htd]; refine (negLogTerm_props (by rw [norm_pow, norm_neg, norm_one, one_pow] : ‖(-1 : ℂ) ^ k‖ = 1) (by norm_num : (2 : ℕ) ≤ 3) hs).2.2.2.2.2.1.congr_fun fun m => ?_
      rw [mul_pow, ← pow_mul, mul_comm k (m + 1), ← Complex.cpow_nat_mul, show ((m + 1 : ℕ) : ℂ) * (-s) = -(((m + 1 : ℕ) : ℂ) * s) by ring]; push_cast; ring
    · dsimp only; set pr := eisenSplitPrimePair p.1 p.2 hp1; set θ_p := (eisenIntToComplex pr.1).arg
      have hne3 : p.1 ≠ 3 := fun h => by rw [h] at hp1; norm_num at hp1
      have htd : -eisenHeckeLogTermDeriv k p s = (-negLogTermDeriv (eisenHeckePsi k pr.1) p.1 s) + (-negLogTermDeriv (eisenHeckePsi k pr.2) p.1 s) := by
        unfold eisenHeckeLogTermDeriv eisenHeckePrimeFactors; rw [ite_eq_right hne3, dite_eq_left hp1]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, neg_add]; rfl
      rw [htd]; have hsp := eisenSplitPrimePair_spec p.2 hp1
      have h1 := (negLogTerm_props (eisenHeckePsi_norm (k := k) (s6_ne_zero hsp.1.1)) p.2.two_le hs).2.2.2.2.2.1
      have h2 := (negLogTerm_props (eisenHeckePsi_norm (k := k) (s6_ne_zero hsp.2.1.1)) p.2.two_le hs).2.2.2.2.2.1
      refine (h1.add h2).congr_fun fun m => ?_
      rw [mul_pow, mul_pow, ← Complex.cpow_nat_mul, show ((m + 1 : ℕ) : ℂ) * (-s) = -(((m + 1 : ℕ) : ℂ) * s) by ring]; symm
      calc (Real.log (p.1 : ℝ) : ℂ) * (eisenHeckePsi k pr.1 ^ (m + 1) * (p.1 : ℂ) ^ (-(((m + 1 : ℕ) : ℂ) * s))) +
            (Real.log (p.1 : ℝ) : ℂ) * (eisenHeckePsi k pr.2 ^ (m + 1) * (p.1 : ℂ) ^ (-(((m + 1 : ℕ) : ℂ) * s)))
          = (eisenHeckePsi k pr.1 ^ (m + 1) + eisenHeckePsi k pr.2 ^ (m + 1)) * (Real.log (p.1 : ℝ) : ℂ) * (p.1 : ℂ) ^ (-(((m + 1 : ℕ) : ℂ) * s)) := by ring
        _ = ((2 * Real.cos (6 * (k : ℝ) * ((m + 1 : ℕ) : ℝ) * θ_p) : ℝ) : ℂ) * (Real.log (p.1 : ℝ) : ℂ) * (p.1 : ℂ) ^ (-(((m + 1 : ℕ) : ℂ) * s)) := by rw [(eisenHeckePsi_split_eq_exp k hp1).2.2 (m + 1)]
    · have hne3 : p.1 ≠ 3 := fun h => by rw [h] at hp2; norm_num at hp2
      have hne1 : p.1 % 3 ≠ 1 := fun h => by rw [h] at hp2; norm_num at hp2
      have htd : ∀ m : ℕ, -eisenHeckeLogTermDeriv m p s = -negLogTermDeriv 1 (p.1 ^ 2) s := fun m => by
        unfold eisenHeckeLogTermDeriv eisenHeckePrimeFactors; simp only [hne3, ite_false, hne1, dite_false, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      refine ⟨fun k' => (htd k).trans (htd k').symm, ?_⟩; rw [htd k]
      have hp0 : ((p.1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast p.2.ne_zero
      have hp2s : ((p.1 ^ 2 : ℕ) : ℂ) ^ (-s) = (p.1 : ℂ) ^ (-(2 : ℂ) * s) := by
        rw [Nat.cast_pow, sq]; change (((p.1 : ℝ) : ℂ) * ((p.1 : ℝ) : ℂ)) ^ (-s) = ((p.1 : ℝ) : ℂ) ^ (-(2 : ℂ) * s)
        rw [Complex.ofReal_mul_cpow (Nat.cast_nonneg p.1), ← Complex.cpow_add _ _ hp0]; congr 1; ring
      refine (negLogTerm_props (norm_one : ‖(1 : ℂ)‖ = 1) (by nlinarith [p.2.two_le]) hs).2.2.2.2.2.1.congr_fun fun m => ?_
      rw [one_mul, hp2s, ← Complex.cpow_nat_mul, Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
      rw [show ((m + 1 : ℕ) : ℂ) * (-(2 : ℂ) * s) = -(2 * ((m + 1 : ℕ) : ℂ) * s) by ring]; push_cast; ring
  have hq2 := (hchan ⟨2, Nat.prime_two⟩).2.2 (by norm_num); exact ⟨hlogd, hchan, hq2.1 0, hq2.2.tsum_eq.symm⟩

-- ============================================================================
-- SECTION 2: SMOOTH HANN ZERO-MODE VANISHING, POISSON SUMMATION & `R6-GUARD-KS2`
-- ============================================================================

/-- Continuous Hann window `hannCont(u) = 1 + cos(π u)` on `[-1, 1]` and `0` outside. -/
noncomputable def hannCont (u : ℝ) : ℝ := if u ∈ Set.Icc (-1 : ℝ) 1 then 1 + Real.cos (Real.pi * u) else 0

private lemma hannCont_eq_clamped (u : ℝ) : hannCont u = 1 + Real.cos (Real.pi * max (-1) (min 1 u)) := by
  unfold hannCont; simp only [Set.mem_Icc]
  by_cases h1 : -1 ≤ u
  · by_cases h2 : u ≤ 1
    · rw [ite_eq_left ⟨h1, h2⟩, min_eq_right h2, max_eq_right h1]
    · rw [ite_eq_right (fun h => h2 h.2), min_eq_left (lt_of_not_ge h2).le, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1), mul_one, Real.cos_pi]; ring
  · rw [ite_eq_right (fun h => h1 h.1), min_eq_right (by linarith : u ≤ 1), max_eq_left (lt_of_not_ge h1).le, mul_neg_one, Real.cos_neg, Real.cos_pi]; ring

theorem hannCont_props_and_zero_mode :
    (∀ u : ℝ, 0 ≤ hannCont u) ∧ Continuous hannCont ∧ (∀ u : ℝ, hannCont (-u) = hannCont u) ∧
    (hannCont (-1) = 0 ∧ hannCont 1 = 0 ∧ hannCont 0 = 2) ∧ (∀ K : ℕ, hannFamilyWeight K 0 = 0) ∧
    (∀ (K k : ℕ), k ≤ K + 1 → hannFamilyWeight K k = hannCont (2 * ((k : ℝ) / ((K : ℝ) + 1)) - 1) / ((K : ℝ) + 1)) ∧
    (∀ (K : ℕ) (φ : ℝ), ∑ k ∈ Finset.Icc 0 K, hannFamilyWeight K k * (2 * Real.cos ((k : ℝ) * φ)) = hannFamilyAvg K φ) := by
  refine ⟨fun u => by unfold hannCont; split_ifs <;> linarith [Real.neg_one_le_cos (Real.pi * u)],
    by rw [show hannCont = fun u => 1 + Real.cos (Real.pi * max (-1) (min 1 u)) from funext hannCont_eq_clamped]; fun_prop,
    fun u => ?_, ⟨by unfold hannCont; simp [Real.cos_pi], by unfold hannCont; simp [Real.cos_pi], by unfold hannCont; simp; norm_num⟩,
    fun K => by simp [hannFamilyWeight], fun K k hk => ?_, fun K φ => ?_⟩
  · unfold hannCont; have hiff : -u ∈ Set.Icc (-1 : ℝ) 1 ↔ u ∈ Set.Icc (-1 : ℝ) 1 := by simp only [Set.mem_Icc]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1
    · rw [ite_eq_left (hiff.mpr hu), ite_eq_left hu, mul_neg, Real.cos_neg]
    · rw [ite_eq_right (mt hiff.mp hu), ite_eq_right hu]
  · have hN_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
    have hmem : 2 * ((k : ℝ) / ((K : ℝ) + 1)) - 1 ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨by linarith [div_nonneg (Nat.cast_nonneg k) hN_pos.le], by linarith [(div_le_one hN_pos).mpr (by exact_mod_cast hk : (k : ℝ) ≤ (K : ℝ) + 1)]⟩
    unfold hannCont hannFamilyWeight; rw [ite_eq_left hmem]
    have hcos : Real.cos (Real.pi * (2 * ((k : ℝ) / ((K : ℝ) + 1)) - 1)) = -Real.cos (2 * (Real.pi * (k : ℝ) / ((K : ℝ) + 1))) := by
      rw [show Real.pi * (2 * ((k : ℝ) / ((K : ℝ) + 1)) - 1) = 2 * (Real.pi * (k : ℝ) / ((K : ℝ) + 1)) - Real.pi by ring, Real.cos_sub, Real.cos_pi, Real.sin_pi]; ring
    rw [hcos, Real.sin_sq_eq_half_sub]; ring
  · have h0_notin : (0 : ℕ) ∉ Finset.Icc 1 K := fun h => by simp at h
    have hsplit : Finset.Icc 0 K = insert 0 (Finset.Icc 1 K) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]
      exact ⟨fun ⟨_, hm⟩ => (Nat.eq_zero_or_pos m).elim Or.inl fun hpos => Or.inr ⟨hpos, hm⟩,
        fun h => h.elim (fun hm0 => by rw [hm0]; exact ⟨Nat.zero_le 0, Nat.zero_le _⟩) fun ⟨_, hm⟩ => ⟨Nat.zero_le _, hm⟩⟩
    rw [hsplit, Finset.sum_insert h0_notin]; simp [hannFamilyWeight]; rfl

/-- Zero-mode vanishing theorem `w(0) = 0` for both continuous boundary and discrete Hann weight. -/
theorem hannAvg_zero_mode_vanishes (K : ℕ) (φ : ℝ) :
    hannCont (-1) = 0 ∧ hannCont 1 = 0 ∧ hannFamilyWeight K 0 = 0 ∧
    ∑ k ∈ Finset.Icc 0 K, hannFamilyWeight K k * (2 * Real.cos ((k : ℝ) * φ)) = hannFamilyAvg K φ :=
  ⟨hannCont_props_and_zero_mode.2.2.2.1.1, hannCont_props_and_zero_mode.2.2.2.1.2.1,
    hannCont_props_and_zero_mode.2.2.2.2.1 K, hannCont_props_and_zero_mode.2.2.2.2.2.2 K φ⟩

/-- Gaussian-regularized Hann family kernel `(1 - cos(2π u / N)) exp(-a u²) (2 cos(φ u))`. -/
noncomputable def hannGaussianTest (a N φ u : ℝ) : ℂ :=
  (((1 - Real.cos (2 * Real.pi / N * u)) * Real.exp (-a * u ^ 2) * (2 * Real.cos (φ * u)) : ℝ) : ℂ)

noncomputable def gaussCosMod (a ω u : ℝ) : ℂ := ((Real.exp (-a * u ^ 2) * (2 * Real.cos (ω * u)) : ℝ) : ℂ)

private lemma ofReal_pi_div_cpow_half {a : ℝ} (ha : 0 < a) :
    ((Real.pi : ℂ) / (a : ℂ)) ^ (1 / 2 : ℂ) = ((Real.sqrt (Real.pi / a) : ℝ) : ℂ) := by
  rw [← Complex.ofReal_div, Real.sqrt_eq_rpow, Complex.ofReal_cpow (div_pos Real.pi_pos ha).le]; push_cast; rfl

private lemma fourier_gaussCosMod {a : ℝ} (ha : 0 < a) (ω ξ : ℝ) :
    Integrable (fun u : ℝ => Complex.exp (((-2 * Real.pi * u * ξ : ℝ) : ℂ) * Complex.I) * gaussCosMod a ω u) ∧
    𝓕 (gaussCosMod a ω) ξ =
      ((Real.sqrt (Real.pi / a) * (Real.exp (-(2 * Real.pi * ξ - ω) ^ 2 / (4 * a)) + Real.exp (-(2 * Real.pi * ξ + ω) ^ 2 / (4 * a))) : ℝ) : ℂ) := by
  let E : ℝ → ℝ → ℂ := fun w u => Complex.exp (((-2 * Real.pi * u * ξ : ℝ) : ℂ) * Complex.I) * (Complex.exp ((-a * u ^ 2 : ℝ) : ℂ) * Complex.exp (((w * u : ℝ) : ℂ) * Complex.I))
  have hE_eq : ∀ w u : ℝ, E w u = Complex.exp (Complex.I * ((w - 2 * Real.pi * ξ : ℝ) : ℂ) * (u : ℂ)) * Complex.exp (-(a : ℂ) * (u : ℂ) ^ 2) := fun w u => by
    dsimp only [E]
    rw [mul_comm (Complex.exp ((-a * u ^ 2 : ℝ) : ℂ)), ← mul_assoc, ← Complex.exp_add]
    congr 2 <;> [push_cast; push_cast] <;> ring
  have hE_int : ∀ w : ℝ, Integrable (E w) := fun w =>
    (integrable_cexp_quadratic (show (0 : ℝ) < (a : ℂ).re by simpa using ha) (((w - 2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) 0).congr
      (Eventually.of_forall fun u => by dsimp only; rw [hE_eq w u, ← Complex.exp_add]; congr 1; ring)
  have hE_val : ∀ w : ℝ, ∫ u : ℝ, E w u = ((Real.sqrt (Real.pi / a) * Real.exp (-(2 * Real.pi * ξ - w) ^ 2 / (4 * a)) : ℝ) : ℂ) := fun w => by
    simp_rw [hE_eq w]
    rw [fourierIntegral_gaussian (show (0 : ℝ) < (a : ℂ).re by simpa using ha) ((w - 2 * Real.pi * ξ : ℝ) : ℂ), ofReal_pi_div_cpow_half ha, Complex.ofReal_mul]
    congr 1; rw [Complex.ofReal_exp]; congr 1; push_cast; field_simp [ha.ne']; ring
  have hsplit : ∀ u : ℝ, Complex.exp (((-2 * Real.pi * u * ξ : ℝ) : ℂ) * Complex.I) * gaussCosMod a ω u = E ω u + E (-ω) u := fun u => by
    have h2c : ((2 * Real.cos (ω * u) : ℝ) : ℂ) = Complex.exp (((ω * u : ℝ) : ℂ) * Complex.I) + Complex.exp ((((-ω) * u : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, neg_mul, Real.cos_neg, Real.sin_neg]; push_cast; ring
    dsimp only [E]; unfold gaussCosMod; rw [Complex.ofReal_mul (Real.exp (-a * u ^ 2)), Complex.ofReal_exp, h2c]; ring
  refine ⟨(hE_int ω).add (hE_int (-ω)) |>.congr (Eventually.of_forall fun u => (hsplit u).symm), ?_⟩
  rw [Real.fourier_real_eq_integral_exp_smul]; simp_rw [smul_eq_mul, hsplit, MeasureTheory.integral_add (hE_int ω) (hE_int (-ω)), hE_val ω, hE_val (-ω), sub_neg_eq_add]
  push_cast; ring

private lemma isBigO_exp_neg_sq {c : ℝ} (hc : 0 < c) : (fun u : ℝ => Real.exp (-c * u ^ 2)) =O[cocompact ℝ] fun u : ℝ => |u| ^ (-(2 : ℝ)) := by
  rw [Asymptotics.isBigO_iff]; refine ⟨1 / c, ?_⟩
  have hev : ∀ᶠ u : ℝ in cocompact ℝ, 1 ≤ |u| := by
    rw [cocompact_eq_atBot_atTop, Filter.eventually_sup]
    exact ⟨by filter_upwards [eventually_le_atBot (-1 : ℝ)] with u hu; exact (by linarith : 1 ≤ -u).trans (neg_le_abs u),
      by filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu; exact hu.trans (le_abs_self u)⟩
  filter_upwards [hev] with u hu
  have hu_pos : 0 < |u| := by linarith
  have h1u : (1 : ℝ) ≤ u ^ 2 := by rw [← sq_abs u]; nlinarith
  have hcu2 : 0 < c * u ^ 2 := by positivity
  have hinv : Real.exp (-c * u ^ 2) ≤ (c * u ^ 2)⁻¹ := by rw [show -c * u ^ 2 = -(c * u ^ 2) by ring, Real.exp_neg]; exact inv_anti₀ hcu2 (by linarith [Real.add_one_le_exp (c * u ^ 2)])
  have hrp : |u| ^ (-(2 : ℝ)) = (u ^ 2)⁻¹ := by rw [show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hu_pos.le, Real.rpow_natCast, sq_abs]
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.rpow_nonneg hu_pos.le _), hrp]; exact hinv.trans_eq (by rw [mul_inv, one_div])

private lemma isBigO_shifted_gauss {a : ℝ} (ha : 0 < a) (ω : ℝ) :
    (fun ξ : ℝ => Real.exp (-(2 * Real.pi * ξ - ω) ^ 2 / (4 * a))) =O[cocompact ℝ] fun ξ : ℝ => |ξ| ^ (-(2 : ℝ)) := by
  refine Asymptotics.IsBigO.trans ?_ (isBigO_exp_neg_sq (show 0 < Real.pi ^ 2 / (4 * a) by positivity))
  rw [Asymptotics.isBigO_iff]; refine ⟨1, ?_⟩
  have hev : ∀ᶠ ξ : ℝ in cocompact ℝ, |ω| / Real.pi + 1 ≤ |ξ| := by
    rw [cocompact_eq_atBot_atTop, Filter.eventually_sup]
    exact ⟨by filter_upwards [eventually_le_atBot (-(|ω| / Real.pi + 1))] with ξ hξ; exact (by linarith : |ω| / Real.pi + 1 ≤ -ξ).trans (neg_le_abs ξ),
      by filter_upwards [eventually_ge_atTop (|ω| / Real.pi + 1)] with ξ hξ; exact hξ.trans (le_abs_self ξ)⟩
  filter_upwards [hev] with ξ hξ
  have hω_le : |ω| ≤ Real.pi * |ξ| := by have h := mul_le_mul_of_nonneg_left (by linarith : |ω| / Real.pi ≤ |ξ|) Real.pi_pos.le; rwa [mul_div_cancel₀ _ Real.pi_pos.ne'] at h
  have habs : Real.pi * |ξ| ≤ |2 * Real.pi * ξ - ω| := by have htri := abs_sub_abs_le_abs_sub (2 * Real.pi * ξ) ω; rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at htri; linarith
  have hsq : Real.pi ^ 2 * ξ ^ 2 ≤ (2 * Real.pi * ξ - ω) ^ 2 := by rw [← sq_abs ξ, ← sq_abs (2 * Real.pi * ξ - ω), ← mul_pow]; exact pow_le_pow_left₀ (by positivity) habs 2
  rw [one_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.mpr (by rw [show -(Real.pi ^ 2 / (4 * a)) * ξ ^ 2 = -(Real.pi ^ 2 * ξ ^ 2) / (4 * a) by ring]; exact div_le_div_of_nonneg_right (by linarith) (by positivity))

/-- **Smooth Hann Gaussian-Regularized Poisson Summation (`Real.tsum_eq_tsum_fourier_of_rpow_decay`):**
    Zero-mode `k = 0` vanishes, Poisson summation holds on `ℤ`, and at `φ = 0` the `m = 0` pole cancels to `O(1/N²)`. -/
theorem hannGaussian_poisson_summation_and_pole_cancellation {a N : ℝ} (ha : 0 < a) (hN : 0 < N) (φ : ℝ) :
    let δ : ℝ := 2 * Real.pi / N
    hannGaussianTest a N φ 0 = 0 ∧
    (∀ ξ : ℝ, 𝓕 (hannGaussianTest a N φ) ξ = 𝓕 (gaussCosMod a φ) ξ - ((1 / 2 : ℝ) : ℂ) * 𝓕 (gaussCosMod a (φ + δ)) ξ - ((1 / 2 : ℝ) : ℂ) * 𝓕 (gaussCosMod a (φ - δ)) ξ) ∧
    (∑' k : ℤ, hannGaussianTest a N φ k = ∑' m : ℤ, 𝓕 (hannGaussianTest a N φ) m) ∧
    (𝓕 (hannGaussianTest a N 0) 0 = ((2 * Real.sqrt (Real.pi / a) * (1 - Real.exp (-(2 * Real.pi / N) ^ 2 / (4 * a))) : ℝ) : ℂ) ∧
     ‖𝓕 (hannGaussianTest a N 0) 0‖ ≤ 2 * Real.sqrt (Real.pi / a) * (Real.pi ^ 2 / (a * N ^ 2))) := by
  dsimp only; set δ : ℝ := 2 * Real.pi / N
  have hF_split : ∀ (ψ ξ : ℝ), 𝓕 (hannGaussianTest a N ψ) ξ = 𝓕 (gaussCosMod a ψ) ξ - ((1 / 2 : ℝ) : ℂ) * 𝓕 (gaussCosMod a (ψ + δ)) ξ - ((1 / 2 : ℝ) : ℂ) * 𝓕 (gaussCosMod a (ψ - δ)) ξ := fun ψ ξ => by
    have hsplit : ∀ u : ℝ, hannGaussianTest a N ψ u = gaussCosMod a ψ u - ((1 / 2 : ℝ) : ℂ) * gaussCosMod a (ψ + δ) u - ((1 / 2 : ℝ) : ℂ) * gaussCosMod a (ψ - δ) u := fun u => by
      have hm := Real.two_mul_cos_mul_cos (ψ * u) (δ * u); rw [show ψ * u - δ * u = (ψ - δ) * u by ring, show ψ * u + δ * u = (ψ + δ) * u by ring] at hm
      have hreal : (1 - Real.cos (δ * u)) * Real.exp (-a * u ^ 2) * (2 * Real.cos (ψ * u)) =
          Real.exp (-a * u ^ 2) * (2 * Real.cos (ψ * u)) - (1 / 2 : ℝ) * (Real.exp (-a * u ^ 2) * (2 * Real.cos ((ψ + δ) * u))) -
          (1 / 2 : ℝ) * (Real.exp (-a * u ^ 2) * (2 * Real.cos ((ψ - δ) * u))) := by
        calc (1 - Real.cos (δ * u)) * Real.exp (-a * u ^ 2) * (2 * Real.cos (ψ * u))
            = Real.exp (-a * u ^ 2) * (2 * Real.cos (ψ * u) - 2 * Real.cos (ψ * u) * Real.cos (δ * u)) := by ring
          _ = _ := by rw [hm]; ring
      unfold hannGaussianTest gaussCosMod; exact_mod_cast hreal
    have i0 := (fourier_gaussCosMod ha ψ ξ).1
    have i1 := ((fourier_gaussCosMod ha (ψ + δ) ξ).1).const_mul ((1 / 2 : ℝ) : ℂ)
    have i2 := ((fourier_gaussCosMod ha (ψ - δ) ξ).1).const_mul ((1 / 2 : ℝ) : ℂ)
    have i01 : Integrable (fun u : ℝ => Complex.exp (((-2 * Real.pi * u * ξ : ℝ) : ℂ) * Complex.I) * gaussCosMod a ψ u -
        ((1 / 2 : ℝ) : ℂ) * (Complex.exp (((-2 * Real.pi * u * ξ : ℝ) : ℂ) * Complex.I) * gaussCosMod a (ψ + δ) u)) := i0.sub i1
    rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]; simp_rw [smul_eq_mul]
    have hmul_rew : (fun u : ℝ => Complex.exp (((-2 * Real.pi * u * ξ : ℝ) : ℂ) * Complex.I) * hannGaussianTest a N ψ u) =
        (fun u : ℝ => Complex.exp (((-2 * Real.pi * u * ξ : ℝ) : ℂ) * Complex.I) * gaussCosMod a ψ u -
          ((1 / 2 : ℝ) : ℂ) * (Complex.exp (((-2 * Real.pi * u * ξ : ℝ) : ℂ) * Complex.I) * gaussCosMod a (ψ + δ) u) -
          ((1 / 2 : ℝ) : ℂ) * (Complex.exp (((-2 * Real.pi * u * ξ : ℝ) : ℂ) * Complex.I) * gaussCosMod a (ψ - δ) u)) :=
      funext fun u => by rw [hsplit u]; ring
    rw [hmul_rew, MeasureTheory.integral_sub i01 i2, MeasureTheory.integral_sub i0 i1, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  have hf_cont : Continuous (hannGaussianTest a N φ) := by unfold hannGaussianTest; fun_prop
  have hf_dec : hannGaussianTest a N φ =O[cocompact ℝ] fun u : ℝ => |u| ^ (-(2 : ℝ)) := by
    refine Asymptotics.IsBigO.trans (Asymptotics.IsBigO.of_bound 4 (Eventually.of_forall fun u => ?_)) (isBigO_exp_neg_sq ha)
    unfold hannGaussianTest; rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), Real.norm_of_nonneg (Real.exp_pos _).le]
    have h1 : |1 - Real.cos (δ * u)| ≤ 2 := abs_le.mpr ⟨by linarith [Real.cos_le_one (δ * u)], by linarith [Real.neg_one_le_cos (δ * u)]⟩
    have h2 : |2 * Real.cos (φ * u)| ≤ 2 := by rw [abs_mul, abs_of_pos (by norm_num)]; linarith [Real.abs_cos_le_one (φ * u)]
    calc |1 - Real.cos (δ * u)| * Real.exp (-a * u ^ 2) * |2 * Real.cos (φ * u)| ≤ 2 * Real.exp (-a * u ^ 2) * 2 := mul_le_mul (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le) h2 (abs_nonneg _) (by positivity)
      _ = 4 * Real.exp (-a * u ^ 2) := by ring
  have hofR : ∀ g : ℝ → ℝ, (g =O[cocompact ℝ] fun ξ : ℝ => |ξ| ^ (-(2 : ℝ))) → (fun ξ : ℝ => (g ξ : ℂ)) =O[cocompact ℝ] fun ξ : ℝ => |ξ| ^ (-(2 : ℝ)) := by
    intro g hg; rw [Asymptotics.isBigO_iff] at hg ⊢; simpa only [Complex.norm_real] using hg
  have hF_cos_dec : ∀ ω : ℝ, 𝓕 (gaussCosMod a ω) =O[cocompact ℝ] fun ξ : ℝ => |ξ| ^ (-(2 : ℝ)) := fun ω => by
    rw [show 𝓕 (gaussCosMod a ω) = fun ξ => ((Real.sqrt (Real.pi / a) : ℝ) : ℂ) * ((Real.exp (-(2 * Real.pi * ξ - ω) ^ 2 / (4 * a)) : ℝ) : ℂ) +
      ((Real.sqrt (Real.pi / a) : ℝ) : ℂ) * ((Real.exp (-(2 * Real.pi * ξ + ω) ^ 2 / (4 * a)) : ℝ) : ℂ) from funext fun ξ => by rw [(fourier_gaussCosMod ha ω ξ).2]; push_cast; ring]
    exact ((hofR _ (isBigO_shifted_gauss ha ω)).const_mul_left _).add (by simpa only [sub_neg_eq_add] using (hofR _ (isBigO_shifted_gauss ha (-ω))).const_mul_left _)
  have hFf_dec : 𝓕 (hannGaussianTest a N φ) =O[cocompact ℝ] fun ξ : ℝ => |ξ| ^ (-(2 : ℝ)) := by
    rw [show 𝓕 (hannGaussianTest a N φ) = fun ξ => 𝓕 (gaussCosMod a φ) ξ - ((1 / 2 : ℝ) : ℂ) * 𝓕 (gaussCosMod a (φ + δ)) ξ - ((1 / 2 : ℝ) : ℂ) * 𝓕 (gaussCosMod a (φ - δ)) ξ from funext (hF_split φ)]
    exact ((hF_cos_dec φ).sub ((hF_cos_dec (φ + δ)).const_mul_left _)).sub ((hF_cos_dec (φ - δ)).const_mul_left _)
  have hpoi := Real.tsum_eq_tsum_fourier_of_rpow_decay hf_cont (by norm_num : (1 : ℝ) < 2) hf_dec hFf_dec 0; simp only [zero_add] at hpoi
  have hRHS : ∑' m : ℤ, 𝓕 (hannGaussianTest a N φ) m * fourier m ((0 : ℝ) : UnitAddCircle) = ∑' m : ℤ, 𝓕 (hannGaussianTest a N φ) m :=
    tsum_congr fun m => by rw [fourier_coe_apply]; simp
  have hF0_eq : 𝓕 (hannGaussianTest a N 0) 0 = ((2 * Real.sqrt (Real.pi / a) * (1 - Real.exp (-(2 * Real.pi / N) ^ 2 / (4 * a))) : ℝ) : ℂ) := by
    rw [hF_split 0 0, zero_add, zero_sub, (fourier_gaussCosMod ha 0 0).2, (fourier_gaussCosMod ha δ 0).2, (fourier_gaussCosMod ha (-δ) 0).2]
    dsimp only [δ]; push_cast
    simp only [mul_zero, sub_zero, add_zero, zero_sub, zero_add, neg_sq,
      show (-(0 : ℂ) ^ 2) = 0 by norm_num, zero_div, Complex.exp_zero]
    ring
  have hF0_bd : ‖𝓕 (hannGaussianTest a N 0) 0‖ ≤ 2 * Real.sqrt (Real.pi / a) * (Real.pi ^ 2 / (a * N ^ 2)) := by
    rw [hF0_eq, Complex.norm_real, Real.norm_eq_abs, show -(2 * Real.pi / N) ^ 2 / (4 * a) = -((2 * Real.pi / N) ^ 2 / (4 * a)) by ring]
    have h1m_nn : 0 ≤ 1 - Real.exp (-((2 * Real.pi / N) ^ 2 / (4 * a))) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
    have h1m_le : 1 - Real.exp (-((2 * Real.pi / N) ^ 2 / (4 * a))) ≤ (2 * Real.pi / N) ^ 2 / (4 * a) := by linarith [Real.add_one_le_exp (-((2 * Real.pi / N) ^ 2 / (4 * a)))]
    rw [abs_of_nonneg (mul_nonneg (by positivity) h1m_nn)]; exact (mul_le_mul_of_nonneg_left h1m_le (by positivity)).trans_eq (by congr 1; field_simp [ha.ne', hN.ne']; ring)
  exact ⟨by unfold hannGaussianTest; simp, hF_split φ, hpoi.trans hRHS, hF0_eq, hF0_bd⟩

/-- **`R6-GUARD-KS2`:** finite-`K` Poisson onset threshold `α_thresh(L_avg) = 1 + 2 / L_avg` and inert `q = 2` offset `-2 log 2 / L_avg`. -/
noncomputable def alphaThresh (L_avg : ℝ) : ℝ := 1 + 2 / L_avg
noncomputable def inertTwoOffset (L_avg : ℝ) : ℝ := -2 * Real.log 2 / L_avg

theorem r6_guard_ks2_threshold_and_inert_offset :
    (∀ {L_avg : ℝ}, 0 < L_avg → 1 < alphaThresh L_avg ∧ alphaThresh L_avg - 1 = 2 / L_avg) ∧
    (∀ {L_avg : ℝ}, 0 < L_avg → inertTwoOffset L_avg < 0) ∧
    (∀ {L_avg : ℝ}, 0 < L_avg → uspOneLevelDensity (alphaThresh L_avg) = 1 / (2 * alphaThresh L_avg) ∧
      uspOneLevelDensity (alphaThresh L_avg) - (1 - alphaThresh L_avg / 2) = 2 / (L_avg * (L_avg + 2))) ∧
    (Tendsto alphaThresh atTop (𝓝 1) ∧ Tendsto inertTwoOffset atTop (𝓝 0)) := by
  have h1 : ∀ {L_avg : ℝ}, 0 < L_avg → 1 < alphaThresh L_avg ∧ alphaThresh L_avg - 1 = 2 / L_avg := fun hL =>
    ⟨by unfold alphaThresh; linarith [div_pos (by norm_num : (0 : ℝ) < 2) hL], by unfold alphaThresh; ring⟩
  have h2 : ∀ {L_avg : ℝ}, 0 < L_avg → inertTwoOffset L_avg < 0 := fun hL => by
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    unfold inertTwoOffset; exact div_neg_of_neg_of_pos (by linarith) hL
  have h3 : ∀ {L_avg : ℝ}, 0 < L_avg → uspOneLevelDensity (alphaThresh L_avg) = 1 / (2 * alphaThresh L_avg) ∧
      uspOneLevelDensity (alphaThresh L_avg) - (1 - alphaThresh L_avg / 2) = 2 / (L_avg * (L_avg + 2)) := fun {L_avg} hL => by
    have ha := (h1 hL).1; refine ⟨uspOneLevelDensity_identities.2.1 _ ha, (uspOneLevelDensity_identities.2.2.1 _ ha).1.trans ?_⟩
    unfold alphaThresh; field_simp [hL.ne', show L_avg + 2 ≠ 0 by linarith]; ring
  exact ⟨h1, h2, h3,
    (by unfold alphaThresh; simpa using (tendsto_const_nhds (x := (1 : ℝ))).add ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_id)),
    (by unfold inertTwoOffset; exact (tendsto_const_nhds (x := (-2 * Real.log 2 : ℝ))).div_atTop tendsto_id)⟩

/-- Finite split-prime cosine sum `S_split(k) = ∑_{p ∈ P} c_p cos(k φ_p)`, diagonal, and off-diagonal collision sums. -/
noncomputable def splitPrimeCosSum (P : Finset ℕ) (c φ : ℕ → ℝ) (k : ℕ) : ℝ := ∑ p ∈ P, c p * Real.cos ((k : ℝ) * φ p)
noncomputable def splitVarianceDiag (K : ℕ) (P : Finset ℕ) (c φ : ℕ → ℝ) : ℝ := ∑ p ∈ P, (c p) ^ 2 * (1 / 2 + hannFamilyAvg K (2 * φ p) / 4)
noncomputable def splitVarianceOffDiag (K : ℕ) (P : Finset ℕ) (c φ : ℕ → ℝ) : ℝ :=
  ∑ xy ∈ (P ×ˢ P).filter (fun xy => xy.1 ≠ xy.2), (c xy.1 * c xy.2) * ((hannFamilyAvg K (φ xy.1 + φ xy.2) + hannFamilyAvg K (φ xy.1 - φ xy.2)) / 4)

/-- **Split-Prime Pair-Collision Variance Decomposition:**
    Separates `p₁ = p₂` diagonal (`(1/2) ∑ c_p²` + `2 φ_p` oscillation) from `p₁ ≠ p₂` pair collisions. -/
theorem hannFamily_splitPrime_variance_decomposition {K : ℕ} (hK : 1 ≤ K) (P : Finset ℕ) (c φ : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 K, hannFamilyWeight K k * (splitPrimeCosSum P c φ k) ^ 2 = splitVarianceDiag K P c φ + splitVarianceOffDiag K P c φ := by
  have hsq : ∀ k : ℕ, (splitPrimeCosSum P c φ k) ^ 2 = ∑ xy ∈ P ×ˢ P, (c xy.1 * c xy.2) * (Real.cos ((k : ℝ) * φ xy.1) * Real.cos ((k : ℝ) * φ xy.2)) := fun k => by
    unfold splitPrimeCosSum; rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']; exact Finset.sum_congr rfl fun xy _ => by ring
  simp_rw [hsq, Finset.mul_sum]; rw [Finset.sum_comm]
  have hpair : ∀ xy : ℕ × ℕ, (∑ k ∈ Finset.Icc 1 K, hannFamilyWeight K k * ((c xy.1 * c xy.2) * (Real.cos ((k : ℝ) * φ xy.1) * Real.cos ((k : ℝ) * φ xy.2)))) =
      (c xy.1 * c xy.2) * ((hannFamilyAvg K (φ xy.1 + φ xy.2) + hannFamilyAvg K (φ xy.1 - φ xy.2)) / 4) := fun xy => by
    have hcos : ∀ k : ℕ, Real.cos ((k : ℝ) * φ xy.1) * Real.cos ((k : ℝ) * φ xy.2) = ((2 * Real.cos ((k : ℝ) * (φ xy.1 + φ xy.2))) + (2 * Real.cos ((k : ℝ) * (φ xy.1 - φ xy.2)))) / 4 := fun k => by
      have hm := Real.two_mul_cos_mul_cos ((k : ℝ) * φ xy.1) ((k : ℝ) * φ xy.2)
      rw [show (k : ℝ) * φ xy.1 - (k : ℝ) * φ xy.2 = (k : ℝ) * (φ xy.1 - φ xy.2) by ring, show (k : ℝ) * φ xy.1 + (k : ℝ) * φ xy.2 = (k : ℝ) * (φ xy.1 + φ xy.2) by ring] at hm; linarith
    have hterm : ∀ k : ℕ, hannFamilyWeight K k * ((c xy.1 * c xy.2) * (Real.cos ((k : ℝ) * φ xy.1) * Real.cos ((k : ℝ) * φ xy.2))) =
        (c xy.1 * c xy.2) * ((hannFamilyWeight K k * (2 * Real.cos ((k : ℝ) * (φ xy.1 + φ xy.2))) +
          hannFamilyWeight K k * (2 * Real.cos ((k : ℝ) * (φ xy.1 - φ xy.2)))) / 4) := fun k => by rw [hcos k]; ring
    simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib]; rfl
  rw [Finset.sum_congr rfl (fun xy _ => hpair xy), ← Finset.sum_filter_add_sum_filter_not (P ×ˢ P) (fun xy : ℕ × ℕ => xy.1 = xy.2)]; congr 1
  · refine (Finset.sum_bij (fun p _ => (p, p)) (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hp⟩, rfl⟩)
      (fun _ _ _ _ h => congrArg Prod.fst h) (fun xy hxy => ⟨xy.1, (Finset.mem_product.mp (Finset.mem_filter.mp hxy).1).1, Prod.ext rfl (Finset.mem_filter.mp hxy).2⟩)
      (fun p _ => by
        dsimp only; have h0 : hannFamilyAvg K (φ p - φ p) = 2 := by
          rw [sub_self]; unfold hannFamilyAvg; simp_rw [mul_zero, Real.cos_zero, mul_one, ← Finset.sum_mul, hannFamilyWeight_nonneg_and_sum_eq_one.2 hK, one_mul]
        rw [← two_mul, h0]; ring)).symm

-- ============================================================================
-- SECTION 3: MASTER SUMMARY THEOREM (`eisenstein_6k_and_smooth_hann_poisson_summary`)
-- ============================================================================

/-- **Master Summary Theorem (`Eisenstein6KAndSmoothHannPoissonBridge`):**
    Unifies `eisenHeckePsi` + 3-channel `-L'/L`, smooth Hann zero-mode vanishing & Poisson pole
    cancellation, `R6-GUARD-KS2`, and the split-prime pair-collision variance decomposition. -/
theorem eisenstein_6k_and_smooth_hann_poisson_summary :
    (∀ (k : ℕ) {α : EisenInt}, α ≠ 0 → ‖eisenHeckePsi k α‖ = 1) ∧
    (∀ (k : ℕ) (α : EisenInt), eisenHeckePsi k (eisenZeta6 * α) = eisenHeckePsi k α) ∧
    (∀ (k : ℕ) (α β : EisenInt), eisenHeckePsi k (α * β) = eisenHeckePsi k α * eisenHeckePsi k β) ∧
    (∀ k : ℕ, eisenHeckePsi k ⟨2, 1⟩ = (-1 : ℂ) ^ k) ∧
    (∀ (k : ℕ) {s : ℂ}, 1 < s.re → (-deriv (eisenHeckeLFunction k) s / eisenHeckeLFunction k s = -∑' p : Nat.Primes, eisenHeckeLogTermDeriv k p s) ∧
      -eisenHeckeLogTermDeriv k ⟨2, Nat.prime_two⟩ s = -eisenHeckeLogTermDeriv 0 ⟨2, Nat.prime_two⟩ s) ∧
    (∀ K : ℕ, ∀ φ : ℝ, hannCont (-1) = 0 ∧ hannCont 1 = 0 ∧ hannFamilyWeight K 0 = 0 ∧
      ∑ k ∈ Finset.Icc 0 K, hannFamilyWeight K k * (2 * Real.cos ((k : ℝ) * φ)) = hannFamilyAvg K φ) ∧
    (∀ {a N : ℝ}, 0 < a → 0 < N → ∀ φ : ℝ, hannGaussianTest a N φ 0 = 0 ∧
      (∑' k : ℤ, hannGaussianTest a N φ k = ∑' m : ℤ, 𝓕 (hannGaussianTest a N φ) m) ∧
      ‖𝓕 (hannGaussianTest a N 0) 0‖ ≤ 2 * Real.sqrt (Real.pi / a) * (Real.pi ^ 2 / (a * N ^ 2))) ∧
    (∀ {L_avg : ℝ}, 0 < L_avg → 1 < alphaThresh L_avg ∧ inertTwoOffset L_avg < 0) ∧
    (∀ {K : ℕ}, 1 ≤ K → ∀ (P : Finset ℕ) (c φ : ℕ → ℝ),
      ∑ k ∈ Finset.Icc 1 K, hannFamilyWeight K k * (splitPrimeCosSum P c φ k) ^ 2 = splitVarianceDiag K P c φ + splitVarianceOffDiag K P c φ) :=
  ⟨fun _ _ hα => eisenHeckePsi_norm hα, eisenHeckePsi_zeta6_mul, eisenHeckePsi_mul, eisenHeckePsi_ramified_three,
    fun k _ hs => ⟨(eisenHecke_threeChannel_logDeriv k hs).1, (eisenHecke_threeChannel_logDeriv k hs).2.2.1⟩,
    hannAvg_zero_mode_vanishes, fun ha hN φ => let h := hannGaussian_poisson_summation_and_pole_cancellation ha hN φ; ⟨h.1, h.2.2.1, h.2.2.2.2⟩,
    fun hL => ⟨(r6_guard_ks2_threshold_and_inert_offset.1 hL).1, r6_guard_ks2_threshold_and_inert_offset.2.1 hL⟩,
    fun hK P c φ => hannFamily_splitPrime_variance_decomposition hK P c φ⟩

end

end ExactFlickerTheorem.RiemannHypothesis.Research.Eisenstein6KAndSmoothHannPoissonBridge

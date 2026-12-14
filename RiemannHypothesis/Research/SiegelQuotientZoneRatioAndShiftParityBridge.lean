module

public import RiemannHypothesis.Research.ExactFlickerEpsteinSiegelPositivityBridge
public import RiemannHypothesis.Research.EpsteinZeroSlackContractDischarge
public import RiemannHypothesis.Research.CompletePrimeExSmoothFlickerSiegelWeld
public import RiemannHypothesis.Research.CompletePrimeExContinuumDepthEngine
public import RiemannHypothesis.Research.OrdinaryTowerContinuumDepthAndFinitePointSiegelReduction
public import RiemannHypothesis.Research.AllEvenOrderSiegelCertAndNormalizedCollarEngine
public import Goldbach.Research.PairedContinuation.ShiftParitySplitCollisionAndFibGearBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.SiegelQuotientZoneRatioAndShiftParityBridge

@[expose] public section

open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.Research.RealThetaKernelAndAntiderivFTC
  (IsRealCharLift)
open ExactFlickerTheorem.RiemannHypothesis.Research.EpsteinThetaInvolutionAndMellinBridge
  (epsteinClassNumberH)
open ExactFlickerTheorem.RiemannHypothesis.Research.ExactFlickerEpsteinSiegelPositivityBridge
  (epsteinDivisorSum QuadMultCharZ epsteinDivisorSum_primePow epsteinDivisorSum_mul_of_coprime
   epsteinDivisorSum_global_nonneg_sq_pos_inert_zero exactFlickerMD EpsteinThetaZeroSlackContract)
open ExactFlickerTheorem.RiemannHypothesis.Research.EpsteinZeroSlackContractDischarge
  (epsteinThetaZeroSlackContract_unconditional_discharge
   exactFlicker_unconditional_siegel_zero_gate)
open ExactFlickerTheorem.RiemannHypothesis.Research.CompletePrimeExSmoothFlickerSiegelWeld
  (completePrimeExEpsteinSum completePrimeExEpsteinSum_primePow
   completePrimeEx_LSeries_eq_zeta_div_zetaTwo_mul_LFunction
   inv_zeta_two_mul_re_pos_and_siegel_weld)
open ExactFlickerTheorem.RiemannHypothesis.Research.CompletePrimeExIteratedTowerEngine
  (completePrimeExMDTower)
open ExactFlickerTheorem.RiemannHypothesis.Research.CompletePrimeExContinuumDepthEngine
  (completePrimeExMDTower_split_desert_sharpened_continuum_positivity)
open ExactFlickerTheorem.RiemannHypothesis.Research.EpsteinIteratedTowerAndPrimeExDehydration
  (exactFlickerMDTower)
open ExactFlickerTheorem.RiemannHypothesis.Research.OrdinaryTowerContinuumDepthAndFinitePointSiegelReduction
  (universal_siegel_zero_finite_point_reduction_all_D)
open ExactFlickerTheorem.RiemannHypothesis.Research.ScalarKernelGammaAndMlrCrossingEngine
  (scalarKernelF)
open ExactFlickerTheorem.RiemannHypothesis.Research.AllEvenOrderSiegelCertAndNormalizedCollarEngine
  (Order2KRectCert allEvenOrder_rectCert_sound_and_batch22_order6_bridge)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ShiftParitySplitCollisionAndFibGearBridge
  (liouvilleSign CompMultSignChar shift_parity_flip_forces_split_prime_dvd)

private lemma ite_true_of {α : Type*} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a := ite_eq_left_iff.mpr fun hn => absurd h hn

private lemma ite_false_of {α : Type*} {P : Prop} [Decidable P] {a b : α} (h : ¬ P) :
    (if P then a else b) = b := ite_eq_right_iff.mpr fun hp => absurd hp h

/-!
# Siegel Exclusion via Quotient-Zone Split-Prime Injection Ratio & `+D` Shift-Parity Flips

1. **Section 1 — Quotient-Zone Disjoint Split-Prime Injection Ratio:**
   Disjoint injection `p ↦ (m ↦ p * m)` from `splitPrimesInRange χZ L U × Icc 1 M` into `Icc 1 Y`
   (`M ≤ L < p ≤ U`, `M * U ≤ Y`), both for the sharp prefix sum `smoothDivisorPrefixSumBeta` and the
   smooth antitone compactly-supported `smoothDivisorSumBeta`, plus the harmonic lower bound `p⁻¹ ≤ p^(-β)`
   for `0 < β ≤ 1`.
2. **Section 2 — `SiegelContourRatioContract` & Harmonic-Floor Exclusion:**
   Any Siegel-like contour upper ratio bound `S_β(Y) ≤ (1 + ε) S_β(M)` contradicts a split-prime
   harmonic floor `c₀ ≤ ∑_{p ∈ (L, U], χ(p)=1} 1/p` once `ε < 2 c₀`.
3. **Section 3 — `+D` Shift-Parity Flips Force Window Split Primes & Harmonic Floor:**
   Lifts `shift_parity_flip_forces_split_prime_dvd` to quantitative divisor double-counting on `(L, U]`.
4. **Section 4 — Master Unified Siegel Specific-Solutions Theorem:**
   Combines Epstein Zero-Slack `M_D`, Complete PrimeEx `L`-series & `4^{-k}` split-desert tower,
   all-even-order `Order2KRectCert`, and Quotient-Zone / `+D` shift-parity exclusion.
-/

-- ============================================================================
-- SECTION 1: QUOTIENT-ZONE DISJOINT SPLIT-PRIME INJECTION RATIO
-- ============================================================================

/-- Smooth divisor weight sum `S_β(χ_Z; X; φ) = ∑_{n ≥ 1} r_D(n) n^{-β} φ(n / X)`. -/
noncomputable def smoothDivisorSumBeta (χZ : ℤ → ℤ) (β X : ℝ) (φ : ℝ → ℝ) : ℝ :=
  ∑' n : ℕ, if 1 ≤ n then (epsteinDivisorSum χZ n : ℝ) * (n : ℝ) ^ (-β) * φ ((n : ℝ) / X) else 0

/-- Sharp prefix sum `S_β(χ_Z; N) = ∑_{1 ≤ n ≤ N} r_D(n) n^{-β}`. -/
noncomputable def smoothDivisorPrefixSumBeta (χZ : ℤ → ℤ) (β : ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, (epsteinDivisorSum χZ n : ℝ) * (n : ℝ) ^ (-β)

/-- Split primes `p ∈ (L, U]` with `χZ(p) = 1`. -/
def splitPrimesInRange (χZ : ℤ → ℤ) (L U : ℕ) : Finset ℕ :=
  (Finset.Ioc L U).filter (fun p => Nat.Prime p ∧ χZ (p : ℤ) = 1)

private lemma epsteinDivisorSum_one {χZ : ℤ → ℤ} (hχ : QuadMultCharZ χZ) :
    epsteinDivisorSum χZ 1 = 1 := by
  unfold epsteinDivisorSum; simp [hχ.map_one]

/-- Compact support of `φ` on `(0, B]` forces finite support and exact `Finset.Icc` evaluation of
    `smoothDivisorSumBeta`. -/
lemma smoothDivisorSumBeta_summable (χZ : ℤ → ℤ) (β : ℝ) {X B : ℝ}
    (hX : 0 < X) (_hB : 0 ≤ B) (φ : ℝ → ℝ) (hsupp : ∀ y : ℝ, B < y → φ y = 0) :
    Summable (fun n : ℕ =>
      if 1 ≤ n then (epsteinDivisorSum χZ n : ℝ) * (n : ℝ) ^ (-β) * φ ((n : ℝ) / X) else 0) ∧
    (∀ N : ℕ, B * X ≤ (N : ℝ) →
      smoothDivisorSumBeta χZ β X φ =
        ∑ n ∈ Finset.Icc 1 N, (epsteinDivisorSum χZ n : ℝ) * (n : ℝ) ^ (-β) * φ ((n : ℝ) / X)) := by
  have hvanish : ∀ (N : ℕ), B * X ≤ (N : ℝ) → ∀ n : ℕ, n ∉ Finset.Icc 1 N →
      (if 1 ≤ n then (epsteinDivisorSum χZ n : ℝ) * (n : ℝ) ^ (-β) * φ ((n : ℝ) / X) else 0) = 0 := by
    intro N hBN n hn
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hn
    rcases hn with h0 | hgt
    · exact ite_false_of (by linarith)
    · have hNlt : (N : ℝ) < (n : ℝ) := by exact_mod_cast hgt
      have hBlt : B < (n : ℝ) / X := (lt_div_iff₀ hX).mpr (hBN.trans_lt hNlt)
      rw [ite_true_of (by linarith), hsupp _ hBlt, mul_zero]
  have hsum : Summable (fun n : ℕ =>
      if 1 ≤ n then (epsteinDivisorSum χZ n : ℝ) * (n : ℝ) ^ (-β) * φ ((n : ℝ) / X) else 0) :=
    summable_of_ne_finset_zero (s := Finset.Icc 1 (Nat.ceil (B * X)))
      (hvanish _ (Nat.le_ceil _))
  refine ⟨hsum, fun N hBN => ?_⟩
  unfold smoothDivisorSumBeta
  rw [tsum_eq_sum (s := Finset.Icc 1 N) (hvanish N hBN)]
  refine Finset.sum_congr rfl fun n hn => ite_true_of (Finset.mem_Icc.mp hn).1

private lemma disjoint_splitPrime_injections {χZ : ℤ → ℤ} {M L U Y : ℕ}
    (hM : 1 ≤ M) (hML : M ≤ L) (hLU : L ≤ U) (hMUY : M * U ≤ Y) :
    let S := splitPrimesInRange χZ L U
    let B₀ := Finset.Icc 1 M
    let Bp : ℕ → Finset ℕ := fun p => B₀.image (fun m => p * m)
    B₀ ⊆ Finset.Icc 1 Y ∧
    (∀ p ∈ S, Bp p ⊆ Finset.Icc 1 Y) ∧
    (∀ p ∈ S, Disjoint B₀ (Bp p)) ∧
    ((S : Set ℕ).PairwiseDisjoint Bp) := by
  intro S B₀ Bp
  have hS_prop : ∀ p ∈ S, L < p ∧ p ≤ U ∧ Nat.Prime p ∧ χZ (p : ℤ) = 1 := fun p hp => by
    have hf := Finset.mem_filter.mp hp
    have hi := Finset.mem_Ioc.mp hf.1
    exact ⟨hi.1, hi.2, hf.2.1, hf.2.2⟩
  have hU1 : 1 ≤ U := hM.trans (hML.trans hLU)
  have hB0_sub : B₀ ⊆ Finset.Icc 1 Y := by
    intro n hn; rw [Finset.mem_Icc] at hn ⊢
    exact ⟨hn.1, hn.2.trans (le_trans (Nat.le_mul_of_pos_right M hU1) hMUY)⟩
  have hBp_sub : ∀ p ∈ S, Bp p ⊆ Finset.Icc 1 Y := by
    intro p hp n hn
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
    have hp_info := hS_prop p hp
    have hm_icc := Finset.mem_Icc.mp hm
    rw [Finset.mem_Icc]
    refine ⟨Nat.mul_pos (by linarith) hm_icc.1, ?_⟩
    calc p * m ≤ U * M := Nat.mul_le_mul hp_info.2.1 hm_icc.2
      _ = M * U := Nat.mul_comm U M
      _ ≤ Y := hMUY
  have hdisj0 : ∀ p ∈ S, Disjoint B₀ (Bp p) := by
    intro p hp
    rw [Finset.disjoint_left]
    intro n hn0 hnBp
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hnBp
    have hp_info := hS_prop p hp
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hn_le : p * m ≤ M := (Finset.mem_Icc.mp hn0).2
    have hp_le : p ≤ p * m := Nat.le_mul_of_pos_right p hm1
    linarith
  have hpair : (S : Set ℕ).PairwiseDisjoint Bp := by
    intro p₁ hp₁ p₂ hp₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    obtain ⟨m₁, hm₁, rfl⟩ := Finset.mem_image.mp hn1
    obtain ⟨m₂, hm₂, hm2eq⟩ := Finset.mem_image.mp hn2
    have hp1_info := hS_prop p₁ hp₁
    have hp2_info := hS_prop p₂ hp₂
    have hm1_le : m₁ ≤ M := (Finset.mem_Icc.mp hm₁).2
    have hp2_dvd : p₂ ∣ p₁ * m₁ := ⟨m₂, hm2eq.symm⟩
    rcases hp2_info.2.2.1.dvd_mul.mp hp2_dvd with hd1 | hdm1
    · exact hne ((Nat.prime_dvd_prime_iff_eq hp2_info.2.2.1 hp1_info.2.2.1).mp hd1).symm
    · have hm1_pos : 0 < m₁ := (Finset.mem_Icc.mp hm₁).1
      have hp2_le_m1 : p₂ ≤ m₁ := Nat.le_of_dvd hm1_pos hdm1
      linarith
  exact ⟨hB0_sub, hBp_sub, hdisj0, hpair⟩

private lemma term_splitPrime_mul {χZ : ℤ → ℤ} (hχ : QuadMultCharZ χZ)
    {M L p m : ℕ} (hML : M ≤ L) (hp_gt : L < p) (hp_pr : Nat.Prime p) (hχp : χZ (p : ℤ) = 1)
    (hm1 : 1 ≤ m) (hmM : m ≤ M) (β : ℝ) :
    (epsteinDivisorSum χZ (p * m) : ℝ) * ((p * m : ℕ) : ℝ) ^ (-β) =
      2 * (p : ℝ) ^ (-β) * ((epsteinDivisorSum χZ m : ℝ) * (m : ℝ) ^ (-β)) := by
  have hcop : Nat.Coprime p m := hp_pr.coprime_iff_not_dvd.mpr fun hd => by
    have := Nat.le_of_dvd hm1 hd; linarith
  have hmul_r := epsteinDivisorSum_mul_of_coprime hχ hcop
  have hrp : epsteinDivisorSum χZ p = 2 := by
    have hpow := (epsteinDivisorSum_primePow hχ hp_pr 1).2.2.1 hχp
    norm_num at hpow
    simpa only [pow_one] using hpow
  rw [hmul_r, hrp, Int.cast_mul, Int.cast_ofNat, Nat.cast_mul,
    Real.mul_rpow (Nat.cast_nonneg p) (Nat.cast_nonneg m)]
  ring

/-- **Quotient-Zone Disjoint Split-Prime Injection Ratio (`SpecificSolutions-EF.pdf` §Quotient-Zone):** -/
theorem quotientZone_disjoint_splitPrime_injection_ratio
    {χZ : ℤ → ℤ} (hχ : QuadMultCharZ χZ) :
    (∀ {L U M Y : ℕ}, 1 ≤ M → M ≤ L → L ≤ U → M * U ≤ Y → ∀ β : ℝ,
      1 ≤ smoothDivisorPrefixSumBeta χZ β M ∧
      (1 + 2 * ∑ p ∈ splitPrimesInRange χZ L U, (p : ℝ) ^ (-β)) *
        smoothDivisorPrefixSumBeta χZ β M ≤
        smoothDivisorPrefixSumBeta χZ β Y) ∧
    (∀ {L U : ℕ} {X_M X_Y B : ℝ} {φ : ℝ → ℝ},
      1 ≤ L → L ≤ U → 0 < X_M → 0 < X_Y → 0 ≤ B → B * X_M ≤ (L : ℝ) →
      (U : ℝ) * X_M ≤ X_Y → (∀ y : ℝ, 0 ≤ φ y) → (∀ y : ℝ, B < y → φ y = 0) →
      AntitoneOn φ (Set.Ici 0) → ∀ β : ℝ,
      (1 + 2 * ∑ p ∈ splitPrimesInRange χZ L U, (p : ℝ) ^ (-β)) *
        smoothDivisorSumBeta χZ β X_M φ ≤
        smoothDivisorSumBeta χZ β X_Y φ) ∧
    (∀ {L U : ℕ} {β : ℝ}, 0 < β → β ≤ 1 →
      ∑ p ∈ splitPrimesInRange χZ L U, (p : ℝ)⁻¹ ≤
        ∑ p ∈ splitPrimesInRange χZ L U, (p : ℝ) ^ (-β)) := by
  have hgnn := epsteinDivisorSum_global_nonneg_sq_pos_inert_zero hχ
  refine ⟨?_, ?_, ?_⟩
  · intro L U M Y hM hML hLU hMUY β
    let S := splitPrimesInRange χZ L U
    let B₀ := Finset.Icc 1 M
    let Bp : ℕ → Finset ℕ := fun p => B₀.image (fun m => p * m)
    let f : ℕ → ℝ := fun n => (epsteinDivisorSum χZ n : ℝ) * (n : ℝ) ^ (-β)
    have hf_nn : ∀ n ∈ Finset.Icc 1 Y, 0 ≤ f n := fun n hn =>
      mul_nonneg (by exact_mod_cast hgnn.1 n (Finset.mem_Icc.mp hn).1)
        (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    have h1_le_M : 1 ≤ smoothDivisorPrefixSumBeta χZ β M := by
      have h1mem : 1 ∈ B₀ := Finset.mem_Icc.mpr ⟨le_rfl, hM⟩
      have hle := Finset.single_le_sum (f := f) (fun n hn => mul_nonneg
        (by exact_mod_cast hgnn.1 n (Finset.mem_Icc.mp hn).1)
        (Real.rpow_nonneg (Nat.cast_nonneg n) _)) h1mem
      have hf1 : f 1 = 1 := by
        dsimp only [f]; rw [epsteinDivisorSum_one hχ]; simp
      exact hf1 ▸ hle
    have hdisj := disjoint_splitPrime_injections (χZ := χZ) hM hML hLU hMUY
    have hU_sub : B₀ ∪ S.biUnion Bp ⊆ Finset.Icc 1 Y :=
      Finset.union_subset hdisj.1 (Finset.biUnion_subset.mpr hdisj.2.1)
    have hdisj_U : Disjoint B₀ (S.biUnion Bp) :=
      Finset.disjoint_left.mpr fun n hn0 hnU => by
        obtain ⟨p, hpS, hnp⟩ := Finset.mem_biUnion.mp hnU
        exact Finset.disjoint_left.mp (hdisj.2.2.1 p hpS) hn0 hnp
    have hsum_le : ∑ n ∈ B₀ ∪ S.biUnion Bp, f n ≤ ∑ n ∈ Finset.Icc 1 Y, f n :=
      Finset.sum_le_sum_of_subset_of_nonneg hU_sub (fun n hn _ => hf_nn n hn)
    have hsum_eq : ∑ n ∈ B₀ ∪ S.biUnion Bp, f n =
        (∑ n ∈ B₀, f n) + ∑ p ∈ S, ∑ n ∈ Bp p, f n := by
      rw [Finset.sum_union hdisj_U, Finset.sum_biUnion hdisj.2.2.2]
    have hBp_eval : ∀ p ∈ S, ∑ n ∈ Bp p, f n = 2 * (p : ℝ) ^ (-β) * ∑ m ∈ B₀, f m := by
      intro p hp
      have hf_sp := Finset.mem_filter.mp hp
      have hp_ioc := Finset.mem_Ioc.mp hf_sp.1
      have hinj : ∀ m₁ ∈ B₀, ∀ m₂ ∈ B₀, p * m₁ = p * m₂ → m₁ = m₂ := fun m₁ _ m₂ _ h =>
        Nat.eq_of_mul_eq_mul_left (by linarith) h
      rw [Finset.sum_image hinj, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm_icc := Finset.mem_Icc.mp hm
      exact term_splitPrime_mul hχ hML hp_ioc.1 hf_sp.2.1 hf_sp.2.2 hm_icc.1 hm_icc.2 β
    have hprod_eq : (1 + 2 * ∑ p ∈ S, (p : ℝ) ^ (-β)) * smoothDivisorPrefixSumBeta χZ β M =
        (∑ n ∈ B₀, f n) + ∑ p ∈ S, ∑ n ∈ Bp p, f n := by
      change (1 + 2 * ∑ p ∈ S, (p : ℝ) ^ (-β)) * (∑ m ∈ B₀, f m) = _
      rw [add_mul, one_mul, mul_assoc 2, Finset.sum_mul, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun p hp => ?_
      rw [hBp_eval p hp]; ring
    refine ⟨h1_le_M, ?_⟩
    rw [hprod_eq, ← hsum_eq]
    exact hsum_le
  · intro L U X_M X_Y B φ hL1 hLU hXM hXY hB hBXM hUXM hφ_nn hφ_supp hφ_anti β
    let N_max := max (L * U) (Nat.ceil (B * X_Y))
    have hBM_le : B * X_M ≤ (L : ℝ) := hBXM
    have hBY_le : B * X_Y ≤ (N_max : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right (L * U) (Nat.ceil (B * X_Y)))
    rw [(smoothDivisorSumBeta_summable χZ β hXM hB φ hφ_supp).2 L hBM_le,
      (smoothDivisorSumBeta_summable χZ β hXY hB φ hφ_supp).2 N_max hBY_le]
    let S := splitPrimesInRange χZ L U
    let B₀ := Finset.Icc 1 L
    let Bp : ℕ → Finset ℕ := fun p => B₀.image (fun m => p * m)
    let Y_top := L * U
    have hY_top_le : Y_top ≤ N_max := le_max_left _ _
    have hdisj := disjoint_splitPrime_injections (χZ := χZ) hL1 le_rfl hLU (le_refl (L * U))
    have hB0_sub_N : B₀ ⊆ Finset.Icc 1 N_max :=
      fun n hn => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hdisj.1 hn)).1,
        (Finset.mem_Icc.mp (hdisj.1 hn)).2.trans hY_top_le⟩
    have hBp_sub_N : ∀ p ∈ S, Bp p ⊆ Finset.Icc 1 N_max :=
      fun p hp n hn => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hdisj.2.1 p hp hn)).1,
        (Finset.mem_Icc.mp (hdisj.2.1 p hp hn)).2.trans hY_top_le⟩
    let fY : ℕ → ℝ := fun n => (epsteinDivisorSum χZ n : ℝ) * (n : ℝ) ^ (-β) * φ ((n : ℝ) / X_Y)
    let fM : ℕ → ℝ := fun m => (epsteinDivisorSum χZ m : ℝ) * (m : ℝ) ^ (-β) * φ ((m : ℝ) / X_M)
    have hfY_nn : ∀ n ∈ Finset.Icc 1 N_max, 0 ≤ fY n := fun n hn =>
      mul_nonneg (mul_nonneg (by exact_mod_cast hgnn.1 n (Finset.mem_Icc.mp hn).1) (by positivity))
        (hφ_nn _)
    have hsum_le : ∑ n ∈ B₀ ∪ S.biUnion Bp, fY n ≤ ∑ n ∈ Finset.Icc 1 N_max, fY n :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.union_subset hB0_sub_N (Finset.biUnion_subset.mpr hBp_sub_N))
        (fun n hn _ => hfY_nn n hn)
    have hdisj_U : Disjoint B₀ (S.biUnion Bp) :=
      Finset.disjoint_left.mpr fun n hn0 hnU => by
        obtain ⟨p, hpS, hnp⟩ := Finset.mem_biUnion.mp hnU
        exact Finset.disjoint_left.mp (hdisj.2.2.1 p hpS) hn0 hnp
    rw [Finset.sum_union hdisj_U, Finset.sum_biUnion hdisj.2.2.2] at hsum_le
    have hU_ge1 : (1 : ℝ) ≤ (U : ℝ) := by exact_mod_cast hL1.trans hLU
    have hXM_le_XY : X_M ≤ X_Y := by
      calc X_M = 1 * X_M := (one_mul X_M).symm
        _ ≤ (U : ℝ) * X_M := mul_le_mul_of_nonneg_right hU_ge1 hXM.le
        _ ≤ X_Y := hUXM
    have hB0_le : ∑ m ∈ B₀, fM m ≤ ∑ n ∈ B₀, fY n := by
      refine Finset.sum_le_sum fun m hm => ?_
      have hm_nn : (0 : ℝ) ≤ (epsteinDivisorSum χZ m : ℝ) * (m : ℝ) ^ (-β) :=
        mul_nonneg (by exact_mod_cast hgnn.1 m (Finset.mem_Icc.mp hm).1) (by positivity)
      have harg_le : (m : ℝ) / X_Y ≤ (m : ℝ) / X_M :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg m) hXM hXM_le_XY
      exact mul_le_mul_of_nonneg_left (hφ_anti (div_nonneg (Nat.cast_nonneg m) hXY.le)
        (div_nonneg (Nat.cast_nonneg m) hXM.le) harg_le) hm_nn
    have hBp_le : ∀ p ∈ S, 2 * (p : ℝ) ^ (-β) * ∑ m ∈ B₀, fM m ≤ ∑ n ∈ Bp p, fY n := by
      intro p hp
      have hf_sp := Finset.mem_filter.mp hp
      have hp_ioc := Finset.mem_Ioc.mp hf_sp.1
      have hinj : ∀ m₁ ∈ B₀, ∀ m₂ ∈ B₀, p * m₁ = p * m₂ → m₁ = m₂ := fun m₁ _ m₂ _ h =>
        Nat.eq_of_mul_eq_mul_left (by linarith) h
      rw [Finset.sum_image hinj, Finset.mul_sum]
      refine Finset.sum_le_sum fun m hm => ?_
      have hm_icc := Finset.mem_Icc.mp hm
      dsimp only [fM, fY]
      have hterm := term_splitPrime_mul hχ (le_refl L) hp_ioc.1 hf_sp.2.1 hf_sp.2.2 hm_icc.1 hm_icc.2 β
      have hcoef : 0 ≤ 2 * (p : ℝ) ^ (-β) * ((epsteinDivisorSum χZ m : ℝ) * (m : ℝ) ^ (-β)) :=
        mul_nonneg (mul_nonneg (by norm_num) (by positivity))
          (mul_nonneg (by exact_mod_cast hgnn.1 m hm_icc.1) (by positivity))
      have hpU : (p : ℝ) ≤ (U : ℝ) := by exact_mod_cast hp_ioc.2
      have harg_le : ((p * m : ℕ) : ℝ) / X_Y ≤ (m : ℝ) / X_M := by
        rw [Nat.cast_mul, div_le_div_iff₀ hXY hXM]
        calc (p : ℝ) * (m : ℝ) * X_M ≤ (U : ℝ) * (m : ℝ) * X_M := by
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpU (Nat.cast_nonneg m)) hXM.le
          _ = (m : ℝ) * ((U : ℝ) * X_M) := by ring
          _ ≤ (m : ℝ) * X_Y := mul_le_mul_of_nonneg_left hUXM (Nat.cast_nonneg m)
      have hanti := hφ_anti (div_nonneg (Nat.cast_nonneg _) hXY.le)
        (div_nonneg (Nat.cast_nonneg _) hXM.le) harg_le
      calc 2 * (p : ℝ) ^ (-β) * ((epsteinDivisorSum χZ m : ℝ) * (m : ℝ) ^ (-β) * φ ((m : ℝ) / X_M))
          = (2 * (p : ℝ) ^ (-β) * ((epsteinDivisorSum χZ m : ℝ) * (m : ℝ) ^ (-β))) * φ ((m : ℝ) / X_M) := by ring
        _ ≤ (2 * (p : ℝ) ^ (-β) * ((epsteinDivisorSum χZ m : ℝ) * (m : ℝ) ^ (-β))) * φ (((p * m : ℕ) : ℝ) / X_Y) :=
            mul_le_mul_of_nonneg_left hanti hcoef
        _ = (epsteinDivisorSum χZ (p * m) : ℝ) * ((p * m : ℕ) : ℝ) ^ (-β) * φ (((p * m : ℕ) : ℝ) / X_Y) := by
            rw [hterm]
    calc (1 + 2 * ∑ p ∈ S, (p : ℝ) ^ (-β)) * ∑ m ∈ B₀, fM m
        = (∑ m ∈ B₀, fM m) + ∑ p ∈ S, 2 * (p : ℝ) ^ (-β) * ∑ m ∈ B₀, fM m := by
          rw [add_mul, one_mul, mul_assoc 2, Finset.sum_mul, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun p _ => by ring
      _ ≤ (∑ n ∈ B₀, fY n) + ∑ p ∈ S, ∑ n ∈ Bp p, fY n :=
          add_le_add hB0_le (Finset.sum_le_sum hBp_le)
      _ ≤ ∑ n ∈ Finset.Icc 1 N_max, fY n := hsum_le
  · intro L U β hβ_pos hβ_le
    refine Finset.sum_le_sum fun p hp => ?_
    have hp_pr := (Finset.mem_filter.mp hp).2.1
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.one_le
    rw [← Real.rpow_neg_one (p : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)

-- ============================================================================
-- SECTION 2: SIEGEL CONTOUR RATIO CONTRACT & HARMONIC-FLOOR EXCLUSION
-- ============================================================================

/-- Sharp Quotient-Zone contour upper ratio hypothesis near a hypothetical zero `β ∈ (0, 1]`. -/
structure SiegelContourRatioContract (χZ : ℤ → ℤ) (L U M Y : ℕ) (β ε : ℝ) : Prop where
  hβ_pos : 0 < β
  hβ_le_one : β ≤ 1
  hM : 1 ≤ M
  hML : M ≤ L
  hLU : L ≤ U
  hMUY : M * U ≤ Y
  hratio_upper : smoothDivisorPrefixSumBeta χZ β Y ≤ (1 + ε) * smoothDivisorPrefixSumBeta χZ β M

/-- Smooth antitone compactly-supported Quotient-Zone contour upper ratio hypothesis near `β ∈ (0, 1]`. -/
structure SiegelSmoothContourRatioContract (χZ : ℤ → ℤ) (L U : ℕ) (β ε X_M X_Y B : ℝ)
    (φ : ℝ → ℝ) : Prop where
  hβ_pos : 0 < β
  hβ_le_one : β ≤ 1
  hL : 1 ≤ L
  hLU : L ≤ U
  hXM : 0 < X_M
  hXY : 0 < X_Y
  hB : 0 ≤ B
  hBXM : B * X_M ≤ (L : ℝ)
  hUXM : (U : ℝ) * X_M ≤ X_Y
  hφ_nn : ∀ y : ℝ, 0 ≤ φ y
  hφ_supp : ∀ y : ℝ, B < y → φ y = 0
  hφ_anti : AntitoneOn φ (Set.Ici 0)
  hS_pos : 0 < smoothDivisorSumBeta χZ β X_M φ
  hratio_upper : smoothDivisorSumBeta χZ β X_Y φ ≤ (1 + ε) * smoothDivisorSumBeta χZ β X_M φ

/-- **Siegel Zero Exclusion from Split-Prime Harmonic Floor (`SpecificSolutions-EF.pdf`):** -/
theorem siegelZero_excluded_of_splitPrime_harmonic_floor
    {χZ : ℤ → ℤ} (hχ : QuadMultCharZ χZ) :
    (∀ {L U M Y : ℕ} {β ε c₀ : ℝ},
      SiegelContourRatioContract χZ L U M Y β ε →
      c₀ ≤ ∑ p ∈ splitPrimesInRange χZ L U, (p : ℝ)⁻¹ →
      ε < 2 * c₀ → False) ∧
    (∀ {L U : ℕ} {β ε X_M X_Y B c₀ : ℝ} {φ : ℝ → ℝ},
      SiegelSmoothContourRatioContract χZ L U β ε X_M X_Y B φ →
      c₀ ≤ ∑ p ∈ splitPrimesInRange χZ L U, (p : ℝ)⁻¹ →
      ε < 2 * c₀ → False) := by
  have qz := quotientZone_disjoint_splitPrime_injection_ratio hχ
  refine ⟨?_, ?_⟩
  · intro L U M Y β ε c₀ hc hc0 hε
    have hlow := qz.1 hc.hM hc.hML hc.hLU hc.hMUY β
    have hharm := qz.2.2 (L := L) (U := U) hc.hβ_pos hc.hβ_le_one
    have hM_pos : 0 < smoothDivisorPrefixSumBeta χZ β M := lt_of_lt_of_le zero_lt_one hlow.1
    have hcomb : (1 + 2 * c₀) * smoothDivisorPrefixSumBeta χZ β M ≤
        (1 + ε) * smoothDivisorPrefixSumBeta χZ β M := by
      have hc2 : 1 + 2 * c₀ ≤ 1 + 2 * ∑ p ∈ splitPrimesInRange χZ L U, (p : ℝ) ^ (-β) := by
        linarith
      exact ((mul_le_mul_of_nonneg_right hc2 hM_pos.le).trans hlow.2).trans hc.hratio_upper
    have hlt := le_of_mul_le_mul_right hcomb hM_pos
    linarith
  · intro L U β ε X_M X_Y B c₀ φ hc hc0 hε
    have hlow := qz.2.1 hc.hL hc.hLU hc.hXM hc.hXY hc.hB hc.hBXM hc.hUXM hc.hφ_nn hc.hφ_supp
      hc.hφ_anti β
    have hharm := qz.2.2 (L := L) (U := U) hc.hβ_pos hc.hβ_le_one
    have hcomb : (1 + 2 * c₀) * smoothDivisorSumBeta χZ β X_M φ ≤
        (1 + ε) * smoothDivisorSumBeta χZ β X_M φ := by
      have hc2 : 1 + 2 * c₀ ≤ 1 + 2 * ∑ p ∈ splitPrimesInRange χZ L U, (p : ℝ) ^ (-β) := by
        linarith
      exact ((mul_le_mul_of_nonneg_right hc2 hc.hS_pos.le).trans hlow).trans hc.hratio_upper
    have hlt := le_of_mul_le_mul_right hcomb hc.hS_pos
    linarith

-- ============================================================================
-- SECTION 3: `+D` SHIFT-PARITY FLIPS FORCE WINDOW SPLIT PRIMES & HARMONIC FLOOR
-- ============================================================================

private lemma count_dvd_Icc_le (N p : ℕ) (hp : 0 < p) :
    ((Finset.Icc 1 N).filter (fun m => p ∣ m)).card ≤ N / p := by
  have hmap : ((Finset.Icc 1 N).filter (fun m => p ∣ m)).image (fun m => m / p) ⊆
      Finset.Icc 1 (N / p) := by
    intro q hq
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hq
    have hm' := Finset.mem_filter.mp hm
    have hm_icc := Finset.mem_Icc.mp hm'.1
    rw [Finset.mem_Icc]
    exact ⟨Nat.div_pos (Nat.le_of_dvd hm_icc.1 hm'.2) hp, Nat.div_le_div_right hm_icc.2⟩
  have hinj : ∀ m₁ ∈ (Finset.Icc 1 N).filter (fun m => p ∣ m),
      ∀ m₂ ∈ (Finset.Icc 1 N).filter (fun m => p ∣ m),
      m₁ / p = m₂ / p → m₁ = m₂ := by
    intro m₁ hm₁ m₂ hm₂ hdiv
    have h1 := (Finset.mem_filter.mp hm₁).2
    have h2 := (Finset.mem_filter.mp hm₂).2
    rw [← Nat.mul_div_cancel' h1, hdiv, Nat.mul_div_cancel' h2]
  calc ((Finset.Icc 1 N).filter (fun m => p ∣ m)).card
      = (((Finset.Icc 1 N).filter (fun m => p ∣ m)).image (fun m => m / p)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.Icc 1 (N / p)).card := Finset.card_le_card hmap
    _ = N / p := by simp

private lemma count_dvd_shift_Icc_le (N D p : ℕ) (hp : 0 < p) :
    ((Finset.Icc 1 N).filter (fun m => p ∣ m + D)).card ≤ (N + D) / p := by
  have hmap : ((Finset.Icc 1 N).filter (fun m => p ∣ m + D)).image (fun m => (m + D) / p) ⊆
      Finset.Icc 1 ((N + D) / p) := by
    intro q hq
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hq
    have hm' := Finset.mem_filter.mp hm
    have hm_icc := Finset.mem_Icc.mp hm'.1
    rw [Finset.mem_Icc]
    exact ⟨Nat.div_pos (Nat.le_of_dvd (by linarith) hm'.2) hp, Nat.div_le_div_right (by linarith)⟩
  have hinj : ∀ m₁ ∈ (Finset.Icc 1 N).filter (fun m => p ∣ m + D),
      ∀ m₂ ∈ (Finset.Icc 1 N).filter (fun m => p ∣ m + D),
      (m₁ + D) / p = (m₂ + D) / p → m₁ = m₂ := by
    intro m₁ hm₁ m₂ hm₂ hdiv
    have h1 := (Finset.mem_filter.mp hm₁).2
    have h2 := (Finset.mem_filter.mp hm₂).2
    have heq : m₁ + D = m₂ + D := by
      rw [← Nat.mul_div_cancel' h1, hdiv, Nat.mul_div_cancel' h2]
    exact Nat.add_right_cancel heq
  calc ((Finset.Icc 1 N).filter (fun m => p ∣ m + D)).card
      = (((Finset.Icc 1 N).filter (fun m => p ∣ m + D)).image (fun m => (m + D) / p)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.Icc 1 ((N + D) / p)).card := Finset.card_le_card hmap
    _ = (N + D) / p := by simp

/-- **`+D` Shift-Parity Flips Force Window Split Primes & Harmonic Floor (`SpecificSolutions-EF.pdf` p. 54):** -/
theorem rough_shiftParity_flips_force_window_splitPrimes
    {D L U : ℕ} {χ : ℕ → ℤ} (hχ : CompMultSignChar D χ) (hD : 1 ≤ D) :
    (∀ {n : ℕ}, 1 ≤ n → Nat.Coprime n D → n + D ≤ U →
      liouvilleSign n * liouvilleSign (n + D) = -1 →
      (∀ p : ℕ, Nat.Prime p → p ≤ L → χ p = 1 → ¬ p ∣ n * (n + D)) →
      ∃ p ∈ (Finset.Ioc L U).filter (fun q => Nat.Prime q ∧ χ q = 1), p ∣ n * (n + D)) ∧
    (∀ {N_max : ℕ} (F : Finset ℕ), 1 ≤ N_max → N_max + D ≤ U →
      F ⊆ Finset.Icc 1 N_max →
      (∀ m ∈ F, Nat.Coprime m D ∧ liouvilleSign m * liouvilleSign (m + D) = -1 ∧
        (∀ p : ℕ, Nat.Prime p → p ≤ L → χ p = 1 → ¬ p ∣ m * (m + D))) →
      (F.card : ℝ) / ((2 * N_max + D : ℕ) : ℝ) ≤
        ∑ p ∈ (Finset.Ioc L U).filter (fun q => Nat.Prime q ∧ χ q = 1), (p : ℝ)⁻¹) ∧
    (∀ {χZ : ℤ → ℤ}, QuadMultCharZ χZ → (∀ n : ℕ, χZ (n : ℤ) = χ n) →
      ∀ {M Y N_max : ℕ} {β ε : ℝ} (F : Finset ℕ),
      1 ≤ N_max → N_max + D ≤ U → F ⊆ Finset.Icc 1 N_max →
      (∀ m ∈ F, Nat.Coprime m D ∧ liouvilleSign m * liouvilleSign (m + D) = -1 ∧
        (∀ p : ℕ, Nat.Prime p → p ≤ L → χ p = 1 → ¬ p ∣ m * (m + D))) →
      SiegelContourRatioContract χZ L U M Y β ε →
      ε < 2 * ((F.card : ℝ) / ((2 * N_max + D : ℕ) : ℝ)) → False) := by
  have hpoint : ∀ {n : ℕ}, 1 ≤ n → Nat.Coprime n D → n + D ≤ U →
      liouvilleSign n * liouvilleSign (n + D) = -1 →
      (∀ p : ℕ, Nat.Prime p → p ≤ L → χ p = 1 → ¬ p ∣ n * (n + D)) →
      ∃ p ∈ (Finset.Ioc L U).filter (fun q => Nat.Prime q ∧ χ q = 1), p ∣ n * (n + D) := by
    intro n hn hcop hnDU hflip hrough
    obtain ⟨p, hp_pr, hp_dvd, hp_chi⟩ := shift_parity_flip_forces_split_prime_dvd hχ hn hD hcop hflip
    have hLlt : L < p := Nat.lt_of_not_ge fun hle => hrough p hp_pr hle hp_chi hp_dvd
    have hp_le_mul : p ≤ n * (n + D) := Nat.le_of_dvd (Nat.mul_pos hn (by linarith)) hp_dvd
    have hp_le_U : p ≤ U := by
      rcases hp_pr.dvd_mul.mp hp_dvd with hdn | hdd
      · exact (Nat.le_of_dvd hn hdn).trans (by linarith)
      · exact (Nat.le_of_dvd (by linarith) hdd).trans hnDU
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hLlt, hp_le_U⟩, hp_pr, hp_chi⟩, hp_dvd⟩
  have hfloor : ∀ {N_max : ℕ} (F : Finset ℕ), 1 ≤ N_max → N_max + D ≤ U →
      F ⊆ Finset.Icc 1 N_max →
      (∀ m ∈ F, Nat.Coprime m D ∧ liouvilleSign m * liouvilleSign (m + D) = -1 ∧
        (∀ p : ℕ, Nat.Prime p → p ≤ L → χ p = 1 → ¬ p ∣ m * (m + D))) →
      (F.card : ℝ) / ((2 * N_max + D : ℕ) : ℝ) ≤
        ∑ p ∈ (Finset.Ioc L U).filter (fun q => Nat.Prime q ∧ χ q = 1), (p : ℝ)⁻¹ := by
    intro N_max F hN1 hNDU hFsub hFprop
    set S_split := (Finset.Ioc L U).filter (fun q => Nat.Prime q ∧ χ q = 1)
    have hcov : F ⊆ S_split.biUnion (fun p => F.filter (fun m => p ∣ m * (m + D))) := by
      intro m hm
      have hm_icc := Finset.mem_Icc.mp (hFsub hm)
      have hm_info := hFprop m hm
      obtain ⟨p, hpS, hpd⟩ := hpoint hm_icc.1 hm_info.1 (by linarith)
        hm_info.2.1 hm_info.2.2
      exact Finset.mem_biUnion.mpr ⟨p, hpS, Finset.mem_filter.mpr ⟨hm, hpd⟩⟩
    have hcard_le : F.card ≤ ∑ p ∈ S_split, (F.filter (fun m => p ∣ m * (m + D))).card :=
      (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    have hp_bound : ∀ p ∈ S_split,
        ((F.filter (fun m => p ∣ m * (m + D))).card : ℝ) ≤
          ((2 * N_max + D : ℕ) : ℝ) * (p : ℝ)⁻¹ := by
      intro p hp
      have hp_pr := (Finset.mem_filter.mp hp).2.1
      have hsplit : F.filter (fun m => p ∣ m * (m + D)) ⊆
          (Finset.Icc 1 N_max).filter (fun m => p ∣ m) ∪
            (Finset.Icc 1 N_max).filter (fun m => p ∣ m + D) := by
        intro m hm
        have hm' := Finset.mem_filter.mp hm
        have hm_icc := hFsub hm'.1
        rcases hp_pr.dvd_mul.mp hm'.2 with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm_icc, h1⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm_icc, h2⟩)
      have hnat_le : (F.filter (fun m => p ∣ m * (m + D))).card ≤
          N_max / p + (N_max + D) / p := by
        calc (F.filter (fun m => p ∣ m * (m + D))).card
            ≤ ((Finset.Icc 1 N_max).filter (fun m => p ∣ m) ∪
                (Finset.Icc 1 N_max).filter (fun m => p ∣ m + D)).card :=
              Finset.card_le_card hsplit
          _ ≤ ((Finset.Icc 1 N_max).filter (fun m => p ∣ m)).card +
                ((Finset.Icc 1 N_max).filter (fun m => p ∣ m + D)).card :=
              Finset.card_union_le _ _
          _ ≤ N_max / p + (N_max + D) / p :=
              Nat.add_le_add (count_dvd_Icc_le N_max p hp_pr.pos)
                (count_dvd_shift_Icc_le N_max D p hp_pr.pos)
      have hp_posR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pr.pos
      have hdiv1 : ((N_max / p : ℕ) : ℝ) ≤ (N_max : ℝ) / (p : ℝ) :=
        Nat.cast_div_le
      have hdiv2 : (((N_max + D) / p : ℕ) : ℝ) ≤ ((N_max + D : ℕ) : ℝ) / (p : ℝ) :=
        Nat.cast_div_le
      calc ((F.filter (fun m => p ∣ m * (m + D))).card : ℝ)
          ≤ ((N_max / p : ℕ) : ℝ) + (((N_max + D) / p : ℕ) : ℝ) := by
            exact_mod_cast hnat_le
        _ ≤ (N_max : ℝ) / (p : ℝ) + ((N_max + D : ℕ) : ℝ) / (p : ℝ) := add_le_add hdiv1 hdiv2
        _ = ((2 * N_max + D : ℕ) : ℝ) * (p : ℝ)⁻¹ := by
            push_cast; ring
    have hdenom_pos : (0 : ℝ) < ((2 * N_max + D : ℕ) : ℝ) := by exact_mod_cast (by linarith : 0 < 2 * N_max + D)
    rw [div_le_iff₀ hdenom_pos, mul_comm]
    calc (F.card : ℝ)
        ≤ ∑ p ∈ S_split, ((F.filter (fun m => p ∣ m * (m + D))).card : ℝ) := by
          exact_mod_cast hcard_le
      _ ≤ ∑ p ∈ S_split, ((2 * N_max + D : ℕ) : ℝ) * (p : ℝ)⁻¹ := Finset.sum_le_sum hp_bound
      _ = ((2 * N_max + D : ℕ) : ℝ) * ∑ p ∈ S_split, (p : ℝ)⁻¹ := by rw [← Finset.mul_sum]
  refine ⟨hpoint, hfloor, ?_⟩
  intro χZ hqm hmatch M Y N_max β ε F hN1 hNDU hFsub hFprop hcon hε
  have hS_eq : splitPrimesInRange χZ L U = (Finset.Ioc L U).filter (fun q => Nat.Prime q ∧ χ q = 1) := by
    ext q; simp only [splitPrimesInRange, Finset.mem_filter, hmatch q]
  have hc0 := hfloor F hN1 hNDU hFsub hFprop
  rw [← hS_eq] at hc0
  exact (siegelZero_excluded_of_splitPrime_harmonic_floor hqm).1 hcon hc0 hε

-- ============================================================================
-- SECTION 4: MASTER UNIFIED SIEGEL SPECIFIC-SOLUTIONS THEOREM
-- ============================================================================

/-- **Master Unified Siegel Specific-Solutions Theorem (`SpecificSolutions-EF.pdf`):**
    Integrates:
    1. Zero-Slack Epstein `M_D` positivity (`epsteinThetaZeroSlackContract_unconditional_discharge`,
       `exactFlicker_unconditional_siegel_zero_gate`);
    2. Complete PrimeEx `L`-series (`ζ(s)/ζ(2s) * L(s, χ)`), global `ζ(2σ)⁻¹ > 0`, and `4^{-k}`
       split-desert continuum tower (`completePrimeExMDTower_split_desert_sharpened_continuum_positivity`);
    3. All-`D` finite-point `K+1` boundary reduction (`universal_siegel_zero_finite_point_reduction_all_D`)
       and universal `Order2KRectCert` / Batch-22 Order-6 `2^84` soundness;
    4. Quotient-Zone disjoint split-prime injection ratio & `+D` shift-parity harmonic exclusion. -/
theorem siegel_specificSolutions_epstein_primeEx_and_quotientRatio_master
    {D : ℕ} [NeZero D] (hD2 : 2 ≤ D)
    {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ}
    (hprim : χ.IsPrimitive) (hodd : χ.Odd) (hinv : χ⁻¹ = χ) (hroot : χ.rootNumber = 1)
    (hlift : IsRealCharLift D χ χZ) {wD : ℝ} (hwD : 0 < wD)
    (hL1 : 0 < (DirichletCharacter.LFunction χ 1).re) :
    ((∀ σ : ℝ, (1 / 2 : ℝ) ≤ σ → σ < 1 →
        EpsteinThetaZeroSlackContract χ (epsteinClassNumberH D wD χZ) wD
          (exactFlickerMD D (epsteinClassNumberH D wD χZ) wD χZ) σ) ∧
      (0 < exactFlickerMD D (epsteinClassNumberH D wD χZ) wD χZ 1 →
       (∀ u ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ exactFlickerMD D (epsteinClassNumberH D wD χZ) wD χZ u) →
       ∀ σ : ℝ, (1 / 2 : ℝ) ≤ σ → σ < 1 →
         0 < (DirichletCharacter.LFunction χ (σ : ℂ)).re ∧ DirichletCharacter.LFunction χ (σ : ℂ) ≠ 0)) ∧
    ((∀ {s : ℂ}, 1 < s.re →
        LSeries (fun n => (completePrimeExEpsteinSum χZ n : ℂ)) s =
          (riemannZeta s / riemannZeta (2 * s)) * DirichletCharacter.LFunction χ s) ∧
      (∀ σ : ℝ, (1 / 2 : ℝ) < σ → 0 < ((riemannZeta (2 * (σ : ℂ)))⁻¹).re) ∧
      (∀ (k P_split : ℕ), 2 ≤ P_split → QuadMultCharZ χZ → (∀ z : ℤ, |(χZ z : ℝ)| ≤ 1) →
        (∀ p : ℕ, Nat.Prime p → p < P_split → χZ (p : ℤ) = -1) →
        ((riemannZeta 2).re * (Real.sqrt Real.pi / 2)) * (2 / Real.exp 1) ^ 2 *
            (1 + 9 / (P_split : ℝ)) * (2 * Real.pi / Real.sqrt (D : ℝ)) ^ (-(3 / 2 : ℝ)) /
              (DirichletCharacter.LFunction χ 1).re < (4 : ℝ) ^ k →
        ∀ v ∈ Set.Ioc (0 : ℝ) 1,
          0 < completePrimeExMDTower k D (epsteinClassNumberH D wD χZ) wD χZ v)) ∧
    ((∃ K : ℕ,
        0 < exactFlickerMD D (epsteinClassNumberH D wD χZ) wD χZ 1 →
        (∀ j ∈ Finset.range (K + 1),
          0 ≤ exactFlickerMDTower (2 * j) D (epsteinClassNumberH D wD χZ) wD χZ 1) →
        ∀ σ : ℝ, (1 / 2 : ℝ) ≤ σ → σ < 1 →
          0 < (DirichletCharacter.LFunction χ (σ : ℂ)).re ∧ DirichletCharacter.LFunction χ (σ : ℂ) ≠ 0) ∧
      (∀ {K : ℕ} (cert : Order2KRectCert K), cert.D = D →
        cert.IsSound (epsteinClassNumberH D wD χZ) wD χZ →
        (∀ j : ℕ, 0 ≤ exactFlickerMDTower (2 * j) D (epsteinClassNumberH D wD χZ) wD χZ 1) ∧
        (∀ s : ℝ, (1 / 2 : ℝ) ≤ s → s ≤ 1 → DirichletCharacter.LFunction χ (s : ℂ) ≠ 0))) ∧
    (QuadMultCharZ χZ →
      (∀ {L U M Y : ℕ}, 1 ≤ M → M ≤ L → L ≤ U → M * U ≤ Y → ∀ β : ℝ,
        (1 + 2 * ∑ p ∈ splitPrimesInRange χZ L U, (p : ℝ) ^ (-β)) *
          smoothDivisorPrefixSumBeta χZ β M ≤ smoothDivisorPrefixSumBeta χZ β Y) ∧
      (∀ {L U M Y : ℕ} {β ε c₀ : ℝ},
        SiegelContourRatioContract χZ L U M Y β ε →
        c₀ ≤ ∑ p ∈ splitPrimesInRange χZ L U, (p : ℝ)⁻¹ →
        ε < 2 * c₀ → False)) := by
  have hdisc := epsteinThetaZeroSlackContract_unconditional_discharge hD2 hprim hodd hinv hroot hlift hwD
  have hh_pos : 0 < epsteinClassNumberH D wD χZ := by
    rw [hdisc.2]
    have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by linarith : 0 < D)
    positivity
  have hinv_z := inv_zeta_two_mul_re_pos_and_siegel_weld hD2 hprim hodd hinv hroot hlift
  have hred := universal_siegel_zero_finite_point_reduction_all_D hD2 hprim hodd hinv hroot hlift hwD hL1
  have hcert := allEvenOrder_rectCert_sound_and_batch22_order6_bridge
  refine ⟨⟨hdisc.1, fun hMD1 hMDnn => exactFlicker_unconditional_siegel_zero_gate hD2 hprim hodd hinv hroot hlift hwD hMD1 hMDnn⟩,
    ⟨fun hs => (completePrimeEx_LSeries_eq_zeta_div_zetaTwo_mul_LFunction hD2 hlift hs).2,
     fun σ hσ => (hinv_z.1 σ hσ).2.2.2,
     fun k P_split hP2 hqm habs hdesert hk =>
       completePrimeExMDTower_split_desert_sharpened_continuum_positivity k D P_split hD2 hP2 hqm habs
         hdesert hh_pos hwD hL1 hdisc.2 hk⟩,
    ⟨hred.2, fun cert hCD hsnd => hcert.1 cert hCD hprim hodd hinv hroot hlift hwD hL1 hsnd⟩,
    fun hqm => ⟨fun hM hML hLU hMUY β => (quotientZone_disjoint_splitPrime_injection_ratio hqm).1 hM hML hLU hMUY β |>.2,
      fun hcon hc0 hε => (siegelZero_excluded_of_splitPrime_harmonic_floor hqm).1 hcon hc0 hε⟩⟩

end

end ExactFlickerTheorem.RiemannHypothesis.Research.SiegelQuotientZoneRatioAndShiftParityBridge

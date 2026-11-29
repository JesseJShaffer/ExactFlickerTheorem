module

public import RiemannHypothesis.Research.AllDimWeilToeplitzSpectralAndSquarorialEngine
public import RiemannHypothesis.Research.AllKPowerAbsorberEulerAndLogFreeRatioBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.CompactSupportWeilBasisAndKFreeEngine

open Complex MeasureTheory Filter Set Topology Matrix
open scoped Classical BigOperators ComplexOrder
open ExactFlickerTheorem.RiemannHypothesis.SingleSourceFlickerAndGaussBurau
open ExactFlickerTheorem.RiemannHypothesis.Research.GuinandWeilExplicitFormulaBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.AllDimBochnerGershgorinToeplitzEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.AllDimWeilToeplitzSpectralAndSquarorialEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.AllKPowerAbsorberEulerAndLogFreeRatioBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.FiniteCutoffEvenDepthPsiFolding
open ExactFlickerTheorem.RiemannHypothesis.Research.LcmAnchorChebyshevPsiBridge

@[expose] public section

/-!
# `GRH47b` — Compact-Support Zero-Tail Weil Basis, Pole Annihilation & `k`-Free Recombination

Formalizes Pillar 2 (`Weil-Formalizer`) Native-EFT improvements over bare Gabor Gaussians (`GRH34` /
`RH-GUARD-25a/b/c`):
1. **`kFree_vonMangoldt_recombination_invariance`:** Exact `k`-free + `k`-power correction split of
   `singleSourceVonMangoldtR` (`(1 - k · 1_{k ∣ e}) + (k · 1_{k ∣ e}) = 1` on `p^e`), recombining
   identically inside every prime-power Weil channel;
2. **`compactSupport_weilPrime_exact_finite_truncation_and_grh8_split`:** For ANY cutoff `H ≥ 1`
   and ANY function `F : ℝ → ℂ` vanishing for `log (H + 1) ≤ |u|`, proves exact zero infinite
   prime tail (`C_H = 0`), exact `ppFinset H` finite truncation (`∏ n.minFac = lcmAnchor H`), and
   disjoint `GRH8` 3-way decomposition across `ppOddDepth1 H`, `ppEvenDepth H`, `ppOddDepthGe3 H`;
3. **`compactSupport_pole_annihilation_and_fejer_bochner_posSemidef`:** Proves exact algebraic
   annihilation of the `s = 1` Weil pole on the codimension-2 pole-killed subspace, exact
   support-doubling `[-L, L] → [-2L, 2L]` for convolution, and all-`M` Bochner `PosSemidef` for
   `fejerBoxFourierSymbol h` via `GRH34`.
-/

-- ============================================================================
-- SECTION 1: `k`-FREE VON MANGOLDT & WEIL RECOMBINATION INVARIANCE
-- ============================================================================

/-- `k`-free local exponent filter on `n`: equals `1 - k` when `n = p^e` with `k ∣ e`, else `1`. -/
def kFreeLocalWeight (k n : ℕ) : ℝ :=
  if IsPrimePow n then
    if k ∣ n.factorization n.minFac then (1 : ℝ) - (k : ℝ) else 1
  else 1

/-- `k`-power local correction weight on `n`: equals `k` when `n = p^e` with `k ∣ e`, else `0`. -/
def kPowerCorrWeight (k n : ℕ) : ℝ :=
  if IsPrimePow n then
    if k ∣ n.factorization n.minFac then (k : ℝ) else 0
  else 0

/-- Exact `k`-free + `k`-power Weil recombination (`(1 - k[k∣e]) + k[k∣e] = 1` for all `k, n`). -/
theorem kFree_vonMangoldt_recombination_invariance (k : ℕ) (χZ : ℕ → ℂ) (F : ℝ → ℂ) :
    (∀ n : ℕ, kFreeLocalWeight k n + kPowerCorrWeight k n = 1) ∧
    (∀ n : ℕ,
      (kFreeLocalWeight k n : ℂ) * primePowerWeilTerm χZ F n +
        (kPowerCorrWeight k n : ℂ) * primePowerWeilTerm χZ F n =
      primePowerWeilTerm χZ F n) ∧
    (Summable (fun n : ℕ => ‖primePowerWeilTerm χZ F n‖) →
      (∑' n : ℕ, (kFreeLocalWeight k n : ℂ) * primePowerWeilTerm χZ F n) +
        (∑' n : ℕ, (kPowerCorrWeight k n : ℂ) * primePowerWeilTerm χZ F n) =
      primePowerWeilSum χZ F) := by
  have hsum_one : ∀ n : ℕ, kFreeLocalWeight k n + kPowerCorrWeight k n = 1 := fun n => by
    unfold kFreeLocalWeight kPowerCorrWeight
    split_ifs <;> ring
  have hterm : ∀ n : ℕ,
      (kFreeLocalWeight k n : ℂ) * primePowerWeilTerm χZ F n +
        (kPowerCorrWeight k n : ℂ) * primePowerWeilTerm χZ F n =
      primePowerWeilTerm χZ F n := fun n => by
    have hC : ((kFreeLocalWeight k n : ℂ) + (kPowerCorrWeight k n : ℂ)) = 1 := by
      exact_mod_cast hsum_one n
    calc (kFreeLocalWeight k n : ℂ) * primePowerWeilTerm χZ F n +
          (kPowerCorrWeight k n : ℂ) * primePowerWeilTerm χZ F n
        = ((kFreeLocalWeight k n : ℂ) + (kPowerCorrWeight k n : ℂ)) * primePowerWeilTerm χZ F n := by ring
      _ = primePowerWeilTerm χZ F n := by rw [hC, one_mul]
  refine ⟨hsum_one, hterm, fun hnorm => ?_⟩
  have hb1 : Summable (fun n : ℕ => (kFreeLocalWeight k n : ℂ) * primePowerWeilTerm χZ F n) := by
    refine Summable.of_norm_bounded (hnorm.mul_left (1 + (k : ℝ))) fun n => ?_
    have hnw : ‖(kFreeLocalWeight k n : ℂ)‖ ≤ 1 + (k : ℝ) := by
      unfold kFreeLocalWeight
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
      split_ifs <;> constructor <;> linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hnw (norm_nonneg _)
  have hb2 : Summable (fun n : ℕ => (kPowerCorrWeight k n : ℂ) * primePowerWeilTerm χZ F n) := by
    refine Summable.of_norm_bounded (hnorm.mul_left (k : ℝ)) fun n => ?_
    have hnw : ‖(kPowerCorrWeight k n : ℂ)‖ ≤ (k : ℝ) := by
      unfold kPowerCorrWeight
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
      split_ifs <;> constructor <;> linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hnw (norm_nonneg _)
  rw [← hb1.tsum_add hb2]
  exact tsum_congr hterm

-- ============================================================================
-- SECTION 2: COMPACT-SUPPORT ZERO-TAIL (`C_H = 0`) & `GRH8` 3-WAY PARTITION
-- ============================================================================

private lemma grh8_pairwise_disjoint (H : ℕ) :
    Disjoint (ppOddDepth1 H) (ppEvenDepth H) ∧
    Disjoint (ppOddDepth1 H) (ppOddDepthGe3 H) ∧
    Disjoint (ppEvenDepth H) (ppOddDepthGe3 H) := by
  have h12 : Disjoint (ppOddDepth1 H) (ppEvenDepth H) :=
    Finset.disjoint_left.mpr fun n hn1 hn2 => by
      have hp : n.Prime := (Finset.mem_filter.mp hn1).2
      have hsq : IsSquare n := (Finset.mem_filter.mp hn2).2
      exact hp.not_isSquare hsq
  have h13 : Disjoint (ppOddDepth1 H) (ppOddDepthGe3 H) :=
    Finset.disjoint_left.mpr fun n hn1 hn3 => by
      have hp : n.Prime := (Finset.mem_filter.mp hn1).2
      obtain ⟨p, k, hpr, hk3, _, hpk⟩ := (Finset.mem_filter.mp hn3).2
      have hpow2 : 2 ≤ p ^ k := le_trans hpr.two_le (Nat.le_self_pow (by lia) p)
      have hpr_eq : n.minFac = p := by
        rw [hpk]
        exact (Nat.prime_dvd_prime_iff_eq (Nat.minFac_prime (by lia)) hpr).mp
          ((Nat.minFac_prime (by lia)).dvd_of_dvd_pow (Nat.minFac_dvd _))
      have hnp : p = n := by rw [← hpr_eq, hp.minFac_eq]
      rw [hnp] at hpk
      have hlt : n < n ^ k := lt_self_pow₀ hp.one_lt (by lia)
      linarith
  have h23 : Disjoint (ppEvenDepth H) (ppOddDepthGe3 H) :=
    Finset.disjoint_left.mpr fun n hn2 hn3 => by
      obtain ⟨m, hm⟩ := (Finset.mem_filter.mp hn2).2
      obtain ⟨p, k, hpr, _, hodd, hpk⟩ := (Finset.mem_filter.mp hn3).2
      have hsq_eq : m ^ 2 = p ^ k := by rw [sq, ← hm, hpk]
      have h2m : 2 * m.factorization p = k := by
        have hv := congrArg (fun f : ℕ →₀ ℕ => f p) (congrArg Nat.factorization hsq_eq)
        rw [Nat.factorization_pow, Nat.factorization_pow, Finsupp.smul_apply, Finsupp.smul_apply,
          smul_eq_mul, smul_eq_mul, hpr.factorization_self, mul_one] at hv
        exact hv
      have hkmod : k % 2 = 0 := by rw [← h2m, Nat.mul_mod_right]
      linarith
  exact ⟨h12, h13, h23⟩

/-- **Compact-Support Zero-Tail (`C_H = 0`), `ppFinset H` Collapse & `GRH8` 3-Way Decomposition:** -/
theorem compactSupport_weilPrime_exact_finite_truncation_and_grh8_split
    {H : ℕ} (_hH : 1 ≤ H) (χZ : ℕ → ℂ) (F : ℝ → ℂ)
    (hsupp : ∀ u : ℝ, Real.log ((H + 1 : ℕ) : ℝ) ≤ |u| → F u = 0) :
    (∀ n : ℕ, H + 1 ≤ n → primePowerWeilTerm χZ F n = 0) ∧
    (Summable (fun n : ℕ => ‖primePowerWeilTerm χZ F n‖)) ∧
    primePowerWeilSum χZ F = ∑ n ∈ ppFinset H, primePowerWeilTerm χZ F n ∧
    (∏ n ∈ ppFinset H, n.minFac) = lcmAnchor H ∧
    primePowerWeilSum χZ F =
      (∑ n ∈ ppOddDepth1 H, primePowerWeilTerm χZ F n) +
      (∑ n ∈ ppEvenDepth H, primePowerWeilTerm χZ F n) +
      (∑ n ∈ ppOddDepthGe3 H, primePowerWeilTerm χZ F n) := by
  have hzero_ge : ∀ n : ℕ, H + 1 ≤ n → primePowerWeilTerm χZ F n = 0 := fun n hn => by
    unfold primePowerWeilTerm
    split_ifs with hss
    · have hn_ge : ((H + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hH1_pos : (0 : ℝ) < ((H + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos H
      have hlog_le : Real.log ((H + 1 : ℕ) : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hH1_pos hn_ge
      have hlog_nn : 0 ≤ Real.log (n : ℝ) :=
        le_trans (Real.log_nonneg (by exact_mod_cast (by lia : 1 ≤ H + 1))) hlog_le
      have hF1 : F (Real.log (n : ℝ)) = 0 := hsupp _ (by rw [abs_of_nonneg hlog_nn]; exact hlog_le)
      have hF2 : F (-Real.log (n : ℝ)) = 0 :=
        hsupp _ (by rw [abs_neg, abs_of_nonneg hlog_nn]; exact hlog_le)
      rw [hF1, hF2, mul_zero, mul_zero, add_zero, mul_zero]
    · rfl
  have hnorm_sum : Summable (fun n : ℕ => ‖primePowerWeilTerm χZ F n‖) := by
    refine summable_of_ne_finset_zero (s := Finset.range (H + 1)) fun n hn => ?_
    have hge : H + 1 ≤ n := by rw [Finset.mem_range, not_lt] at hn; exact hn
    rw [hzero_ge n hge, norm_zero]
  have hsum_range : primePowerWeilSum χZ F =
      ∑ n ∈ Finset.range (H + 1), primePowerWeilTerm χZ F n := by
    unfold primePowerWeilSum
    exact tsum_eq_sum fun n hn => hzero_ge n (by rw [Finset.mem_range, not_lt] at hn; exact hn)
  have hpp_eq : (∑ n ∈ Finset.range (H + 1), primePowerWeilTerm χZ F n) =
      ∑ n ∈ ppFinset H, primePowerWeilTerm χZ F n := by
    have hsub : ppFinset H ⊆ Finset.range (H + 1) := fun n hn => by
      have hle := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
      exact Finset.mem_range.mpr (by lia)
    refine (Finset.sum_subset hsub fun n hn hnpp => ?_).symm
    have hn_le : n ≤ H := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    rcases eq_or_ne n 0 with rfl | hn0
    · unfold primePowerWeilTerm
      rw [show isSingleSourceFlicker 0 = false by rfl]; simp
    · have hnpp' : ¬ IsPrimePow n := fun hpp =>
        hnpp (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by lia, hn_le⟩, hpp⟩)
      have hss_f : isSingleSourceFlicker n = false := by
        by_contra h
        have h1 : isSingleSourceFlicker n = true := by
          cases hval : isSingleSourceFlicker n <;> simp_all
        have hpp : IsPrimePow n := by
          rw [isPrimePow_nat_iff]
          obtain ⟨p, e, hp, he, hpe⟩ := (isSingleSourceFlicker_iff_primePow (by lia)).mp h1
          exact ⟨p, e, hp, by lia, hpe.symm⟩
        exact hnpp' hpp
      unfold primePowerWeilTerm; simp [hss_f]
  have hgrh8 := ppFinset_lcmAnchor_and_grh8_partition H
  have hdisj := grh8_pairwise_disjoint H
  have hdisj_u : Disjoint (ppOddDepth1 H ∪ ppEvenDepth H) (ppOddDepthGe3 H) :=
    Finset.disjoint_union_left.mpr ⟨hdisj.2.1, hdisj.2.2⟩
  have hpart_sum : (∑ n ∈ ppFinset H, primePowerWeilTerm χZ F n) =
      (∑ n ∈ ppOddDepth1 H, primePowerWeilTerm χZ F n) +
      (∑ n ∈ ppEvenDepth H, primePowerWeilTerm χZ F n) +
      (∑ n ∈ ppOddDepthGe3 H, primePowerWeilTerm χZ F n) := by
    rw [hgrh8.2.2.2.2, Finset.sum_union hdisj_u, Finset.sum_union hdisj.1]
  exact ⟨hzero_ge, hnorm_sum, hsum_range.trans hpp_eq, hgrh8.1, hsum_range.trans (hpp_eq.trans hpart_sum)⟩

-- ============================================================================
-- SECTION 3: POLE-KILLED SUBSPACE & BOCHNER FEJÉR `PosSemidef`
-- ============================================================================

/-- Nonnegative compactly-supported Fejér / box-tent Fourier symbol `h^2 * (sin(h ξ / 2) / (h ξ / 2))^2`. -/
noncomputable def fejerBoxFourierSymbol (h ξ : ℝ) : ℝ :=
  if ξ = 0 then h ^ 2 else (2 * Real.sin (h * ξ / 2) / ξ) ^ 2

/-- **Pole-Killed Subspace Annihilation, Support Doubling & All-`M` Fejér Bochner `PosSemidef` (`GRH47b.3`):** -/
theorem compactSupport_pole_annihilation_and_fejer_bochner_posSemidef :
    (∀ {M : ℕ} (c wPos wNeg : Fin M → ℂ),
      (∑ j : Fin M, c j * wPos j) = 0 →
      (∑ j : Fin M, c j * wNeg j) = 0 →
      ∑ j : Fin M, ∑ k : Fin M,
        c j * starRingEnd ℂ (c k) * (wPos j * starRingEnd ℂ (wNeg k) + wNeg j * starRingEnd ℂ (wPos k)) = 0) ∧
    (∀ {L : ℝ} (f g : ℝ → ℂ),
      (∀ x : ℝ, L ≤ |x| → f x = 0) →
      (∀ x : ℝ, L ≤ |x| → g x = 0) →
      ∀ u : ℝ, 2 * L ≤ |u| → ∀ x : ℝ, f x * starRingEnd ℂ (g (x - u)) = 0) ∧
    (∀ {h : ℝ}, Integrable (fejerBoxFourierSymbol h) →
      ∀ (M : ℕ) (t : Fin M → ℝ),
        (bochnerCosIntegralMatrix (fejerBoxFourierSymbol h) M t).PosSemidef ∧
        ((bochnerCosIntegralMatrix (fejerBoxFourierSymbol h) M t).map Complex.ofReal).PosSemidef) := by
  refine ⟨fun {M} c wPos wNeg hp hn => ?_, fun {L} f g hf hg u hu x => ?_, fun {h} hint M t => ?_⟩
  · have hsplit :
        (∑ j : Fin M, ∑ k : Fin M,
          c j * starRingEnd ℂ (c k) * (wPos j * starRingEnd ℂ (wNeg k) + wNeg j * starRingEnd ℂ (wPos k))) =
        (∑ j : Fin M, c j * wPos j) * starRingEnd ℂ (∑ k : Fin M, c k * wNeg k) +
        (∑ j : Fin M, c j * wNeg j) * starRingEnd ℂ (∑ k : Fin M, c k * wPos k) := by
      simp_rw [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsplit, hp, hn]
    simp
  · by_cases hx : L ≤ |x|
    · rw [hf x hx, zero_mul]
    · push Not at hx
      have hxu : L ≤ |x - u| := by
        have htri := abs_sub_abs_le_abs_sub u x
        rw [abs_sub_comm] at htri
        linarith
      rw [hg (x - u) hxu, map_zero, mul_zero]
  · have hnn : ∀ ξ : ℝ, 0 ≤ fejerBoxFourierSymbol h ξ := fun ξ => by
      unfold fejerBoxFourierSymbol; split_ifs <;> positivity
    have hb := allDim_bochner_cosSum_and_cosIntegral_posSemidef.{0}.2.1 (fejerBoxFourierSymbol h) hint hnn M t
    exact ⟨hb.2.2.1, hb.2.2.2⟩

end

#print axioms kFree_vonMangoldt_recombination_invariance
#print axioms compactSupport_weilPrime_exact_finite_truncation_and_grh8_split
#print axioms compactSupport_pole_annihilation_and_fejer_bochner_posSemidef

end ExactFlickerTheorem.RiemannHypothesis.Research.CompactSupportWeilBasisAndKFreeEngine

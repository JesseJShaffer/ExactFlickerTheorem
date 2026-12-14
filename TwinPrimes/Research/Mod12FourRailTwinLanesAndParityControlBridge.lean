module

public import TwinPrimes.Research.TwinMonotonePlogCausalVoidAndComplexOMCBridge
public import TwinPrimes.TwinMod24ParityExclusion
public import TwinPrimes.TwinLowerRailSquareImmunityWeld
public import Operations.OvercomingSelbergParity
public import Operations.OMC.NativeOmegaV4_OSPBridge
public import Goldbach.Research.PairedContinuation.OddChannelInvarianceMod12AndSquierConeBridge
public import Goldbach.Research.PairedContinuation.Mod12SquareImmunityAndF37

set_option autoImplicit false

namespace ExactFlickerTheorem.TwinPrimes.Research.Mod12FourRailTwinLanesAndParityControlBridge

@[expose] public section

open scoped BigOperators
open ExactFlickerTheorem.Topologies.Domains.SignedIntegerDomains (GaussInt chi4Int chi4Int_natCast)
open ExactFlickerTheorem.Topologies.Domains.ExactExponentDomains_PrimeEx (eDepthExec eDepthExec_spec)
open ExactFlickerTheorem.ExactSpecies.NativeOmegaV4_QuarterTurnRotor (bigOmega5UP omegaQuarterTurnRotor)
open ExactFlickerTheorem.Operations.OvercomingSelbergParity
  (ParityBypassCertificate osp06_winners_pos_of_parity_bypass)
open ExactFlickerTheorem.Operations.OMC.NativeOmegaV4_OSPBridge
  (rotor_im_eq_zero_of_even_bigOmega_and_re_zero_of_odd rotor_p2_and_sqa_eq_neg_one_real_vs_depth4)
open ExactFlickerTheorem.TwinPrimes.TwinWaveFunctions (TwinPlus)
open ExactFlickerTheorem.TwinPrimes.TwinMod24ParityExclusion
  (twin_plus_square_forces_four_dvd_k twin_center_mod4_mod12_and_even_gamma_balance)
open ExactFlickerTheorem.TwinPrimes.TwinLowerRailSquareImmunityWeld
  (lower_twin_rail_composite_strictly_distinct_factor_pven)
open ExactFlickerTheorem.TwinPrimes.Research.Batch22ThreeStagePhaseVarianceAndExtensionGuard (phaseScaledVar)
open ExactFlickerTheorem.TwinPrimes.Research.TwinMonotonePlogCausalVoidAndComplexOMCBridge
  (sMono mMono sMono_dominates_phaseScaledVar_and_counterexample wall2a_zone1_outer_causal_void
   wall2a_r5_r7_square_immune_onset_gt_qsq gaussQ1Reps gaussPrimQ1Reps eisenS6Reps eisenPrimS6Reps
   wall2c_r5_r7_omega_even_norm_count_exclusion)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.OddChannelInvarianceMod12AndSquierConeBridge
  (ZSqrt3 zSqrt3Norm zSqrt3_mod12_split_sign_and_inert zSqrt3_r5_r7_inert zSqrt3_r1_r11_norm_witnesses
   omegaGauss omegaEisen omegaZSqrt3 omegaCyclo12 full_mod12_omega_conservation
   chi3Int r8_2_guard_mod12_chi12_parity_lock ringSplitCount)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Mod12SquareImmunityAndF37 (mod_add_sub_eq)

/-!
# `16-M5` — Mod-12 Four-Rail Twin Lanes (`R5 ↔ R7` vs. `R11 ↔ R1`), Ring-Parity Isolation & Control Bridge

Pure discrete `ℕ / ℤ` (`LAW-4` & `LAW-5` clean: zero continuous imports, fully constructive, zero cycle with `16-M2`):
1. **Exhaustive Four-Rail Twin-Lane Partition & `0/2` vs. `1/2` Square Asymmetry:**
   for every twin prime pair `(p, p + 2)` with `5 ≤ p`, proves exhaustive disjoint membership in
   `R5 ↔ R7` or `R11 ↔ R1`, `∀ q ≥ 5` prime `q^2 % 12 = 1` (`0/2` square endpoints on `R5 ↔ R7` vs.
   upper-only `1/2` on `R11 ↔ R1`), Mod-24 upper confinement, and witnesses `(23, 25 = 5^2)`, `(47, 49 = 7^2)`.
2. **Mod-12 Ring-Parity Isolation (`ℤ[√3]` vs. `ℤ[i] × ℤ[ω]`):**
   welds `r8_2_guard_mod12_chi12_parity_lock` and `full_mod12_omega_conservation` across all 4 unit rails,
   isolating `R11` (`-p` in `ℤ[√3]`, obstructed in BOTH `x^2 + y^2` and `x^2 - xy + y^2`) vs.
   `R1` (`+p` in `ℤ[√3]`, 4-way split in `ℤ[ζ₁₂]`) against `15-M2`'s `R5 ↔ R7` `ℤ[i] × ℤ[ω]` exclusion.
3. **Unified Four-Rail Parity Control & Guard Summary:**
   unifies `15-M2` (`sMono`/`mMono`, `Wall 2A` Zone-1 void & strict `q^2 < n` onset extended to `R5/R7/R11`),
   `#097` `osp06_winners_pos_of_parity_bypass`, and `#148` `NativeOmegaV4` anti-phase separation with
   `R12-GUARD-TP1` and `R14-GUARD-TP1/TP2/TP3` hooks.
-/

-- ============================================================================
-- Section 0: Modular Arithmetic & Quadratic Obstruction Helpers
-- ============================================================================

private lemma mod_small_of_mod12 (n : ℕ) :
    n % 2 = (n % 12) % 2 ∧ n % 3 = (n % 12) % 3 ∧ n % 4 = (n % 12) % 4 ∧ n % 6 = (n % 12) % 6 :=
  ⟨(Nat.mod_mod_of_dvd n ⟨6, rfl⟩).symm, (Nat.mod_mod_of_dvd n ⟨4, rfl⟩).symm,
   (Nat.mod_mod_of_dvd n ⟨3, rfl⟩).symm, (Nat.mod_mod_of_dvd n ⟨2, rfl⟩).symm⟩

private lemma coprime6_of_unit_mod12 {n : ℕ}
    (h : n % 12 = 1 ∨ n % 12 = 5 ∨ n % 12 = 7 ∨ n % 12 = 11) :
    1 ≤ n ∧ Nat.Coprime n 6 := by
  obtain ⟨hm2, hm3, _, _⟩ := mod_small_of_mod12 n
  have hn1 : 1 ≤ n := by
    by_contra h0
    have hz : n = 0 := Nat.eq_zero_of_not_pos h0
    subst hz; rcases h with h | h | h | h <;> norm_num at h
  have h2 : Nat.Coprime n 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr fun hd => by
    have h0 := Nat.mod_eq_zero_of_dvd hd; rw [hm2] at h0
    rcases h with h | h | h | h <;> (rw [h] at h0; norm_num at h0)).symm
  have h3 : Nat.Coprime n 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr fun hd => by
    have h0 := Nat.mod_eq_zero_of_dvd hd; rw [hm3] at h0
    rcases h with h | h | h | h <;> (rw [h] at h0; norm_num at h0)).symm
  exact ⟨hn1, by simpa only [show 2 * 3 = 6 by norm_num] using Nat.coprime_mul_iff_right.mpr ⟨h2, h3⟩⟩

private lemma sq_mod12_ne_eleven (T : ℕ) : (T * T) % 12 ≠ 11 := by
  have hlt : T % 12 < 12 := Nat.mod_lt T (by norm_num)
  rw [Nat.mul_mod]; generalize T % 12 = r at hlt ⊢
  rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | r'
  all_goals first | (exfalso; linarith) | norm_num

private lemma sq_mod4_zero_or_one (x : ℤ) : (x ^ 2) % 4 = 0 ∨ (x ^ 2) % 4 = 1 := by
  have hdm := Int.mul_ediv_add_emod x 4
  set r := (x % 4).toNat
  have h1 : (r : ℤ) = x % 4 := Int.toNat_of_nonneg (Int.emod_nonneg x (by norm_num))
  have h2 : r < 4 := by exact_mod_cast (h1 ▸ Int.emod_lt_of_pos x (by norm_num))
  rcases r with _ | _ | _ | _ | _ <;> simp only [Nat.cast_zero, Nat.cast_add, Nat.cast_one] at h1
  · have hx : x = 4 * (x / 4) := by linarith
    left; rw [hx, show (4 * (x / 4)) ^ 2 = (4 * (x / 4) * (x / 4)) * 4 by ring, Int.mul_emod_left]
  · have hx : x = 4 * (x / 4) + 1 := by linarith
    right; rw [hx, show (4 * (x / 4) + 1) ^ 2 = 1 + (4 * (x / 4) * (x / 4) + 2 * (x / 4)) * 4 by ring,
      Int.add_mul_emod_self_right]; norm_num
  · have hx : x = 4 * (x / 4) + 2 := by linarith
    left; rw [hx, show (4 * (x / 4) + 2) ^ 2 = (4 * (x / 4) * (x / 4) + 4 * (x / 4) + 1) * 4 by ring,
      Int.mul_emod_left]
  · have hx : x = 4 * (x / 4) + 3 := by linarith
    right; rw [hx, show (4 * (x / 4) + 3) ^ 2 = 1 + (4 * (x / 4) * (x / 4) + 6 * (x / 4) + 2) * 4 by ring,
      Int.add_mul_emod_self_right]; norm_num
  · linarith

private lemma sq_mod3_zero_or_one (x : ℤ) : (x ^ 2) % 3 = 0 ∨ (x ^ 2) % 3 = 1 := by
  have hdm := Int.mul_ediv_add_emod x 3
  set r := (x % 3).toNat
  have h1 : (r : ℤ) = x % 3 := Int.toNat_of_nonneg (Int.emod_nonneg x (by norm_num))
  have h2 : r < 3 := by exact_mod_cast (h1 ▸ Int.emod_lt_of_pos x (by norm_num))
  rcases r with _ | _ | _ | _ <;> simp only [Nat.cast_zero, Nat.cast_add, Nat.cast_one] at h1
  · have hx : x = 3 * (x / 3) := by linarith
    left; rw [hx, show (3 * (x / 3)) ^ 2 = (3 * (x / 3) * (x / 3)) * 3 by ring, Int.mul_emod_left]
  · have hx : x = 3 * (x / 3) + 1 := by linarith
    right; rw [hx, show (3 * (x / 3) + 1) ^ 2 = 1 + (3 * (x / 3) * (x / 3) + 2 * (x / 3)) * 3 by ring,
      Int.add_mul_emod_self_right]; norm_num
  · have hx : x = 3 * (x / 3) + 2 := by linarith
    right; rw [hx, show (3 * (x / 3) + 2) ^ 2 = 1 + (3 * (x / 3) * (x / 3) + 4 * (x / 3) + 1) * 3 by ring,
      Int.add_mul_emod_self_right]; norm_num
  · linarith

private lemma not_sum_two_sq_of_mod4_eq3 {n : ℕ} (h : n % 4 = 3) :
    ¬ ∃ x y : ℤ, x ^ 2 + y ^ 2 = (n : ℤ) := by
  rintro ⟨x, y, hxy⟩
  have hZ : (n : ℤ) % 4 = 3 := by exact_mod_cast h
  rw [← hxy, Int.add_emod] at hZ
  rcases sq_mod4_zero_or_one x with hx | hx <;> rcases sq_mod4_zero_or_one y with hy | hy <;>
    (rw [hx, hy] at hZ; norm_num at hZ)

private lemma not_eisen_norm_of_mod3_eq2 {n : ℕ} (h : n % 3 = 2) :
    ¬ ∃ x y : ℤ, x ^ 2 - x * y + y ^ 2 = (n : ℤ) := by
  rintro ⟨x, y, hxy⟩
  have hZ : (n : ℤ) % 3 = 2 := by exact_mod_cast h
  have hrew : x ^ 2 - x * y + y ^ 2 = (x + y) ^ 2 + (-(x * y)) * 3 := by ring
  rw [← hxy, hrew, Int.add_mul_emod_self_right] at hZ
  rcases sq_mod3_zero_or_one (x + y) with hs | hs <;> (rw [hs] at hZ; norm_num at hZ)

private lemma gaussQ1Reps_empty_of_mod4_eq3 {n : ℕ} (h : n % 4 = 3) : gaussQ1Reps n = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun ⟨x, y⟩ hw => by
    have hsum : x ^ 2 + y ^ 2 = n := (Finset.mem_filter.mp hw).2
    exact not_sum_two_sq_of_mod4_eq3 h ⟨(x : ℤ), (y : ℤ), by exact_mod_cast hsum⟩

private lemma eisenS6Reps_empty_of_mod3_eq2 {n : ℕ} (h : n % 3 = 2) : eisenS6Reps n = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun ⟨x, y⟩ hw => by
    have hsum : x ^ 2 + y ^ 2 = n + x * y := (Finset.mem_filter.mp hw).2.2
    exact not_eisen_norm_of_mod3_eq2 h ⟨(x : ℤ), (y : ℤ), by zify at hsum; linarith⟩

private lemma eDepthExec_zero_of_not_dvd {n q : ℕ} (hn1 : 1 ≤ n) (hq : Nat.Prime q)
    (hnd : ¬ q ∣ n) : eDepthExec n q = 0 := by
  obtain ⟨hd, _⟩ := eDepthExec_spec hn1 hq.two_le
  by_contra hne
  exact hnd (dvd_trans (dvd_pow_self q hne) hd)

-- ============================================================================
-- Section 1: Exhaustive Mod-12 Four-Rail Twin-Lane Partition & Square Asymmetry
-- ============================================================================

/-- **Theorem 1 (Mod-12 Four-Rail Twin-Lane Exhaustive Partition & `0/2` vs. `1/2` Square Asymmetry):** -/
theorem mod12_four_rail_twin_lane_exhaustive_partition :
    (∀ p : ℕ, 5 ≤ p → Nat.Prime p → Nat.Prime (p + 2) →
      ((p % 12 = 5 ∧ (p + 2) % 12 = 7) ∨ (p % 12 = 11 ∧ (p + 2) % 12 = 1)) ∧
      ¬ ((p % 12 = 5 ∧ (p + 2) % 12 = 7) ∧ (p % 12 = 11 ∧ (p + 2) % 12 = 1))) ∧
    (∀ q : ℕ, 5 ≤ q → Nat.Prime q →
      q ^ 2 % 12 = 1 ∧ q ^ 2 % 12 ≠ 5 ∧ q ^ 2 % 12 ≠ 7 ∧ q ^ 2 % 12 ≠ 11) ∧
    (∀ k T : ℕ, 12 * k + 5 ≠ T * T ∧ 12 * k + 7 ≠ T * T ∧ 12 * k + 11 ≠ T * T) ∧
    (∀ k T : ℕ, TwinPlus k = T * T → 4 ∣ k ∧ (T * T) % 24 = 1) ∧
    (Nat.Prime 23 ∧ 23 % 12 = 11 ∧ 23 + 2 = 5 ^ 2 ∧ Nat.Prime 5 ∧ 5 ^ 2 % 12 = 1 ∧
     Nat.Prime 47 ∧ 47 % 12 = 11 ∧ 47 + 2 = 7 ^ 2 ∧ Nat.Prime 7 ∧ 7 ^ 2 % 12 = 1) := by
  refine ⟨fun p hp5 hp hp2 => ?_, fun q hq5 hq => ?_, fun k T => ?_,
    fun k T h => twin_plus_square_forces_four_dvd_k h, by norm_num⟩
  · have hmod6 : p % 6 = 5 :=
      (twin_center_mod4_mod12_and_even_gamma_balance (P := 3) (Γ := 1) (j := 0) (u := 0)
        (by linarith) ⟨hp, hp2⟩ (le_refl 3) (le_refl 1)).1
    have h6_12 : (p % 12) % 6 = 5 := by rw [← (mod_small_of_mod12 p).2.2.2, hmod6]
    have hlt : p % 12 < 12 := Nat.mod_lt p (by norm_num)
    have h5_or_11 : p % 12 = 5 ∨ p % 12 = 11 := by
      generalize p % 12 = r at hlt h6_12
      rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | r'
      all_goals first | (left; rfl) | (right; rfl) | (exfalso; linarith) | (norm_num at h6_12)
    have hadd2 : (p + 2) % 12 = (p % 12 + 2) % 12 := by
      have hsub := mod_add_sub_eq (a := p + 2) (b := 2) (m := 12) (Nat.le_add_left 2 p)
      rw [Nat.add_sub_cancel, Nat.mod_eq_of_lt (by norm_num : 2 < 12)] at hsub
      exact hsub.symm
    refine ⟨?_, fun ⟨⟨h5, _⟩, ⟨h11, _⟩⟩ => by linarith⟩
    rcases h5_or_11 with h5 | h11
    · left; exact ⟨h5, by rw [hadd2, h5]⟩
    · right; exact ⟨h11, by rw [hadd2, h11]⟩
  · have h1 : q ^ 2 % 12 = 1 := wall2a_r5_r7_square_immune_onset_gt_qsq.1 q hq hq5
    exact ⟨h1, by rw [h1]; norm_num, by rw [h1]; norm_num, by rw [h1]; norm_num⟩
  · have h57 := wall2a_r5_r7_square_immune_onset_gt_qsq.2.1 T
    have h11 := sq_mod12_ne_eleven T
    exact ⟨fun h => h57.1 (by rw [← h, Nat.mul_add_mod]),
      fun h => h57.2 (by rw [← h, Nat.mul_add_mod]),
      fun h => h11 (by rw [← h, Nat.mul_add_mod])⟩

-- ============================================================================
-- Section 2: `R11 ↔ R1` vs. `R5 ↔ R7` Ring-Parity Isolation (`ℤ[√3]` vs. `ℤ[i] × ℤ[ω]`)
-- ============================================================================

/-- **Theorem 2 (Mod-12 `R11 ↔ R1` vs. `R5 ↔ R7` Ring-Parity Isolation & Full Mod-12 Conservation):** -/
theorem mod12_r11_r1_vs_r5_r7_ring_parity_isolation :
    (∀ n : ℕ, 1 ≤ n → Nat.Coprime n 6 →
      (-1 : ℤ) ^ omegaZSqrt3 n = chi4Int (n : ℤ) * chi3Int (n : ℤ) ∧
      omegaGauss n + omegaEisen n + omegaZSqrt3 n = 2 * bigOmega5UP n + omegaCyclo12 n) ∧
    (∀ n : ℕ,
      omegaGauss n + omegaEisen n + omegaZSqrt3 n =
        2 * bigOmega5UP n + eDepthExec n 2 + eDepthExec n 3 + omegaCyclo12 n) ∧
    (∀ n : ℕ, (n % 12 = 1 ∨ n % 12 = 11) → (-1 : ℤ) ^ omegaZSqrt3 n = 1) ∧
    (∀ n : ℕ, (n % 12 = 5 ∨ n % 12 = 7) → (-1 : ℤ) ^ omegaZSqrt3 n = -1) ∧
    (∀ {z : ZSqrt3} {p : ℕ}, 5 ≤ p → Nat.Prime p → (zSqrt3Norm z).natAbs = p →
      (p % 12 = 1 → zSqrt3Norm z = (p : ℤ)) ∧ (p % 12 = 11 → zSqrt3Norm z = -(p : ℤ))) ∧
    (zSqrt3Norm ⟨4, 1⟩ = 13 ∧ zSqrt3Norm ⟨1, 2⟩ = -11) ∧
    (∀ n : ℕ, n % 12 = 11 →
      (¬ ∃ x y : ℤ, x ^ 2 + y ^ 2 = (n : ℤ)) ∧
      (¬ ∃ x y : ℤ, x ^ 2 - x * y + y ^ 2 = (n : ℤ)) ∧
      gaussQ1Reps n = ∅ ∧ eisenS6Reps n = ∅) ∧
    (∀ p : ℕ, 5 ≤ p → Nat.Prime p → p % 12 = 1 →
      p % 4 = 1 ∧ p % 3 = 1 ∧ ringSplitCount .cyclo12Z p = 4) ∧
    (∀ p : ℕ, 5 ≤ p → Nat.Prime p → (p % 12 = 5 ∨ p % 12 = 7) →
      ¬ ∃ z : ZSqrt3, (zSqrt3Norm z).natAbs = p) ∧
    (∀ p : ℕ, Nat.Prime p → p % 12 = 5 →
      (gaussQ1Reps p).card = 2 ∧ (gaussPrimQ1Reps p).card = 2 ∧ eisenS6Reps p = ∅) ∧
    (∀ p : ℕ, Nat.Prime p → p % 12 = 7 →
      (eisenS6Reps p).card = 2 ∧ (eisenPrimS6Reps p).card = 2 ∧ gaussQ1Reps p = ∅) ∧
    (∀ p₁ p₂ : ℕ, Nat.Prime p₁ → Nat.Prime p₂ → (p₁ * p₂) % 12 = 5 →
      (p₁ % 4 = 3 ∧ p₂ % 4 = 3 → (gaussQ1Reps (p₁ * p₂)).card = 0) ∧
      (p₁ % 4 = 1 ∧ p₂ % 4 = 1 → 4 ≤ (gaussQ1Reps (p₁ * p₂)).card)) ∧
    (∀ p₁ p₂ : ℕ, Nat.Prime p₁ → Nat.Prime p₂ → (p₁ * p₂) % 12 = 7 →
      (p₁ % 3 = 2 ∧ p₂ % 3 = 2 → (eisenS6Reps (p₁ * p₂)).card = 0) ∧
      (p₁ % 3 = 1 ∧ p₂ % 3 = 1 → 4 ≤ (eisenS6Reps (p₁ * p₂)).card)) := by
  have hchi_eval : ∀ {n : ℕ},
      (n % 12 = 1 → chi4Int (n : ℤ) * chi3Int (n : ℤ) = 1) ∧
      (n % 12 = 11 → chi4Int (n : ℤ) * chi3Int (n : ℤ) = 1) ∧
      (n % 12 = 5 → chi4Int (n : ℤ) * chi3Int (n : ℤ) = -1) ∧
      (n % 12 = 7 → chi4Int (n : ℤ) * chi3Int (n : ℤ) = -1) := fun {n} => by
    obtain ⟨hm2, hm3, hm4, _⟩ := mod_small_of_mod12 n
    have h3Z : (n : ℤ) % 3 = ((n % 3 : ℕ) : ℤ) := by exact_mod_cast rfl
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    all_goals
      rw [chi4Int_natCast]; unfold chi3Int
      rw [hm2, hm4, h3Z, hm3, h]; norm_num
  refine ⟨fun n hn1 hcop => ?_, fun n => (full_mod12_omega_conservation n).2.1,
    fun n h111 => ?_, fun n h57 => ?_,
    fun hp5 hp hnorm => (zSqrt3_mod12_split_sign_and_inert hp5 hp hnorm).2,
    zSqrt3_r1_r11_norm_witnesses, fun n h11 => ?_, fun p hp5 _ hp1 => ?_,
    fun p hp5 hp h57 => zSqrt3_r5_r7_inert hp5 hp h57,
    fun p hp h5 => ?_, fun p hp h7 => ?_,
    wall2c_r5_r7_omega_even_norm_count_exclusion.2.1,
    wall2c_r5_r7_omega_even_norm_count_exclusion.2.2.2.1⟩
  · have hnd2 : ¬ 2 ∣ n := fun hd =>
      Nat.prime_two.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hd (by norm_num : 2 ∣ 6))
    have hnd3 : ¬ 3 ∣ n := fun hd =>
      Nat.prime_three.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hd (by norm_num : 3 ∣ 6))
    have hcons := (full_mod12_omega_conservation n).2.1
    rw [eDepthExec_zero_of_not_dvd hn1 Nat.prime_two hnd2,
      eDepthExec_zero_of_not_dvd hn1 Nat.prime_three hnd3, add_zero, add_zero] at hcons
    exact ⟨r8_2_guard_mod12_chi12_parity_lock hn1 hcop, hcons⟩
  · rcases h111 with h1 | h11
    · obtain ⟨hn1, hcop⟩ := coprime6_of_unit_mod12 (Or.inl h1)
      rw [r8_2_guard_mod12_chi12_parity_lock hn1 hcop, hchi_eval.1 h1]
    · obtain ⟨hn1, hcop⟩ := coprime6_of_unit_mod12 (Or.inr (Or.inr (Or.inr h11)))
      rw [r8_2_guard_mod12_chi12_parity_lock hn1 hcop, hchi_eval.2.1 h11]
  · rcases h57 with h5 | h7
    · obtain ⟨hn1, hcop⟩ := coprime6_of_unit_mod12 (Or.inr (Or.inl h5))
      rw [r8_2_guard_mod12_chi12_parity_lock hn1 hcop, hchi_eval.2.2.1 h5]
    · obtain ⟨hn1, hcop⟩ := coprime6_of_unit_mod12 (Or.inr (Or.inr (Or.inl h7)))
      rw [r8_2_guard_mod12_chi12_parity_lock hn1 hcop, hchi_eval.2.2.2 h7]
  · obtain ⟨_, hm3, hm4, _⟩ := mod_small_of_mod12 n
    have h4 : n % 4 = 3 := by rw [hm4, h11]
    have h3 : n % 3 = 2 := by rw [hm3, h11]
    exact ⟨not_sum_two_sq_of_mod4_eq3 h4, not_eisen_norm_of_mod3_eq2 h3,
      gaussQ1Reps_empty_of_mod4_eq3 h4, eisenS6Reps_empty_of_mod3_eq2 h3⟩
  · obtain ⟨_, hm3, hm4, _⟩ := mod_small_of_mod12 p
    have h23 : ¬ (p = 2 ∨ p = 3) := fun h => h.elim (fun e => by linarith) (fun e => by linarith)
    exact ⟨by rw [hm4, hp1], by rw [hm3, hp1], by unfold ringSplitCount; simp [h23, hp1]⟩
  · have h5w := wall2c_r5_r7_omega_even_norm_count_exclusion.1 p hp h5
    exact ⟨h5w.1, h5w.2, eisenS6Reps_empty_of_mod3_eq2 (by rw [(mod_small_of_mod12 p).2.1, h5])⟩
  · have h7w := wall2c_r5_r7_omega_even_norm_count_exclusion.2.2.1 p hp h7
    exact ⟨h7w.1, h7w.2, gaussQ1Reps_empty_of_mod4_eq3 (by rw [(mod_small_of_mod12 p).2.2.1, h7])⟩

-- ============================================================================
-- Section 3: Unified Four-Rail Parity Control & Guard Summary
-- ============================================================================

/-- **Theorem 3 (Twin Four-Rail Parity Control, `#097`/`#148` Anti-Phase & `R12`/`R14-GUARD-TP` Summary):** -/
theorem twin_four_rail_parity_control_and_guard_summary :
    -- (1) `15-M2` / `R14-GUARD-TP2`: `sMono`/`mMono` strictly dominates `phaseScaledVar` + `[5,5,5] → [15,5,5]`
    ((∀ (p : ℕ) [NeZero p] (x : Fin p → ℤ) (L : ℤ), (∑ j : Fin p, x j) > (p : ℤ) * L →
      ((∑ j : Fin p, x j) - (p : ℤ) * L) ^ 2 > (p - 1 : ℤ) * phaseScaledVar p x →
      (∀ j : Fin p, L + 1 ≤ x j) ∧ sMono p x L = (p : ℤ) ∧ 1 ≤ mMono p x L) ∧
     (let x : Fin 3 → ℤ := ![5, 5, 5]; let y : Fin 3 → ℤ := ![15, 5, 5]
      (∀ j : Fin 3, x j ≤ y j) ∧
      ((∑ j : Fin 3, x j) - (3 : ℤ) * 4) ^ 2 - (3 - 1 : ℤ) * phaseScaledVar 3 x = 9 ∧
      ((∑ j : Fin 3, y j) - (3 : ℤ) * 4) ^ 2 - (3 - 1 : ℤ) * phaseScaledVar 3 y = -231 ∧
      sMono 3 x 4 = 3 ∧ sMono 3 y 4 = 3 ∧ mMono 3 x 4 = 1 ∧ mMono 3 y 4 = 1)) ∧
    -- (2) `15-M2` / `R14-GUARD-TP1`: Zone-1 outer causal void across BOTH `R5 ↔ R7` and `R11 ↔ R1`
    (∀ {q₁ q₂ X : ℕ}, Nat.Prime q₁ → Nat.Prime q₂ → q₁ ≠ q₂ → 5 ≤ q₁ → 5 ≤ q₂ → X < 12 * q₁ * q₂ →
      ∀ r r₁ r₂ : ℕ, ((Finset.range (X + 1)).filter
        (fun m => 12 * m + r ≤ X ∧ (12 * m + r₁) % q₁ = 0 ∧ (12 * m + r₂) % q₂ = 0)).card ≤ 1) ∧
    -- (3) Strict `q^2 < n` onset across ALL 3 square-immune rails `R5, R7, R11`
    (∀ n : ℕ, 2 ≤ n → ¬ Nat.Prime n → (n % 12 = 5 ∨ n % 12 = 7 ∨ n % 12 = 11) →
      5 ≤ n.minFac ∧ n.minFac * n.minFac < n) ∧
    -- (4) `#097` `OSP-06` parity bypass (abstract certificate + grounded bilateral twin-lane filter)
    ((∀ P : ParityBypassCertificate, 1 ≤ P.N_winners) ∧
     (∀ (S_cand : Finset ℕ) (C_asym : ℕ),
      (S_cand.filter (fun p => ¬ (Nat.Prime p ∧ Nat.Prime (p + 2)))).card ≤ C_asym →
      C_asym < S_cand.card →
      1 ≤ (S_cand.filter (fun p => Nat.Prime p ∧ Nat.Prime (p + 2))).card)) ∧
    -- (5) `#148` `NativeOmegaV4` anti-phase separation (`R12-GUARD-TP1` hook)
    ((∀ n : ℕ,
      (bigOmega5UP n % 2 = 0 →
        (omegaQuarterTurnRotor (bigOmega5UP n)).im = 0 ∧
        omegaQuarterTurnRotor (bigOmega5UP n) * omegaQuarterTurnRotor (bigOmega5UP n) = GaussInt.mk 1 0) ∧
      (bigOmega5UP n % 2 = 1 →
        (omegaQuarterTurnRotor (bigOmega5UP n)).re = 0 ∧
        omegaQuarterTurnRotor (bigOmega5UP n) * omegaQuarterTurnRotor (bigOmega5UP n) = GaussInt.mk (-1) 0)) ∧
     (∀ p q : ℕ, Nat.Prime p → Nat.Prime q →
      omegaQuarterTurnRotor (bigOmega5UP p) = GaussInt.mk 0 1 ∧
      omegaQuarterTurnRotor (bigOmega5UP (p * q)) = GaussInt.mk (-1) 0 ∧
      omegaQuarterTurnRotor (bigOmega5UP (p * p)) = GaussInt.mk (-1) 0)) ∧
    -- (6) `R14-GUARD-TP3`: non-primitive `Ω`-odd `p q^2` witnesses vs. primitive filter
    (41 * 31 ^ 2 = 39401 ∧ (155, 124) ∈ gaussQ1Reps 39401 ∧ ¬ Nat.Coprime 155 124 ∧
      (gaussPrimQ1Reps 39401).card = 0 ∧
     43 * 29 ^ 2 = 36163 ∧ (203, 29) ∈ eisenS6Reps 36163 ∧ ¬ Nat.Coprime 203 29 ∧
      (eisenPrimS6Reps 36163).card = 0) := by
  refine ⟨sMono_dominates_phaseScaledVar_and_counterexample,
    fun hq₁ hq₂ hne h5₁ h5₂ hX => (wall2a_zone1_outer_causal_void hq₁ hq₂ hne h5₁ h5₂ hX).2,
    fun n hn2 hnp hrail => ?_,
    ⟨osp06_winners_pos_of_parity_bypass, fun S_cand C_asym hdom hmar => ?_⟩,
    ⟨rotor_im_eq_zero_of_even_bigOmega_and_re_zero_of_odd, fun p q hp hq =>
      let hr := rotor_p2_and_sqa_eq_neg_one_real_vs_depth4 hp hq
      ⟨hr.1, hr.2.1, hr.2.2.1⟩⟩,
    ?_⟩
  · rcases hrail with h5 | h7 | h11
    · exact wall2a_r5_r7_square_immune_onset_gt_qsq.2.2 n hn2 hnp (Or.inl h5)
    · exact wall2a_r5_r7_square_immune_onset_gt_qsq.2.2 n hn2 hnp (Or.inr h7)
    · have hn_eq : n = 6 * (2 * (n / 12) + 1) + 5 := by linarith [Nat.div_add_mod n 12]
      have hlow := lower_twin_rail_composite_strictly_distinct_factor_pven (2 * (n / 12) + 1)
        (hn_eq ▸ hnp)
      dsimp only at hlow
      rw [← hn_eq] at hlow
      obtain ⟨hd_pr, hd5, hd_lt_u, _, _⟩ := hlow
      have hfac : n.minFac * (n / n.minFac) = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
      have hlt := Nat.mul_lt_mul_of_pos_left hd_lt_u hd_pr.pos
      exact ⟨hd5, by rwa [hfac] at hlt⟩
  · have hdisj : Disjoint (S_cand.filter (fun p => Nat.Prime p ∧ Nat.Prime (p + 2)))
        (S_cand.filter (fun p => ¬ (Nat.Prime p ∧ Nat.Prime (p + 2)))) :=
      Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hunion : S_cand.filter (fun p => Nat.Prime p ∧ Nat.Prime (p + 2)) ∪
        S_cand.filter (fun p => ¬ (Nat.Prime p ∧ Nat.Prime (p + 2))) = S_cand := by
      ext a; simp only [Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h => h.elim And.left And.left,
        fun ha => if hp : Nat.Prime a ∧ Nat.Prime (a + 2) then Or.inl ⟨ha, hp⟩ else Or.inr ⟨ha, hp⟩⟩
    exact osp06_winners_pos_of_parity_bypass
      { mechanism := .M3_FTDMPrimeEXPolarityDeconstruct
        A_supply := S_cand.card
        C_credit := 0
        O_actual := (S_cand.filter (fun p => ¬ (Nat.Prime p ∧ Nat.Prime (p + 2)))).card
        C_asym := C_asym
        N_winners := (S_cand.filter (fun p => Nat.Prime p ∧ Nat.Prime (p + 2))).card
        h_conservation := by rw [add_zero, ← Finset.card_union_of_disjoint hdisj, hunion]
        h_asym_dom := hdom
        h_strict_margin := by rw [add_zero]; exact hmar }
  · have htp3 := wall2c_r5_r7_omega_even_norm_count_exclusion.2.2.2.2.2.2.2.2
    exact ⟨htp3.1, htp3.2.1, htp3.2.2.1, htp3.2.2.2.2.1,
      htp3.2.2.2.2.2.1, htp3.2.2.2.2.2.2.1, htp3.2.2.2.2.2.2.2.1, htp3.2.2.2.2.2.2.2.2.2⟩

end

end ExactFlickerTheorem.TwinPrimes.Research.Mod12FourRailTwinLanesAndParityControlBridge

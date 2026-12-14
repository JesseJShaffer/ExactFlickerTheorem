import Goldbach.Research.MirroredMUR.ReciprocalShadow
import FlickerWaveform.ExactFlicker
import Mathlib.Tactic.Primality

/-! The v0.3 higher-owner spectrum, evaluated on the native centered FTDM
channels. The two weights below can retain either endpoint population or
both, at their original quotient and remainder in the Flicker polynomial. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.MirroredMUR

open LegendreClosure.LegendreSingleSquareShellCapstone
open LegendreClosure.KorialFTDMFilterBank
open FlickerWaveform.ExactFlicker

/-- On any interval through B, the proper hits p < n of the whole-window
decoder and the square-onset hits p² ≤ n of the physical profile give
the same zero band. Their positive multiplicities can differ. -/
theorem full_window_zero_iff_profile_empty {A B n : ℕ} (two : 2 ≤ n) (top : n ≤ B) :
    (∀ p, p.Prime → p ≤ B.sqrt → p < n → ¬p ∣ n) ↔ properSources A n = ∅ := by
  rw [properSources_empty_iff two]
  constructor
  · intro clear
    by_contra composite
    have factor := Nat.minFac_prime (Nat.lt_of_succ_le two).ne'
    have small := (gate1_minFac_sq_le_of_composite two composite).2
    exact clear n.minFac factor (small.trans (Nat.sqrt_le_sqrt top))
      (small.trans_lt (Nat.sqrt_lt_self (Nat.lt_of_succ_le two))) (Nat.minFac_dvd n)
  · intro prime p primeP _ proper hit
    exact proper.ne ((Nat.prime_dvd_prime_iff_eq primeP prime).mp hit)

noncomputable def shellPrimeAmplitude (z S n : ℕ) : ℤ :=
  1 - ∑ q ∈ bp2Primes z S, (wOrthZ q n + 1) / (q : ℤ)

/-- A decoded singleton has amplitude one for a prime and zero for its
unique late semiprime strike. Its physical address is retained. -/
theorem shell_amplitude_at {ws z S A B n : ℕ} (shell : SingleSquareShell S A B)
    (cube : B < (z+1)^3) (live : n ∈ bp1RoughSurvivors ws z A B) :
    shellPrimeAmplitude z S n = if n.Prime then 1 else 0 := by
  classical
  have rough : {n} ⊆ bp1RoughSurvivors ws z A B := Finset.singleton_subset_iff.mpr live
  have partition := subset_single_square_shell_exact_partition shell rough
  rw [subset_bp2_card_eq_sum_owner_fibers shell cube rough] at partition
  have decode (q : ℕ) (hq : q ∈ bp2Primes z S) :
      (wOrthZ q n + 1) / (q : ℤ) = ((bp2OwnerFiberOnSubset {n} q).card : ℤ) := by
    have prime := (Finset.mem_filter.mp hq).2
    have nz : (q : ℤ) ≠ 0 := by exact_mod_cast prime.ne_zero
    by_cases hit : q ∣ n
    · simp [wOrthZ_eq_ite_dvd, bp2OwnerFiberOnSubset, Finset.filter_singleton, hit, Int.ediv_self nz]
    · simp [wOrthZ_eq_ite_dvd, bp2OwnerFiberOnSubset, Finset.filter_singleton, hit]
  rw [shellPrimeAmplitude, Finset.sum_congr rfl decode, ← Nat.cast_sum]
  have singleton : (primesOnSubset {n}).card = if n.Prime then 1 else 0 := by
    by_cases prime : n.Prime <;> simp [primesOnSubset, Finset.filter_singleton, prime]
  rw [Finset.card_singleton, singleton] at partition
  by_cases prime : n.Prime
  · rw [ite_eq_left prime] at partition ⊢
    have hzero : ∑ q ∈ bp2Primes z S, (bp2OwnerFiberOnSubset {n} q).card = 0 :=
      Nat.add_left_cancel (partition.symm.trans (Nat.add_zero 1).symm)
    rw [hzero]
    norm_num
  · rw [ite_eq_right prime] at partition ⊢
    rw [Nat.zero_add] at partition
    rw [← partition]
    norm_num

/-- Assign both populations their own weights using only the transmitted
channels and the selected rough bank. -/
noncomputable def shellFTDMWeight (T : Finset ℕ) (z S : ℕ)
    (onPrime onComposite : ℕ → ℚ) (n : ℕ) : ℚ :=
  if n ∈ T then
    (shellPrimeAmplitude z S n : ℚ) * onPrime n +
      (1 - (shellPrimeAmplitude z S n : ℚ)) * onComposite n
  else 0

/-- The integer channel decoder and the direct species read give identical
weights for every address, including addresses outside the donor bank. -/
theorem shell_ftdm_weight_eq {ws z S A B : ℕ} {T : Finset ℕ}
    (shell : SingleSquareShell S A B) (cube : B < (z+1)^3)
    (rough : T ⊆ bp1RoughSurvivors ws z A B) (onPrime onComposite : ℕ → ℚ) :
    shellFTDMWeight T z S onPrime onComposite =
      fun n => if n ∈ T then (if n.Prime then onPrime n else onComposite n) else 0 := by
  funext n
  by_cases present : n ∈ T
  · have read := shell_amplitude_at shell cube (rough present)
    by_cases prime : n.Prime <;> simp [shellFTDMWeight, present, read, prime]
  · simp [shellFTDMWeight, present]

/-- Source-125 centered readings on the physical pulse grid give the
source-ordered GPF quotient-zone polynomial, with both populations at
their exact WaveSet monomials. Set the composite weight to zero to read
the prime band on a reflected donor bank. -/
theorem shell_ftdm_grid_eq_quotient_zone {ws z S A B width W U : ℕ} {T : Finset ℕ}
    (shell : SingleSquareShell S A B) (cube : B < (z+1)^3)
    (rough : T ⊆ bp1RoughSurvivors ws z A B)
    (sp : ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14) (nonunit : sp ≠ .UNIT)
    (onPrime onComposite : ℕ → ℚ) (pos : 1 ≤ width) (wp : 1 ≤ W) (aligned : W ∣ width) :
    pulseGridFlickerPoly sp (shellFTDMWeight T z S onPrime onComposite) width W U =
      quotientZoneFlickerPoly sp
        (fun n => if n ∈ T then (if n.Prime then onPrime n else onComposite n) else 0)
        width W U := by
  rw [shell_ftdm_weight_eq shell cube rough]
  exact pulseGridFlickerPoly_eq_quotientZoneFlickerPoly sp nonunit _ pos wp aligned

/-- The first positive 210-wave on each donor bank in the million-index
test supplies these two signed decompositions of the same prescribed even. -/
theorem million_shell_donor_witnesses {width : ℕ} (pos : 0 < width) :
    997333 ∈ FlickerFTDMTransmission.frameWinners width 1000001000000 ∧
    Nat.Prime 1000001000773 ∧ Nat.Prime 773 ∧
    (1000001000773 : ℤ) - 773 = 1000001000000 ∧
    (1000000 : ℕ)^2 < 1000000002667 ∧ (1000001000773 : ℕ) < 1000001^2 := by
  have donor : Nat.Prime 997333 := by
    primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7,31,383]}])
  have upper : Nat.Prime 1000000002667 := by
    primality (cert := .witnesses [
      .lucas {root := 5, primeFactors := [2,3,7,97,1949,125941]},
      .lucas {root := 2, primeFactors := [2,487]},
      .lucas {root := 2, primeFactors := [2,3,5,2099]},
      .lucas {root := 2, primeFactors := [2,1049]},
      .lucas {root := 3, primeFactors := [2,131]}])
  have signedUpper : Nat.Prime 1000001000773 := by
    primality (cert := .witnesses [
      .lucas {root := 2, primeFactors := [2,3,109,359,379,1873]},
      .lucas {root := 10, primeFactors := [2,3,13]}])
  exact ⟨(ForwardBitmapStepping.mem_frameWinners pos).mpr
    ⟨⟨by norm_num, by norm_num⟩, donor, upper⟩,
    signedUpper, by norm_num, by norm_num, by norm_num, by norm_num⟩

end ExactFlickerTheorem.Goldbach.Research.MirroredMUR

module

public import LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore
public import Goldbach.Research.PairedContinuation.LegendrePhaseTwoSpeciesAndUnitaryMomentBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreHeadAlignedPulseAndPhaseFreeWideBridge
  (headClearPred shellIoc)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge
  (shellTop)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendrePhaseTwoSpeciesAndUnitaryMomentBridge
  (straddlingSemiprimePred cube_horizon_rotor shell_pair_straddles_midpoint)

/-- A physically contained wave has exactly two head-clear species below its
cube frontier. The semiprime debit is counted on the same wave addresses. -/
theorem selected_frame_species_balance {N z A δ j : ℕ}
    (hN : 1 ≤ N) (hz : z ≤ N) (cut : shellTop N < (z + 1) ^ 3)
    (hframe : waveInterval A δ j ⊆ shellIoc N) :
    ((waveInterval A δ j).filter (headClearPred z)).card =
      ((waveInterval A δ j).filter Nat.Prime).card +
      ((waveInterval A δ j).filter (straddlingSemiprimePred N z)).card := by
  let C := waveInterval A δ j
  have aboveTwo {x : ℕ} (hx : x ∈ C) : 2 ≤ x := by
    have hxlo := (Finset.mem_Ioc.mp (hframe hx)).1
    nlinarith
  have primeEq : (C.filter (headClearPred z)).filter Nat.Prime = C.filter Nat.Prime := by
    ext x
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hx, _⟩, hp⟩
      exact ⟨hx, hp⟩
    · rintro ⟨hx, hp⟩
      refine ⟨⟨hx, fun p pp bound dvd => ?_⟩, hp⟩
      have eq := (Nat.prime_dvd_prime_iff_eq pp hp).mp dvd
      have hxlo := (Finset.mem_Ioc.mp (hframe hx)).1
      have hNx : N < x := by nlinarith
      exact (not_le_of_gt hNx) (eq ▸ bound.trans hz)
  have debitEq : (C.filter (headClearPred z)).filter (fun x => ¬ x.Prime) =
      C.filter (straddlingSemiprimePred N z) := by
    ext x
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hx, clear⟩, composite⟩
      have hshell := hframe hx
      rcases cube_horizon_rotor (aboveTwo hx) (Finset.mem_Ioc.mp hshell).2 clear cut with
        ⟨prime, _⟩ | ⟨p, q, pp, qp, pz, pq, prodEq, _⟩
      · exact False.elim (composite prime)
      · have ⟨low, high⟩ := shell_pair_straddles_midpoint pq (prodEq ▸ hshell)
        exact ⟨hx, p, q, pp, qp, pz, low, high, prodEq⟩
    · rintro ⟨hx, p, q, pp, qp, pz, low, high, prodEq⟩
      have hxlo := (Finset.mem_Ioc.mp (hframe hx)).1
      have hNx : N < x := by nlinarith
      refine ⟨⟨hx, fun a ap az dvd => ?_⟩, fun prime => ?_⟩
      · rw [prodEq] at dvd
        exact (ap.dvd_mul.mp dvd).elim
          (fun d => (not_le_of_gt pz) (((Nat.prime_dvd_prime_iff_eq ap pp).mp d) ▸ az))
          (fun d => (not_le_of_gt (pz.trans (low.trans_lt high)))
            (((Nat.prime_dvd_prime_iff_eq ap qp).mp d) ▸ az))
      · have pd : p ∣ x := prodEq.symm ▸ dvd_mul_right p q
        have pEq := (Nat.prime_dvd_prime_iff_eq pp prime).mp pd
        exact (not_le_of_gt hNx) (pEq ▸ low)
  change (C.filter (headClearPred z)).card =
    (C.filter Nat.Prime).card + (C.filter (straddlingSemiprimePred N z)).card
  rw [← primeEq, ← debitEq, Finset.card_filter_add_card_filter_not]

/-- The exact local species surplus is the arithmetic input needed by the
checked wave-to-shell receiver. Both counts use one physical full wave. -/
theorem selected_frame_strict_species_surplus {N z A δ j : ℕ}
    (hN : 1 ≤ N) (hz : z ≤ N) (cut : shellTop N < (z + 1) ^ 3)
    (hlo : N * N < j * A + δ)
    (hhi : (j + 1) * A + δ ≤ (N + 1) * (N + 1))
    (surplus : ((waveInterval A δ j).filter (straddlingSemiprimePred N z)).card <
      ((waveInterval A δ j).filter (headClearPred z)).card) :
    ∃ p : ℕ, Nat.Prime p ∧ N * N < p ∧ p < (N + 1) * (N + 1) := by
  have hframe : waveInterval A δ j ⊆ shellIoc N := by
    intro x hx
    obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hx
    refine Finset.mem_Ioc.mpr ⟨lt_of_lt_of_le hlo hl, ?_⟩
    exact Nat.le_sub_one_of_lt (lt_of_lt_of_le hu hhi)
  have balance := selected_frame_species_balance hN hz cut hframe
  have hpPos : 0 < ((waveInterval A δ j).filter Nat.Prime).card := by
    nlinarith
  have hlive : ¬ waveIsDead A δ j := by
    intro dead
    obtain ⟨p, hp⟩ := Finset.card_pos.mp hpPos
    obtain ⟨hmem, hprime⟩ := Finset.mem_filter.mp hp
    exact dead p hmem hprime
  exact live_frame_to_legendre hlo hhi hlive

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

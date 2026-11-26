import MURClosure.UpperRasterMUR
import Goldbach.Research.PairedContinuation.CayleyPeanoPromotion

/-!+# Native next-prime promotion on a prime donor bank

The existing square-stop rule classifies only the reflected endpoint; the
donor endpoint is already prime. Failures therefore occupy one donor phase,
with the new-prime seed preserved as a success inside that phase.
Distinct-phase occupancy is an explicit input, not a uniform tail claim.
-/

set_option autoImplicit false

namespace FiveUP.MUR.ReciprocalCofactor

open ExactFlickerTheorem.FlickerWaveform.Evolution.PnPlusOneFlickerEvolution
  (PnPlusOneEvolutionStep)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation
  (earlierOwnersClear prime_at_square_stop)
open ExactFlickerTheorem.Goldbach.Research.FlickerFTDMTransmission (frameWinners)
open ExactFlickerTheorem.Goldbach.Research.ForwardBitmapStepping (mem_frameWinners)

/-- Native prime-bank receiver, retaining the new-prime self exception. -/
theorem native_prime_bank_promotion_winner_iff (s : PnPlusOneEvolutionStep)
    {A E g : ℕ} (hA : 0 < A) (hg : g.Prime) (hgE : g ≤ E)
    (h2 : 2 ≤ E - g) (hhalf : E - g ≤ E / 2)
    (hstop : E - g < s.p_after ^ 2) (hclear : earlierOwnersClear A s.p_next (E - g)) :
    E - g ∈ frameWinners A E ↔ E - g = s.p_next ∨ ¬ s.p_next ∣ E - g := by
  rw [mem_frameWinners hA, Nat.sub_sub_self hgE]
  simp only [h2, hhalf, hg, and_true, true_and]
  exact prime_at_square_stop s h2 hstop hclear

/-- All failed donors are in the target residue, excluding the successful prime seed. -/
theorem native_promotion_failed_donors_eq (s : PnPlusOneEvolutionStep)
    {A E : ℕ} (hA : 0 < A) (D : Finset ℕ)
    (hbank : ∀ g ∈ D, g.Prime ∧ g ≤ E ∧ 2 ≤ E - g ∧ E - g ≤ E / 2 ∧
      E - g < s.p_after ^ 2 ∧ earlierOwnersClear A s.p_next (E - g)) :
    D.filter (fun g => E - g ∉ frameWinners A E) =
      D.filter (fun g => E - g ≠ s.p_next ∧ g % s.p_next = E % s.p_next) := by
  ext g
  simp only [Finset.mem_filter]
  refine and_congr_right fun hgD => ?_
  obtain ⟨hg, hgE, h2, hhalf, hstop, hclear⟩ := hbank g hgD
  rw [native_prime_bank_promotion_winner_iff s hA hg hgE h2 hhalf hstop hclear]
  simp only [not_or, not_not]
  have hphase : s.p_next ∣ E - g ↔ g % s.p_next = E % s.p_next :=
    (Nat.modEq_iff_dvd' hgE).symm
  exact and_congr Iff.rfl hphase

/-- A single physical donor-phase count bounds all promotion failures. -/
theorem native_promotion_failed_phase_card_le (s : PnPlusOneEvolutionStep)
    {A E : ℕ} (hA : 0 < A) (D : Finset ℕ)
    (hbank : ∀ g ∈ D, g.Prime ∧ g ≤ E ∧ 2 ≤ E - g ∧ E - g ≤ E / 2 ∧
      E - g < s.p_after ^ 2 ∧ earlierOwnersClear A s.p_next (E - g)) :
    (D.filter (fun g => E - g ∉ frameWinners A E)).card ≤
      (D.filter (fun g => g % s.p_next = E % s.p_next)).card := by
  rw [native_promotion_failed_donors_eq s hA D hbank]
  apply Finset.card_le_card
  intro g hg
  obtain ⟨hgD, _, hphase⟩ := Finset.mem_filter.mp hg
  exact Finset.mem_filter.mpr ⟨hgD, hphase⟩

/-- Exact bank balance after next-prime promotion, including the prime-self rescue. -/
theorem native_promotion_winner_failure_balance (s : PnPlusOneEvolutionStep)
    {A E : ℕ} (hA : 0 < A) (D : Finset ℕ)
    (hbank : ∀ g ∈ D, g.Prime ∧ g ≤ E ∧ 2 ≤ E - g ∧ E - g ≤ E / 2 ∧
      E - g < s.p_after ^ 2 ∧ earlierOwnersClear A s.p_next (E - g)) :
    (D.filter (fun g => E - g ∈ frameWinners A E)).card +
      (D.filter (fun g => E - g ≠ s.p_next ∧ g % s.p_next = E % s.p_next)).card = D.card := by
  rw [← native_promotion_failed_donors_eq s hA D hbank]
  exact Finset.card_filter_add_card_filter_not (fun g => E - g ∈ frameWinners A E)

/-- Two distinct occupied donor phases escape the only possible failed phase. -/
theorem native_promotion_winner_of_two_phases (s : PnPlusOneEvolutionStep)
    {A E : ℕ} (hA : 0 < A) (D : Finset ℕ)
    (hbank : ∀ g ∈ D, g.Prime ∧ g ≤ E ∧ 2 ≤ E - g ∧ E - g ≤ E / 2 ∧
      E - g < s.p_after ^ 2 ∧ earlierOwnersClear A s.p_next (E - g))
    (hocc : 1 < (D.image (fun g => g % s.p_next)).card) :
    ∃ g ∈ D, E - g ∈ frameWinners A E := by
  by_contra hnone
  have hsub : D.image (fun g => g % s.p_next) ⊆ {E % s.p_next} := by
    intro r hr
    obtain ⟨g, hgD, rfl⟩ := Finset.mem_image.mp hr
    have hfail : g ∈ D.filter (fun g => E - g ∉ frameWinners A E) :=
      Finset.mem_filter.mpr ⟨hgD, fun hw => hnone ⟨g, hgD, hw⟩⟩
    rw [native_promotion_failed_donors_eq s hA D hbank] at hfail
    exact Finset.mem_singleton.mpr (Finset.mem_filter.mp hfail).2.2
  have hcard : (D.image (fun g => g % s.p_next)).card ≤ 1 := by
    simpa only [Finset.card_singleton] using Finset.card_le_card hsub
  exact (not_lt_of_ge hcard) hocc

/-- The actual upper raster, scoped by earlier proper-owner clearance of its complements. -/
noncomputable def nativePromotionUpperCandidates (s : PnPlusOneEvolutionStep)
    (A M : ℕ) (hM : 6 ≤ M) : Finset ℕ := by
  classical
  exact (murUpperPrimeBank A M (by linarith)).filter
    (fun g => earlierOwnersClear A s.p_next (2 * M - g))

/-- Physical upper-raster specialization; complement primality is concluded, not assumed. -/
theorem native_promoted_upper_bank_two_phase_witness (s : PnPlusOneEvolutionStep)
    (A M : ℕ) (hA : 0 < A) (hM : 6 ≤ M) (hstop : M - 1 < s.p_after ^ 2)
    (hocc : 1 < ((nativePromotionUpperCandidates s A M hM).image
      (fun g => g % s.p_next)).card) :
    ∃ a, a ∈ frameWinners A (2 * M) ∧ a < M := by
  classical
  let D := nativePromotionUpperCandidates s A M hM
  have hbank : ∀ g ∈ D, g.Prime ∧ g ≤ 2 * M ∧ 2 ≤ 2 * M - g ∧
      2 * M - g ≤ (2 * M) / 2 ∧ 2 * M - g < s.p_after ^ 2 ∧
      earlierOwnersClear A s.p_next (2 * M - g) := by
    intro g hg
    obtain ⟨hgD, hclear⟩ := Finset.mem_filter.mp hg
    obtain ⟨hMg, hghi, hgPrime⟩ := (mem_murUpperPrimeBank (by linarith : 3 ≤ M)).mp hgD
    have hpred : 2 * M - 3 + 3 = 2 * M := Nat.sub_add_cancel (by linarith)
    have hgE : g ≤ 2 * M := by linarith
    have hsum : 2 * M - g + g = 2 * M := Nat.sub_add_cancel hgE
    have hMpred : M - 1 + 1 = M := Nat.sub_add_cancel (by linarith)
    have hsmall : 2 * M - g ≤ M - 1 := by linarith
    have hhalf : 2 * M - g ≤ (2 * M) / 2 := by
      rw [Nat.mul_div_cancel_left M (by norm_num : 0 < 2)]
      linarith
    exact ⟨hgPrime, hgE, by linarith, hhalf, hsmall.trans_lt hstop, hclear⟩
  obtain ⟨g, hg, hwin⟩ := native_promotion_winner_of_two_phases s hA D hbank hocc
  have hgD := (Finset.mem_filter.mp hg).1
  have hMg := ((mem_murUpperPrimeBank (by linarith : 3 ≤ M)).mp hgD).1
  have hsum := Nat.sub_add_cancel (hbank g hg).2.1
  exact ⟨2 * M - g, hwin, by linarith⟩

end FiveUP.MUR.ReciprocalCofactor

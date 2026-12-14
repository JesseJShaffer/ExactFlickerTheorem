import TwinPrimes.Research.TwinGrowthAndResonanceLocks.UnconditionalMergeSuperadditivityGrowth
import TwinPrimes.Research.OneStepCRT.OldMeanFourChannelIdentity
import TwinPrimes.Research.OneStepCRT.GammaNatOneStepAndZoneSDecay
import TwinPrimes.Research.WakeBitmap.TwinWakePhiBetaCapstone
import TwinPrimes.Research.InductiveFq.ThreeZoneAbelSplit
import TwinPrimes.Research.InductiveFq.InductiveTransferCapstone
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
import TwinPrimes.TwinWaveFunctions

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.TwinZeroTailAndTwoMergeLocks
noncomputable section
open Finset TwinWakeAndBitmapRuns TwinOneStepFourChannelCRT TwinGrowthAndResonanceLocks
open TwinInductiveFqFloor TwinPrimes.TwinWaveFunctions
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion

variable {X Y : GapCycle} {l β : ℚ} {p : ℕ}

/-- The left and right gaps meet at the surviving center. Wrap the second gap. -/
def mergeChannel (M : MergePartition X Y p) (i : ℕ) : Fin 4 :=
  mergeClass (M.len (i % Y.count) - 1) (M.len ((i+1) % Y.count) - 1)

theorem step_of_sink_and_noTail_contract (h5 : 5 ≤ p) (hl : 0 ≤ l) (hb : 0 ≤ β)
    (M : MergePartition X Y p) (mono : Monotone (X.w l)) (ch : ℕ → Fin 4)
    (prev : gapCov X l ≤ β * energy X l)
    (sink : oldChannelCov Y X l ch 2 + oldChannelCov Y X l ch 3 ≤
      (meanGain Y l - meanGain X l)^2)
    (noTail : oldChannelCov Y X l ch 0 + oldChannelCov Y X l ch 1 ≤
      gammaNat p * gapCov X l) :
    gapCov Y l ≤ β * energy Y l := by
  have g0 : 0 ≤ gammaNat p := sq_nonneg _
  obtain ⟨hr,hs⟩ := retention h5
  have g1 : gammaNat p ≤ 1 := by unfold gammaNat; nlinarith
  have growth := energy_growth_of_nondecreasing_merge_partition h5 hl M mono
  calc
    gapCov Y l ≤ gammaNat p * gapCov X l := by
      rw [gapCov_eq_four_channel_old_mean_sub_mean_shift X Y l ch]
      linarith only [sink,noTail]
    _ ≤ gammaNat p * (β * energy X l) := mul_le_mul_of_nonneg_left prev g0
    _ ≤ β * energy X l := mul_le_of_le_one_left (mul_nonneg hb (sq_nonneg _)) g1
    _ ≤ β * energy Y l := mul_le_mul_of_nonneg_left
      (growth.trans (mul_le_of_le_one_left (sq_nonneg _) g1)) hb

/-- The channel is fixed by the physical merge lengths, including the cyclic seam.
Each stage has one partition across all tilts. Test inequalities at positive energy. -/
def TwoObligationRows (n₀ : ℕ) (D : ℕ → GapCycle) (μ : ℕ → ℚ) (β : ℚ) : Prop :=
  0 ≤ β ∧ ∀ n, n₀ ≤ n →
    let X := D n
    let Y := D (n+1)
    let p := genPrimeAt (n+1)
    ∃ M : MergePartition X Y p, ∀ l : ℚ, 0 ≤ l → l * μ (n+1) ≤ 13/20 →
      0 < energy Y l → Monotone (X.w l) ∧
      let ch := mergeChannel M
      oldChannelCov Y X l ch 2 + oldChannelCov Y X l ch 3 ≤ (meanGain Y l - meanGain X l)^2 ∧
      oldChannelCov Y X l ch 0 + oldChannelCov Y X l ch 1 ≤ gammaNat p * gapCov X l

variable {n₀ : ℕ} {D : ℕ → GapCycle} {μ : ℕ → ℚ}

theorem twins_of_two_obligation_rows
    (H : WakeEvolution n₀ D μ β) (window : WindowReadout n₀ D μ β)
    (base : BasePass n₀ D μ β) (rows : TwoObligationRows n₀ D μ β) :
    ∀ K : ℕ, ∃ k, K ≤ k ∧ IsTwinPrimeSlot k ∧ Nat.Coprime (TwinMinus k) (TwinPlus k) := by
  apply twin_wake_phi_beta_capstone H _ window
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact base
  | succ i hi ih =>
    intro l hl ht
    have he : 0 ≤ energy (D (i+1)) l := sq_nonneg _
    rcases he.eq_or_lt with h|h
    · have hm := sub_eq_zero.mp (sq_eq_zero_iff.mp h.symm)
      rw [zero_gain_cov _ hl hm,hm]
      simp
    obtain ⟨M,row⟩ := rows.2 i hi
    obtain ⟨mono,hs,hc⟩ := row l hl ht h
    have hm : μ i ≤ μ (i+1) := by
      rw [H.next i hi]
      exact mul_le_of_le_one_left (H.pos _ (Nat.le.step hi)).le (sub_le_self _ (by positivity))
    exact step_of_sink_and_noTail_contract (H.stage i hi) hl rows.1 M mono (mergeChannel M)
      (ih l hl ((mul_le_mul_of_nonneg_left hm hl).trans ht)) hs hc

end
end ExactFlickerTheorem.Research.TwinZeroTailAndTwoMergeLocks

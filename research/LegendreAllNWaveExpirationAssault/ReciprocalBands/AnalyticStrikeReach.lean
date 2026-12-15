import AnalyticStrikeSpread
import AnalyticStrikeDrop
import AnalyticSignedHead
import AnalyticBandReserve
import AnalyticPhaseReserve
import AnalyticPhaseRays
import ReciprocalPhaseDepth
import ReciprocalBandBalance
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
import RiemannHypothesis.Research.FactorialValuationReciprocalPrimeAndPairConstantBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
open RiemannHypothesis.Research.FactorialValuationReciprocalPrimeAndPairConstantBridge
noncomputable section

variable {N b : ℕ}

/-- Pay a whole further interval of first owners even if every one is heavy.
    No assumption on prime survival or on the signs at intermediate cuts. -/
theorem extended_screen_reserve (hl : 4000000000 ≤ Nat.log 2 N)
    (hb : phaseHead N ≤ b) (hw : b ≤ N.sqrt) (hr : b^100 ≤ phaseHead N^103) :
    let s := phaseHead N
    let y := N.sqrt
    let z := icbrtNat (N*N+2*N)
    2*(N:ℝ)*(9/1000) + headGain s * screenSum N s (mixCredit y z) ≤
      headGain b * screenSum N b (bandValue y z) := by
  intro s y z
  obtain ⟨hs,_,_⟩ := phase_head_size hl
  obtain ⟨hf,hfl⟩ := phase_bank_size hl
  have hb0 := (Nat.zero_lt_of_lt hs).trans_le hb
  have hv : 6000 ≤ Real.log s := by
    rw [show s = phaseHead N from rfl, phaseHead,Nat.cast_pow,Real.log_pow,Nat.cast_ofNat]
    linarith
  have hsl : 0 < Real.log s := by linarith
  have hbl := hsl.trans_le (Real.log_le_log (by positivity : 0 < (s:ℝ))
    (by exact_mod_cast hb : (s:ℝ) ≤ b))
  have he := (Nat.cast_le (α := ℝ)).mpr hr
  rw [Nat.cast_pow,Nat.cast_pow] at he
  have hk := Real.log_le_log (by positivity : 0 < (b:ℝ)^100) he
  rw [Real.log_pow,Real.log_pow] at hk
  norm_num at hk
  have hm : Real.log b / Real.log s ≤ 103/100 := by
    rw [div_le_iff₀ hsl]
    exact (by dsimp only [s]; linarith only [hk])
  have h3 : 3 / Real.log s ≤ 1/2000 := by
    rw [div_le_iff₀ hsl]
    linarith
  have hp : (∑ p ∈ priceBand s b, 1/(p:ℝ)) ≤ 61/2000 := by
    refine (reciprocal_prime_sum_elementary_bounds (le_trans (by norm_num) hs) hb).2.trans ?_
    change Real.log (Real.log b / Real.log s) + 3 / Real.log s ≤ _
    linarith only [hm,h3,Real.log_le_sub_one_of_pos (div_pos hbl hsl)]
  have hq : (∑ p ∈ heavyLabels N s b y z, 1/(p:ℝ)) ≤ 61/2000 :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset (heavyStrike N y z) (priceBand s b))
      (fun p _ _ => by positivity)).trans hp
  have hz : y ≤ z := by
    apply le_icbrtNat_of_cube_le
    rw [pow_succ,sq]
    exact (Nat.mul_le_mul (Nat.sqrt_le N) (Nat.sqrt_le_self N)).trans (Nat.le_add_right _ _)
  have hh := positive_spread hl (le_refl s) hb hw (shell_cross_cut N)
  have h0 : headGain s * screenSum N s (bandValue y z) ≤ positiveHead N s y z :=
    le_max_left ..
  have h1 := phase_screen_reserve hl (hb.trans hw) hz (Nat.sqrt_le_self N)
    (by rw [sq]; exact (Nat.lt_succ_sqrt N).le)
  have hn := hb0.trans_le (hw.trans (Nat.sqrt_le_self N))
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  have hu : 2*(N:ℝ)*(9/1000) + headGain s * screenSum N s (mixCredit y z) ≤
      positiveHead N b y z := by
    dsimp only [s,y,z] at *
    linarith only [h0,h1,hh,hn',mul_le_mul_of_nonneg_left hp hn'.le,
      mul_le_mul_of_nonneg_left hq hn'.le]
  have ht : 0 ≤ screenSum N s (mixCredit y z) :=
    sum_nonneg fun _ _ => by unfold mixCredit; positivity
  exact (le_max_iff.mp hu).resolve_right (not_le.mpr
    (add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg (gain_pos _).le ht)))

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

import AnalyticChannelFloor
import AnalyticFixedReserve
import AnalyticSignedHead
import AnalyticLongColumn
import AnalyticBandReserve
import AnalyticPhaseBill
import AnalyticPhaseCuts
import AnalyticPhaseReserve
import AnalyticMiddleReserve
import AnalyticEarlyReserve
import AnalyticBankBudget
import ReciprocalBankScale
import RankRulerSchedule
import ReciprocalPhaseDepth

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset

noncomputable section

variable {N y z : ℕ}

/-- A bound on the whole signed change, keeping both mixed credits.
    The main late reciprocal price cancels before taking a bound. -/
theorem phase_signed_transport (hl : 4000000000 ≤ Nat.log 2 N)
    (hy : phaseHead N ≤ y) (hz : y ≤ z) (hn : y ≤ N) (hN : N ≤ (y+1)^2) :
    let r := rankRuler N
    let s := phaseHead N
    (∑ p ∈ priceBand r s, signedChange N p (bandValue y z)) +
      headGain s * screenSum N s (mixCredit y z) ≤
        2*(N:ℝ)*(165/1000) + headGain r * screenSum N r (mixCredit y z) := by
  let r := rankRuler N
  let s := phaseHead N
  have hu : 568000 ≤ Nat.log 2 N := le_trans (by norm_num) hl
  obtain ⟨hr,htr,_⟩ := rank_bank_cost hl
  obtain ⟨hs,hts,h2⟩ := phase_head_size hl
  have hp : 0 < r := Nat.zero_lt_of_lt hr
  have hrs : r ≤ s := (Nat.le_self_pow (by norm_num : (100:ℕ) ≠ 0) r).trans
    ((rank_power_fits hu).trans (Nat.le_self_pow (by norm_num : (3:ℕ) ≠ 0) _))
  have hn' := hp.trans_le (hrs.trans (hy.trans hn))
  have ht := hts.trans (Real.log_le_log (by exact_mod_cast (Nat.zero_lt_of_lt hs))
    (show (phaseHead N:ℝ) ≤ y by exact_mod_cast hy))
  have hg := mul_le_mul_of_nonneg_left (square_reciprocal_price (hs.trans hy |>
    le_trans (by norm_num : 2 ≤ 32)) ht hn hN) (Nat.cast_nonneg (α:=ℝ) N)
  have hk := mul_le_mul_of_nonneg_left (phase_ratio_price (i := 3) (c := 3/2000)
    hl (by norm_num) (by norm_num) (by norm_num)) (Nat.cast_nonneg (α:=ℝ) N)
  have hc := screened_channel_floor hr (by linarith only [htr]) (hrs.trans hy) hn'
    (short_start_fits hu)
  have ha := width_ceiling hr (by linarith only [htr]) hn'
    ((mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity : 0 < (r:ℝ))
      (by exact_mod_cast hrs : (r:ℝ) ≤ s)) (by norm_num : (0:ℝ) ≤ 100)).trans h2)
  have hd := screened_width hs (by linarith only [hts]) hn' h2
  have hf := phase_all_columns hl hy
  have h0 := congrArg (headGain r * ·) (screened_supply N r hz)
  have h1 := congrArg (headGain s * ·) (screened_supply N s hz)
  have he := between_head_change hrs N (bandValue y z)
  dsimp only [r,s,phaseHead,shortStart] at hf hc h0 h1 ha hd he ⊢
  linarith only [hf,hc,h0,h1,ha,hd,he,hk,hg,Nat.cast_nonneg (α:=ℝ) N]

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

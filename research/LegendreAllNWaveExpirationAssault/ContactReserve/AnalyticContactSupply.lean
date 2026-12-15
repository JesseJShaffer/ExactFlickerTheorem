import AnalyticContactLog
import ContactScale
import ContactCredit
import LagScale
import AnalyticPhaseReserve
import AnalyticPhaseBill
import AnalyticPhaseRays
import AnalyticSignedHead
import AnalyticLongColumn
import AnalyticBandReserve
import AnalyticFirstStrike
import ReciprocalPhaseDepth
import CrossingRulerThreshold

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset
variable {N : ℕ}

/-- The price of the high labels includes every hit. Restore all the
    repeated charges, at the very same cut, before passing to a count. -/
theorem contact_supply_gain (hl : 4000000000 ≤ Nat.log 2 N) :
    let b := phaseHead N
    let y := contactTop N
    477/10000 * (N:ℝ) + headGain b * (contactCredit N b y:ℝ) ≤
      headGain b * ((contactWindow N).card:ℝ) := by
  intro b y
  have hb : b ≤ y := (contact_order hl).1
  obtain ⟨hs,hh,hr⟩ := phase_head_size hl
  have hn := (Nat.zero_lt_of_lt hs).trans_le (hb.trans (contact_top_le hl))
  have hs' := screened_width hs (by linarith only [hh]) hn hr
  have hc := phase_all_columns hl hb
  have hh' := mul_le_mul_of_nonneg_left (contact_top_mass hl) (Nat.cast_nonneg (α:=ℝ) N)
  have h := congrArg (Nat.cast (R:=ℝ)) (contact_credit_exact N b y)
  rw [Nat.cast_add,Nat.cast_sum,Nat.cast_add] at h
  change ((contactWindow N).card:ℝ) +
    (∑ p ∈ priceBand y N, (screenedChannel N b p:ℝ)) =
    (cleanClip b (N*N) (N*N+2*N):ℝ) + (contactCredit N b y:ℝ) at h
  have hi := congrArg (headGain b * ·) h
  change headGain b * (∑ p ∈ priceBand y N, (screenedChannel N b p:ℝ)) ≤ _ at hc
  dsimp only [b,y] at hi hc ⊢
  linarith only [hi,hc,hh',hs',Nat.cast_nonneg (α:=ℝ) N]

theorem contact_supply (hl : 4000000000 ≤ Nat.log 2 N) :
    29*N + lagScale N * contactCredit N (phaseHead N) (contactTop N) ≤
      lagScale N * (contactWindow N).card := by
  have hg := gain_pos (phaseHead N)
  have hs := contact_supply_gain hl
  dsimp only at hs
  have hi := mul_le_mul_of_nonneg_right (phase_cube_gain hl) (Nat.cast_nonneg (α:=ℝ) N)
  have he := mul_le_mul_of_nonneg_right (contact_log_scale hl).1 (Nat.cast_nonneg (α:=ℝ) N)
  have ht := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℝ) (lagScale N))
  change headGain (phaseHead N) * (N:ℝ) ≤ 51/8 * Real.log (phaseFactor N) * N at hi
  suffices h : 29*(N:ℝ) + lagScale N * (contactCredit N (phaseHead N) (contactTop N):ℝ) ≤
      (lagScale N:ℝ) * (contactWindow N).card by exact_mod_cast h
  apply le_of_mul_le_mul_left _ hg
  linarith only [hi,he,ht,mul_nonneg hg.le (Nat.cast_nonneg (α:=ℝ) N)]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

import OwnerPairClip
import OwnerPriorGram
import AnalyticOwnerClip
import AnalyticChannelFloor
import AnalyticFirstStrike
import AnalyticPhaseReserve
import AnalyticSignedHead
import AnalyticContactSupply
import LagScale
import ContactScale
import ContactQuota
import ReciprocalPhaseDepth
import Goldbach.Research.JhObstruction.JhMarkRelay

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset FirstWave

variable {N L : ℕ}

theorem owner_radius_fraction {G D T E n l : ℝ}
    (hg : 0 < G) (hn : 0 < n) (he : 0 ≤ E)
    (hw : G * D ≤ 2*n*(1001/1000)) (ht : 477/10000 * n ≤ G * T)
    (hc : G * E ≤ 13*l) :
    477^2 * n * (D*E) ≤ 2602600000 * l * T^2 := by
  have hh := mul_le_mul hw hc (mul_nonneg hg.le he) (by positivity)
  have hs := pow_le_pow_left₀ (by positivity) ht 2
  have hl : 0 ≤ l := by linarith only [hc,mul_nonneg hg.le he]
  apply le_of_mul_le_mul_left _ (show 0 < n*G^2 by positivity)
  linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg n),
    mul_le_mul_of_nonneg_left hs (mul_nonneg hn.le hl)]

/-- All ordered pairs at separation below L, including all self-pairs.
    The same clipped cofactor theorem applies at each translated origin. -/
theorem owner_radius_cost (hl : 4000000000 ≤ Nat.log 2 N)
    (hL : phaseHead N^100 * contactTop N ≤ L) (hN : L ≤ N) :
    477^2 * (N:ℚ) * ownerBill N L closeOwnerPairs ≤
      2602600000 * L * ((contactWindow N).card:ℚ)^2 := by
  let b := phaseHead N
  let D := priorMass (ownerBoard N) (ownerLabels N)
  have hb := (contact_order hl).1.trans (contact_top_le hl)
  obtain ⟨hs,ht,hc⟩ := phase_head_size hl
  have hn := (Nat.zero_lt_of_lt hs).trans_le hb
  have hd : D ≤ cleanClip b (N*N) (N*N+2*N) := prior_mass_cap ..
  have hw := (mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr hd) (gain_pos b).le).trans
    (width_ceiling hs (by linarith only [ht]) hn hc)
  have h0 : 477/10000*(N:ℝ) ≤ headGain b * ((contactWindow N).card:ℝ) :=
    (le_add_of_nonneg_right (mul_nonneg (gain_pos _).le (Nat.cast_nonneg _))).trans
      (contact_supply_gain hl)
  have he := owner_near_energy hl hL hN
  apply (Rat.cast_le (K:=ℝ)).mp
  rw [ownerBill]
  push_cast
  refine owner_radius_fraction (gain_pos b) (Nat.cast_pos.mpr hn)
    ?_ hw h0 he
  exact Rat.cast_nonneg.mpr (sum_nonneg fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

theorem owner_self_and_near (hl : 4000000000 ≤ Nat.log 2 N) :
    10000 * ownerBill N (N/16777216) closeOwnerPairs <
      7 * ((contactWindow N).card:ℚ)^2 := by
  have ht := owner_radius_cost hl (owner_radius_room hl).2 (Nat.div_le_self ..)
  have hv : 16777216 * ((N/16777216:ℕ):ℚ) ≤ N := by
    exact_mod_cast Nat.mul_div_le N 16777216
  have hh := contact_supply hl
  have hn := (Nat.zero_lt_of_lt (phase_head_size hl).1).trans_le
    ((contact_order hl).1.trans (contact_top_le hl))
  have hs : 0 < (contactWindow N).card := Nat.pos_of_mul_pos_left
    ((lt_of_lt_of_le (by positivity : 0 < 29*N) ((Nat.le_add_right _ _).trans hh)) :
      0 < lagScale N * (contactWindow N).card)
  have hp : 0 < (N:ℚ) := by exact_mod_cast hn
  have hx := sq_pos_of_pos (Nat.cast_pos.mpr hs : (0:ℚ) < (contactWindow N).card)
  apply lt_of_mul_lt_mul_left _ hp.le
  linarith only [ht,mul_le_mul_of_nonneg_right hv hx.le,mul_pos hp hx]

theorem missed_shell_distant_owners (hl : 4000000000 ≤ Nat.log 2 N)
    (hm : ¬ ShellPrime N) :
    9993 * ((contactWindow N).card:ℚ)^2 <
      10000 * ownerBill N (N/16777216) distantOwnerPairs := by
  have hz := Nat.eq_zero_of_le_zero (le_of_not_gt (mt contact_window_alive hm))
  have ht := owner_pair_budget (contact_top_le hl) (N/16777216)
  simp only [hz,Nat.cast_zero,sub_zero] at ht
  linarith only [ht,owner_self_and_near hl]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

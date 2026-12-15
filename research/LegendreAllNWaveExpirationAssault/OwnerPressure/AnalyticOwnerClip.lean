import OwnerPairClip
import ContactPriorPrice
import ContactScale
import CrossingRulerThreshold
import ReciprocalPhaseDepth
import AnalyticPhaseReserve
import AnalyticFirstStrikeBound
import AnalyticFirstStrike
import AnalyticSignedHead
import AnalyticStrikeThreshold
import AnalyticBandReserve
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar

variable {N p L b : ℕ}

theorem owner_radius_room (hl : 4000000000 ≤ Nat.log 2 N) :
    contactTop N ≤ N.sqrt ∧ phaseHead N^100 * contactTop N ≤ N/16777216 := by
  obtain ⟨hf,hB,e,he,hfN⟩ := phase_factor_room (N:=N) (by linarith only [hl])
  have hf' := Nat.zero_lt_of_lt hf
  have hd : 16777216 ≤ phaseFactor N := by
    linarith only [hB,Nat.one_le_pow 2 (Nat.log 2 N+2) (by linarith : 0 < Nat.log 2 N+2)]
  constructor
  · rw [Nat.le_sqrt,contactTop,←pow_add]
    generalize hh : (1260:ℕ)+1260 = m
    exact (Nat.pow_le_pow_right hf' (show m ≤ e by linarith only [he,hh])).trans hfN
  rw [Nat.le_div_iff_mul_le (by norm_num),phaseHead,contactTop,←pow_mul,←pow_add]
  refine (Nat.mul_le_mul_left _ hd).trans ?_
  rw [←pow_succ]
  generalize hh : ((3:ℕ)*100+1260)+1 = m
  exact (Nat.pow_le_pow_right hf' (show m ≤ e by linarith only [he,hh])).trans hfN

theorem owner_label_mass (hl : 4000000000 ≤ Nat.log 2 N) :
    (∑ p ∈ ownerLabels N, 1/(p:ℝ)) ≤ 63/10 := by
  have h := (owner_radius_room hl).1
  have hs : ownerLabels N ⊆ priceBand (phaseHead N) N.sqrt := by
    intro p hp
    obtain ⟨hi,hp⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp hi).1,(mem_Ioc.mp hi).2.trans h⟩,hp⟩
  exact (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans
    (phase_half_mass hl ((contact_order hl).1.trans h))

theorem owner_clip_channel (hp : p.Prime) (hb' : 32 ≤ b)
    (hb0 : 30 ≤ Real.log b) (hL : b^100*p ≤ L) (x : ℕ) :
    headGain b * (cleanClip b (x/p) ((x+2*L)/p):ℝ) ≤
      2*(L:ℝ)*(1/p)*(1001/1000) := by
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hb1 : 0 < b := by linarith
  have hl : 0 < L := lt_of_lt_of_le (Nat.mul_pos (Nat.pow_pos hb1) hp.pos) hL
  have he : (b:ℝ)^100 ≤ 2*L/(p:ℝ) := by
    rw [le_div_iff₀ hp0]
    exact_mod_cast (hL.trans (by linarith : L ≤ 2*L))
  have hv := Real.log_le_log (by positivity) he
  rw [Real.log_pow] at hv
  have hi := inherited_width hp.pos (L:=x) (U:=x+2*L) (w:=2*(L:ℝ))
    (by push_cast; ring_nf; norm_num)
  have ht := first_strike_uniform hb' hb0 (Nat.div_le_div_right (Nat.le_add_right x (2*L)))
    hi (by positivity) (by norm_num at hv; exact hv)
  have hu := (abs_le.mp ht).2
  rw [mul_one_div]
  linarith only [hu]

theorem owner_close_price (hl : 4000000000 ≤ Nat.log 2 N) (hp : p ∈ ownerLabels N)
    (hL : phaseHead N^100 * contactTop N ≤ L) (hN : L ≤ N) :
    let g := (priorOwner (ownerBoard N) p).card
    headGain (phaseHead N) *
      ((closeOwnerPairs (priorOwner (contactWindow N) p) L:ℝ) / g)
        ≤ 2*(L:ℝ)*(1/p)*(1001/1000) := by
  intro g
  obtain ⟨hi,hp⟩ := mem_filter.mp hp
  obtain ⟨hb,ht⟩ := mem_Ioc.mp hi
  obtain ⟨hs,hw,_⟩ := phase_head_size hl
  let Y := priorOwner (contactWindow N) p
  let V := 2*(L:ℝ)*(1/p)*(1001/1000)
  have hh : ∀ x ∈ Y, headGain (phaseHead N) * ((Y.filter (closePeer L x)).card:ℝ) ≤ V := by
    intro x hx
    have h := (mem_filter.mp (mem_filter.mp hx).1).1
    have hxL : L ≤ x := hN.trans ((Nat.le_self_pow (by norm_num : (2:ℕ) ≠ 0) N).trans
      (by rw [sq]; exact (mem_Ioc.mp h).1.le))
    have he := owner_clip_subset (A:=contactWindow N) (p:=p) (b:=phaseHead N)
      (fun _ hv => (mem_filter.mp hv).2.1) hxL
    have hc := card_le_card he
    rw [clean_column_card hp hb] at hc
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc) (gain_pos _).le).trans
      (owner_clip_channel hp hs (by linarith only [hw]) ((Nat.mul_le_mul_left _ ht).trans hL) _)
  change headGain (phaseHead N) * ((closeOwnerPairs Y L:ℝ) / g) ≤ V
  by_cases hg : g = 0
  · rw [hg,Nat.cast_zero,div_zero,mul_zero]
    unfold V
    positivity
  rw [←mul_div_assoc,div_le_iff₀ (by positivity : 0 < (g:ℝ))]
  have hu := sum_le_sum hh
  rw [←mul_sum,sum_const,nsmul_eq_mul,mul_comm (Y.card:ℝ)] at hu
  rw [closeOwnerPairs,Nat.cast_sum]
  have hc : Y.card ≤ g := card_le_card (filter_subset_filter _ (owner_window_sub N))
  exact hu.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc) (by unfold V; positivity))

theorem owner_near_energy (hl : 4000000000 ≤ Nat.log 2 N)
    (hL : phaseHead N^100 * contactTop N ≤ L) (hN : L ≤ N) :
    headGain (phaseHead N) * (ownerPairPrice (ownerBoard N) (contactWindow N)
      (ownerLabels N) L closeOwnerPairs:ℝ) ≤ 13*L := by
  have hh := sum_le_sum fun _ hp => owner_close_price hl hp hL hN
  rw [←mul_sum,←sum_mul,←mul_sum] at hh
  simp only [ownerPairPrice,Rat.cast_sum,Rat.cast_div,Rat.cast_natCast]
  have hm := mul_le_mul_of_nonneg_left (owner_label_mass hl) (Nat.cast_nonneg (α:=ℝ) L)
  exact hh.trans (by linarith only [hm,Nat.cast_nonneg (α:=ℝ) L])

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

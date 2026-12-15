import AnalyticFirstStrikeBound
import AnalyticFirstStrike
import AnalyticSignedHead
import AnalyticBandReserve
import LegendreClosure.KorialFTDMFilterBank

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset CubicRSCTrapezoidGrammar LegendreClosure.KorialFTDMFilterBank

noncomputable section

variable {N r p y z : ℕ}

def screenedChannel (N r p : ℕ) :=
  channelHitCount ((shellSet N).filter (isZRough r)) p

theorem screened_supply (N r : ℕ) (hz : y ≤ z) :
    screenSum N r (bandValue y z) + ∑ p ∈ priceBand y N, (screenedChannel N r p:ℝ) =
      (cleanClip r (N*N) (N*N+2*N):ℝ) + screenSum N r (mixCredit y z) := by
  let S := (shellSet N).filter (isZRough r)
  have hc : ∑ p ∈ priceBand y N, (screenedChannel N r p:ℝ) =
      ∑ x ∈ S, (((priceBand y N).filter (· ∣ x)).card:ℝ) := by
    simp only [S,screenedChannel,channelHitCount,card_filter,Nat.cast_sum,
      Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    rw [sum_comm]
  have he : (cleanClip r (N*N) (N*N+2*N):ℝ) = ∑ _ ∈ S, (1:ℝ) := by
    rw [sum_const,nsmul_eq_mul,mul_one]; rfl
  rw [hc,he]
  change (∑ x ∈ S, bandValue y z x) + _ = _ + ∑ x ∈ S, mixCredit y z x
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  rw [←band_source_sum (mem_filter.mp hx).1 hz,Nat.cast_add]
  unfold bandValue mixCredit
  ring

theorem screened_width (hr : 32 ≤ r) (hw : 30 ≤ Real.log r) (hn : 0 < N)
    (hl : 100*Real.log r ≤ Real.log N) :
    2*(N:ℝ)*(999/1000) ≤ headGain r * (cleanClip r (N*N) (N*N+2*N):ℝ) := by
  have hx := Real.log_le_log (show 0 < (N:ℝ) by positivity)
    (show (N:ℝ) ≤ 2*N by linarith)
  have hi := first_strike_uniform hr hw (Nat.le_add_right (N*N) (2*N))
    (w := 2*N) (by push_cast; ring_nf; norm_num) (by positivity) (hl.trans hx)
  linarith only [(abs_le.mp hi).1]

theorem channel_transpose (hp : p.Prime) (h : r < p) (N : ℕ) :
    screenedChannel N r p = cleanClip r (N*N/p) ((N*N+2*N)/p) := by
  rw [←clean_column_card hp h]
  unfold screenedChannel channelHitCount shellSet
  congr 1
  ext
  simp only [mem_filter]
  tauto

theorem long_channel (hp : p.Prime) (hrp : r < p) (hr : 32 ≤ r)
    (hw : 30 ≤ Real.log r) (hn : 0 < N) (hl : r^100*p ≤ N) :
    headGain r * (screenedChannel N r p:ℝ) ≤ 2*N*(1/(p:ℝ))*(1001/1000) := by
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have he : (r:ℝ)^100 ≤ 2*N/(p:ℝ) := by
    rw [le_div_iff₀ hp0]
    exact_mod_cast (hl.trans (by linarith : N ≤ 2*N))
  have ha := Real.log_le_log (by have : 0 < r := (by linarith); positivity) he
  rw [Real.log_pow] at ha
  norm_num at ha
  have hi := inherited_width hp.pos (L := N*N) (U := N*N+2*N) (w := 2*(N:ℝ))
    (by push_cast; ring_nf; norm_num)
  have hh := first_strike_uniform hr hw (Nat.div_le_div_right (Nat.le_add_right (N*N) (2*N)))
    hi (by positivity) ha
  rw [channel_transpose hp hrp]
  have hx := (abs_le.mp hh).2
  simp only [div_eq_mul_inv] at hx ⊢
  linarith only [hx]

theorem short_channel (hp : p.Prime) (N r : ℕ) :
    (screenedChannel N r p:ℝ) ≤ 2*N*(1/(p:ℝ))+1 := by
  refine le_trans ?_ (shell_channel_cap N hp.pos)
  unfold screenedChannel channelHitCount
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hx).1).1,(mem_filter.mp hx).2⟩

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

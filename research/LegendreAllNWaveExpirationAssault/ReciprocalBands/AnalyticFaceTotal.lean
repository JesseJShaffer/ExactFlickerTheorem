import AnalyticFacePrice
import AnalyticBankBudget
import AnalyticFirstStrikeBound
import AnalyticFirstStrike
import AnalyticSignedHead
import AnalyticBandReserve
import ReciprocalFaceTranspose
import ReciprocalComplementCapacity
import RankRulerSchedule

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

noncomputable section

variable {N r d k : ℕ}

theorem short_face_width (hr : 32 ≤ r) (hw : 30 ≤ Real.log r)
    (hn : 0 < N) (hd : 0 < d) (hl : r^100*d ≤ N) :
    headGain r * (cleanClip r (N*N/d) ((N*N+2*N)/d):ℝ) ≤
    2*N*(1/(d:ℝ))*(1001/1000) := by
  have he : (r:ℝ)^100 ≤ 2*N/(d:ℝ) := by
    rw [le_div_iff₀ (by positivity : 0 < (d:ℝ))]
    exact_mod_cast (hl.trans (by linarith : N ≤ 2*N))
  have ha := Real.log_le_log (by have : 0 < r := (by linarith); positivity) he
  rw [Real.log_pow] at ha
  norm_num at ha
  have hi := inherited_width hd (L := N*N) (U := N*N+2*N) (w := 2*(N:ℝ))
    (by push_cast; ring_nf; norm_num)
  have hh := first_strike_uniform hr hw (Nat.div_le_div_right (Nat.le_add_right (N*N) (2*N)))
    hi (by positivity) ha
  have hx := (abs_le.mp hh).2
  simp only [div_eq_mul_inv] at hx ⊢
  linarith only [hx]

theorem many_sources_total (hl : 4000000000 ≤ Nat.log 2 N)
    (hw : (rankRuler N)^100*(2*(rankRuler N)^100*(rankRuler N)^100)^(k+1) ≤ N) :
    let r := rankRuler N
    headGain r * (manySourceRows N r (k+2)).card * 2^k ≤ 2*(N:ℝ)*1147360*(1001/1000) := by
  let r := rankRuler N
  let S := shortFaces (priceBand r N) (r^100) N
  obtain ⟨hr,ht,_⟩ := rank_bank_cost hl
  have hn := (rank_ruler_under (le_trans (by norm_num) hl)).2
  have hn' : 2 ≤ N := by linarith
  have hs : (manySourceRows N r (k+2)).card * (2:ℝ)^k ≤
      ∑ T ∈ S, (cleanClip r (N*N/(∏ p ∈ T, p)) ((N*N+2*N)/(∏ p ∈ T, p)):ℝ) := by
    unfold cleanClip S priceBand r
    exact_mod_cast face_count_swap hn' hw (rankRuler N)
  dsimp only
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left hs (gain_pos r).le).trans ?_
  rw [mul_sum]
  have hh : ∀ T ∈ S, 0 < ∏ p ∈ T, p :=
    fun T h => prod_pos fun p hp => (mem_filter.mp (mem_powerset.mp (mem_filter.mp h).1 hp)).2.pos
  have hc := sum_le_sum (s := S) (fun T h =>
    short_face_width hr (by linarith only [ht]) (Nat.zero_lt_of_lt hn') (hh T h) (mem_filter.mp h).2)
  refine hc.trans ?_
  rw [←sum_mul,←mul_sum]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (rank_faces_price hl)
    (by positivity)) (by norm_num)

theorem face_room (hl : 568000 ≤ Nat.log 2 N) (hk : 100+201*(k+1) ≤ 568000) :
    (rankRuler N)^100*(2*(rankRuler N)^100*(rankRuler N)^100)^(k+1) ≤ N := by
  let r := rankRuler N
  obtain ⟨hr,hn⟩ := rank_ruler_under hl
  have hh : 2*r^100*r^100 ≤ r^201 := by
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hr)).trans_eq ?_
    rw [←pow_succ',←pow_add]
  refine le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh _)) ?_
  rw [←pow_mul,←pow_add]
  unfold rankRuler
  rw [←pow_mul]
  have he := (Nat.mul_le_mul_right (bankExponent N) hk).trans (bank_scale hl).1
  rw [mul_comm (bankExponent N)]
  exact (Nat.pow_le_pow_right (by norm_num : 0<2) he).trans
    (Nat.pow_log_le_self 2 (by linarith : N ≠ 0))

theorem thirty_sources_paid (hl : 4000000000 ≤ Nat.log 2 N) :
    let r := rankRuler N
    headGain r * (manySourceRows N r 30).card ≤ 2*(N:ℝ)*(43/10000) := by
  have h := many_sources_total (k := 28) hl
    (face_room (le_trans (by norm_num) hl) (by norm_num))
  dsimp only at h ⊢
  norm_num only [Nat.reduceAdd] at h
  linarith only [h,Nat.cast_nonneg (α := ℝ) N]

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

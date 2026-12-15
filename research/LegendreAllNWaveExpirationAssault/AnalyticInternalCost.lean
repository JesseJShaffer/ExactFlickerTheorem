import AnalyticLogSlot
import AnalyticInternalScale
import AnalyticPivotRates
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


theorem internal_source_error {F N e d H L : ℕ} (hf : 2 ≤ F)
    (he : 2840 ≤ e) (hs : F^e ≤ N)
    (hd : 1 ≤ d) (hd' : d ≤ F) (hh : H+L ≤ 2*N) :
    let S := (Ioc (N/F^3) N).filter Nat.Prime
    (F:ℝ)^2 * |∑ p ∈ S, slotCharge (N*N) H L d p*Real.log p| ≤
      76*((Nat.log 2 N:ℝ)+2)*N*sourceRate N := by
  intro S
  have hn : 2 ≤ N := hf.trans ((Nat.le_self_pow (by linarith : e ≠ 0) F).trans hs)
  have hp : N*N+H+L ≤ 2*N*N := by nlinarith only [hh,Nat.mul_le_mul_right N hn]
  have h1 := inside_arc_limit (x:=N*N+H+L) (y:=N*N+H) hf he hs hd hd'
    (by linarith only [Nat.zero_le H,Nat.zero_le L]) hp (Nat.le_add_right ..)
    ((Nat.le_add_right ..).trans hp)
  have h2 := inside_arc_limit (x:=N*N+L) (y:=N*N) hf he hs hd hd' (Nat.le_add_right ..)
    (by linarith only [hp,Nat.zero_le H]) le_rfl
    ((Nat.le_mul_of_pos_left _ (by norm_num : 0 < 2)).trans_eq (mul_assoc 2 N N).symm)
  have hz : ∀ p ∈ S, 0 < p := fun p hp' => (mem_filter.mp hp').2.pos
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ)<2)
  rw [mul_left_comm,show ∀ t : ℝ, 2*|t| = |2*t| from fun t => by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)],
    source_arc_charge S hz _ _ _ d hd,abs_mul,abs_of_nonneg (sq_nonneg _),←mul_assoc]
  have hd0 : (d:ℝ)^2 ≤ (F:ℝ)^2 := by exact_mod_cast Nat.pow_le_pow_left hd' 2
  have hb : (F:ℝ)^2*(d:ℝ)^2 ≤ (F:ℝ)^4 :=
    (mul_le_mul_of_nonneg_left hd0 (sq_nonneg _)).trans_eq (by ring)
  refine (mul_le_mul hb (abs_sub ..) (abs_nonneg _) (by positivity)).trans ?_
  rw [mul_add]
  exact (add_le_add h1 h2).trans_eq (by rw [two_mul])

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

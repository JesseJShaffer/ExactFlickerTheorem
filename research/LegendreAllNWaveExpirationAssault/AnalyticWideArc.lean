import AnalyticWideRoom
import AnalyticInternalScale
import AnalyticPrimeArc
import AnalyticArcSpectrum
import AnalyticPivotRates
import AnalyticLogSlot
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

theorem wide_arc_limit {F N e D d x y : ℕ} (hf : 2 ≤ F) (hD : D ≤ F) (hD0 : 1 ≤ D)
    (he : 2840 ≤ e) (hs : F^e ≤ N)
    (hd : 1 ≤ d) (hd' : d ≤ F)
    (hx : N*N ≤ x) (hx' : x ≤ 2*N*N) (hy : N*N ≤ y) (hy' : y ≤ 2*N*N) :
    let S := (Ioc (N/F^3) (N*D)).filter Nat.Prime
    (F:ℝ)^4*|arcRead S sourceRate ((x:ℝ)/d) - arcRead S sourceRate ((y:ℝ)/d)| ≤
      76*((Nat.log 2 N:ℝ)+2)*N*D*sourceRate (N*D) := by
  intro S
  have hn := ((Nat.pow_le_pow_right (show 0 < F by linarith)
    (show 3 ≤ e by linarith)).trans hs)
  obtain ⟨h1,h2⟩ := inside_grid_cap hf hn hd hd' hx hx'
  obtain ⟨h3,h4⟩ := inside_grid_cap hf hn hd hd' hy hy'
  have hh := source_arc_bound (B:=F^4) (m:=F^12) (wide_label_room hD hD0 hf he hs)
    (by rw [←pow_mul]) ((Nat.div_le_self ..).trans (Nat.le_mul_of_pos_right N hD0)) (by rw [←pow_mul])
    (by positivity) (by rw [←pow_add]) h1 h2 h3 h4
  rw [←Nat.cast_pow]
  apply hh.trans
  apply mul_le_mul_of_nonneg_right _ (source_rate_nonneg _)
  have hl := Nat.log_mono_right (b:=2) (Nat.div_le_self N (F^3))
  have hh' := Nat.mul_le_mul (Nat.add_le_add_right hl 2) (Nat.mul_div_le N (F^3))
  exact_mod_cast (show 18*(4*F^3*D)*(Nat.log 2 (N/F^3)+2)*(N/F^3)+4*(N*D) ≤
    76*(Nat.log 2 N+2)*N*D by linarith only [Nat.mul_le_mul_right D hh',Nat.zero_le (Nat.log 2 N*N*D),Nat.zero_le (N*D)])

theorem wide_source_error {F N e D d H L : ℕ} (hf : 2 ≤ F) (hD : D ≤ F) (hD0 : 1 ≤ D)
    (he : 2840 ≤ e) (hs : F^e ≤ N)
    (hd : 1 ≤ d) (hd' : d ≤ F) (hh : H+L ≤ 2*N) :
    let S := (Ioc (N/F^3) (N*D)).filter Nat.Prime
    (F:ℝ)^2 * |∑ p ∈ S, slotCharge (N*N) H L d p*Real.log p| ≤
      76*((Nat.log 2 N:ℝ)+2)*N*D*sourceRate (N*D) := by
  intro S
  have hn : 2 ≤ N := hf.trans ((Nat.le_self_pow (by linarith : e ≠ 0) F).trans hs)
  have hp : N*N+H+L ≤ 2*N*N := by nlinarith only [hh,Nat.mul_le_mul_right N hn]
  have h1 := wide_arc_limit (x:=N*N+H+L) (y:=N*N+H) hf hD hD0 he hs hd hd'
    (by linarith only [Nat.zero_le H,Nat.zero_le L]) hp (Nat.le_add_right ..)
    ((Nat.le_add_right ..).trans hp)
  have h2 := wide_arc_limit (x:=N*N+L) (y:=N*N) hf hD hD0 he hs hd hd' (Nat.le_add_right ..)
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

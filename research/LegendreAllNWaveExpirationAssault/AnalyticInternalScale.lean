import AnalyticInternalRoom
import AnalyticPrimeArc
import AnalyticArcSpectrum
import AnalyticPivotRates
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


theorem inside_grid_cap {F N d x : ℕ} (hf : 2 ≤ F) (hn : F^3 ≤ N)
    (hd : 1 ≤ d) (hd' : d ≤ F) (hx : N*N ≤ x) (hy : x ≤ 2*N*N) :
    let A := N/F^3
    (A:ℝ)^2 ≤ 30*((x:ℝ)/d) ∧ (↑(F^12:ℕ):ℝ)*((x:ℝ)/d) ≤ (↑(F^16:ℕ):ℝ)^4*A^2 := by
  intro A
  have h : 0 < F := by linarith
  have hm : 0 < F^3 := pow_pos h _
  have ha : 1 ≤ A := (Nat.le_div_iff_mul_le hm).mpr (by simpa using hn)
  have hu : A*F^3 ≤ N := Nat.div_mul_le_self ..
  have hh : N ≤ 2*F^3*A := calc
    _ ≤ (A+1)*F^3 := ((Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self _)).le
    _ ≤ _ := by nlinarith only [Nat.mul_le_mul_right (F^3) ha]
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd
  constructor
  · have ha' : A*d ≤ N := (Nat.mul_le_mul_left A
      (hd'.trans (Nat.le_self_pow (by norm_num : 3 ≠ 0) F))).trans hu
    have h1 : A^2*d ≤ x := by
      rw [sq,mul_assoc]
      exact (Nat.mul_le_mul (Nat.div_le_self N (F^3)) ha').trans hx
    rw [←mul_div_assoc,le_div_iff₀ hd0]
    exact_mod_cast h1.trans (Nat.le_mul_of_pos_left x (by norm_num : 0 < 30))
  rw [←mul_div_assoc,div_le_iff₀ hd0]
  have h1 : (F^12)*x ≤ (F^16)^4*A^2 := calc
    _ ≤ (F^12)*(2*(2*F^3*A)*(2*F^3*A)) :=
      Nat.mul_le_mul_left _ (hy.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hh) hh))
    _ = 8*F^18*A^2 := by ring
    _ ≤ F^3*F^18*A^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (show 8 ≤ F^3 from Nat.pow_le_pow_left hf 3))
    _ ≤ _ := by
      rw [←pow_add,←pow_mul]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right h (by norm_num))
  exact_mod_cast h1.trans (Nat.le_mul_of_pos_right _ hd)

theorem inside_arc_limit {F N e d x y : ℕ} (hf : 2 ≤ F)
    (he : 2840 ≤ e) (hs : F^e ≤ N)
    (hd : 1 ≤ d) (hd' : d ≤ F)
    (hx : N*N ≤ x) (hx' : x ≤ 2*N*N) (hy : N*N ≤ y) (hy' : y ≤ 2*N*N) :
    let S := (Ioc (N/F^3) N).filter Nat.Prime
    (F:ℝ)^4*|arcRead S sourceRate ((x:ℝ)/d) - arcRead S sourceRate ((y:ℝ)/d)| ≤
      76*((Nat.log 2 N:ℝ)+2)*N*sourceRate N := by
  intro S
  have hn := ((Nat.pow_le_pow_right (show 0 < F by linarith)
    (show 3 ≤ e by linarith)).trans hs)
  obtain ⟨h1,h2⟩ := inside_grid_cap hf hn hd hd' hx hx'
  obtain ⟨h3,h4⟩ := inside_grid_cap hf hn hd hd' hy hy'
  have hh := source_arc_bound (B:=F^4) (m:=F^12) (internal_label_room hf he hs)
    (by rw [←pow_mul]) (Nat.div_le_self ..) (by rw [←pow_mul])
    (by positivity) (by rw [←pow_add]) h1 h2 h3 h4
  rw [←Nat.cast_pow]
  apply hh.trans
  apply mul_le_mul_of_nonneg_right _ (source_rate_nonneg _)
  have hl := Nat.log_mono_right (b:=2) (Nat.div_le_self N (F^3))
  have hh' := Nat.mul_le_mul (Nat.add_le_add_right hl 2) (Nat.mul_div_le N (F^3))
  exact_mod_cast (show 18*(4*F^3)*(Nat.log 2 (N/F^3)+2)*(N/F^3)+4*N ≤
    76*(Nat.log 2 N+2)*N by nlinarith only [hh',Nat.zero_le (Nat.log 2 N*N),Nat.zero_le N])

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

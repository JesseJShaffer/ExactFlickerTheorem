import AnalyticDriftSplit
import AnalyticPivotRates
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


theorem tower_internal_cube {N F e : ℕ} (hf : 2 ≤ F)
    (he : 2840 ≤ e) (hs : F^e ≤ N) :
    N*N+2*N < (N/F^3+1)^3 := by
  have h : 0 < F := by linarith
  have hn := hf.trans ((Nat.le_self_pow (by linarith : e ≠ 0) F).trans hs)
  have ha : F*F^9 ≤ N := by
    rw [←pow_succ']
    exact (Nat.pow_le_pow_right h (by linarith only [he])).trans hs
  have hb : (N*N+2*N)*F^9 ≤ N^3 := calc
    _ ≤ (2*N*N)*F^9 := Nat.mul_le_mul_right _ (by nlinarith only [Nat.mul_le_mul_right N hn])
    _ ≤ N^3 := by nlinarith only [Nat.mul_le_mul_right (N*N) ((Nat.mul_le_mul_right _ hf).trans ha)]
  have ht : N < (N/F^3+1)*F^3 :=
    (Nat.div_lt_iff_lt_mul (by positivity : 0<F^3)).mp (Nat.lt_succ_self _)
  have hh := Nat.pow_lt_pow_left ht (by norm_num : 3 ≠ 0)
  rw [mul_pow,←pow_mul] at hh
  exact lt_of_not_ge fun hu => (hb.trans_lt hh).not_ge (Nat.mul_le_mul_right _ hu)

theorem tower_drift_bound {F N e d H L k : ℕ} (hf : 2 ≤ F)
    (he : 2840 ≤ e) (hs : F^e ≤ N)
    (hd : 1 ≤ d) (hd' : d ≤ F) (hh : H+L ≤ 2*N)
    (hk : k ≤ 2*(Nat.log 2 N+2)) :
    (F:ℝ)^2*|towerDrift N H L d k| ≤ 160*((Nat.log 2 N:ℝ)+2)*N*sourceRate N := by
  let b := N/F^3
  have hn := hf.trans ((Nat.le_self_pow (by linarith : e ≠ 0) F).trans hs)
  have hx := tower_drift_parts (k:=k) hd (Nat.div_le_self ..) (tower_internal_cube hf he hs) hh
  have hq : F^2*b*d ≤ N := calc
    _ ≤ F^2*b*F := Nat.mul_le_mul_left _ hd'
    _ = b*F^3 := by ring
    _ ≤ N := Nat.div_mul_le_self ..
  have h1 : F^2*(k*(2*b*d*L)) ≤ 8*(Nat.log 2 N+2)*N*N := calc
    _ = 2*k*(F^2*b*d)*L := by ring
    _ ≤ 2*(2*(Nat.log 2 N+2))*N*(2*N) := by
      have hl : L ≤ 2*N := (Nat.le_add_left ..).trans hh
      gcongr
    _ = _ := by ring
  have hh' : (F:ℝ)^2*(k*(2*b*(d:ℝ)*L*Real.log N)) ≤ 8*((Nat.log 2 N:ℝ)+2)*N*sourceRate N := by
    have hz : (F:ℝ)^2*(k*(2*(b:ℝ)*d*L)) ≤ 8*((Nat.log 2 N:ℝ)+2)*N*N := by exact_mod_cast h1
    have hl : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by linarith)
    unfold sourceRate
    linarith only [mul_le_mul_of_nonneg_right hz (Real.log_nonneg hl)]
  apply (mul_le_mul_of_nonneg_left hx (sq_nonneg _)).trans
  rw [mul_add]
  exact (add_le_add hh' (tilted_rim_bound hf he hs hd hd' hh)).trans_eq (by ring)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

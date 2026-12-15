import LayerGridCharges
import LayeredBank
import UnitColumnPacking
import PackedUnitBudget
import AnalyticCenteredRead
import PrimePulseGenerator.FactorialPrimorialGeneratorSource
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

open PrimePulseGenerator.FactorialPrimorialGeneratorSource

theorem packed_bank_visits {N b : ℕ} (hn : 2^b ≤ N) :
    (b+2)*unitVisits N (primorialUpTo (2^b)) ≤ 12*N*(Nat.log 2 N+1) := by
  have hb (p : ℕ) (hp : p.Prime) := (prime_dvd_primorialUpTo_iff (N:=2^b) hp).mpr
  have hh := packing_control (N:=N) hb
  have hu := Nat.mul_le_mul_right (unitVisits N (primorialUpTo (2^b))) (early_lower b)
  have hk := Nat.le_log_of_pow_le (by norm_num : 1<2) hn
  have ht : 2^b*N < 2^(b+Nat.log 2 N+1) := by
    rw [add_assoc,pow_add]
    exact Nat.mul_lt_mul_of_pos_left (Nat.lt_pow_succ_log_self (by norm_num : 1<2) N)
      (by positivity)
  have hv : 0 < N := lt_of_lt_of_le (by positivity) hn
  have he : Nat.log 2 (2^b*N) ≤ 2*Nat.log 2 N := by
    linarith only [hk,Nat.log_lt_of_lt_pow (by positivity : 2^b*N ≠ 0) ht]
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2^b)
  linarith only [hh,hu,Nat.mul_le_mul_right (3*N*2^b) he]

theorem packed_grid_cost {N b d : ℕ} (hn : 2^b ≤ N) (hd : 1 ≤ d)
    (hc : d.Coprime (primorialUpTo (2^b))) :
    (b+2:ℝ)*(d*gridFunctional N (waveGate (2^b) d)) ≤
      36*(N:ℝ)^2*(Nat.log 2 N+1) := by
  have hp : (d:ℝ)*gridFunctional N (waveGate (2^b) d) ≤
      3*(N:ℝ)*unitVisits N (primorialUpTo (2^b)) := by
    simp only [gridFunctional,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
    exact_mod_cast gate_unit_cost hd hc
  have h : (b+2:ℝ)*unitVisits N (primorialUpTo (2^b)) ≤
      12*(N:ℝ)*(Nat.log 2 N+1) := by exact_mod_cast packed_bank_visits hn
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) N),
    mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (b:ℝ)+2)]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

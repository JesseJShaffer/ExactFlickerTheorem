import QuotientFactorialTower
import SignedCrest
import PairedAreaTransport
import ExactCarryArea
import PrimePulseGenerator.FactorialPrimorialGeneratorSource
import Mathlib.Analysis.SpecialFunctions.Log.Basic
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


open PrimePulseGenerator.FactorialPrimorialGeneratorSource LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence

noncomputable def shiftLog (a L d : ℕ) :=
  ∑ s ∈ range L, Real.log (((a+s)/d).factorial:ℝ)

theorem shift_log_read {U a L k : ℕ} (ha : a+L ≤ U)
    (hk : Nat.log 2 U ≤ k) (d : ℕ) :
    shiftLog a L d = ∑ p ∈ derivedGeneratorFinset U,
      (∑ i ∈ Ico 1 (k+1), (quotientWindow a L (d*p^i):ℝ))*Real.log p := by
  have hh (s : ℕ) (hs : s ∈ range L) :
      Real.log (((a+s)/d).factorial:ℝ) =
        ∑ p ∈ derivedGeneratorFinset U, (liftedHeight (a+s) d k p:ℝ)*Real.log p := by
    have hx := (Nat.add_le_add_left (mem_range.mp hs).le a).trans ha
    rw [factorial_tower_read hx hk,depthProduct,Nat.cast_prod,Real.log_prod]
    · simp only [Nat.cast_pow,Real.log_pow]
    exact fun p hp => by
      have h := (mem_derivedGeneratorFinset_iff_prime.mp hp).2.pos
      positivity
  rw [shiftLog,sum_congr rfl hh,sum_comm]
  refine sum_congr rfl fun p _ => ?_
  simp only [liftedHeight,quotientWindow,windowSum,Nat.cast_sum,←sum_mul]
  rw [sum_comm]

noncomputable def projectedLog (N H L d : ℕ) :=
  shiftLog (N*N+H) L d - shiftLog (N*N) L d

noncomputable def priceTower (X H L d k p : ℕ) :=
  (∑ i ∈ Ico 1 (k+1), (phaseArea X H L (d*p^i):ℝ))*Real.log p

theorem projected_log_read {N H L d k : ℕ} (hd : 0 < d) (hl : H+L ≤ 2*N)
    (hk : Nat.log 2 (N*N+2*N) ≤ k) :
    projectedLog N H L d = ∑ p ∈ derivedGeneratorFinset (N*N+2*N),
      priceTower (N*N) H L d k p := by
  have hh : N*N+H+L ≤ N*N+2*N := by linarith only [hl]
  have hx : N*N+L ≤ N*N+2*N := by linarith only [hl,Nat.zero_le H]
  rw [projectedLog,shift_log_read hh hk,shift_log_read hx hk,←sum_sub_distrib]
  refine sum_congr rfl fun p hp => ?_
  rw [priceTower,←sub_mul,←sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  have hp' := (mem_derivedGeneratorFinset_iff_prime.mp hp).2.pos
  exact sub_eq_iff_eq_add.mpr (by exact_mod_cast (area_by_windows
    (Nat.mul_pos hd (pow_pos hp' i)) (N*N) L H).symm)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

import AnalyticBandReserve
import AnalyticLogSlot
import CofactorPulseArea
import ChargedColumns
import LayeredBank
import ReciprocalPrimeClips
import ReciprocalCoreEdges
import LegendreClosure.KorialFTDMFilterBank
import Goldbach.Research.PairedContinuation.ZeroOracleShadowWeaveAndKorialCalculusBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset CubicRSCTrapezoidGrammar LegendreClosure.KorialFTDMFilterBank
open Goldbach.Research.PairedContinuation.ZeroOracleShadowWeaveAndKorialCalculusBridge

noncomputable section

variable {N A L d : ℕ}

def internalPrice (N A : ℕ) := ∑ p ∈ priceBand A N, Real.log p / p

/-- Keep the prime active and read every shifted quotient interval
    before applying the short cofactor mask. -/
def internalRead (N A L : ℕ) : (ℕ → ℤ) →+ ℝ where
  toFun f := ∑ p ∈ priceBand A N,
    (↑(∑ s ∈ range L, ∑ j ∈ markedColumn (N*N+s) (2*N-L) p, f j):ℝ)*Real.log p
  map_zero' := by simp
  map_add' f g := by simp only [Pi.add_apply,sum_add_distrib,Int.cast_add,add_mul]

theorem internal_monotone (N A L : ℕ) {f g : ℕ → ℤ} (h : ∀ i, 1 ≤ i → f i ≤ g i) :
    internalRead N A L f ≤ internalRead N A L g := by
  simp only [internalRead,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
  refine sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (Int.cast_le.mpr ?_)
    (Real.log_natCast_nonneg _)
  exact sum_le_sum fun s _ => sum_le_sum fun j hj =>
    h j ((Nat.zero_le _).trans_lt (mem_Ioc.mp hj).1)

theorem internal_dominates (N A L : ℕ) (f g : ℕ → ℤ)
    (h : ∀ j, 1 ≤ j → |f j| ≤ g j) : |internalRead N A L f| ≤ internalRead N A L g := by
  have hh := internal_monotone N A L (f := -g) (g := f)
    (fun i hi => (abs_le.mp (h i hi)).1)
  rw [map_neg] at hh
  exact abs_le.mpr ⟨hh,internal_monotone N A L (fun j hj => (abs_le.mp (h j hj)).2)⟩

theorem internal_pulse_sum (N A L : ℕ) (hd : 1 ≤ d) :
    d*internalRead N A L (fun j => b_pulse_z j d) -
      (L:ℝ)*(↑(2*N-L:ℕ):ℝ)*internalPrice N A =
    ∑ p ∈ priceBand A N, slotCharge (N*N) (2*N-L) L d p * Real.log p := by
  simp only [internalRead,internalPrice,AddMonoidHom.coe_mk,ZeroHom.coe_mk,
    mul_sum,←sum_sub_distrib]
  refine sum_congr rfl fun p hp => ?_
  rw [cofactor_pulse_area (mem_filter.mp hp).2.pos hd,Int.cast_natCast,slotCharge]
  ring

theorem core_demand (N A L r : ℕ) (h : ∀ p ∈ priceBand A N, Real.log N ≤ 2*Real.log p) :
    Real.log N*(L:ℝ) * ∑ p ∈ priceBand A N,
      (channelHitCount ((commonCore N L).filter (isZRough r)) p:ℝ)
      ≤ 2*internalRead N A L (waveGate r 1) := by
  simp only [internalRead,AddMonoidHom.coe_mk,ZeroHom.coe_mk,mul_sum]
  refine sum_le_sum fun p hp => ?_
  have hh := Int.cast_le (R := ℝ) |>.mpr (clipped_demand N L r (mem_filter.mp hp).2.pos)
  rw [Int.cast_natCast,Nat.cast_mul] at hh
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_right (h p hp) (by positivity)).trans ?_
  rw [mul_assoc,mul_comm (Real.log _)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh (Real.log_natCast_nonneg _))
    (by norm_num)

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

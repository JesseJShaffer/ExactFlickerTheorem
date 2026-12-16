import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar
variable {N b x : ℕ}

def bundleRows (N b : ℕ) := (shellSet N).filter (isZRough b)

theorem bundle_ceiling (hn : N < (b+1)^3) (hx : x ∈ bundleRows N b) :
    x < (b+1)^6 := by
  rw [show 6=3*2 by rfl,pow_mul]
  exact (show x < (N+1)^2 by nlinarith only [(mem_Ioc.mp (mem_filter.mp hx).1).2]).trans_le
    (Nat.pow_le_pow_left hn 2)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

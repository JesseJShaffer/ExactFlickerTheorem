import Goldbach.Research.LegendreKorialRows.KorialContacts
import Goldbach.Research.LegendreKorialRows.KorialRows
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset
variable {D S B : Finset ℕ} {b x j N U : ℕ}
open CubicRSCTrapezoidGrammar
variable {P g R k : ℕ}

def heightInterior (N b P : ℕ) := (gapPrimes b N).filter (· ≤ P)
def heightDebt (N b P : ℕ) := heightDrift N b (heightInterior N b P) - completionMass N b
def heightTail (N b P : ℕ) := ∑ p ∈ gapPrimes b N with ¬p ≤ P, (heightLoad N b p:ℚ)

theorem height_shell (N b P : ℕ) :
    (1-heightRate (heightInterior N b P)) * (bundleRows N b).card ≤
    (((shellSet N).filter Nat.Prime).card:ℚ) + heightDebt N b P + heightTail N b P := by
  have hh := completion_shell N b
  rw [←sum_filter_add_sum_filter_not (gapPrimes b N) (· ≤ P),←heightInterior,
    ←height_drift_exact N b (D:=heightInterior N b P)
      (fun _ h => (mem_filter.mp (mem_filter.mp h).1).2.pos)] at hh
  rw [heightDebt,heightTail,sub_mul]
  linarith only [hh]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

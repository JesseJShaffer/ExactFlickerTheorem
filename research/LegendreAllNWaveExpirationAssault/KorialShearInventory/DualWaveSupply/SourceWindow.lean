import DualInventory
import DualRead
import UnitProjectionRead
import SurfaceSources
import SurfaceTransport
import Goldbach.Research.JhObstruction.JhBoard
import Goldbach.Research.JhObstruction.JhOwners
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
import Goldbach.Research.JhObstruction.JhM6Frontier
import Goldbach.Research.Park01Legendre942.LegendreShellPowerfulAndGeodeBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion FirstWave Park01Legendre942
variable {n t x p c : ℕ}

/-- The largest proper label is fixed throughout a fresh block. -/
def windowLabels (n t : ℕ) := sourceBank (scanY n 2+1) (t*genPrimorial n)

theorem board_one_horizon (ht : t ∈ freshGaps n 2) (hx : x ∈ board (genPrimorial n) t 2) :
    x.sqrt = (t*genPrimorial n).sqrt := by
  obtain ⟨hl,hh⟩ := mem_Ico.mp (mem_filter.mp hx).1
  have hu : (t+2)*genPrimorial n ≤
      ((t*genPrimorial n).sqrt+1)*((t*genPrimorial n).sqrt+1) := (mem_filter.mp ht).2.2.2
  exact le_antisymm (Nat.le_of_lt_succ (Nat.sqrt_lt.mpr (hh.trans_le hu))) (Nat.sqrt_le_sqrt hl)

theorem sources_on_window (ht : t ∈ freshGaps n 2) (hx : x ∈ board (genPrimorial n) t 2) :
    afterBank n x = (windowLabels n t).filter (· ∣ x) := by
  rw [afterBank,windowLabels,sourceBank,sourceBank,board_one_horizon ht hx]

theorem window_clear (hn : 3 ≤ n) (hp : p ∈ windowLabels n t) (c : ℕ) :
    ClearLabel n c p := by
  obtain ⟨h,pp⟩ := mem_filter.mp hp
  have h0 : p ∈ afterBank n (p*p) :=
    mem_after_bank.mpr ⟨pp,(mem_Icc.mp h).1,dvd_mul_right _ _,le_rfl⟩
  exact ⟨pp.pos,source_is_unit hn h0,fun _ hi => (source_avoids_support h0 hi).symm⟩

theorem window_column_sum (ht : t ∈ freshGaps n 2) (c : ℕ) :
    sourceProjection n t c = ∑ p ∈ windowLabels n t, unitColumn n t c p := by
  simp only [unitColumn,sum_filter]
  rw [sum_comm,sourceProjection]
  refine sum_congr rfl fun x hx => ?_
  rw [sources_on_window ht hx,← sum_filter,sum_const,nsmul_eq_mul]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

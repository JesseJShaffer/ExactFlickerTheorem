import AnalyticBilateralStop
import BilateralReadout
import BilateralGrid
import BilateralReturn
import BilateralDigits
import LagScale
import SignedOwnerScan
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
import Goldbach.Research.JhObstruction.JhMarkRelay

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

variable {N x b c p d : ℕ}

open FirstWave
variable {k : ℕ}

theorem working_head_fits (N : ℕ) : icbrtNat N ≤ gridRoot N := by
  apply le_icbrtNat_of_cube_le
  exact (icbrtNat_spec N).1.trans (by nlinarith)

/-- Two-sided approximation using the integer lattice and a scan
    limited by the square root of the residual cofactor. -/
theorem power_grid_precision (hk : 1 ≤ k) (hl : 200000*k*(128+k) ≤ Nat.log 2 N) :
    let b := icbrtNat N
    let c := gridStop N k
    let S := pairedSupply N b c (ownerStop N b)
    let T := bilateralGrid N b c + ((shellSet N).filter Nat.Prime).card
    T ≤ S ∧ k*lagScale N*S < k*lagScale N*T + N := by
  intro b c S T
  obtain ⟨hz,_⟩ := grid_suffix_small hk hl
  have hb : N < (b+1)^3 := (icbrtNat_spec N).2
  have hc : c ≤ N := Nat.div_le_self ..
  have he := (clipped_paired_limits hb ((working_head_fits N).trans hz) hz hc).1
  refine ⟨he,?_⟩
  dsimp only [S,T,pairedSupply]
  rw [mirror_stop hb hc]
  exact bilateral_power_floor hk hl hb (working_head_fits N)

theorem missed_power_grid (hk : 1 ≤ k) (hl : 200000*k*(128+k) ≤ Nat.log 2 N)
    (hm : ¬ ShellPrime N) :
    let b := icbrtNat N
    let c := gridStop N k
    let S := pairedSupply N b c (ownerStop N b)
    let G := bilateralGrid N b c
    G ≤ S ∧ k*lagScale N*(S-G) < N := by
  have hp : ((shellSet N).filter Nat.Prime).card = 0 := by
    refine card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun p hs => ?_)
    obtain ⟨hx,ht⟩ := mem_filter.mp hs
    obtain ⟨ha,hb⟩ := mem_Ioc.mp hx
    exact hm ⟨p,ht,ha,by nlinarith only [hb]⟩
  obtain ⟨hlow,hhigh⟩ := power_grid_precision hk hl
  rw [hp,add_zero] at hlow hhigh
  intro b c S G
  refine ⟨hlow,?_⟩
  exact (add_lt_add_iff_left (k*lagScale N*G)).mp (by
    rw [←mul_add,Nat.add_sub_of_le (show G ≤ S from hlow)]
    exact hhigh)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

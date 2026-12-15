import Goldbach.Research.LegendreBilateralRead.BilateralReturn
import Goldbach.Research.LegendreBilateralRead.BilateralSuffix
import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.LegendreBilateralRead.BilateralGrid
import Goldbach.Research.LegendreBilateralRead.BilateralBalance
import Goldbach.Research.LegendreBilateralRead.BilateralMirror
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection
import Goldbach.Research.PowerBitmapClock.PowerStretchBackfill
import Goldbach.Research.JhObstruction.JhMarkRelay

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

variable {N x b c p d : ℕ}

open FirstWave

def pairedSupply (N b c a : ℕ) := bankTotal N b c + returnTotal N b c a

theorem prime_clears_cut (hx : x ∈ shellSet N) (hp : x.Prime) (hc : c ≤ N) :
    isZRough c x := by
  apply above_bank_iff.mpr
  intro p pp hd
  rw [(Nat.prime_dvd_prime_iff_eq pp hp).mp hd]
  exact hc.trans_lt ((Nat.le_mul_self N).trans_lt (mem_Ioc.mp hx).1)

theorem paired_supply_le (a : ℕ) (hb : N < (b+1)^3) (hc : c ≤ N) :
    pairedSupply N b c a ≤ bankTotal N b c + singletonTotal N b c := by
  refine Nat.add_le_add_left (sum_le_sum fun x hx => ?_) _
  exact mirror_bound (mem_filter.mp hx).1 (mem_filter.mp hx).2 hb hc _

theorem clipped_paired_limits (hb : N < (b+1)^3) (hbc : b ≤ c)
    (hz : gridRoot N ≤ c) (hc : c ≤ N) :
    bilateralGrid N b c + ((shellSet N).filter Nat.Prime).card ≤
      pairedSupply N b c (ownerStop N b) ∧
    pairedSupply N b c (ownerStop N b) ≤ bilateralGrid N b c +
      ((shellSet N).filter Nat.Prime).card + gridRemainder N c := by
  rw [pairedSupply,mirror_stop hb hc]
  refine ⟨?_,grid_prime_floor hb hbc hz hc⟩
  rw [bilateral_total_balance hb hbc hz hc]
  refine Nat.add_le_add_left (card_le_card ?_) _
  intro x hx
  obtain ⟨hx,hp⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hx,prime_clears_cut hx hp hc⟩

theorem full_paired_exact (hb : N < (b+1)^3) (hbn : b ≤ N) :
    pairedSupply N b N (ownerStop N b) = bilateralGrid N b N +
      ((shellSet N).filter Nat.Prime).card := by
  refine le_antisymm ?_ (clipped_paired_limits hb hbn (grid_root_le N) le_rfl).1
  rw [pairedSupply,mirror_stop hb le_rfl]
  exact full_grid_prime_floor hb hbn

theorem paired_survival (a : ℕ) (hb : N < (b+1)^3) (hbn : b ≤ N)
    (h : bilateralGrid N b N < pairedSupply N b N a) : ShellPrime N := by
  have h1 := h.trans_le ((paired_supply_le a hb le_rfl).trans (full_grid_prime_floor hb hbn))
  obtain ⟨p,hp⟩ := card_pos.mp ((lt_add_iff_pos_right _).mp h1)
  obtain ⟨hx,hp⟩ := mem_filter.mp hp
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hx
  exact ⟨p,hp,hl,by nlinarith only [hu]⟩

theorem common_cut_swap {r : ℕ} (hb : N < (b+1)^3) (hr : N < (r+1)^3)
    (hbc : b ≤ c) (hrc : r ≤ c) (hz : gridRoot N ≤ c) (hc : c ≤ N) :
    pairedSupply N b c (ownerStop N b) + bilateralGrid N r c =
    pairedSupply N r c (ownerStop N r) + bilateralGrid N b c := by
  rw [pairedSupply,pairedSupply,mirror_stop hb hc,mirror_stop hr hc,
    bilateral_total_balance hb hbc hz hc,bilateral_total_balance hr hrc hz hc]
  ac_rfl

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

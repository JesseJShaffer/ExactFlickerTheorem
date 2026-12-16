import HeightAxis
import AxisBound
import KorialContacts
import KorialChart
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.PowerBitmapClock.PowerStretchBackfill
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset
variable {D S B : Finset ℕ} {b x j N U : ℕ}
open PowerBitmapAndBackfillClock CubicRSCTrapezoidGrammar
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

theorem height_tail_cells (hr : R ≤ b) (N P : ℕ) :
    heightTail N b P ≤ axialContacts R.factorial (N^2) (N^2+2*N) P N := by
  have ht : (gapPrimes b N).filter (fun p => ¬p ≤ P) ⊆ gapPrimes P N := by
    intro p hp
    obtain ⟨h,hl⟩ := mem_filter.mp hp
    obtain ⟨hi,he⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨lt_of_not_ge hl,(mem_Ioc.mp hi).2⟩,he⟩
  rw [heightTail,axialContacts]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg ht fun p _ _ => by positivity)
  refine sum_le_sum fun p h => ?_
  rw [heightLoad,sum_const,nsmul_eq_mul,mul_one,Nat.cast_le]
  apply card_le_card_of_injOn (fun x => x/p)
  · intro x hx
    obtain ⟨ha,hd⟩ := mem_filter.mp hx
    obtain ⟨hi,hs⟩ := mem_filter.mp ha
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
    have hv := (mem_filter.mp (mem_filter.mp h).1).2.pos
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hv).mpr ?_,?_⟩,?_⟩
    · rwa [Nat.div_mul_cancel hd,sq]
    · rw [sq]
      exact Nat.div_le_div_right hu
    refine Nat.coprime_of_dvd fun q hq hdq hf => ?_
    exact (above_bank_iff.mp hs q hq (dvd_trans hdq (Nat.div_dvd_of_dvd hd))).not_ge
      ((hq.dvd_factorial.mp hf).trans hr)
  intro x hx y hy he
  exact (Nat.div_mul_cancel (mem_filter.mp hx).2).symm.trans
    ((congrArg (· * _) he).trans (Nat.div_mul_cancel (mem_filter.mp hy).2))

def heightCut (N k : ℕ) := N/2^k+1

/-- The dyadic depth can grow proportionally to the logarithm of N. -/
theorem height_tail_price (hg : 4 ≤ g) (hr : R=4^g) (hn : R^64 ≤ N)
    (hb : R ≤ b) (hk : k ≤ g) :
    heightTail N b (heightCut N k) ≤ k*(5*(N:ℚ)/(g:ℚ)^2) := by
  have hu : N ≤ heightCut N k*2^k := by
    rw [heightCut,mul_comm]
    exact (Nat.lt_mul_div_succ N (by positivity : 0<2^k)).le
  have he : 2^k ≤ 2*R := by
    rw [hr]
    exact ((Nat.pow_le_pow_right Nat.two_pos hk).trans
      (Nat.pow_le_pow_left (by norm_num : 2 ≤ 4) _)).trans (Nat.le_mul_of_pos_left _ Nat.two_pos)
  exact (height_tail_cells hb N _).trans
    (height_band_total hg hr hn (hu.trans (Nat.mul_le_mul_left _ he)) le_rfl hu)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

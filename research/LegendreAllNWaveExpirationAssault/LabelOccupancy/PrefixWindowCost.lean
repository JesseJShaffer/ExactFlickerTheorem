import LabelTicks
import TickPrism
import LiveTickDiagonal
import EvenLabelEnergy
import LiftedColumns
import LiftedSupply
import OccupiedArea
import FixedColumnCompensation
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset PrimePulseGenerator.RecursivePrimeWaveBankPromotion
variable {N b H k n : ℕ} {i : Contact}

/-- Sector signs at any of the eligible screens. The active square
screen and the contacts deleted before it require different arguments. -/
theorem contact_unit_sign (hn : 64 ≤ N) (hb : N < (b+1)^3)
    (h2 : 2 ≤ b) (hs : b ≤ N.sqrt) (hi : i ∈ contacts N b) :
    |upperSign N i.2| ≤ 1 := by
  by_cases hm : i.2 ∈ screenedColumn N (i.1+1)
  · by_cases h : upperSign N i.2 = 0
    · simp [h]
    have he : i ∈ liveLabels N :=
      mem_filter.mpr ⟨mem_sigma.mpr ⟨(mem_sigma.mp hi).1,hm⟩,h⟩
    rw [abs_le]
    constructor <;> nlinarith only [(live_tick_owner (by linarith) he).2]
  obtain ⟨hl,hr,_,_,_,_⟩ := contact_coordinates h2 hi
  rw [deleted_sign hb hl (contact_prime hb h2 hs hi) hr
    (mem_sdiff.mpr ⟨(mem_sigma.mp hi).2,hm⟩)]
  split <;> norm_num

theorem signed_tick_bound (hn : 64 ≤ N) (hb : N < (b+1)^3) (h2 : 2 ≤ b)
    (hs : b ≤ N.sqrt) (hh : H ≤ N.sqrt+1) (hp : genPrimeAt n ≤ b)
    (hw : 2*H ≤ genPrimorial n) (k : ℕ) :
    |tickSum N H (contacts N b) k| ≤ ((genPrimorial n).totient:ℤ) := by
  rw [tickSum,←sum_filter]
  change |∑ i ∈ tickRows N b H k, upperSign N i.2| ≤ _
  refine (abs_sum_le_sum_abs ..).trans ?_
  apply le_trans (b:=∑ _i ∈ tickRows N b H k, (1:ℤ))
  · exact sum_le_sum fun _ hi => contact_unit_sign hn hb h2 hs (mem_filter.mp hi).1
  rw [sum_const,nsmul_eq_mul,mul_one]
  exact Int.ofNat_le.mpr (tick_unit_bound hn h2 hh hp hw k)

/-- Unused squared capacity on occupied windows, after signed cancellation. -/
def slotSaving (N b H n : ℕ) : ℤ :=
  ∑ k ∈ occupiedTicks H (contacts N b),
    (((genPrimorial n).totient:ℤ)^2 - tickSum N H (contacts N b) k ^ 2)

theorem window_saving (hn : 64 ≤ N) (hb : N < (b+1)^3) (h2 : 2 ≤ b)
    (hs : b ≤ N.sqrt) (hh : H ≤ N.sqrt+1) (hp : genPrimeAt n ≤ b)
    (hw : 2*H ≤ genPrimorial n) : 0 ≤ slotSaving N b H n := by
  apply sum_nonneg
  intro k _
  apply sub_nonneg.mpr
  rw [←sq_abs (tickSum ..)]
  exact pow_le_pow_left₀ (abs_nonneg _) (signed_tick_bound hn hb h2 hs hh hp hw k) 2

theorem slot_exact (N b H n : ℕ) :
    tickEnergy N H (contacts N b) + slotSaving N b H n =
      ((occupiedTicks H (contacts N b)).card:ℤ)*((genPrimorial n).totient:ℤ)^2 := by
  rw [tickEnergy,slotSaving,sum_sub_distrib,sum_const,nsmul_eq_mul,add_sub_cancel]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

import Goldbach.Research.LegendreShearMates.MateOrder
import Goldbach.Research.LegendreShearMates.ReciprocalCarry
import Goldbach.Research.LegendreKorialShear.MixedShearCells
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.LegendreReciprocalTurnover.TurnHeadOnly
import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open CubicRSCTrapezoidGrammar
variable {N b p q w : ℕ}

theorem raw_factor_of_long (hx : p*q*w ∈ shellSet N) (hd : 2*N ≤ p*q) :
    (N*N+2*N)/(p*q) = w := by
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hx
  have hp := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt hl)
  apply le_antisymm
  · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hp).mpr (by linarith only [hl,hd]))
  exact (Nat.le_div_iff_mul_le hp).mpr ((mul_comm ..).le.trans hu)

/-- The longer side always has an uncorrected quotient. -/
theorem larger_factor_clear (hx : p*q*w ∈ shellSet N) (hp : 4 ≤ p) (hw : q ≤ w) :
    2*N < p*w ∧ (N*N+2*N)/(p*w) = q := by
  have h := (mem_Ioc.mp hx).1
  have hd : 2*N < p*w := by
    apply lt_of_not_ge
    intro he
    have h1 := Nat.mul_le_mul hp (show N*N+1 ≤ p*q*w from h)
    have h2 := Nat.mul_le_mul (Nat.mul_le_mul_left p hw) (le_refl (p*w))
    have h3 := Nat.mul_le_mul he he
    linarith only [h1,h2,h3]
  exact ⟨hd,raw_factor_of_long ((mul_right_comm p q w) ▸ hx) hd.le⟩

theorem no_double_carry (h2 : 2 ≤ b) (hb : N < (b+1)^3) (hp4 : 4 ≤ p)
    (hp : p ∈ gapPrimes b (gridRoot N)) (hq : q ∈ shearRow N b p) :
    let w := shearMate N p q
    let U := N*N+2*N
    U/(p*w) = q ∨ U/(p*q) = w := by
  intro w U
  have hx := (mem_filter.mp (mate_cell h2 hb hp hq).1).1
  rcases le_total q w with h|h
  · exact Or.inl (larger_factor_clear hx hp4 h).2
  exact Or.inr (larger_factor_clear ((mul_right_comm p q w) ▸ hx) hp4 h).2

theorem beyond_carry_strip (h2 : 2 ≤ b) (hb : N < (b+1)^3) (hp2 : 2*(b+1) ≤ p)
    (hp : p ∈ gapPrimes b (gridRoot N)) (hq : q ∈ shearRow N b p) :
    2*N < p*q ∧ (N*N+2*N)/(p*q) = shearMate N p q := by
  have hq' := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hq).1).1).1
  have hd : 2*N < p*q :=
    (Nat.mul_lt_mul_of_pos_left (paired_cube_cut hb) (by norm_num : 0 < 2)).trans_le
      ((mul_assoc _ _ _).symm.le.trans (Nat.mul_le_mul hp2 hq'))
  exact ⟨hd,raw_factor_of_long (mem_filter.mp (mate_cell h2 hb hp hq).1).1 hd.le⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

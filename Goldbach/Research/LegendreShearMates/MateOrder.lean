import Goldbach.Research.LegendreShearMates.ReciprocalCarry
import Goldbach.Research.LegendreKorialShear.MixedShearCells
import Goldbach.Research.LegendreReciprocalBands.ReciprocalPlacedPairs
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.LegendreReciprocalTurnover.TurnHeadOnly
import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open CubicRSCTrapezoidGrammar
variable {N b p q r a c : ℕ}

theorem mate_cell (h2 : 2 ≤ b) (hb : N < (b+1)^3)
    (hp : p ∈ gapPrimes b (gridRoot N)) (hq : q ∈ shearRow N b p) :
    let w := shearMate N p q
    p*q*w ∈ headRows N b ∧ N < p*q ∧ 0 < w ∧ w ≤ N ∧ N < p*w ∧ shearMate N p w = q := by
  obtain ⟨hq,hx⟩ := mem_filter.mp hq
  rw [mate_address] at hx
  obtain ⟨hs,ho,_⟩ := shear_clip h2 hx
  have hd : N < p*q := (paired_cube_cut hb).trans_le
    (Nat.mul_le_mul (mem_Ioc.mp (mem_filter.mp hp).1).1 (mem_Ioc.mp (mem_filter.mp hq).1).1)
  obtain ⟨hw,hl,hv,_,he⟩ := mate_data hs ho hd (mem_Ioc.mp (mem_filter.mp hq).1).2
  exact ⟨hx,hd,hw,hl,hv,he⟩

theorem mate_strict_reverse (h2 : 2 ≤ b) (hb : N < (b+1)^3)
    (hp : p ∈ gapPrimes b (gridRoot N))
    (hq : q ∈ shearRow N b p) (hr : r ∈ shearRow N b p) (h : q < r) :
    shearMate N p r < shearMate N p q := by
  obtain ⟨_,hd,_,_,_,he⟩ := mate_cell h2 hb hp hq
  have he' := (mate_cell h2 hb hp hr).2.2.2.2.2
  have hn : shearMate N p r ≠ shearMate N p q :=
    fun e => h.ne (he.symm.trans (e ▸ he'))
  refine lt_of_le_of_ne ?_ hn
  have hc : Monotone oddClip := by
    intro i j hi
    rcases hi.eq_or_lt with rfl|hi
    · exact le_rfl
    unfold oddClip
    split <;> split <;> linarith only [hi,Nat.sub_le i 1,Nat.sub_add_cancel (show 1 ≤ j from Nat.one_le_of_lt hi)]
  exact hc (Nat.div_le_div_left (Nat.mul_le_mul_left p h.le) (Nat.one_le_of_lt hd))

/-- When both q and r are on the short side, the reflected separation cannot shrink. -/
theorem mate_gap_expands (hx : p*q*a ∈ shellSet N) (hy : p*r*c ∈ shellSet N)
    (hd : N < p*q) (hr : q < r) (hc : r ≤ c) (ha : c < a)
    (hq : Odd q) (hr' : Odd r) (ha' : Odd a) (hc' : Odd c) :
    r-q ≤ a-c ∧ ((r-q)^2 * p ≥ 2*N → r-q < a-c) := by
  have hgap : r+c ≤ q+a := by
    apply le_of_not_gt
    intro h
    have hh : q+a+2 ≤ r+c := by
      obtain ⟨i,hi⟩ := hq.add_odd ha'
      obtain ⟨j,hj⟩ := hr'.add_odd hc'
      have : i < j := by linarith
      linarith
    have hcore : q*a + 2*q ≤ r*c := by
      nlinarith only [Nat.mul_le_mul_left q hh,hr.le,hr.le.trans hc]
    have hlow := (mem_Ioc.mp hx).1
    have hhigh := (mem_Ioc.mp hy).2
    linarith only [Nat.mul_le_mul_left p hcore,hd,hlow,hhigh]
  have he : r-q ≤ a-c := by linarith only [Nat.sub_add_cancel hr.le,Nat.sub_add_cancel ha.le,hgap]
  refine ⟨he,fun ht => lt_of_le_of_ne he ?_⟩
  intro h
  have h1 : r = q+(r-q) := (Nat.add_sub_of_le hr.le).symm
  have h2 : a = c+(r-q) := by rw [h,Nat.add_sub_of_le ha.le]
  have hx' : p*q*(c+(r-q)) ∈ shellSet N := by rwa [←h2]
  have hy' : p*(q+(r-q))*c ∈ shellSet N := by rwa [←h1]
  have h3 : q+(r-q) ≤ c := h1 ▸ hc
  linarith only [(mem_Ioc.mp hx').1,(mem_Ioc.mp hy').2,ht,
    Nat.mul_le_mul_left (p*(r-q)) h3]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit
import Goldbach.Research.LegendreShearMates.MateOrder
import Goldbach.Research.LegendreShearMates.ReciprocalCarry
import Goldbach.Research.LegendreKorialShear.MixedShearCells
import Goldbach.Research.LegendreReciprocalBands.ReciprocalPlacedPairs
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open CubicRSCTrapezoidGrammar
variable {N b p q r a c d U e : ℕ}

theorem odd_quotient_window (hd : 0 < d) (ha : Odd a) (he : U = d*a+e) (hr : e < 2*d) :
    oddClip (U/d) = a := by
  have h : a ≤ U/d := (Nat.le_div_iff_mul_le hd).mpr (by linarith only [he])
  have k : U/d < a+2 := (Nat.div_lt_iff_lt_mul hd).mpr (by linarith only [he,hr])
  rcases h.eq_or_lt with hx|hx
  · rw [←hx,oddClip,ite_eq_left ha]
  rw [show U/d = a+1 by linarith only [hx,k],oddClip,
      ite_eq_right (Nat.not_odd_iff_even.mpr ha.add_one),Nat.add_sub_cancel]

/-- Start at a known product prc. Step down the prime axis to any odd q below r.
The displacement and the change in midpoint come from the same division. -/
theorem mate_phase (hy : p*r*c ∈ shellSet N) (ho : Odd (p*r*c))
    (hq : Odd q) (hr : q < r) (hc : r ≤ c) :
    let U := N*N+2*N
    let D := U-p*r*c+p*((r-q)*(c-q))
    shearMate N p q = c+(r-q)+2*(D/(2*(p*q))) ∧
    mixedAddress N p q + D%(2*(p*q)) = U := by
  intro U D
  have hp := Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right
    (Nat.zero_lt_of_lt (mem_Ioc.mp hy).1))
  have hd : 0 < p*q := Nat.mul_pos hp hq.pos
  have h1 : p*q*(c+(r-q)) + p*((r-q)*(c-q)) = p*r*c := by
    obtain ⟨i,h1⟩ := Nat.exists_eq_add_of_le hr.le
    obtain ⟨j,h2⟩ := Nat.exists_eq_add_of_le (hr.le.trans hc)
    rw [h1,h2,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
    ring
  have h2 : U = p*q*(c+(r-q)) + D := by
    unfold D
    linarith only [h1,Nat.sub_add_cancel (show p*r*c ≤ U from (mem_Ioc.mp hy).2)]
  have he : U = p*q*(c+(r-q)+2*(D/(2*(p*q)))) + D%(2*(p*q)) := by
    linarith only [h2,Nat.div_add_mod D (2*(p*q))]
  have hodd : Odd (c+(r-q)+2*(D/(2*(p*q)))) := by
    have hr' : Odd r := ho.of_dvd_nat (dvd_mul_of_dvd_left (dvd_mul_left ..) _)
    have hc' : Odd c := ho.of_dvd_nat (dvd_mul_left ..)
    have hdif : Even (r-q) := by
      obtain ⟨i,hi⟩ := hr'
      obtain ⟨j,hj⟩ := hq
      have hj' : j ≤ i := by linarith only [hi,hj,hr]
      exact ⟨i-j,by linarith only [Nat.sub_add_cancel hr.le,Nat.sub_add_cancel hj',hi,hj]⟩
    exact (hc'.add_even hdif).add_even (even_two_mul _)
  have hdig := odd_quotient_window hd hodd he (Nat.mod_lt D (by positivity))
  exact ⟨hdig,by rw [mate_address,shearMate,hdig,←he]⟩

theorem mate_encounter_iff (h2 : 2 ≤ b) (hb : N < (b+1)^3)
    (hp : p ∈ gapPrimes b (gridRoot N)) (hr : r ∈ shearRow N b p)
    (hc : r ≤ shearMate N p r) (hq : q ∈ gapPrimes (gridRoot N) N) (h : q < r) :
    let c := shearMate N p r
    let U := N*N+2*N
    let D := U-p*r*c+p*((r-q)*(c-q))
    q ∈ shearRow N b p ↔ D%(2*(p*q)) < 2*N ∧
      isZRough b (p*q*(c+(r-q)+2*(D/(2*(p*q)))) ) := by
  intro c U D
  obtain ⟨hy,ho,_⟩ := shear_clip h2 (mate_cell h2 hb hp hr).1
  have hoq := (mem_filter.mp hq).2.odd_of_ne_two
    ((h2.trans_lt ((mem_Ioc.mp (mem_filter.mp hp).1).1.trans
      ((mem_Ioc.mp (mem_filter.mp hp).1).2.trans_lt (mem_Ioc.mp (mem_filter.mp hq).1).1))).ne')
  obtain ⟨he,hx⟩ := mate_phase hy ho hoq h hc
  change mixedAddress N p q + D%(2*(p*q)) = U at hx
  have hw : mixedAddress N p q = p*q*(c+(r-q)+2*(D/(2*(p*q)))) := by
    rw [mate_address,he]
  rw [←hw]
  simp only [shearRow,mem_filter,hq,true_and,headRows,shellSet,mem_Ioc]
  unfold U at hx
  exact and_congr_left' ⟨fun e => by linarith only [hx,e.1],
    fun e => ⟨by linarith only [e,hx], Nat.le.intro hx⟩⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

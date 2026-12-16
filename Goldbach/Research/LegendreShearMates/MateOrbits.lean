import Goldbach.Research.LegendreShearMates.ReciprocalCarry
import Goldbach.Research.LegendreShearMates.MateOrder
import Goldbach.Research.LegendreKorialShear.KorialInventory
import Goldbach.Research.LegendreKorialShear.KorialPoles
import Goldbach.Research.LegendreKorialShear.MixedShearCells
import Goldbach.Research.LegendreReciprocalTurnover.TurnCompensation
import Goldbach.Research.LegendreReciprocalTurnover.TurnHeadOnly
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Goldbach.Research.LegendreBilateralRead.BilateralDigits

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
variable {N b p q r : ℕ}

/-- A negative cofactor is read at its smaller upper source. Fixed points are excluded. -/
def mateStarts (N b p : ℕ) :=
  (shearRow N b p).filter (fun q =>
    q < shearMate N p q ∧ shearMate N p q ∈ gapPrimes (gridRoot N) N)

theorem mate_spacing (h2 : 2 ≤ b) (hb : N < (b+1)^3)
    (hp : p ∈ gapPrimes b (gridRoot N))
    (hq : q ∈ mateStarts N b p) (hr : r ∈ mateStarts N b p) (h : q < r) :
    r-q ≤ shearMate N p q-shearMate N p r ∧
      ((r-q)^2*p ≥ 2*N → r-q < shearMate N p q-shearMate N p r) := by
  obtain ⟨hq,_⟩ := mem_filter.mp hq
  obtain ⟨hr,hc,_⟩ := mem_filter.mp hr
  obtain ⟨hx,hd,_⟩ := mate_cell h2 hb hp hq
  have hy := (mate_cell h2 hb hp hr).1
  obtain ⟨h1,ho,_⟩ := shear_clip h2 hx
  obtain ⟨h3,ho',_⟩ := shear_clip h2 hy
  exact mate_gap_expands h1 h3 hd h hc.le (mate_strict_reverse h2 hb hp hq hr h)
    (ho.of_dvd_nat (dvd_mul_of_dvd_left (dvd_mul_left ..) _))
    (ho'.of_dvd_nat (dvd_mul_of_dvd_left (dvd_mul_left ..) _))
    (ho.of_dvd_nat (dvd_mul_left ..)) (ho'.of_dvd_nat (dvd_mul_left ..))

theorem mate_start_of_pair (h2 : 2 ≤ b) (hb : N < (b+1)^3)
    (hp : p ∈ gapPrimes b (gridRoot N)) (hx : p*(q*r) ∈ headRows N b)
    (hq : q ∈ gapPrimes (gridRoot N) N) (hr : r ∈ gapPrimes (gridRoot N) N) (h : q < r) :
    q ∈ mateStarts N b p ∧ shearMate N p q = r := by
  rw [←mul_assoc] at hx
  have hd : N < p*q := (paired_cube_cut hb).trans_le
    (Nat.mul_le_mul (mem_Ioc.mp (mem_filter.mp hp).1).1 (mem_Ioc.mp (mem_filter.mp hq).1).1)
  obtain ⟨hs,ho,_⟩ := shear_clip h2 hx
  obtain ⟨_,_,_,he,_⟩ := mate_data hs ho hd (mem_Ioc.mp (mem_filter.mp hq).1).2
  refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hq,?_⟩,he.symm ▸ h,he.symm ▸ hr⟩,he⟩
  rwa [mate_address,he]

theorem mate_negative_count (h2 : 2 ≤ b) (hb : N < (b+1)^3)
    (hp : p ∈ gapPrimes b (gridRoot N)) :
    (mateStarts N b p).card = ((shearCofactors N b p).filter (· ∣ upperKorial N)).card := by
  have hp0 := (mem_filter.mp hp).2.pos
  apply card_bij (fun q _ => q*shearMate N p q)
  · intro q hq
    obtain ⟨hq,h,r⟩ := mem_filter.mp hq
    have hx := (mate_cell h2 hb hp hq).1
    rw [mul_assoc] at hx
    have hstrike : p*(q*shearMate N p q) ∈ strikeOn (headRows N b) p :=
      mem_filter.mpr ⟨hx,dvd_mul_right ..⟩
    refine mem_filter.mpr ⟨mem_image.mpr ⟨_,hstrike,Nat.mul_div_cancel_left _ hp0⟩,?_⟩
    have hq' := (mem_filter.mp hq).1
    apply ((Nat.coprime_primes (mem_filter.mp hq').2 (mem_filter.mp r).2).mpr h.ne).mul_dvd_of_dvd_of_dvd
    · exact (upper_korial_support (mem_filter.mp hq').2).mpr hq'
    exact (upper_korial_support (mem_filter.mp r).2).mpr r
  · intro q hq r hr he
    have hmin (a c : ℕ) (ha : a ∈ mateStarts N b p) (hc : c ∈ mateStarts N b p)
        (hac : a*shearMate N p a = c*shearMate N p c) : a ≤ c := by
      obtain ⟨ha,hh,hu⟩ := mem_filter.mp ha
      obtain ⟨hc,_,_⟩ := mem_filter.mp hc
      have hpa := (mem_filter.mp (mem_filter.mp ha).1).2
      have hpc := (mem_filter.mp (mem_filter.mp hc).1).2
      have hv : c ∣ a*shearMate N p a := by rw [hac]; exact dvd_mul_right ..
      rcases hpc.dvd_mul.mp hv with he|he
      · exact ((Nat.prime_dvd_prime_iff_eq hpc hpa).mp he).symm.le
      exact hh.le.trans ((Nat.prime_dvd_prime_iff_eq hpc (mem_filter.mp hu).2).mp he).symm.le
    exact le_antisymm (hmin q r hq hr he) (hmin r q hr hq he.symm)
  intro u hu
  obtain ⟨hu,hd⟩ := mem_filter.mp hu
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  have ht : p*(x/p) ∈ headRows N b := (Nat.mul_div_cancel' (mem_filter.mp hx).2).symm ▸ (mem_filter.mp hx).1
  obtain ⟨q,r,hq,hr,hn,he⟩ := korial_pair hb hp ht ((korial_divisor hb hp ht).mpr hd)
  rw [he] at ht
  rcases hn.lt_or_gt with h|h
  · obtain ⟨hm,eq⟩ := mate_start_of_pair h2 hb hp ht hq hr h
    exact ⟨q,hm,by rw [eq,he]⟩
  rw [mul_comm q r] at ht he
  obtain ⟨hm,eq⟩ := mate_start_of_pair h2 hb hp ht hr hq h
  exact ⟨r,hm,by rw [eq,he]⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

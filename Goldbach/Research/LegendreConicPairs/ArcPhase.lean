import Goldbach.Research.LegendreGammaSigns.AffineSlope
import Goldbach.Research.LegendreGammaCrossing.RailCells
import LimitsAndBounds.GPFownershipRules
import ExactSpecies.PrimeEX.DehydratingPrimeEx

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset LimitsAndBounds.GPFownershipRules ExactSpecies.PrimeEX.DehydratingPrimeEx
variable {x a b c d p : ℕ} {t : ℤ}

def railSigns (x : ℕ) (t : ℤ) (a b : ℕ) :=
  (primeSupportFinset x).filter fun p : ℕ => (p:ℤ) ∣ a+t*b

theorem rail_source_branch (hp : p.Prime) (hd : p ∣ x)
    (ht : (x:ℤ) ∣ t^2+railShift x) (hc : railCell x a b) :
    (p:ℤ) ∣ a+t*b ∨ (p:ℤ) ∣ a-t*b := by
  have hi : (x:ℤ) ∣ (a:ℤ)^2+railShift x*b^2 := by
    rw [cell_signed_value hc]
    split <;> simp
  have he : (p:ℤ) ∣ (a+t*b)*(a-t*b) := by
    rw [show ((a:ℤ)+t*b)*(a-t*b) = (a^2+railShift x*b^2)-(t^2+railShift x)*b^2 by ring]
    exact (Int.ofNat_dvd.mpr hd).trans (dvd_sub hi (dvd_mul_of_dvd_left ht _))
  rw [Int.natCast_dvd, Int.natAbs_mul, hp.dvd_mul] at he
  simpa only [Int.natCast_dvd] using he

variable {q s : ℤ}

theorem matched_sign_divides (hq : q^2=1) (hs : s^2=1) (hx : 0 < x)
    (ht : (x:ℤ) ∣ t^2+railShift x) (ha : railCell x a b) (hc : railCell x c d)
    (hm : railSigns x (q*t) a b = railSigns x (s*t) c d) {p : ℕ} (hp : p.Prime) (hd : p ∣ x) :
    (p:ℤ) ∣ s*a*d-q*b*c := by
  have he : (p:ℤ) ∣ a+q*t*b ↔ (p:ℤ) ∣ c+s*t*d := by
    have hu := (mem_primeSupportFinset_iff hx).mpr ⟨hp,hd⟩
    simpa only [railSigns,mem_filter,hu,true_and] using
      (show p ∈ railSigns x (q*t) a b ↔ p ∈ railSigns x (s*t) c d by rw [hm])
  by_cases hj : (p:ℤ) ∣ a+q*t*b
  · rw [show s*a*d-q*b*c = (a+q*t*b)*(s*d)-(q*b)*(c+s*t*d) by ring]
    exact dvd_sub (dvd_mul_of_dvd_left hj _) (dvd_mul_of_dvd_right (he.mp hj) _)
  have h1 := (rail_source_branch hp hd (show (x:ℤ) ∣ (q*t)^2+railShift x by rw [mul_pow,hq,one_mul]; exact ht) ha).resolve_left hj
  have h2 := (rail_source_branch hp hd (show (x:ℤ) ∣ (s*t)^2+railShift x by rw [mul_pow,hs,one_mul]; exact ht) hc).resolve_left (mt he.mpr hj)
  rw [show s*a*d-q*b*c = (a-q*t*b)*(s*d)-(q*b)*(c-s*t*d) by ring]
  exact dvd_sub (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_right h2 _)

theorem matched_sign_lift (hq : q^2=1) (hs : s^2=1) (hx : 0 < x)
    (ht : (x:ℤ) ∣ t^2+railShift x) (ha : railCell x a b) (hc : railCell x c d)
    (hu : x.Coprime (2*a*b)) (hv : x.Coprime (2*c*d))
    (hm : railSigns x (q*t) a b = railSigns x (s*t) c d) :
    (x:ℤ) ∣ s*a*d-q*b*c := by
  have he : (x:ℤ) ∣ (s*a*d+q*b*c)*(s*a*d-q*b*c) := by
    have h1 := cell_signed_value ha
    have h2 := cell_signed_value hc
    split at h1 <;> rename_i hr
    · rw [ite_eq_left hr] at h2
      refine ⟨(b:ℤ)^2-d^2,?_⟩
      linear_combination d^2*h1 - b^2*h2 + a^2*d^2*hs - b^2*c^2*hq
    rw [ite_eq_right hr] at h2
    refine ⟨(d:ℤ)^2-b^2,?_⟩
    linear_combination d^2*h1 - b^2*h2 + a^2*d^2*hs - b^2*c^2*hq
  have hw : x.Coprime (s*a*d+q*b*c).natAbs := by
    apply Nat.coprime_of_dvd
    intro p hp hd hj
    have h1 := matched_sign_divides hq hs hx ht ha hc hm hp hd
    have h2 : (p:ℤ) ∣ s*a*d+q*b*c := Int.natCast_dvd.mpr hj
    have h3 : (p:ℤ) ∣ 2*a*d := by
      rw [show (2:ℤ)*a*d = (s*a*d+q*b*c)*s+(s*a*d-q*b*c)*s by linear_combination -2*a*d*hs]
      exact dvd_add (dvd_mul_of_dvd_left h2 _) (dvd_mul_of_dvd_left h1 _)
    have hm' := (Nat.coprime_mul_iff_right.mp hu).1.mul_right (Nat.coprime_mul_iff_right.mp hv).2
    exact hp.coprime_iff_not_dvd.mp (hm'.of_dvd_left hd) (by exact_mod_cast h3)
  rw [Int.natCast_dvd,Int.natAbs_mul] at he
  exact Int.natCast_dvd.mpr (hw.dvd_of_dvd_mul_left he)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

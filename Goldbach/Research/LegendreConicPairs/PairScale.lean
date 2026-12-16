import Goldbach.Research.LegendreConicPairs.OppositeShears
import Goldbach.Research.LegendreConicPairs.ShearChoice
import Goldbach.Research.LegendreGammaSigns.GammaDescent
import Goldbach.Research.LegendreGammaSigns.AffineSlope
import Goldbach.Research.LegendreGammaCrossing.RailCells

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
variable {x m n a b c d : ℕ} {u v : ℤ}

theorem opposite_source_gcd (hx : 0 < x) (ha : railCell x a b)
    (hu : x.Coprime (2*a*b)) (hf : x=m*n)
    (hv : u^2+railShift x*v^2 = if x%12 = 11 then -(x:ℤ) else x)
    (hs : acrossShears a b m n u v) :
    x.gcd ((b:ℤ)*u-a*v).natAbs = m := by
  obtain ⟨⟨i,h1⟩,⟨j,h2⟩⟩ := hs
  have hi := opposite_unit hx ha hu hf hv h1 h2
  rw [h1,Int.natAbs_mul,Int.natAbs_natCast,hf,Nat.gcd_mul_left,hi.gcd_eq_one,mul_one]

/-- The two complementary marks share exactly the dilation of the second cell. -/
theorem opposite_content (hx : 0 < x) (ha : railCell x a b)
    (hu : x.Coprime (2*a*b)) (hf : x=m*n)
    (hc : railCell x c d) (hs : acrossShears a b m n c d) :
    m.gcd n = c.gcd d := by
  let g := m.gcd n
  have gm : g ∣ m := Nat.gcd_dvd_left ..
  have gn : g ∣ n := Nat.gcd_dvd_right ..
  have gu := hu.of_dvd_left (gm.trans (show m ∣ x from ⟨_,hf⟩))
  have h1 := (Int.ofNat_dvd.mpr gm).trans hs.1
  have h2 := (Int.ofNat_dvd.mpr gn).trans hs.2
  apply Nat.dvd_antisymm
  · have h3 : (g:ℤ) ∣ (2*b*c:ℕ) := by
      push_cast
      convert dvd_add h1 h2 using 1
      ring
    have h4 : (g:ℤ) ∣ (2*a*d:ℕ) := by
      push_cast
      convert dvd_sub h2 h1 using 1
      ring
    obtain ⟨hga,hgb⟩ := Nat.coprime_mul_iff_right.mp gu
    have hgb' := (Nat.coprime_mul_iff_right.mp hga).1.mul_right hgb
    exact Nat.dvd_gcd (hgb'.dvd_of_dvd_mul_left (Int.ofNat_dvd.mp h3))
      (hga.dvd_of_dvd_mul_left (Int.ofNat_dvd.mp h4))
  have ht := opposite_source_gcd hx ha hu hf (cell_signed_value hc) hs
  have hr := opposite_source_gcd hx ha hu (hf.trans (mul_comm ..))
    (by rw [neg_sq]; exact cell_signed_value hc) (across_flip hs)
  rw [mul_neg,sub_neg_eq_add] at hr
  let w := c.gcd d
  have hw1 : w ∣ c := Nat.gcd_dvd_left ..
  have hw2 : w ∣ d := Nat.gcd_dvd_right ..
  have hw : w ∣ x := by
    obtain ⟨i,hi⟩ := hw1
    obtain ⟨j,hj⟩ := hw2
    rw [hi,hj] at hc
    exact (dvd_pow (dvd_refl w) (by norm_num : 2 ≠ 0)).trans (cell_scale_dvd hc)
  have he := dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr hw1) (b:ℤ)
  have hf' := dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr hw2) (a:ℤ)
  rw [←ht,←hr]
  exact Nat.dvd_gcd (Nat.dvd_gcd hw (Int.natCast_dvd.mp (dvd_sub he hf')))
    (Nat.dvd_gcd hw (Int.natCast_dvd.mp (dvd_add he hf')))

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

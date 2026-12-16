import Goldbach.Research.LegendreGammaSigns.AffineSlope
import Goldbach.Research.LegendreGammaCrossing.RailCells

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
variable {x m n a b c d : ℕ} {u v i j : ℤ}

def acrossShears (a b m n : ℕ) (u v : ℤ) : Prop :=
  (m:ℤ) ∣ b*u-a*v ∧ (n:ℤ) ∣ b*u+a*v

theorem opposite_product (ha : railCell x a b)
    (hv : u^2+railShift x*v^2 = if x%12 = 11 then -(x:ℤ) else x) :
    (b*u-a*v)*(b*u+a*v) =
      (x:ℤ) * (if x%12 = 11 then v^2-(b:ℤ)^2 else (b:ℤ)^2-v^2) := by
  have he := cell_signed_value ha
  split <;> rename_i h
  · rw [ite_eq_left h] at he hv
    linear_combination (b:ℤ)^2*hv - v^2*he
  rw [ite_eq_right h] at he hv
  linear_combination (b:ℤ)^2*hv - v^2*he

theorem opposite_split (ha : railCell x a b)
    (hv : u^2+railShift x*v^2 = if x%12 = 11 then -(x:ℤ) else x) :
    ∃ m n, x=m*n ∧ acrossShears a b m n u v := by
  have hh : (x:ℤ) ∣ (b*u-a*v)*(b*u+a*v) := ⟨_,opposite_product ha hv⟩
  rw [Int.natCast_dvd,Int.natAbs_mul,Nat.dvd_mul] at hh
  obtain ⟨m,n,h1,h2,h3⟩ := hh
  exact ⟨m,n,h3.symm,Int.natCast_dvd.mpr h1,Int.natCast_dvd.mpr h2⟩

theorem opposite_unit (hx : 0 < x) (ha : railCell x a b)
    (hu : x.Coprime (2*a*b)) (hf : x=m*n)
    (hv : u^2+railShift x*v^2 = if x%12 = 11 then -(x:ℤ) else x)
    (h1 : b*u-a*v = m*i) (h2 : b*u+a*v = n*j) :
    n.Coprime i.natAbs := by
  have he := opposite_product ha hv
  rw [h1,h2,show (m:ℤ)*i*(n*j) = x*(i*j) by rw [hf]; push_cast; ring] at he
  have hq := mul_left_cancel₀ (by exact_mod_cast hx.ne' : (x:ℤ) ≠ 0) he
  apply Nat.coprime_of_dvd
  intro p hp hn hi
  have ph := hu.of_dvd_left (hn.trans (hf ▸ dvd_mul_left n m : n ∣ x))
  obtain ⟨hpa,hpb⟩ := Nat.coprime_mul_iff_right.mp ph
  have hm : (p:ℤ) ∣ b*u-a*v := h1.symm ▸ dvd_mul_of_dvd_right (Int.natCast_dvd.mpr hi) _
  have ht : (p:ℤ) ∣ b*u+a*v :=
    h2.symm ▸ dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hn) _
  have h3 : (p:ℤ) ∣ (2*a:ℕ)*v := by
    push_cast
    convert dvd_sub ht hm using 1
    ring
  rw [Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_natCast] at h3
  have hvp := Int.natCast_dvd.mpr (hpa.dvd_of_dvd_mul_left h3)
  have h4 : (p:ℤ) ∣ (b:ℤ)^2 := by
    have hm' : (p:ℤ) ∣ i*j := dvd_mul_of_dvd_left (Int.natCast_dvd.mpr hi) _
    rw [hq] at hm'
    have hh := dvd_pow hvp (by norm_num : 2 ≠ 0)
    split at hm'
    · convert dvd_sub hh hm' using 1
      ring
    convert dvd_add hm' hh using 1
    ring
  exact (hp.coprime_iff_not_dvd.mp hpb)
    (hp.dvd_of_dvd_pow (show p ∣ b^2 by exact_mod_cast h4))

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

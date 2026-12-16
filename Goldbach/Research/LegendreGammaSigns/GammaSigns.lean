import Goldbach.Research.LegendreGammaSigns.AffineSlope
import Goldbach.Research.LegendreGammaCrossing.ReflectedSquares
import Goldbach.Research.LegendreGammaCrossing.NormReturn
import Goldbach.Research.LegendreGammaCrossing.NormWindow
import Topologies.PrimeModularSignatures
import Goldbach.Research.ShiftedGammaPrimeRails.ShiftedGammaPrimeRails

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Topologies.PrimeModularSignatures ShiftedGammaPrimeRailsAndGoldbachBridge
variable {p : ℕ}

theorem positive_shifts (hp : p.Prime) (hh : 3 < p) :
    (slopeHit 1 p ↔ p%4 = 1) ∧ (slopeHit 3 p ↔ p%3 = 1) := by
  have hm : p/2 ≤ p-1 := Nat.le_sub_one_of_lt (Nat.div_lt_self hp.pos (by norm_num))
  rw [←prime_dvd_gaussianGammaProd_iff hp hh hm,←prime_dvd_eisensteinGammaProd_iff hp hh hm]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rintro ⟨i,hi⟩
    rw [←affine_gaussian]
    exact norm_affine_return hp (a:=i) (b:=1) (by exact_mod_cast hp.not_dvd_one)
      (by simpa [normEntry] using hi)
  · intro hd
    obtain ⟨j,_,hj⟩ := ((Nat.prime_iff.mp hp).dvd_finsetProd_iff _).mp hd
    exact ⟨j,by exact_mod_cast hj⟩
  · rintro ⟨i,hi⟩
    rw [←affine_eisenstein]
    have hb : ¬(p:ℤ) ∣ 2 := by
      exact_mod_cast Nat.not_dvd_of_pos_of_lt (by norm_num : 0 < 2) (show 2 < p by linarith)
    exact norm_affine_return hp (a:=i-1) hb
      (by rw [show normEntry 1 (i-1) 2 = i^2+3 by unfold normEntry; ring]; exact hi)
  intro hd
  obtain ⟨j,_,hj⟩ := ((Nat.prime_iff.mp hp).dvd_finsetProd_iff _).mp hd
  have he : (p:ℤ) ∣ (j:ℤ)^2+j+1 := by exact_mod_cast hj
  refine ⟨2*j+1,?_⟩
  rw [show (2*(j:ℤ)+1)^2+3=4*(j^2+j+1) by ring]
  exact dvd_mul_of_dvd_right he 4

theorem sign_product {a b : ℤ} (ha : slopeHit a p) (hb : slopeHit b p) :
    slopeHit (-(a*b)) p := by
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  refine ⟨i*j,?_⟩
  rw [show (i*j)^2+-(a*b)=(i^2+a)*j^2-a*(j^2+b) by ring]
  exact dvd_sub (dvd_mul_of_dvd_left hi _) (dvd_mul_of_dvd_right hj _)

theorem reflected_shift (hp : p.Prime) (hh : 3 < p) :
    slopeHit (-3) p ↔ (p%4 = 1 ↔ p%3 = 1) := by
  obtain ⟨h1,h3⟩ := positive_shifts hp hh
  constructor
  · intro h
    refine ⟨fun h4 => h3.mp ?_,fun he => h1.mp ?_⟩
    · simpa using sign_product (h1.mpr h4) h
    obtain ⟨j,hj⟩ := sign_product (h3.mpr he) h
    have hb : ¬(p:ℤ) ∣ 3 := by exact_mod_cast Nat.not_dvd_of_pos_of_lt (by norm_num : 0 < 3) hh
    have ht : (p:ℤ) ∣ normEntry 0 j 3 := by
      rw [show normEntry 0 j 3=j^2+-(3*(-3)) by unfold normEntry; ring]
      exact hj
    have hd := norm_affine_return hp hb ht
    rw [affine_gaussian] at hd
    exact h1.mpr ((prime_dvd_gaussianGammaProd_iff hp hh
      (Nat.le_sub_one_of_lt (Nat.div_lt_self hp.pos (by norm_num)))).mp hd)
  intro he
  by_cases hm : p%4=1
  · simpa using sign_product (h1.mpr hm) (h3.mpr (he.mp hm))
  have h11 : p%12 = 11 := by
    have hu : 5 ≤ p := by
      have h4 : p ≠ 4 := fun h => (by norm_num : ¬ Nat.Prime 4) (h ▸ hp)
      exact Nat.succ_le_of_lt (lt_of_le_of_ne (show 4 ≤ p from hh) (Ne.symm h4))
    have hr := prime_mod_twelve_mem_unitRails hp hu
    have hf := mt he.mpr hm
    rw [←Nat.mod_mod_of_dvd p (by norm_num : 4 ∣ 12)] at hm
    rw [←Nat.mod_mod_of_dvd p (by norm_num : 3 ∣ 12)] at hf
    simp only [mod12UnitRailsFinset,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with ht|ht|ht|ht
    · exact False.elim (hm (by rw [ht]))
    · exact False.elim (hm (by rw [ht]))
    · exact False.elim (hf (by rw [ht]))
    exact ht
  obtain ⟨j,hj⟩ := inert_three_root hp h11
  have hd : Nat.ModEq p 3 (j^2) := (Nat.mod_eq_of_lt hh).trans hj.symm
  exact ⟨j,by simpa only [Nat.cast_pow,Nat.cast_ofNat,sub_eq_add_neg] using hd.dvd⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

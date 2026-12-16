import Goldbach.Research.LegendreGammaCrossing.InertForm
import Goldbach.Research.LegendreGammaCrossing.InertSingleton
import Goldbach.Research.LegendreGammaCrossing.ReciprocalNormGrid

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
variable {x a b d e : ℕ} {u v : ℤ}

theorem opposite_collapse (hi : b*u.natAbs = a*v.natAbs ∨ b*u.natAbs+a*v.natAbs = x) :
    (x:ℤ) ∣ b*u-a*v ∨ (x:ℤ) ∣ b*u+a*v := by
  have hz : (b:ℤ)*u.natAbs = a*(v.natAbs:ℤ) ∨
      (b:ℤ)*u.natAbs+a*(v.natAbs:ℤ) = x := by exact_mod_cast hi
  rcases Int.natAbs_eq u with hu | hu <;> rcases Int.natAbs_eq v with hv | hv <;>
    rcases hz with hh | hh
  · left; rw [show (b:ℤ)*u-a*v = 0 by rw [hu,hv,hh]; ring]; exact dvd_zero _
  · right; rw [hu,hv,hh]
  · right; rw [show (b:ℤ)*u+a*v = 0 by rw [hu,hv,mul_neg,hh]; ring]; exact dvd_zero _
  · left; rw [hu,hv,mul_neg,sub_neg_eq_add,hh]
  · right; rw [show (b:ℤ)*u+a*v = 0 by rw [hu,hv, mul_neg,hh]; ring]; exact dvd_zero _
  · left; rw [show (b:ℤ)*u-a*v = -↑x by rw [hu,hv,←hh]; ring]; exact dvd_neg.mpr (dvd_refl _)
  · left; rw [show (b:ℤ)*u-a*v = 0 by rw [hu,hv,mul_neg,mul_neg,hh]; ring]; exact dvd_zero _
  · right; rw [show (b:ℤ)*u+a*v = -↑x by rw [hu,hv,←hh]; ring]; exact dvd_neg.mpr (dvd_refl _)

theorem shear_no_return (hd : 1 < d) (hdx : d ∣ x) (hc : x.Coprime (2*a*b))
    (hb : ∀ t : ℕ, t ∣ u.natAbs → t ∣ v.natAbs → t ∣ b)
    (hm : (d:ℤ) ∣ b*u-a*v) (hp : (d:ℤ) ∣ b*u+a*v) : False := by
  have he := Nat.coprime_mul_iff_right.mp (hc.of_dvd_left hdx)
  have ht := (Nat.coprime_mul_iff_right.mp he.1).1.mul_right he.2
  have h1 : (d:ℤ) ∣ 2*b*u := by
    rw [show (2:ℤ)*b*u = (b*u+a*v)+(b*u-a*v) by ring]
    exact dvd_add hp hm
  have h2 : (d:ℤ) ∣ 2*a*v := by
    rw [show (2:ℤ)*a*v = (b*u+a*v)-(b*u-a*v) by ring]
    exact dvd_sub hp hm
  simp only [Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_natCast] at h1 h2
  have h3 := hb d (ht.dvd_of_dvd_mul_left h1) (he.1.dvd_of_dvd_mul_left h2)
  exact hd.ne' (Nat.eq_one_of_dvd_coprimes he.2 (dvd_refl _) h3)

/-- Every proper split, including a repeated source, forces a different
cell on the same physical address. -/
theorem split_forces_second (hr : x%12 = 11) (ha : inertCell x a b)
    (hc : x.Coprime (2*a*b)) (hd : 1 < d) (he : 1 < e) (hf : x = d*e) :
    ∃ c f, inertCell x c f ∧ (c ≠ a ∨ f ≠ b) := by
  have hx : x.sqrt^2 < x := by
    apply lt_of_le_of_ne (Nat.sqrt_le' x)
    intro h
    have ht : x%3 = 2 := by rw [←Nat.mod_mod_of_dvd x (by norm_num : 3 ∣ 12),hr]
    have hm := Nat.mod_lt x.sqrt (by norm_num : 0 < 3)
    rw [←h,Nat.pow_mod] at ht
    interval_cases x.sqrt%3 <;> norm_num at ht
  obtain ⟨u,v,hn,hu,hv,hm,hp⟩ := opposite_norm_grid a b (Nat.one_le_of_lt hd)
    (Nat.one_le_of_lt he) (hf.symm.trans_lt (Nat.lt_succ_sqrt' x))
  have hu' := (Nat.pow_le_pow_left hu 2).trans_lt hx
  have hv' := (Nat.pow_le_pow_left hv 2).trans_lt hx
  have hg := norm_grid_value hr ha hf (Nat.coprime_mul_iff_right.mp hc).2 hm hp hn hu' hv'
  by_contra! h
  obtain ⟨hi,hb⟩ := reduce_same_cell hr h hu' hg
  have hdx : d ∣ x := ⟨e,hf⟩
  have hex : e ∣ x := ⟨d,hf.trans (mul_comm ..)⟩
  rcases opposite_collapse hi with h1|h1
  · exact shear_no_return he hex hc hb ((Int.natCast_dvd_natCast.mpr hex).trans h1) hp
  · exact shear_no_return hd hdx hc hb hm ((Int.natCast_dvd_natCast.mpr hdx).trans h1)

theorem inert_singleton_iff (hr : x%12 = 11) : inertSingleton x ↔ x.Prime := by
  refine ⟨?_,fun hp => inert_prime_singleton hp hr⟩
  rintro ⟨a,b,ha,hc,hu⟩
  by_contra hn
  have hx : 11 ≤ x := hr ▸ Nat.mod_le x 12
  obtain ⟨d,⟨e,hf⟩,hd,ht⟩ := Nat.exists_dvd_of_not_prime2 (by linarith : 2 ≤ x) hn
  have he : 1 < e := lt_of_not_ge fun h => ht.not_ge (hf.trans_le
    ((Nat.mul_le_mul_left d h).trans (by simp)))
  obtain ⟨c,f,hk,hdiff⟩ := split_forces_second hr ha hc hd he hf
  exact hdiff.elim (fun h => h (hu c f hk).1) (fun h => h (hu c f hk).2)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

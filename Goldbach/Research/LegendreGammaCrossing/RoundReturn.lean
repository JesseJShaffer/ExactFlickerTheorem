import Goldbach.Research.LegendreGammaCrossing.RoundCells
import Goldbach.Research.LegendreGammaCrossing.RoundSingleton
import Goldbach.Research.LegendreGammaCrossing.InertReturn
import Goldbach.Research.LegendreGammaCrossing.ReciprocalNormGrid

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
variable {x k a b d e : ℕ} {u v : ℤ}

theorem round_grid_value (hh : roundCell k x a b) (hf : x = d*e) (hc : x.Coprime b)
    (hm : (d:ℤ) ∣ b*u-a*v) (hp : (e:ℤ) ∣ b*u+a*v) :
    x ∣ u.natAbs^2+k*v.natAbs^2 := by
  have he : (a:ℤ)^2+k*b^2 = x := by exact_mod_cast hh.2.2.1
  have ht : (x:ℤ) ∣ (b*u-a*v)*(b*u+a*v) := by
    rw [hf,Nat.cast_mul]
    exact mul_dvd_mul hm hp
  have h1 : (x:ℤ) ∣ b^2*(u^2+k*v^2) := by
    rw [show (b:ℤ)^2*(u^2+k*v^2) = (b*u-a*v)*(b*u+a*v)+x*v^2 by
      linear_combination v^2*he]
    exact dvd_add ht (dvd_mul_right _ _)
  apply (hc.pow_right 2).dvd_of_dvd_mul_left
  rw [← Int.natCast_dvd_natCast]
  simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Int.natAbs_sq] using h1

theorem round_collapse {c f : ℕ} (hr : roundRoute k x) (hn : ∀ t, t*t ≠ x)
    (hu : ∀ i j, roundCell k x i j → i = a ∧ j = b)
    (hz : 0 < c+f) (hc : c^2 < x) (hh : f^2 < x) (ht : x ∣ c^2+k*f^2) :
    (b*c = a*f ∨ b*c+a*f = x) ∧ ∀ t : ℕ, t ∣ c → t ∣ f → t ∣ b := by
  rcases round_reduce hr hn hz hc hh ht with h | ⟨rfl,h⟩ | ⟨rfl,i,rfl,h⟩
  · obtain ⟨rfl,rfl⟩ := hu _ _ h
    exact ⟨Or.inl (mul_comm _ _),fun _ _ ht => ht⟩
  · obtain ⟨rfl,rfl⟩ := hu _ _ h
    exact ⟨Or.inr (by nlinarith only [h.2.2.1]),fun _ ht _ => ht⟩
  · obtain ⟨rfl,rfl⟩ := hu _ _ h
    refine ⟨Or.inr (by nlinarith only [h.2.2.1]),?_⟩
    intro t h1 h2
    have h3 : x%3 = 1 := by
      rcases hr with ⟨hz,_⟩ | ⟨_,h⟩
      · contradiction
      rw [← Nat.mod_mod_of_dvd x (by norm_num : 3 ∣ 12),h]
    have hd : ¬3 ∣ f := by
      intro hd
      have hw : 3 ∣ x := h.2.2.1 ▸ dvd_add (dvd_pow hd (by norm_num : 2 ≠ 0)) (dvd_mul_right 3 _)
      rw [Nat.mod_eq_zero_of_dvd hw] at h3
      contradiction
    exact ((Nat.prime_three.coprime_iff_not_dvd.mpr
      (fun hz => hd (hz.trans h2))).symm).dvd_of_dvd_mul_left h1

theorem round_split_forces_second (hr : roundRoute k x) (hn : ∀ t, t*t ≠ x)
    (ha : roundCell k x a b) (hc : x.Coprime (2*a*b))
    (hd : 1 < d) (he : 1 < e) (hf : x = d*e) :
    ∃ c f, roundCell k x c f ∧ (c ≠ a ∨ f ≠ b) := by
  have hx := lt_of_le_of_ne (Nat.sqrt_le' x) (by simpa only [sq] using hn x.sqrt)
  obtain ⟨u,v,h0,hu,hv,hm,hp⟩ := opposite_norm_grid a b (Nat.one_le_of_lt hd)
    (Nat.one_le_of_lt he) (hf.symm.trans_lt (Nat.lt_succ_sqrt' x))
  have hu' := (Nat.pow_le_pow_left hu 2).trans_lt hx
  have hv' := (Nat.pow_le_pow_left hv 2).trans_lt hx
  have hg := round_grid_value ha hf (Nat.coprime_mul_iff_right.mp hc).2 hm hp
  have hz : 0 < u.natAbs+v.natAbs := Nat.pos_of_ne_zero fun h =>
    h0 (Prod.ext (Int.natAbs_eq_zero.mp (Nat.add_eq_zero_iff.mp h).1)
      (Int.natAbs_eq_zero.mp (Nat.add_eq_zero_iff.mp h).2))
  by_contra! h
  obtain ⟨hi,hb⟩ := round_collapse hr hn h hz hu' hv' hg
  have hdx : d ∣ x := ⟨e,hf⟩
  have hex : e ∣ x := ⟨d,hf.trans (mul_comm ..)⟩
  rcases opposite_collapse hi with h1|h1
  · exact shear_no_return he hex hc hb ((Int.natCast_dvd_natCast.mpr hex).trans h1) hp
  · exact shear_no_return hd hdx hc hb hm ((Int.natCast_dvd_natCast.mpr hdx).trans h1)

theorem round_singleton_iff (hr : roundRoute k x) (hn : ∀ t, t*t ≠ x) (h3 : 3 < x) :
    roundSingleton k x ↔ x.Prime := by
  refine ⟨?_,fun hp => round_prime_singleton hp h3 hr hn⟩
  rintro ⟨a,b,ha,hc,hu⟩
  by_contra np
  obtain ⟨d,⟨e,hf⟩,hd,ht⟩ := Nat.exists_dvd_of_not_prime2 (by linarith : 2 ≤ x) np
  have he : 1 < e := lt_of_not_ge fun h => ht.not_ge (hf.trans_le
    ((Nat.mul_le_mul_left d h).trans (by simp)))
  obtain ⟨c,f,hk,hdiff⟩ := round_split_forces_second hr hn ha hc hd he hf
  exact hdiff.elim (fun h => h (hu c f hk).1) (fun h => h (hu c f hk).2)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

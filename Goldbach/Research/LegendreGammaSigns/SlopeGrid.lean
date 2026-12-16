import Goldbach.Research.LegendreGammaCrossing.ReciprocalNormGrid
import Goldbach.Research.LegendreGammaSigns.AffineSlope
import Goldbach.Research.LegendreGammaSigns.RailContent
import Goldbach.Research.LegendreGammaCrossing.RailCells

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
variable {N x a b : ℕ} {k : ℤ}

theorem slope_grid (h : slopeHit k x) (hl : N*N < x) (hu : x < (N+1)^2) :
    ∃ u v : ℤ, (u,v) ≠ (0,0) ∧ u.natAbs^2 < x ∧ v.natAbs^2 < x ∧
      (x:ℤ) ∣ u^2+k*v^2 ∧
      ∀ p : ℕ, p ∣ u.natAbs → p ∣ v.natAbs → (x:ℤ)*p ∣ u^2+k*v^2 := by
  obtain ⟨i,hi⟩ := h
  let j := i.natAbs
  have hj : (x:ℤ) ∣ (j:ℤ)^2+k := by rwa [show (j:ℤ)^2=i^2 from Int.natAbs_sq _]
  obtain ⟨u,v,h0,h1,h2,h3,_⟩ := opposite_norm_grid j 1 (Nat.zero_lt_of_lt hl)
    (by norm_num : 0 < (1:ℕ)) (by simpa only [mul_one] using hu : x*1 < (N+1)^2)
  have he : u^2+k*v^2 = (u-j*v)*(u+j*v)+(j^2+k)*v^2 := by ring
  simp only [Nat.cast_one,one_mul] at h3
  rw [←sq] at hl
  refine ⟨u,v,h0,(Nat.pow_le_pow_left h1 2).trans_lt hl,
    (Nat.pow_le_pow_left h2 2).trans_lt hl,?_,?_⟩
  · rw [he]
    exact dvd_add (dvd_mul_of_dvd_left h3 _) (dvd_mul_of_dvd_left hj _)
  intro p hpu hpv
  rw [←Int.natCast_dvd] at hpu hpv
  rw [he]
  exact dvd_add (mul_dvd_mul h3 (dvd_add hpu (dvd_mul_of_dvd_right hpv _)))
    (mul_dvd_mul hj (dvd_pow hpv (by norm_num : 2 ≠ 0)))

theorem slope_unit {u v : ℤ} (hx : 0 < x) (hc : x.Coprime 6)
    (hr : railCell x a b)
    (h : ∀ p : ℕ, p ∣ u.natAbs → p ∣ v.natAbs → (x:ℤ)*p ∣ u^2+k*v^2)
    (hd : ∀ p : ℕ, p ∣ a → p ∣ b → p ∣ u.natAbs ∧ p ∣ v.natAbs)
    (he : u^2+k*v^2 = x ∨ u^2+k*v^2 = (x:ℤ)*3 ∨ u^2+k*v^2 = -(x:ℤ)) :
    x.Coprime (2*a*b) := by
  apply Nat.coprime_of_dvd
  intro p hp hi hm
  obtain ⟨ha,hb⟩ := rail_common_source hr hc hp hi hm
  obtain ⟨hu,hv⟩ := hd p ha hb
  have ht := h p hu hv
  have h3 : (x:ℤ)*p ∣ (x:ℤ)*3 := by
    rcases he with he|he|he <;> rw [he] at ht
    · exact dvd_mul_of_dvd_left ht _
    · exact ht
    exact dvd_mul_of_dvd_left (dvd_neg.mp ht) _
  have hx' : (x:ℤ) ≠ 0 := by exact_mod_cast hx.ne'
  have hd3 : p ∣ 3 := by exact_mod_cast (Int.mul_dvd_mul_iff_left hx').mp h3
  exact hp.coprime_iff_not_dvd.mp (hc.of_dvd_left hi) (hd3.trans (by norm_num))

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

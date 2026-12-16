import WaveRungPacking
import WaveUnitPromotion

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
variable {d e r W c : ℕ} {D : Finset ℕ}

theorem wave_shared_lcm (h : d.gcd e = r) (hr : 0 < r) :
    d.lcm e = r * (d/r) * (e/r) := by
  have hd : r ∣ d := h ▸ Nat.gcd_dvd_left d e
  have he : r ∣ e := h ▸ Nat.gcd_dvd_right d e
  apply Nat.eq_of_mul_eq_mul_left hr
  rw [← h,Nat.gcd_mul_lcm,h,Nat.mul_div_cancel' hd,mul_left_comm,Nat.mul_div_cancel' he]

theorem wave_shared_unit (hd : d ∈ waveUnits W c) (hr : r ∣ d) :
    d/r ∈ waveUnits W (c/r) := by
  obtain ⟨hi,hc⟩ := mem_filter.mp hd
  obtain ⟨h1,h2⟩ := mem_Icc.mp hi
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h1 hr) (Nat.pos_of_dvd_of_pos hr h1),
    Nat.div_le_div_right h2⟩,hc.of_dvd_left (Nat.div_dvd_of_dvd hr)⟩

theorem wave_lcm_rung_price (hd : 0 < d) (he : 0 < e) (h : d.gcd e = r) :
    ((d.lcm e).sqrt:ℚ)/d.lcm e ≤
      (1/(r.sqrt:ℚ)) * (1/(d/r).sqrt) * (1/(e/r).sqrt) := by
  have hr : 0 < r := h ▸ Nat.gcd_pos_of_pos_left e hd
  have hx := Nat.lcm_pos hd he
  have hp : 0 < d/r := Nat.div_pos (Nat.le_of_dvd hd (h ▸ Nat.gcd_dvd_left d e)) hr
  have hq : 0 < e/r := Nat.div_pos (Nat.le_of_dvd he (h ▸ Nat.gcd_dvd_right d e)) hr
  have hb : r.sqrt * (d/r).sqrt * (e/r).sqrt ≤ (d.lcm e).sqrt := by
    rw [wave_shared_lcm h hr,Nat.le_sqrt,mul_mul_mul_comm,mul_mul_mul_comm r.sqrt]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.sqrt_le _) (Nat.sqrt_le _)) (Nat.sqrt_le _)
  rw [div_mul_div_comm,div_mul_div_comm,one_mul,one_mul,div_le_div_iff₀
    (Nat.cast_pos.mpr hx) (by exact_mod_cast Nat.mul_pos (Nat.mul_pos (Nat.sqrt_pos.mpr hr) (Nat.sqrt_pos.mpr hp)) (Nat.sqrt_pos.mpr hq)),
    one_mul]
  exact_mod_cast (Nat.mul_le_mul_left _ hb).trans (Nat.sqrt_le (d.lcm e))

theorem wave_gcd_strip (hw : 6 ∣ W) (hs : D ⊆ waveUnits W c) (hr : 0 < r) :
    ∑ v ∈ (D ×ˢ D).filter (fun v => v.1.gcd v.2 = r),
      ((v.1.lcm v.2).sqrt:ℚ)/v.1.lcm v.2 ≤ (c:ℚ)*(1/(r*r.sqrt)) := by
  let T := waveUnits W (c/r)
  let S := (D ×ˢ D).filter (fun v => v.1.gcd v.2 = r)
  have hdiv (v : ℕ × ℕ) (hv : v ∈ S) : r ∣ v.1 ∧ r ∣ v.2 :=
    (mem_filter.mp hv).2 ▸ ⟨Nat.gcd_dvd_left _ _,Nat.gcd_dvd_right _ _⟩
  calc
    _ ≤ ∑ u ∈ T ×ˢ T, (1/(r.sqrt:ℚ)) * (1/u.1.sqrt) * (1/u.2.sqrt) := by
      apply sum_le_sum_of_injOn (fun v => (v.1/r,v.2/r))
      · intro x hx y hy h
        obtain ⟨h1,h2⟩ := Prod.mk.inj h
        exact Prod.ext ((Nat.mul_div_cancel' (hdiv x hx).1).symm.trans
          ((congrArg (r*·) h1).trans (Nat.mul_div_cancel' (hdiv y hy).1)))
          ((Nat.mul_div_cancel' (hdiv x hx).2).symm.trans
          ((congrArg (r*·) h2).trans (Nat.mul_div_cancel' (hdiv y hy).2)))
      · rintro v hv
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
        obtain ⟨hd,he⟩ := mem_product.mp (mem_filter.mp hx).1
        exact mem_product.mpr ⟨wave_shared_unit (hs hd) (hdiv x hx).1,
          wave_shared_unit (hs he) (hdiv x hx).2⟩
      · intro v hv
        obtain ⟨hd,he⟩ := mem_product.mp (mem_filter.mp hv).1
        exact wave_lcm_rung_price (mem_Icc.mp (mem_filter.mp (hs hd)).1).1
          (mem_Icc.mp (mem_filter.mp (hs he)).1).1 (mem_filter.mp hv).2
      · intros; positivity
    _ = (1/(r.sqrt:ℚ)) * (∑ i ∈ T, (1:ℚ)/i.sqrt)^2 := by
      rw [sum_product,pow_two,← mul_assoc,mul_sum T (fun i => (1:ℚ)/i.sqrt) (1/(r.sqrt:ℚ)),sum_mul]
      exact sum_congr rfl fun i _ => (mul_sum T (fun j => (1:ℚ)/j.sqrt) ((1:ℚ)/r.sqrt*(1/i.sqrt))).symm
    _ ≤ (1/(r.sqrt:ℚ)) * (c/r:ℕ) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have h := pow_le_pow_left₀ (by exact sum_nonneg (fun i _ => by positivity))
        (wave_rung_sum hw (c/r)) 2
      exact h.trans (by rw [pow_two]; exact_mod_cast Nat.sqrt_le (c/r))
    _ ≤ _ := by
      have h : ((c/r:ℕ):ℚ) ≤ (c:ℚ)/r :=
        (le_div_iff₀ (Nat.cast_pos.mpr hr)).mpr (by exact_mod_cast Nat.div_mul_le_self c r)
      exact (mul_le_mul_of_nonneg_left h (show 0 ≤ (1:ℚ)/r.sqrt by positivity)).trans_eq
        (by rw [div_mul_div_comm]; ring)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

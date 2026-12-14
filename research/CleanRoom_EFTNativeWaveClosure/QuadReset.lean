module

public import QuadSlope

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



open PrimePulseGenerator.PrimePulseGeneratorSource (bPulse bPulse_eq_one_iff_dvd
  bPulse_eq_zero_iff_not_dvd)

def quadReset (d k x : ℕ) : ℚ :=
  ↑(bPulse d x 0) - (257/256)*(k:ℚ)*↑(bPulse (d*k) x 0)

theorem quad_reset_bill {N d k : ℕ} (hd : 0<d) (hk : 0<k) (hk' : k ≤ 4)
    (he : 64*d ≤ N) (L : ℕ) :
    phaseTriangle L N (quadReset d k) ≤ 0 := by
  let f (a x : ℕ) := (a:ℚ)*↑(bPulse a x 0)
  have hw : (d:ℚ)*phaseTriangle L N (quadReset d k) =
      phaseTriangle L N (f d) - 257/256*phaseTriangle L N (f (d*k)) := by
    simp only [phaseTriangle,quadReset,f,Finset.mul_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.cast_mul]
    ring
  have h1 : phaseTriangle L N (f d)-(N:ℚ)^2 ≤ (d:ℚ)^2/4 :=
    (abs_le.mp (phase_triangle_pulse_bound hd L N)).2
  have h2 : -((↑(d*k:ℕ):ℚ)^2/4) ≤ phaseTriangle L N (f (d*k))-(N:ℚ)^2 :=
    (abs_le.mp (phase_triangle_pulse_bound (Nat.mul_pos hd hk) L N)).1
  have h3 : (↑(d*k:ℕ):ℚ) ≤ (d:ℚ)*4 := by exact_mod_cast Nat.mul_le_mul_left d hk'
  have h4 : (64:ℚ)*d ≤ N := by exact_mod_cast he
  apply le_of_mul_le_mul_left _ (show 0 < (d:ℚ) by positivity)
  rw [mul_zero,hw]
  linarith only [h1,h2,pow_le_pow_left₀ (by positivity) h3 2,
    pow_le_pow_left₀ (by positivity) h4 2,sq_nonneg (d:ℚ)]

theorem quad_reset_off {x d : ℕ} (hd : 0<d) (hx : 0<x) (he : ¬ d ∣ x)
    (k : ℕ) (hk : 0<k) : quadReset d k x = 0 := by
  have ht : 1 ≤ x+0 := hx
  have hf : ¬ d*k ∣ x := fun h => he ((dvd_mul_right d k).trans h)
  rw [quadReset,(bPulse_eq_zero_iff_not_dvd hd ht).mpr he,
    (bPulse_eq_zero_iff_not_dvd (Nat.mul_pos hd hk) ht).mpr hf]
  norm_num

theorem quad_reset_on {x d k : ℕ} (hd : 0<d) (hk : 0<k) (hx : 0<x)
    (he : d ∣ x) (hf : ¬d*k ∣ x) : quadReset d k x = 1 := by
  have ht : 1 ≤ x+0 := hx
  rw [quadReset,(bPulse_eq_one_iff_dvd hd ht).mpr he,
    (bPulse_eq_zero_iff_not_dvd (Nat.mul_pos hd hk) ht).mpr hf]
  norm_num


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

module

public import LiftedRay

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section


open PrimePulseGenerator.PrimePulseGeneratorSource (bPulse)

theorem lifted_centered {q r : ℕ} (hq : 0 < q) (hr : 0 < r) (L N : ℕ) :
    |phaseTriangle L N (liftedRay q r) - (if r=1 then (N:ℚ)^2 else 0)| ≤
      ∑ t ∈ r.primeFactors.powerset,(↑(q*rayProduct t):ℚ)^2/4 := by
  let T := r.primeFactors.powerset
  let s (t : Finset ℕ) := (-1:ℚ)^t.card
  let P (t : Finset ℕ) (x : ℕ) := (↑(q*rayProduct t):ℚ)*↑(bPulse (q*rayProduct t) x 0)
  have hzero : (∑ t ∈ T,s t*(N:ℚ)^2) = if r=1 then (N:ℚ)^2 else 0 := by
    by_cases h : r=1
    · subst r
      simp [T,s]
    have hp := Nat.minFac_prime h
    have hh : r.primeFactors.Nonempty := ⟨r.minFac,
      (Nat.mem_primeFactors_of_ne_zero hr.ne').mpr ⟨hp,Nat.minFac_dvd _⟩⟩
    rw [ite_eq_right h]
    exact shadow_constant_zero hh _
  have he : phaseTriangle L N (liftedRay q r) =
      phaseTriangle L N (fun x => ∑ t ∈ T,s t*P t x) := by
    unfold phaseTriangle
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    exact lifted_ray_expansion hq hr (Nat.succ_pos _)
  rw [he,triangle_exchange,← hzero,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t ht => ?_)
  rw [← mul_sub,abs_mul,show |s t|=1 by simp [s,abs_pow],one_mul]
  exact phase_triangle_pulse_bound (Nat.mul_pos hq (ray_product_label hr ht).2.1) L N


def liftedTaper (h B q x : ℕ) : ℚ :=
  ∑ r ∈ Finset.Icc 1 h, taperedWeight h B r * liftedRay q r x

theorem lifted_row (h B q x : ℕ) :
    liftedTaper h B q x = if q ∣ x then (q:ℚ)*taperedShadow h B (x/q) else 0 := by
  by_cases he : q ∣ x
  · simp only [liftedTaper,liftedRay,he,ite_true,taperedShadow,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp [liftedTaper,liftedRay,he]


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

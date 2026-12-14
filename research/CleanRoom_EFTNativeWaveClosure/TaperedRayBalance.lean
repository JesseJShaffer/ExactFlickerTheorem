module

public import TaperedDivisorMass

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section


open PrimePulseGenerator.PrimePulseGeneratorSource (bPulse)

/-- Each subset of the conductor labels transmits its own divisor amplitude. -/
def placedRay (r x : ℕ) : ℚ :=
  shadowDivisorWeight r.primeFactors (fun d => (d:ℚ)*↑(bPulse d x 0))

theorem triangle_exchange {α : Type} (L N : ℕ) (F : Finset α)
    (w : α → ℚ) (f : α → ℕ → ℚ) :
    phaseTriangle L N (fun x => ∑ t ∈ F,w t*f t x) =
    ∑ t ∈ F, w t*phaseTriangle L N (f t) := by
  unfold phaseTriangle
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := F)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]

theorem placed_ray_unit (x : ℕ) (hx : 0 < x) : placedRay 1 x = 1 := by
  have h : bPulse 1 x 0 = 1 :=
    (PrimePulseGenerator.PrimePulseGeneratorSource.bPulse_eq_one_iff_dvd (by norm_num)
      (show 1 ≤ x+0 by linarith)).mpr (one_dvd _)
  simp [placedRay,shadowDivisorWeight,h]

theorem placed_ray_balance {r : ℕ} (hr : 0 < r) (L N : ℕ) :
    |phaseTriangle L N (placedRay r) - (if r=1 then (N:ℚ)^2 else 0)| ≤ (r:ℚ)^2/2 := by
  let T := r.primeFactors.powerset
  let s (t : Finset ℕ) := (-1:ℚ)^t.card
  let P (t : Finset ℕ) (x : ℕ) := (rayProduct t:ℚ)*↑(bPulse (rayProduct t) x 0)
  have hzero : (∑ t ∈ T,s t*(N:ℚ)^2) = if r=1 then (N:ℚ)^2 else 0 := by
    by_cases h : r=1
    · subst r
      simp [T,s]
    have hp := Nat.minFac_prime h
    have hh : r.primeFactors.Nonempty := ⟨r.minFac,
      (Nat.mem_primeFactors_of_ne_zero hr.ne').mpr ⟨hp,Nat.minFac_dvd _⟩⟩
    rw [ite_eq_right h]
    exact shadow_constant_zero hh _
  change |phaseTriangle L N (fun x => ∑ t ∈ T,s t*P t x) - _| ≤ _
  rw [triangle_exchange,← hzero,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ t ∈ T, (rayProduct t:ℚ)^2/4 := by
      refine Finset.sum_le_sum fun t ht => ?_
      rw [← mul_sub,abs_mul]
      have h : |s t| = 1 := by simp [s,abs_pow]
      rw [h,one_mul]
      exact phase_triangle_pulse_bound (ray_product_label hr ht).2.1 L N
    _ ≤ (r:ℚ)^2/2 := by
      rw [← Finset.sum_div]
      have h := ray_square_mass hr
      change (∑ t ∈ T, (rayProduct t:ℚ)^2)/4 ≤ _
      linarith only [show (∑ t ∈ T, (rayProduct t:ℚ)^2) ≤ 2*(r:ℚ)^2 from h]

/-- Exact second moment for the triangular taper. -/
theorem taper_total_cost (n : ℕ) :
    (∑ r ∈ Finset.Icc 1 n, (r:ℚ)*(n-r:ℚ)) =
    (n:ℚ)*((n:ℚ)^2-1)/6 := by
  have hs (m : ℕ) : (∑ r ∈ Finset.Icc 1 m,(r:ℚ))=(m:ℚ)*(m+1)/2 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [taper_icc_next,Finset.sum_insert (by simp),ih]
      push_cast
      ring
  induction n with
  | zero => simp
  | succ n ih =>
    rw [taper_icc_next,Finset.sum_insert (by simp),sub_self,mul_zero,zero_add]
    have he (r : ℕ) : (r:ℚ)*((↑(n+1):ℚ)-r) = (r:ℚ)*(n-r:ℚ)+r := by
      push_cast
      ring
    simp_rw [he]
    rw [Finset.sum_add_distrib,ih,hs]
    push_cast
    ring

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

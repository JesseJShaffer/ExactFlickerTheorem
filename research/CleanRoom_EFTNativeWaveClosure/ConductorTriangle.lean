module

public import ConductorExchange

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



open PrimePulseGenerator.PrimePulseGeneratorSource (bPulse)

theorem conductor_exchange_total (N B : ℕ) :
    (∑ r ∈ Finset.Icc 1 N,∑ t ∈ r.primeFactors.powerset,
      taperedWeight N B r * (rayProduct t:ℚ)^2) ≤ B*conductorBudget N := by
  unfold conductorBudget
  simp only [Finset.mul_sum]
  rw [Finset.sum_sigma',Finset.sum_sigma']
  refine Finset.sum_le_sum_of_injOn sourceRayImage (source_ray_injective N)
    (source_ray_lands N) ?_ ?_
  · intro a ha
    obtain ⟨hr,hs⟩ := Finset.mem_sigma.mp ha
    exact source_ray_price B hr hs
  intro a ha _
  obtain ⟨hk,hd⟩ := Finset.mem_sigma.mp ha
  exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by positivity)
    (conductor_cell_pos (Finset.mem_Icc.mp hk).1 (Finset.mem_filter.mp hd).1))

theorem conductor_centered {r : ℕ} (hr : 0 < r) (L N : ℕ) :
    |phaseTriangle L N (placedRay r) - (if r=1 then (N:ℚ)^2 else 0)| ≤
      ∑ t ∈ r.primeFactors.powerset,(rayProduct t:ℚ)^2/4 := by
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
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t ht => ?_)
  rw [← mul_sub,abs_mul,show |s t|=1 by simp [s,abs_pow],one_mul]
  exact phase_triangle_pulse_bound (ray_product_label hr ht).2.1 L N

theorem conductor_triangle_error {N : ℕ} (hn : 2 ≤ N) (L B : ℕ) :
    864*|phaseTriangle L N (taperedShadow N B) - (B:ℚ)*(N-1:ℚ)*(N:ℚ)^2| ≤
      (B:ℚ)*(29*(N:ℚ)^3+468*(N:ℚ)^2) := by
  have he : (∑ r ∈ Finset.Icc 1 N, taperedWeight N B r *
      (if r=1 then (N:ℚ)^2 else 0)) = (B:ℚ)*(N-1:ℚ)*(N:ℚ)^2 := by
    rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_Icc.mpr ⟨le_rfl,by linarith⟩)]
    · rw [tapered_weight_first,ite_eq_left rfl]
    · intro r _ h
      rw [ite_eq_right h,mul_zero]
  unfold taperedShadow
  rw [triangle_exchange,← he,← Finset.sum_sub_distrib]
  have hm : ∀ r ∈ Finset.Icc 1 N,
      4*|taperedWeight N B r*phaseTriangle L N (placedRay r) -
          taperedWeight N B r*(if r=1 then (N:ℚ)^2 else 0)| ≤
      ∑ t ∈ r.primeFactors.powerset,taperedWeight N B r*(rayProduct t:ℚ)^2 := by
    intro r hr
    have hw := (tapered_weight_bounds B hr).1
    have hu := conductor_centered (Finset.mem_Icc.mp hr).1 L N
    rw [← Finset.sum_div] at hu
    rw [← mul_sub,abs_mul,abs_of_nonneg hw,← Finset.mul_sum]
    linarith only [mul_le_mul_of_nonneg_left hu hw]
  have hu := Finset.sum_le_sum hm
  rw [← Finset.mul_sum] at hu
  have htotal := (hu.trans (conductor_exchange_total N B))
  have hg := mul_le_mul_of_nonneg_left (conductor_grid_total hn) (Nat.cast_nonneg (α:=ℚ) B)
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)) ?_
  linarith only [htotal,hg]


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

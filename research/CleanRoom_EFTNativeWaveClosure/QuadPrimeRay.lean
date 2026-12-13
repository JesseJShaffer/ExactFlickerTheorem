module

public import QuadLower

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



open PrimePulseGenerator.PrimePulseGeneratorSource (bPulse)

def quadSmallRay (h q x : ℕ) : ℚ :=
  ∑ p ∈ rungPrimes h,slotBond h p 1/p *
    ((↑(q*p:ℕ):ℚ)*↑(bPulse (q*p) x 0))

theorem quad_small_price {h q N : ℕ} (hq : 0 < q) (hh : 0 < h) (hn : 64*(q*h) ≤ N)
    (L : ℕ) :
    15/16*(slotH h-5)*(N:ℚ)^2 ≤ phaseTriangle L N (quadSmallRay h q) := by
  have he : phaseTriangle L N (quadSmallRay h q) =
      ∑ p ∈ rungPrimes h, slotBond h p 1/p *
      phaseTriangle L N (fun x => (↑(q*p:ℕ):ℚ)*↑(bPulse (q*p) x 0)) :=
    by
      unfold phaseTriangle quadSmallRay
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm (s := rungPrimes h)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
  rw [he]
  refine le_trans (b:=15/16*quadPrimeMass h h*(N:ℚ)^2) ?_ ?_
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (quad_prime_mass hh le_rfl)
      (by norm_num)) (by positivity)
  unfold quadPrimeMass
  rw [Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_le_sum fun p hp => ?_
  obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hp
  have hu : (64:ℚ)*((q*p:ℕ):ℚ) ≤ N := by
    exact_mod_cast (Nat.mul_le_mul_left 64 (Nat.mul_le_mul_left q (Finset.mem_Icc.mp ha).2)).trans hn
  have hw := (abs_le.mp (phase_triangle_pulse_bound (Nat.mul_pos hq hb.pos) L N)).1
  rw [mul_comm (15/16:ℚ),mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (dual_bond_pos hh hb.pos
    (show 0<1 by norm_num)) (by positivity))
  linarith only [hw,pow_le_pow_left₀ (by positivity) hu 2,sq_nonneg (N:ℚ)]

theorem quad_small_at {q x : ℕ} (hq : 0 < q) (hx : 0 < x) (h : ℕ) :
    quadSmallRay h q x =
      if q ∣ x then (q:ℚ)*∑ p ∈ rungPrimes h,
        slotBond h p 1*(↑(bPulse p (x/q) 0):ℚ) else 0 := by
  rw [quadSmallRay]
  split
  · rename_i hd
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hv := (Finset.mem_filter.mp hp).2.pos
    rw [← lifted_pulse hq hv hx,ite_eq_left hd,Nat.cast_mul]
    field_simp
  rename_i hd
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [← lifted_pulse hq (Finset.mem_filter.mp hp).2.pos hx,ite_eq_right hd]
  simp


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

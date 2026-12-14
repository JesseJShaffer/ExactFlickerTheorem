module

public import TaperedRayBalance

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section


/-- The integer scale B may be chosen independently on every shell. -/
def taperedWeight (N B r : ℕ) : ℚ :=
  ((↑(B*N/r) : ℚ) - B)

def taperedShadow (N B x : ℕ) : ℚ :=
  ∑ r ∈ Finset.Icc 1 N, taperedWeight N B r * placedRay r x

def taperedMass (N B : ℕ) : ℚ :=
  ∑ r ∈ Finset.Icc 1 N, taperedWeight N B r

theorem tapered_weight_bounds (B : ℕ) {N r : ℕ} (hr : r ∈ Finset.Icc 1 N) :
    0 ≤ taperedWeight N B r ∧
    taperedWeight N B r * r ≤ (B:ℚ)*(N-r:ℚ) := by
  obtain ⟨hp,hu⟩ := Finset.mem_Icc.mp hr
  have hg : B ≤ B*N/r := (Nat.le_div_iff_mul_le hp).mpr (Nat.mul_le_mul_left B hu)
  have hl : (↑(B*N/r):ℚ)*r ≤ (B:ℚ)*N := by exact_mod_cast Nat.div_mul_le_self (B*N) r
  unfold taperedWeight
  exact ⟨sub_nonneg.mpr (by exact_mod_cast hg),by linarith only [hl]⟩

theorem tapered_weight_first (N B : ℕ) :
    taperedWeight N B 1 = (B:ℚ)*((N:ℚ)-1) := by
  unfold taperedWeight
  simp only [Nat.div_one,Nat.cast_mul]
  ring

theorem tapered_mass_pos {N B : ℕ} (hn : 2 ≤ N) (hb : 0 < B) :
    0 < taperedMass N B := by
  have h : 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl,by linarith⟩
  apply Finset.sum_pos' (fun _ hr => (tapered_weight_bounds B hr).1)
  refine ⟨1,h,?_⟩
  rw [tapered_weight_first]
  exact mul_pos (by exact_mod_cast hb) (sub_pos.mpr (by exact_mod_cast
    (show 1 < N from hn)))

theorem tapered_triangle_error {N : ℕ} (hn : 1 ≤ N) (L B : ℕ) :
    |phaseTriangle L N (taperedShadow N B) - (B:ℚ)*(N-1:ℚ)*(N:ℚ)^2| ≤
    (B:ℚ)*N*((N:ℚ)^2-1)/12 := by
  have he : (∑ r ∈ Finset.Icc 1 N, taperedWeight N B r *
      (if r=1 then (N:ℚ)^2 else 0)) = (B:ℚ)*(N-1:ℚ)*(N:ℚ)^2 := by
    rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_Icc.mpr ⟨le_rfl,hn⟩)]
    · rw [tapered_weight_first,ite_eq_left rfl]
    · intro r _ h
      rw [ite_eq_right h,mul_zero]
  unfold taperedShadow
  rw [triangle_exchange,← he,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ r ∈ Finset.Icc 1 N, (B:ℚ)/2 * ((r:ℚ)*(N-r:ℚ)) := by
      refine Finset.sum_le_sum fun r hr => ?_
      obtain ⟨ha,hb⟩ := tapered_weight_bounds B hr
      rw [← mul_sub,abs_mul,abs_of_nonneg ha]
      apply (mul_le_mul_of_nonneg_left (placed_ray_balance (Finset.mem_Icc.mp hr).1 L N) ha).trans
      linarith only [mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg r : (0:ℚ) ≤ r)]
    _ = _ := by rw [← Finset.mul_sum,taper_total_cost]; ring

def taperedFloor (N B : ℕ) : ℚ :=
  (B:ℚ)*N*((N:ℚ)-1)*(11*(N:ℚ)-1)/12

/-- A uniform positive signed supply for every translate. -/
theorem tapered_triangle_floor {N : ℕ} (hn : 1 ≤ N) (L B : ℕ) :
    taperedFloor N B ≤ phaseTriangle L N (taperedShadow N B) := by
  have h := (abs_le.mp (tapered_triangle_error hn L B)).1
  unfold taperedFloor
  linarith only [h]

theorem tapered_floor_positive {N B : ℕ} (hn : 2 ≤ N) (hb : 0 < B) :
    0 < taperedFloor N B := by
  have ht : (2:ℚ) ≤ N := by exact_mod_cast hn
  have hs : (0:ℚ) < (N:ℚ)-1 := by linarith
  have hu : (0:ℚ) < 11*(N:ℚ)-1 := by linarith
  unfold taperedFloor
  have hp : 0 < N := by linarith
  positivity

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

module

public import ConductorSquarePulse

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



theorem conductor_cube_reciprocal {m : ℕ} (hm : 2 ≤ m) :
    (∑ i ∈ Finset.Icc 1 m, 1/(i:ℚ)^3) ≤ 29/24-1/(2*m*(m+1:ℚ)) := by
  induction m,hm using Nat.le_induction with
  | base =>
    rw [show (2:ℕ) = 1+1 from rfl, taper_icc_next,Finset.sum_insert (by simp)]
    norm_num
  | succ k hk ih =>
    rw [taper_icc_next,Finset.sum_insert (by simp),Nat.cast_add,Nat.cast_one]
    have hp : 0 < (k:ℚ) := by exact_mod_cast (show 0 < k by linarith)
    have hs : 1/((k:ℚ)+1)^3 ≤
        1/(2*k*(k+1:ℚ))-1/(2*(k+1:ℚ)*(k+1+1)) := by
      field_simp
      linarith
    linarith only [hs,ih]

theorem conductor_grid_price (N : ℕ) {k : ℕ} (hk : 0 < k) :
    (1/(k:ℚ)) * (∑ d ∈ conductorGrid N k,conductorCell N k d) ≤
      (N:ℚ)^3/9*(1/(k:ℚ)^3)+13*(N:ℚ)/6 := by
  have ha := (conductor_bounds N hk).1
  have hb := (conductor_bounds N (k:=k*4) (by positivity)).2
  have hc := (conductor_bounds N (k:=k*9) (by positivity)).2
  have hd := (conductor_bounds N (k:=k*36) (by positivity)).1
  push_cast at hb hc hd
  have he : 18*(k:ℚ)^2*(∑ d ∈ conductorGrid N k,conductorCell N k d) ≤
      2*(N:ℚ)^3+39*N*(k:ℚ)^2 := by
    rw [conductor_grid_sum]
    linarith only [ha,hb,hc,hd]
  have hp : (1:ℚ) ≤ k := by exact_mod_cast hk
  field_simp
  linarith only [he, mul_le_mul_of_nonneg_left hp
    (show (0:ℚ) ≤ N*(k:ℚ)^2 by positivity)]

def conductorBudget (N : ℕ) : ℚ :=
  ∑ k ∈ Finset.Icc 1 N,∑ d ∈ conductorGrid N k, 1/(k:ℚ)*conductorCell N k d

theorem conductor_grid_total {N : ℕ} (hn : 2 ≤ N) :
    216 * conductorBudget N ≤ 29*(N:ℚ)^3+468*(N:ℚ)^2 := by
  have h : conductorBudget N ≤ ∑ k ∈ Finset.Icc 1 N,
      ((N:ℚ)^3/9*(1/(k:ℚ)^3)+13*(N:ℚ)/6) := by
    apply Finset.sum_le_sum
    intro k hk
    rw [← Finset.mul_sum]
    exact conductor_grid_price N (Finset.mem_Icc.mp hk).1
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,
    Nat.card_Icc,Nat.add_sub_cancel] at h
  have hs := (conductor_cube_reciprocal hn).trans (sub_le_self _ (by positivity))
  linarith only [h,mul_le_mul_of_nonneg_left hs (show (0:ℚ) ≤ (N:ℚ)^3 by positivity)]


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

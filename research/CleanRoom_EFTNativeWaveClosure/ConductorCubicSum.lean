module

public import RepeatAdaptiveClass

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



def conductorCell (N k d : ℕ) : ℚ := d*((N:ℚ)-k*d)

def conductorSum (N k : ℕ) : ℚ :=
  ∑ d ∈ Finset.Icc 1 (N/k),conductorCell N k d

theorem conductor_cell_pos {N k d : ℕ} (hk : 0 < k)
    (hd : d ∈ Finset.Icc 1 (N/k)) : 0 ≤ conductorCell N k d := by
  have he := (Nat.le_div_iff_mul_le hk).mp (Finset.mem_Icc.mp hd).2
  rw [mul_comm] at he
  exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast he))

theorem conductor_cubic_sum (N k m : ℕ) :
    6*(∑ d ∈ Finset.Icc 1 m,conductorCell N k d) =
    k*((m:ℚ)^3-m)+3*((N:ℚ)-k*m)*m*(m+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [taper_icc_next,Finset.sum_insert (by simp),mul_add,ih,conductorCell]
    push_cast
    ring

theorem conductor_cubic_gap {u k m : ℚ} (h : 0 ≤ u) (hu : u ≤ k) (hm : 0 ≤ m) :
    let n := k*m+u
    let g := n^3-k^2*(k*(m^3-m)+3*(n-k*m)*m*(m+1))
    0 ≤ g ∧ g ≤ n*k^2 := by
  intro n g
  have hk := h.trans hu
  have he : 0 ≤ 3*u^2-3*u*k+k^2 := by
    linarith only [sq_nonneg (2*u-k),sq_nonneg k]
  have hh : 0 ≤ 3*u*(k-u) := by
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hu)
  have hs : u^3 ≤ u*k^2 := by
    rw [pow_succ',pow_two,pow_two]
    exact mul_le_mul_of_nonneg_left (mul_self_le_mul_self h hu) h
  unfold g n
  constructor
  · linarith only [mul_nonneg (mul_nonneg hm hk) he,show 0 ≤ u^3 by positivity]
  linarith only [mul_nonneg (mul_nonneg hm hk) hh,hs]

theorem conductor_bounds (N : ℕ) {k : ℕ} (hk : 0 < k) :
    0 ≤ (N:ℚ)^3-k^2*(6*conductorSum N k) ∧
    (N:ℚ)^3-k^2*(6*conductorSum N k) ≤ N*(k:ℚ)^2 := by
  have h : (↑(N%k):ℚ) ≤ k := by exact_mod_cast (Nat.mod_lt N hk).le
  have he : (k:ℚ)*↑(N/k)+↑(N%k) = N := by exact_mod_cast Nat.div_add_mod N k
  have hg := conductor_cubic_gap (Nat.cast_nonneg _) h (Nat.cast_nonneg (N/k))
  dsimp only at hg
  rw [he] at hg
  rwa [conductorSum,conductor_cubic_sum]

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

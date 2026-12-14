module

public import HarmonicFlickerLabel

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



def gridRemainder (m t : ℕ) : ℚ := slotH t - slotH m - slotG t m

theorem grid_remainder_zero {m : ℕ} (hm : 0 < m) : gridRemainder m m = 0 := by
  have hh : (m:ℚ) ≠ 0 := by positivity
  simp [gridRemainder,slotG,Nat.div_self hm,slotH,div_self hh]

theorem grid_remainder_step {m t : ℕ} (hm : 0 < m) (ht : 0 < t) :
    gridRemainder m (t+1) - gridRemainder m t =
      (↑(t%m):ℚ) / ((t:ℚ)*(t+1:ℚ)) := by
  have h : (↑(t/m):ℚ)*m + ↑(t%m) = (t:ℚ) := by
    rw [mul_comm]
    exact_mod_cast Nat.div_add_mod _ _
  unfold gridRemainder
  rw [slotH_step]
  have hu := slotG_step ht hm
  have hv : 1 / ((t:ℚ)+1) - (↑(t/m):ℚ)*m / ((t:ℚ)*(t+1:ℚ)) =
      (↑(t%m):ℚ) / ((t:ℚ)*(t+1:ℚ)) := by
    field_simp
    linarith only [h]
  linarith only [hu,hv]

theorem grid_remainder_mono {m a b : ℕ} (hm : 0 < m) (ha : 0 < a) (h : a ≤ b) :
    gridRemainder m a ≤ gridRemainder m b := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ t ht ih =>
    apply ih.trans
    apply sub_nonneg.mp
    rw [grid_remainder_step hm (ha.trans_le ht)]
    positivity

theorem grid_remainder_span {m a b : ℕ} (hm : 0 < m) (ha : 0 < a) (h : a ≤ b) :
    gridRemainder m b - gridRemainder m a ≤ (m:ℚ)/a - (m:ℚ)/b := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ t ht ih =>
    have hp := ha.trans_le ht
    have he : gridRemainder m (t+1) - gridRemainder m t ≤
        (m:ℚ)/t - (m:ℚ)/↑(t+1) := by
      rw [grid_remainder_step hm hp,Nat.cast_add,Nat.cast_one]
      have hu : (↑(t%m):ℚ) ≤ m := by exact_mod_cast (Nat.mod_lt t hm).le
      field_simp
      linarith only [hu]
    linarith only [he,ih]

/-- Retain the nonnegative endpoint potential at every intermediate shift. -/
theorem grid_remainder_bow {m t : ℕ} (hm : 0 < m) (h : m ≤ t) :
    2*gridRemainder m t + pulseBow m t / ((t:ℚ)*(t+1:ℚ)) ≤
      ((m:ℚ)-1)*(1/(m:ℚ)-1/(t:ℚ)) := by
  induction t, h using Nat.le_induction with
  | base => simp [grid_remainder_zero hm,pulseBow]
  | succ t ht ih =>
    have hp := hm.trans_le ht
    have hstep : 2*(gridRemainder m (t+1) - gridRemainder m t) +
        (pulseBow m (t+1)-pulseBow m t)/((t:ℚ)*(t+1:ℚ)) =
        ((m:ℚ)-1)*(1/(t:ℚ)-1/((t:ℚ)+1)) := by
      rw [grid_remainder_step hm hp,pulse_bow_delta hm]
      field_simp
      ring
    have hle : pulseBow m (t+1) / (((t:ℚ)+1)*((t:ℚ)+1+1)) ≤
        pulseBow m (t+1) / ((t:ℚ)*(t+1:ℚ)) := by
      refine div_le_div_of_nonneg_left (pulse_bow_range hm _).1 (by positivity) ?_
      nlinarith [Nat.cast_nonneg t (α := ℚ)]
    rw [Nat.cast_add,Nat.cast_one]
    rw [sub_div] at hstep
    linarith only [ih,hstep,hle]

theorem grid_remainder_range {m t : ℕ} (hm : 0 < m) (h : m ≤ t) :
    0 ≤ gridRemainder m t ∧ 2*gridRemainder m t ≤ 1-(m:ℚ)/t := by
  have ht := hm.trans_le h
  refine ⟨(grid_remainder_zero hm).symm.le.trans (grid_remainder_mono hm hm h),?_⟩
  have hs := grid_remainder_bow hm h
  have hu : 0 ≤ pulseBow m t / ((t:ℚ)*(t+1:ℚ)) :=
    div_nonneg (pulse_bow_range hm _).1 (by positivity)
  have hv : ((m:ℚ)-1)*(1/(m:ℚ)-1/(t:ℚ)) ≤ 1-(m:ℚ)/t := by
    have hk : (m:ℚ) ≤ t := by exact_mod_cast h
    field_simp
    linarith only [hk]
  linarith only [hs,hu,hv]


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

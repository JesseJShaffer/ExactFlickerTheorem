module

public import TaperedCosetFloor

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



/-- Finite rational ruler. -/
def slotH (n : ℕ) : ℚ := ∑ j ∈ Finset.Icc 1 n, 1 / (j:ℚ)

def slotG (n m : ℕ) : ℚ :=
  slotH (n/m) - (↑(n/m):ℚ)*m/n

theorem slotH_step (n : ℕ) :
    slotH (n+1) = slotH n + 1 / ((n:ℚ)+1) := by
  unfold slotH
  rw [Finset.sum_Icc_succ_top (Nat.succ_pos n),Nat.cast_add,Nat.cast_one]

theorem slotG_scale (n m : ℕ) {c : ℕ} (hc : 0 < c) :
    slotG (c*n) (c*m) = slotG n m := by
  unfold slotG
  rw [Nat.mul_div_mul_left n m hc,Nat.cast_mul,Nat.cast_mul]
  have h : (c:ℚ) ≠ 0 := by positivity
  rw [← mul_assoc,mul_comm _ (c:ℚ),mul_assoc,mul_div_mul_left _ _ h]

theorem slotG_off {n m : ℕ} (h : n < m) : slotG n m = 0 := by
  simp [slotG, Nat.div_eq_of_lt h,slotH]

theorem slotG_step {n m : ℕ} (hn : 0 < n) (_hm : 0 < m) :
    slotG (n+1) m - slotG n m =
      (↑(n/m):ℚ)*m / ((n:ℚ)*(n+1:ℚ)) := by
  unfold slotG
  rw [Nat.succ_div, Nat.cast_add n,Nat.cast_one]
  split
  · rename_i h
    have hq := Nat.mul_div_cancel' h
    rw [Nat.succ_div,ite_eq_left h] at hq
    have he : (m:ℚ) * (↑(n/m)+1) = (n:ℚ)+1 := by exact_mod_cast hq
    rw [slotH_step,Nat.cast_add,Nat.cast_one]
    have hv : (n:ℚ) ≠ 0 := by positivity
    have hw : (n:ℚ)+1 ≠ 0 := by positivity
    field_simp
    linarith only [congrArg (fun x : ℚ => (n:ℚ)*x) he]
  · rw [add_zero]
    field_simp
    ring

theorem slotG_calibrated {N d : ℕ} (hn : 0 < N) (hd : 0 < d) :
    taperedLabel N (Nat.factorial N) d =
      (↑(Nat.factorial N):ℚ)*N * slotG N d := by
  rw [tapered_label_hits N _ hd]
  let B := Nat.factorial N
  have he : (∑ r ∈ taperHits N d, taperedWeight N B r * d) =
      ∑ j ∈ Finset.Icc 1 (N/d), ((B:ℚ)*N*(1/(j:ℚ)) - B*d) := by
    symm
    apply Finset.sum_bij (fun j _ => d*j)
    · intro j hj
      obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hj
      have hjn := (Nat.le_div_iff_mul_le hd).mp hu
      rw [mul_comm j] at hjn
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨Nat.mul_pos hd hl,hjn⟩,dvd_mul_right _ _⟩
    · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hd h
    · intro r hr
      obtain ⟨hm,hdiv⟩ := Finset.mem_filter.mp hr
      obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hm
      have hh := Nat.mul_div_cancel' hdiv
      have hp : 0 < r/d := Nat.pos_of_mul_pos_left (hh.symm ▸ (show 0 < r from hl))
      exact ⟨r/d,Finset.mem_Icc.mpr ⟨hp,Nat.div_le_div_right hu⟩,hh⟩
    · intro j hj
      obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hj
      have hjn := (Nat.le_div_iff_mul_le hd).mp hu
      rw [mul_comm j] at hjn
      have hdiv : d*j ∣ B*N := dvd_mul_of_dvd_left
        (Nat.dvd_factorial (Nat.mul_pos hd hl) hjn) _
      unfold taperedWeight
      rw [Nat.cast_div hdiv (by positivity),Nat.cast_mul,Nat.cast_mul]
      field_simp
  rw [he,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,
    Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]
  unfold slotG slotH
  change _ = (B:ℚ)*N*_
  field_simp


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

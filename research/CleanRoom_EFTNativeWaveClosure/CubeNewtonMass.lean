module

public import CubeNewtonPrefix

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



theorem cube_prefix_factorial {X N Q : ℕ} (hx : X ≤ Q) (hn : Q ≤ N*N) :
    (X:ℚ)*(slotH X-2) ≤ cubeNewton N Q X.factorial := by
  induction X with
  | zero => simp [cubeNewton]
  | succ m ih =>
    have h := cube_newton_slot (Nat.succ_pos m) hx hn
    rw [Nat.factorial_succ,cube_newton_mul (Nat.succ_pos m) (Nat.factorial_pos m)]
    refine le_trans ?_ (add_le_add h (ih ((Nat.le_succ m).trans hx)))
    rw [slotH_step,Nat.cast_add,Nat.cast_one]
    field_simp
    linarith

theorem cube_repeat_telescope {n : ℕ} (hn : 1 ≤ n) :
    (∑ p ∈ Finset.Icc 2 n,slotH p/((p:ℚ)*(p-1))) + (slotH n+1)/n = 2 := by
  induction n,hn using Nat.le_induction with
  | base => simp [slotH]; norm_num
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (show 2 ≤ n+1 by linarith)]
    have hh : slotH (n+1)/(↑(n+1:ℕ)*(↑(n+1:ℕ)-1):ℚ) + (slotH (n+1)+1)/↑(n+1:ℕ) =
        (slotH n+1)/n := by
      have hn' : 0 < (n:ℚ) := by exact_mod_cast hn
      rw [slotH_step,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
      field_simp
      ring
    rw [add_assoc,hh,ih]

theorem cube_repeat_mass {Q : ℕ} (hq : 1 ≤ Q) :
    (∑ p ∈ rungPrimes Q,slotH p/((p:ℚ)*(p-1))) ≤ 2 := by
  have hpos (p : ℕ) : 0 ≤ slotH p := Finset.sum_nonneg fun _ _ => by positivity
  have hs : rungPrimes Q ⊆ Finset.Icc 2 Q := fun _ h => Finset.mem_Icc.mpr
    ⟨(Finset.mem_filter.mp h).2.two_le,(Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).2⟩
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hs ?_)
    ((le_add_of_nonneg_right (div_nonneg (add_nonneg (hpos Q) zero_le_one) (Nat.cast_nonneg Q))).trans_eq
      (cube_repeat_telescope hq))
  intro p hp _
  have h : (2:ℚ) ≤ p := by exact_mod_cast (Finset.mem_Icc.mp hp).1
  exact div_nonneg (hpos p) (mul_nonneg (Nat.cast_nonneg _) (by linarith))

def cubeMass (N Q : ℕ) : ℚ := ∑ p ∈ rungPrimes Q,slotCenter N p/p

theorem cube_prefix_lower {N Q : ℕ} (hn : 0 < N) (hq : 1 ≤ Q) (hle : Q ≤ N*N) :
    slotH Q-4 ≤ cubeMass N Q := by
  have hcell (p : ℕ) (hp : p ∈ rungPrimes Q) :
      (↑(Q.factorial.factorization p):ℚ)*slotCenter N p ≤
        Q*(slotCenter N p/p + slotH p/((p:ℚ)*(p-1))) := by
    have hpr := (Finset.mem_filter.mp hp).2
    have hp1 : (1:ℚ) < p := by exact_mod_cast hpr.one_lt
    have hp2 : (0:ℚ) < p-1 := by linarith
    have he := Nat.mul_le_of_le_div _ _ _ (Nat.factorization_factorial_le_div_pred hpr Q)
    have hq' : (↑(Q.factorial.factorization p):ℚ) ≤ (Q:ℚ)/(p-1) := by
      refine (le_div_iff₀ hp2).mpr ?_
      rw [← Nat.cast_one (R:=ℚ),← Nat.cast_sub hpr.one_le]
      exact_mod_cast he
    refine (mul_le_mul_of_nonneg_right hq' (slot_center_nonneg N hpr.pos)).trans ?_
    have hh := cube_center_H hn hpr.pos
    have hp0 : (0:ℚ) < p := by linarith
    field_simp
    linarith only [hh]
  have he := (cube_prefix_factorial (le_refl Q) hle).trans (Finset.sum_le_sum hcell)
  rw [← Finset.mul_sum,Finset.sum_add_distrib] at he
  have hp : (0:ℚ) < Q := by exact_mod_cast hq
  unfold cubeMass
  linarith only [le_of_mul_le_mul_left he hp,cube_repeat_mass hq]


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

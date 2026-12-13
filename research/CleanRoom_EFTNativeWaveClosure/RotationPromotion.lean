module

public import RotationBudget

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



theorem turn_power_compare {q N C a : ℕ} (hp : 0 < N) (hz : N ≤ C^(a+1))
    (hu : q*C ≤ N) : q^(a+1) ≤ N^a := by
  have hv := Nat.pow_le_pow_left hu (a+1)
  rw [mul_pow] at hv
  exact Nat.le_of_mul_le_mul_right
    (((Nat.mul_le_mul_left _ hz).trans hv).trans_eq (pow_succ N a)) hp

theorem turn_last_exponent {q N : ℕ} (hn : 5757600 ≤ Nat.log 2 N)
    (hq : N^749999 < q^(749999+1)) : N/2^turnWidth N < q := by
  obtain ⟨ht,hs,he⟩ := turn_index_bounds hn
  have hp := lt_of_lt_of_le (by positivity) hs
  have hb : turnIndex N < 10000*(turnWidth N+1) :=
    Nat.lt_mul_div_succ _ (by norm_num)
  have hx : 64*(turnIndex N + 1) ≤ turnWidth N * (749999+1) := by linarith only [ht,hb]
  have hz : N ≤ (2^turnWidth N)^(749999+1) := by
    rw [← pow_mul]
    exact he.le.trans (Nat.pow_le_pow_right (by norm_num) hx)
  apply lt_of_not_ge
  intro hy
  have hu : q*2^turnWidth N ≤ N := (Nat.le_div_iff_mul_le (by positivity)).mp hy
  exact hq.not_ge (turn_power_compare (a:=749999) hp hz hu)

def turnRemainder (N J a x : ℕ) : ℚ :=
  let v := slotResidual N J a x
  if turnTerminal N (N/2^turnWidth N) x then min v 0 else v

theorem turn_address {N J a x : ℕ} (hn : 0 < N)
    (hl : N*N < x) (hu : x < (N+1)*(N+1)) :
    slotResidual N J a x ≤ turnRemainder N J a x +
    N.factorial*(N:ℚ)*turnPrice N (N/2^turnWidth N) x := by
  simp only [turnRemainder,turnPrice]
  by_cases h : turnTerminal N (N/2^turnWidth N) x
  · rw [ite_eq_left h,ite_eq_left h]
    have hprice := terminal_debit hn le_rfl hl hu h.1
    rw [terminalPrice,ite_eq_left h.1] at hprice
    have hp := slot_center_nonneg N (Finset.mem_filter.mp h.1.1).2.pos
    have hres : slotResidual N J a x ≤ taperedDebit N N.factorial x := by
      rw [slotResidual]
      split
      · exact min_le_left _ _
      exact le_rfl
    rcases le_total (slotResidual N J a x) 0 with h1|h1
    · rw [min_eq_left h1]
      exact le_add_of_nonneg_right (by positivity)
    rw [min_eq_right h1,zero_add]
    exact hres.trans hprice
  simp [h]

def turnBalance (N J i a c : ℕ) : ℚ :=
  (897-(c:ℚ))/1000*N.factorial*(N:ℚ)^2 -
    ∑ j ∈ Finset.range N,turnRemainder N J a (N*N+i+j+1)

theorem turn_balance_comparison {N J i : ℕ} (hn : 5757600 ≤ Nat.log 2 N)
    (hi : i ∈ Finset.range N) (a c : ℕ) :
    turnBalance N J i a c ≤ cubeClipBalance N J i a c := by
  obtain ⟨_,hs,_⟩ := turn_index_bounds hn
  have hp := lt_of_lt_of_le (by positivity) hs
  have h := Finset.sum_le_sum (s:=Finset.range N) (fun j hj =>
    turn_address (J:=J) (a:=a) hp (tapered_frame_address hi hj).1 (tapered_frame_address hi hj).2)
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at h
  have h1 := mul_le_mul_of_nonneg_left (turn_fixed_clip hn hi)
    (by positivity : (0:ℚ) ≤ (↑N.factorial:ℚ)*N)
  unfold turnBalance cubeClipBalance
  linarith only [h,h1]


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

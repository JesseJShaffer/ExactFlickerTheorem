module

public import ReciprocalDebit

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

set_option exponentiation.threshold 4096
private theorem one_rung_512 {N : ℕ} (hN : 512 ≤ N) :
    (N+1)^512 ≤ 3*N^512 := by
  have h : 512*(N+1) ≤ 513*N := by linarith
  have he : (513 : ℕ)^512 ≤ 3*512^512 := by norm_num
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (512 : ℕ)^512 by positivity)
  calc
    _ = (512*(N+1))^512 := (mul_pow _ _ _).symm
    _ ≤ (513*N)^512 := Nat.pow_le_pow_left h _
    _ = 513^512*N^512 := mul_pow _ _ _
    _ ≤ 3*512^512*N^512 := Nat.mul_le_mul_right _ he
    _ = _ := by rw [mul_assoc,mul_left_comm]

/-- The full successor displacement through the largest price numerator
fits strictly inside one N-factor, uniformly from the binary ninth rung. -/
theorem reciprocal_successor_dilation {N m : ℕ} (hN : 512 ≤ N) (hm : m ≤ 2560) :
    (N+1)^m < N*N^m := by
  have h0 : 0 < N := by linarith
  have h := Nat.pow_le_pow_left (one_rung_512 hN) 5
  rw [mul_pow,← pow_mul,← pow_mul] at h
  have hh : (N+1)^2560 < N*N^2560 := h.trans_lt
    (Nat.mul_lt_mul_of_pos_right (show 3^5 < N by norm_num; linarith) (pow_pos h0 _))
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le (N^(2560-m)))
  calc
    _ ≤ (N+1)^m * (N+1)^(2560-m) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) _)
    _ = (N+1)^2560 := by rw [← pow_add,Nat.add_sub_of_le hm]
    _ < N*N^2560 := hh
    _ = _ := by rw [mul_assoc,← pow_add,Nat.add_sub_of_le hm]

/-- The debit is priced at most 3003 per unit in units of log N / 3000. -/
theorem reciprocal_debit_power {N A : ℕ} (hN : 512 ≤ N) (ha : A < (N+1)^2) :
    A^500 < N^1001 := by
  calc
    _ ≤ ((N+1)^2)^500 := Nat.pow_le_pow_left ha.le _
    _ = (N+1)^1000 := (pow_mul _ _ _).symm
    _ < N*N^1000 := reciprocal_successor_dilation hN (by norm_num)
    _ = N^1001 := by rw [mul_comm,pow_succ N 1000]

theorem reciprocal_price_tick_cap {N K : ℕ} (hN : 512 ≤ N) (hK : N < K)
    (hc : K^1000 ≤ N^1280) : successorBankTick N K 1000 < 1280 := by
  by_contra! hn
  have hl := (successor_bank_bracket (by linarith : 1 ≤ N) hK (by norm_num : 0 < 1000)).1
  have hh : (N+1)^1280 ≤ N^1280 :=
    (Nat.pow_le_pow_right (Nat.succ_pos _) hn).trans (hl.trans hc)
  exact (Nat.pow_lt_pow_left (Nat.lt_succ_self N) (by norm_num : (1280:ℕ) ≠ 0)).not_ge hh

/-- K3 tick cap from the physical square gate and least factor exponent. -/
theorem reciprocal_three_tick_support {N q r : ℕ} (hq : q^25 ≤ N^14)
    (hr : q*r*r ≤ N*N) : (q*r)^1000 ≤ N^1280 := by
  calc
    _ = (q^25)^20 * (q*r*r)^500 := by ring
    _ ≤ (N^14)^20*(N*N)^500 := Nat.mul_le_mul (Nat.pow_le_pow_left hq _)
      (Nat.pow_le_pow_left hr _)
    _ = N^1280 := by rw [← pow_mul,mul_pow,← pow_add,← pow_add]

/-- K5 only needs the two independent upper cuts. -/
theorem reciprocal_five_tick_support {N q d : ℕ} (hN : 1 ≤ N)
    (hq : q^5 ≤ N) (hd : d ≤ N) : (q*d)^1000 ≤ N^1280 := by
  rw [mul_pow,show q^1000 = (q^5)^200 from pow_mul q 5 200]
  exact (Nat.mul_le_mul (Nat.pow_le_pow_left hq 200) (Nat.pow_le_pow_left hd 1000)).trans
    (by rw [← pow_add]; exact Nat.pow_le_pow_right hN (by norm_num))

/-- For a paid mark, even a 24/25 discount retains 359/375 of a log N
unit. This comparison is wholly on the two integer rulers. -/
theorem reciprocal_terminal_power {N K u : ℕ} (hN : 512 ≤ N)
    (hk : N < K) (hc : K^1000 ≤ N^1280) (hu : 1 ≤ u)
    (hl : N^2 < K*u) (hh : K*u < (N+1)^2) :
    N^(359*(2000-successorBankTick N K 1000)) < (u^2000)^180 := by
  let i := successorBankTick N K 1000
  have hi : i < 1280 := reciprocal_price_tick_cap hN hk hc
  have h0 : 0 < N := by linarith
  have hr : N < K*u := hk.trans_le (Nat.le_mul_of_pos_right K hu)
  have hs := successor_bank_remainder h0 hk hu (by norm_num : 0 < 1000) hl hh
  change (K*u)^(2000-(i+1))*N^(2*(i+1)) < u^2000*(N+1)^(2*(i+1)) at hs
  have ht := reciprocal_successor_dilation hN (show 2*(i+1) ≤ 2560 by linarith)
  have ha : (K*u)^(1998-i) < u^2000 := by
    have step : 2000-(i+1) = 1998-i+1 := by
      have h1 := Nat.sub_add_cancel (by linarith : i ≤ 1998)
      have h2 := Nat.sub_add_cancel (by linarith : i+1 ≤ 2000)
      linarith
    rw [step,pow_succ,mul_assoc] at hs
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le ((N+1)^(2*(i+1))))
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _
      (ht.le.trans (Nat.mul_le_mul_right _ hr.le))) hs
  have h1 := Nat.sub_add_cancel (by linarith : i ≤ 1998)
  have h2 := Nat.sub_add_cancel (by linarith : i ≤ 2000)
  have hstep : 359*(2000-i) ≤ 2*(1998-i)*180 := by linarith
  calc
    _ ≤ N^(2*(1998-i)*180) := Nat.pow_le_pow_right h0 hstep
    _ = ((N^2)^(1998-i))^180 := by rw [pow_mul,pow_mul]
    _ < (u^2000)^180 := Nat.pow_lt_pow_left
      ((Nat.pow_le_pow_left hl.le _).trans_lt ha) (by norm_num)

/-- A retained squarefree support sees every power above the two-twenty-fifths
cut once. At least two labels survive the cut on ranks through five. -/
theorem reciprocal_unpaid_power {N : ℕ} {S : Finset ℕ} (hN : 512 ≤ N)
    (hc : S.card ≤ 5) (hp : ∀ p ∈ S, p ≤ N) (hl : N^2 < ∏ p ∈ S, p) :
    let T := S.filter (fun p => N^2 < p^25)
    2 ≤ T.card ∧ N^(54-2*S.card) < (∏ p ∈ T, p)^25 := by
  intro T
  let R := S \ T
  have h0 : 1 ≤ N := by linarith
  have hsub : T ⊆ S := Finset.filter_subset _ _
  have hcard : R.card + T.card = S.card := by
    rw [show R = S \ T from rfl,Finset.card_sdiff,Finset.inter_eq_left.mpr hsub,
      Nat.sub_add_cancel (Finset.card_le_card hsub)]
  have hR : (∏ p ∈ R, p)^25 ≤ N^(2*R.card) := by
    rw [pow_mul,← Finset.prod_pow,← Finset.prod_const]
    refine Finset.prod_le_prod fun p h => ?_
    obtain ⟨hs,hn⟩ := Finset.mem_sdiff.mp h
    exact le_of_not_gt (fun he => hn (Finset.mem_filter.mpr ⟨hs,he⟩))
  have hbound : N^50 < N^(2*R.card)*(∏ p ∈ T, p)^25 := by
    have hprod : (∏ p ∈ R, p)*(∏ p ∈ T, p) = ∏ p ∈ S, p := Finset.prod_sdiff hsub
    have h := Nat.pow_lt_pow_left hl (show (25 : ℕ) ≠ 0 by norm_num)
    rw [← pow_mul,← hprod,mul_pow] at h
    exact h.trans_le (Nat.mul_le_mul_right _ hR)
  have ht : 2 ≤ T.card := by
    by_contra! he
    have hm : (∏ p ∈ T, p) ≤ N^T.card := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod fun p h => hp p (hsub h)
    apply hbound.not_ge
    refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm _)).trans ?_
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right h0 (by linarith)
  refine ⟨ht,?_⟩
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (N^(2*R.card)))
  rw [← pow_add]
  have h1 := Nat.sub_add_cancel (by linarith : 2*S.card ≤ 54)
  exact lt_of_le_of_lt (Nat.pow_le_pow_right h0 (by linarith : 2*R.card+(54-2*S.card) ≤ 50)) hbound

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

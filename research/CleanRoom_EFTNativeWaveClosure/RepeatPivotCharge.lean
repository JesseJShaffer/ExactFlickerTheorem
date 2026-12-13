module

public import RepeatDyadicCharge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



theorem rep_bond_nonnegative {N q d : ℕ} (hn : 0 < N) (hq : 0 < q) (hd : 0 < d) :
    0 ≤ slotBond N q d := by
  have hzero (m : ℕ) (hm : 0 < m) : slotG 1 m = 0 := by
    rcases eq_or_lt_of_le (show 1 ≤ m from hm) with he|he
    · rw [← he,slotG,Nat.div_one,slotH_step 0]
      norm_num [slotH]
    exact slotG_off he
  have h := slot_bond_mono (by norm_num : 0 < 1) hq hd hn
  rwa [slotBond,hzero d hd,hzero (q*d) (Nat.mul_pos hq hd),sub_self] at h

theorem rep_pivot_bound {N q J : ℕ} {S : Finset ℕ} (hq : q ∈ S)
    (hu : q ≤ N) (hp : ∀ p ∈ S, 0 < p) (hj : S.card ≤ J) :
    |shadowDivisorWeight S (slotG N)| ≤ (2:ℚ)^J * slotCenter N q := by
  have hq' := hp q hq
  have hn := hq'.trans_le hu
  have hu' := (slot_center_range hn hq' (d:=1) (by norm_num) (by simpa using hu)).1
  rw [shadow_divisor_weight_pivot hq]
  change |shadowDivisorWeight (S.erase q) (slotBond N q)| ≤ _
  unfold shadowDivisorWeight
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _t ∈ (S.erase q).powerset,slotCenter N q := by
      refine Finset.sum_le_sum fun t ht => ?_
      have hd : 0 < ∏ p ∈ t,p := Finset.prod_pos fun p h =>
        hp p (Finset.mem_of_mem_erase (Finset.mem_powerset.mp ht h))
      simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
        abs_of_nonneg (rep_bond_nonnegative hn hq' hd)]
      have h := slot_bond_stride hn hq' (d:=1) (by norm_num) hd
      rw [mul_one] at h
      exact h.trans (sub_nonneg.mp hu')
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul,Finset.card_powerset,Nat.cast_pow,Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) (Finset.card_erase_le.trans hj)) (slot_center_nonneg N hq')

theorem rep_row_price {x N J : ℕ} (hn : 0 < N)
    (hl : N*N < x) (hu : x < (N+1)*(N+1)) (hj : x.primeFactors.card ≤ J) :
    |taperedDebit N N.factorial x| ≤ (↑N.factorial:ℚ)*N * (2^J * slotCenter N x.minFac) := by
  by_cases hx : x.Prime
  · have hz : sharpFrontierSources N x = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p h
      have hr := Finset.mem_filter.mp h
      have hle := (Finset.mem_Icc.mp hr.1).2
      have he := (hx.eq_one_or_self_of_dvd _ hr.2.2.1).resolve_left hr.2.1.ne_one
      nlinarith
    simp only [taperedDebit,hz,ite_true,abs_zero]
    have := slot_center_nonneg N (Nat.minFac_pos x)
    positivity
  have hm := Finset.mem_filter.mp (port_composite_source hn hl hu hx)
  have hh := Nat.mem_primeFactors.mpr ⟨hm.2.1,hm.2.2.1,(Nat.zero_lt_of_lt hl).ne'⟩
  have he := tapered_shadow_split hn hl hu N.factorial
  rw [ite_eq_right hx,mul_zero,add_zero,slot_full_physical hn (Nat.zero_lt_of_lt hl)] at he
  rw [← he,abs_mul,abs_of_nonneg (by positivity : (0:ℚ) ≤ ↑N.factorial*N)]
  exact mul_le_mul_of_nonneg_left
    (rep_pivot_bound hh (Finset.mem_Icc.mp hm.1).2
      (fun _ h => (Nat.prime_of_mem_primeFactors h).pos) hj) (by positivity)


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

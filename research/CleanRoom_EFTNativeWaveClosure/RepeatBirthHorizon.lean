module

public import RepeatSignedClip

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



/-- Every label outside the finite prefix contributes at least h
binary steps to the birth product, regardless of its multiplicity. -/
theorem rep_rank_horizon {N x : ℕ} (hx : 0 < x) (hu : x < (N+1)*(N+1)) (h : ℕ) :
    h*x.primeFactors.card ≤ h*2^h + 2*(Nat.log 2 N + 1) := by
  let P := Finset.range (2^h)
  let S := x.primeFactors
  have hc : (S ∩ P).card ≤ 2^h := (Finset.card_le_card
    (Finset.inter_subset_right (s₁:=S) (s₂:=P))).trans_eq (Finset.card_range _)
  have ht : (2^h)^(S \ P).card ≤ x := by
    calc
      _ = ∏ _p ∈ S \ P, (2:ℕ)^h := (Finset.prod_const _).symm
      _ ≤ ∏ p ∈ S \ P,p := by
        apply Finset.prod_le_prod
        intro p hp
        exact Nat.le_of_not_gt (fun hlt => (Finset.mem_sdiff.mp hp).2 (Finset.mem_range.mpr hlt))
      _ ≤ ∏ p ∈ S,p := Finset.prod_le_prod_of_subset_of_one_le
        Finset.sdiff_subset (fun _ h _ => (Nat.prime_of_mem_primeFactors h).one_le)
      _ ≤ x := Nat.le_of_dvd hx (Nat.prod_primeFactors_dvd _)
  have hs : N+1 ≤ 2^(Nat.log 2 N+1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hm : h*(S \ P).card ≤ 2*(Nat.log 2 N + 1) := by
    rw [← Nat.pow_le_pow_iff_right (by norm_num : 1 < 2),pow_mul _ h,
      mul_comm 2,pow_mul,pow_two]
    exact (ht.trans hu.le).trans (Nat.mul_le_mul hs hs)
  change h*S.card ≤ _
  rw [← Finset.card_sdiff_add_card_inter S P,mul_add]
  exact (Nat.add_le_add hm (Nat.mul_le_mul_left h hc)).trans_eq (Nat.add_comm _ _)

theorem rep_rank_cut {N x : ℕ} (hn : 5757600 ≤ Nat.log 2 N)
    (hx : 0 < x) (hu : x < (N+1)*(N+1)) :
    (2^(2*x.primeFactors.card+17))^3 ≤ N := by
  have hp : N ≠ 0 := by
    intro h
    rw [h,Nat.log_zero_right] at hn
    norm_num at hn
  rw [← pow_mul]
  refine (Nat.pow_le_pow_right (by norm_num : 0 < 2) ?_).trans (Nat.pow_log_le_self 2 hp)
  have hh := rep_rank_horizon hx hu 16
  norm_num at hh
  linarith only [hh,hn]


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

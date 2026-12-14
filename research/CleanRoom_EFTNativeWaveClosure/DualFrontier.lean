module

public import DualPhysical

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



/-- Every prime on an unpaid bounded-rank composite must clear the
rung determined by the maximum even binomial layer. -/
theorem dual_active_power {N J a b x q k : ℕ} {l : Bool}
    (hn : 0 < N) (hl : N*N < x) (hu : x < (N+1)*(N+1))
    (hj : 2 ≤ x.primeFactors.card) (hj' : x.primeFactors.card ≤ J)
    (h : 0 < dualRest N J a b l x)
    (hq : q ∈ x.primeFactors) (hqn : q ≤ N)
    (hk : dualPeak (x.primeFactors.card-2)*k ≤ 2^J*a) :
    2^k < q := by
  let S := x.primeFactors.erase q
  have he : S.Nonempty := Finset.card_pos.mp (by
    unfold S
    rw [Finset.card_erase_of_mem hq]
    exact Nat.sub_pos_of_lt hj)
  let r := S.min' he
  have hr : r ∈ S := Finset.min'_mem _ he
  let T := S.erase r
  have ht : T.card = x.primeFactors.card-2 := by
    unfold T
    rw [Finset.card_erase_of_mem hr]
    unfold S
    rw [Finset.card_erase_of_mem hq,Nat.sub_sub]
  have hm : ∀ p ∈ T,r ≤ p := fun p hp => Finset.min'_le S p (Finset.mem_of_mem_erase hp)
  have hq' := (Nat.prime_of_mem_primeFactors hq).pos
  have hr' := (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hr)).pos
  have hp := (dual_positive_price h).2
  rw [dual_physical hn hl hu hq hr,repBase,ite_eq_left hj'] at hp
  by_contra! hbad
  have hg : slotBond N q 1 ≤ k := by
    have hv := (slot_center_range hn hq' (show 0 < 1 by norm_num) (by simpa using hqn)).1
    exact (sub_nonneg.mp hv).trans ((slot_center_mono _ hbad).trans (slot_center_octave hn k))
  have hc : (dualPeak T.card:ℚ)*k ≤ 2^J*(a:ℚ) := by rw [ht]; exact_mod_cast hk
  have ha : shadowDivisorWeight T (dualBond N q r) ≤ (2:ℚ)^J*a :=
    (le_add_of_nonneg_right (dual_odd_nonneg hn hq' hr' hm)).trans
      ((dual_peak_bound hn hq' hr' T hm).trans
        ((mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg _)).trans hc))
  apply hp.not_ge
  rw [mul_assoc,mul_comm (N:ℚ)]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _)).trans
    (le_add_of_nonneg_left (packed_sum_pos _ _))) (Nat.cast_nonneg _)

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

module

public import DualTight

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



theorem dual_physical {N x q r : ℕ} (hn : 0 < N) (hl : N*N < x)
    (hu : x < (N+1)*(N+1)) (hq : q ∈ x.primeFactors)
    (hr : r ∈ x.primeFactors.erase q) :
    taperedDebit N N.factorial x = (↑N.factorial:ℚ)*N *
      shadowDivisorWeight ((x.primeFactors.erase q).erase r) (dualBond N q r) := by
  have hnp : ¬x.Prime := by
    intro h
    rw [h.primeFactors,Finset.mem_singleton] at hq
    rw [h.primeFactors,hq,Finset.erase_singleton] at hr
    exact Finset.notMem_empty _ hr
  have he := tapered_shadow_split hn hl hu N.factorial
  rw [ite_eq_right hnp,mul_zero,add_zero,slot_full_physical hn (Nat.zero_lt_of_lt hl),
    shadow_divisor_weight_pivot hq,shadow_divisor_weight_pivot hr] at he
  exact he.symm

theorem dual_charge_bound {N x q r : ℕ} (hn : 0 < N) (hl : N*N < x)
    (hu : x < (N+1)*(N+1)) (hq : q ∈ x.primeFactors)
    (hr : r ∈ x.primeFactors.erase q)
    (hm : ∀ p ∈ (x.primeFactors.erase q).erase r,r ≤ p) :
    let T := (x.primeFactors.erase q).erase r
    let f := dualBond N q r
    let Z := (↑N.factorial:ℚ)*N
    (T.card.factorial:ℚ)*(taperedDebit N N.factorial x + Z*dualOddCredit T f) ≤
      Z*dualPeak T.card*((T.card.factorial:ℚ)*slotBond N q 1 - dualSkip N q r T -
        dualOddChains T f) := by
  intro T f Z
  have hs := dual_tight hn (Nat.prime_of_mem_primeFactors hq).pos
    (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hr)).pos hm
  rw [dual_physical hn hl hu hq hr,← mul_add,mul_left_comm,mul_assoc Z]
  exact mul_le_mul_of_nonneg_left hs (by positivity)

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

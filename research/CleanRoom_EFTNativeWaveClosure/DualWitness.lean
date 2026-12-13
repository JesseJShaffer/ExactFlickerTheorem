module

public import DualSigned

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



theorem dual_witness {N A x q r k : ℕ} (hn : 0 < N) (ha : A ≤ N)
    (hl : N*N < x) (hu : x < (N+1)*(N+1))
    (hj : 3 ≤ x.primeFactors.card) (hq : q ∈ x.primeFactors)
    (hr : r ∈ x.primeFactors.erase q)
    (hp : (N.factorial:ℚ)*(packedSum A x+(2:ℚ)^(x.primeFactors.card-3)*k*N) <
      taperedDebit N N.factorial x) :
    ∃ t ∈ ((x.primeFactors.erase q).erase r).powerset, Even t.card ∧
      A < q*(r*rayProduct t) ∧ (k:ℚ) < dualBond N q r (rayProduct t) := by
  let T := (x.primeFactors.erase q).erase r
  have hc : T.card = x.primeFactors.card-2 := by
    unfold T
    rw [Finset.card_erase_of_mem hr,Finset.card_erase_of_mem hq,Nat.sub_sub]
  have hne : T.Nonempty := Finset.card_pos.mp (hc.symm ▸ Nat.sub_pos_of_lt hj)
  have hx := Nat.zero_lt_of_lt hl
  have hnp : ¬ x.Prime := by
    intro he
    rw [he.primeFactors,Finset.card_singleton] at hj
    linarith
  have he := tapered_shadow_split hn hl hu N.factorial
  rw [ite_eq_right hnp,mul_zero,add_zero,slot_full_physical hn hx,
    shadow_divisor_weight_pivot hq,shadow_divisor_weight_pivot hr] at he
  change (↑N.factorial:ℚ)*N * shadowDivisorWeight T (dualBond N q r) = _ at he
  by_contra! hh
  have hg : shadowDivisorWeight T (dualBond N q r)*N ≤
      packedSum A x + (2:ℚ)^(T.card-1)*k*N := by
    rw [shadowDivisorWeight,Finset.sum_mul,← dual_sign_mass hne]
    refine le_trans ?_ (add_le_add (dual_labels hx A hq hr) le_rfl)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t ht => dual_cell hn ha
      (Nat.prime_of_mem_primeFactors hq).pos
      (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hr)).pos
      (Finset.prod_pos fun v hv => (Nat.prime_of_mem_primeFactors
        (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_powerset.mp ht hv)))).pos)
      (hh t ht)
  rw [hc,Nat.sub_sub] at hg
  rw [← he,mul_assoc (↑N.factorial:ℚ) (N:ℚ),mul_comm (N:ℚ)] at hp
  exact hp.not_ge (mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg _))

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

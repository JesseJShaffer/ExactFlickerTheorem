module

public import MatchedThree

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



theorem matched_interior_four {N Q q r s t : ℕ} (hQ : 2*Q ≤ N)
    (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime)
    (hqr : q < r) (hrs : r < s) (hst : s < t) (hp : q ≤ Q) (hh : 40 ≤ slotG (N/q) 1)
    (hl : N*N < q*(r*(s*t))) (hu : q*(r*(s*t)) < (N+1)*(N+1)) (he : t ≤ N) :
    let saved := liftedCell N q (q*(r*(s*t)))-((q:ℚ)-1)*r/N;
    matchedCredit N q r ≤ saved ∧
    liftedRest N Q (q*(r*(s*t))) + (↑N.factorial:ℚ)*N*saved ≤ 0 := by
  have hn : 0 < N := ht.pos.trans_le he
  have hv := Nat.mul_pos hs.pos ht.pos
  have hy := Nat.mul_pos hr.pos hv
  have hh' := (Nat.le_div_iff_mul_le hq.pos).mpr ((Nat.mul_le_mul_left 2 hp).trans hQ)
  have hl' := hl
  have hu' := hu
  rw [← mul_assoc q] at hl' hu'
  have hlow : q*r ≤ N := by
    by_contra! h
    exact hu'.not_ge (Nat.mul_le_mul h (h.trans_le
      (Nat.mul_le_mul (hqr.trans hrs).le (hrs.trans hst).le)))
  have hhigh : N < q*(r*s) := by
    by_contra! h
    rw [← mul_assoc r,← mul_assoc q] at hl
    exact hl.not_ge (Nat.mul_le_mul h he)
  have hmul : 2*(N/q)*(N/q) ≤ s*t*r := by
    have hm := Nat.mul_le_mul (Nat.mul_div_le N q) (Nat.mul_div_le N q)
    have hc : q*(N/q)*(N/q) ≤ r*(s*t) := by
      apply le_of_mul_le_mul_left _ hq.pos
      rw [show q*(q*(N/q)*(N/q)) = q*(N/q)*(q*(N/q)) by ring]
      exact hm.trans hl.le
    rw [mul_comm (s*t)]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hq.two_le)).trans hc
  apply matched_bank_pair hQ hq hp hl hu (dvd_mul_right q _)
  · rw [(Nat.perm_primeFactorsList_mul hq.ne_zero hy.ne').length_eq,List.length_append,
      (Nat.perm_primeFactorsList_mul hr.ne_zero hv.ne').length_eq,List.length_append,
      (Nat.perm_primeFactorsList_mul hs.ne_zero ht.ne_zero).length_eq,List.length_append,
      Nat.primeFactorsList_prime hq,Nat.primeFactorsList_prime hr,
      Nat.primeFactorsList_prime hs,Nat.primeFactorsList_prime ht]
    norm_num
  · rw [Nat.primeFactors_mul hq.ne_zero hy.ne',Nat.primeFactors_mul hr.ne_zero hv.ne',
      Nat.primeFactors_mul hs.ne_zero ht.ne_zero,hq.primeFactors,hr.primeFactors,
      hs.primeFactors,ht.primeFactors]
    exact (harmonic_quartet_read hn hq.pos hqr hrs hst hl' hu').trans (min_le_right _ _)
  rw [Nat.mul_div_cancel_left _ hq.pos,Nat.primeFactors_mul hr.ne_zero hv.ne',
    Nat.primeFactors_mul hs.ne_zero ht.ne_zero,hr.primeFactors,hs.primeFactors,ht.primeFactors]
  exact matched_read_three hr.two_le hrs hst
    ((Nat.le_div_iff_mul_le hq.pos).mpr (by rwa [mul_comm]))
    ((Nat.div_lt_iff_lt_mul hq.pos).mpr (show N < r*s*q by rwa [mul_comm (r*s)])).le hmul hh

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

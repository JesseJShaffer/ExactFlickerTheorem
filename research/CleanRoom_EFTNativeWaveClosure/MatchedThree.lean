module

public import MatchedBank

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



theorem matched_exterior_three {N Q q r s : ℕ} (hQ : 2*Q ≤ N)
    (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (hqr : q < r) (hrs : r < s)
    (hp : q ≤ Q) (hh : 40 ≤ slotG (N/q) 1)
    (hl : N*N < q*(r*s)) (hu : q*(r*s) < (N+1)*(N+1)) (he : N < s) :
    let saved := liftedCell N q (q*(r*s))-((q:ℚ)-1)*r/N;
    matchedCredit N q r ≤ saved ∧
    liftedRest N Q (q*(r*s)) + (↑N.factorial:ℚ)*N*saved ≤ 0 := by
  have hn : 0 < N := by linarith only [hQ,hp,hq.pos]
  have hu' := Nat.mul_pos hr.pos hs.pos
  have hc : q*r ≤ N := by
    by_contra! h
    rw [← mul_assoc] at hu
    exact hu.not_ge (Nat.mul_le_mul h he)
  have hb := (Nat.le_div_iff_mul_le hq.pos).mpr (show r*q≤N by rwa [mul_comm])
  apply matched_bank_pair hQ hq hp hl hu (dvd_mul_right q _)
  · rw [(Nat.perm_primeFactorsList_mul hq.ne_zero hu'.ne').length_eq,List.length_append,
      (Nat.perm_primeFactorsList_mul hr.ne_zero hs.ne_zero).length_eq,List.length_append,
      Nat.primeFactorsList_prime hq,Nat.primeFactorsList_prime hr,Nat.primeFactorsList_prime hs]
    norm_num
  · rw [Nat.primeFactors_mul hq.ne_zero hu'.ne_zero,Nat.primeFactors_mul hr.ne_zero hs.ne_zero,
      hq.primeFactors,hr.primeFactors,hs.primeFactors]
    exact matched_small_read hn hq.pos hqr hrs hc
  rw [Nat.mul_div_cancel_left _ hq.pos,Nat.primeFactors_mul hr.ne_zero hs.ne_zero,
    hr.primeFactors,hs.primeFactors]
  exact matched_read_two hr.two_le hrs hb ((Nat.div_le_self _ _).trans he.le) hh

/-- For an interior triple every other label misses the cofactor ruler. -/
theorem matched_interior_three {N Q q r s : ℕ} (hQ : 2*Q ≤ N)
    (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (hqr : q < r) (hrs : r < s)
    (hp : q ≤ Q) (hl : N*N < q*(r*s)) (hu : q*(r*s) < (N+1)*(N+1)) (he : s ≤ N) :
    liftedRest N Q (q*(r*s)) +
      (↑N.factorial:ℚ)*N*(slotG N r+slotG N s) ≤ 0 := by
  have ha : N < q*r := by
    by_contra! h
    rw [← mul_assoc] at hl
    exact hl.not_ge (Nat.mul_le_mul h he)
  have hb : N/q < r := (Nat.div_lt_iff_lt_mul hq.pos).mpr (by rwa [mul_comm])
  have hc := ha.trans_le (Nat.mul_le_mul_left q hrs.le)
  have hd := ha.trans_le (Nat.mul_le_mul hqr.le hrs.le)
  have hh := (Nat.le_div_iff_mul_le hq.pos).mpr ((Nat.mul_le_mul_left 2 hp).trans hQ)
  have hv := Nat.mul_pos hr.pos hs.pos
  have hdv := dvd_mul_right q (r*s)
  have hu' : liftedCell N q (q*(r*s)) = slotBond N q 1 := by
    apply mul_left_cancel₀ (lifted_height hh).ne'
    rw [lifted_cell_product hq.pos hh (Nat.zero_lt_of_lt hl) hdv,
      Nat.mul_div_cancel_left _ hq.pos,Nat.primeFactors_mul hr.ne_zero hs.ne_zero,
      hr.primeFactors,hs.primeFactors]
    change slotBond N q 1*shadowDivisorWeight {r,s} (slotG (N/q)) = _
    rw [shadow_divisor_weight_double_hit hrs.ne.symm,slotG_off hb,slotG_off (hb.trans hrs),
      slotG_off (hb.trans_le (Nat.le_mul_of_pos_right r hs.pos)),
      lifted_slot_one (show 0<N/q by linarith)]
    ring
  have heq : slotG N r+slotG N s =
      liftedCell N q (q*(r*s))-(slotBond N q 1-slotG N r-slotG N s) := by rw [hu']; ring
  rw [heq]
  apply matched_bank_bound hQ hq hp hl hu hdv
  · rw [(Nat.perm_primeFactorsList_mul hq.ne_zero hv.ne').length_eq,List.length_append,
      (Nat.perm_primeFactorsList_mul hr.ne_zero hs.ne_zero).length_eq,List.length_append,
      Nat.primeFactorsList_prime hq,Nat.primeFactorsList_prime hr,Nat.primeFactorsList_prime hs]
    norm_num
  rw [Nat.primeFactors_mul hq.ne_zero hv.ne',Nat.primeFactors_mul hr.ne_zero hs.ne_zero,
    hq.primeFactors,hr.primeFactors,hs.primeFactors]
  change shadowDivisorWeight {q,r,s} (slotG N) ≤ _
  have h1 : q ∉ ({r,s}:Finset ℕ) := by simp [hqr.ne,(hqr.trans hrs).ne]
  rw [shadow_divisor_weight_pivot (Finset.mem_insert_self q {r,s}),Finset.erase_insert h1,
    shadow_divisor_weight_double_hit hrs.ne.symm,slotG_off ha,slotG_off hc,slotG_off hd,
    slotG_off (hd.trans_le (Nat.le_mul_of_pos_left _ hq.pos)),slotBond]
  exact le_of_eq (by ring)

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

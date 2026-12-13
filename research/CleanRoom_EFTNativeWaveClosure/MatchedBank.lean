module

public import MatchedRead

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



theorem matched_bank_pivot {N Q q x : ℕ} (hQ : 2*Q ≤ N) (hp : q.Prime) (hq : q ≤ Q)
    (hl : N*N < x) (hk : x.primeFactorsList.length ≤ 4) :
    liftedCell N q x ≤ liftedBank N Q x := by
  apply Finset.single_le_sum _ (show q ∈ rungPrimes Q from Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨hp.pos,hq⟩,hp⟩)
  intro p hh
  exact lifted_cell_sign hl (Finset.mem_filter.mp hh).2
    ((Nat.mul_le_mul_left _ (Finset.mem_Icc.mp (Finset.mem_filter.mp hh).1).2).trans hQ) hk

theorem matched_bank_bound {N Q q x : ℕ} (hQ : 2*Q ≤ N) (hp : q.Prime) (hq : q ≤ Q)
    (hl : N*N < x) (hu : x < (N+1)*(N+1)) (hd : q ∣ x)
    (hk : x.primeFactorsList.length ≤ 4) {c : ℚ}
    (hf : shadowDivisorWeight x.primeFactors (slotG N) ≤ c) :
    liftedRest N Q x + (↑N.factorial:ℚ)*N*(liftedCell N q x-c) ≤ 0 := by
  have hn : 0 < N := by linarith only [hp.pos,hq,hQ]
  have ha : ¬ x.Prime := by
    intro he
    have hx := (he.eq_one_or_self_of_dvd q hd).resolve_left hp.ne_one
    nlinarith
  have hv := tapered_shadow_split hn hl hu N.factorial
  rw [ite_eq_right ha,mul_zero,add_zero,slot_full_physical hn (Nat.zero_lt_of_lt hl)] at hv
  have hw := sub_le_sub hf (matched_bank_pivot hQ hp hq hl hk)
  rw [liftedRest,← hv]
  linarith only [mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ (↑N.factorial:ℚ)*N)]

theorem matched_bank_pair {N Q q r x : ℕ} (hQ : 2*Q ≤ N) (hp : q.Prime) (hq : q ≤ Q)
    (hl : N*N < x) (hu : x < (N+1)*(N+1)) (hd : q ∣ x)
    (hk : x.primeFactorsList.length ≤ 4)
    (hf : shadowDivisorWeight x.primeFactors (slotG N) ≤ ((q:ℚ)-1)*r/N)
    (hv : (r:ℚ)*slotG (N/q) 1 + ((↑(N/q):ℚ)-r)/24 ≤
      (↑(N/q):ℚ)*shadowDivisorWeight (x/q).primeFactors (slotG (N/q))) :
    let saved := liftedCell N q x-((q:ℚ)-1)*r/N;
    matchedCredit N q r ≤ saved ∧
    liftedRest N Q x + (↑N.factorial:ℚ)*N*saved ≤ 0 := by
  have hn : 0 < N := by linarith only [hp.pos,hq,hQ]
  have hh : 2 ≤ N/q := (Nat.le_div_iff_mul_le hp.pos).mpr
    ((Nat.mul_le_mul_left 2 hq).trans hQ)
  refine ⟨le_sub_iff_add_le.mpr ?_,matched_bank_bound hQ hp hq hl hu hd hk hf⟩
  rw [add_comm]
  exact matched_payment hn hp.pos hh (Nat.zero_lt_of_lt hl) hd hv

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

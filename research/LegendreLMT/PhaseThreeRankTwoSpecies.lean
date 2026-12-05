module

public import PhaseThreeGeodeFaces

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreLMT

open LegendreHeadAlignedPulseAndPhaseFreeWideBridge (headClearPred)

set_option autoImplicit false
@[expose] public section

/-- Two proper square-onset prime labels on a fourth-root-clear row force a
repeated triprime. The quotient argument retains the actual physical row. -/
theorem actual_rank_two_repeated_triprime {x B z u : ℕ}
    (hx : 2≤x) (hB : x≤B) (zu : z<u) (uprime : u.Prime)
    (next : ∀ p : ℕ, p.Prime → z<p → p<u → False)
    (clear : headClearPred z x) (window : B<u^4)
    (rank : (actualProperSources x).card=2) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ u≤p ∧ u≤r ∧
      p≠r ∧ x=p*p*r := by
  have nextClear := fourth_root_next_prime_clear clear zu next
  obtain ⟨p,r,different,sourceEq⟩ := Finset.card_eq_two.mp rank
  have pHit : p ∈ actualProperSources x := by rw [sourceEq]; simp
  have rHit : r ∈ actualProperSources x := by rw [sourceEq]; simp
  have h1 : 1≤x := by linarith
  obtain ⟨pp,ps,pd⟩ := (mem_actualProperSources_iff h1).mp pHit
  obtain ⟨pr,rs,rd⟩ := (mem_actualProperSources_iff h1).mp rHit
  have lower (s : ℕ) (sp : s.Prime) (sd : s ∣ x) : u≤s := by
    by_contra! below
    have small : s≤u-1 := Nat.le_sub_one_of_lt below
    exact nextClear s sp small sd
  have pge := lower p pp pd
  have rge := lower r pr rd
  obtain ⟨t,product⟩ := ((Nat.coprime_primes pp pr).mpr different).mul_dvd_of_dvd_of_dvd pd rd
  have tpos : 0<t := by
    by_contra! zero
    have zt : t=0 := Nat.eq_zero_of_le_zero zero
    simp [zt] at product
    linarith
  have tne1 : t≠1 := by
    intro one
    have xpr : x=p*r := by simpa [one] using product
    rcases lt_or_gt_of_ne different with plt | rlt
    · have h := Nat.mul_le_mul_right r (Nat.succ_le_of_lt plt)
      nlinarith [rs, pr.two_le]
    · have h := Nat.mul_le_mul_right p (Nat.succ_le_of_lt rlt)
      nlinarith [ps, pp.two_le]
  have t2 : 2≤t := by
    have := Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt tpos)
    exact Nat.succ_le_of_lt (lt_of_le_of_ne this (Ne.symm tne1))
  have prbound : u*u≤p*r := Nat.mul_le_mul pge rge
  have tbound : t<u*u := by
    by_contra! tooLarge
    have h := Nat.mul_le_mul prbound tooLarge
    nlinarith [product]
  have tdiv : t∣x := ⟨p*r,by simpa [mul_comm] using product⟩
  have tprime : t.Prime := by
    by_contra composite
    obtain ⟨s,sp,root,sd⟩ := (cofactor_first_strike_iff t2).mpr composite
    have sx : s∣x := dvd_trans sd tdiv
    have sge := lower s sp sx
    have squared := Nat.mul_le_mul sge sge
    have root2 := Nat.le_sqrt.mp root
    nlinarith [squared]
  have tge := lower t tprime tdiv
  have short : p*r*t<u^4 := by
    rw [← product]
    exact lt_of_le_of_lt hB window
  have three := actualProperSources_three_factors uprime.pos pp pr tprime
    pge rge tge short
  have tHit : t ∈ actualProperSources x := by
    rw [product, three]
    simp
  rw [sourceEq] at tHit
  simp only [Finset.mem_insert, Finset.mem_singleton] at tHit
  rcases tHit with tp | tr
  · refine ⟨p,r,pp,pr,pge,rge,different,?_⟩
    simpa [tp,mul_assoc,mul_comm,mul_left_comm] using product
  · refine ⟨r,p,pr,pp,rge,pge,Ne.symm different,?_⟩
    simpa [tr,mul_assoc,mul_comm,mul_left_comm] using product

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreLMT

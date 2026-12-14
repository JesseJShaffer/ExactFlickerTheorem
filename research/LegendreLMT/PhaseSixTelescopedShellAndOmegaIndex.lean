module

public import PhaseFiveMultiFaceAndTriangularGeode

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreLMT

set_option autoImplicit false
@[expose] public section

def phaseSixShellUpper (N : ℕ) : ℕ := N*N+2*N

theorem phaseSix_shell_below_next_square (N m : ℕ)
    (hm : m ≤ phaseSixShellUpper N) : m < (N+1)*(N+1) := by
  unfold phaseSixShellUpper at hm
  nlinarith

theorem phaseSix_two_large_product (N a b : ℕ)
    (ha : N < a) (hb : N < b) : phaseSixShellUpper N < a*b := by
  have h := Nat.mul_le_mul (Nat.succ_le_of_lt ha) (Nat.succ_le_of_lt hb)
  unfold phaseSixShellUpper
  nlinarith only [h]

theorem phaseSix_large_cofactor_le (N d q : ℕ)
    (hq : N < q) (hm : d*q ≤ phaseSixShellUpper N) : d ≤ N := by
  by_contra! hdn
  exact (not_lt_of_ge hm) (phaseSix_two_large_product N d q hdn hq)

theorem phaseSix_unique_large_prime (N m p q : ℕ)
    (hm : 0 < m) (hupper : m ≤ phaseSixShellUpper N)
    (pp : p.Prime) (pq : q.Prime)
    (hpN : N < p) (hqN : N < q) (hp : p ∣ m) (hq : q ∣ m) : p = q := by
  obtain ⟨d,hd⟩ := hp
  subst m
  rcases (Nat.Prime.dvd_mul pq).mp hq with hit | hit
  · exact ((Nat.prime_dvd_prime_iff_eq pq pp).mp hit).symm
  · have hdpos : 0 < d := by
      by_contra! zero
      have : d=0 := Nat.eq_zero_of_le_zero zero
      simp [this] at hm
    have dq : q ≤ d := Nat.le_of_dvd hdpos hit
    have dN : d ≤ N := phaseSix_large_cofactor_le N d p hpN
      (by simpa [Nat.mul_comm] using hupper)
    exact False.elim (not_lt_of_ge (dq.trans dN) hqN)

def phaseSixSmooth (N d : ℕ) : Prop :=
  ∀ p, p.Prime → p ∣ d → p ≤ N

theorem phaseSix_small_is_smooth (N d : ℕ) (hpos : 0 < d) (hd : d ≤ N) :
    phaseSixSmooth N d := by
  intro p pp pd
  exact (Nat.le_of_dvd hpos pd).trans hd

/-- Every composite row in the open-left physical shell has one of the two
exact, disjoint cofactor descriptions. -/
theorem phaseSix_composite_shell_split (N m : ℕ)
    (hlower : N*N < m)
    (hupper : m ≤ phaseSixShellUpper N) (notprime : ¬m.Prime) :
    phaseSixSmooth N m ∨
      ∃! pair : ℕ × ℕ,
        pair.1 ≥ 2 ∧ pair.1 ≤ N ∧ pair.2.Prime ∧ N < pair.2 ∧
        phaseSixSmooth N pair.1 ∧ m=pair.1*pair.2 := by
  classical
  by_cases hs : phaseSixSmooth N m
  · exact Or.inl hs
  · right
    unfold phaseSixSmooth at hs
    push Not at hs
    obtain ⟨q,pq,qm,hqN⟩ := hs
    obtain ⟨d,hd⟩ := qm
    have hmpos : 0 < m := by nlinarith
    have dq : d*q ≤ phaseSixShellUpper N := by
      simpa [hd, Nat.mul_comm] using hupper
    have dN := phaseSix_large_cofactor_le N d q hqN dq
    have d2 : 2 ≤ d := by
      by_contra! h
      have dpos : 0 < d := by
        by_contra! hz
        have : d=0 := Nat.eq_zero_of_le_zero hz
        simp [hd,this] at hmpos
      have done : d=1 := by nlinarith
      apply notprime
      simpa [hd,done] using pq
    refine ⟨(d,q), ⟨d2,dN,pq,hqN,phaseSix_small_is_smooth N d (by nlinarith) dN,
      by simpa [Nat.mul_comm] using hd⟩, ?_⟩
    rintro ⟨d',q'⟩ ⟨_,_,pq',hqN',_,hm'⟩
    have eqprime : q=q' := phaseSix_unique_large_prime N m q q' hmpos hupper
      pq pq' hqN hqN' (by rw [hd]; exact dvd_mul_right q d)
      (by rw [hm']; exact dvd_mul_left q' d')
    have eqd : d=d' := Nat.eq_of_mul_eq_mul_right pq.pos (by
      calc
        d*q = m := by simpa [Nat.mul_comm] using hd.symm
        _ = d'*q := by simpa [eqprime] using hm')
    exact Prod.ext eqd.symm eqprime.symm

/-- The large cofactor never reaches its own square onset on this shell. -/
theorem phaseSix_proper_sources_large_cofactor (N d q : ℕ)
    (hd : 2 ≤ d) (hdN : d ≤ N)
    (pq : q.Prime) (hq : N < q) (hlower : N*N < d*q) :
    actualProperSources (d*q) = d.primeFactors := by
  classical
  ext p
  have hm : 1 ≤ d*q := by nlinarith [pq.pos]
  rw [mem_actualProperSources_iff hm]
  rw [Nat.mem_primeFactors]
  constructor
  · rintro ⟨pp,ps,pdiv⟩
    rcases (Nat.Prime.dvd_mul pp).mp pdiv with hit | hit
    · exact ⟨pp,hit,by nlinarith⟩
    · have peq : p=q := (Nat.prime_dvd_prime_iff_eq pp pq).mp hit
      have qle : q ≤ d := by
        have sq : q*q ≤ d*q := by simpa [peq] using ps
        exact Nat.le_of_mul_le_mul_right sq pq.pos
      exact False.elim (not_lt_of_ge (qle.trans hdN) hq)
  · rintro ⟨pp,pd,hnz⟩
    have ple : p ≤ d := Nat.le_of_dvd (by nlinarith : 0 < d) pd
    have ps : p*p ≤ d*q := by
      have pN : p ≤ N := ple.trans hdN
      nlinarith [Nat.mul_le_mul pN pN]
    exact ⟨pp,ps,dvd_mul_of_dvd_left pd q⟩

theorem phaseSix_rank_transfer (N d q : ℕ)
    (hd : 2 ≤ d) (hdN : d ≤ N)
    (pq : q.Prime) (hq : N < q) (hlower : N*N < d*q) :
    (actualProperSources (d*q)).card = d.primeFactors.card := by
  rw [phaseSix_proper_sources_large_cofactor N d q hd hdN pq hq hlower]

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreLMT

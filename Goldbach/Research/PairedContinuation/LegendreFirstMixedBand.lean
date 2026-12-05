import Goldbach.Research.PairedContinuation.LegendreShellReturns

/-! Retain the single cube when the first mixed three-factor row is still out of range. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.WitnessReturn

open FlickerWaveform.PrimeFlicker_Definitions (wavesetDepthPulse wavesetDepthPulse_eq_dvd_indicator)
open LegendreClosure.KRootReciprocalTower (IsExactKRoot)

/-- The actual order-k FTDM pulse must fit at the positive physical endpoint.
For a proper target clip the inclusive integer root is taken at H ≤ E-1. -/
theorem depth_pulse_source_horizon {A p k t r H E z : ℕ} (hp : p.Prime)
    (positive : 0 < A*t+r) (inside : A*t+r ≤ H) (proper : H < E)
    (root : IsExactKRoot k H z) (hit : wavesetDepthPulse A p k t r=1) :
    p^k ≤ A*t+r ∧ p^k < E ∧ p ≤ z := by
  rw [wavesetDepthPulse_eq_dvd_indicator hp.pos] at hit
  have divides : p^k ∣ A*t+r := by split at hit <;> simp_all
  have physical := Nat.le_of_dvd positive divides
  refine ⟨physical,(physical.trans inside).trans_lt proper,?_⟩
  by_contra! large
  exact root.2.not_ge ((Nat.pow_le_pow_left (Nat.succ_le_of_lt large) k).trans (physical.trans inside))

/-- Below the next allowed cofactor threshold, an order-k pulse can charge
only the pure power itself. A mixed row would have another prime at least a. -/
theorem isolated_depth_pulse {A p k t r a : ℕ} (hp : p.Prime) (positive : 0 < A*t+r)
    (rough : ∀ q, q.Prime → q ∣ A*t+r → a ≤ q) (short : A*t+r < a*p^k)
    (hit : wavesetDepthPulse A p k t r=1) : A*t+r=p^k := by
  rw [wavesetDepthPulse_eq_dvd_indicator hp.pos] at hit
  have divides : p^k ∣ A*t+r := by split at hit <;> simp_all
  obtain ⟨u,hu⟩ := divides
  have one : u=1 := by
    by_contra other
    have up : u.minFac.Prime := Nat.minFac_prime other
    have ud : u ∣ A*t+r := ⟨p^k,by rw [Nat.mul_comm u,← hu]⟩
    have u_pos : 0 < u := by
      by_contra! zero
      rw [Nat.eq_zero_of_le_zero zero, Nat.mul_zero] at hu
      linarith
    have au := (rough _ up ((Nat.minFac_dvd u).trans ud)).trans (Nat.minFac_le u_pos)
    have too := Nat.mul_le_mul_right (p^k) au
    rw [Nat.mul_comm u,← hu] at too
    linarith
  rwa [one,Nat.mul_one] at hu

/-- Earlier prime-pair frames generate the two-factor rows. The extra cube
is a single physical address and is clipped to the selected shell subset. -/
def beforeMixedCatalog (A s a : ℕ) : Finset ℕ :=
  insert (a^3) (((Finset.Icc a s).filter Nat.Prime).biUnion (earlierOwnerPositions A s))

theorem shell_losses_before_mixed_onset {A s a b : ℕ} {T : Finset ℕ}
    (hA : 0 < A) (hs : 1 ≤ s) (ha : 3 ≤ a)
    (next : ∀ p, p.Prime → a ≤ p → p ≠ a → b ≤ p)
    (rough : ∀ n ∈ T, ∀ p, p.Prime → p ∣ n → a ≤ p)
    (window : ∀ n ∈ T, s^2 < n ∧ n < (s+1)^2 ∧ n < a^2*b ∧ n < a^4) :
    (T.filter fun n => ¬ n.Prime) = T ∩ beforeMixedCatalog A s a := by
  ext n
  constructor
  · intro h
    obtain ⟨ht,nonprime⟩ := Finset.mem_filter.mp h
    obtain ⟨lo,hi,mixed,four⟩ := window n ht
    have n₂ : 2 ≤ n := by nlinarith
    rcases next_source_cube_exception n₂ (rough n ht) next mixed four with hp|⟨r,qp,rp,order,eqn⟩|cube
    · exact (nonprime hp).elim
    · have aq := rough n ht n.minFac qp (Nat.minFac_dvd n)
      have qs : n.minFac ≤ s := by
        by_contra! lt
        have hq := Nat.pow_le_pow_left (Nat.succ_le_of_lt lt) 2
        have hprod := Nat.mul_le_mul_left n.minFac order
        have sqle : n.minFac^2 ≤ n := by simpa only [sq,← eqn] using hprod
        exact hi.not_ge (hq.trans sqle)
      have oq := Nat.odd_iff.mp (qp.odd_of_ne_two (Nat.ne_of_gt (by linarith)))
      apply Finset.mem_inter.mpr ⟨ht,Finset.mem_insert_of_mem ?_⟩
      exact Finset.mem_biUnion.mpr ⟨n.minFac,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨aq,qs⟩,qp⟩,
        (mem_earlierOwnerPositions hA qp oq qs).mpr ⟨lo,hi,r,rp,eqn.symm⟩⟩
    · exact Finset.mem_inter.mpr ⟨ht,Finset.mem_insert.mpr (Or.inl cube)⟩
  · intro h
    obtain ⟨ht,catalog⟩ := Finset.mem_inter.mp h
    refine Finset.mem_filter.mpr ⟨ht,?_⟩
    rcases Finset.mem_insert.mp catalog with cube|semiprime
    · rw [cube,show a^3=a*a^2 by ring]
      exact Nat.not_prime_mul (Nat.ne_of_gt (by linarith)) (by nlinarith)
    · obtain ⟨q,hq,hn⟩ := Finset.mem_biUnion.mp semiprime
      obtain ⟨qi,qp⟩ := Finset.mem_filter.mp hq
      obtain ⟨aq,qs⟩ := Finset.mem_Icc.mp qi
      have oq := Nat.odd_iff.mp (qp.odd_of_ne_two (Nat.ne_of_gt (by linarith)))
      obtain ⟨_,_,r,rp,rfl⟩ := (mem_earlierOwnerPositions hA qp oq qs).mp hn
      exact Nat.not_prime_mul qp.ne_one rp.ne_one

/-- A shell prime from the extended catalog, even when the ordinary strict
cube cutoff fails. T may already carry reflected prime summands. -/
theorem shell_prime_before_mixed_onset {A s a b : ℕ} {T : Finset ℕ}
    (hA : 0 < A) (hs : 1 ≤ s) (ha : 3 ≤ a)
    (next : ∀ p, p.Prime → a ≤ p → p ≠ a → b ≤ p)
    (rough : ∀ n ∈ T, ∀ p, p.Prime → p ∣ n → a ≤ p)
    (window : ∀ n ∈ T, s^2 < n ∧ n < (s+1)^2 ∧ n < a^2*b ∧ n < a^4)
    (room : (T ∩ beforeMixedCatalog A s a).card < T.card) : ∃ n ∈ T, n.Prime := by
  have part := Finset.card_filter_add_card_filter_not (s := T) Nat.Prime
  rw [shell_losses_before_mixed_onset hA hs ha next rough window] at part
  obtain ⟨n,hn⟩ := Finset.card_pos.mp (show 0 < (T.filter Nat.Prime).card by linarith)
  exact ⟨n,Finset.mem_filter.mp hn⟩

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.WitnessReturn

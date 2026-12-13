module

public import DiagonalMarkExtinction

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

/-- Read the greatest source on the full address, including the cofactor. -/
def terminalSource (x : ℕ) : ℕ := x.primeFactors.sup id

theorem terminal_source_recovery {K u : ℕ} (hK : 0 < K) (hu : u.Prime)
    (hs : ∀ p ∈ K.primeFactors, p < u) :
    terminalSource (K*u) = u ∧ K*u/terminalSource (K*u) = K ∧
    (K*u).primeFactors.card = K.primeFactors.card + 1 := by
  have hset : (K*u).primeFactors = insert u K.primeFactors := by
    rw [Nat.primeFactors_mul hK.ne' hu.ne_zero, hu.primeFactors, Finset.union_comm]
    simp
  have h : terminalSource (K*u) = u := by
    rw [terminalSource,hset]
    apply le_antisymm
    · apply Finset.sup_le
      intro p hp
      rcases Finset.mem_insert.mp hp with he | hm
      · exact le_of_eq he
      · exact (hs p hm).le
    · exact Finset.le_sup (f := id) (Finset.mem_insert_self u _)
  have hn : u ∉ K.primeFactors := fun hm => lt_irrefl _ (hs u hm)
  rw [h,hset,Nat.mul_div_cancel _ hu.pos,Finset.card_insert_of_notMem hn]
  exact ⟨rfl,rfl,rfl⟩

/-- All source ranks can share one address projection. Uniqueness requires
the terminal prime test only at the end of the signed computation. -/
theorem unique_terminal_address {K u J v : ℕ} (hK : 0 < K) (hJ : 0 < J)
    (hu : u.Prime) (hv : v.Prime) (hs : ∀ p ∈ K.primeFactors, p < u)
    (ht : ∀ p ∈ J.primeFactors, p < v) (he : K*u = J*v) :
    K = J ∧ u = v := by
  obtain ⟨h1,h2,_⟩ := terminal_source_recovery hK hu hs
  obtain ⟨h3,h4,_⟩ := terminal_source_recovery hJ hv ht
  rw [he] at h1 h2
  exact ⟨h2.symm.trans h4,h1.symm.trans h3⟩

/-- A marked read indexed by the ordered bank and the actual cofactor.
No disjointness condition is placed on their physical products. -/
def jointColumn (S : Finset (ℕ × ℕ)) (C A : ℕ → ℕ → ℕ)
    (d : ℕ → ℕ → ℕ → ℕ) (w : ℕ → ℕ → ℕ → ℚ) (f : ℕ → ℕ → ℕ → ℚ) : ℚ :=
  ∑ row ∈ S, ∑ c ∈ singlePrimeMarks row.1 row.2 (C row.1 row.2),
    w row.1 row.2 c * f (row.2/c) (A row.1 row.2) (d row.1 row.2 c)

/-- Combine the two signed columns before projecting to the physical
address. Different marks and orders on a composite row are unrestricted. -/
theorem joint_bank_terminal_projection (S : Finset (ℕ × ℕ)) (C A : ℕ → ℕ → ℕ)
    (d : ℕ → ℕ → ℕ → ℕ) (w : ℕ → ℕ → ℕ → ℚ)
    (h : ∀ row ∈ S, 0 < row.1 ∧ C row.1 row.2 < row.2 ∧
      ∀ p ∈ row.1.primeFactors, p < row.2) :
    jointColumn S C A d w markedLow + jointColumn S C A d w markedHigh =
      ∑ x ∈ (S.filter fun row => row.2.Prime).image (fun row => row.1*row.2),
        w (x/terminalSource x) (terminalSource x) (terminalSource x) := by
  have inj : Set.InjOn (fun row : ℕ × ℕ => row.1*row.2)
      (↑(S.filter fun row => row.2.Prime) : Set (ℕ × ℕ)) := by
    intro a ha b hb he
    obtain ⟨ha',hu⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb',hv⟩ := Finset.mem_filter.mp hb
    obtain ⟨hk,_,hs⟩ := h a ha'
    obtain ⟨hj,_,ht⟩ := h b hb'
    obtain ⟨h1,h2⟩ := unique_terminal_address hk hj hu hv hs ht he
    exact Prod.ext h1 h2
  rw [Finset.sum_image inj, Finset.sum_filter, jointColumn,jointColumn,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a ha => ?_
  obtain ⟨hk,hc,hs⟩ := h a ha
  rw [marked_terminal_prime_read hk hc hs]
  by_cases hu : a.2.Prime
  · obtain ⟨h1,h2,_⟩ := terminal_source_recovery hk hu hs
    rw [ite_eq_left hu,ite_eq_left hu,h2,h1]
  · simp [hu]

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

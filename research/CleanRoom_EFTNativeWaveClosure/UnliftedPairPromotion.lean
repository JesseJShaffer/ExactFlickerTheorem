module

public import NearestSquareWave

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

/-- q is the first allowed source. The two-source cutoff C may
be smaller than the square frontier. No cofactor divisor is read. -/
def unliftedEdges (N C q : ℕ) (S : Finset ℕ) : Finset (Finset ℕ) :=
  (shortQuintetPairs S N).filter (fun t =>
    let d := ∏ p ∈ t, p
    d ≤ C ∧ N*(N+2) < d*d*q)

def unliftedPrice (N C q : ℕ) (S : Finset ℕ) : ℤ :=
  if ∀ p ∈ S, q ≤ p then 1 - (S.card : ℤ) + ((unliftedEdges N C q S).card : ℤ) else 0

theorem unlifted_safe {N C q x : ℕ} {S : Finset ℕ}
    (hu : x < (N+1)*(N+1)) (hq : ∀ p ∈ S, q ≤ p) :
    unliftedEdges N C q S ⊆ complementaryEdgeSet N x S := by
  intro t ht
  obtain ⟨hp,_,hd⟩ := Finset.mem_filter.mp ht
  refine Finset.mem_filter.mpr ⟨hp,?_⟩
  let d := ∏ p ∈ t, p
  change ∀ p ∈ S, p ∣ x/d → x/d < p*d
  intro p hpm _
  by_contra! hn
  apply (show N*(N+2) < d*d*q from hd).not_ge
  calc
    d*d*q ≤ d*d*p := Nat.mul_le_mul_left _ (hq p hpm)
    _ = d*(p*d) := by ring
    _ ≤ d*(x/d) := Nat.mul_le_mul_left _ hn
    _ ≤ x := Nat.mul_div_le x d
    _ ≤ _ := by nlinarith

theorem unlifted_le_joint {N C q z x : ℕ} {S : Finset ℕ}
    (hu : x < (N+1)*(N+1)) (hcut : ∀ p ∈ S, z < p ↔ q ≤ p) :
    unliftedPrice N C q S ≤ jointPairPrice N z x S := by
  have hi : (∀ p ∈ S, z < p) ↔ (∀ p ∈ S, q ≤ p) :=
    ⟨fun h p hp => (hcut p hp).mp (h p hp), fun h p hp => (hcut p hp).mpr (h p hp)⟩
  unfold unliftedPrice jointPairPrice
  by_cases h : ∀ p ∈ S, q ≤ p
  · rw [ite_eq_left h,ite_eq_left (hi.mpr h)]
    have hle : ((unliftedEdges N C q S).card : ℤ) ≤ (complementaryEdgeSet N x S).card := by
      exact_mod_cast Finset.card_le_card (unlifted_safe hu h)
    linarith only [hle,Int.natCast_nonneg (upperPairEdges N S).card]
  · rw [ite_eq_right h,ite_eq_right (mt hi.mp h)]

theorem unlifted_nested {N C C' q q' : ℕ} {S : Finset ℕ} (hc : C ≤ C') (hq : q ≤ q') :
    unliftedEdges N C q S ⊆ unliftedEdges N C' q' S := by
  intro t ht
  obtain ⟨hp,hs,hd⟩ := Finset.mem_filter.mp ht
  exact Finset.mem_filter.mpr ⟨hp,hs.trans hc,hd.trans_le (Nat.mul_le_mul_left _ hq)⟩

/-- Gain on a surviving row and deficit released on a newly hit row
are mutually exclusive. All quantities on the right are natural. -/
def unliftedGain (N C C' q q' : ℕ) (S : Finset ℕ) : ℕ :=
  if ∀ p ∈ S, q' ≤ p then (unliftedEdges N C' q' S \ unliftedEdges N C q S).card
  else if ∀ p ∈ S, q ≤ p then S.card - ((unliftedEdges N C q S).card+1)
  else 0

theorem unlifted_promotion {N C C' q q' x : ℕ} (hc : C ≤ C') (hq : q ≤ q')
    (hl : N*N < x) (hu : x < (N+1)*(N+1)) :
    let S := sharpFrontierSources N x
    unliftedPrice N C' q' S =
      unliftedPrice N C q S + (unliftedGain N C C' q q' S : ℤ) := by
  let S := sharpFrontierSources N x
  change unliftedPrice N C' q' S = unliftedPrice N C q S + (unliftedGain N C C' q q' S : ℤ)
  unfold unliftedPrice unliftedGain
  by_cases h : ∀ p ∈ S, q' ≤ p
  · have h0 : ∀ p ∈ S, q ≤ p := fun p hp => hq.trans (h p hp)
    rw [ite_eq_left h,ite_eq_left h0,ite_eq_left h,
      Finset.card_sdiff_of_subset (unlifted_nested hc hq),
      Nat.cast_sub (Finset.card_le_card (unlifted_nested hc hq))]
    ring
  · rw [ite_eq_right h,ite_eq_right h]
    by_cases h0 : ∀ p ∈ S, q ≤ p
    · have hs : S.Nonempty := by
        by_contra! he
        simp [he] at h
      have hcard : (unliftedEdges N C q S).card+1 ≤ S.card :=
        (Nat.add_le_add_right (Finset.card_le_card (unlifted_safe hu h0)) 1).trans
          (complementary_pair_budget hl hu hs)
      rw [ite_eq_left h0,ite_eq_left h0,Nat.cast_sub hcard,Nat.cast_add,Nat.cast_one]
      ring
    · simp [h0]

/-- The identity also holds on a clipped or overlapping physical
family with any multiplicity assigned to each address. -/
theorem unlifted_weighted_turnover {N C C' q q' : ℕ} (hc : C ≤ C') (hq : q ≤ q')
    (I : Finset ℕ) (w : ℕ → ℕ) (hi : ∀ x ∈ I, N*N < x ∧ x < (N+1)*(N+1)) :
    (∑ x ∈ I, (w x : ℤ) * unliftedPrice N C' q' (sharpFrontierSources N x)) =
      (∑ x ∈ I, (w x : ℤ) * unliftedPrice N C q (sharpFrontierSources N x)) +
        ((∑ x ∈ I, w x * unliftedGain N C C' q q' (sharpFrontierSources N x) : ℕ) : ℤ) := by
  rw [Nat.cast_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [unlifted_promotion hc hq (hi x hx).1 (hi x hx).2,Nat.cast_mul,mul_add]


open ExactFlickerTheorem.PrimePulseGenerator.RecursivePrimeWaveBankPromotion

/-- No omitted label between successive generated primes can occur
in the proper-source set. -/
theorem generated_unlifted_cut {N x : ℕ} (j : ℕ) :
    ∀ p ∈ sharpFrontierSources N x, genPrimeAt j < p ↔ genPrimeAt (j+1) ≤ p := by
  intro p hp
  have hprime : p.Prime := (Finset.mem_filter.mp hp).2.1
  exact ⟨fun h => le_of_not_gt (fun hlt =>
    (genPrimeAt_and_genPrimorial_spec j).2.2.2.2.2 p h hlt hprime),
    fun h => (genPrimeAt_step_lt j).trans_le h⟩

/-- On the very next head step, the release term uses exactly
one label, even when it appears at several valuation depths. -/
theorem generated_unlifted_release {N C x : ℕ} (j : ℕ)
    (h : ∀ p ∈ sharpFrontierSources N x, genPrimeAt (j+1) ≤ p) :
    let S := sharpFrontierSources N x
    let q := genPrimeAt (j+1)
    let q' := genPrimeAt (j+2)
    unliftedGain N C C q q' S =
      if q ∈ S then S.card - ((unliftedEdges N C q S).card+1)
      else (unliftedEdges N C q' S \ unliftedEdges N C q S).card := by
  dsimp only [unliftedGain]
  by_cases hh : genPrimeAt (j+1) ∈ sharpFrontierSources N x
  · have hno : ¬ ∀ p ∈ sharpFrontierSources N x, genPrimeAt (j+2) ≤ p :=
      fun hall => (genPrimeAt_step_lt (j+1)).not_ge (hall _ hh)
    rw [ite_eq_right hno,ite_eq_left h,ite_eq_left hh]
  · have hok : ∀ p ∈ sharpFrontierSources N x, genPrimeAt (j+2) ≤ p := by
      intro p hp
      apply (generated_unlifted_cut (j+1) p hp).mp
      exact (h p hp).lt_of_ne (fun he => hh (he.symm ▸ hp))
    rw [ite_eq_left hok,ite_eq_right hh]

/-- Head stage j and physical ruler n are independent. This comparison
applies to the complete addressed row before any summation. -/
theorem unlifted_native_lower {N x : ℕ} (C j n : ℕ)
    (hl : N*N < x) (hu : x < (N+1)*(N+1)) :
    unliftedPrice N C (genPrimeAt (j+1)) (sharpFrontierSources N x) ≤
      physicalPairRead N (genPrimeAt j) n x := by
  rw [physical_pair_read_eq hl hu]
  refine (unlifted_le_joint hu (generated_unlifted_cut j)).trans ?_
  unfold recoveredPairPrice
  split <;> linarith

theorem unlifted_shell_lower {N : ℕ} (C j n : ℕ) :
    (∑ x ∈ Finset.Ico (N*N+1) ((N+1)*(N+1)),
      unliftedPrice N C (genPrimeAt (j+1)) (sharpFrontierSources N x)) ≤
      physicalShellScore N (genPrimeAt j) n := by
  refine Finset.sum_le_sum fun x hx => ?_
  obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hx
  exact unlifted_native_lower C j n hl hu

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

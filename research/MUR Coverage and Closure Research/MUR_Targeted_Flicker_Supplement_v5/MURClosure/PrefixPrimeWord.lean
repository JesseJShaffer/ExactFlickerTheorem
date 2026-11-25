import MURClosure.PlacedProductBudget

/-!
# Reciprocal final-prime counts for ordered factor-word prefixes

The v36 Newton Shadow construction fixes an ordered prime-word prefix, its
product m and its last prime last.  The final GPF q is bounded below by last,
not by m.  Repeated final primes are retained.  These lemmas expose the exact
finite cofactor count and preserve the physical product/reflected donor.

The arithmetic API permits any positive m and any lower ordering bound last.
Using it as an exact partition over many prefixes additionally requires the
canonical nondecreasing prime-word representation; no cross-prefix disjointness
or all-target strict margin is assumed or asserted here.

Source: ExactFlickerTheorem/research/5UP_Exponent_Reciprocity_v36/REPORT.md,
sections 1-2; reciprocity.py, Grid.words and Grid.rank_count.
-/

set_option autoImplicit false

namespace FiveUP.MUR.ReciprocalCofactor

/-- The final prime respects the last prefix prime, not the entire prefix product. -/
def prefixPrimeCofactors (L U m last : ℕ) : Finset ℕ :=
  (Finset.Icc (max last (ceilDiv L m)) (U / m)).filter Nat.Prime

theorem mem_prefixPrimeCofactors {L U m last q : ℕ} (hm : 0 < m) :
    q ∈ prefixPrimeCofactors L U m last ↔
      q.Prime ∧ last ≤ q ∧ L ≤ m * q ∧ m * q ≤ U := by
  simp only [prefixPrimeCofactors, Finset.mem_filter, Finset.mem_Icc,
    max_le_iff, ceilDiv_le_iff hm, le_floorDiv_iff hm]
  tauto

/-- Exact final-prime count, including empty and reversed intervals. -/
theorem card_prefixPrimeCofactors (L U m last : ℕ) :
    (prefixPrimeCofactors L U m last).card =
      Nat.primeCounting (U / m) -
        Nat.primeCounting (max last (ceilDiv L m) - 1) := by
  exact prime_interval_card (max last (ceilDiv L m)) (U / m)

/-- One-prime prefixes recover the existing semiprime row exactly. -/
theorem prefixPrimeCofactors_single (L U p : ℕ) :
    prefixPrimeCofactors L U p p = primeCofactors L U p := rfl

/-- Physical product addresses for one prefix. -/
def prefixProductRow (L U m last : ℕ) : Finset ℕ :=
  (prefixPrimeCofactors L U m last).image (m * ·)

theorem card_prefixProductRow (L U m last : ℕ) (hm : 0 < m) :
    (prefixProductRow L U m last).card = (prefixPrimeCofactors L U m last).card := by
  apply Finset.card_image_of_injOn
  intro q _ r _ heq
  exact Nat.mul_left_cancel hm heq

/-- Every prime in the prefix tree is clipped using its physical product. -/
theorem prefixPrimeCofactors_subset {L₁ L₂ U₁ U₂ m a b : ℕ}
    (hm : 0 < m) (hL : L₁ ≤ L₂) (hU : U₂ ≤ U₁) (hab : a ≤ b) :
    prefixPrimeCofactors L₂ U₂ m b ⊆ prefixPrimeCofactors L₁ U₁ m a := by
  intro q hq
  obtain ⟨hqPrime, hlast, hlow, hhigh⟩ := (mem_prefixPrimeCofactors hm).mp hq
  exact (mem_prefixPrimeCofactors hm).mpr
    ⟨hqPrime, hab.trans hlast, hL.trans hlow, hhigh.trans hU⟩

/-- A lower bound z on the prefix product gives the complete smaller-grid horizon. -/
theorem prefix_cofactor_le_quotient {L U m last q z : ℕ}
    (hm : 0 < m) (hz : 0 < z) (hzm : z ≤ m)
    (hq : q ∈ prefixPrimeCofactors L U m last) : q ≤ U / z := by
  have hu := ((mem_prefixPrimeCofactors hm).mp hq).2.2.2
  apply (Nat.le_div_iff_mul_le hz).mpr
  have hmul := Nat.mul_le_mul_right q hzm
  simpa only [Nat.mul_comm q z] using hmul.trans hu

/-- The last-prime order guard gives the exact eligibility bound for the prefix. -/
theorem prefix_product_eligible {L U m last q : ℕ} (hm : 0 < m)
    (hq : q ∈ prefixPrimeCofactors L U m last) : m * last ≤ U := by
  obtain ⟨_, hlast, _, hU⟩ := (mem_prefixPrimeCofactors hm).mp hq
  exact (Nat.mul_le_mul_left m hlast).trans hU

/-- The final-prime row retains its exact reflected lower address. -/
def prefixAlignedCofactors (E : ℕ) (D : Finset ℕ) (L U m last : ℕ) : Finset ℕ :=
  (prefixPrimeCofactors L U m last).filter (fun q => m * q ≤ E ∧ E - m * q ∈ D)

theorem mem_prefixAlignedCofactors {E L U m last q : ℕ} {D : Finset ℕ}
    (hm : 0 < m) :
    q ∈ prefixAlignedCofactors E D L U m last ↔
      q.Prime ∧ last ≤ q ∧ L ≤ m * q ∧ m * q ≤ U ∧
        m * q ≤ E ∧ E - m * q ∈ D := by
  simp only [prefixAlignedCofactors, Finset.mem_filter, mem_prefixPrimeCofactors hm]
  tauto

theorem card_prefixAlignedCofactors_le (E : ℕ) (D : Finset ℕ) (L U m last : ℕ) :
    (prefixAlignedCofactors E D L U m last).card ≤
      Nat.primeCounting (U / m) -
        Nat.primeCounting (max last (ceilDiv L m) - 1) := by
  rw [← card_prefixPrimeCofactors]
  exact Finset.card_filter_le _ _

/-- The repeated final prime is retained as its own exact boundary event. -/
theorem last_mem_prefixPrimeCofactors {L U m last : ℕ} (hm : 0 < m) :
    last ∈ prefixPrimeCofactors L U m last ↔
      last.Prime ∧ L ≤ m * last ∧ m * last ≤ U := by
  simp only [mem_prefixPrimeCofactors hm, le_refl, true_and]

/-- Split strict new-source attachments from the repeated final source once. -/
theorem prefix_repeat_partition (L U m last : ℕ) :
    (prefixPrimeCofactors L U m last).card =
      ((prefixPrimeCofactors L U m last).filter (fun q => q = last)).card +
      ((prefixPrimeCofactors L U m last).filter (fun q => q ≠ last)).card := by
  exact (Finset.card_filter_add_card_filter_not (s := prefixPrimeCofactors L U m last)
    (fun q => q = last)).symm

/-- Appending a final prime retains the actual prefix product exactly. -/
theorem factor_word_append_product (w : List ℕ) (q : ℕ) :
    (w ++ [q]).prod = w.prod * q := by
  simp

end FiveUP.MUR.ReciprocalCofactor

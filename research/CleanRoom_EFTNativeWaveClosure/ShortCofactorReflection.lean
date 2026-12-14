module

public import Goldbach.Research.PairedContinuation.LegendrePhaseTwoLemniscateAbelAndDualPrefixBridge
public import Goldbach.Research.PairedContinuation.CenteredDivisorPhaseAndGrowingWheelBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.CenteredDivisorPhaseAndGrowingWheelBridge

@[expose] public section

/-- A late source in one square shell has its cofactor in one shared
physical interval. The last address is `2*N+1`, which can occur. -/
theorem short_source_cofactor_support (N p u : ℕ)
    (hp : 2 * p > N) (hpn : p ≤ N)
    (hlo : N * N < p * u) (hhi : p * u ≤ N * N + 2 * N) :
    N < u ∧ u ≤ 2 * N + 1 := by
  constructor
  · by_contra h
    have hu : u ≤ N := Nat.le_of_not_gt h
    have hmul := Nat.mul_le_mul hpn hu
    exact (Nat.not_le_of_gt hlo) (hmul.trans_eq (by ring))
  · by_contra h
    have hu : 2 * N + 2 ≤ u := Nat.succ_le_of_lt (Nat.lt_of_not_ge h)
    have hp2 : N + 1 ≤ 2 * p := Nat.succ_le_of_lt hp
    have hmul := Nat.mul_le_mul hp2 hu
    nlinarith

/-- Source separation by two integer addresses exceeds the entire shell
width when the common cofactor is above the square root. -/
theorem no_two_separated_short_sources (N p q u : ℕ)
    (hu : N < u) (hpq : p + 2 ≤ q)
    (hlo : N * N < p * u) (hhi : q * u ≤ N * N + 2 * N) : False := by
  have hmul := Nat.mul_le_mul_right u hpq
  nlinarith

theorem odd_source_gap (p q : ℕ) (hp : Odd p) (hq : Odd q)
    (hpq : p < q) : p + 2 ≤ q := by
  obtain ⟨a, ha⟩ := hp
  obtain ⟨b, hb⟩ := hq
  have hab : a < b := by nlinarith
  have hab' := Nat.succ_le_of_lt hab
  nlinarith

/-- The late prime source is unique at a fixed reflected cofactor.
This is a pointwise multiplicity statement on the physical shell. -/
theorem unique_short_prime_source (N p q u : ℕ) (hN : 4 ≤ N)
    (hp : p.Prime) (hq : q.Prime)
    (hpN : 2 * p > N) (hqN : 2 * q > N)
    (hpUpper : p ≤ N)
    (hpLow : N * N < p * u) (hpHigh : p * u ≤ N * N + 2 * N)
    (hqLow : N * N < q * u) (hqHigh : q * u ≤ N * N + 2 * N) :
    p = q := by
  have hpn2 : p ≠ 2 := by nlinarith
  have hqn2 : q ≠ 2 := by nlinarith
  have hpo : Odd p := hp.odd_of_ne_two hpn2
  have hqo : Odd q := hq.odd_of_ne_two hqn2
  have hu : N < u := (short_source_cofactor_support N p u hpN hpUpper hpLow hpHigh).1
  rcases lt_trichotomy p q with hpq | heq | hqp
  · exact False.elim (no_two_separated_short_sources N p q u hu
      (odd_source_gap p q hpo hqo hpq) hpLow hqHigh)
  · exact heq
  · exact False.elim (no_two_separated_short_sources N q p u hu
      (odd_source_gap q p hqo hpo hqp) hqLow hpHigh)

/-- The actual quotient cell equals the product clip at a positive source. -/
theorem short_cell_iff_physical_product (L U p u : ℕ) (hp : 0 < p) :
    L / p < u ∧ u ≤ U / p ↔ L < p * u ∧ p * u ≤ U := by
  rw [Nat.div_lt_iff_lt_mul hp, Nat.le_div_iff_mul_le hp]
  simp only [mul_comm]

/-- A physical short-source cell is a subset of the common cofactor interval. -/
theorem short_cell_subset_common_interval (N p : ℕ)
    (hp : 0 < p) (hpN : 2 * p > N) (hpUpper : p ≤ N) :
    Finset.Ioc (N * N / p) ((N * N + 2 * N) / p) ⊆
      Finset.Ioc N (2 * N + 1) := by
  intro u hu
  have hprod := (short_cell_iff_physical_product
    (N * N) (N * N + 2 * N) p u hp).mp
      (Finset.mem_Ioc.mp hu)
  exact Finset.mem_Ioc.mpr
    (short_source_cofactor_support N p u hpN hpUpper hprod.1 hprod.2)

/-- The short reflected source fiber at a fixed cofactor. -/
def shortSourceFiber (N u : ℕ) (P : Finset ℕ) : Finset ℕ :=
  P.filter (fun p => N * N < p * u ∧ p * u ≤ N * N + 2 * N)

/-- The late-prime source fiber is pointwise empty or a singleton.
This removes prime-source multiplicity from the reflected short band. -/
theorem short_prime_fiber_card_le_one (N u : ℕ) (P : Finset ℕ)
    (hN : 4 ≤ N)
    (hP : ∀ p ∈ P, p.Prime ∧ 2 * p > N ∧ p ≤ N) :
    (shortSourceFiber N u P).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro p hp q hq
  have hpm := Finset.mem_filter.mp hp
  have hqm := Finset.mem_filter.mp hq
  have hpdata := hP p hpm.1
  have hqdata := hP q hqm.1
  exact unique_short_prime_source N p q u hN hpdata.1 hqdata.1
    hpdata.2.1 hqdata.2.1 hpdata.2.2 hpm.2.1 hpm.2.2
    hqm.2.1 hqm.2.2

def shortProductClip (N p u : ℕ) : ℚ :=
  if N * N < p * u ∧ p * u ≤ N * N + 2 * N then 1 else 0

def shortSourceWeight (N u : ℕ) (P : Finset ℕ) : ℚ :=
  ∑ p ∈ P, shortProductClip N p u

theorem short_source_weight_eq_fiber_card (N u : ℕ) (P : Finset ℕ) :
    shortSourceWeight N u P = ((shortSourceFiber N u P).card : ℚ) := by
  simp [shortSourceWeight, shortSourceFiber, shortProductClip]

/-- The reflected prime-source mask is an exact zero-one weight. -/
theorem short_source_weight_le_one (N u : ℕ) (P : Finset ℕ)
    (hN : 4 ≤ N)
    (hP : ∀ p ∈ P, p.Prime ∧ 2 * p > N ∧ p ≤ N) :
    shortSourceWeight N u P ≤ 1 := by
  rw [short_source_weight_eq_fiber_card]
  exact_mod_cast short_prime_fiber_card_le_one N u P hN hP

/-- Every individual late-source quotient cell transfers onto the same
physical cofactor interval, with an exact product clip. -/
theorem short_cell_sum_on_common_interval (N p : ℕ) (f : ℕ → ℚ)
    (hp : 0 < p) (hpN : 2 * p > N) (hpUpper : p ≤ N) :
    (∑ u ∈ Finset.Ioc (N * N / p) ((N * N + 2 * N) / p), f u) =
      ∑ u ∈ Finset.Ioc N (2 * N + 1), f u * shortProductClip N p u := by
  let cell := Finset.Ioc (N * N / p) ((N * N + 2 * N) / p)
  let common := Finset.Ioc N (2 * N + 1)
  have hsubset : cell ⊆ common :=
    short_cell_subset_common_interval N p hp hpN hpUpper
  have hclip (u : ℕ) : shortProductClip N p u = if u ∈ cell then 1 else 0 := by
    have hiff : u ∈ cell ↔
        N * N < p * u ∧ p * u ≤ N * N + 2 * N := by
      simpa only [cell, Finset.mem_Ioc] using
        short_cell_iff_physical_product (N * N) (N * N + 2 * N) p u hp
    by_cases hc : u ∈ cell
    · simp [shortProductClip, hc, hiff.mp hc]
    · have hn : ¬ (N * N < p * u ∧ p * u ≤ N * N + 2 * N) :=
        fun h => hc (hiff.mpr h)
      simp [shortProductClip, hc, hn]
  calc
    _ = ∑ u ∈ cell, f u * shortProductClip N p u := by
      apply Finset.sum_congr rfl
      intro u hu
      change u ∈ cell at hu
      rw [hclip]
      simp [hu]
    _ = ∑ u ∈ common, f u * shortProductClip N p u := by
      apply Finset.sum_subset hsubset
      intro u _ hnot
      simp [hclip, hnot]

/-- Source/cofactor reflection converts thousands of short quotient
cells to one common cofactor carrier with an exact source mask. -/
theorem short_source_aggregate_reflection (N : ℕ) (P : Finset ℕ)
    (f : ℕ → ℚ)
    (hP : ∀ p ∈ P, 0 < p ∧ 2 * p > N ∧ p ≤ N) :
    (∑ p ∈ P,
      ∑ u ∈ Finset.Ioc (N * N / p) ((N * N + 2 * N) / p), f u) =
      ∑ u ∈ Finset.Ioc N (2 * N + 1), f u * shortSourceWeight N u P := by
  calc
    _ = ∑ p ∈ P, ∑ u ∈ Finset.Ioc N (2 * N + 1),
        f u * shortProductClip N p u := by
      apply Finset.sum_congr rfl
      intro p hp
      exact short_cell_sum_on_common_interval N p f
        (hP p hp).1 (hP p hp).2.1 (hP p hp).2.2
    _ = ∑ u ∈ Finset.Ioc N (2 * N + 1), ∑ p ∈ P,
        f u * shortProductClip N p u := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro u _
      simp only [shortSourceWeight, Finset.mul_sum]

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

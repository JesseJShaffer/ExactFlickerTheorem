import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic

/-!
# Exact reciprocal cofactor windows

An upper product p*q must satisfy both physical endpoint bounds.  The results
below expose this placement as an integer cofactor interval and identify its
prime cardinality with the difference of the usual prime-counting function.
Natural subtraction makes empty intervals contribute zero.  No density estimate
or existence assertion is used.
-/

set_option autoImplicit false

namespace FiveUP.MUR.ReciprocalCofactor

/-- The ceiling of a/p for positive p, written using natural arithmetic. -/
def ceilDiv (a p : ℕ) : ℕ := (a + p - 1) / p

/-- Canonical lower cofactor: respect both ordering and the lower product rail. -/
def lowerCofactor (M p : ℕ) : ℕ := max p (ceilDiv M p)

/-- Prime cofactors whose ordered products lie in the inclusive physical window. -/
def primeCofactors (M U p : ℕ) : Finset ℕ :=
  (Finset.Icc (lowerCofactor M p) (U / p)).filter Nat.Prime

/-- Reciprocal lower placement, including the boundary M=0. -/
theorem ceilDiv_le_iff {M p q : ℕ} (hp : 0 < p) :
    ceilDiv M p ≤ q ↔ M ≤ p * q := by
  simpa only [ceilDiv] using (Nat.le_mul_iff_le_right hp).symm

/-- Reciprocal upper placement. -/
theorem le_floorDiv_iff {U p q : ℕ} (hp : 0 < p) :
    q ≤ U / p ↔ p * q ≤ U := by
  simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le hp (x := q) (y := U))

/-- Strict midpoint exclusion uses floor(M/p)+1 rather than ceil(M/p). -/
theorem strict_lower_bound_iff {M p q : ℕ} (hp : 0 < p) :
    M / p + 1 ≤ q ↔ M < p * q := by
  rw [Nat.add_one_le_iff, Nat.div_lt_iff_lt_mul hp, Nat.mul_comm]

/-- Exact inclusive ordered-factor window. -/
theorem cofactor_window_iff_div_bounds {M U p q : ℕ} (hp : 0 < p) :
    lowerCofactor M p ≤ q ∧ q ≤ U / p ↔
      p ≤ q ∧ M ≤ p * q ∧ p * q ≤ U := by
  simp only [lowerCofactor, max_le_iff, ceilDiv_le_iff hp, le_floorDiv_iff hp,
    and_assoc]

/-- Exact strict-upper-rail ordered-factor window. -/
theorem strict_cofactor_window_iff_div_bounds {M U p q : ℕ} (hp : 0 < p) :
    max p (M / p + 1) ≤ q ∧ q ≤ U / p ↔
      p ≤ q ∧ M < p * q ∧ p * q ≤ U := by
  simp only [max_le_iff, strict_lower_bound_iff hp, le_floorDiv_iff hp, and_assoc]

/-- Arithmetic characterization of membership; p primality is deliberately
separate, since product clipping works for every positive contributor. -/
theorem mem_primeCofactors {M U p q : ℕ} (hp : 0 < p) :
    q ∈ primeCofactors M U p ↔
      q.Prime ∧ p ≤ q ∧ M ≤ p * q ∧ p * q ≤ U := by
  simp only [primeCofactors, Finset.mem_filter, Finset.mem_Icc,
    cofactor_window_iff_div_bounds hp]
  tauto

/-- Exact prime cardinality of any inclusive natural interval.  This statement
also handles reversed endpoints without an extra nonemptiness assumption. -/
theorem prime_interval_card (a b : ℕ) :
    ((Finset.Icc a b).filter Nat.Prime).card =
      Nat.primeCounting b - Nat.primeCounting (a - 1) := by
  have hset : (Finset.Icc a b).filter Nat.Prime =
      Nat.primesLE b \ Nat.primesLE (a - 1) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_sdiff, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨ha, hb⟩, hq⟩
      refine ⟨⟨hb, hq⟩, ?_⟩
      rintro ⟨hqa, _⟩
      have hq2 := hq.two_le
      omega
    · rintro ⟨⟨hb, hq⟩, hnot⟩
      refine ⟨⟨?_, hb⟩, hq⟩
      by_contra hqa
      exact hnot ⟨by omega, hq⟩
  rw [hset]
  by_cases hab : a - 1 ≤ b
  · rw [Finset.card_sdiff_of_subset (Nat.primesLE_mono hab)]
    simp only [Nat.primesLE_card_eq_primeCounting]
  · have hba : b ≤ a - 1 := by omega
    rw [Finset.sdiff_eq_empty_iff_subset.mpr (Nat.primesLE_mono hba)]
    rw [Finset.card_empty, Nat.sub_eq_zero_of_le (Nat.monotone_primeCounting hba)]

/-- The exact row cap: prime cofactors below the physical ceiling minus those
below the placement/order lower bound. -/
theorem card_primeCofactors (M U p : ℕ) :
    (primeCofactors M U p).card =
      Nat.primeCounting (U / p) - Nat.primeCounting (lowerCofactor M p - 1) := by
  exact prime_interval_card (lowerCofactor M p) (U / p)

/-- Clipping the product window can only remove cofactors. -/
theorem primeCofactors_subset {M₁ M₂ U₁ U₂ p : ℕ} (hp : 0 < p)
    (hM : M₁ ≤ M₂) (hU : U₂ ≤ U₁) :
    primeCofactors M₂ U₂ p ⊆ primeCofactors M₁ U₁ p := by
  intro q hq
  obtain ⟨hqPrime, hpq, hlow, hhigh⟩ := (mem_primeCofactors hp).mp hq
  exact (mem_primeCofactors hp).mpr
    ⟨hqPrime, hpq, hM.trans hlow, hhigh.trans hU⟩

/-- Cardinal monotonicity under simultaneous lower and upper clipping. -/
theorem card_primeCofactors_mono {M₁ M₂ U₁ U₂ p : ℕ} (hp : 0 < p)
    (hM : M₁ ≤ M₂) (hU : U₂ ≤ U₁) :
    (primeCofactors M₂ U₂ p).card ≤ (primeCofactors M₁ U₁ p).card := by
  exact Finset.card_le_card (primeCofactors_subset hp hM hU)

/-- The reciprocal count never exceeds the ceiling-only prime count. -/
theorem card_primeCofactors_le_ceiling (M U p : ℕ) :
    (primeCofactors M U p).card ≤ Nat.primeCounting (U / p) := by
  rw [card_primeCofactors]
  exact Nat.sub_le _ _

/-- Elementary integer-interval cap, retaining exact natural subtraction. -/
theorem card_primeCofactors_le_interval (M U p : ℕ) :
    (primeCofactors M U p).card ≤ U / p + 1 - lowerCofactor M p := by
  calc
    (primeCofactors M U p).card ≤ (Finset.Icc (lowerCofactor M p) (U / p)).card :=
      Finset.card_filter_le _ _
    _ = U / p + 1 - lowerCofactor M p := Nat.card_Icc _ _

/-- Odd prime cofactors are separated by at least two; a product window
shorter than 2*p therefore holds at most one cofactor in this ordered row. -/
theorem card_primeCofactors_le_one_of_span {M U p : ℕ}
    (hp : 3 ≤ p) (hspan : U < M + 2 * p) :
    (primeCofactors M U p).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro q hq r hr
  obtain ⟨hqPrime, hpq, hMq, hqU⟩ :=
    (mem_primeCofactors (by omega : 0 < p)).mp hq
  obtain ⟨hrPrime, hpr, hMr, hrU⟩ :=
    (mem_primeCofactors (by omega : 0 < p)).mp hr
  have hqo : q % 2 = 1 := hqPrime.eq_two_or_odd.resolve_left (by omega)
  have hro : r % 2 = 1 := hrPrime.eq_two_or_odd.resolve_left (by omega)
  have hqr : q < r + 2 := by
    by_contra h
    have h₂ : r + 2 ≤ q := by omega
    have hm := Nat.mul_le_mul_left p h₂
    nlinarith
  have hrq : r < q + 2 := by
    by_contra h
    have h₂ : q + 2 ≤ r := by omega
    have hm := Nat.mul_le_mul_left p h₂
    nlinarith
  omega

/-- Natural reflection is exact on its physical domain; the hypotheses prevent
truncated subtraction from manufacturing donor addresses. -/
theorem donor_window_iff_product_window {A B E u : ℕ}
    (hAB : A ≤ B) (hBE : B ≤ E) (hu : u ≤ E) :
    A ≤ E - u ∧ E - u ≤ B ↔ E - B ≤ u ∧ u ≤ E - A := by
  omega

/-- The sharper reciprocal window supplied by a lower-donor interval. -/
theorem reflected_cofactor_window_iff {A B E p q : ℕ}
    (hp : 0 < p) (hAB : A ≤ B) (hBE : B ≤ E) (hu : p * q ≤ E) :
    p ≤ q ∧ A ≤ E - p * q ∧ E - p * q ≤ B ↔
      lowerCofactor (E - B) p ≤ q ∧ q ≤ (E - A) / p := by
  rw [cofactor_window_iff_div_bounds hp]
  exact and_congr_right fun _ => donor_window_iff_product_window hAB hBE hu

end FiveUP.MUR.ReciprocalCofactor

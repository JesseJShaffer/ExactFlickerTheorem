module

public import Goldbach.Research.Covariant163.SignedPairFactorCancellation
public import Goldbach.Research.PronicPairBudget.ExtremisPairBudget
public import Goldbach.Research.PronicPairBudget.PronicRungBracket
public import LimitsAndBounds.PrimeGaps.MirroredGramRankCollapseCofactorHorizonAndPrefixSurfaceBridge
public import Goldbach.Research.PairedContinuation.GoldbachExtremisWeightedGramCSAndSignedOMCBridge
public import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
public import Operations.OMC.OMC5iBER_Definition

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.GoldbachCovariant163

@[expose] public section

open Finset GoldbachPronicPairBudget
open Goldbach.Research.PairedContinuation
open GoldbachExtremisWeightedGramCSAndSignedOMCBridge
open GoldbachExtremisSliverZone2AndClampedOverlapBridge
open Operations.OMC.OMC5iBER_Definition
open LimitsAndBounds.PrimeGaps.MirroredGramRankCollapseCofactorHorizonAndPrefixSurfaceBridge

variable {E q x₁ x₂ k p : ℕ} {O : Finset ℕ}

/-- Sum only over active primes. A prime dividing E gives no second exclusion. -/
def stepFactor (p k : ℕ) : ℚ :=
  if p ∣ k then pairFactorQ p true else pairFactorQ p false

/-- The spacing test in GEM-08 reads the two physical slots on every head rail. -/
theorem step_eq_slot_factor (hlt : x₁ < x₂) (hk : x₂ - x₁ = k*q)
    (hpq : p.Coprime q) :
    stepFactor p k = if x₁%p = x₂%p then pairFactorQ p true else pairFactorQ p false := by
  have he : x₁%p = x₂%p ↔ p ∣ k := by
    change x₁ ≡ x₂ [MOD p] ↔ _
    rw [Nat.modEq_iff_dvd' hlt.le,hk]
    exact ⟨hpq.dvd_of_dvd_mul_right,fun h => dvd_mul_of_dvd_left h _⟩
  simp only [stepFactor,he]

theorem head_slot_factor (hlt : x₁ < x₂) (hk : x₂ - x₁ = k*q)
    (hq : q ∈ extremisLateUnshieldedBank E) (hp : p.Prime) (hl : p ≤ icbrtNat E) :
    stepFactor p k = if x₁%p = x₂%p then pairFactorQ p true else pairFactorQ p false := by
  obtain ⟨hpr,hh,_⟩ := late_prime_bounds hq
  exact step_eq_slot_factor hlt hk ((Nat.coprime_primes hp hpr).mpr (hl.trans_lt hh).ne)

theorem oversized_excludes_step (h₂ : x₂ ∈ extremisCarrierV E) (hlt : x₁ < x₂)
    (hk : x₂-x₁ = k*q) (ho : extremisP0 E ^ 2 ≤ q*p) : ¬ p ∣ k := by
  have htop := (mem_Ico.mp (mem_filter.mp h₂).1).2
  have hd : 0 < k*q := hk ▸ Nat.sub_pos_of_lt hlt
  intro h
  have hu : q*k ≤ x₂ := by rw [mul_comm,← hk]; exact Nat.sub_le _ _
  rw [mul_comm] at ho
  exact htop.not_ge (ho.trans (cofactor_product_filter p q k x₂ hu h (Nat.pos_of_mul_pos_right hd)))

theorem damped_product (hs : O.Nonempty) (hp : ∀ p ∈ O, 5 ≤ p) :
    0 < (∏ p ∈ O, pairFactorQ p false) ∧ (∏ p ∈ O, pairFactorQ p false) < 1 := by
  induction O using Finset.induction_on with
  | empty => exact (not_nonempty_empty hs).elim
  | @insert a S ha ih =>
    obtain ⟨_,hl,hu,_⟩ := factor_strict_damping (hp _ (mem_insert_self a S))
    rw [prod_insert ha]
    rcases S.eq_empty_or_nonempty with h|h
    · rw [h,prod_empty,mul_one]
      exact ⟨hl,hu⟩
    obtain ⟨h0,h1⟩ := ih h fun b hb => hp b (mem_insert_of_mem hb)
    exact ⟨mul_pos hl h0,(mul_lt_of_lt_one_right hl h1).trans hu⟩

/-- The geometric exclusion works even for composite moduli at least five.
    Apply to any nonempty subfamily of active oversized head primes. -/
theorem oversized_prime_oneway_damping_lt_one
    (h₁ : x₁ ∈ extremisCarrierV E) (h₂ : x₂ ∈ extremisCarrierV E)
    (hlt : x₁ < x₂) (hq : q ∈ extremisLateUnshieldedBank E) (hk : x₂-x₁ = k*q)
    (hs : O.Nonempty) (ho : ∀ p ∈ O, 5 ≤ p ∧ extremisP0 E ^ 2 ≤ q*p) :
    0 < k ∧ 2 ∣ k ∧ (¬3 ∣ E → 6 ∣ k) ∧ (∀ p ∈ O, ¬ p ∣ k) ∧
    (∏ p ∈ O, stepFactor p k) = (∏ p ∈ O, pairFactorQ p false) ∧
    0 < (∏ p ∈ O, pairFactorQ p false) ∧ (∏ p ∈ O, pairFactorQ p false) < 1 := by
  have hpos : 0 < k*q := hk ▸ Nat.sub_pos_of_lt hlt
  obtain ⟨h2,h6⟩ := coincidence_step_lock h₁ h₂ hlt hq hk
  have hno (p) (h : p ∈ O) := oversized_excludes_step h₂ hlt hk (ho p h).2
  exact ⟨(Nat.pos_of_mul_pos_right hpos),h2,h6,hno,
    prod_congr rfl fun p h => ite_eq_right (hno p h),damped_product hs fun p h => (ho p h).1⟩

/-- Read the step directly from zero OMC remainders on one unshielded late ray. -/
theorem omc_oversized_pair_read (h₁ : x₁ ∈ extremisCarrierV E) (h₂ : x₂ ∈ extremisCarrierV E)
    (ha : (mkOMCComplementFiberEntry (E-x₁) q).qr.2 = 0)
    (hb : (mkOMCComplementFiberEntry (E-x₂) q).qr.2 = 0)
    (hlt : x₁ < x₂) (hq : q ∈ extremisLateUnshieldedBank E)
    (hs : O.Nonempty) (ho : ∀ p ∈ O, 5 ≤ p ∧ extremisP0 E ^ 2 ≤ q*p) :
    ∃ k, x₂-x₁ = k*q ∧ 0 < (∏ p ∈ O, stepFactor p k) ∧ (∏ p ∈ O, stepFactor p k) < 1 := by
  obtain ⟨k,hk,_⟩ := shared_late_step (arm_hit_read.mpr ⟨h₁,ha⟩)
    (arm_hit_read.mpr ⟨h₂,hb⟩) hlt hq
  obtain ⟨_,_,_,_,he,hbnd⟩ := oversized_prime_oneway_damping_lt_one h₁ h₂ hlt hq hk hs ho
  exact ⟨k,hk,by rw [he]; exact hbnd⟩

end

end ExactFlickerTheorem.Research.GoldbachCovariant163

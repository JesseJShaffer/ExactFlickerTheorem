module

public import PrimePulseGenerator.PrimePulseGeneratorSource
public import PrimePulseGenerator.PrimeKnowledgeRules
public import Topologies.PureBaseN

set_option autoImplicit false

namespace ExactFlickerTheorem.PrimePulseGenerator.SquareOnsetWaveSumBridge

@[expose] public section

open Topologies.Domains.NaturalNumbers
open Topologies.PureBaseN
open PrimePulseGeneratorSource

-- ============================================================================
-- SECTION 1: FIRST-ORDER WAVE-SUM GENERATORS (BOUND TO `#001`/`#005` + `#016`)
-- ============================================================================

/-- Sum of `g + 1` consecutive integers `[A, A + g]` (`∑_{k = A}^{A + g} k`). -/
def intervalSum (A : ℕ) : ℕ → ℕ
  | 0     => A
  | g + 1 => intervalSum A g + (A + (g + 1))

/-- Endpoint-indexed integer sum from `A` to `B` (`∑_{k = A}^{B} k`). -/
def endpointSumFromTo (A B : ℕ) : ℕ :=
  intervalSum A (B - A)

theorem intervalSum_eq_sumFromTo (A g : ℕ) :
    intervalSum A g = sumFromTo (fun k => k) A (g + 1) := by
  induction g with
  | zero => simp [intervalSum, sumFromTo]
  | succ k ih =>
    unfold intervalSum
    rw [ih, ← sumFromTo_succ]

-- ============================================================================
-- SECTION 2: SQUARE-ONSET WAVE-SUM IDENTITIES & NATIVE STAGE-2 COUPLING
-- ============================================================================

/-- Exact two-endpoint linear wave-sum identity `B^2 - A^2 = 2 * ∑_{k=A}^B k - (A + B)`. -/
theorem diff_sq_eq_two_mul_endpointSumFromTo_sub (A B : ℕ) (h : A ≤ B) :
    B * B - A * A = 2 * endpointSumFromTo A B - (A + B) := by
  unfold endpointSumFromTo
  rw [intervalSum_eq_sumFromTo]
  exact diff_sq_eq_two_mul_sumFromTo_sub h

/-- Exact interior composite gap decomposition for any positive step `g = d + 1`. -/
theorem diff_sq_eq_endpoints_add_two_mul_interiorGapSum_step (A d : ℕ) :
    (A + (d + 1)) * (A + (d + 1)) - A * A =
      (A + (A + (d + 1))) + 2 * interiorGapSum A (A + (d + 1)) ∧
    (A + (d + 1)) * (A + (d + 1)) - A * A = trapezoidWaveSum A (A + (d + 1)) :=
  diff_sq_eq_endpoints_add_two_mul_interiorGapSum (by linarith)

/-- Strict positivity of Stage-2 native `nextPrimeGapNat primes p` (`1 ≤ nextPrimeGapNat`). -/
theorem nextPrimeGapNat_pos (primes : List ℕ) (p : ℕ) :
    1 ≤ nextPrimeGapNat primes p := by
  unfold nextPrimeGapNat
  exact Nat.le_add_right 1 _

/-- Strict advance of Stage-2 native `nextPrimeNat primes p` (`p < nextPrimeNat primes p`). -/
theorem lt_nextPrimeNat (primes : List ℕ) (p : ℕ) :
    p < nextPrimeNat primes p := by
  unfold nextPrimeNat
  have h1 := nextPrimeGapNat_pos primes p
  linarith

/-- **Gate G4 Master Coupling (`#005` + `#016`, Zero Legacy `survivorProductAux`):**
    Binds Stage 2's native `nextPrimeNat primes p` and `nextPrimeGapNat primes p` directly
    to all three first-order Gate-1 square-onset wave-sum identities. -/
theorem nextPrime_sq_onset_eq_endpoints_add_interiorGapZeros (primes : List ℕ) (p : ℕ) :
    nextPrimeNat primes p * nextPrimeNat primes p - p * p =
      (p + nextPrimeNat primes p) + 2 * interiorGapSum p (nextPrimeNat primes p) ∧
    nextPrimeNat primes p * nextPrimeNat primes p - p * p =
      2 * endpointSumFromTo p (nextPrimeNat primes p) - (p + nextPrimeNat primes p) ∧
    nextPrimeNat primes p * nextPrimeNat primes p - p * p =
      trapezoidWaveSum p (nextPrimeNat primes p) := by
  have hlt : p < nextPrimeNat primes p := lt_nextPrimeNat primes p
  obtain ⟨h1, h3⟩ := diff_sq_eq_endpoints_add_two_mul_interiorGapSum hlt
  exact ⟨h1, diff_sq_eq_two_mul_endpointSumFromTo_sub p (nextPrimeNat primes p) hlt.le, h3⟩

/-- **Gate R3 (`v1.13.1`) Certified Gap Zeros Bridge (`#016` + `#018` + `#131`):**
    Whenever `primes` is an anchor-complete prime list through `p >= 3` and `p_next` is the
    immediate Bertrand-bounded successor prime (`p < p_next < 2p`), `nextPrimeNat primes p`
    is certified prime, every interior term `m` summed inside `interiorGapSum` is certified
    composite (`Not (Nat.Prime m)`), and the square-onset wave-sum identity holds identically. -/
theorem nextPrime_sq_onset_certified_gap_zeros
    {primes : List Nat} {p p_next : Nat}
    (hp : Nat.Prime p) (hp3 : 3 <= p) (hp_next : Nat.Prime p_next)
    (h_lt : p < p_next) (h_bertrand : p_next < 2 * p)
    (h_adj : forall m : Nat, p < m -> m < p_next -> Not (Nat.Prime m))
    (h_comp : PrimeKnowledgeRules.IsAnchorCompletePrimeList primes p) :
    Nat.Prime (nextPrimeNat primes p) /\
    (forall m : Nat, p < m -> m < nextPrimeNat primes p -> Not (Nat.Prime m)) /\
    nextPrimeNat primes p * nextPrimeNat primes p - p * p =
      (p + nextPrimeNat primes p) + 2 * interiorGapSum p (nextPrimeNat primes p) := by
  have heq : nextPrimeNat primes p = p_next :=
    PrimeKnowledgeRules.nextPrimeNat_eq_next_prime hp hp3 hp_next h_lt h_bertrand h_adj h_comp
  have hwave := (nextPrime_sq_onset_eq_endpoints_add_interiorGapZeros primes p).1
  refine And.intro (heq.symm ▸ hp_next) (And.intro ?_ hwave)
  intro m h1 h2
  rw [heq] at h2
  exact h_adj m h1 h2

end

#print axioms intervalSum_eq_sumFromTo
#print axioms diff_sq_eq_two_mul_endpointSumFromTo_sub
#print axioms diff_sq_eq_endpoints_add_two_mul_interiorGapSum_step
#print axioms nextPrimeGapNat_pos
#print axioms lt_nextPrimeNat
#print axioms nextPrime_sq_onset_eq_endpoints_add_interiorGapZeros
#print axioms nextPrime_sq_onset_certified_gap_zeros

end ExactFlickerTheorem.PrimePulseGenerator.SquareOnsetWaveSumBridge

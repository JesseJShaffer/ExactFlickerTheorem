import Topologies.Domains.ExactExponentDomains_PrimeEx
import LimitsAndBounds.GPFownershipRules
import Goldbach.Research.PowerBitmapClock.TwoHandSpeciesClock
import Mathlib.Data.Nat.Squarefree
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

open Topologies.Domains.ExactExponentDomains_PrimeEx LimitsAndBounds.GPFownershipRules

open PowerBitmapAndBackfillClock

theorem source_set_rank (S : Finset ℕ) (h : ∀ p ∈ S, Nat.Prime p) :
    bigOmega (∏ p ∈ S, p) = S.card := by
  induction S using Finset.induction_on with
  | empty =>
    have h0 := (clock_hyperbola (d:=1) (u:=1) le_rfl le_rfl).1
    rw [mul_one] at h0
    rw [prod_empty,card_empty]
    linarith
  | @insert p S hp ih =>
    have hs (q : ℕ) (hq : q ∈ S) := h q (mem_insert_of_mem hq)
    have hn : 0 < ∏ q ∈ S, q := prod_pos fun q hq => (hs q hq).pos
    rw [prod_insert hp,bigOmega_mul_prime_gpf (h _ (mem_insert_self ..)) hn,
      ih hs,card_insert_of_notMem hp]

theorem pure_cofactor_subsets {j : ℕ} (hj : 0 < j) (hs : Squarefree j) :
    2^bigOmega j ≤ j.divisors.card := by
  have he := source_set_rank j.primeFactors (fun _ h => Nat.prime_of_mem_primeFactors h)
  rw [Nat.prod_primeFactors_of_squarefree hs] at he
  have hr (S : Finset ℕ) (hS : S ∈ j.primeFactors.powerset) :
      (∏ p ∈ S, p).primeFactors = S :=
    Nat.primeFactors_prod (fun _ hp => Nat.prime_of_mem_primeFactors (mem_powerset.mp hS hp))
  rw [he,←card_powerset]
  apply card_le_card_of_injOn (fun S => ∏ p ∈ S, p)
  · intro S hS
    exact Nat.mem_divisors.mpr ⟨(prod_dvd_prod_of_subset _ _ (fun p => p)
      (mem_powerset.mp hS)).trans (Nat.prod_primeFactors_dvd j),hj.ne'⟩
  · intro R hR S hS heq
    rw [←hr _ hR,←hr _ hS,show (∏ p ∈ R, p) = ∏ p ∈ S, p from heq]

theorem cofactor_rank_witness {j : ℕ} (hj : 0 < j) :
    ∃ d a : ℕ, 0 < d ∧ 0 < a ∧ d^2*a=j ∧ Squarefree a ∧
      2^bigOmega j ≤ 4^bigOmega d*a.divisors.card := by
  obtain ⟨a,d,ha,hd,h,hs⟩ := Nat.sq_mul_squarefree_of_pos hj
  refine ⟨d,a,hd,ha,h,hs,?_⟩
  rw [←h,(clock_hyperbola (pow_pos hd 2) ha).1,pow_two d,(clock_hyperbola hd hd).1,
    ←two_mul,pow_add,pow_mul]
  exact Nat.mul_le_mul_left _ (pure_cofactor_subsets ha hs)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

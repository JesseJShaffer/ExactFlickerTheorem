import ReciprocalTensorGram
import ReciprocalHarmonicCost
import Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge
import Goldbach.Research.PairedContinuation.SelbergLambdaSquaredAndReversePlacementBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset
open Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge
open Goldbach.Research.PairedContinuation.SelbergLambdaSquaredAndReversePlacementBridge

variable {L U d e D : ℕ}

def headSignal (D u : ℕ) : ℚ :=
  ∑ d ∈ Icc 1 D, (1 / (d:ℚ)) * supportSignal d.primeFactors u

theorem gram_fiber_bill (A : Finset ℕ) (ha : ∀ p ∈ A, p.Prime) (D : ℕ) :
    ∑ e ∈ Icc 1 D, (1/(e:ℚ)) * (if e.primeFactors = A then phiProd A else 0) ≤ 1 := by
  simp only [mul_ite,mul_zero,← sum_filter,← sum_mul]
  have hφ : 0 < phiProd A := prod_pos fun p hp => by
    have h := (ha p hp).one_lt
    exact_mod_cast Nat.sub_pos_of_lt h
  exact (le_div_iff₀ hφ).mp (radical_fiber_inv_sum_eq_inv_phi A ha D).2

theorem gram_term_bill (hl : L ≤ U) (d e : ℕ) :
    ∑ u ∈ Ioc L U, (1 / (d:ℚ) * supportSignal d.primeFactors u) *
        (1 / (e:ℚ) * supportSignal e.primeFactors u) ≤
      (((U:ℚ)-L) * (1/(d:ℚ))) *
        ((1/(e:ℚ)) * (if e.primeFactors = d.primeFactors then phiProd d.primeFactors else 0)) +
        (supportCost d.primeFactors / d) * (supportCost e.primeFactors / e) := by
  have h := support_gram_cap (A := d.primeFactors) (B := e.primeFactors) hl
    (fun _ hp => Nat.prime_of_mem_primeFactors hp) (fun _ hp => Nat.prime_of_mem_primeFactors hp)
  refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_left h
    (by positivity : (0:ℚ) ≤ (1/(d:ℚ))*(1/(e:ℚ)))) (le_of_eq (by ring)))
  rw [mul_sum]
  exact le_of_eq (sum_congr rfl fun u _ => by ring)

theorem head_gram_cap (hl : L ≤ U) (D : ℕ) :
    ∑ u ∈ Ioc L U, headSignal D u ^ 2 ≤ ((U:ℚ)-L)*harmonicQ D + 4*(D:ℚ)^2 := by
  let a := fun n : ℕ => supportCost n.primeFactors / n
  have h0 : 0 ≤ (U:ℚ) - L := sub_nonneg.mpr (by exact_mod_cast hl)
  have hm : ∀ d ∈ Icc 1 D, ∑ e ∈ Icc 1 D, ∑ u ∈ Ioc L U,
      (1 / (d:ℚ) * supportSignal d.primeFactors u) *
      (1 / (e:ℚ) * supportSignal e.primeFactors u) ≤
      ((U:ℚ)-L)*(1/d) + a d * (∑ e ∈ Icc 1 D, a e) := by
    intro d _
    refine (sum_le_sum fun e _ => gram_term_bill hl d e).trans ?_
    rw [sum_add_distrib,←mul_sum,←mul_sum]
    apply add_le_add_left
    exact mul_le_of_le_one_right (by positivity)
      (gram_fiber_bill _ (fun _ hp => Nat.prime_of_mem_primeFactors hp) _)
  simp only [headSignal,sq,sum_mul,mul_sum]
  rw [sum_comm]
  simp only [sum_comm (s := Ioc L U) (t := Icc 1 D)]
  rw [sum_comm]
  refine (sum_le_sum hm).trans ?_
  rw [sum_add_distrib,←mul_sum,←sum_mul]
  have hpos : 0 ≤ ∑ d ∈ Icc 1 D, a d := sum_nonneg fun d _ => by
    unfold a supportCost
    positivity
  have he : ∑ d ∈ Icc 1 D, a d ≤ 2*(D:ℚ) := total_support_cost D
  have ht := mul_self_le_mul_self hpos he
  unfold harmonicQ
  linarith

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

module

public import FTDM_Orthogonal_WaveModulator.BurauGapRepresentation
public import LimitsAndBounds.PrimeGaps.FAPAPrimorialContinuationAndValuationBridge
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

set_option autoImplicit false
namespace ExactFlickerTheorem.Run44.ValuationConditionedFAPAGramAndPrimeEXBandBridge
open FTDM_Orthogonal_WaveModulator.BurauGapRepresentation
open scoped BigOperators
@[expose] public section

def maskedDepthCount (S : Finset ℤ) (p k : ℕ) : ℤ :=
  ∑ x ∈ S, depthPulse p k x

def maskedDelta (S : Finset ℤ) (p k : ℕ) : ℤ :=
  (p : ℤ) * maskedDepthCount S p (k + 1) - maskedDepthCount S p k

theorem maskedDelta_eq_band_sum (S : Finset ℤ) (p k : ℕ) :
    maskedDelta S p k = ∑ x ∈ S, depthBand p k x := by
  unfold maskedDelta maskedDepthCount depthBand
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]

theorem masked_depthBand_gram_offdiag (S : Finset ℤ) (p k l : ℕ) (h : k < l) :
    (∑ x ∈ S, depthBand p k x * depthBand p l x) = ((p : ℤ) - 1) * maskedDelta S p l := by
  calc
    _ = ∑ x ∈ S, ((p : ℤ) - 1) * depthBand p l x :=
      Finset.sum_congr rfl (fun x _ => depthBand_mul_of_lt p x h)
    _ = _ := by rw [← Finset.mul_sum, ← maskedDelta_eq_band_sum]

theorem masked_depthBand_gram_diag (S : Finset ℤ) (p k : ℕ) :
    (∑ x ∈ S, depthBand p k x * depthBand p k x) =
      ((p : ℤ) - 1) * maskedDepthCount S p k + ((p : ℤ) - 2) * maskedDelta S p k := by
  calc
    _ = ∑ x ∈ S, (p : ℤ) * ((p : ℤ) - 2) * depthPulse p (k + 1) x + depthPulse p k x := by
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [← pow_two, depthBand_sq]
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      unfold maskedDepthCount maskedDelta
      ring

/-- Here m counts the even shells 2,4,...,2m. The strict cutoff is 2(m+1). -/
theorem pointwise_primeEX_even_valuation_depthBand_telescope (p m : ℕ) (x : ℤ) :
    ((p : ℤ) + 1) * (∑ i ∈ Finset.range m,
      (depthPulse p (2*i+2) x - depthPulse p (2*i+3) x)) =
    depthPulse p 1 x - depthPulse p (2*m+1) x +
      ∑ i ∈ Finset.range m, (depthBand p (2*i+1) x - depthBand p (2*i+2) x) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, ih]
    rw [show 2 * (m + 1) + 1 = 2*m+3 by ring]
    unfold depthBand
    rw [show 2*m+1+1 = 2*m+2 by ring, show 2*m+2+1 = 2*m+3 by ring]
    ring

def maskedEvenStrict (S : Finset ℤ) (p m : ℕ) : ℤ :=
  ∑ x ∈ S, ∑ i ∈ Finset.range m, (depthPulse p (2*i+2) x - depthPulse p (2*i+3) x)

theorem masked_primeEX_even_valuation_imbalance (S : Finset ℤ) (p m : ℕ) :
    ((p : ℤ) + 1) * maskedEvenStrict S p m =
      maskedDepthCount S p 1 - maskedDepthCount S p (2*m+1) +
        ∑ i ∈ Finset.range m, (maskedDelta S p (2*i+1) - maskedDelta S p (2*i+2)) := by
  have hs : (∑ x ∈ S, ∑ i ∈ Finset.range m,
      (depthBand p (2*i+1) x - depthBand p (2*i+2) x)) =
      ∑ i ∈ Finset.range m, (maskedDelta S p (2*i+1) - maskedDelta S p (2*i+2)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_sub_distrib, ← maskedDelta_eq_band_sum, ← maskedDelta_eq_band_sum]
  unfold maskedEvenStrict
  rw [Finset.mul_sum]
  calc
    _ = ∑ x ∈ S, (depthPulse p 1 x - depthPulse p (2*m+1) x +
          ∑ i ∈ Finset.range m, (depthBand p (2*i+1) x - depthBand p (2*i+2) x)) :=
      Finset.sum_congr rfl (fun x _ => pointwise_primeEX_even_valuation_depthBand_telescope p m x)
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hs] <;> rfl

end
end ExactFlickerTheorem.Run44.ValuationConditionedFAPAGramAndPrimeEXBandBridge

import AnalyticLiftedTensor
import ReciprocalTensorGram
import ReciprocalHarmonicGram
import ReciprocalHarmonicCost
import Goldbach.Research.PairedContinuation.SelbergLambdaSquaredAndReversePlacementBridge
import Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset
open Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge
open Goldbach.Research.PairedContinuation.SelbergLambdaSquaredAndReversePlacementBridge

noncomputable section

variable {F D d e : ℕ} {T B : ℝ} {L : (ℕ → ℚ) →ₗ[ℚ] ℝ}

theorem lifted_support_pair (h : ∀ m : ℕ, 1 ≤ m → m ≤ F → |L (gridBit m) - T/m| ≤ B)
    (hb : 0 ≤ B) (hw : D^2 ≤ F) (hd : d ∈ Icc 1 D) (he : e ∈ Icc 1 D) :
    L (fun u => supportSignal d.primeFactors u * supportSignal e.primeFactors u) ≤
    T * (↑(if e.primeFactors = d.primeFactors then phiProd d.primeFactors else 0:ℚ):ℝ) +
      B * (↑(supportCost d.primeFactors * supportCost e.primeFactors):ℝ) := by
  let S := d.primeFactors
  let V := e.primeFactors
  have hs : ∀ p ∈ S, p.Prime := fun _ hp => Nat.prime_of_mem_primeFactors hp
  have hv : ∀ p ∈ V, p.Prime := fun _ hp => Nat.prime_of_mem_primeFactors hp
  have hp : ∀ p ∈ S ∪ V, p.Prime := fun p h => (mem_union.mp h).elim (hs p) (hv p)
  have hw' : 1*(∏ p ∈ S ∪ V, p) ≤ F := by
    rw [one_mul]
    have h1 : 0 < ∏ p ∈ S ∩ V, p := prod_pos fun p h => (hs p (mem_inter.mp h).1).pos
    refine (Nat.le_mul_of_pos_right _ h1).trans ?_
    rw [prod_union_inter]
    exact (Nat.mul_le_mul ((Nat.le_of_dvd (mem_Icc.mp hd).1 (Nat.prod_primeFactors_dvd d)).trans
      (mem_Icc.mp hd).2) ((Nat.le_of_dvd (mem_Icc.mp he).1 (Nat.prod_primeFactors_dvd e)).trans
      (mem_Icc.mp he).2)).trans (by rwa [sq] at hw)
  have hc := lifted_tensor_error L (pairAmplitude S V) h hp (le_refl (1:ℕ))
    (fun p h => (hp p h).not_dvd_one) hw'
  rw [gram_coefficient hs hv,Nat.cast_one,div_one] at hc
  have hh : pinnedTensor 1 (S ∪ V) (pairAmplitude S V) =
      fun u => supportSignal S u * supportSignal V u := by
    funext u
    rw [pinnedTensor,ite_eq_left (one_dvd u),support_gram_read]
  rw [hh] at hc
  exact (sub_le_iff_le_add'.mp (abs_le.mp hc).2).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left (Rat.cast_le.mpr (support_bill_pair hs V)) hb) _)

theorem lifted_head_gram (h : ∀ m : ℕ, 1 ≤ m → m ≤ F → |L (gridBit m) - T/m| ≤ B)
    (hb : 0 ≤ B) (ht : 0 ≤ T) (hw : D^2 ≤ F) :
    L (fun u => headSignal D u ^ 2) ≤ T*(harmonicQ D:ℝ) + B * (4*(D:ℝ)^2) := by
  let a := fun n : ℕ => (supportCost n.primeFactors:ℝ) / n
  let v := fun d e : ℕ => fun u => supportSignal d.primeFactors u * supportSignal e.primeFactors u
  let w := fun d e : ℕ => (1/(d:ℚ)) * (1/(e:ℚ))
  have hs : (fun u => headSignal D u ^ 2) =
      ∑ d ∈ Icc 1 D, ∑ e ∈ Icc 1 D, w d e • v d e := by
    funext u
    simp only [headSignal,sq,sum_mul,mul_sum,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,w,v]
    exact sum_congr rfl fun d _ => sum_congr rfl fun e _ => by ring
  have hh (d : ℕ) (hd : d ∈ Icc 1 D) :
      (∑ e ∈ Icc 1 D, (w d e:ℝ) * L (v d e)) ≤
        T*(1/(d:ℝ)) + B*a d * ∑ e ∈ Icc 1 D, a e := by
    let u := fun e : ℕ => 1/(e:ℚ) *
      (if e.primeFactors = d.primeFactors then phiProd d.primeFactors else 0)
    have h0 : ∑ e ∈ Icc 1 D, (u e:ℝ) ≤ 1 := by
      rw [←Rat.cast_sum]
      exact_mod_cast gram_fiber_bill d.primeFactors (fun _ hp => Nat.prime_of_mem_primeFactors hp) D
    refine le_trans ?_ (add_le_add_left (mul_le_of_le_one_right
      (show 0 ≤ T*(1/(d:ℝ)) by positivity) h0) _)
    rw [mul_sum,mul_sum,←sum_add_distrib]
    refine sum_le_sum fun e he => ?_
    have h1 := mul_le_mul_of_nonneg_left (lifted_support_pair h hb hw hd he)
      (show 0 ≤ (w d e:ℝ) by unfold w; positivity)
    refine h1.trans_eq ?_
    simp only [u,w,a,Rat.cast_mul,Rat.cast_div,Rat.cast_one,Rat.cast_natCast]
    ring
  rw [hs,map_sum]
  simp only [map_sum,map_smul,Rat.smul_def]
  refine (sum_le_sum hh).trans ?_
  rw [sum_add_distrib,←mul_sum,←sum_mul,←mul_sum]
  have he : ∑ d ∈ Icc 1 D, a d ≤ 2*(D:ℝ) := by
    simpa only [Rat.cast_sum,Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_natCast,a]
      using (Rat.cast_le (K:=ℝ)).mpr (total_support_cost D)
  have h0 : 0 ≤ ∑ d ∈ Icc 1 D, a d := sum_nonneg fun d _ => by
    unfold a supportCost
    positivity
  have ht' := mul_le_mul_of_nonneg_left (mul_self_le_mul_self h0 he) hb
  unfold harmonicQ
  push_cast
  linarith only [ht']

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

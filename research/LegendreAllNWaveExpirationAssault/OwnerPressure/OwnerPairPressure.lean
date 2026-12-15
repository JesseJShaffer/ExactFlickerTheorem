import OwnerSweep
import ContactPriorPrice
import Goldbach.Research.GoldbachCondX1RowSpaceAndBDHFano.GoldbachCondX1RowSpaceDualAndSignedCrossRoom

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset GoldbachCondX1RowSpaceAndBDHFano

def sweepWidth (A : Finset ℕ) (a : ℚ) (p : ℕ) := a + (ownerRest A (p-1)).card
def sweepShare (A : Finset ℕ) (a : ℚ) (p : ℕ) :=
  (priorOwner A p).card / sweepWidth A a p

/-- Select labels at which the fraction removed is unusually large. -/
def pressureSet (A S : Finset ℕ) (a : ℚ) (j : ℕ) :=
  S.filter fun p => (j:ℚ)/(8*p) < sweepShare A a p

/-- Only pairs of different physical addresses contribute. -/
def pairPressure (A S : Finset ℕ) (a : ℚ) (j : ℕ) :=
  ∑ p ∈ pressureSet A S a j,
    (p:ℚ)*(priorOwner A p).offDiag.card / sweepWidth A a p ^ 2

variable {A S : Finset ℕ} {a : ℚ} {j p : ℕ}

theorem pressure_share_floor (hs : (∑ q ∈ S, (1:ℚ)/q) ≤ 63/10)
    (hd : 2*(j:ℚ) ≤ ∑ q ∈ S, sweepShare A a q) :
    97/80*(j:ℚ) ≤ ∑ q ∈ pressureSet A S a j, sweepShare A a q := by
  have he : (∑ q ∈ S, sweepShare A a q) ≤
      (∑ q ∈ pressureSet A S a j, sweepShare A a q) +
      (j:ℚ)/8 * ∑ q ∈ S, (1:ℚ)/q := by
    rw [pressureSet,sum_filter,mul_sum,←sum_add_distrib]
    refine sum_le_sum fun q _ => ?_
    split
    · exact le_add_of_nonneg_right (by positivity)
    · rename_i ht
      rw [zero_add]
      exact (le_of_not_gt ht).trans_eq (by ring)
  linarith only [hd,he,mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (j:ℚ)/8)]

theorem pressure_many (hj : 1 ≤ j) (hp : p ∈ pressureSet A S a j)
    (h0 : 0 < p) (ha : 100*(p:ℚ) ≤ a) : 10 ≤ (priorOwner A p).card := by
  have hw : 100*(p:ℚ) ≤ sweepWidth A a p :=
    ha.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have hm : 0 < sweepWidth A a p := lt_of_lt_of_le (by positivity) hw
  have hh := (div_lt_div_iff₀ (by positivity : (0:ℚ) < 8*p) hm).mp (mem_filter.mp hp).2
  have hu : (1:ℚ) ≤ j := by exact_mod_cast hj
  by_contra! h
  have hv : ((priorOwner A p).card:ℚ) < 10 := by exact_mod_cast h
  linarith only [hh,mul_le_mul_of_nonneg_right hu hm.le,hw,
    mul_lt_mul_of_pos_right hv (by positivity : (0:ℚ) < 8*p),Nat.cast_nonneg (α:=ℚ) p]

theorem pressure_pair_cell (hc : 10 ≤ (priorOwner A p).card) (a : ℚ) :
    (sweepShare A a p)^2 / (1/(p:ℚ)) ≤
      10/9 * ((p:ℚ)*(priorOwner A p).offDiag.card / sweepWidth A a p^2) := by
  let d := (priorOwner A p).card
  have hd : 10 ≤ (d:ℚ) := by exact_mod_cast hc
  have hu : d ≤ d*d := Nat.le_mul_of_pos_right _ (lt_of_lt_of_le (by norm_num) hc)
  have hg : (d:ℚ)^2 ≤ 10/9*((d:ℚ)*d-d) := by nlinarith only [hd]
  rw [sweepShare,div_pow,div_div_eq_mul_div,div_one,div_mul_eq_mul_div,offDiag_card,
    Nat.cast_sub hu,Nat.cast_mul,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  change (d:ℚ)^2*p ≤ 10/9*(p*(d*d-(d:ℚ)))
  linarith only [mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg (α:=ℚ) p)]

theorem pressure_pair_floor (hj : 1 ≤ j)
    (hs : (∑ q ∈ S, (1:ℚ)/q) ≤ 63/10)
    (ha : ∀ p ∈ S, 0 < p ∧ 100*(p:ℚ) ≤ a)
    (hd : 2*(j:ℚ) ≤ ∑ q ∈ S, sweepShare A a q) :
    (j:ℚ)^2 < 5 * pairPressure A S a j := by
  let P := pressureSet A S a j
  let w (p : ℕ) := (1:ℚ)/p
  have hp (p) (h : p ∈ P) := ha p (mem_filter.mp h).1
  have hw (p) (h : p ∈ P) : 0 < w p := by
    have := (hp p h).1
    unfold w
    positivity
  have hm (T : Finset ℕ) (ht : T ⊆ P) : (∑ p ∈ T, w p) ≤ 63/10 :=
    le_trans (sum_le_sum_of_subset_of_nonneg (ht.trans (filter_subset _ _))
      (fun _ _ _ => by unfold w; positivity)) hs
  have he := signed_mass_cs P (sweepShare A a) w (fun p h => (hw p h).le)
    (fun p h e => False.elim ((hw p h).ne' e))
  have hl := he.trans (mul_le_mul_of_nonneg_right
    (max_le (hm _ (filter_subset _ _)) (hm _ (filter_subset _ _)))
    (sum_nonneg fun p h => div_nonneg (sq_nonneg _) (hw p h).le))
  have hu : (∑ p ∈ P, (sweepShare A a p)^2 / w p) ≤ 10/9 * pairPressure A S a j := by
    rw [pairPressure,mul_sum]
    exact sum_le_sum fun p h => pressure_pair_cell
      (pressure_many hj h (hp p h).1 (hp p h).2) a
  have ht := pow_le_pow_left₀ (by positivity) (pressure_share_floor hs hd) 2
  have h0 : 0 < (j:ℚ)^2 := by have : 0 < j := hj; positivity
  unfold P at hl hu
  linarith only [hu,hl,ht,h0]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

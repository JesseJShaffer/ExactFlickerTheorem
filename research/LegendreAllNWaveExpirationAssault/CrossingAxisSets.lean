import OwnerCrossingLabel
import DescendingLabelSources
import LimitsAndBounds.LPFownershipRules
import Mathlib.Data.Nat.Squarefree
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

open LimitsAndBounds.LPFownershipRules

def outerAxis (U D : ℕ) :=
  (Ioc D (Nat.sqrt U)).filter fun a => Squarefree a ∧ lpfCofactor a ≤ D

def innerAxis (U D : ℕ) := Ioc D (U/(D+1))

theorem crossing_coordinates {D N U p a : ℕ} (hd : 0 < D) (hn : D^4 ≤ N)
    (hp : p ∈ Ioc N U) (ha : a ∈ crossingLabels p D) :
    p=a*(p/a) ∧ a ∈ outerAxis U D ∧ p/a ∈ innerAxis U D ∧ lpfOf a ≤ lpfOf (p/a) := by
  obtain ⟨hx,hy⟩ := mem_Ioc.mp hp
  obtain ⟨hl,hb,he,hs,h0⟩ := crossing_axes
    ((Nat.pow_le_pow_right hd (by norm_num : 3 ≤ 4)).trans_lt (hn.trans_lt hx)) ha
  have hu : a ≤ U.sqrt := by
    rcases h0 with hq|hq
    · exact hq.2.trans (Nat.sqrt_le_sqrt hy)
    exact hq.trans (Nat.le_sqrt.mpr (by rw [←pow_two,←pow_mul];exact hn.trans (hx.le.trans hy)))
  obtain ⟨_,_,hsq,hpred,_⟩ := mem_filter.mp (mem_filter.mp ha).1
  refine ⟨he.symm,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl,hu⟩,hsq,hpred⟩,
    mem_Ioc.mpr ⟨hb,(Nat.le_div_iff_mul_le (Nat.succ_pos D)).mpr ?_⟩,hs⟩
  rw [mul_comm]
  exact (Nat.mul_le_mul_right _ hl).trans (he.le.trans hy)

theorem crossing_product {U D a b : ℕ} (hd : 0 < D) (ha : a ∈ outerAxis U D)
    (hb : b ∈ innerAxis U D) (h : lpfOf a ≤ lpfOf b) :
    a ∈ crossingLabels (a*b) D := by
  obtain ⟨hv,hw,hp⟩ := mem_filter.mp ha
  have hu := (mem_Ioc.mp hv).1
  have h1 : 1 < b := lt_of_le_of_lt hd (mem_Ioc.mp hb).1
  have ht : 0 < a := hd.trans hu
  have hs : a < a*b := by simpa using Nat.mul_lt_mul_of_pos_left h1 ht
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr
    ⟨dvd_mul_right ..,(ht.trans hs).ne'⟩,lt_of_le_of_lt hd hu,hw,hp,Or.inr ?_⟩,hu,hs.ne⟩
  rwa [Nat.mul_div_cancel_left _ ht]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

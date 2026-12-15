import DescendingLabelSources
import ReversibleLabelStep
import OwnerCrossingLabel
import Topologies.Domains.ExactExponentDomains_PrimeEx
import LimitsAndBounds.GPFownershipRules
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

open Topologies.Domains.ExactExponentDomains_PrimeEx LimitsAndBounds.GPFownershipRules


def labelSpin (a : ℕ) : ℤ := (-1)^bigOmega a

theorem linked_neutral {x D : ℕ} (hx : D < x) :
    (∑ d ∈ risingLabels x D, labelSpin d) + ∑ a ∈ linkedLabels x D, labelSpin a = 0 := by
  apply eq_neg_iff_add_eq_zero.mp
  rw [←sum_neg_distrib]
  have h := labels_reversible hx
  refine sum_bij (fun d _ => advanceLabel x d) (fun _ hd => h.1 hd)
    (fun _ hd _ he h' => h.2.1 hd he h') (fun _ ha => by obtain ⟨d,hd,he⟩ := h.2.2 ha; exact ⟨d,hd,he⟩) ?_
  intro d hd
  obtain ⟨hu,_,_,_,_,hp,_⟩ := rising_spec hx hd
  simp [labelSpin,advanceLabel,bigOmega_mul_prime_gpf hp hu,pow_succ]

theorem short_crossing_balance {x D : ℕ} (hd : 1 ≤ D) (hx : D^2 < x) :
    (∑ d ∈ shortLabels x D, labelSpin d) + ∑ a ∈ crossingLabels x D, labelSpin a =
      if x.Prime then 1 else 0 := by
  have ht := (Nat.le_self_pow (by norm_num : (2:ℕ)≠0) D).trans_lt hx
  have hsub : risingLabels x D ⊆ shortLabels x D := filter_subset _ _
  have hs : (linkedLabels x D).filter (fun a => a≤D) =
      shortLabels x D \ risingLabels x D := by
    ext a
    rw [mem_filter,mem_sdiff,linked_small ht]
  have ht' := sum_filter_add_sum_filter_not (linkedLabels x D) (fun a => a≤D) labelSpin
  simp only [hs,not_le] at ht'
  have hh := sum_filter_add_sum_filter_not ((linkedLabels x D).filter fun a => D<a)
    (fun a => a=x) labelSpin
  have hc : (((linkedLabels x D).filter fun a => D<a).filter fun a => ¬a=x)
      = crossingLabels x D := by ext; simp [crossingLabels,and_assoc]
  rw [hc,sum_filter] at hh
  have he : (∑ a ∈ (linkedLabels x D).filter (fun a => D<a),
      if a=x then labelSpin a else 0) = -(if x.Prime then (1:ℤ) else 0) := by
    simp only [sum_ite_eq',mem_filter,linked_terminal hd hx]
    by_cases hp : x.Prime
    · simp [ht,hp,labelSpin,bigOmega_prime_eq_one hp]
    simp [hp]
  rw [he] at hh
  linarith only [sum_sdiff hsub (f:=labelSpin),linked_neutral ht,ht',hh]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

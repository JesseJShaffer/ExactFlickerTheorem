import CrossingAxisSets
import OwnerCrossingLabel
import LimitsAndBounds.LPFownershipRules
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

open LimitsAndBounds.LPFownershipRules

def orderedCrossings (N U D : ℕ) :=
  (innerAxis U D ×ˢ outerAxis U D).filter fun v =>
    lpfOf v.2 ≤ lpfOf v.1 ∧ v.2*v.1 ∈ Ioc N U

theorem axes_sum {G : Type} [AddCommMonoid G] {N U D : ℕ} (hd : 0 < D) (hn : D^4 ≤ N) (f : ℕ → ℕ → G) :
    (∑ p ∈ Ioc N U, ∑ a ∈ crossingLabels p D, f p a) =
      ∑ v ∈ orderedCrossings N U D, f (v.2*v.1) v.2 := by
  rw [sum_sigma']
  refine sum_bij' (fun v _ => (v.1/v.2,v.2)) (fun v _ => ⟨v.2*v.1,v.2⟩) ?_ ?_ ?_ ?_ ?_
  · intro v hv
    obtain ⟨hp,ha⟩ := mem_sigma.mp hv
    obtain ⟨he,ha',hb',hs⟩ := crossing_coordinates hd hn hp ha
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hb',ha'⟩,hs,he ▸ hp⟩
  · intro v hv
    obtain ⟨h,hs,hp⟩ := mem_filter.mp hv
    obtain ⟨hb,ha⟩ := mem_product.mp h
    exact mem_sigma.mpr ⟨hp,crossing_product hd ha hb hs⟩
  · rintro ⟨p,a⟩ hv
    obtain ⟨hp,ha⟩ := mem_sigma.mp hv
    have he : p=a*(p/a) := (crossing_coordinates hd hn hp ha).1
    change (⟨a*(p/a),a⟩ : Σ _ : ℕ, ℕ) = ⟨p,a⟩
    rw [←he]
  · rintro ⟨b,a⟩ hv
    have ha : a ∈ outerAxis U D := (mem_product.mp (mem_filter.mp hv).1).2
    have ht := hd.trans (mem_Ioc.mp (mem_filter.mp ha).1).1
    exact Prod.ext (Nat.mul_div_cancel_left b ht) rfl
  intro v hv
  obtain ⟨hp,ha⟩ := mem_sigma.mp hv
  exact congrArg (fun p => f p v.2) (crossing_coordinates hd hn hp ha).1

theorem axes_by_source {G : Type} [AddCommMonoid G] (N U D : ℕ) (f : ℕ → ℕ → G) :
    (∑ v ∈ orderedCrossings N U D, f (v.2*v.1) v.2) =
      ∑ b ∈ innerAxis U D, ∑ a ∈ (outerAxis U D).filter (fun a => lpfOf a ≤ lpfOf b),
        if a*b ∈ Ioc N U then f (a*b) a else 0 := by
  rw [orderedCrossings,sum_filter,sum_product]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_filter]
  refine sum_congr rfl fun a _ => ?_
  simp only [ite_and]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

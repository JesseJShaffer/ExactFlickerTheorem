import DescendingLabelSources
import LimitsAndBounds.LPFownershipRules
import Mathlib.Data.Nat.Squarefree
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


open LimitsAndBounds.LPFownershipRules

/-- At the last strike the remaining label keeps its own first source. -/
def crossingLabels (x D : ℕ) :=
  (linkedLabels x D).filter fun a => D < a ∧ a ≠ x

theorem linked_terminal {x D : ℕ} (hd : 1 ≤ D) (hx : D^2 < x) :
    x ∈ linkedLabels x D ↔ x.Prime := by
  have ht := (Nat.le_self_pow (by norm_num : (2:ℕ)≠0) D).trans_lt hx
  have h1 := hd.trans_lt ht
  have h0 := (Nat.zero_lt_one.trans h1)
  constructor
  · intro h
    have hh := (mem_filter.mp h).2.2.2.1
    by_contra hp
    have hs : x.minFac*x.minFac ≤ x := by
      rw [←pow_two]
      exact Nat.minFac_sq_le_self h0 hp
    have he : x.minFac ≤ lpfCofactor x := (Nat.le_div_iff_mul_le
      (Nat.minFac_prime h1.ne').pos).mpr hs
    have hv := Nat.mul_le_mul (he.trans hh) hh
    exact hx.not_ge (by rw [pow_two,←lpfOf_mul_lpfCofactor x];exact hv)
  intro hp
  have hq : lpfCofactor x=1 := by
    rw [lpfCofactor,hp.minFac_eq,Nat.div_self h0]
  exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_refl _,h0.ne'⟩,h1,
    hp.prime.squarefree,hq.le.trans hd,Or.inl rfl⟩

theorem crossing_axes {x D a : ℕ} (hd : D^3 < x) (hc : a ∈ crossingLabels x D) :
    D < a ∧ D < x/a ∧ a*(x/a)=x ∧
    lpfOf a ≤ lpfOf (x/a) ∧ (a.Prime ∧ a ≤ x.sqrt ∨ a ≤ D^2) := by
  obtain ⟨hh,hD,hne⟩ := mem_filter.mp hc
  obtain ⟨hv,h1,_,hu,hl⟩ := mem_filter.mp hh
  have hv' := (Nat.mem_divisors.mp hv).1
  have hx := (Nat.mem_divisors.mp hv).2
  have he := Nat.mul_div_cancel' hv'
  have hb : 0 < x/a := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hx) hv')
    (Nat.pos_of_mem_divisors hv)
  have hm := hl.resolve_left hne
  have hs : lpfOf a ≤ x/a := hm.trans (Nat.minFac_le hb)
  by_cases hp : a.Prime
  · have ha : a ≤ x/a := hp.minFac_eq.ge.trans hs
    exact ⟨hD,hD.trans_le ha,he,hm,Or.inl ⟨hp,Nat.le_sqrt.mpr
      ((Nat.mul_le_mul_left a ha).trans he.le)⟩⟩
  have hs' : a.minFac ≤ lpfCofactor a := (Nat.le_div_iff_mul_le
    (Nat.minFac_prime h1.ne').pos).mpr (by
      rw [←pow_two]
      exact Nat.minFac_sq_le_self (Nat.pos_of_mem_divisors hv) hp)
  have h2 : a ≤ D^2 := by
    rw [←lpfOf_mul_lpfCofactor a,pow_two]
    exact Nat.mul_le_mul (hs'.trans hu) hu
  have hb' : D < x/a := by
    by_contra! hl'
    rw [pow_succ] at hd
    exact hd.not_ge (he.ge.trans (Nat.mul_le_mul h2 hl'))
  exact ⟨hD,hb',he,hm,Or.inr h2⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

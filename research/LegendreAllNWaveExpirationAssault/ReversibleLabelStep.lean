import DescendingLabelSources
import LimitsAndBounds.LPFownershipRules
import Mathlib.Data.Nat.Squarefree
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


open LimitsAndBounds.LPFownershipRules

theorem linked_recovers {x D a : ℕ} (ha : a ∈ linkedLabels x D) :
    lpfCofactor a ∈ risingLabels x D ∧ advanceLabel x (lpfCofactor a) = a := by
  obtain ⟨hv,h1,hs,hb,hl⟩ := mem_filter.mp ha
  obtain ⟨hd,hx⟩ := Nat.mem_divisors.mp hv
  have hp : (lpfOf a).Prime := Nat.minFac_prime h1.ne'
  let s := lpfOf a
  let d := lpfCofactor a
  have he : s*d=a := lpfOf_mul_lpfCofactor a
  have hda : d ∣ a := he ▸ (dvd_mul_left _ _)
  have hu : 0 < d := Nat.pos_of_dvd_of_pos hda (by linarith : 0<a)
  have hq : d=1 ∨ s < lpfOf d := least_strict_of_squarefree hp
    (congrArg lpfOf he) (he.symm ▸ hs)
  have ht : x/d=s*(x/a) := Nat.div_eq_of_eq_mul_right hu (by
    rw [←mul_assoc,mul_comm d s,he]
    exact (Nat.mul_div_cancel' hd).symm)
  have hm : lpfOf (x/d) = s := by
    rw [ht]
    apply least_of_order hp
    exact hl.imp_left (fun h => by rw [h,Nat.div_self (Nat.pos_of_ne_zero hx)])
  have hv : d ∈ shortLabels x D :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨hu,hb⟩,hda.trans hd,hs.squarefree_of_dvd hda⟩
  refine ⟨mem_filter.mpr ⟨hv,?_⟩,?_⟩
  · change d=1 ∨ lpfOf (x/d)<lpfOf d
    rwa [hm]
  change lpfOf (x/d)*d=a
  rwa [hm]

theorem labels_reversible {x D : ℕ} (hd : D < x) :
    Set.BijOn (advanceLabel x) (risingLabels x D) (linkedLabels x D) := by
  refine ⟨fun _ h => rising_links hd h,?_,?_⟩
  · intro d h e g he
    have h1 := (rising_spec hd h).2.2.2.2.2.2.2
    have h2 := (rising_spec hd g).2.2.2.2.2.2.2
    exact h1.symm.trans ((congrArg lpfCofactor he).trans h2)
  intro a ha
  exact ⟨_,linked_recovers ha⟩

theorem linked_small {x D a : ℕ} (hd : D < x) :
    a ∈ linkedLabels x D ∧ a ≤ D ↔
      a ∈ shortLabels x D ∧ a ∉ risingLabels x D := by
  constructor
  · rintro ⟨ha,hh⟩
    obtain ⟨hv,h1,hs,_,hl⟩ := mem_filter.mp ha
    have hx := (Nat.mem_divisors.mp hv).1
    refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨h1.le,hh⟩,hx,hs⟩,?_⟩
    intro h
    have hm := hl.resolve_left (hh.trans_lt hd).ne
    exact hm.not_gt ((mem_filter.mp h).2.resolve_left h1.ne')
  · rintro ⟨h,ha⟩
    obtain ⟨hb,hv,hs⟩ := mem_filter.mp h
    obtain ⟨hl,hh⟩ := mem_Icc.mp hb
    have h1 := lt_of_le_of_ne hl (Ne.symm (fun he => ha (mem_filter.mpr ⟨h,Or.inl he⟩)))
    have ht := (Nat.div_le_self a a.minFac).trans hh
    exact ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hv,(Nat.zero_le D |>.trans_lt hd).ne'⟩,
      h1,hs,ht,Or.inr (le_of_not_gt fun he => ha (mem_filter.mpr ⟨h,Or.inr he⟩))⟩,hh⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

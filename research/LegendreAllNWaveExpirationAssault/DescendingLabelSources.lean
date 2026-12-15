import LimitsAndBounds.LPFownershipRules
import Mathlib.Data.Nat.Squarefree
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


open LimitsAndBounds.LPFownershipRules

def shortLabels (x D : ℕ) := (Icc 1 D).filter (fun d => d ∣ x ∧ Squarefree d)

def risingLabels (x D : ℕ) := (shortLabels x D).filter fun d =>
  d=1 ∨ lpfOf (x/d) < lpfOf d

def linkedLabels (x D : ℕ) := x.divisors.filter fun a =>
  1 < a ∧ Squarefree a ∧ lpfCofactor a ≤ D ∧ (a=x ∨ lpfOf a ≤ lpfOf (x/a))

def advanceLabel (x d : ℕ) := lpfOf (x/d)*d

theorem least_of_order {s d : ℕ} (hp : s.Prime) (hl : d=1 ∨ s ≤ lpfOf d) :
    lpfOf (s*d) = s := by
  rcases hl with rfl|hl
  · rw [mul_one,lpfOf,hp.minFac_eq]
  have hh := Nat.minFac_prime (show s*d ≠ 1 from
    fun he => hp.ne_one (Nat.dvd_one.mp (he ▸ (show s ∣ s*d from dvd_mul_right _ _))))
  refine le_antisymm (Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right _ _)) ?_
  obtain h|h := hh.dvd_mul.mp (Nat.minFac_dvd (s*d))
  · exact ((Nat.prime_dvd_prime_iff_eq hh hp).mp h).ge
  exact hl.trans (Nat.minFac_le_of_dvd hh.two_le h)

theorem least_strict_of_squarefree {s d : ℕ} (hp : s.Prime)
    (he : lpfOf (s*d)=s) (hs : Squarefree (s*d)) :
    d=1 ∨ s < lpfOf d := by
  by_cases h : d=1
  · exact Or.inl h
  right
  have hp' := Nat.minFac_prime h
  have h1 : s ≤ d.minFac :=
    he.ge.trans (Nat.minFac_le_of_dvd hp'.two_le (dvd_mul_of_dvd_right (Nat.minFac_dvd _) _))
  apply lt_of_le_of_ne h1
  intro hh
  apply (hp.coprime_iff_not_dvd.mp (Nat.squarefree_mul_iff.mp hs).1)
  rw [hh]
  exact Nat.minFac_dvd _

theorem rising_spec {x D d : ℕ} (hx : D < x) (hd : d ∈ risingLabels x D) :
    1 ≤ d ∧ d ≤ D ∧ d ∣ x ∧ Squarefree d ∧ 1 < x/d ∧
      (lpfOf (x/d)).Prime ∧ lpfOf (advanceLabel x d) = lpfOf (x/d) ∧
      lpfCofactor (advanceLabel x d) = d := by
  obtain ⟨hs,h⟩ := mem_filter.mp hd
  obtain ⟨hb,hv,hw⟩ := mem_filter.mp hs
  obtain ⟨hu,hl⟩ := mem_Icc.mp hb
  have hp : 1 < x/d := by
    have hh := Nat.mul_div_cancel' hv
    exact lt_of_not_ge fun he => (hl.trans_lt hx).not_ge
      (hh ▸ (show d*(x/d) ≤ d by simpa using Nat.mul_le_mul_left d he))
  have hp' : (lpfOf (x/d)).Prime := Nat.minFac_prime hp.ne'
  have he := least_of_order hp' (h.imp_right fun hh => hh.le)
  refine ⟨hu,hl,hv,hw,hp,hp',he,?_⟩
  change advanceLabel x d / lpfOf (advanceLabel x d) = d
  rw [advanceLabel,he,Nat.mul_div_cancel_left _ hp'.pos]

theorem rising_links {x D d : ℕ} (hx : D < x) (hd : d ∈ risingLabels x D) :
    advanceLabel x d ∈ linkedLabels x D := by
  obtain ⟨hu,hl,hv,hw,_,hp,he,hc⟩ := rising_spec hx hd
  let s := lpfOf (x/d)
  let a := advanceLabel x d
  have ha : 1 < a := hp.one_lt.trans_le (Nat.le_mul_of_pos_right s hu)
  have h1 : a ∣ x := by
    rw [show a=d*s from Nat.mul_comm _ _]
    exact (Nat.dvd_div_iff_mul_dvd hv).mp (Nat.minFac_dvd _)
  have hc' : s.Coprime d := by
    apply hp.coprime_iff_not_dvd.mpr
    intro hs
    obtain h|h := (mem_filter.mp hd).2
    · exact hp.ne_one (Nat.dvd_one.mp (h ▸ hs))
    exact h.not_ge (Nat.minFac_le_of_dvd hp.two_le hs)
  refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨h1,(le_trans (Nat.zero_le _) hl |>.trans_lt hx).ne'⟩,
    ha,(Nat.squarefree_mul hc').mpr ⟨hp.prime.squarefree,hw⟩,hc.le.trans hl,?_⟩
  by_cases h : a=x
  · exact Or.inl h
  right
  have hb : x/a ≠ 1 := by
    intro hh
    have ht := Nat.mul_div_cancel' h1
    rw [hh,mul_one] at ht
    exact h ht
  have ht : x/d = s*(x/a) := Nat.div_eq_of_eq_mul_right hu (by
    rw [←mul_assoc,mul_comm d s]
    exact (Nat.mul_div_cancel' h1).symm)
  rw [he]
  apply Nat.minFac_le_of_dvd (Nat.minFac_prime hb).two_le
  exact (Nat.minFac_dvd _).trans ⟨s,ht.trans (Nat.mul_comm _ _)⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

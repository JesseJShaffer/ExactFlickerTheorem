import CutPrice
import PowerHalf
import PowerGuard
import Goldbach.Research.LegendreReciprocalTurnover.TurnPulse
import Goldbach.Research.PowerBitmapClock.PowerStretchBackfill
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar
open Topologies.Domains.ExactExponentDomains_PrimeEx
variable {N b c d u : ℕ} {a : ℕ × ℕ}
open PowerBitmapAndBackfillClock

def returnPairs (N b c : ℕ) :=
  (factorPairs 2 N).filter fun a => a.1*a.2 ∈ tierCarrier N b ∧
    c < a.1 ∧ smallOmega a.1 = 1 ∧ a.1.Coprime a.2

def returnBases (N c : ℕ) :=
  (Ioc c N).filter fun d => Odd d ∧ smallOmega d = 1

theorem return_base (ha : a ∈ returnPairs N b c) :
    a.1 ∈ returnBases N c ∧ Odd a.2 := by
  obtain ⟨hf,_,hc,hw,_⟩ := mem_filter.mp ha
  obtain ⟨hs,_,hd⟩ := mem_factorPairs.mp hf
  obtain ⟨hi,ho⟩ := mem_filter.mp hs
  obtain ⟨hl,hr⟩ := Nat.coprime_mul_iff_left.mp ho
  have hn : a.1 ≤ N := by
    by_contra! h
    have hu := (mem_Ioc.mp hi).2
    exact (show a.1*a.2 < (N+1)*(N+1) by nlinarith only [hu]).not_ge
      (Nat.mul_le_mul h (h.trans hd))
  exact ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hc,hn⟩,Nat.coprime_two_right.mp hl,hw⟩,
    Nat.coprime_two_right.mp hr⟩

theorem return_card (hb : 2 ≤ b) (hc : 1 ≤ c) :
    (returnPairs N b c).card = laterCount N b c := by
  have hv : Set.MapsTo (fun a : ℕ × ℕ => a.1*a.2) (returnPairs N b c) (tierCarrier N b) :=
    fun _ ha => (mem_filter.mp ha).2.1
  rw [card_eq_sum_card_fiberwise hv,laterCount]
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨hi,hr⟩ := mem_filter.mp (mem_sdiff.mp hx).1
  have ho : x.Coprime 2 := Nat.coprime_two_right.mpr (Nat.not_even_iff_odd.mp
    fun he => (above_bank_iff.mp hr _ Nat.prime_two (even_iff_two_dvd.mp he)).not_ge hb)
  rw [later_short_count hi]
  refine card_bij (fun a _ => a.1) ?_ ?_ ?_
  · intro a ha
    obtain ⟨hh,he⟩ := mem_filter.mp ha
    obtain ⟨hf,_,hc',hw,hc0⟩ := mem_filter.mp hh
    have h1 : 0 < a.1 := Nat.zero_lt_of_lt hc'
    have hu := (mem_Ioc.mp (mem_filter.mp (return_base hh).1).1).2
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨(placed_digit_iff hi).mpr ⟨h1,hu,he ▸ dvd_mul_right _ _⟩,
      ?_⟩,hc',hw⟩
    rw [←he,Nat.mul_div_cancel_left _ h1]
    exact hc0
  · rintro ⟨a,v⟩ ha ⟨d,u⟩ hd he
    change a = d at he
    subst d
    have hh := (mem_filter.mp ha).2.trans (mem_filter.mp hd).2.symm
    have hp : 0 < a := Nat.zero_lt_of_lt (mem_filter.mp (mem_filter.mp ha).1).2.2.1
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hp hh)
  intro d hd
  obtain ⟨hd',hl,hw⟩ := mem_filter.mp hd
  obtain ⟨hp,hdc⟩ := mem_filter.mp hd'
  obtain ⟨h0,hn,dv⟩ := (placed_digit_iff hi).mp hp
  have he := Nat.mul_div_cancel' dv
  have hdu : d < x/d := by
    by_contra! h
    exact (mem_Ioc.mp hi).1.not_ge
      (he.ge.trans (Nat.mul_le_mul hn (h.trans hn)))
  refine ⟨(d,x/d),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_factorPairs.mpr ?_,?_⟩,he⟩,rfl⟩
  · exact ⟨mem_filter.mpr ⟨he.symm ▸ hi,he.symm ▸ ho⟩,hc.trans_lt hl,hdu⟩
  exact ⟨he.symm ▸ hx,hl,hw,hdc⟩


end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

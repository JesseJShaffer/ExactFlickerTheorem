import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Topologies.ModularSignatures
import Goldbach.Research.LegendreReciprocalTurnover.TurnPulse
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit
import Topologies.Domains.ExactExponentDomains_PrimeEx

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar
open Topologies.ModularSignatures Topologies.Domains.ExactExponentDomains_PrimeEx
variable {N b x d z : ℕ}

theorem reflected_signature (hx : x ∈ shellSet N) (hd : d ∈ properFMSZeroSet x) :
    x/d ∈ properFMSZeroSet x ∧ x/(x/d) = d ∧ (d ≤ N ↔ N < x/d) := by
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hx
  obtain ⟨h2,hlt,dv⟩ := mem_properFMSZeroSet_iff.mp hd
  have hp : 0 < d := by linarith
  have he := Nat.mul_div_cancel' dv
  have ht : 1 < x/d := by
    apply lt_of_mul_lt_mul_left' (a:=d)
    simpa only [mul_one,he] using hlt
  refine ⟨mem_properFMSZeroSet_iff.mpr ⟨ht,Nat.div_lt_self
    (Nat.zero_lt_of_lt hl) h2,Nat.div_dvd_of_dvd dv⟩,?_,?_⟩
  · exact Nat.div_div_self dv (Nat.zero_lt_of_lt hl).ne'
  constructor
  · intro h
    exact lt_of_not_ge fun hv => hl.not_ge (he.ge.trans (Nat.mul_le_mul h hv))
  intro h
  exact le_of_not_gt fun hd' =>
    (by nlinarith only [hu] : x < (N+1)*(N+1)).not_ge ((Nat.mul_le_mul hd' h).trans he.le)

theorem fms_short_half (h2 : 2 ≤ b) (hN : 1 ≤ N) (hx : x ∈ headRows N b) :
    2*((placedDigits N x b N).card + 1) = divisorCountTau x := by
  obtain ⟨hm,hr⟩ := mem_filter.mp hx
  have hl := (mem_Ioc.mp hm).1
  have hn := (Nat.le_mul_self N).trans_lt hl
  let F := properFMSZeroSet x
  have he : F.filter (· ≤ N) = placedDigits N x b N := by
    ext d
    rw [mem_filter,placed_digit_iff hm,mem_properFMSZeroSet_iff]
    constructor
    · rintro ⟨⟨hd,_,hv⟩,hu⟩
      have hr' : isZRough b d := fun p hp h => hr p hp (h.trans hv)
      exact ⟨(above_head hd hr').trans_le (Nat.minFac_le (by linarith)),hu,hv⟩
    rintro ⟨hd,hu,hv⟩
    exact ⟨⟨h2.trans hd.le,hu.trans_lt hn,hv⟩,hu⟩
  have hc : (F.filter (· ≤ N)).card = (F.filter (fun d => ¬d ≤ N)).card := by
    refine card_bij' (fun d _ => x/d) (fun d _ => x/d) ?_ ?_ ?_ ?_
    · intro d hd
      obtain ⟨hv,h⟩ := mem_filter.mp hd
      have hh := reflected_signature hm hv
      exact mem_filter.mpr ⟨hh.1,(hh.2.2.mp h).not_ge⟩
    · intro d hd
      obtain ⟨hv,h⟩ := mem_filter.mp hd
      have hh := reflected_signature hm hv
      exact mem_filter.mpr ⟨hh.1,le_of_not_gt (fun hc => h (hh.2.2.mpr hc))⟩
    all_goals exact fun d hd => (reflected_signature hm (mem_filter.mp hd).1).2.1
  have ht := card_filter_add_card_filter_not (s:=F) (· ≤ N)
  rw [←hc,he] at ht
  have hf : F.card + 2 = divisorCountTau x :=
    t7_properFMSZeroSet_card_add_two_eq_tau (hN.trans_lt hn)
  linarith only [ht,hf]

theorem fms_two_bands (h2 : 2 ≤ b) (hN : 1 ≤ N) (hz : b ≤ z) (hu : z ≤ N)
    (hx : x ∈ headRows N b) :
    2*((placedDigits N x b z).card + (placedDigits N x z N).card + 1) =
      divisorCountTau x := by
  have hm := (mem_filter.mp hx).1
  have he : placedDigits N x b N = placedDigits N x b z ∪ placedDigits N x z N := by
    ext d
    simp only [placed_digit_iff hm,mem_union]
    exact ⟨fun h => (le_or_gt d z).imp (fun l => ⟨h.1,l,h.2.2⟩)
        (fun l => ⟨l,h.2⟩),
      fun h => h.elim (fun h => ⟨h.1,h.2.1.trans hu,h.2.2⟩) (fun h => ⟨hz.trans_lt h.1,h.2⟩)⟩
  have hd : Disjoint (placedDigits N x b z) (placedDigits N x z N) := by
    exact disjoint_left.mpr fun _ ha hc =>
      ((placed_digit_iff hm).mp hc).1.not_ge ((placed_digit_iff hm).mp ha).2.1
  rw [←card_union_of_disjoint hd,←he,fms_short_half h2 hN hx]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

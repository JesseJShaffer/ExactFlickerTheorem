import Goldbach.Research.LegendreOppositeRails.OppositeReturn
import Goldbach.Research.LegendreConicPairs.PairReceiver
import Goldbach.Research.LegendreConicPairs.PairSources
import Goldbach.Research.LegendreConicPairs.PairTiles
import Goldbach.Research.LegendreConicPairs.ChartCharacters
import Goldbach.Research.LegendreConicPairs.ParentRails
import Goldbach.Research.LegendreGammaSigns.RailContent
import Goldbach.Research.CubicRSC.NestingDollRSC
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.LegendreReciprocalBands.ReciprocalSourceBands
import Goldbach.Research.LegendreReciprocalBands.ReciprocalPlacedPairs

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar
variable {N x p q : ℕ}

/-- A simultaneous rejection identifies a unique address by the lifted
quotient. Its third factor is a prime in the accepted subgroup. -/
theorem opposite_pair_return (hx : x ∈ conicScreen N N.sqrt)
    (hp : p ∈ oppositeMarks x) (hq : q ∈ oppositeMarks x) (hd : p ≠ q) :
    mixedAddress N p q = x ∧ oppositeMarks x = {p,q} ∧
    ∃ r : ℕ, x=p*q*r ∧ r.Prime ∧ N.sqrt < r ∧ railAccept x r := by
  have he := (mem_filter.mp hx).1
  obtain ⟨hi,hu⟩ := mem_filter.mp he
  have hc := rail_six_unit hu
  obtain ⟨hp0,hp1⟩ := mem_filter.mp hp
  obtain ⟨hq0,hq1⟩ := mem_filter.mp hq
  obtain ⟨pp,pu,pd⟩ := (proper_read_on_shell hi).mp hp0
  obtain ⟨qp,qu,qd⟩ := (proper_read_on_shell hi).mp hq0
  rw [conic_sources hx] at hp0 hq0
  have hl : N < p*q := (Nat.lt_succ_sqrt N).trans_le (Nat.mul_le_mul
    (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hp0).1).1).1
    (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hq0).1).1).1)
  have hdv := ((Nat.coprime_primes pp qp).mpr hd).mul_dvd_of_dvd_of_dvd pd qd
  have hi' := long_column_address hi
    (hc.of_dvd_right (show 2 ∣ 6 by norm_num)).odd_of_right hl hdv
  refine ⟨by rw [mixedAddress,Nat.div_div_eq_div_mul,mul_comm q p,hi'],?_⟩
  obtain ⟨r,hr⟩ := hdv
  have hpp : railAccept x (p*q) := by
    have hm := chart_sign_mul (chart_label hu) p q
    rw [chart_sign_accept x (hc.of_dvd_left pd),chart_sign_accept x (hc.of_dvd_left qd),
      chart_sign_accept x (hc.of_dvd_left (show p*q ∣ x from ⟨r,hr⟩)),ite_eq_right hp1,
      ite_eq_right hq1] at hm
    by_contra hh
    norm_num [hh] at hm
  have hr' : railAccept x r := parent_return hu (hr.trans (mul_comm ..)) hpp
  have h1 : 1 < r := lt_of_not_ge fun h => (mem_Ioc.mp hi).1.not_ge
    (hr.trans_le ((Nat.mul_le_mul (Nat.mul_le_mul pu qu) h).trans_eq (mul_one _)))
  have hrn : r ≤ N := le_of_not_gt fun h =>
    (show x < (N+1)*(N+1) by nlinarith only [(mem_Ioc.mp hi).2]).not_ge
      ((Nat.mul_le_mul hl h).trans_eq hr.symm)
  have hv : (r,p*q) ∈ properSplits x :=
    mem_properSplits.mpr ⟨(mul_comm ..).trans hr.symm,h1,hrn.trans_lt hl⟩
  obtain ⟨hh,hh',_⟩ := short_split_screen hi (mem_filter.mp hx).2 hv
  have hpr := ((proper_read_on_shell hi).mp hh).1
  refine ⟨?_,r,hr,hpr,hh',hr'⟩
  ext a
  rw [mem_insert,mem_singleton]
  constructor
  · intro h
    obtain ⟨ha,hn⟩ := mem_filter.mp h
    obtain ⟨ap,_,ax⟩ := (proper_read_on_shell hi).mp ha
    rw [hr,ap.dvd_mul,ap.dvd_mul] at ax
    rcases ax with (h|h)|h
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq ap pp).mp h)
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq ap qp).mp h)
    rw [(Nat.prime_dvd_prime_iff_eq ap hpr).mp h] at hn
    exact False.elim (hn hr')
  rintro (rfl|rfl)
  · exact hp
  exact hq

theorem opposite_pair_limit (hx : x ∈ conicScreen N N.sqrt) :
    (oppositeMarks x).card ≤ 2 := by
  by_cases h : 1 < (oppositeMarks x).card
  · obtain ⟨p,hp,q,hq,hd⟩ := one_lt_card.mp h
    exact (card_eq_two.mpr ⟨p,q,hd,(opposite_pair_return hx hp hq hd).2.1⟩).le
  exact (le_of_not_gt h).trans (by norm_num)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

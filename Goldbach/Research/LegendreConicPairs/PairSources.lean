import Goldbach.Research.LegendreConicPairs.PairInventory
import Goldbach.Research.LegendreConicPairs.PairReceiver
import Goldbach.Research.LegendreConicPairs.ArcMultiplicity
import Goldbach.Research.LegendreGammaCrossing.CrossoverFloor
import Goldbach.Research.LegendreGammaCrossing.RailCells
import Goldbach.Research.CubicRSC.NestingDollRSC
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit
import Goldbach.Research.LegendreReciprocalBands.ReciprocalSourceBands
import Goldbach.Research.LegendreReciprocalBands.ReciprocalPlacedPairs
import Goldbach.Research.PairedContinuation.FourthRootGeodeFacesAndRankTwoSpeciesBridge
import PrimePulseGenerator.PrimePulseGeneratorSource

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar PrimePulseGenerator.PrimePulseGeneratorSource
open Goldbach.Research.PairedContinuation.FourthRootGeodeFacesAndRankTwoSpeciesBridge
variable {N x p u : ℕ}

theorem short_split_screen (hi : x ∈ shellSet N) (hs : isZRough N.sqrt x)
    (h : (p,u) ∈ properSplits x) :
    p ∈ actualProperSources x ∧ N.sqrt < p ∧ N < u := by
  obtain ⟨he,h1,h2⟩ := mem_properSplits.mp h
  change p*u = x at he
  change 1 < p at h1
  change p < u at h2
  obtain ⟨hl,hh⟩ := mem_Ioc.mp hi
  have hn : p ≤ N := le_of_not_gt fun h3 =>
    (show N*N+2*N < (N+1)*(N+1) by nlinarith).not_ge
      (((Nat.mul_le_mul h3 (Nat.le_trans h3 h2.le)).trans he.le).trans hh)
  have hu : N < u := lt_of_not_ge fun h3 => hl.not_ge (he.symm.trans_le (Nat.mul_le_mul hn h3))
  have h0 := Nat.one_le_of_lt hl
  have hd : p ∣ x := ⟨u,he.symm⟩
  have hp := (short_pulse_proper (d:=p) hi hs).mpr
    ⟨h1,hn,(bPulse_eq_one_iff_dvd (Nat.one_le_of_lt h1) (by simpa using h0)).mpr (by simpa)⟩
  have hpr := ((proper_read_on_shell hi).mp hp).1
  exact ⟨hp,lt_of_not_ge fun h3 =>
    hs p (mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.two_le,h3⟩,hpr⟩) hd,hu⟩

theorem short_split_total (hi : x ∈ shellSet N) (hs : isZRough N.sqrt x) :
    (properSplits x).card = (actualProperSources x).card := by
  refine card_bij' (fun a _ => a.1) (fun p _ => (p,x/p)) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨a,b⟩ h
    exact (short_split_screen hi hs h).1
  · intro p hp
    obtain ⟨ha,hb,hd⟩ := (proper_read_on_shell hi).mp hp
    have he := Nat.mul_div_cancel' hd
    exact mem_properSplits.mpr ⟨he,ha.one_lt,show p < x/p from lt_of_not_ge fun hh =>
      (mem_Ioc.mp hi).1.not_ge (he.symm.trans_le (Nat.mul_le_mul hb (hh.trans hb)))⟩
  · rintro ⟨p,u⟩ h
    obtain ⟨he,h1,_⟩ := mem_properSplits.mp h
    exact Prod.ext rfl (show x/p = u by rw [←he,Nat.mul_div_cancel_left _ (Nat.one_le_of_lt h1)])

theorem full_competitors_eq_sources (hx : x ∈ fullRows N) (hs : isZRough N.sqrt x) :
    (railCells N x).card - 1 = (actualProperSources x).card := by
  have hi := (mem_filter.mp (mem_filter.mp hx).1).1
  obtain ⟨h2,hn⟩ := shell_bounds hi
  rw [←short_split_total hi hs]
  have he := twice_properSplits h2 hn
  have ht := rail_total_divisors hx
  exact Nat.sub_eq_of_eq_add (by linarith only [he,ht])

theorem conic_source_total (N : ℕ) :
    conicBill N N.sqrt =
      ∑ x ∈ conicScreen N N.sqrt, (fullCells N x).card * (actualProperSources x).card := by
  apply sum_congr rfl
  intro x hx
  by_cases h : (fullCells N x).card = 0
  · simp only [h,zero_mul]
  obtain ⟨v,hv⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
  obtain ⟨hr,hs⟩ := mem_filter.mp hx
  have hf : x ∈ fullRows N := mem_filter.mpr ⟨hr,v,mem_filter.mp hv⟩
  exact congrArg ((fullCells N x).card * ·) (full_competitors_eq_sources hf hs)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

import EvenLabelEnergy
import ComplementMatching
import LiftedColumns
import Goldbach.Research.LegendreReciprocalBands.ReciprocalCatalan
import LiftedSupply
import Goldbach.Research.SemiprimeDifference
import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.LegendreReciprocalTurnover.TurnPulse
import Goldbach.Research.LegendreReciprocalTurnover.TurnResidual
import Goldbach.Research.LegendreReciprocalBands.ReciprocalSourceBands
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection
import Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard
import LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence
import PrimePulseGenerator.PrimePulseGeneratorSource

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar Goldbach.Research.SemiprimeDifference
open Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard
open LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence
open PrimePulseGenerator.PrimePulseGeneratorSource

variable {N b d : ℕ} {i : Contact}

theorem label_shear {A : ℕ} (hA : 1 ≤ A) (hi : i ∈ contacts N b) :
    ∃ W : WaveShearQuotientWitness, W.A = A ∧ W.cardinal = i.2 ∧ W.d = i.1+1 ∧
      W.isZeroFiberHit ∧ W.d+W.u_cof = evenLabel i := by
  obtain ⟨W,ha,hd,hn,_⟩ := mkWaveShearQuotientWitness A hA (i.1+1) (Nat.succ_pos _) i.2
  have hz := (zeroFiberHit_iff_dvd W).mpr
    (by rw [hd,hn]; exact (mem_filter.mp (mem_sigma.mp hi).2).2)
  have hu := hz.2
  rw [hd,hn] at hu
  refine ⟨W,ha,hn,hd,hz,?_⟩
  rw [hd,evenLabel,hu,Nat.mul_div_cancel_left _ (Nat.succ_pos _)]

theorem label_predecessor (hn : 4 ≤ N) (h2 : 2 ≤ b) (hi : i ∈ contacts N b) :
    i.2 - (i.1 * (i.2/(i.1+1)-1) - 1) = evenLabel i := by
  obtain ⟨hs,_,_,_,he,hx⟩ := contact_coordinates h2 hi
  have hp : 2 ≤ i.1+1 := le_trans (show 2 ≤ N.sqrt from Nat.le_sqrt.mpr hn) hs.le
  have hu : 2 ≤ i.2/(i.1+1) := by
    have hl := (mem_Ioc.mp hx).1
    have hz := (contact_coordinates h2 hi).2.1.trans (grid_root_le N)
    by_contra! h
    nlinarith
  simpa only [he,Nat.add_sub_cancel,evenLabel] using product_sub_shifted_predecessors hp hu

/-- The second strike lives on the same physical slot. The formula also
works when d and the first owner coincide. -/
theorem complement_pulse (h2 : 2 ≤ b) (hi : i ∈ contacts N b) (hd : 1 ≤ d) :
    bPulse (d*(i.1+1)) (N*N) (i.2-N*N) = 1 ↔ d ∣ evenLabel i - (i.1+1) := by
  obtain ⟨_,_,_,_,he,hx⟩ := contact_coordinates h2 hi
  rw [he] at hx
  have h0 := (mem_Ioc.mp hx).1
  have heq := Nat.add_sub_of_le h0.le
  have hp := Nat.succ_pos i.1
  have hv : i.2 % (i.1+1) = 0 :=
    Nat.mod_eq_zero_of_dvd (mem_filter.mp (mem_sigma.mp hi).2).2
  rw [bPulse_eq_one_iff_dvd (Nat.mul_pos hd hp) (by rw [heq]; exact Nat.one_le_of_lt h0),
    heq,Nat.dvd_iff_mod_eq_zero,lifted_remainder_eq _ _ _ hp hd,hv,zero_add,
    mul_eq_zero,or_iff_right hp.ne',evenLabel,Nat.add_sub_cancel_left,Nat.dvd_iff_mod_eq_zero]

def complementDigits (N b : ℕ) (i : Contact) :=
  (Ioc (gridRoot N) N).filter fun d => d ∣ evenLabel i - (i.1+1) ∧
    ∀ r ∈ placedDigits N i.2 b N.sqrt, ¬r ∣ d

theorem complement_digits_exact (h2 : 2 ≤ b) (hs : b ≤ N.sqrt)
    (hi : i ∈ contacts N b) : complementDigits N b i = outerBand N i.2 := by
  obtain ⟨ht,ha⟩ := mem_sigma.mp hi
  obtain ⟨hx,hp⟩ := mem_filter.mp ha
  obtain ⟨hx,hr⟩ := mem_filter.mp hx
  have hu := upper_digits hx hr (show 1 ≤ b by linarith) hs
  have hv := (mem_Ioc.mp hx).1
  ext d
  constructor
  · rintro h
    obtain ⟨hl,hd,h⟩ := mem_filter.mp h
    have hu' := (complement_pulse h2 hi (Nat.zero_lt_of_lt (mem_Ioc.mp hl).1)).mpr hd
    rw [bPulse_eq_one_iff_dvd (Nat.mul_pos (Nat.zero_lt_of_lt (mem_Ioc.mp hl).1)
      (Nat.succ_pos _)) (by rw [Nat.add_sub_of_le hv.le];exact Nat.one_le_of_lt hv),
      Nat.add_sub_of_le hv.le] at hu'
    rw [←hu]
    exact mem_filter.mpr ⟨(placed_digit_iff hx).mpr ⟨(mem_Ioc.mp hl).1,(mem_Ioc.mp hl).2,
      (dvd_mul_right ..).trans hu'⟩,h⟩
  intro h
  have hd : d ∈ placedUpper N b i.2 := hu.symm ▸ h
  obtain ⟨hl,hn,hdv⟩ := (placed_digit_iff hx).mp (mem_filter.mp hd).1
  have hdp := ((proper_read_on_shell hx).mp (mem_filter.mp h).1).1
  rw [←Nat.mul_div_cancel' hp] at hdv
  have hne : ¬d ∣ i.1+1 := fun h => ((show i.1+1 ≤ gridRoot N from (mem_Ico.mp ht).2).trans_lt hl).not_ge
    (Nat.le_of_dvd (Nat.succ_pos _) h)
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl,hn⟩,by
    rw [evenLabel,Nat.add_sub_cancel_left]
    exact (hdp.dvd_mul.mp hdv).resolve_left hne,(mem_filter.mp hd).2⟩

theorem complement_sign_read (h2 : 2 ≤ b) (hs : b ≤ N.sqrt) (hi : i ∈ contacts N b) :
    upperSign N i.2 = 1 - ((complementDigits N b i).card:ℤ) := by
  rw [complement_digits_exact h2 hs hi,upperSign]

/-- Every upper digit is spent at most once in a given label neighborhood. -/
theorem disjoint_complement_digits (h2 : 2 ≤ b) (t : ℕ) :
    (labelSlice N b t : Set Contact).PairwiseDisjoint (complementDigits N b) := by
  rintro ⟨a,x⟩ hi ⟨c,y⟩ hj hne
  obtain ⟨hi,ha⟩ := mem_filter.mp hi
  obtain ⟨hj,hc⟩ := mem_filter.mp hj
  change a = t at ha
  change c = t at hc
  subst a c
  apply disjoint_left.mpr
  intro r hr hs
  obtain ⟨hr,dr,_⟩ := mem_filter.mp hr
  obtain ⟨_,ds,_⟩ := mem_filter.mp hs
  simp only [evenLabel,Nat.add_sub_cancel_left] at dr ds
  obtain ⟨hl,_,_,hu,_,hx⟩ := contact_coordinates h2 hi
  obtain ⟨_,_,_,hv,_,hy⟩ := contact_coordinates h2 hj
  have ht : N < (t+1)*r := (Nat.lt_succ_sqrt N).trans_le
    (Nat.mul_le_mul hl ((show N.sqrt ≤ gridRoot N from outer_cut_ge N).trans_lt (mem_Ioc.mp hr).1))
  obtain ⟨u,du⟩ := dr
  obtain ⟨v,dv⟩ := ds
  change x/(t+1) = r*u at du
  change y/(t+1) = r*v at dv
  change Odd (x/(t+1)) at hu
  change Odd (y/(t+1)) at hv
  change (t+1)*(x/(t+1)) ∈ shellSet N at hx
  change (t+1)*(y/(t+1)) ∈ shellSet N at hy
  rw [du] at hu hx
  rw [dv] at hv hy
  rw [←mul_assoc] at hx hy
  have huv := exterior_odd_once ht (Nat.odd_mul.mp hu).2 (Nat.odd_mul.mp hv).2 hx hy
  have e : x/(t+1) = y/(t+1) := du.trans (by rw [dv,huv])
  have ex : t+1 ∣ x := (mem_filter.mp (mem_sigma.mp hi).2).2
  have ey : t+1 ∣ y := (mem_filter.mp (mem_sigma.mp hj).2).2
  have hxy := (Nat.mul_div_cancel' ex).symm.trans
    ((congrArg (fun d => (t+1)*d) e).trans (Nat.mul_div_cancel' ey))
  exact hne (by rw [hxy])

theorem label_distinct_charge (h2 : 2 ≤ b) (hs : b ≤ N.sqrt) {t : ℕ}
    (ht : t ∈ Ico N.sqrt (gridRoot N)) :
    earlyCharge N b (t+1) = ((labelSlice N b t).card:ℤ) -
      ((labelSlice N b t).biUnion (complementDigits N b)).card := by
  rw [←label_slice_sum ht,card_biUnion (disjoint_complement_digits h2 t),
    sum_congr (s₁:=labelSlice N b t) rfl (fun _ hi => complement_sign_read h2 hs (mem_filter.mp hi).1),
    sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,Nat.cast_sum]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

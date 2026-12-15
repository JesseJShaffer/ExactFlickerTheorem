import OwnerPairClip
import OwnerPriorGram
import ContactPriorPrice
import ContactScale
import CrossingRulerThreshold
import ReciprocalPhaseDepth
import Goldbach.Research.LegendreReciprocalBands.ReciprocalPowerPeel
import Goldbach.Research.LegendreReciprocalBands.ReciprocalSourceBands
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit
import Goldbach.Research.PowerBitmapClock.PowerStretchBackfill
import LimitsAndBounds.PrimeGaps.MirroredGramRankCollapseCofactorHorizonAndPrefixSurfaceBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open LimitsAndBounds.PrimeGaps.MirroredGramRankCollapseCofactorHorizonAndPrefixSurfaceBridge

variable {N x b y p c : ℕ}

/-- No test of the residual above c. The unit branch includes fully peeled rows. -/
def shortRest (X : Finset ℕ) (N y c : ℕ) := X.filter fun x =>
  x / bankPart y x = 1 ∨ N < x / bankPart y x ∧ isZRough c (x / bankPart y x)

theorem owner_residual_iff (hx : x ∈ shellSet N) (hc : c ≤ N)
    (hl : N*N+2*N < bankPart y x * (c+1)^2) :
    (upperBand y x).card = 0 ↔
      x / bankPart y x = 1 ∨ N < x / bankPart y x ∧ isZRough c (x / bankPart y x) := by
  let s := bankPart y x
  let u := x / s
  have h0 := Nat.one_le_of_lt (mem_Ioc.mp hx).1
  have he : s*u = x := Nat.mul_div_cancel' (bank_dvd y h0)
  have hu : 0 < u := Nat.pos_of_mul_pos_left (he.symm ▸ h0 : 0 < s*u)
  have hd (q : ℕ) (hq : q.Prime) (hv : q ∣ u) (hn : q ≤ N) : q ∈ upperBand y x := by
    refine mem_filter.mpr ⟨(proper_read_on_shell hx).mpr ⟨hq,hn,?_⟩,
      above_bank_iff.mp (bank_residual_clear y h0) q hq hv⟩
    rw [←he]
    exact hv.trans (dvd_mul_left u s)
  constructor
  · intro h
    by_cases ho : u = 1
    · exact Or.inl ho
    right
    have hmin := Nat.minFac_prime ho
    refine ⟨lt_of_not_ge fun hle => ?_,above_bank_iff.mpr fun q hq hv => ?_⟩
    · exact (card_pos.mpr ⟨u.minFac,hd _ hmin (Nat.minFac_dvd u)
        ((Nat.le_of_dvd hu (Nat.minFac_dvd u)).trans hle)⟩).ne' h
    · exact lt_of_not_ge fun hle => (card_pos.mpr ⟨q,hd q hq hv (hle.trans hc)⟩).ne' h
  intro h
  apply card_eq_zero.mpr
  refine eq_empty_iff_forall_notMem.mpr fun q hq => ?_
  obtain ⟨hq,hy⟩ := mem_filter.mp hq
  obtain ⟨pp,hn,hv⟩ := (proper_read_on_shell hx).mp hq
  have hv' : q ∣ u := (pp.dvd_mul.mp (he.symm ▸ hv : q ∣ s*u)).resolve_left
    fun hq' => hy.not_ge ((bank_support h0 pp).mp hq').2
  rcases h with ho|⟨hn',hr⟩
  · exact pp.not_dvd_one (ho ▸ hv')
  have hn0 : ¬ u.Prime := fun hp => (hp.eq_one_or_self_of_dvd q hv').elim pp.ne_one
    (fun heq => hn'.not_ge (heq.ge.trans hn))
  have hv2 : u.minFac * u.minFac ≤ u := by
    rw [←sq]
    exact Nat.minFac_sq_le_self hu hn0
  have ht : c < u.minFac := above_bank_iff.mp hr _ (Nat.minFac_prime
    (fun ht => pp.not_dvd_one (ht ▸ hv'))) (Nat.minFac_dvd _)
  have hb : s*u ≤ N*N+2*N := he.le.trans (mem_Ioc.mp hx).2
  rw [sq] at hl
  exact hl.not_ge (cofactor_square_filter (c+1) s u _ hb ((Nat.mul_le_mul ht ht).trans hv2))

theorem short_rest_owner (hp : p ∈ gapPrimes b y) (hc : c ≤ N)
    (hl : N*N+2*N < p*(c+1)^2) :
    priorOwner (rootWindow N b y) p =
      priorOwner (shortRest ((shellSet N).filter (isZRough b)) N y c) p := by
  have hm (x : ℕ) (hs : x ∈ shellSet N) (hd : p ∣ x) :
      N*N+2*N < bankPart y x * (c+1)^2 := by
    have h0 := Nat.one_le_of_lt (mem_Ioc.mp hs).1
    obtain ⟨hI,hpr⟩ := mem_filter.mp hp
    have hq := (bank_support h0 hpr).mpr ⟨hd,(mem_Ioc.mp hI).2⟩
    exact hl.trans_le (Nat.mul_le_mul_right _ (Nat.le_of_dvd
      (Nat.pos_of_dvd_of_pos (bank_dvd _ h0) h0) hq))
  ext x
  constructor
  · intro h
    have hd := (mem_filter.mp (prior_owner_support _ _ h)).2
    obtain ⟨hx,ho⟩ := mem_filter.mp h
    obtain ⟨hs,hb,he⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hs,hb⟩,
      (owner_residual_iff hs hc (hm x hs hd)).mp he⟩,ho⟩
  intro h
  have hd := (mem_filter.mp (prior_owner_support _ _ h)).2
  obtain ⟨hx,ho⟩ := mem_filter.mp h
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  obtain ⟨hs,hb⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hs,hb,
    (owner_residual_iff hs hc (hm x hs hd)).mpr he⟩,ho⟩

/-- Every LPF pair statistic uses at most the lower bank and the contracted
    residual clock. The supply itself need not have such a read. -/
theorem short_owner_bill (N L : ℕ) (f : Finset ℕ → ℕ → ℕ) :
    ownerBill N L f = (priorMass (ownerBoard N) (ownerLabels N):ℚ) *
      ownerPairPrice (ownerBoard N)
        (shortRest (ownerBoard N) N (contactTop N) (N / phaseFactor N))
        (ownerLabels N) L f := by
  unfold ownerBill ownerPairPrice
  congr 1
  refine sum_congr rfl fun q hq => ?_
  have hf : 0 < phaseFactor N := Nat.two_pow_pos _
  have hh : N < phaseFactor N * (N/phaseFactor N+1) := by
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul hf).mp (Nat.lt_succ_self _)
  have hp : phaseFactor N^2 ≤ q := by
    have ht : phaseHead N < q := (mem_Ioc.mp (mem_filter.mp hq).1).1
    exact (Nat.pow_le_pow_right hf (show 2 ≤ 3 by norm_num)).trans ht.le
  have hw : N*N+2*N < q*(N/phaseFactor N+1)^2 := calc
    _ < (N+1)^2 := by nlinarith
    _ ≤ (phaseFactor N*(N/phaseFactor N+1))^2 := Nat.pow_le_pow_left hh 2
    _ ≤ _ := by rw [mul_pow]; exact Nat.mul_le_mul_right _ hp
  rw [show priorOwner (contactWindow N) q = _ from
    short_rest_owner hq (Nat.div_le_self ..) hw]
  rfl

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

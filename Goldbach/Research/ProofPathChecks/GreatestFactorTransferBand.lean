import Goldbach.Research.ProofPathChecks.PrimorialFactorTransferBand
import Goldbach.Research.ProofPathChecks.CoherentTransferStages

/-! A contiguous primorial band in which the very same GPF above the target's
square root yields a full two-prime receipt. The first and second reads use a
single physical target and their own correctly reflected addresses. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.ProofPathChecks.GreatestFactorTransferBand

open Goldbach.Research.SquareTailCoverage (sources mem_sources joinRays joinRays_bit pulseTrain pulseTrain_bit)
open Goldbach.Research.ProofPathChecks.SegmentedRailCoverage (segmentPrime segmentPrime_bit)
open Goldbach.Research.ProofPathChecks.RoughOwnerCapacity (Row)
open Goldbach.Research.ProofPathChecks.CoherentTransferStages (live full_transfer)
open Goldbach.Research.ForwardBitmapStepping (mem_frameWinners)
open Goldbach.Research.FlickerFTDMTransmission (frameWinners frameWinners_nonempty_iff_goldbach)
open limits.PrimeToPrimeComplementRelationships (GoldbachPrimePair)

private def slice (lo hi : ℕ) := (sources hi).filter fun p => lo≤p

private theorem mem_slice {p lo hi : ℕ} : p∈slice lo hi ↔ (p≤hi ∧ p.Prime) ∧ lo≤p := by
  simp [slice,mem_sources]

def factorBand (lo width qlo qhi rlo rhi : ℕ) : ℕ :=
  let pad := rhi*qhi
  let raw := segmentPrime (lo-pad) (width+pad)
  joinRays (slice rlo rhi) fun r =>
    (raw >>> (pad-r)) &&& joinRays (slice qlo qhi) (fun q => raw >>> (pad-r*q))

theorem factorBand_bit {lo width qlo qhi rlo rhi i : ℕ} (hpad : rhi*qhi≤lo) (hq : 0<qhi)
    (bit : (factorBand lo width qlo qhi rlo rhi).testBit i=true) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ qlo≤q ∧ q≤qhi ∧ rlo≤r ∧ r≤rhi ∧
      (lo+i-r).Prime ∧ (lo+i-r*q).Prime := by
  obtain ⟨r,hr,hit⟩ := (joinRays_bit ..).mp bit
  obtain ⟨⟨hrB,hrp⟩,hrL⟩ := mem_slice.mp hr
  rw [Nat.testBit_and,Bool.and_eq_true,Nat.testBit_shiftRight,segmentPrime_bit] at hit
  obtain ⟨⟨_,hb⟩,hqs⟩ := hit
  obtain ⟨q,hq',ha⟩ := (joinRays_bit ..).mp hqs
  obtain ⟨⟨hqB,hqp⟩,hqL⟩ := mem_slice.mp hq'
  obtain ⟨_,ha'⟩ := (segmentPrime_bit ..).mp (by rwa [Nat.testBit_shiftRight] at ha)
  have hprod := Nat.mul_le_mul hrB hqB
  have hrpad : r≤rhi*qhi := hrB.trans (by simpa using Nat.mul_le_mul_left rhi hq)
  refine ⟨q,r,hqp,hrp,hqL,hqB,hrL,hrB,?_,?_⟩
  · convert hb using 1
    omega
  · convert ha' using 1
    omega

private def base := 420*30030
private def width := 26*510510-base
private def evenBits := (2^width-1) &&& pulseTrain 2 (width.log2+1)

set_option maxRecDepth 24000 in
set_option exponentiation.threshold 1100000 in
set_option maxHeartbeats 8000000 in
private theorem covered : factorBand base width 11 67 3644 5077 &&& evenBits = evenBits := by decide +kernel

theorem greatest_factor_band {A E : ℕ} (hA : 0<A) (lo : 420*30030≤E) (hi : E<26*510510)
    (even : E%2=0) :
    ∃ a q r : ℕ, Row E 11 a q r ∧ q≤67 ∧ 3644≤r ∧ r≤5077 ∧ E<r^2 ∧
      r∈live E q r (sources E.sqrt).toFinset ∧ r∈frameWinners A E := by
  let i := E-base
  have bound : i<width := by dsimp [i,width,base]; omega
  have eh : evenBits.testBit i=true := by
    rw [evenBits,Nat.testBit_and,Bool.and_eq_true,Nat.testBit_two_pow_sub_one,pulseTrain_bit (by decide : 0<2)]
    have powB := Nat.lt_log2_self (n:=width)
    exact ⟨decide_eq_true bound,by dsimp [i,base]; omega,by omega⟩
  have bit := congrArg (fun m : ℕ => m.testBit i) covered
  change (_ &&& evenBits).testBit i = _ at bit
  rw [Nat.testBit_and,eh,Bool.and_true] at bit
  obtain ⟨q,r,hq,hr,hqL,hqU,hrL,hrU,hg,ha⟩ := factorBand_bit (by decide) (by decide) bit
  have he : base+i=E := by dsimp [i,base]; omega
  rw [he] at hg ha
  have prodB : r*q≤5077*67 := Nat.mul_le_mul hrU hqU
  let a := E-r*q
  have sum : a+r*q=E := by dsimp [a]; omega
  have unit : ¬a∣E := by
    rw [← sum,Nat.dvd_add_right (dvd_refl a)]
    intro hd
    have := Nat.le_of_dvd (Nat.mul_pos hr.pos hq.pos) hd
    omega
  have row : Row E 11 a q r := ⟨ha,unit,hq,hr,hqL,by omega,by rwa [Nat.mul_comm]⟩
  have wins : r∈frameWinners A E := (mem_frameWinners hA).mpr ⟨⟨hr.two_le,by omega⟩,hr,hg⟩
  have square := Nat.pow_le_pow_left hrL 2
  exact ⟨a,q,r,row,hqU,hrL,hrU,by omega,(full_transfer hA row (Or.inr rfl)).mpr wins,wins⟩

theorem goldbach_below_13273260 {E : ℕ} (lo : 4≤E) (hi : E<13273260) (even : E%2=0) :
    Nonempty (GoldbachPrimePair E) := by
  by_cases old : E<12612600
  · exact PrimorialFactorTransferBand.goldbach_below_12612600 lo old even
  · obtain ⟨_,_,r,_,_,_,_,_,_,win⟩ := greatest_factor_band (A:=30030) (by decide) (by omega) hi even
    exact (frameWinners_nonempty_iff_goldbach (by decide : 0<30030) E).mp ⟨r,win⟩

open ExactFlickerGeneralizedGoldbachBinary

theorem binary_goldbach_from_activation_above_6636629 (h : MidpointWaveActivationAbove 6636629) :
    ∀ E : ℕ, 4≤E → E%2=0 → Nonempty (GoldbachPrimePair E) := by
  apply binary_goldbach_from_wave_activation_and_ftdm_selector (A:=1) (W:=1) le_rfl Nat.one_pos _ h
  intro M h2 hM
  exact goldbach_below_13273260 (by omega) (by omega) (by omega)

end ExactFlickerTheorem.Goldbach.Research.ProofPathChecks.GreatestFactorTransferBand

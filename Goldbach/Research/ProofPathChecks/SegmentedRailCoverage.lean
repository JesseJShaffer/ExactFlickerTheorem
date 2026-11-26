import Goldbach.Research.ProofPathChecks.RailCellMoments
import Goldbach.Research.ProofPathChecks.CenteredCompetingCap

/-! Square-onset pulses on translated physical intervals. The short lower prime set
is shared by all thirty offsets in each cell and all cells in its scale band. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.ProofPathChecks.SegmentedRailCoverage

open Goldbach.Research.SquareTailCoverage
  (pulseTrain pulseTrain_bit sources mem_sources joinRays joinRays_bit goldbach_through_4194304)
open Goldbach.Research.ProofPathChecks.RailCellMoments (placedRows mem_placed centered_margin_of_placed)
open Goldbach.Research.ProofPathChecks.ProgressionTargetMoments (centeredMargin goldbach_of_centered_margin)
open limits.PrimeToPrimeComplementRelationships (GoldbachPrimePair)

private def phase (m d : ℕ) := (d-m%d)%d

private theorem first_phase {d : ℕ} (hd : 0<d) (m : ℕ) :
    phase m d < d ∧ d ∣ m+phase m d := by
  have hr := Nat.mod_lt m hd
  refine ⟨Nat.mod_lt _ hd,?_⟩
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
  by_cases hz : m%d=0
  · simp [phase,hz]
  · have hh : d-m%d<d := by omega
    simp [phase, Nat.mod_eq_of_lt hh, Nat.add_sub_of_le hr.le]

private theorem phase_repeat {d : ℕ} (hd : 0<d) (m i : ℕ) :
    phase m d ≤ i ∧ d ∣ i - phase m d ↔ d ∣ m+i := by
  obtain ⟨hsmall,hfirst⟩ := first_phase hd m
  constructor
  · rintro ⟨h,hh⟩
    exact (show m+phase m d+(i-phase m d)=m+i by omega) ▸ dvd_add hfirst hh
  · intro h
    have hle : phase m d ≤ i := by
      by_contra! hbad
      have hh := Nat.dvd_sub hfirst h
      rw [Nat.add_sub_add_left] at hh
      have := Nat.le_of_dvd (by omega : 0<phase m d-i) hh
      omega
    exact ⟨hle,by simpa only [Nat.add_sub_add_left] using Nat.dvd_sub h hfirst⟩

def segmentRay (lo width d : ℕ) : ℕ :=
  let m := max lo (d*d)
  pulseTrain d ((width/d).log2+1) <<< (m-lo+phase m d)

theorem segmentRay_bit {lo width d i : ℕ} (hd : 0<d) (hi : i<width) :
    (segmentRay lo width d).testBit i=true ↔ d*d≤lo+i ∧ d∣lo+i := by
  let m := max lo (d*d)
  have hm : lo≤m := le_max_left _ _
  have hs : d*d≤m := le_max_right _ _
  have hbound : width < d * 2^((width/d).log2+1) := by
    simpa [Nat.mul_comm] using (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_log2_self (n := width/d))
  rw [segmentRay, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, pulseTrain_bit hd]
  change (m-lo+phase m d ≤ i ∧ d ∣ i-(m-lo+phase m d) ∧ _) ↔ _
  constructor
  · rintro ⟨hstart,hdiv,_⟩
    have hg : m+(i-(m-lo))=lo+i := by omega
    rw [←hg]
    refine ⟨by omega,(phase_repeat hd _ _).mp ⟨by omega,?_⟩⟩
    rwa [show i-(m-lo)-phase m d=i-(m-lo+phase m d) by omega]
  · rintro ⟨hlo,hdiv⟩
    have hmle : m≤lo+i := max_le (by omega) hlo
    have he : m+(i-(m-lo))=lo+i := by omega
    rw [←he] at hdiv
    obtain ⟨hph,hh⟩ := (phase_repeat hd _ _).mpr hdiv
    refine ⟨by omega,?_,by omega⟩
    rwa [show i-(m-lo+phase m d)=i-(m-lo)-phase m d by omega]

def segmentPrime (lo width : ℕ) : ℕ :=
  let window := 2^width-1
  let hits := (3 >>> lo) ||| joinRays (sources (lo+width-1).sqrt) (segmentRay lo width)
  window &&& (window ^^^ hits)

/-- Every address, including zero, one and the prime source itself, has its usual prime bit. -/
theorem segmentPrime_bit (lo width i : ℕ) :
    (segmentPrime lo width).testBit i=true ↔ i<width ∧ (lo+i).Prime := by
  have low : (3 : ℕ).testBit (lo+i) = decide (lo+i<2) := Nat.testBit_two_pow_sub_one 2 _
  rw [segmentPrime, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftRight,
    low, Nat.testBit_two_pow_sub_one]
  by_cases hi : i<width
  · by_cases hn : 2≤lo+i
    · have hproper : (joinRays (sources (lo+width-1).sqrt) (segmentRay lo width)).testBit i=true ↔
          ¬(lo+i).Prime := by
        rw [joinRays_bit]
        constructor
        · rintro ⟨p,hp,hh⟩ hpr
          have pp := (mem_sources.mp hp).2
          obtain ⟨hs,hd⟩ := (segmentRay_bit pp.pos hi).mp hh
          have he := (Nat.prime_dvd_prime_iff_eq pp hpr).mp hd
          have hlt : p<p*p := by nlinarith [pp.two_le]
          omega
        · intro hc
          let n := lo+i
          let p := n.minFac
          have hp : p.Prime := Nat.minFac_prime (by dsimp [n]; omega)
          have hn0 : 0<n := by dsimp [n]; omega
          have hnc : ¬n.Prime := hc
          have hs : p*p≤n := by simpa only [p,sq] using Nat.minFac_sq_le_self hn0 hnc
          have hb : p≤(lo+width-1).sqrt := Nat.le_sqrt.mpr (by dsimp [n] at hs; omega)
          exact ⟨p,mem_sources.mpr ⟨hb,hp⟩,(segmentRay_bit hp.pos hi).mpr ⟨hs,Nat.minFac_dvd n⟩⟩
      simp [hi,show ¬lo+i<2 by omega, Bool.eq_false_iff, hproper]
    · have hp : ¬(lo+i).Prime := fun h => hn h.two_le
      simp [hi, show lo+i<2 by omega, hp]
  · simp [hi]

def segmentPairs (L U lowerWidth upperWidth : ℕ) : ℕ :=
  let lower := segmentPrime L lowerWidth
  let upper := segmentPrime U upperWidth
  joinRays ((List.range lowerWidth).filter (fun a => lower.testBit a)) (fun a => upper <<< a)

theorem segmentPairs_bit (L U l u n : ℕ) :
    (segmentPairs L U l u).testBit n=true ↔ ∃ i, i<l ∧ (L+i).Prime ∧
      i≤n ∧ n-i<u ∧ (U+(n-i)).Prime := by
  simp only [segmentPairs,joinRays_bit,List.mem_filter,List.mem_range,segmentPrime_bit,
    Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨i,⟨hi,_,hp⟩,hn,hg,hq⟩
    exact ⟨i,hi,hp,hn,hg,hq⟩
  · rintro ⟨i,hi,hp,hn,hg,hq⟩
    exact ⟨i,⟨hi,hi,hp⟩,hn,hg,hq⟩

private def targetBits (skip count : ℕ) :=
  ((2^(2*count)-1) &&& pulseTrain 2 (count.log2+1)) <<< skip

private theorem target_bit {j count : ℕ} (hj : j<count) (s : ℕ) :
    (targetBits s count).testBit (s+2*j)=true := by
  have hl := Nat.lt_log2_self (n := count)
  simp [targetBits, Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_two_pow_sub_one,
    pulseTrain_bit (by decide : 0<2), hj, show j<2^(count.log2+1) by omega]

def coversCells (Y Z : ℕ) : Bool :=
  let count := 30*(Z-Y)
  let mask := segmentPairs (9*Y) (51*Y-4096) 4096 (4096+2*count)
  let required := targetBits 4096 count
  (mask &&& required) == required

theorem placed_of_coverage {Y Z E A : ℕ} (hA : 0<A) (hy : 4096≤Y)
    (hk : 60*Y≤E) (hk' : E<60*Z) (he : E%2=0) (hc : coversCells Y Z=true) :
    (placedRows A Y (E/60) (E%60)).Nonempty := by
  let j := (E-60*Y)/2
  have hj : j<30*(Z-Y) := by dsimp [j]; omega
  have hw := target_bit hj 4096
  have hh := congrArg (fun m : ℕ => m.testBit (4096+2*j)) (beq_iff_eq.mp hc)
  change (_ &&& targetBits 4096 (30*(Z-Y))).testBit _ = _ at hh
  rw [Nat.testBit_and,hw,Bool.and_true] at hh
  obtain ⟨i,hi,hp,hij,_,hq⟩ := (segmentPairs_bit ..).mp hh
  refine ⟨9*Y+i,(mem_placed hA (by omega : Y≤E/60)).mpr ⟨Finset.mem_Ico.mpr ⟨by omega,by omega⟩,hp,?_⟩⟩
  change Nat.Prime (51*Y-4096+(4096+2*j-i)) at hq
  dsimp [j] at hq
  rwa [show 60*(E/60)+E%60-(9*Y+i)=51*Y-4096+(4096+2*((E-60*Y)/2)-i) by omega]

section
set_option maxRecDepth 20000
set_option exponentiation.threshold 3100000
set_option maxHeartbeats 4000000

private theorem band_one : coversCells 69900 90000=true := by decide +kernel
private theorem band_two : coversCells 90000 120000=true := by decide +kernel
private theorem band_three : coversCells 120000 150000=true := by decide +kernel
private theorem band_four : coversCells 150000 200000=true := by decide +kernel

end

theorem centered_through_11999998 {E : ℕ} (hlo : 4194000≤E) (hhi : E<12000000)
    (he : E%2=0) : centeredMargin 6 E := by
  have lift (Y Z : ℕ) (hy : 4096≤Y) (hband : coversCells Y Z=true)
      (hl : 60*Y≤E) (hh : E<60*Z) (hr : 3*(E/60)<4*Y) : centeredMargin 6 E := by
    have h := centered_margin_of_placed (A := 30) (by decide) (by omega : 60≤Y)
      (by omega : Y≤E/60) hr (Nat.mod_lt E (by decide : 0<60)) (placed_of_coverage (by decide) hy hl hh he hband)
    rwa [show 60*(E/60)+E%60=E by omega] at h
  by_cases h1 : E<5400000
  · exact lift 69900 90000 (by decide) band_one (by omega) h1 (by omega)
  by_cases h2 : E<7200000
  · exact lift 90000 120000 (by decide) band_two (by omega) h2 (by omega)
  by_cases h3 : E<9000000
  · exact lift 120000 150000 (by decide) band_three (by omega) h3 (by omega)
  exact lift 150000 200000 (by decide) band_four (by omega) hhi (by omega)

theorem goldbach_below_twelve_million {E : ℕ} (h4 : 4≤E) (he : E%2=0) (hhi : E<12000000) :
    Nonempty (GoldbachPrimePair E) := by
  by_cases h : E≤4194304
  · exact goldbach_through_4194304 h4 h he
  · exact goldbach_of_centered_margin (by decide) (by omega : 200*6≤E)
      (centered_through_11999998 (by omega) hhi he)

open ExactFlickerGeneralizedGoldbachBinary

theorem binary_goldbach_from_activation_above_5999999 (h : MidpointWaveActivationAbove 5999999) :
    ∀ E : ℕ, 4≤E → E%2=0 → Nonempty (GoldbachPrimePair E) := by
  apply binary_goldbach_from_wave_activation_and_ftdm_selector (A := 1) (W := 1) le_rfl Nat.one_pos _ h
  intro M h2 hM
  exact goldbach_below_twelve_million (by omega) (by omega) (by omega)

open Goldbach.Research.ProofPathChecks.CenteredCompetingCap
  (railCap6 centeredMass centered_six_rail_cap centered_margin_of_unit_cap)
open LimitsAndBounds.Shield_AntiShield.AntiShieldCountercaseCover (ResidualMidpoint)

theorem binary_goldbach_of_remaining_six_rail_mass
    (h : ∀ M, 6000000≤M → ResidualMidpoint M → railCap6 (2*M)<centeredMass 6 (2*M)) :
    ∀ E : ℕ, 4≤E → E%2=0 → Nonempty (GoldbachPrimePair E) := by
  apply binary_goldbach_from_activation_above_5999999
  intro M hM hr
  have hmass := (centered_six_rail_cap (E := 2*M) (by omega)).trans_lt (h M (by omega) hr)
  have hsize : 200*6≤2*M := by omega
  exact (Goldbach.Research.WaveActivation.midpointWaveActivation_iff_goldbachPrimePair (by omega)).mpr
    (goldbach_of_centered_margin (by decide) hsize (centered_margin_of_unit_cap (by decide) hsize hmass))

open PrimePulseGenerator.FactorialPrimorialGeneratorSource (IsNextPrimeAboveCutoff)
open Goldbach.Research.ForwardBitmapStepping
  (oddSlot shiftedOverlapHits forward_eq_frameWinners binary_goldbach_of_composite_step_hits)
open Goldbach.Research.FlickerFTDMTransmission (frameWinners_nonempty_iff_goldbach)

theorem all_legal_shifts_below_twelve_million {P Q s : ℕ} (hp : P.Prime) (h3 : 3≤P)
    (hn : IsNextPrimeAboveCutoff P Q) (hs : P+3+2*s≤Q+1) (hhi : P+3+2*s<12000000) :
    (shiftedOverlapHits P s).Nonempty := by
  have hodd := hp.eq_two_or_odd.resolve_left (by omega : P≠2)
  have h := (frameWinners_nonempty_iff_goldbach (by decide : 0<30) (P+3+2*s)).mpr
    (goldbach_below_twelve_million (by omega) (by omega) hhi)
  rw [←forward_eq_frameWinners (by decide : 0<30) hp h3 hn hs] at h
  obtain ⟨a,ha⟩ := h
  obtain ⟨j,hj,_⟩ := Finset.mem_image.mp ha
  exact ⟨j,(Finset.mem_filter.mp hj).1⟩

theorem binary_goldbach_of_remaining_composite_steps
    (hh : ∀ P Q s, P.Prime → 3≤P → IsNextPrimeAboveCutoff P Q →
      12000000≤P+3+2*s → P+3+2*s≤Q+1 → ¬(oddSlot s).Prime → (shiftedOverlapHits P s).Nonempty) :
    ∀ E : ℕ, 4≤E → E%2=0 → Nonempty (GoldbachPrimePair E) := by
  intro E h4 he
  apply binary_goldbach_of_composite_step_hits _ h4 he
  intro P Q s hp h3 hn _ hs hc
  by_cases hhi : P+3+2*s<12000000
  · exact all_legal_shifts_below_twelve_million hp h3 hn hs hhi
  · exact hh P Q s hp h3 hn (by omega) hs hc

end ExactFlickerTheorem.Goldbach.Research.ProofPathChecks.SegmentedRailCoverage

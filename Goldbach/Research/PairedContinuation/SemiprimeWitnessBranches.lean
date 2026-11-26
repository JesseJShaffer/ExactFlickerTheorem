import Goldbach.Research.PairedContinuation.SemiprimeWitnessReturn
import Goldbach.Research.PairedContinuation.CayleyShieldWaveWindow
import Goldbach.Research.ProofPathChecks.FactorTransferClocks

/-! Route the smaller pair by its shared source-3 phase and feed either
an adaptive centered wave or a translated product budget to binary Goldbach. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.WitnessReturn

open FlickerFTDMTransmission (frameWinners frameWinners_nonempty_iff_goldbach)
open limits.PrimeToPrimeComplementRelationships (GoldbachPrimePair)
open CayleyShieldWaveWindow (fittingCutoff twoWaveCriterion)
open PrimePulseGenerator.FactorialPrimorialGeneratorSource
  (primorialUpTo primorialUpTo_pos derivedGeneratorFinset)
open TwinGoldbachTransfer (cleared sourceHits)
open FlickerWaveform.Evolution.PnPlusOneFlickerEvolution (PnPlusOneEvolutionStep)
open ProofPathChecks.FactorTransferClocks (root root_offset)

/-- Keep an old pair fixed while the target advances by 2W. Each moving
complement advances by two native copies per target step. -/
theorem return_child_clocks (s : PnPlusOneEvolutionStep) {E a b : ℕ} (hab : a ≤ b)
    (hb : b ≤ E) (k : ℕ) :
    (s.p_next ∣ E+2*k*s.W_n-a ↔ (2*k)%s.p_next=root s (E-a)) ∧
    (s.p_next ∣ E+2*k*s.W_n-b ↔ (2*k)%s.p_next=root s (E-b)) ∧
    (root s (E-b)=root s (E-a) ↔ s.p_next ∣ b-a) := by
  have clock (x : ℕ) (hx : x ≤ E) :
      s.p_next ∣ E+2*k*s.W_n-x ↔ (2*k)%s.p_next=root s (E-x) := by
    have pulse := (PairedFTDMWave.pn1_clock_continuation s (E-x) (2*k)).1
    rw [FlickerWaveform.PrimeFlicker_Definitions.wavesetDepthPulse_eq_dvd_indicator
      s.hp_next.pos,pow_one] at pulse
    rw [show E+2*k*s.W_n-x=s.W_n*(2*k)+(E-x) by rw [Nat.mul_comm (2*k)]; omega]
    simpa using pulse
  have diff : (E-b)+(b-a)=E-a := by omega
  exact ⟨clock a (hab.trans hb),clock b hb,diff ▸ root_offset s (E-b) (b-a)⟩

/-- At an odd incoming source the double-width target samples every native
incoming phase exactly once, including phases across the quotient boundary. -/
theorem doubled_child_lift {q j : ℕ} (odd : q%2=1) (hj : j<q) :
    ∃! k, k<q ∧ (2*k)%q=j := by
  have red (k : ℕ) (hk : k<q) :
      (2*k)%q=(if 2*k<q then 2*k else 2*k-q) := by
    split
    · exact Nat.mod_eq_of_lt (by assumption)
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  by_cases even : j%2=0
  · refine ⟨j/2,⟨by omega,by rw [red _ (by omega),ite_eq_left (by omega)]; omega⟩,?_⟩
    rintro k ⟨hk,hj'⟩
    rw [red k hk] at hj'
    split at hj' <;> omega
  · refine ⟨(j+q)/2,⟨by omega,by rw [red _ (by omega),ite_eq_right (by omega)]; omega⟩,?_⟩
    rintro k ⟨hk,hj'⟩
    rw [red k hk] at hj'
    split at hj' <;> omega

/-- For old summands coprime to three, all decompositions of their even have
the same number of incoming source-3 strikes. Keep a prime three as a seed
when interpreting a raw divisibility as a proper strike. -/
theorem source_three_on_old_pairs {E F a b : ℕ} (hs : a+b=F) (hF : F ≤ E)
    (ha : a%3 ≠ 0) (hb : b%3 ≠ 0) :
    ((E-a)%3 ≠ 0 ∧ (E-b)%3 ≠ 0 ↔ E%3=0 ∨ F%3=E%3) ∧
    (((E-a)%3=0 ↔ (E-b)%3 ≠ 0) ↔ E%3 ≠ 0 ∧ F%3=0) ∧
    ((E-a)%3=0 ∧ (E-b)%3=0 ↔ E%3 ≠ 0 ∧ F%3 ≠ 0 ∧ F%3 ≠ E%3) := by
  have phase {x : ℕ} (hx : x ≤ E) : (E-x)%3=0 ↔ x%3=E%3 := by
    rw [← Nat.dvd_iff_mod_eq_zero]
    exact (Nat.modEq_iff_dvd' hx).symm
  have hsum : F%3=(a%3+b%3)%3 := hs ▸ Nat.add_mod a b 3
  have aa := Nat.mod_lt a (by omega : 0<3)
  have bb := Nat.mod_lt b (by omega : 0<3)
  have ee := Nat.mod_lt E (by omega : 0<3)
  simp only [ne_eq, phase (show a ≤ E by omega), phase (show b ≤ E by omega)]
  rcases (show a%3=1 ∨ a%3=2 by omega) with i | i <;>
    rcases (show b%3=1 ∨ b%3=2 by omega) with j | j <;>
    rcases (show E%3=0 ∨ E%3=1 ∨ E%3=2 by omega) with k | k | k <;> simp [hsum,i,j,k]

/-- In the outer p+uv wave, away from the seed three, rail 1 mod 3
forces opposite factors. Rail 2 mod 3 forces equal factor residues. -/
theorem source_three_on_witness {p u v : ℕ}
    (hp : p%3 ≠ 0) (hu : u%3 ≠ 0) (hv : v%3 ≠ 0) :
    ((p+u*v)%3=1 → (u+v)%3=0) ∧
    ((p+u*v)%3=2 → u%3=v%3 ∧ ((u+v)%3=2 ↔ u%3=1)) := by
  rw [Nat.add_mod p, Nat.mul_mod u, Nat.add_mod u]
  have pp := Nat.mod_lt p (by omega : 0<3)
  have uu := Nat.mod_lt u (by omega : 0<3)
  have vv := Nat.mod_lt v (by omega : 0<3)
  rcases (show p%3=1 ∨ p%3=2 by omega) with h | h <;>
    rcases (show u%3=1 ∨ u%3=2 by omega) with i | i <;>
    rcases (show v%3=1 ∨ v%3=2 by omega) with j | j <;> simp [h,i,j]

/-- A screened family of known smaller pairs at one witnessed even. All
geometric and earlier-source data in this certificate precede the final pair test. -/
structure ReturnCertificate (A E : ℕ) where
  F : ℕ
  z : ℕ
  L : ℕ
  H : ℕ
  rows : Finset ℕ
  fits : F ≤ E/2
  source_pos : 0 < z
  quotient_stop : H/z < z^2
  old_pairs : rows ⊆ frameWinners A F
  screen : ∀ a ∈ rows, ∀ n ∈ [E-(F-a),E-a], L ≤ n ∧ n ≤ H ∧ earlierOwnersClear A z n
  surplus : (pairedProducts (upperProducts z L H) (2*E-F)).card < rows.card

theorem frame_of_return {A E : ℕ} (hA : 0 < A) (cert : ReturnCertificate A E) :
    (frameWinners A E).Nonempty := by
  have bound := paired_floor_on_target hA cert.fits cert.source_pos cert.quotient_stop
    cert.old_pairs cert.screen
  have := cert.surplus
  apply Finset.card_pos.mp
  omega

/-- A single-arm certificate can pool several earlier evens on a split rail.
Its addresses are deduplicated before the product comparison. -/
structure SingleReturnCertificate (A E : ℕ) where
  centers : Finset ℕ
  rows : Finset ℕ
  z : ℕ
  L : ℕ
  H : ℕ
  fits : ∀ F ∈ centers, F ≤ E/2
  from_bank : rows ⊆ bank A centers
  source_pos : 0 < z
  quotient_stop : H/z < z^2
  screen : ∀ x ∈ rows, L ≤ E-x ∧ E-x ≤ H ∧ earlierOwnersClear A z (E-x)
  surplus : (upperProducts z L H).card < rows.card

theorem frame_of_single_return {A E : ℕ} (hA : 0 < A) (cert : SingleReturnCertificate A E) :
    (frameWinners A E).Nonempty := by
  have bound := return_product_budget hA cert.source_pos cert.quotient_stop
    cert.fits cert.from_bank cert.screen
  have positive : 0 < (cert.rows.filter fun a => a ∈ frameWinners A E).card := by
    have := cert.surplus
    omega
  obtain ⟨a,ha⟩ := Finset.card_pos.mp positive
  exact ⟨a,(Finset.mem_filter.mp ha).2⟩

/-- Use the same FTDM wavelength for the centered head and the smaller
bitmaps. The returned lower address can lie outside the two centered waves. -/
theorem goldbach_of_wave_or_return (M : ℕ) :
    let z := fittingCutoff M
    let W := primorialUpTo z
    let L := max 2 (M+1-2*W)
    let R := Finset.Ico L (M+1)
    let V := cleared W z R id (fun a => 2*M-a)
    let D := derivedGeneratorFinset (2*M-L).sqrt \ derivedGeneratorFinset z
    (D.biUnion (sourceHits W V id (fun a => 2*M-a))).card < V.card ∨
      Nonempty (ReturnCertificate W (2*M)) ∨ Nonempty (SingleReturnCertificate W (2*M)) →
      Nonempty (GoldbachPrimePair (2*M)) := by
  intro z W L R V D route
  apply (frameWinners_nonempty_iff_goldbach (primorialUpTo_pos z) _).mp
  rcases route with head | paired | single
  · obtain ⟨a,ha⟩ := (twoWaveCriterion M).mpr head
    exact ⟨a,(Finset.mem_inter.mp ha).2⟩
  · obtain ⟨cert⟩ := paired
    exact frame_of_return (primorialUpTo_pos z) cert
  · obtain ⟨cert⟩ := single
    exact frame_of_single_return (primorialUpTo_pos z) cert

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.WitnessReturn

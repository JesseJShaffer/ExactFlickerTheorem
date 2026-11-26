import Goldbach.Research.TwinGoldbachTransfer
import Goldbach.Research.CosetContinuation
import LimitsAndBounds.Shield_AntiShield.BilateralShieldCoalescence

/-! Six even rails on the transmitted complementary addresses, including the proper head,
the prime midpoint, and the first-missing-prime Extremis interval. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.ProofPathChecks.SixRailWaveSync

open FTDM_Orthogonal_WaveModulator.BurauGapRepresentation (readTDMBurauState)
open Goldbach.Research.FlickerFTDMTransmission
  (pairedRead pairedRead_at transmit transmitted_bandAt flickerBand frameWinners)
open Goldbach.Research.ForwardBitmapStepping (mem_frameWinners)
open Goldbach.Research.CatalanCorrelatedOwners (squareStrike cutoffPulseRows)
open Goldbach.Research.TwinGoldbachTransfer (cleared)
open Goldbach.Research.PairedFTDMWave (clockPulse_eq)
open FlickerWaveform.PrimeFlicker_Definitions (wavesetDepthPulse_eq_dvd_indicator)
open LimitsAndBounds.CompositeKnowledgeRules (reflectedQRWithBorrow signature_complement_qr_with_borrow)
open PrimePulseGenerator.FactorialPrimorialGeneratorSource
  (derivedGeneratorFinset mem_derivedGeneratorFinset_iff_prime)
open ExactSpecies.SixRail_EvenSpecies

theorem squarefree_width_mod_twelve {W : ℕ} (h6 : 6 ∣ W) (hfree : Squarefree W) : W%12 = 6 := by
  have h4 : ¬4 ∣ W := fun h => (by decide : ¬IsUnit (2 : ℕ)) (hfree 2 h)
  omega

/-- A squarefree even primorial divisible by three has width 6 modulo 12.
Its wave quotient contributes one parity bit to the physical residue. -/
theorem rail_from_wave_address {W : ℕ} (hW : W % 12 = 6) (j s : ℕ) :
    (W*j+s) % 12 = (6*(j%2)+s) % 12 := by
  have h : Nat.ModEq 12 W 6 := hW
  calc
    _ = (6*j+s) % 12 := (h.mul_right j).add_right s
    _ = _ := by omega

theorem rail_from_primorial_multiple {W : ℕ} (hW : W%12 = 6) (m j s : ℕ) :
    (m*W*j+s)%12 = (6*((m*j)%2)+s)%12 := by
  rw [show m*W*j = W*(m*j) by ring]
  exact rail_from_wave_address hW _ _

/-- Both rail fields come from the same reflected reading used for the exact species. -/
theorem paired_read_six_rail {W M a : ℕ} (hW : 0 < W) (ha : 7 ≤ a) (haM : a ≤ M)
    (hl : a.Coprime 6) (hu : (2*M-a).Coprime 6) :
    let samples := pairedRead W (2*M) (readTDMBurauState W a)
    ∃ c lo hi, evenRailOf (2*M) = some c ∧ samples.1.mod12Rail = some lo ∧
      samples.2.mod12Rail = some hi ∧
      ((lo,hi) ∈ admissibleUnorderedRailPairs c ∨ (hi,lo) ∈ admissibleUnorderedRailPairs c) := by
  dsimp only
  rw [pairedRead_at hW (by omega)]
  obtain ⟨c, hc, lo, hi, hl', hu', hs⟩ := evenRail_routing_sound_and_complete
    (E := 2*M) (x := a) (y := 2*M-a) (by omega) (by omega) (by omega) ha (by omega) hl hu
  exact ⟨c, lo, hi, hc, hl', hu', hs⟩

/-- The six admissible radius sets above the exceptional endpoint seeds 2 and 3. -/
theorem radius_classes {M r : ℕ} (hr : r ≤ M) :
    (((M-r)%6 = 1 ∨ (M-r)%6 = 5) ∧ ((M+r)%6 = 1 ∨ (M+r)%6 = 5)) ↔
      ((2*M)%12 = 0 ∧ (r%6 = 1 ∨ r%6 = 5)) ∨ ((2*M)%12 = 2 ∧ r%6 = 0) ∨
      ((2*M)%12 = 4 ∧ r%6 = 3) ∨ ((2*M)%12 = 6 ∧ (r%6 = 2 ∨ r%6 = 4)) ∨
      ((2*M)%12 = 8 ∧ r%6 = 3) ∨ ((2*M)%12 = 10 ∧ r%6 = 0) := by
  have hm : M%6 = 0 ∨ M%6 = 1 ∨ M%6 = 2 ∨ M%6 = 3 ∨ M%6 = 4 ∨ M%6 = 5 := by omega
  rcases hm with h|h|h|h|h|h <;> omega

/-- A positive first signed harmonic fires as a proper strike only beyond the source square. -/
def transmittedStrike (W q j s : ℕ) : Prop :=
  q^2 ≤ W*j+s ∧ (transmit W j s).bandAt W q 0 = (q : ℤ)-1

private theorem transmitted_strike_iff {W j s q : ℕ} (hn : 2 ≤ W*j+s) (hp : q.Prime) :
    transmittedStrike W q j s ↔ squareStrike W q (W*j+s) := by
  rw [transmittedStrike, transmitted_bandAt hn hp, flickerBand, squareStrike, clockPulse_eq hp.pos]
  simp only [wavesetDepthPulse_eq_dvd_indicator hp.pos, zero_add, pow_one, pow_zero, one_dvd, ite_true]
  have := hp.two_le
  by_cases hd : q ∣ W*j+s
  · simp [hd]
  · simp [hd]
    omega

/-- The mirror uses the transmitted lower quotient and slot and the borrow of the target. -/
def pairedBandHit (W E a q : ℕ) : Prop :=
  let u := reflectedQRWithBorrow W (E/W) (E%W) (a/W) (a%W)
  transmittedStrike W q (a/W) (a%W) ∨ transmittedStrike W q u.1 u.2

theorem paired_band_hit_iff {W E a q : ℕ} (hW : 0 < W) (ha : 2 ≤ a) (hu : a+2 ≤ E)
    (hq : q.Prime) :
    pairedBandHit W E a q ↔ squareStrike W q a ∨ squareStrike W q (E-a) := by
  obtain ⟨h1,h2⟩ := signature_complement_qr_with_borrow (E := E) (L := a) hW (by omega : a ≤ E)
  rw [pairedBandHit, ← h1, ← h2]
  have hl := @transmitted_strike_iff W (a/W) (a%W) q (by simpa only [Nat.div_add_mod] using ha) hq
  have hr := @transmitted_strike_iff W ((E-a)/W) ((E-a)%W) q (by rw [Nat.div_add_mod]; omega) hq
  simpa only [Nat.div_add_mod] using or_congr hl hr

/-- Any clipped, rail-selected FTDM head equals the pointwise read of the two signed frames. -/
theorem mem_cleared_iff_paired_bands {W E a z : ℕ} (hW : 0 < W) (R : Finset ℕ)
    (ha : 2 ≤ a) (hu : a+2 ≤ E) :
    a ∈ cleared W z R id (fun n => E-n) ↔
      a ∈ R ∧ ∀ q ∈ derivedGeneratorFinset z, ¬ pairedBandHit W E a q := by
  simp only [cleared, cutoffPulseRows, Finset.mem_sdiff, Finset.mem_union,
    Finset.mem_biUnion, Finset.mem_filter, id_eq]
  constructor
  · rintro ⟨hr, hc⟩
    refine ⟨hr, ?_⟩
    intro q hq hh
    have hp := (mem_derivedGeneratorFinset_iff_prime.mp hq).2
    rcases (paired_band_hit_iff hW ha hu hp).mp hh with h | h
    · exact hc (Or.inl ⟨q,hq,hr,h⟩)
    · exact hc (Or.inr ⟨q,hq,hr,h⟩)
  · rintro ⟨hr, hc⟩
    refine ⟨hr, ?_⟩
    rintro (⟨q,hq,_,h⟩ | ⟨q,hq,_,h⟩)
    · exact hc q hq ((paired_band_hit_iff hW ha hu (mem_derivedGeneratorFinset_iff_prime.mp hq).2).mpr (Or.inl h))
    · exact hc q hq ((paired_band_hit_iff hW ha hu (mem_derivedGeneratorFinset_iff_prime.mp hq).2).mpr (Or.inr h))

open ExactSpecies.RSC_canonicalDefinitions (indexedRSC5Of indexedRSC5_omega_and_bigOmega_conservation)
open ExactSpecies.ExactSpecies_canonicalDefinitions (classify5Tuple exactSpeciesOf)

/-- Crosswalk from the actual five-state classifier to a prime odd core. -/
theorem core_singleton_iff (E : ℕ) : oddCoreSpecies5Of E = .Core_Singleton ↔ (evenOddCore E).Prime := by
  let U := evenOddCore E
  by_cases hU : U ≤ 1
  · have hn : ¬ U.Prime := fun hp => by have := hp.two_le; omega
    simp [oddCoreSpecies5Of, ← show U = evenOddCore E from rfl, hU, hn]
  let I := indexedRSC5Of U
  obtain ⟨_, hs, hj, _⟩ := indexedRSC5_omega_and_bigOmega_conservation (n := U) (by omega)
  change I.s ≤ I.ell at hs
  change I.j0 = I.j - I.s at hj
  have hc : oddCoreSpecies5Of E = .Core_Singleton ↔ I.k = 1 ∧ I.j0 + I.ell = 0 := by
    change (if U ≤ 1 then _ else if I.j0 + I.ell == 0 then
      (if I.k == 1 then _ else _) else if I.k == 0 then _ else _) = _ ↔ _
    simp only [ite_eq_right hU, beq_iff_eq]
    split_ifs <;> simp_all
  rw [hc, ← FlickerWaveform.ExactSpeciesBridge.exactSpeciesOf_eq_PA_iff_prime (n := U) (by omega)]
  change _ ↔ classify5Tuple I = .P_A
  constructor
  · rintro ⟨hk, hz⟩
    have h0 : I.j = 0 := by omega
    have hc0 : I.ell = 0 := by omega
    simp [classify5Tuple, hk, h0, hc0]
  · intro hp
    unfold classify5Tuple at hp
    split_ifs at hp
    simp_all

private theorem core_of_odd_midpoint {M : ℕ} (hM : M%2 = 1) : evenOddCore (2*M) = M := by
  let α := evenTwoAdicDepth (2*M)
  obtain ⟨hd, hn⟩ := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec
    (n := 2*M) (p := 2) (by omega) (by decide)
  change 2^α ∣ 2*M at hd
  change ¬ 2^(α+1) ∣ 2*M at hn
  have hα : α = 1 := by
    by_cases h0 : α = 0
    · simp [h0] at hn
    by_contra h
    have h4 : 4 ∣ 2*M := dvd_trans (pow_dvd_pow 2 (by omega : 2 ≤ α)) hd
    omega
  change (2*M) / 2^α = M
  rw [hα, pow_one]
  omega

/-- Above the exceptional 3+3 diagonal, only the two odd unit midpoint rails
with the singleton odd core carry the midpoint as an FTDM winner. -/
theorem midpoint_winner_iff_singleton_rail {W M : ℕ} (hW : 0 < W) (hM : 4 ≤ M) :
    M ∈ frameWinners W (2*M) ↔
    ((2*M)%12 = 2 ∨ (2*M)%12 = 10) ∧ oddCoreSpecies5Of (2*M) = .Core_Singleton := by
  rw [mem_frameWinners hW, core_singleton_iff]
  constructor
  · rintro ⟨_, hp, _⟩
    have h2 := hp.eq_two_or_odd.resolve_left (by omega : M ≠ 2)
    have h3 : ¬ 3 ∣ M := fun hd => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd
      omega
    have ho : M%2 = 1 := by omega
    exact ⟨by omega, (core_of_odd_midpoint ho).symm ▸ hp⟩
  · rintro ⟨hf, hp⟩
    rw [core_of_odd_midpoint (by omega : M%2 = 1)] at hp
    exact ⟨by omega, hp, (by simpa only [show 2*M-M = M by omega] using hp)⟩

theorem rail_six_singleton_iff_six {M : ℕ} (hrail : (2*M)%12 = 6) :
    oddCoreSpecies5Of (2*M) = .Core_Singleton ↔ 2*M = 6 := by
  rw [core_singleton_iff, core_of_odd_midpoint (by omega : M%2 = 1)]
  constructor
  · intro hp
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (by omega : 3 ∣ M)
    omega
  · intro h
    rw [show M = 3 by omega]
    exact Nat.prime_three

open LimitsAndBounds.Shield_AntiShield.BilateralShieldCoalescence

/-- Receive the old guarded Extremis certificate at the matching physical address. -/
theorem extremis_winner_of_guarded_prime {W M q g : ℕ} (hW : 0 < W)
    (hq : IsFirstNonDivisorPrime M q) (hz : InGuardedUpperShieldZone M q g) (hg : g.Prime) :
    2*M-g ∈ frameWinners W (2*M) := by
  obtain ⟨hl, hsum⟩ := guarded_upper_shield_prime_yields_goldbach_pair hq hz hg
  have hmg := (le_max_left M (2*M-q^2)).trans_lt
    (LimitsAndBounds.GPFownershipRules.natMax_eq_max _ _ ▸ hz.1)
  apply (mem_frameWinners hW).mpr
  exact ⟨⟨hl.two_le, by omega⟩, hl, (by simpa only [show 2*M-(2*M-g) = g by omega] using hg)⟩

open FlickerWaveform.Evolution.PnPlusOneFlickerEvolution (PnPlusOneEvolutionStep uniqueStruckCopyIndex)

/-- Continue the incoming source on both actual primorial copies. Each slot has its own struck copy. -/
theorem paired_successor_bands (s : PnPlusOneEvolutionStep) {E a : ℕ}
    (hW : 0 < s.W_n) (ha : 2 ≤ a) (hu : a+2 ≤ E) :
    let W := s.W_n
    let q := s.p_next
    let u := reflectedQRWithBorrow W (E/W) (E%W) (a/W) (a%W)
    (transmit W (a/W) (a%W)).bandAt W q 0 =
      (if (a/W)%q = uniqueStruckCopyIndex W q (a%W) then (q : ℤ)-1 else -1) ∧
    (transmit W u.1 u.2).bandAt W q 0 =
      (if u.1%q = uniqueStruckCopyIndex W q u.2 then (q : ℤ)-1 else -1) := by
  dsimp only
  obtain ⟨h1,h2⟩ := signature_complement_qr_with_borrow (E := E) (L := a) hW (by omega : a ≤ E)
  rw [← h1, ← h2]
  constructor
  · exact (transmitted_bandAt (by simpa only [Nat.div_add_mod] using ha) s.hp_next 0).trans
      (Goldbach.Research.FlickerFTDMTransmission.next_coset_band s _ _)
  · exact (transmitted_bandAt (by rw [Nat.div_add_mod]; omega) s.hp_next 0).trans
      (Goldbach.Research.FlickerFTDMTransmission.next_coset_band s _ _)

/-- Every synchronized midpoint phase has arbitrarily large witnessed targets with
all FTDM winners in the interior, beyond any two fixed Extremis and midpoint windows. -/
theorem interior_winners_on_each_phase {W : ℕ} (hW : 0 < W) (h6 : 6 ∣ W) (phase R H : ℕ) :
    ∃ M, H < M ∧ M % (2*W) = phase % (2*W) ∧ (2*M)%12 = (2*phase)%12 ∧
      (frameWinners W (2*M)).Nonempty ∧
      ∀ a ∈ frameWinners W (2*M), R < a ∧ R < M-a := by
  obtain ⟨M, hm, hc, ⟨G,_⟩, hext, hmid⟩ :=
    Goldbach.Research.CosetContinuation.prime_pair_outside_both_windows
      (W := 2*W) (by omega) phase R H
  have hm6 : M%6 = phase%6 := hc.of_dvd (dvd_trans h6 (dvd_mul_left W 2))
  refine ⟨M, hm, hc, by omega,
    (Goldbach.Research.FlickerFTDMTransmission.frameWinners_nonempty_iff_goldbach hW _).mpr ⟨G⟩, ?_⟩
  intro a h
  obtain ⟨⟨_, ha⟩, hl, hu⟩ := (mem_frameWinners hW).mp h
  constructor
  · exact lt_of_not_ge (fun h => hext a h hu)
  · by_contra hn
    have hh := (hmid (M-a) (by omega)).1
    exact hh (by simpa only [show M-(M-a) = a by omega] using hl)

open Topologies.Domains.ExactExponentDomains_PrimeEx (eDepthExec eDepthExec_spec mem_primeDivisorSupport_iff)
open ExactSpecies.PrimeEX.PrimeExDefinitions (linExp sqInd)
open ExactSpecies.PrimeEX.DehydratingPrimeEx (primeSupportFinset)

private theorem depth_from_consecutive_powers {n p d : ℕ} (hn : 1 ≤ n) (hp : 2 ≤ p)
    (hd : p^d ∣ n) (hs : ¬p^(d+1) ∣ n) : eDepthExec n p = d := by
  obtain ⟨hlo,hhi⟩ := eDepthExec_spec hn hp
  apply Nat.le_antisymm
  · by_contra h
    exact hs (dvd_trans (pow_dvd_pow p (by omega : d+1 ≤ eDepthExec n p)) hlo)
  · by_contra h
    exact hhi (dvd_trans (pow_dvd_pow p (by omega : eDepthExec n p+1 ≤ d)) hd)

/-- The old six examples share a singleton contributor 5 and a square contributor 3. -/
private theorem mixed_core_of_depths {E : ℕ} (hE : 2 ≤ E) (he : E%2 = 0)
    (h9 : 9 ∣ E) (h27 : ¬27 ∣ E) (h5 : 5 ∣ E) (h25 : ¬25 ∣ E) :
    oddCoreSpecies5Of E = .Core_Mixed := by
  let U := evenOddCore E
  let I := indexedRSC5Of U
  have hrec := (even_reconstruct_twoAdic_mul_oddCore (by omega : 1 ≤ E) he).1
  change 2^evenTwoAdicDepth E * U = E at hrec
  have lift (d : ℕ) (hc : d.Coprime 2) : d ∣ E ↔ d ∣ U := by
    rw [← hrec]
    exact (hc.pow_right _).dvd_mul_left
  have hu : 1 ≤ U := by
    by_contra h
    rw [show U = 0 by omega, mul_zero] at hrec
    omega
  have hu5 := (lift 5 (by decide)).mp h5
  have hu9 := (lift 9 (by decide)).mp h9
  have h3 := depth_from_consecutive_powers (p := 3) (d := 2) hu (by decide) hu9
    (fun h => h27 ((lift 27 (by decide)).mpr h))
  have h5' := depth_from_consecutive_powers (p := 5) (d := 1) hu (by decide) hu5
    (fun h => h25 ((lift 25 (by decide)).mpr h))
  have hmem3 : 3 ∈ primeSupportFinset U := (mem_primeDivisorSupport_iff hu).mpr
    ⟨by decide, dvd_trans (by decide : 3 ∣ 9) hu9⟩
  have hmem5 : 5 ∈ primeSupportFinset U := (mem_primeDivisorSupport_iff hu).mpr ⟨by decide,hu5⟩
  have hk : linExp (eDepthExec U 5) ≤ I.k :=
    Finset.single_le_sum (f := fun p => linExp (eDepthExec U p)) (fun _ _ => Nat.zero_le _) hmem5
  have hj : sqInd (eDepthExec U 3) ≤ I.j :=
    Finset.single_le_sum (f := fun p => sqInd (eDepthExec U p)) (fun _ _ => Nat.zero_le _) hmem3
  rw [h5'] at hk
  rw [h3] at hj
  change 1 ≤ I.k at hk
  change 1 ≤ I.j at hj
  obtain ⟨_,hs,hj0,_⟩ := indexedRSC5_omega_and_bigOmega_conservation hu
  change I.s ≤ I.ell at hs
  change I.j0 = I.j - I.s at hj0
  have hrep : ¬(I.j0 = 0 ∧ I.ell = 0) := by omega
  change (if U ≤ 1 then _ else if I.j0 + I.ell == 0 then
    (if I.k == 1 then _ else _) else if I.k == 0 then _ else _) = _
  simp [show ¬U ≤ 1 by omega, hrep, show I.k ≠ 0 by omega]

def step165Offsets : Finset ℕ := {89, 1709, 179, 1259, 359, 11159}

/-- The six historical dyadic/chiral examples give mixed cores on exactly two target rails. -/
theorem step165_mixed_rail_winners {W p d : ℕ} (hW : 0 < W) (hp : p.Prime)
    (hbig : 11159 ≤ p) (hphase : p % 151200 = 1) (hd : d ∈ step165Offsets) :
    d ∈ frameWinners W (p+d) ∧ oddCoreSpecies5Of (p+d) = .Core_Mixed ∧
    (p+d)%12 = (if d = 89 ∨ d = 1709 then 6 else 0) := by
  simp only [step165Offsets,Finset.mem_insert,Finset.mem_singleton] at hd
  have hprime : d.Prime := by
    apply (Goldbach.OtherLocalLawsAndLimits.isPrimeSqrtExec_eq_true_iff_prime _).mp
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  have hf : d ≤ p ∧ (p+d)%2 = 0 ∧ 9 ∣ p+d ∧ ¬27 ∣ p+d ∧ 5 ∣ p+d ∧ ¬25 ∣ p+d ∧
      (p+d)%12 = (if d = 89 ∨ d = 1709 then 6 else 0) := by
    split_ifs <;> omega
  obtain ⟨hle,he,h9,h27,h5,h25,hr⟩ := hf
  refine ⟨(mem_frameWinners hW).mpr ⟨⟨hprime.two_le, by omega⟩,hprime, by simpa using hp⟩,
    mixed_core_of_depths (by omega) he h9 h27 h5 h25, hr⟩

theorem step165_unbounded_ftdm_examples {W : ℕ} (hW : 0 < W) (H : ℕ) :
    ∃ p, H < p ∧ p.Prime ∧ ∀ d ∈ step165Offsets,
      d ∈ frameWinners W (p+d) ∧ oddCoreSpecies5Of (p+d) = .Core_Mixed ∧
      (p+d)%12 = (if d = 89 ∨ d = 1709 then 6 else 0) := by
  obtain ⟨p, hsize, hp, hphase⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (H+11159) (by decide : 151200 ≠ 0) (by decide : Nat.Coprime 1 151200)
  exact ⟨p, by omega, hp, fun _ hd => step165_mixed_rail_winners hW hp (by omega) hphase hd⟩

/-- A cut on a whole physical block, valid with either orientation on all six rails. -/
def alignedQuarter (W E : ℕ) : ℕ := W*((E-5)/(4*W))

theorem aligned_quarter_below_square (W E : ℕ) :
    alignedQuarter W E < ((E-5).sqrt/2+1)^2 := by
  have hc : 4*alignedQuarter W E ≤ E-5 := by
    simpa only [alignedQuarter, Nat.mul_assoc] using Nat.mul_div_le (E-5) (4*W)
  have hs := Nat.sqrt_lt'.mp (by omega : (E-5).sqrt < 2*((E-5).sqrt/2+1))
  rw [mul_pow] at hs
  omega

/-- Upper pulses alone supply the tail floor after the paired head on any selection inside the cut. -/
theorem six_rail_aligned_upper_floor (W E : ℕ) (R : Finset ℕ)
    (hR : ∀ a ∈ R, a < alignedQuarter W E) :
    let b := (E-5).sqrt/2
    let V := cleared W b R id (fun a => E-a)
    Goldbach.Research.TwinGoldbachTransfer.clippedFloor W (E-5) b R id (fun a => E-a) =
      V.card - ∑ q ∈ derivedGeneratorFinset (E-5).sqrt \ derivedGeneratorFinset b,
        (V.filter fun a => squareStrike W q (E-a)).card := by
  apply Goldbach.Research.TwinGoldbachTransfer.clippedFloor_eq_upper_tail (b := (E-5).sqrt/2+1)
  · intro q hq
    obtain ⟨hroot,hhead⟩ := Finset.mem_sdiff.mp hq
    have hp := (mem_derivedGeneratorFinset_iff_prime.mp hroot).2
    by_contra h
    exact hhead (mem_derivedGeneratorFinset_iff_prime.mpr ⟨by omega,hp⟩)
  · intro a ha
    exact (hR a (Finset.mem_sdiff.mp ha).1).trans (aligned_quarter_below_square W E)

end ExactFlickerTheorem.Goldbach.Research.ProofPathChecks.SixRailWaveSync

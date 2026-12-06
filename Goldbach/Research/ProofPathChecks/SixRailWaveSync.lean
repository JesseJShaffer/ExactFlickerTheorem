import Goldbach.Research.TwinGoldbachTransfer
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
  have h4 : ¬4 ∣ W := fun h => by
    have hu := Nat.isUnit_iff.mp (hfree 2 h)
    norm_num at hu
  rcases h6 with ⟨k, rfl⟩
  have hk := Nat.div_add_mod k 2
  rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
  · exfalso
    exact h4 ⟨3 * (k / 2), by linarith⟩
  · rw [show 6 * k = 12 * (k / 2) + 6 by linarith, Nat.mul_add_mod]

/-- A squarefree even primorial divisible by three has width 6 modulo 12.
Its wave quotient contributes one parity bit to the physical residue. -/
theorem rail_from_wave_address {W : ℕ} (hW : W % 12 = 6) (j s : ℕ) :
    (W*j+s) % 12 = (6*(j%2)+s) % 12 := by
  have h : Nat.ModEq 12 W 6 := hW
  calc
    _ = (6*j+s) % 12 := (h.mul_right j).add_right s
    _ = _ := by
      have hj := Nat.div_add_mod j 2
      rw [show 6 * j + s = 12 * (j / 2) + (6 * (j % 2) + s) by linarith, Nat.mul_add_mod]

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
  have ha2M : a ≤ 2 * M := by linarith
  have hsum : a + (2 * M - a) = 2 * M := Nat.add_sub_of_le ha2M
  rw [pairedRead_at hW ha2M]
  obtain ⟨c, hc, lo, hi, hl', hu', hs⟩ := evenRail_routing_sound_and_complete
    (E := 2*M) (x := a) (y := 2*M-a) (Nat.mul_mod_right 2 M) (by linarith) hsum ha (by linarith) hl hu
  exact ⟨c, lo, hi, hc, hl', hu', hs⟩

/-- The six admissible radius sets above the exceptional endpoint seeds 2 and 3. -/
theorem radius_classes {M r : ℕ} (hr : r ≤ M) :
    (((M-r)%6 = 1 ∨ (M-r)%6 = 5) ∧ ((M+r)%6 = 1 ∨ (M+r)%6 = 5)) ↔
      ((2*M)%12 = 0 ∧ (r%6 = 1 ∨ r%6 = 5)) ∨ ((2*M)%12 = 2 ∧ r%6 = 0) ∨
      ((2*M)%12 = 4 ∧ r%6 = 3) ∨ ((2*M)%12 = 6 ∧ (r%6 = 2 ∨ r%6 = 4)) ∨
      ((2*M)%12 = 8 ∧ r%6 = 3) ∨ ((2*M)%12 = 10 ∧ r%6 = 0) := by
  have hMlt : M % 6 < 6 := Nat.mod_lt M (by norm_num)
  have hrlt : r % 6 < 6 := Nat.mod_lt r (by norm_num)
  have h2M : (2 * M) % 12 = 2 * (M % 6) := by
    have hM := Nat.div_add_mod M 6
    have hlt : 2 * (M % 6) < 12 := by linarith
    rw [show 2 * M = 12 * (M / 6) + 2 * (M % 6) by linarith, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  have hsub : (M - r) % 6 = (M % 6 + (6 - r % 6)) % 6 := by
    have hM := Nat.div_add_mod M 6
    have hr_div := Nat.div_add_mod r 6
    have hMr := Nat.sub_add_cancel hr
    have h6r := Nat.add_sub_of_le (le_of_lt hrlt)
    have heq : 6 * (M / 6) + (M % 6 + (6 - r % 6)) = (M - r) + 6 * (r / 6 + 1) := by linarith
    have hmod := congrArg (· % 6) heq
    rw [Nat.mul_add_mod, Nat.add_mul_mod_self_left] at hmod
    exact hmod.symm
  have hcases : ∀ n : ℕ, n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by
    intro n
    have hlt : n % 6 < 6 := Nat.mod_lt n (by norm_num)
    set k := n % 6
    rcases k with _ | _ | _ | _ | _ | _ | k'
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    · exfalso; linarith
  rw [hsub, Nat.add_mod M r 6, h2M]
  rcases hcases M with hM | hM | hM | hM | hM | hM <;>
  rcases hcases r with hr6 | hr6 | hr6 | hr6 | hr6 | hr6 <;>
  (rw [hM, hr6]; simp)

/-- A positive first signed harmonic fires as a proper strike only beyond the source square. -/
def transmittedStrike (W q j s : ℕ) : Prop :=
  q^2 ≤ W*j+s ∧ (transmit W j s).bandAt W q 0 = (q : ℤ)-1

private theorem transmitted_strike_iff {W j s q : ℕ} (hn : 2 ≤ W*j+s) (hp : q.Prime) :
    transmittedStrike W q j s ↔ squareStrike W q (W*j+s) := by
  rw [transmittedStrike, transmitted_bandAt hn hp, flickerBand, squareStrike, clockPulse_eq hp.pos]
  simp only [wavesetDepthPulse_eq_dvd_indicator hp.pos, zero_add, pow_one, pow_zero, one_dvd, ite_true]
  by_cases hd : q ∣ W*j+s
  · simp [hd]
  · constructor
    · rintro ⟨_, heq⟩
      simp only [hd, ite_false, mul_zero] at heq
      have hq : (2 : ℤ) ≤ (q : ℤ) := Int.ofNat_le.mpr hp.two_le
      linarith
    · rintro ⟨_, h1⟩
      simp [hd] at h1

/-- The mirror uses the transmitted lower quotient and slot and the borrow of the target. -/
def pairedBandHit (W E a q : ℕ) : Prop :=
  let u := reflectedQRWithBorrow W (E/W) (E%W) (a/W) (a%W)
  transmittedStrike W q (a/W) (a%W) ∨ transmittedStrike W q u.1 u.2

theorem paired_band_hit_iff {W E a q : ℕ} (hW : 0 < W) (ha : 2 ≤ a) (hu : a+2 ≤ E)
    (hq : q.Prime) :
    pairedBandHit W E a q ↔ squareStrike W q a ∨ squareStrike W q (E-a) := by
  have haE : a ≤ E := by linarith
  obtain ⟨h1,h2⟩ := signature_complement_qr_with_borrow (E := E) (L := a) hW haE
  rw [pairedBandHit, ← h1, ← h2]
  have hl := @transmitted_strike_iff W (a/W) (a%W) q (by simpa only [Nat.div_add_mod] using ha) hq
  have hr := @transmitted_strike_iff W ((E-a)/W) ((E-a)%W) q
    (by rw [Nat.div_add_mod]; linarith [Nat.sub_add_cancel haE]) hq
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
  · have hn : ¬ U.Prime := fun hp => by linarith [hp.two_le]
    simp [oddCoreSpecies5Of, ← show U = evenOddCore E from rfl, hU, hn]
  have hU2 : 2 ≤ U := Nat.lt_of_not_ge hU
  let I := indexedRSC5Of U
  obtain ⟨hsj, hs, hj, _⟩ := indexedRSC5_omega_and_bigOmega_conservation (n := U) (by linarith)
  change I.s ≤ I.j at hsj
  change I.s ≤ I.ell at hs
  change I.j0 = I.j - I.s at hj
  have hc : oddCoreSpecies5Of E = .Core_Singleton ↔ I.k = 1 ∧ I.j0 + I.ell = 0 := by
    change (if U ≤ 1 then _ else if I.j0 + I.ell == 0 then
      (if I.k == 1 then _ else _) else if I.k == 0 then _ else _) = _ ↔ _
    simp only [ite_eq_right hU, beq_iff_eq]
    split_ifs <;> simp_all
  rw [hc, ← FlickerWaveform.ExactSpeciesBridge.exactSpeciesOf_eq_PA_iff_prime (n := U) hU2]
  change _ ↔ classify5Tuple I = .P_A
  constructor
  · rintro ⟨hk, hz⟩
    have hc0 : I.ell = 0 := by linarith
    have h0 : I.j = 0 := by linarith [Nat.sub_add_cancel hsj]
    simp [classify5Tuple, hk, h0, hc0]
  · intro hp
    unfold classify5Tuple at hp
    split_ifs at hp
    simp_all

private theorem core_of_odd_midpoint {M : ℕ} (hM : M%2 = 1) : evenOddCore (2*M) = M := by
  have hMpos : 1 ≤ M := by
    by_contra h
    have h0 : M = 0 := by linarith
    rw [h0] at hM
    norm_num at hM
  let α := evenTwoAdicDepth (2*M)
  obtain ⟨hd, hn⟩ := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec
    (n := 2*M) (p := 2) (by linarith) (by norm_num)
  change 2^α ∣ 2*M at hd
  change ¬ 2^(α+1) ∣ 2*M at hn
  have hα : α = 1 := by
    by_cases h0 : α = 0
    · simp [h0] at hn
    by_cases h1 : α = 1
    · exact h1
    exfalso
    have hpos : 1 ≤ α := Nat.succ_le_of_lt (Nat.pos_of_ne_zero h0)
    have h2 : 2 ≤ α := Nat.succ_le_of_lt (lt_of_le_of_ne hpos (Ne.symm h1))
    have h4 : 4 ∣ 2*M := dvd_trans (pow_dvd_pow 2 h2) hd
    rcases h4 with ⟨t, ht⟩
    have hMe : M = 2 * t := by linarith
    rw [hMe, Nat.mul_mod_right] at hM
    norm_num at hM
  change (2*M) / 2^α = M
  rw [hα, pow_one]
  exact Nat.mul_div_right M (by norm_num)

/-- Above the exceptional 3+3 diagonal, only the two odd unit midpoint rails
with the singleton odd core carry the midpoint as an FTDM winner. -/
theorem midpoint_winner_iff_singleton_rail {W M : ℕ} (hW : 0 < W) (hM : 4 ≤ M) :
    M ∈ frameWinners W (2*M) ↔
    ((2*M)%12 = 2 ∨ (2*M)%12 = 10) ∧ oddCoreSpecies5Of (2*M) = .Core_Singleton := by
  have h2M : (2 * M) % 12 = 2 * (M % 6) := by
    have hdm := Nat.div_add_mod M 6
    have hlt : 2 * (M % 6) < 12 := by linarith [Nat.mod_lt M (by norm_num : 0 < 6)]
    rw [show 2 * M = 12 * (M / 6) + 2 * (M % 6) by linarith, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  rw [mem_frameWinners hW, core_singleton_iff]
  constructor
  · rintro ⟨_, hp, _⟩
    have h2 : M % 2 = 1 := hp.eq_two_or_odd.resolve_left (by linarith)
    have h3 : ¬ 3 ∣ M := fun hd => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd
      linarith
    have hrail : (2 * M) % 12 = 2 ∨ (2 * M) % 12 = 10 := by
      rw [h2M]
      have hm2 : (M % 6) % 2 = 1 := by
        rw [Nat.mod_mod_of_dvd M (by norm_num : 2 ∣ 6), h2]
      have hm3 : (M % 6) % 3 ≠ 0 := by
        rw [Nat.mod_mod_of_dvd M (by norm_num : 3 ∣ 6)]
        exact fun h0 => h3 (Nat.dvd_of_mod_eq_zero h0)
      have hlt6 : M % 6 < 6 := Nat.mod_lt M (by norm_num)
      set r := M % 6
      rcases r with _ | _ | _ | _ | _ | _ | r'
      · norm_num at hm2
      · exact Or.inl rfl
      · norm_num at hm2
      · exfalso; exact hm3 (by norm_num)
      · norm_num at hm2
      · exact Or.inr rfl
      · exfalso; linarith
    exact ⟨hrail, (core_of_odd_midpoint h2).symm ▸ hp⟩
  · rintro ⟨hf, hp⟩
    have ho : M % 2 = 1 := by
      rw [h2M] at hf
      have hmod := Nat.mod_mod_of_dvd M (by norm_num : 2 ∣ 6)
      rcases hf with hf | hf
      · have h1 : M % 6 = 1 := by linarith
        rw [h1] at hmod
        norm_num at hmod
        exact hmod.symm
      · have h5 : M % 6 = 5 := by linarith
        rw [h5] at hmod
        norm_num at hmod
        exact hmod.symm
    rw [core_of_odd_midpoint ho] at hp
    exact ⟨⟨by linarith, le_of_eq (Nat.mul_div_right M (by norm_num)).symm⟩, hp,
      by simpa only [show 2 * M - M = M from Nat.sub_eq_of_eq_add (by ring)] using hp⟩

theorem rail_six_singleton_iff_six {M : ℕ} (hrail : (2*M)%12 = 6) :
    oddCoreSpecies5Of (2*M) = .Core_Singleton ↔ 2*M = 6 := by
  have h2M : (2 * M) % 12 = 2 * (M % 6) := by
    have hdm := Nat.div_add_mod M 6
    have hlt : 2 * (M % 6) < 12 := by linarith [Nat.mod_lt M (by norm_num : 0 < 6)]
    rw [show 2 * M = 12 * (M / 6) + 2 * (M % 6) by linarith, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  have hm6 : M % 6 = 3 := by linarith
  have ho : M % 2 = 1 := by
    have hmod := Nat.mod_mod_of_dvd M (by norm_num : 2 ∣ 6)
    rw [hm6] at hmod
    norm_num at hmod
    exact hmod.symm
  rw [core_singleton_iff, core_of_odd_midpoint ho]
  constructor
  · intro hp
    have h3 : 3 ∣ M := ⟨2 * (M / 6) + 1, by linarith [Nat.div_add_mod M 6]⟩
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3
    linarith
  · intro h
    rw [show M = 3 by linarith]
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
  exact ⟨⟨hl.two_le, by rw [Nat.mul_div_right M (by norm_num)]; linarith⟩, hl,
    by simpa only [show 2 * M - (2 * M - g) = g from Nat.sub_eq_of_eq_add (by linarith)] using hg⟩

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
  have haE : a ≤ E := by linarith
  obtain ⟨h1,h2⟩ := signature_complement_qr_with_borrow (E := E) (L := a) hW haE
  rw [← h1, ← h2]
  constructor
  · exact (transmitted_bandAt (by simpa only [Nat.div_add_mod] using ha) s.hp_next 0).trans
      (Goldbach.Research.FlickerFTDMTransmission.next_coset_band s _ _)
  · exact (transmitted_bandAt (by rw [Nat.div_add_mod]; linarith [Nat.sub_add_cancel haE]) s.hp_next 0).trans
      (Goldbach.Research.FlickerFTDMTransmission.next_coset_band s _ _)

open Topologies.Domains.ExactExponentDomains_PrimeEx (eDepthExec eDepthExec_spec mem_primeDivisorSupport_iff)
open ExactSpecies.PrimeEX.PrimeExDefinitions (linExp sqInd)
open ExactSpecies.PrimeEX.DehydratingPrimeEx (primeSupportFinset)

private theorem depth_from_consecutive_powers {n p d : ℕ} (hn : 1 ≤ n) (hp : 2 ≤ p)
    (hd : p^d ∣ n) (hs : ¬p^(d+1) ∣ n) : eDepthExec n p = d := by
  obtain ⟨hlo,hhi⟩ := eDepthExec_spec hn hp
  apply Nat.le_antisymm
  · by_contra h
    exact hs (dvd_trans (pow_dvd_pow p (Nat.succ_le_of_lt (Nat.lt_of_not_ge h))) hlo)
  · by_contra h
    exact hhi (dvd_trans (pow_dvd_pow p (Nat.succ_le_of_lt (Nat.lt_of_not_ge h))) hd)

/-- The old six examples share a singleton contributor 5 and a square contributor 3. -/
private theorem mixed_core_of_depths {E : ℕ} (hE : 2 ≤ E) (he : E%2 = 0)
    (h9 : 9 ∣ E) (h27 : ¬27 ∣ E) (h5 : 5 ∣ E) (h25 : ¬25 ∣ E) :
    oddCoreSpecies5Of E = .Core_Mixed := by
  let U := evenOddCore E
  let I := indexedRSC5Of U
  have hrec := (even_reconstruct_twoAdic_mul_oddCore (by linarith : 1 ≤ E) he).1
  change 2^evenTwoAdicDepth E * U = E at hrec
  have lift (d : ℕ) (hc : d.Coprime 2) : d ∣ E ↔ d ∣ U := by
    rw [← hrec]
    exact (hc.pow_right _).dvd_mul_left
  have hu : 1 ≤ U := by
    by_contra h
    rw [show U = 0 by linarith, mul_zero] at hrec
    linarith
  have hu5 := (lift 5 (by norm_num)).mp h5
  have hu9 := (lift 9 (by norm_num)).mp h9
  have h3 := depth_from_consecutive_powers (p := 3) (d := 2) hu (by norm_num) hu9
    (fun h => h27 ((lift 27 (by norm_num)).mpr h))
  have h5' := depth_from_consecutive_powers (p := 5) (d := 1) hu (by norm_num) hu5
    (fun h => h25 ((lift 25 (by norm_num)).mpr h))
  have hmem3 : 3 ∈ primeSupportFinset U := (mem_primeDivisorSupport_iff hu).mpr
    ⟨Nat.prime_three, dvd_trans ⟨3, rfl⟩ hu9⟩
  have hmem5 : 5 ∈ primeSupportFinset U := (mem_primeDivisorSupport_iff hu).mpr ⟨by norm_num,hu5⟩
  have hk : linExp (eDepthExec U 5) ≤ I.k :=
    Finset.single_le_sum (f := fun p => linExp (eDepthExec U p)) (fun _ _ => Nat.zero_le _) hmem5
  have hj : sqInd (eDepthExec U 3) ≤ I.j :=
    Finset.single_le_sum (f := fun p => sqInd (eDepthExec U p)) (fun _ _ => Nat.zero_le _) hmem3
  rw [h5'] at hk
  rw [h3] at hj
  change 1 ≤ I.k at hk
  change 1 ≤ I.j at hj
  obtain ⟨hsj,hs,hj0,_⟩ := indexedRSC5_omega_and_bigOmega_conservation hu
  change I.s ≤ I.j at hsj
  change I.s ≤ I.ell at hs
  change I.j0 = I.j - I.s at hj0
  have hrep : ¬(I.j0 = 0 ∧ I.ell = 0) := by
    rintro ⟨h0, h1⟩
    linarith [Nat.sub_add_cancel hsj]
  have h5U : 5 ≤ U := Nat.le_of_dvd hu hu5
  change (if U ≤ 1 then _ else if I.j0 + I.ell == 0 then
    (if I.k == 1 then _ else _) else if I.k == 0 then _ else _) = _
  simp [show ¬U ≤ 1 by linarith, hrep, show I.k ≠ 0 by linarith]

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
  have hmod (m : ℕ) (hm : m ∣ 151200) : (p + d) % m = (1 + d) % m := by
    rcases hm with ⟨c, hc⟩
    have hdm := Nat.div_add_mod p 151200
    rw [hphase] at hdm
    have hpeq : p + d = m * (c * (p / 151200)) + (1 + d) := by
      generalize p / 151200 = q at hdm ⊢
      rw [← hdm, hc]; ring
    rw [hpeq, Nat.mul_add_mod]
  have hf : d ≤ p ∧ (p+d)%2 = 0 ∧ 9 ∣ p+d ∧ ¬27 ∣ p+d ∧ 5 ∣ p+d ∧ ¬25 ∣ p+d ∧
      (p+d)%12 = (if d = 89 ∨ d = 1709 then 6 else 0) := by
    simp only [Nat.dvd_iff_mod_eq_zero]
    rw [hmod 2 ⟨75600, rfl⟩, hmod 9 ⟨16800, rfl⟩, hmod 27 ⟨5600, rfl⟩,
      hmod 5 ⟨30240, rfl⟩, hmod 25 ⟨6048, rfl⟩, hmod 12 ⟨12600, rfl⟩]
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨by linarith, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  obtain ⟨hle,he,h9,h27,h5,h25,hr⟩ := hf
  have hd_half : d ≤ (p + d) / 2 := (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mpr (by linarith)
  refine ⟨(mem_frameWinners hW).mpr ⟨⟨hprime.two_le, hd_half⟩, hprime, by simpa using hp⟩,
    mixed_core_of_depths (by linarith) he h9 h27 h5 h25, hr⟩

/-- A cut on a whole physical block, valid with either orientation on all six rails. -/
def alignedQuarter (W E : ℕ) : ℕ := W*((E-5)/(4*W))

theorem aligned_quarter_below_square (W E : ℕ) :
    alignedQuarter W E < ((E-5).sqrt/2+1)^2 := by
  have hc : 4*alignedQuarter W E ≤ E-5 := by
    simpa only [alignedQuarter, Nat.mul_assoc] using Nat.mul_div_le (E-5) (4*W)
  have hs := Nat.sqrt_lt'.mp (by
    linarith [Nat.div_add_mod (E-5).sqrt 2, Nat.mod_lt (E-5).sqrt (by norm_num : 0 < 2)] :
      (E-5).sqrt < 2*((E-5).sqrt/2+1))
  rw [mul_pow, show (2 : ℕ) ^ 2 = 4 from rfl] at hs
  linarith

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
    exact hhead (mem_derivedGeneratorFinset_iff_prime.mpr ⟨Nat.le_of_lt_succ (Nat.lt_of_not_ge h), hp⟩)
  · intro a ha
    exact (hR a (Finset.mem_sdiff.mp ha).1).trans (aligned_quarter_below_square W E)

end ExactFlickerTheorem.Goldbach.Research.ProofPathChecks.SixRailWaveSync

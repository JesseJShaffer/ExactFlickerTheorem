module

public import Topologies.PureBaseN
public import Topologies.FiveUP_19UPSpace
public import ExactSpecies.ExactSpecies_canonicalDefinitions
public import ExactSpecies.Catalan.CatalanWeightingFunctions
public import ExactSpecies.PrimeEX.PrimeExDefinitions
public import ExactSpecies.PrimeEX.DehydratingPrimeEx
public import Topologies.EuclideanFractionSignatures
public import FlickerWaveform.EuclideanAnchorBridge
public import FlickerWaveform.NumberLine_ObstructionDensity_Bisection
public import Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard
public import Goldbach.Research.PairedContinuation.ExactFlickerInfinitePnPlusOneClosure
public import Goldbach.Research.PairedContinuation.ZeroOracleShadowWeaveAndKorialCalculusBridge
public import Goldbach.Research.PairedContinuation.OMCPureRatchetCore

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.GCircuitDiodeAndRationalWeierstrassBridge

@[expose] public section

open scoped BigOperators
open ExactFlickerTheorem.Topologies.Domains.NaturalNumbers (ilog2Exec ilog2Exec_spec)
open ExactFlickerTheorem.Topologies.PureBaseN (scaleInvariantY scaleInvariantZ scaleInvariantProcessionChart)
open ExactFlickerTheorem.Topologies.FiveUP_19UPSpace (numericSignature5UPOf)
open ExactFlickerTheorem.Topologies.ModularSignatures (chi4Nat)
open ExactFlickerTheorem.Topologies.EuclideanFractionSignatures (AnchorSeq factorialAnchor factorialAnchor_prod radixAnchor radixAnchor_prod)
open ExactFlickerTheorem.FlickerWaveform.EuclideanAnchorBridge (primorialAnchor nativePrimeAt nativePrimeAt_prime sc_ef07_anchor_prod_eq_stage_and_lighthouses)
open ExactFlickerTheorem.FlickerWaveform.NumberLine_ObstructionDensity_Bisection (stagePrimorial stageMaxPrime)
open ExactFlickerTheorem.Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard (WaveShearQuotientWitness mkWaveShearQuotientWitness zeroFiberHit_iff_dvd)
open ExactFlickerTheorem.ExactSpecies.ExactSpecies_canonicalDefinitions (GlobalExactSpeciesFormulaBundle mkGlobalExactSpeciesFormulas master_fourteen_species_partition_and_HP_HQ_decoupling)
open ExactFlickerTheorem.ExactSpecies.Catalan.CatalanWeightingFunctions (catalanWeightQ)
open ExactFlickerTheorem.ExactSpecies.PrimeEX.PrimeExDefinitions (classifyLocalExponent)
open ExactFlickerTheorem.ExactSpecies.PrimeEX.DehydratingPrimeEx (primeSupportFinset dehydrateNat dehydrateNat_exponent_sum_eq_eDepthExec)
open ExactFlickerTheorem.Topologies.Domains.ExactExponentDomains_PrimeEx (eDepthExec eDepthExec_spec mem_primeDivisorSupport_iff)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ZeroOracleShadowWeaveAndKorialCalculusBridge
  (b_pulse_z b_pulse_z_eq_one_iff_dvd b_pulse_z_eq_zero_iff_not_dvd wave0ZeroOraclePulsePrimes
   mem_wave0ZeroOraclePulsePrimes_iff_prime korial korial_eq_factorial_mul_choose)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.OMCPureRatchetCore (omcWitnessPA)

/-!
# `15-M1` — `G-CIRCUIT` Diode, `+4, -2, +4` Micro-Wave, Flexponents, Binocular 14-Species & Rational Weierstrass
Pure discrete `ℕ / ℤ / ℚ` (`LAW-4` & `LAW-5` clean: zero continuous imports, zero Classical).
-/

-- Section 1: G-CIRCUIT Zero Lock-In, `+4, -2, +4` Micro-Wave & Core Left-Exit Diode

/-- **Theorem 1 (`G-CIRCUIT` 2-Step & 4-Step Odd-Owner Zero Lock-In):** -/
theorem gcircuit_two_step_and_four_step_odd_owner_zero_lockin {q E a : ℕ}
    (hq : Nat.Prime q) (hq3 : 3 ≤ q) (ha : a ≤ E) :
    ¬ (q ∣ (E - a) ∧ q ∣ (E + 2 - a)) ∧ ¬ (q ∣ (E - a) ∧ q ∣ (E + 4 - a)) := by
  have h2 : E + 2 - a = (E - a) + 2 := Nat.sub_add_comm ha
  have h4 : E + 4 - a = (E - a) + 4 := Nat.sub_add_comm ha
  refine ⟨?_, ?_⟩
  · rintro ⟨hd1, hd2⟩; rw [h2] at hd2
    linarith [Nat.le_of_dvd (by norm_num : 0 < 2) ((Nat.dvd_add_right hd1).mp hd2)]
  · rintro ⟨hd1, hd4⟩; rw [h4] at hd4
    have hq2 : q ∣ 2 := (hq.dvd_mul.mp ((Nat.dvd_add_right hd1).mp hd4)).elim id id
    linarith [Nat.le_of_dvd (by norm_num : 0 < 2) hq2]

/-- Jesse's `+4, -2, +4` micro-wave enumeration of all even naturals (`3k ↦ 6k`, `3k+1 ↦ 6k+4`, `3k+2 ↦ 6k+2`). -/
def gcircuitMicro (n : ℕ) : ℕ :=
  let k := n / 3; let r := n % 3
  if r = 0 then 6 * k else if r = 1 then 6 * k + 4 else 6 * k + 2

/-- Constructive inverse of `gcircuitMicro` on `{E : ℕ | E % 2 = 0}`. -/
def gcircuitMicroInv (E : ℕ) : ℕ :=
  let k := E / 6; let r := E % 6
  if r = 0 then 3 * k else if r = 4 then 3 * k + 1 else 3 * k + 2

private lemma nat_mod3_cases (n : ℕ) : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by
  have hlt : n % 3 < 3 := Nat.mod_lt n (by norm_num)
  rcases eq_or_lt_of_le (Nat.zero_le (n % 3)) with h0 | h1; · exact Or.inl h0.symm
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt h1) with h1' | h2; · exact Or.inr (Or.inl h1'.symm)
  exact Or.inr (Or.inr (le_antisymm (Nat.lt_succ_iff.mp hlt) (Nat.succ_le_of_lt h2)))

private lemma nat_even_mod6_cases {E : ℕ} (hE : E % 2 = 0) : E % 6 = 0 ∨ E % 6 = 2 ∨ E % 6 = 4 := by
  have hlt : E % 6 < 6 := Nat.mod_lt E (by norm_num)
  have hm2 : (E % 6) % 2 = 0 := by
    have heq : E = E % 6 + (3 * (E / 6)) * 2 := by linarith [Nat.div_add_mod E 6]
    calc (E % 6) % 2 = (E % 6 + (3 * (E / 6)) * 2) % 2 := (Nat.add_mul_mod_self_right _ _ _).symm
      _ = E % 2 := by rw [← heq]
      _ = 0 := hE
  rcases eq_or_lt_of_le (Nat.zero_le (E % 6)) with h | h; · exact Or.inl h.symm
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with h | h; · rw [← h] at hm2; norm_num at hm2
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with h | h; · exact Or.inr (Or.inl h.symm)
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with h | h; · rw [← h] at hm2; norm_num at hm2
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with h | h; · exact Or.inr (Or.inr h.symm)
  rw [le_antisymm (Nat.lt_succ_iff.mp hlt) (Nat.succ_le_of_lt h)] at hm2; norm_num at hm2

private lemma gcircuitMicro_three_mul (k : ℕ) :
    gcircuitMicro (3 * k) = 6 * k ∧ gcircuitMicro (3 * k + 1) = 6 * k + 4 ∧ gcircuitMicro (3 * k + 2) = 6 * k + 2 := by
  have h1d : (3 * k + 1) / 3 = k := by rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_right _ _ (by norm_num : 0 < 3)]; norm_num
  have h1m : (3 * k + 1) % 3 = 1 := by rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_right]
  have h2d : (3 * k + 2) / 3 = k := by rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_right _ _ (by norm_num : 0 < 3)]; norm_num
  have h2m : (3 * k + 2) % 3 = 2 := by rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_right]
  exact ⟨by unfold gcircuitMicro; simp [Nat.mul_div_right k (by norm_num : 0 < 3), Nat.mul_mod_right],
    by unfold gcircuitMicro; simp [h1d, h1m], by unfold gcircuitMicro; simp [h2d, h2m]⟩

/-- **Theorem 2 (`+4, -2, +4` Micro-Wave Bijection, Mod-12 Cycle & Zero Odd-Prime Lock-In):** -/
theorem gcircuit_micro_4_m2_4_bijection_and_mod12_cycle :
    (∀ n : ℕ, gcircuitMicro n % 2 = 0) ∧
    (∀ n : ℕ, gcircuitMicroInv (gcircuitMicro n) = n) ∧
    (∀ E : ℕ, E % 2 = 0 → gcircuitMicro (gcircuitMicroInv E) = E) ∧
    (∀ k : ℕ, gcircuitMicro (3 * k) = 6 * k ∧
      gcircuitMicro (3 * k + 1) = 6 * k + 4 ∧ gcircuitMicro (3 * k + 2) = 6 * k + 2) ∧
    (∀ n : ℕ, gcircuitMicro (n + 3) = gcircuitMicro n + 6 ∧
      gcircuitMicro (n + 6) = gcircuitMicro n + 12 ∧ gcircuitMicro (n + 6) % 12 = gcircuitMicro n % 12) ∧
    (gcircuitMicro 0 % 12 = 0 ∧ gcircuitMicro 1 % 12 = 4 ∧ gcircuitMicro 2 % 12 = 2 ∧
     gcircuitMicro 3 % 12 = 6 ∧ gcircuitMicro 4 % 12 = 10 ∧ gcircuitMicro 5 % 12 = 8 ∧ gcircuitMicro 6 % 12 = 0) ∧
    (∀ n : ℕ, gcircuitMicro (n + 1) = gcircuitMicro n + 4 ∨ gcircuitMicro n = gcircuitMicro (n + 1) + 2) ∧
    (∀ n q a : ℕ, Nat.Prime q → 3 ≤ q → a ≤ gcircuitMicro n → a ≤ gcircuitMicro (n + 1) →
      ¬ (q ∣ (gcircuitMicro n - a) ∧ q ∣ (gcircuitMicro (n + 1) - a))) := by
  have heven : ∀ n : ℕ, gcircuitMicro n % 2 = 0 := fun n => by
    have hdm := Nat.div_add_mod n 3
    rcases nat_mod3_cases n with h0 | h1 | h2
    · rw [← hdm, h0, add_zero, (gcircuitMicro_three_mul (n / 3)).1, show 6 * (n / 3) = 2 * (3 * (n / 3)) by ring, Nat.mul_mod_right]
    · rw [← hdm, h1, (gcircuitMicro_three_mul (n / 3)).2.1, show 6 * (n / 3) + 4 = 2 * (3 * (n / 3) + 2) by ring, Nat.mul_mod_right]
    · rw [← hdm, h2, (gcircuitMicro_three_mul (n / 3)).2.2, show 6 * (n / 3) + 2 = 2 * (3 * (n / 3) + 1) by ring, Nat.mul_mod_right]
  have hleft : ∀ n : ℕ, gcircuitMicroInv (gcircuitMicro n) = n := fun n => by
    have hdm := Nat.div_add_mod n 3; set k := n / 3
    rcases nat_mod3_cases n with h0 | h1 | h2
    · rw [show n = 3 * k by linarith, (gcircuitMicro_three_mul k).1]; unfold gcircuitMicroInv
      simp [Nat.mul_div_right k (by norm_num : 0 < 6), Nat.mul_mod_right]
    · rw [show n = 3 * k + 1 by linarith, (gcircuitMicro_three_mul k).2.1]; unfold gcircuitMicroInv
      have hd : (6 * k + 4) / 6 = k := by rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_right _ _ (by norm_num : 0 < 6)]; norm_num
      have hm : (6 * k + 4) % 6 = 4 := by rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_right]
      simp [hd, hm]
    · rw [show n = 3 * k + 2 by linarith, (gcircuitMicro_three_mul k).2.2]; unfold gcircuitMicroInv
      have hd : (6 * k + 2) / 6 = k := by rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_right _ _ (by norm_num : 0 < 6)]; norm_num
      have hm : (6 * k + 2) % 6 = 2 := by rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_right]
      simp [hd, hm]
  have hright : ∀ E : ℕ, E % 2 = 0 → gcircuitMicro (gcircuitMicroInv E) = E := fun E hE => by
    have hdm := Nat.div_add_mod E 6; set k := E / 6
    rcases nat_even_mod6_cases hE with h0 | h2 | h4
    · rw [show gcircuitMicroInv E = 3 * k by unfold gcircuitMicroInv; simp [k, h0], (gcircuitMicro_three_mul k).1]; linarith
    · rw [show gcircuitMicroInv E = 3 * k + 2 by unfold gcircuitMicroInv; simp [k, h2], (gcircuitMicro_three_mul k).2.2]; linarith
    · rw [show gcircuitMicroInv E = 3 * k + 1 by unfold gcircuitMicroInv; simp [k, h4], (gcircuitMicro_three_mul k).2.1]; linarith
  have hshift3 : ∀ n : ℕ, gcircuitMicro (n + 3) = gcircuitMicro n + 6 := fun n => by
    have hdm := Nat.div_add_mod n 3; set k := n / 3
    rcases nat_mod3_cases n with h0 | h1 | h2
    · rw [show n = 3 * k by linarith, show 3 * k + 3 = 3 * (k + 1) by ring, (gcircuitMicro_three_mul (k + 1)).1, (gcircuitMicro_three_mul k).1]; ring
    · rw [show n = 3 * k + 1 by linarith, show 3 * k + 1 + 3 = 3 * (k + 1) + 1 by ring, (gcircuitMicro_three_mul (k + 1)).2.1, (gcircuitMicro_three_mul k).2.1]; ring
    · rw [show n = 3 * k + 2 by linarith, show 3 * k + 2 + 3 = 3 * (k + 1) + 2 by ring, (gcircuitMicro_three_mul (k + 1)).2.2, (gcircuitMicro_three_mul k).2.2]; ring
  have hstep : ∀ n : ℕ, gcircuitMicro (n + 1) = gcircuitMicro n + 4 ∨ gcircuitMicro n = gcircuitMicro (n + 1) + 2 := fun n => by
    have hdm := Nat.div_add_mod n 3; set k := n / 3
    rcases nat_mod3_cases n with h0 | h1 | h2
    · rw [show n = 3 * k by linarith, (gcircuitMicro_three_mul k).1, (gcircuitMicro_three_mul k).2.1]; exact Or.inl rfl
    · rw [show n = 3 * k + 1 by linarith, (gcircuitMicro_three_mul k).2.1, show 3 * k + 1 + 1 = 3 * k + 2 by ring, (gcircuitMicro_three_mul k).2.2]; exact Or.inr (by ring)
    · rw [show n = 3 * k + 2 by linarith, (gcircuitMicro_three_mul k).2.2, show 3 * k + 2 + 1 = 3 * (k + 1) by ring, (gcircuitMicro_three_mul (k + 1)).1]; exact Or.inl (by ring)
  refine ⟨heven, hleft, hright, gcircuitMicro_three_mul, fun n => ?_, ?_, hstep, fun n q a hq hq3 ha1 ha2 => ?_⟩
  · have h6 : gcircuitMicro (n + 6) = gcircuitMicro n + 12 := by
      rw [show n + 6 = (n + 3) + 3 by ring, hshift3, hshift3]
    exact ⟨hshift3 n, h6, by rw [h6, Nat.add_mod_right]⟩
  · exact ⟨by norm_num [gcircuitMicro], by norm_num [gcircuitMicro], by norm_num [gcircuitMicro],
      by norm_num [gcircuitMicro], by norm_num [gcircuitMicro], by norm_num [gcircuitMicro], by norm_num [gcircuitMicro]⟩
  · rcases hstep n with h4 | h2
    · rw [h4]; exact (gcircuit_two_step_and_four_step_odd_owner_zero_lockin hq hq3 ha1).2
    · rw [h2]; rintro ⟨hd1, hd2⟩; exact (gcircuit_two_step_and_four_step_odd_owner_zero_lockin hq hq3 ha2).1 ⟨hd2, hd1⟩

def coreWindow (E : ℕ) : Finset ℕ := (Finset.Icc 2 E).filter (fun a => E ≤ 8 * a ∧ 8 * a ≤ 3 * E)
def coreExitWitness (E : ℕ) : Finset ℕ := (omcWitnessPA E (coreWindow E)).filter (fun a => a ∉ coreWindow (E + 2))
def coreEntrantWitness (E : ℕ) : Finset ℕ := (omcWitnessPA (E + 2) (coreWindow (E + 2))).filter (fun a => a ∉ coreWindow E)

/-- **Theorem 3 (Repeating Middle Core Left-Exit Diode):** -/
theorem gcircuit_repeating_middle_core_left_exit_diode {E : ℕ} (hEven : E % 2 = 0) :
    (∀ p : ℕ, p ∈ coreWindow E → p ∉ coreWindow (E + 2) → E = 8 * p ∧ E - p = 7 * p ∧ ¬ Nat.Prime (E - p)) ∧
    coreExitWitness E = ∅ ∧ (coreExitWitness E).card = 0 ∧ 0 ≤ (coreEntrantWitness E).card := by
  have hexit : ∀ p : ℕ, p ∈ coreWindow E → p ∉ coreWindow (E + 2) →
      E = 8 * p ∧ E - p = 7 * p ∧ ¬ Nat.Prime (E - p) := fun p hp_in hp_out => by
    obtain ⟨hp_icc, hlo, hhi⟩ := Finset.mem_filter.mp hp_in
    obtain ⟨hp2, hpE⟩ := Finset.mem_Icc.mp hp_icc
    have hlt : 8 * p < E + 2 := Nat.lt_of_not_ge fun hge =>
      hp_out (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp2, by linarith⟩, hge, by linarith⟩)
    have h8_even : (8 * p) % 2 = 0 := by rw [show 8 * p = 2 * (4 * p) by ring, Nat.mul_mod_right]
    have hEq : E = 8 * p := by
      rcases eq_or_lt_of_le hlo with h | hgt
      · exact h
      · exfalso; rw [show 8 * p = E + 1 by linarith, Nat.add_mod, hEven] at h8_even; norm_num at h8_even
    have hsub : E - p = 7 * p := by rw [hEq]; exact Nat.sub_eq_of_eq_add (by ring)
    refine ⟨hEq, hsub, fun hpr => ?_⟩
    rw [hsub] at hpr
    rcases hpr.eq_one_or_self_of_dvd 7 (dvd_mul_right 7 p) with h71 | h77p <;> nlinarith
  have hemp : coreExitWitness E = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hp => by
    obtain ⟨hp_wit, hp_out⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp_core, _, hpr_hi⟩ := Finset.mem_filter.mp hp_wit
    exact (hexit p hp_core hp_out).2.2 hpr_hi
  exact ⟨hexit, hemp, by rw [hemp, Finset.card_empty], Nat.zero_le _⟩

-- Section 2: Exact `E ↦ E + 2` Conservation, One-Arm Ratchet & Inverse Flicker

def stepBlk (E : ℕ) (W₁ W₂ : Finset ℕ) : Finset ℕ := (omcWitnessPA E (W₁ ∩ W₂)).filter (fun a => ¬ Nat.Prime (E + 2 - a))
def stepExtW (E : ℕ) (W₁ W₂ : Finset ℕ) : Finset ℕ := (omcWitnessPA E W₁).filter (fun a => a ∉ W₂)
def stepRel (E : ℕ) (W₁ W₂ : Finset ℕ) : Finset ℕ := (omcWitnessPA (E + 2) (W₁ ∩ W₂)).filter (fun a => ¬ Nat.Prime (E - a))
def stepEntW (E : ℕ) (W₁ W₂ : Finset ℕ) : Finset ℕ := (omcWitnessPA (E + 2) W₂).filter (fun a => a ∉ W₁)

/-- One-Arm Ratchet upper-arm shift pinning `rNew (k + j) = rOld j`. -/
def ratchetUpperShift {α : Type*} (k : ℕ) (rOld rPad : ℕ → α) (i : ℕ) : α :=
  if i < k then rPad i else rOld (i - k)

/-- Inverse Flicker (`1 - b_pulse_z x q`), reusing `ZeroOracleShadowWeaveAndKorialCalculusBridge.b_pulse_z`. -/
def invFlickerZ (x q : ℕ) : ℤ := 1 - b_pulse_z x q

private lemma card_filter_split {α : Type*} [DecidableEq α] (s : Finset α)
    (p : α → Prop) [DecidablePred p] : (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  have hdisj : Disjoint (s.filter p) (s.filter (fun x => ¬ p x)) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hunion : s.filter p ∪ s.filter (fun x => ¬ p x) = s := by
    ext a; simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h => h.elim And.left And.left, fun ha => if hp : p a then Or.inl ⟨ha, hp⟩ else Or.inr ⟨ha, hp⟩⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

private lemma prod_invFlickerZ_eq_one_iff_prime {W x : ℕ} (hx : x ∈ Finset.Ico 2 (W * W)) :
    (∏ q ∈ (Finset.Ico 2 W).filter (· < x), invFlickerZ x q) = 1 ↔ Nat.Prime x := by
  have hx1 : 1 ≤ x := by linarith [(Finset.mem_Ico.mp hx).1]
  rw [← mem_wave0ZeroOraclePulsePrimes_iff_prime hx]; unfold wave0ZeroOraclePulsePrimes
  simp only [Finset.mem_filter, hx, true_and, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem, Finset.mem_Ico]
  refine ⟨fun hprod q ⟨hq_ico, hqx, hne0⟩ => ?_, fun hno => Finset.prod_eq_one fun q hq => ?_⟩
  · have hq1 : 1 ≤ q := by linarith [hq_ico.1]
    have hd : q ∣ x := by by_contra hnd; exact hne0 ((b_pulse_z_eq_zero_iff_not_dvd hx1 hq1).mpr hnd)
    have h0 : (∏ r ∈ (Finset.Ico 2 W).filter (· < x), invFlickerZ x r) = 0 :=
      Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr hq_ico, hqx⟩)
        (by unfold invFlickerZ; rw [(b_pulse_z_eq_one_iff_dvd hx1 hq1).mpr hd]; ring)
    rw [h0] at hprod; norm_num at hprod
  · obtain ⟨hq_ico, hqx⟩ := Finset.mem_filter.mp hq
    have hz : b_pulse_z x q = 0 := by by_contra hne; exact hno q ⟨Finset.mem_Ico.mp hq_ico, hqx, hne⟩
    unfold invFlickerZ; rw [hz]; ring

/-- **Theorem 4 (Exact `E ↦ E + 2` Conservation, One-Arm Ratchet Pinning & Inverse Flicker `PA-PA`):** -/
theorem gcircuit_plus2_exact_step_conservation :
    (∀ (E : ℕ) (W₁ W₂ : Finset ℕ),
      (omcWitnessPA (E + 2) W₂).card + (stepBlk E W₁ W₂).card + (stepExtW E W₁ W₂).card =
        (omcWitnessPA E W₁).card + (stepRel E W₁ W₂).card + (stepEntW E W₁ W₂).card) ∧
    (∀ {α : Type*} (k : ℕ) (rOld rPad : ℕ → α) (j : ℕ), ratchetUpperShift k rOld rPad (k + j) = rOld j) ∧
    (∀ x q : ℕ, invFlickerZ x q + b_pulse_z x q = 1) ∧
    (∀ {x q : ℕ}, 1 ≤ x → 1 ≤ q → (invFlickerZ x q = 1 ↔ ¬ q ∣ x) ∧ (invFlickerZ x q = 0 ↔ q ∣ x)) ∧
    (∀ {W E a : ℕ}, a ∈ Finset.Ico 2 (W * W) → E - a ∈ Finset.Ico 2 (W * W) →
      ((∏ q ∈ (Finset.Ico 2 W).filter (· < a), invFlickerZ a q) *
       (∏ q ∈ (Finset.Ico 2 W).filter (· < E - a), invFlickerZ (E - a) q) = 1 ↔
        Nat.Prime a ∧ Nat.Prime (E - a))) := by
  refine ⟨fun E W₁ W₂ => ?_, fun k rOld rPad j => ?_, fun x q => by unfold invFlickerZ; ring,
    fun hx hq => ?_, fun {W E a} ha hea => ?_⟩
  · set P := (omcWitnessPA E (W₁ ∩ W₂)).filter (fun a => Nat.Prime (E + 2 - a))
    have hP_eq : P = (omcWitnessPA (E + 2) (W₁ ∩ W₂)).filter (fun a => Nat.Prime (E - a)) := by
      ext a; simp only [P, omcWitnessPA, Finset.mem_filter]; tauto
    have h1a := card_filter_split (omcWitnessPA E W₁) (fun a => a ∈ W₂)
    have h1b := card_filter_split (omcWitnessPA E (W₁ ∩ W₂)) (fun a => Nat.Prime (E + 2 - a))
    have h2a := card_filter_split (omcWitnessPA (E + 2) W₂) (fun a => a ∈ W₁)
    have h2b := card_filter_split (omcWitnessPA (E + 2) (W₁ ∩ W₂)) (fun a => Nat.Prime (E - a))
    rw [show (omcWitnessPA E W₁).filter (fun a => a ∈ W₂) = omcWitnessPA E (W₁ ∩ W₂) by
      ext a; simp only [omcWitnessPA, Finset.mem_filter, Finset.mem_inter]; tauto] at h1a
    rw [show (omcWitnessPA (E + 2) W₂).filter (fun a => a ∈ W₁) = omcWitnessPA (E + 2) (W₁ ∩ W₂) by
      ext a; simp only [omcWitnessPA, Finset.mem_filter, Finset.mem_inter]; tauto] at h2a
    rw [← hP_eq] at h2b
    change P.card + (stepBlk E W₁ W₂).card = (omcWitnessPA E (W₁ ∩ W₂)).card at h1b
    change P.card + (stepRel E W₁ W₂).card = (omcWitnessPA (E + 2) (W₁ ∩ W₂)).card at h2b
    change (omcWitnessPA E (W₁ ∩ W₂)).card + (stepExtW E W₁ W₂).card = (omcWitnessPA E W₁).card at h1a
    change (omcWitnessPA (E + 2) (W₁ ∩ W₂)).card + (stepEntW E W₁ W₂).card = (omcWitnessPA (E + 2) W₂).card at h2a
    linarith
  · unfold ratchetUpperShift; simp [Nat.not_lt_of_ge (Nat.le_add_right k j)]
  · refine ⟨by unfold invFlickerZ; rw [← b_pulse_z_eq_zero_iff_not_dvd hx hq]; exact ⟨fun h => by linarith, fun h => by rw [h]; ring⟩,
      by unfold invFlickerZ; rw [← b_pulse_z_eq_one_iff_dvd hx hq]; exact ⟨fun h => by linarith, fun h => by rw [h]; ring⟩⟩
  · have h01 : ∀ {y : ℕ}, y ∈ Finset.Ico 2 (W * W) →
        (∏ q ∈ (Finset.Ico 2 W).filter (· < y), invFlickerZ y q) = 0 ∨
        (∏ q ∈ (Finset.Ico 2 W).filter (· < y), invFlickerZ y q) = 1 := fun {y} hy => by
      by_cases hpr : Nat.Prime y
      · exact Or.inr ((prod_invFlickerZ_eq_one_iff_prime hy).mpr hpr)
      · left; have hy1 : 1 ≤ y := by linarith [(Finset.mem_Ico.mp hy).1]
        by_contra hne0
        apply (fun h1 => hpr ((prod_invFlickerZ_eq_one_iff_prime hy).mp h1))
        refine Finset.prod_eq_one fun q hq => ?_
        have hq1 : 1 ≤ q := by linarith [(Finset.mem_Ico.mp (Finset.mem_filter.mp hq).1).1]
        by_cases hd : q ∣ y
        · exact False.elim (hne0 (Finset.prod_eq_zero hq
            (by unfold invFlickerZ; rw [(b_pulse_z_eq_one_iff_dvd hy1 hq1).mpr hd]; ring)))
        · unfold invFlickerZ; rw [(b_pulse_z_eq_zero_iff_not_dvd hy1 hq1).mpr hd]; ring
    rw [← prod_invFlickerZ_eq_one_iff_prime ha, ← prod_invFlickerZ_eq_one_iff_prime hea]
    rcases h01 ha with h1 | h1 <;> rcases h01 hea with h2 | h2 <;> (rw [h1, h2]; norm_num)

-- Section 3: Unified `#150` `anchorLog`, Flexp/Pexp, K-orial Absorption & `#005`/`#014`

/-- Unified `#150` `AnchorSeq` Galois inverse: `0` for `N = 0`, else largest `m ≤ N + 1` with `A.prod m ≤ N`. -/
def anchorLog (A : AnchorSeq) (N : ℕ) : ℕ :=
  if N = 0 then 0
  else
    let S := (Finset.range (N + 2)).filter (fun m => A.prod m ≤ N)
    if h : S.Nonempty then S.max' h else 0

def flexp (n : ℕ) : ℕ := factorialAnchor.prod n
def flog (N : ℕ) : ℕ := anchorLog factorialAnchor N
def pexp (m : ℕ) : ℕ := stagePrimorial m
def pexpStep (m : ℕ) : ℕ := stageMaxPrime m
def plog (N : ℕ) : ℕ := anchorLog primorialAnchor N
def anchorProcessionChart (A : AnchorSeq) (N : ℕ) : ℕ × ℕ × ℕ := (N, anchorLog A N, N - A.prod (anchorLog A N))
def anchorScaleMantissaQ (A : AnchorSeq) (N : ℕ) : ℚ := ((N - A.prod (anchorLog A N) : ℕ) : ℚ) / (A.prod (anchorLog A N) : ℚ)

private lemma anchorSeq_prod_mono (A : AnchorSeq) : ∀ {m n : ℕ}, m ≤ n → A.prod m ≤ A.prod n := by
  intro m n hle; induction hle with
  | refl => exact le_rfl
  | @step k _ ih => calc A.prod m ≤ A.prod k := ih
      _ = A.prod k * 1 := (Nat.mul_one _).symm
      _ ≤ A.prod k * A.factor (k + 1) := Nat.mul_le_mul_left _ (A.hpos (k + 1))

private lemma anchorLog_eq_of_bracket (A : AnchorSeq) {N m : ℕ} (hN : 1 ≤ N)
    (htop : N < A.prod (N + 1)) (hlo : A.prod m ≤ N) (hhi : N < A.prod (m + 1)) : anchorLog A N = m := by
  unfold anchorLog; simp only [show N ≠ 0 by linarith, ↓reduceIte]
  set S := (Finset.range (N + 2)).filter (fun k => A.prod k ≤ N)
  have hm_lt : m < N + 2 := by by_contra hge; linarith [anchorSeq_prod_mono A (by linarith : N + 1 ≤ m)]
  have hm_mem : m ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm_lt, hlo⟩
  have hne : S.Nonempty := ⟨m, hm_mem⟩; simp only [hne, ↓reduceDIte]
  refine le_antisymm (Finset.max'_le S hne m fun k hk => ?_) (Finset.le_max' S m hm_mem)
  by_contra hgt; linarith [(Finset.mem_filter.mp hk).2, anchorSeq_prod_mono A (Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt))]

private lemma anchorLog_spec_of_top (A : AnchorSeq) {N : ℕ} (hN : 1 ≤ N) (htop : N < A.prod (N + 1)) :
    A.prod (anchorLog A N) ≤ N ∧ N < A.prod (anchorLog A N + 1) := by
  unfold anchorLog; simp only [show N ≠ 0 by linarith, ↓reduceIte]
  set S := (Finset.range (N + 2)).filter (fun k => A.prod k ≤ N)
  have hne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by linarith), by simpa [AnchorSeq.prod] using hN⟩⟩
  simp only [hne, ↓reduceDIte]; set m := S.max' hne
  have hm_le : A.prod m ≤ N := (Finset.mem_filter.mp (Finset.max'_mem S hne)).2
  have hm_lt : m < N + 1 := by by_contra hge; linarith [anchorSeq_prod_mono A (Nat.le_of_not_lt hge)]
  refine ⟨hm_le, ?_⟩
  by_contra hle
  linarith [Finset.le_max' S (m + 1) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by linarith), Nat.le_of_not_gt hle⟩)]

private lemma nat_lt_two_pow : ∀ n : ℕ, n < 2 ^ n
  | 0 => by norm_num
  | n + 1 => by rw [pow_succ]; linarith [nat_lt_two_pow n, Nat.one_le_pow n 2 (by norm_num)]

private lemma two_pow_le_primorialAnchor_prod : ∀ m : ℕ, 2 ^ m ≤ primorialAnchor.prod m
  | 0 => by simp [AnchorSeq.prod]
  | m + 1 => by
    change 2 ^ (m + 1) ≤ primorialAnchor.prod m * (nativePrimeAt m) ^ 1
    rw [pow_succ, pow_one]; exact Nat.mul_le_mul (two_pow_le_primorialAnchor_prod m) (nativePrimeAt_prime m).two_le

private lemma nat_lt_factorial_succ (N : ℕ) : N < factorialAnchor.prod (N + 1) := by
  rw [factorialAnchor_prod, Nat.factorial_succ]; nlinarith [Nat.factorial_pos N]

private lemma flexp_eq_factorial (n : ℕ) : flexp n = Nat.factorial n := factorialAnchor_prod n

private lemma flexp_korial_step_down {N₁ N₃ : ℕ} (hle : N₁ ≤ N₃) :
    flexp N₃ = flexp N₁ * korial (N₁ + 1) (N₃ - N₁) := by
  obtain ⟨d, rfl⟩ : ∃ d, N₃ = N₁ + d := ⟨N₃ - N₁, (Nat.add_sub_of_le hle).symm⟩
  clear hle; rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => simp [korial]
  | succ d ih =>
    rw [flexp_eq_factorial, show N₁ + (d + 1) = (N₁ + d) + 1 by ring, Nat.factorial_succ, ← flexp_eq_factorial, ih]
    unfold korial; rw [Finset.prod_range_succ]; ring

private lemma korial_adjacent_telescope (a L₁ L₂ : ℕ) : korial a L₁ * korial (a + L₁) L₂ = korial a (L₁ + L₂) := by
  induction L₂ with
  | zero => simp [korial]
  | succ L₂ ih =>
    unfold korial at ih ⊢
    rw [Finset.prod_range_succ, ← mul_assoc, ih, show L₁ + (L₂ + 1) = (L₁ + L₂) + 1 by ring,
      Finset.prod_range_succ, show a + L₁ + L₂ = a + (L₁ + L₂) by ring]

/-- **Theorem 5 (`Flexp`/`Pexp`/K-orial Absorption & `#005`/`#014` `ScaleInvariantProcession` Unification):** -/
theorem flexp_korial_absorption_and_scaleInvariantProcession :
    (∀ N : ℕ, anchorProcessionChart (radixAnchor 2 (by norm_num)) N = scaleInvariantProcessionChart N ∧
      anchorProcessionChart (radixAnchor 2 (by norm_num)) N = (numericSignature5UPOf N).scaleState) ∧
    (∀ N : ℕ, 1 ≤ N →
      anchorLog (radixAnchor 2 (by norm_num)) (2 * N) = anchorLog (radixAnchor 2 (by norm_num)) N + 1 ∧
      anchorLog (radixAnchor 2 (by norm_num)) (4 * N) = anchorLog (radixAnchor 2 (by norm_num)) N + 2 ∧
      anchorScaleMantissaQ (radixAnchor 2 (by norm_num)) (2 * N) = anchorScaleMantissaQ (radixAnchor 2 (by norm_num)) N) ∧
    (∀ N₁ N₃ : ℕ, N₁ ≤ N₃ →
      flexp N₃ = flexp N₁ * korial (N₁ + 1) (N₃ - N₁) ∧
      korial (N₁ + 1) (N₃ - N₁) = flexp (N₃ - N₁) * Nat.choose N₃ (N₃ - N₁)) ∧
    (∀ a L₁ L₂ : ℕ, korial a L₁ * korial (a + L₁) L₂ = korial a (L₁ + L₂)) ∧
    (∀ n : ℕ, flexp (n + 1) - flexp n = n * flexp n) := by
  set R2 := radixAnchor 2 (by norm_num)
  have hR2_top : ∀ N : ℕ, N < R2.prod (N + 1) := fun N => by
    rw [radixAnchor_prod]; exact lt_trans (Nat.lt_succ_self N) (nat_lt_two_pow (N + 1))
  have hY_eq : ∀ N : ℕ, anchorLog R2 N = scaleInvariantY N := fun N => by
    rcases eq_or_lt_of_le (Nat.zero_le N) with rfl | hpos
    · rfl
    · obtain ⟨hlo, hhi⟩ := ilog2Exec_spec (Nat.succ_le_of_lt hpos)
      exact anchorLog_eq_of_bracket R2 (Nat.succ_le_of_lt hpos) (hR2_top N)
        (by rw [radixAnchor_prod]; exact hlo) (by rw [radixAnchor_prod]; exact hhi)
  refine ⟨fun N => ?_, fun N hN1 => ?_, fun N₁ N₃ hle => ?_, korial_adjacent_telescope, fun n => ?_⟩
  · have hchart : anchorProcessionChart R2 N = scaleInvariantProcessionChart N := by
      unfold anchorProcessionChart scaleInvariantProcessionChart; rw [hY_eq N, radixAnchor_prod]
      rcases eq_or_lt_of_le (Nat.zero_le N) with rfl | hpos
      · simp [scaleInvariantZ]
      · simp [scaleInvariantZ, beq_false_of_ne (show N ≠ 0 by linarith)]
    exact ⟨hchart, hchart⟩
  · set k := anchorLog R2 N
    obtain ⟨hlo, hhi⟩ := anchorLog_spec_of_top R2 hN1 (hR2_top N); rw [radixAnchor_prod] at hlo hhi
    have hlog2 : anchorLog R2 (2 * N) = k + 1 := anchorLog_eq_of_bracket R2 (by linarith) (hR2_top (2 * N))
      (by rw [radixAnchor_prod, pow_succ]; linarith) (by rw [radixAnchor_prod, pow_succ]; linarith)
    have hlog4 : anchorLog R2 (4 * N) = k + 2 := anchorLog_eq_of_bracket R2 (by linarith) (hR2_top (4 * N))
      (by rw [radixAnchor_prod, pow_succ, pow_succ]; linarith) (by rw [radixAnchor_prod, pow_succ, pow_succ]; linarith)
    refine ⟨hlog2, hlog4, ?_⟩
    unfold anchorScaleMantissaQ; rw [hlog2, radixAnchor_prod, radixAnchor_prod]
    rw [show 2 * N - 2 ^ (k + 1) = 2 * (N - 2 ^ k) by rw [pow_succ, mul_comm (2 ^ k) 2, ← Nat.mul_sub_left_distrib],
      pow_succ, mul_comm (2 ^ k) 2]; push_cast
    exact mul_div_mul_left ((N - 2 ^ k : ℕ) : ℚ) ((2 : ℚ) ^ k) (by norm_num : (2 : ℚ) ≠ 0)
  · refine ⟨flexp_korial_step_down hle, ?_⟩
    have hch := korial_eq_factorial_mul_choose (a := N₁ + 1) (Nat.succ_pos N₁) (N₃ - N₁)
    rw [show N₁ + 1 + (N₃ - N₁) = N₃ + 1 by linarith [Nat.add_sub_of_le hle], Nat.add_sub_cancel] at hch
    rw [flexp_eq_factorial]; exact hch
  · rw [flexp_eq_factorial, flexp_eq_factorial, Nat.factorial_succ]; exact Nat.sub_eq_of_eq_add (by ring)

-- Section 4: Pure-`ℚ` Binocular 14-Species Flicker (`catalanWeightQ` vs. `flexp`/`pexp`)

def flexpFloorWeightQ (p : ℕ) : ℚ := (chi4Nat p : ℚ) / ((flexp (flog p) : ℚ) ^ 2)
def pexpFloorWeightQ (p : ℕ) : ℚ := (chi4Nat p : ℚ) / ((pexp (plog p) : ℚ) ^ 2)

/-- Multiplicative `#022`/`#023` `PrimeEX` extension of a prime weight `w : ℕ → ℚ` to all `n : ℕ`. -/
def primeExMultWeightQ (w : ℕ → ℚ) (n : ℕ) : ℚ :=
  let D := dehydrateNat n
  ∏ p ∈ D.support, (w p) ^ (D.linMap p + 2 * D.sqMap p + 3 * D.cbMap p)

/-- Pure-`ℚ` 14-species instantiation of `#027` `mkGlobalExactSpeciesFormulas` for prime weight `w`. -/
def mkBinocularSpeciesBundleQ (S : Finset ℕ) (w : ℕ → ℚ) : GlobalExactSpeciesFormulaBundle ℚ :=
  mkGlobalExactSpeciesFormulas S (fun p => w p) (fun p => (w p) ^ 2) (fun p => (w p) ^ 4 / (1 - (w p) ^ 2))
    (fun p => (w p) ^ 3) (fun p => (w p) ^ 5) (fun p => (w p) ^ 7 / (1 - (w p) ^ 2))

private lemma one_sub_sq_ne_zero_of_denom_ge2 {p D : ℕ} (hD : 2 ≤ D) :
    1 - (((chi4Nat p : ℚ) / ((D : ℚ) ^ 2)) ^ 2) ≠ 0 := by
  have hD_q : (2 : ℚ) ≤ (D : ℚ) := by exact_mod_cast hD
  have hD2 : (4 : ℚ) ≤ (D : ℚ) ^ 2 := by nlinarith
  have hD4 : (16 : ℚ) ≤ ((D : ℚ) ^ 2) ^ 2 := by nlinarith
  have hnum : ((chi4Nat p : ℚ) ^ 2) ≤ 1 := by unfold chi4Nat; split_ifs <;> norm_num
  have hlt : ((chi4Nat p : ℚ) / ((D : ℚ) ^ 2)) ^ 2 < 1 := by rw [div_pow, div_lt_one (by linarith)]; linarith
  linarith

private lemma binocular_decoupling_of_ne_one (S : Finset ℕ) (w : ℕ → ℚ) (hne : ∀ p ∈ S, 1 - (w p) ^ 2 ≠ 0) :
    let B := mkBinocularSpeciesBundleQ S w
    1 + B.D_PA + B.D_PB + B.D_SQA + B.D_SQB + B.D_SQSQ + B.D_CA + B.D_SQACA + B.D_SQBCA + B.D_CC
      + B.D_PSQ + B.D_PC + B.D_SQC + B.D_PSQC = B.H_PQC ∧ B.H_PQC = B.H_P * B.H_Q := by
  dsimp only [mkBinocularSpeciesBundleQ]
  obtain ⟨hpart, hdec⟩ := master_fourteen_species_partition_and_HP_HQ_decoupling S
    (fun p => w p) (fun p => (w p) ^ 2) (fun p => (w p) ^ 4 / (1 - (w p) ^ 2))
    (fun p => (w p) ^ 3) (fun p => (w p) ^ 5) (fun p => (w p) ^ 7 / (1 - (w p) ^ 2))
  refine ⟨hpart, hdec fun p hp => ?_⟩
  set z := w p; have h1 : 1 - z ^ 2 ≠ 0 := hne p hp
  have hL : z ^ 3 + z ^ 5 + z ^ 7 / (1 - z ^ 2) = z ^ 3 / (1 - z ^ 2) := by
    calc z ^ 3 + z ^ 5 + z ^ 7 / (1 - z ^ 2)
        = (z ^ 3 + z ^ 5) * (1 - z ^ 2) / (1 - z ^ 2) + z ^ 7 / (1 - z ^ 2) := by rw [mul_div_cancel_right₀ _ h1]
      _ = ((z ^ 3 + z ^ 5) * (1 - z ^ 2) + z ^ 7) / (1 - z ^ 2) := (add_div _ _ _).symm
      _ = z ^ 3 / (1 - z ^ 2) := by congr 1; ring
  have hR : z * (z ^ 2 + z ^ 4 / (1 - z ^ 2)) = z ^ 3 / (1 - z ^ 2) := by
    calc z * (z ^ 2 + z ^ 4 / (1 - z ^ 2))
        = z * (z ^ 2 * (1 - z ^ 2) / (1 - z ^ 2) + z ^ 4 / (1 - z ^ 2)) := by rw [mul_div_cancel_right₀ _ h1]
      _ = (z * (z ^ 2 * (1 - z ^ 2) + z ^ 4)) / (1 - z ^ 2) := by rw [← add_div, ← mul_div_assoc]
      _ = z ^ 3 / (1 - z ^ 2) := by congr 1; ring
  exact hL.trans hR.symm

private lemma primeExMultWeightQ_prime (w : ℕ → ℚ) {p : ℕ} (hp : Nat.Prime p) :
    primeExMultWeightQ w p = w p ∧ classifyLocalExponent (eDepthExec p p) = .PA_Single := by
  have hsupp : primeSupportFinset p = {p} := by
    ext q; unfold primeSupportFinset; rw [mem_primeDivisorSupport_iff hp.pos, Finset.mem_singleton]
    exact ⟨fun ⟨hqp, hd⟩ => (Nat.prime_dvd_prime_iff_eq hqp hp).mp hd, fun e => by rw [e]; exact ⟨hp, dvd_refl p⟩⟩
  obtain ⟨hd, hnot⟩ := eDepthExec_spec hp.pos hp.two_le
  have he1 : eDepthExec p p = 1 := le_antisymm
    (by by_contra hgt; nlinarith [Nat.le_of_dvd hp.pos ((Nat.pow_dvd_pow p (Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt))).trans hd), hp.two_le])
    (by by_contra h0; rw [Nat.eq_zero_of_not_pos h0, zero_add, pow_one] at hnot; exact hnot (dvd_refl p))
  refine ⟨?_, by rw [he1]; rfl⟩
  unfold primeExMultWeightQ; simp_rw [dehydrateNat_exponent_sum_eq_eDepthExec p]
  change (∏ q ∈ primeSupportFinset p, (w q) ^ eDepthExec p q) = w p
  rw [hsupp, Finset.prod_singleton, he1, pow_one]

/-- **Theorem 6 (Binocular 14-Species Flicker: Classical `catalanWeightQ` vs. `flexp`/`pexp` Floor Eyes in Pure `ℚ`):** -/
theorem binocular14Species_classical_vs_flexp_pexp :
    (∀ (S : Finset ℕ), (∀ p ∈ S, 2 ≤ p) →
      let B_L := mkBinocularSpeciesBundleQ S catalanWeightQ
      let B_F := mkBinocularSpeciesBundleQ S flexpFloorWeightQ
      let B_P := mkBinocularSpeciesBundleQ S pexpFloorWeightQ
      (1 + B_L.D_PA + B_L.D_PB + B_L.D_SQA + B_L.D_SQB + B_L.D_SQSQ + B_L.D_CA +
        B_L.D_SQACA + B_L.D_SQBCA + B_L.D_CC + B_L.D_PSQ + B_L.D_PC + B_L.D_SQC + B_L.D_PSQC = B_L.H_PQC ∧
       B_L.H_PQC = B_L.H_P * B_L.H_Q) ∧
      (1 + B_F.D_PA + B_F.D_PB + B_F.D_SQA + B_F.D_SQB + B_F.D_SQSQ + B_F.D_CA +
        B_F.D_SQACA + B_F.D_SQBCA + B_F.D_CC + B_F.D_PSQ + B_F.D_PC + B_F.D_SQC + B_F.D_PSQC = B_F.H_PQC ∧
       B_F.H_PQC = B_F.H_P * B_F.H_Q) ∧
      (1 + B_P.D_PA + B_P.D_PB + B_P.D_SQA + B_P.D_SQB + B_P.D_SQSQ + B_P.D_CA +
        B_P.D_SQACA + B_P.D_SQBCA + B_P.D_CC + B_P.D_PSQ + B_P.D_PC + B_P.D_SQC + B_P.D_PSQC = B_P.H_PQC ∧
       B_P.H_PQC = B_P.H_P * B_P.H_Q)) ∧
    (∀ (w : ℕ → ℚ) (p : ℕ), Nat.Prime p →
      primeExMultWeightQ w p = w p ∧ classifyLocalExponent (eDepthExec p p) = .PA_Single) ∧
    (∀ (N : ℕ) (S : Finset ℕ), 1 ≤ N → S ⊆ Finset.Ico (flexp N) (flexp (N + 1)) →
      (mkBinocularSpeciesBundleQ S flexpFloorWeightQ).D_PA = (∑ p ∈ S, (chi4Nat p : ℚ)) / ((flexp N : ℚ) ^ 2)) ∧
    (∀ (m : ℕ) (S : Finset ℕ), S ⊆ Finset.Ico (pexp m) (pexp (m + 1)) →
      (mkBinocularSpeciesBundleQ S pexpFloorWeightQ).D_PA = (∑ p ∈ S, (chi4Nat p : ℚ)) / ((pexp m : ℚ) ^ 2)) := by
  have hP_top : ∀ p : ℕ, p < primorialAnchor.prod (p + 1) := fun p =>
    lt_of_lt_of_le (lt_trans (Nat.lt_succ_self p) (nat_lt_two_pow (p + 1))) (two_pow_le_primorialAnchor_prod (p + 1))
  refine ⟨fun S hS => ?_, fun w p hp => primeExMultWeightQ_prime w hp, fun N S _ hsub => ?_, fun m S hsub => ?_⟩
  · refine ⟨binocular_decoupling_of_ne_one S catalanWeightQ fun p hp => one_sub_sq_ne_zero_of_denom_ge2 (hS p hp),
      binocular_decoupling_of_ne_one S flexpFloorWeightQ fun p hp => ?_,
      binocular_decoupling_of_ne_one S pexpFloorWeightQ fun p hp => ?_⟩
    · have hp2 := hS p hp; have hspec := anchorLog_spec_of_top factorialAnchor (by linarith) (nat_lt_factorial_succ p)
      have hge2 : 2 ≤ flexp (flog p) := by
        by_contra hlt
        have hlt2 : flog p < 2 := by
          by_contra hge; have := anchorSeq_prod_mono factorialAnchor (Nat.le_of_not_lt hge)
          have h2 : factorialAnchor.prod 2 = 2 := by rw [factorialAnchor_prod]; norm_num
          change ¬ 2 ≤ factorialAnchor.prod (flog p) at hlt; linarith
        have hle2 := anchorSeq_prod_mono factorialAnchor (Nat.succ_le_of_lt hlt2)
        have h2 : factorialAnchor.prod 2 = 2 := by rw [factorialAnchor_prod]; norm_num
        have hlt_s : p < factorialAnchor.prod (flog p + 1) := hspec.2; linarith
      exact one_sub_sq_ne_zero_of_denom_ge2 hge2
    · have hp2 := hS p hp; have hspec := anchorLog_spec_of_top primorialAnchor (by linarith) (hP_top p)
      have hge2 : 2 ≤ pexp (plog p) := by
        unfold pexp; rw [(sc_ef07_anchor_prod_eq_stage_and_lighthouses (plog p)).1.symm]
        by_contra hlt
        have h0 : plog p = 0 := by
          by_contra hne
          have := (two_pow_le_primorialAnchor_prod 1).trans (anchorSeq_prod_mono primorialAnchor (Nat.pos_of_ne_zero hne))
          norm_num at this; linarith
        have hlt_s : p < primorialAnchor.prod (plog p + 1) := hspec.2
        rw [h0, zero_add, (sc_ef07_anchor_prod_eq_stage_and_lighthouses 1).1] at hlt_s
        change p < 2 at hlt_s; linarith
      exact one_sub_sq_ne_zero_of_denom_ge2 hge2
  · change (∑ p ∈ S, flexpFloorWeightQ p) = (∑ p ∈ S, (chi4Nat p : ℚ)) / ((flexp N : ℚ) ^ 2)
    rw [div_eq_mul_inv, Finset.sum_mul]; refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp (hsub hp)
    have hp1 : 1 ≤ p := le_trans (by rw [flexp_eq_factorial]; exact Nat.factorial_pos N) hlo
    unfold flexpFloorWeightQ flog; rw [anchorLog_eq_of_bracket factorialAnchor hp1 (nat_lt_factorial_succ p) hlo hhi, div_eq_mul_inv]
  · change (∑ p ∈ S, pexpFloorWeightQ p) = (∑ p ∈ S, (chi4Nat p : ℚ)) / ((pexp m : ℚ) ^ 2)
    rw [div_eq_mul_inv, Finset.sum_mul]; refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp (hsub hp)
    have hlo' : primorialAnchor.prod m ≤ p := (sc_ef07_anchor_prod_eq_stage_and_lighthouses m).1 ▸ hlo
    have hhi' : p < primorialAnchor.prod (m + 1) := (sc_ef07_anchor_prod_eq_stage_and_lighthouses (m + 1)).1 ▸ hhi
    unfold pexpFloorWeightQ plog
    rw [anchorLog_eq_of_bracket primorialAnchor (le_trans (primorialAnchor.prod_pos m) hlo') (hP_top p) hlo' hhi', div_eq_mul_inv]

-- Section 5: Pure-`ℚ` Weierstrass Survival Inequality & `#013` Boundary Phase Telescoping

private lemma weierstrass_le_aux (Q : Finset ℕ) (hQ : ∀ q ∈ Q, 2 ≤ q) :
    1 - (∑ q ∈ Q, (1 : ℚ) / (q : ℚ)) ≤ ∏ q ∈ Q, (1 - (1 : ℚ) / (q : ℚ)) := by
  induction Q using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have ha2 := hQ a (Finset.mem_insert_self a S)
    have hS : ∀ q ∈ S, 2 ≤ q := fun q hq => hQ q (Finset.mem_insert_of_mem hq)
    have ha_pos : (0 : ℚ) < (1 : ℚ) / (a : ℚ) := one_div_pos.mpr (by exact_mod_cast (by linarith : 0 < a))
    have ha_lt1 : (1 : ℚ) / (a : ℚ) < 1 :=
      (div_lt_one (by exact_mod_cast (by linarith : 0 < a))).mpr (by exact_mod_cast (by linarith : 1 < a))
    have hS_nn : 0 ≤ ∑ q ∈ S, (1 : ℚ) / (q : ℚ) := Finset.sum_nonneg fun q hq =>
      le_of_lt (one_div_pos.mpr (by exact_mod_cast (by linarith [hS q hq] : 0 < q)))
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    nlinarith [mul_le_mul_of_nonneg_left (ih hS) (by linarith : 0 ≤ 1 - (1 : ℚ) / (a : ℚ))]

/-- **Theorem 7a (Pure-`ℚ` Weierstrass Product Survival Inequality, Weak & Strict `|Q| ≥ 2`):** -/
theorem rational_weierstrass_survival_ineq (Q : Finset ℕ) (hQ : ∀ q ∈ Q, 2 ≤ q) :
    1 - (∑ q ∈ Q, (1 : ℚ) / (q : ℚ)) ≤ ∏ q ∈ Q, (1 - (1 : ℚ) / (q : ℚ)) ∧
    (2 ≤ Q.card → 1 - (∑ q ∈ Q, (1 : ℚ) / (q : ℚ)) < ∏ q ∈ Q, (1 - (1 : ℚ) / (q : ℚ))) := by
  refine ⟨weierstrass_le_aux Q hQ, fun hcard => ?_⟩
  obtain ⟨a, haQ⟩ := Finset.card_pos.mp (by linarith : 0 < Q.card)
  set S := Q.erase a; have ha_not : a ∉ S := Finset.notMem_erase a Q
  have hQ_eq : Q = insert a S := (Finset.insert_erase haQ).symm
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by have hc := Finset.card_insert_of_notMem ha_not; rw [← hQ_eq] at hc; linarith)
  have hS : ∀ q ∈ S, 2 ≤ q := fun q hq => hQ q (Finset.erase_subset a Q hq)
  have ha2 := hQ a haQ
  have ha_pos : (0 : ℚ) < (1 : ℚ) / (a : ℚ) := one_div_pos.mpr (by exact_mod_cast (by linarith : 0 < a))
  have ha_lt1 : (1 : ℚ) / (a : ℚ) < 1 :=
    (div_lt_one (by exact_mod_cast (by linarith : 0 < a))).mpr (by exact_mod_cast (by linarith : 1 < a))
  obtain ⟨b, hbS⟩ := hS_ne
  have hb_pos : (0 : ℚ) < (1 : ℚ) / (b : ℚ) := one_div_pos.mpr (by exact_mod_cast (by linarith [hS b hbS] : 0 < b))
  have hrest_nn : 0 ≤ ∑ q ∈ S.erase b, (1 : ℚ) / (q : ℚ) := Finset.sum_nonneg fun q hq =>
    le_of_lt (one_div_pos.mpr (by exact_mod_cast (by linarith [hS q (Finset.erase_subset b S hq)] : 0 < q)))
  have hS_pos : 0 < ∑ q ∈ S, (1 : ℚ) / (q : ℚ) := by rw [← Finset.add_sum_erase _ _ hbS]; linarith
  rw [hQ_eq, Finset.sum_insert ha_not, Finset.prod_insert ha_not]
  nlinarith [mul_le_mul_of_nonneg_left (weierstrass_le_aux S hS) (by linarith : 0 ≤ 1 - (1 : ℚ) / (a : ℚ))]

/-- **Theorem 7b (`#013` Contiguous Quotient Interval Telescoping & Boundary Phase `φ_q = B % q`):** -/
theorem grid013_contiguous_boundary_phase_telescoping {M q A B C : ℕ}
    (hM : 1 ≤ M) (hq : 1 ≤ q) (hAB : A ≤ B) (hBC : B ≤ C) :
    (C / q - B / q) + (B / q - A / q) = C / q - A / q ∧
    ∃ (W_A W_B W_C : WaveShearQuotientWitness),
      W_A.A = M ∧ W_B.A = M ∧ W_C.A = M ∧ W_A.d = q ∧ W_B.d = q ∧ W_C.d = q ∧
      W_A.cardinal = A ∧ W_B.cardinal = B ∧ W_C.cardinal = C ∧
      W_B.rem = B % q ∧ W_B.rem < q ∧ (W_B.isZeroFiberHit ↔ q ∣ B) ∧
      (W_C.u_cof - W_B.u_cof) + (W_B.u_cof - W_A.u_cof) = W_C.u_cof - W_A.u_cof ∧
      ((C : ℤ) - (A : ℤ) =
        (q : ℤ) * (((W_C.u_cof : ℤ) - (W_B.u_cof : ℤ)) + ((W_B.u_cof : ℤ) - (W_A.u_cof : ℤ))) +
          ((W_C.rem : ℤ) - (W_A.rem : ℤ))) := by
  have hAq := Nat.div_le_div_right (c := q) hAB; have hBq := Nat.div_le_div_right (c := q) hBC
  have htel : (C / q - B / q) + (B / q - A / q) = C / q - A / q := by
    linarith [Nat.sub_add_cancel hAq, Nat.sub_add_cancel hBq, Nat.sub_add_cancel (le_trans hAq hBq)]
  obtain ⟨W_A, hMA, hqA, hcA, hqrA⟩ := mkWaveShearQuotientWitness M hM q hq A
  obtain ⟨W_B, hMB, hqB, hcB, hqrB⟩ := mkWaveShearQuotientWitness M hM q hq B
  obtain ⟨W_C, hMC, hqC, hcC, hqrC⟩ := mkWaveShearQuotientWitness M hM q hq C
  have huA : W_A.u_cof = A / q := congrArg Prod.fst hqrA; have hrA : W_A.rem = A % q := congrArg Prod.snd hqrA
  have huB : W_B.u_cof = B / q := congrArg Prod.fst hqrB; have hrB : W_B.rem = B % q := congrArg Prod.snd hqrB
  have huC : W_C.u_cof = C / q := congrArg Prod.fst hqrC; have hrC : W_C.rem = C % q := congrArg Prod.snd hqrC
  refine ⟨htel, W_A, W_B, W_C, hMA, hMB, hMC, hqA, hqB, hqC, hcA, hcB, hcC, hrB, hqB ▸ W_B.hrem_lt, ?_,
    by rw [huA, huB, huC]; exact htel, ?_⟩
  · have hz := zeroFiberHit_iff_dvd W_B; rwa [hqB, hcB] at hz
  · rw [huA, huB, huC, hrA, hrC]
    have hA_z : (A : ℤ) = (q : ℤ) * ((A / q : ℕ) : ℤ) + ((A % q : ℕ) : ℤ) := by exact_mod_cast (Nat.div_add_mod A q).symm
    have hC_z : (C : ℤ) = (q : ℤ) * ((C / q : ℕ) : ℤ) + ((C % q : ℕ) : ℤ) := by exact_mod_cast (Nat.div_add_mod C q).symm
    linarith
end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.GCircuitDiodeAndRationalWeierstrassBridge

module

public import Goldbach.Research.PairedContinuation.OperationalWaveSumCommRingAndWalkBridge
public import Goldbach.Research.PairedContinuation.LegendreFourthRootShadowFloorAndRegime3
public import Goldbach.Research.PairedContinuation.Batch24LegendreTriprimeCeilingAndZeroLossRigidity
public import FlickerWaveform.ExactFlicker
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.TwinPolignacCofactorAndCrossOrderingBridge

@[expose] public section

open scoped BigOperators
open ExactFlickerTheorem.PrimePulseGenerator.SquareOnsetWaveSumBridge (endpointSumFromTo)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.OperationalWaveSumCommRingAndWalkBridge
  (shared_prime_semiprime_pivot four_factor_corner_hop_nat four_factor_corner_hop_ring
   anchor_power_gaps_nat anchor_power_recursive_peeling_nat multilinear_corner_swap_ring multilinear_corner_swap_nat)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreFourthRootShadowFloorAndRegime3
  (isRoughZ fourthRootCarrier sqCutoffPrimeBand)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Batch24LegendreTriprimeCeilingAndZeroLossRigidity (mixedTriprimeCap)
open ExactFlickerTheorem.FlickerWaveform.ExactFlicker
  (pulseGridFlickerPoly quotientZoneFlickerPoly ExactFlickerCertificate
   pulseGridFlickerPoly_eq_quotientZoneFlickerPoly exactFlicker_master_conservation)
open ExactFlickerTheorem.ExactSpecies.ExactSpecies_canonicalDefinitions (ExactSpecies14 exactSpeciesOf classify5Tuple)
open ExactFlickerTheorem.ExactSpecies.RSC_canonicalDefinitions (indexedRSC5Of indexedRSC5_omega_and_bigOmega_conservation)
open ExactFlickerTheorem.FlickerWaveform.ExactSpeciesBridge (exactSpeciesOf_ne_unit_of_ge_two exactSpeciesOf_eq_PA_iff_prime)
open ExactFlickerTheorem.Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard (WaveShearQuotientWitness)

/-!
# Identity `#7` Twin/Polignac Cofactor Bridge, Identity `#8` Cross-Ordering, `#10/#12` & `#043` on `T_{z4}`
Pure discrete `ℕ`/`ℤ`/`ℚ` (`LAW-4` constructive, zero forbidden/ratchet tokens).
-/

-- SECTION 1: PARITY HELPERS & `S ≥ 4` SHARPNESS LOCK ON `fourthRootCarrier`
private theorem odd_of_not_two_dvd {n : ℕ} (h : ¬ (2 ∣ n)) : Odd n :=
  Nat.odd_iff.mpr ((Nat.mod_two_eq_zero_or_one n).elim (fun h0 => absurd (Nat.dvd_of_mod_eq_zero h0) h) id)

private theorem odd_mul_elim {a b : ℕ} (h : Odd (a * b)) : Odd a ∧ Odd b :=
  have hnot : ¬ (2 ∣ a * b) := fun hd => by
    have h0 := Nat.mod_eq_zero_of_dvd hd; rw [Nat.odd_iff.mp h] at h0; cases h0
  ⟨odd_of_not_two_dvd fun ha => hnot (dvd_mul_of_dvd_left ha b),
   odd_of_not_two_dvd fun hb => hnot (dvd_mul_of_dvd_right hb a)⟩

private theorem even_sub_of_odd {a b : ℕ} (ha : Odd a) (hb : Odd b) (hab : a ≤ b) : 2 ∣ b - a := by
  have ha1 := Nat.odd_iff.mp ha; have hb1 := Nat.odd_iff.mp hb
  refine Nat.dvd_of_mod_eq_zero ?_
  have hadd : (a % 2 + (b - a) % 2) % 2 = b % 2 := by rw [← Nat.add_mod, Nat.add_sub_cancel' hab]
  rcases Nat.mod_two_eq_zero_or_one (b - a) with h0 | h1
  · exact h0
  · rw [ha1, h1, hb1] at hadd; norm_num at hadd

private theorem two_le_sub_of_odd_lt {a b : ℕ} (ha : Odd a) (hb : Odd b) (hab : a < b) : 2 ≤ b - a := by
  obtain ⟨k, hk⟩ := even_sub_of_odd ha hb hab.le
  have hpos := Nat.sub_pos_of_lt hab
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hk; linarith
  linarith

private theorem fourthRootCarrier_bounds {S n : ℕ} (hn : n ∈ fourthRootCarrier S) :
    S * S < n ∧ n < (S + 1) * (S + 1) ∧ isRoughZ (Nat.sqrt S) n := by
  obtain ⟨hicc, hrough⟩ := Finset.mem_filter.mp hn
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hicc
  have hsub : (S + 1) * (S + 1) - 1 + 1 = (S + 1) * (S + 1) := Nat.sub_add_cancel (by nlinarith)
  exact ⟨by linarith, by linarith, hrough⟩

/-- **`S ≥ 4` Sharpness Lock:** every `n ∈ fourthRootCarrier S` (`4 ≤ S`) is odd. -/
theorem fourthRootCarrier_odd_of_four_le {S n : ℕ} (hS : 4 ≤ S) (hn : n ∈ fourthRootCarrier S) : Odd n :=
  odd_of_not_two_dvd ((Finset.mem_filter.mp hn).2 2 Nat.prime_two (Nat.le_sqrt.mpr (by linarith)))

/-- Every factor `p` and cofactor `c` of `p * c ∈ fourthRootCarrier S` (`4 ≤ S`) is odd and `z₄`-rough. -/
theorem fourthRootCarrier_cofactor_rough_and_odd {S p c : ℕ} (hS : 4 ≤ S)
    (hmem : p * c ∈ fourthRootCarrier S) : Odd p ∧ Odd c ∧ isRoughZ (Nat.sqrt S) c := by
  obtain ⟨hp, hc⟩ := odd_mul_elim (fourthRootCarrier_odd_of_four_le hS hmem)
  exact ⟨hp, hc, fun q hq hqz hqc => (Finset.mem_filter.mp hmem).2 q hq hqz (dvd_mul_of_dvd_right hqc p)⟩

/-- **Explicit `S = 3` Sharpness Witness:** `10 ∈ fourthRootCarrier 3` is even (`¬ Odd 10`). -/
theorem fourthRootCarrier_three_even_witness : 10 ∈ fourthRootCarrier 3 ∧ ¬ Odd 10 ∧ 2 ∣ 10 := by
  have hsqrt3 : Nat.sqrt 3 = 1 :=
    le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))
  have hmem : 10 ∈ fourthRootCarrier 3 := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by norm_num, by norm_num⟩,
    by rw [hsqrt3]; intro p hp hp1; linarith [hp.two_le]⟩
  exact ⟨hmem, fun hodd => by have h1 := Nat.odd_iff.mp hodd; norm_num at h1, ⟨5, by norm_num⟩⟩

-- SECTION 2: IDENTITY `#7` LEGENDRE ↔ TWIN-PRIME & POLIGNAC BRIDGE
/-- **Identity `#7` Operational Wave-Sum & Shared-Prime Pivot Bridge (`M1` `#131`):** -/
theorem identity7_cofactor_gap_wave_bridge (p_x c_a c_b : ℕ) :
    ((p_x * c_b : ℤ) - p_x * p_x) - ((p_x * c_a : ℤ) - p_x * p_x) = ((c_b : ℤ) - c_a) * p_x ∧
    (c_a ≤ p_x → p_x ≤ c_b →
      (p_x * p_x - c_a * p_x) + (c_b * p_x - p_x * p_x) = (c_b - c_a) * p_x ∧
      p_x * p_x - c_a * p_x = 2 * endpointSumFromTo c_a p_x - (c_a + p_x) - c_a * (p_x - c_a) ∧
      c_b * p_x - p_x * p_x = 2 * endpointSumFromTo p_x c_b - (p_x + c_b) - (c_b - p_x) * c_b) :=
  ⟨by ring, fun h1 h2 => let hpiv := shared_prime_semiprime_pivot h1 h2; ⟨hpiv.2.2.1, hpiv.2.2.2.1, hpiv.2.2.2.2⟩⟩

private theorem odd_cofactor_gap_and_card_core {S k p_x : ℕ} (hS : 1 ≤ S) (hk : 1 ≤ k)
    (hband : S ≤ k * p_x) {H : Finset ℕ}
    (hH_bounds : ∀ c ∈ H, S * S < p_x * c ∧ p_x * c < (S + 1) * (S + 1) ∧ Odd c) :
    (∀ c_a ∈ H, ∀ c_b ∈ H, c_a < c_b → c_b - c_a ≤ 2 * (k - 1)) ∧ H.card ≤ k := by
  have hgap : ∀ c_a ∈ H, ∀ c_b ∈ H, c_a < c_b → c_b - c_a ≤ 2 * (k - 1) := by
    intro c_a ha c_b hb hcab
    obtain ⟨ha_lo, _, ha_odd⟩ := hH_bounds c_a ha; obtain ⟨_, hb_hi, hb_odd⟩ := hH_bounds c_b hb
    have hmul : (c_b - c_a) * p_x < 2 * S := by
      have hsub_mul : (c_b - c_a) * p_x = p_x * c_b - p_x * c_a := by
        rw [Nat.mul_sub_right_distrib, mul_comm c_b p_x, mul_comm c_a p_x]
      have hle_px : p_x * c_a ≤ p_x * c_b := Nat.mul_le_mul_left p_x hcab.le
      rw [hsub_mul]; zify [hle_px] at ha_lo hb_hi ⊢; nlinarith
    have hlt_2k : c_b - c_a < 2 * k := (Nat.mul_lt_mul_right (by
      by_contra h0; have hp0 := Nat.eq_zero_of_not_pos h0; rw [hp0, mul_zero] at hband; linarith)).mp
      (lt_of_lt_of_le hmul (by nlinarith))
    obtain ⟨m, hm⟩ := even_sub_of_odd ha_odd hb_odd hcab.le
    have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm; have hm_lt : m < (k - 1) + 1 := by rw [hk_eq] at hlt_2k; linarith
    exact hm ▸ Nat.mul_le_mul_left 2 (Nat.lt_succ_iff.mp hm_lt)
  refine ⟨hgap, ?_⟩
  rcases Nat.eq_zero_or_pos H.card with h0 | hpos
  · rw [h0]; exact Nat.zero_le k
  · have hne := Finset.card_pos.mp hpos; set c₀ := H.min' hne
    have hsub : H ⊆ (Finset.range k).image (fun j => c₀ + 2 * j) := fun c hc => by
      have hc₀_le := Finset.min'_le H c hc
      have hdiff_le : c - c₀ ≤ 2 * (k - 1) :=
        (eq_or_lt_of_le hc₀_le).elim (fun h => by rw [← h, Nat.sub_self]; exact Nat.zero_le _) (hgap c₀ (Finset.min'_mem H hne) c hc)
      obtain ⟨j, hj_eq⟩ := even_sub_of_odd (hH_bounds c₀ (Finset.min'_mem H hne)).2.2
        (hH_bounds c hc).2.2 hc₀_le
      have hk_sub := Nat.sub_add_cancel hk
      exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by linarith), by
        have hadd := Nat.add_sub_cancel' hc₀_le; linarith⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (Finset.card_range k).le)

/-- **Identity `#7` General `T_{z4}` Polignac Cofactor Gap & Multiplicity (`S ≥ 4`, `k ≥ 2`, `S ≤ k * p_x`):** -/
theorem tz4_polignac_cofactor_gap_and_card_le {S k p_x : ℕ} (hS : 4 ≤ S) (hk : 2 ≤ k)
    (hband : S ≤ k * p_x) (H : Finset ℕ) (hH : ∀ c ∈ H, p_x * c ∈ fourthRootCarrier S) :
    (∀ c_a ∈ H, ∀ c_b ∈ H, c_a < c_b → c_b - c_a ≤ 2 * (k - 1) ∧ Odd c_a ∧ Odd c_b ∧
      isRoughZ (Nat.sqrt S) c_a ∧ isRoughZ (Nat.sqrt S) c_b) ∧ H.card ≤ k := by
  have hcore := odd_cofactor_gap_and_card_core (by linarith) (by linarith) hband (H := H) fun c hc =>
    let ⟨hlo, hhi, _⟩ := fourthRootCarrier_bounds (hH c hc)
    ⟨hlo, hhi, (fourthRootCarrier_cofactor_rough_and_odd hS (hH c hc)).2.1⟩
  exact ⟨fun c_a ha c_b hb hcab =>
    let ha_rc := fourthRootCarrier_cofactor_rough_and_odd hS (hH c_a ha)
    let hb_rc := fourthRootCarrier_cofactor_rough_and_odd hS (hH c_b hb)
    ⟨hcore.1 c_a ha c_b hb hcab, ha_rc.2.1, hb_rc.2.1, ha_rc.2.2, hb_rc.2.2⟩, hcore.2⟩

/-- **Identity `#7` Semiprime `[S/2, S]` Twin-Prime Bridge (`∀ S ≥ 2`) & Polignac (`k ≥ 2`):** -/
theorem semiprime_polignac_and_halfBand_twin_bridge {S k p_x : ℕ} (hS : 2 ≤ S) (hk : 2 ≤ k)
    (hp_x : Nat.Prime p_x) (hlo : S ≤ k * p_x) (hhi : p_x ≤ S) (H : Finset ℕ)
    (hH : ∀ p ∈ H, Nat.Prime p ∧ S ^ 2 < p_x * p ∧ p_x * p < (S + 1) ^ 2) :
    (∀ p_a ∈ H, ∀ p_b ∈ H, p_a < p_b →
      p_b - p_a ≤ 2 * (k - 1) ∧ Odd p_a ∧ Odd p_b ∧ S < p_a) ∧ H.card ≤ k ∧
    (k = 2 → ∀ p_a ∈ H, ∀ p_b ∈ H, p_x * p_a < p_x * p_b →
      p_b = p_a + 2 ∧ Nat.Prime p_a ∧ Nat.Prime (p_a + 2) ∧ S < p_a) := by
  have hgt_S : ∀ p ∈ H, S < p := fun p hp => (Nat.mul_lt_mul_left (by linarith)).mp
    (lt_of_lt_of_le (by simpa [sq] using (hH p hp).2.1) (Nat.mul_le_mul_right p hhi))
  have hcore := odd_cofactor_gap_and_card_core (by linarith) (by linarith) hlo (H := H) fun p hp =>
    ⟨by simpa [sq] using (hH p hp).2.1, by simpa [sq] using (hH p hp).2.2,
     (hH p hp).1.odd_of_ne_two (lt_of_le_of_lt hS (hgt_S p hp)).ne'⟩
  refine ⟨fun p_a ha p_b hb hlt => ⟨hcore.1 p_a ha p_b hb hlt,
      (hH p_a ha).1.odd_of_ne_two (lt_of_le_of_lt hS (hgt_S p_a ha)).ne',
      (hH p_b hb).1.odd_of_ne_two (lt_of_le_of_lt hS (hgt_S p_b hb)).ne', hgt_S p_a ha⟩,
    hcore.2, fun hk2 p_a ha p_b hb hmul_lt => ?_⟩
  have hlt := (Nat.mul_lt_mul_left hp_x.pos).mp hmul_lt
  have hle2 := hcore.1 p_a ha p_b hb hlt; rw [hk2] at hle2
  have hge2 := two_le_sub_of_odd_lt ((hH p_a ha).1.odd_of_ne_two (lt_of_le_of_lt hS (hgt_S p_a ha)).ne')
    ((hH p_b hb).1.odd_of_ne_two (lt_of_le_of_lt hS (hgt_S p_b hb)).ne') hlt
  have hpeq : p_b = p_a + 2 := by have := Nat.sub_add_cancel hlt.le; linarith
  exact ⟨hpeq, (hH p_a ha).1, hpeq ▸ (hH p_b hb).1, hgt_S p_a ha⟩

/-- **Identity `#7` `T_{z4}` `[S/2, S]` Double-Hit Forces Consecutive Odd `z₄`-Rough Cofactors (`S ≥ 4`):** -/
theorem tz4_halfBand_double_hit_forces_rough_pair {S p_x c_a c_b : ℕ} (hS : 4 ≤ S)
    (hlo : S ≤ 2 * p_x) (ha : p_x * c_a ∈ fourthRootCarrier S)
    (hb : p_x * c_b ∈ fourthRootCarrier S) (hlt : p_x * c_a < p_x * c_b) :
    c_b = c_a + 2 ∧ Odd c_a ∧ Odd c_b ∧ isRoughZ (Nat.sqrt S) c_a ∧ isRoughZ (Nat.sqrt S) c_b := by
  have hcab : c_a < c_b := by
    by_contra hge; exact absurd (Nat.mul_le_mul_left p_x (Nat.le_of_not_lt hge)) (not_le_of_gt hlt)
  have hpol := tz4_polignac_cofactor_gap_and_card_le hS (k := 2) (by norm_num) hlo {c_a, c_b}
    fun c hc => by simp only [Finset.mem_insert, Finset.mem_singleton] at hc; rcases hc with rfl | rfl <;> assumption
  obtain ⟨hle2, hodd_a, hodd_b, hra, hrb⟩ :=
    hpol.1 c_a (Finset.mem_insert_self _ _) c_b (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hcab
  have hge2 := two_le_sub_of_odd_lt hodd_a hodd_b hcab
  exact ⟨by have := Nat.sub_add_cancel hcab.le; linarith, hodd_a, hodd_b, hra, hrb⟩

private theorem eDepthExec_nine_three : Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec 9 3 = 2 := by
  obtain ⟨hd, hnd⟩ := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec
    (n := 9) (p := 3) (by norm_num) (by norm_num)
  rcases Nat.lt_trichotomy (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec 9 3) 2 with hlt | heq | hgt
  · exact absurd (dvd_trans (Nat.pow_dvd_pow 3 (hlt : _ + 1 ≤ 2)) (by norm_num : 3 ^ 2 ∣ 9)) hnd
  · exact heq
  · have h27 := Nat.le_of_dvd (by norm_num : 0 < 9) (dvd_trans (Nat.pow_dvd_pow 3 (hgt : 3 ≤ _)) hd)
    norm_num at h27

/-- **Explicit `S = 5`, `(9, 11)` Composite-Cofactor Witness:** `3` hits `(27, 33) ∈ T_{z4}(5)` (`SQ_A`, `P_A`). -/
theorem tz4_five_composite_cofactor_witness :
    3 ∈ sqCutoffPrimeBand 5 ∧ 5 ≤ 2 * 3 ∧ 3 * 9 ∈ fourthRootCarrier 5 ∧ 3 * 11 ∈ fourthRootCarrier 5 ∧
    11 = 9 + 2 ∧ ¬ Nat.Prime 9 ∧ Nat.Prime 11 ∧ exactSpeciesOf 9 = .SQ_A := by
  have hsqrt5 : Nat.sqrt 5 = 2 :=
    le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))
  have hrough2 : ∀ n : ℕ, n % 2 = 1 → isRoughZ 2 n := fun n hn1 p hp hp2 hd => by
    have hp_eq : p = 2 := le_antisymm hp2 hp.two_le; subst hp_eq
    have h0 := Nat.mod_eq_zero_of_dvd hd; rw [hn1] at h0; cases h0
  have hsupp9 : ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset 9 = {3} := by
    ext p; rw [ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset,
      Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff (by norm_num), Finset.mem_singleton]
    exact ⟨fun ⟨hp, hd⟩ => (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
      (hp.dvd_of_dvd_pow (show p ∣ 3 ^ 2 by simpa [show (9 : ℕ) = 3 ^ 2 by norm_num] using hd)),
      fun h => h ▸ ⟨Nat.prime_three, by norm_num⟩⟩
  have hsp9 : exactSpeciesOf 9 = .SQ_A := by
    have hI : indexedRSC5Of 9 = ⟨0, 1, 1, 0, 0, 0, 1⟩ := by
      unfold indexedRSC5Of; dsimp only; rw [hsupp9, Finset.sum_singleton, Finset.sum_singleton,
        Finset.sum_singleton, Finset.sum_singleton, Finset.sum_singleton, eDepthExec_nine_three]; rfl
    unfold exactSpeciesOf; rw [hI]; rfl
  exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by rw [hsqrt5]; norm_num, by norm_num⟩, Nat.prime_three⟩,
    by norm_num,
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by norm_num, by norm_num⟩, by rw [hsqrt5]; exact hrough2 27 (by norm_num)⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by norm_num, by norm_num⟩, by rw [hsqrt5]; exact hrough2 33 (by norm_num)⟩,
    by norm_num, by norm_num, by norm_num, hsp9⟩

-- SECTION 3: IDENTITY `#8` HYPERBOLA CROSS-ORDERING & `S = 3` SHARPNESS
private theorem ordered_semiprime_shell_bounds {S p q : ℕ} (_hS : 1 ≤ S)
    (hpq : p ≤ q) (hlo : S ^ 2 < p * q) (hhi : p * q < (S + 1) ^ 2) : p ≤ S ∧ S + 1 ≤ q := by
  have hp_le_S : p ≤ S := by
    by_contra hgt; have hp_ge := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
    have hmul : (S + 1) ^ 2 ≤ p * q := by rw [sq]; exact Nat.mul_le_mul hp_ge (le_trans hp_ge hpq)
    linarith
  have hq_ge : S + 1 ≤ q := by
    by_contra hlt; have hmul : p * q ≤ S ^ 2 := by rw [sq]; exact Nat.mul_le_mul hp_le_S (Nat.le_of_not_lt hlt)
    linarith
  exact ⟨hp_le_S, hq_ge⟩

/-- **Identity `#8` Hyperbola Cross-Ordering (`∀ S ≥ 1`, Odd Semiprimes):** `p_a < p_c → p_d < p_b`. -/
theorem identity8_hyperbola_cross_ordering_odd {S p_a p_b p_c p_d : ℕ} (hS : 1 ≤ S)
    (hpa : Nat.Prime p_a) (hpb : Nat.Prime p_b) (hpc : Nat.Prime p_c) (hpd : Nat.Prime p_d)
    (hord_ab : p_a ≤ p_b) (hord_cd : p_c ≤ p_d) (hpa_odd : 3 ≤ p_a)
    (hab_lo : S ^ 2 < p_a * p_b) (hab_hi : p_a * p_b < (S + 1) ^ 2)
    (hcd_lo : S ^ 2 < p_c * p_d) (hcd_hi : p_c * p_d < (S + 1) ^ 2) (hlt : p_a < p_c) : p_d < p_b := by
  have _ := And.intro hpb.pos (And.intro hpd.pos (And.intro hord_cd hcd_lo))
  obtain ⟨_, hb_ge⟩ := ordered_semiprime_shell_bounds hS hord_ab hab_lo hab_hi
  by_contra hge; have hbd := Nat.le_of_not_lt hge
  have hhop := (four_factor_corner_hop_nat hlt.le hbd).1
  have hca2 := two_le_sub_of_odd_lt (hpa.odd_of_ne_two (by linarith)) (hpc.odd_of_ne_two (by linarith)) hlt
  have hdiff_lb : 2 * (S + 1) ≤ p_c * p_d - p_a * p_b := by
    rw [hhop]; exact le_trans (Nat.mul_le_mul hca2 hb_ge) (Nat.le_add_left _ _)
  have hdiff_ub : p_c * p_d - p_a * p_b < 2 * S + 1 := by
    have hsq : (S + 1) ^ 2 = S ^ 2 + (2 * S + 1) := by ring
    zify [Nat.mul_le_mul hlt.le hbd] at hab_lo hcd_hi hsq ⊢; linarith
  linarith

/-- **Identity `#8` Hyperbola Cross-Ordering (`∀ S ≥ 4`, All Semiprimes Including `p_a = 2`):** -/
theorem identity8_hyperbola_cross_ordering_all {S p_a p_b p_c p_d : ℕ} (hS : 4 ≤ S)
    (hpa : Nat.Prime p_a) (hpb : Nat.Prime p_b) (hpc : Nat.Prime p_c) (hpd : Nat.Prime p_d)
    (hord_ab : p_a ≤ p_b) (hord_cd : p_c ≤ p_d)
    (hab_lo : S ^ 2 < p_a * p_b) (hab_hi : p_a * p_b < (S + 1) ^ 2)
    (hcd_lo : S ^ 2 < p_c * p_d) (hcd_hi : p_c * p_d < (S + 1) ^ 2) (hlt : p_a < p_c) : p_d < p_b := by
  rcases Nat.lt_or_ge p_a 3 with hpa_lt3 | hpa_ge3
  · have hpa2 : p_a = 2 := le_antisymm (Nat.lt_succ_iff.mp hpa_lt3) hpa.two_le
    by_contra hge; have hbd := Nat.le_of_not_lt hge
    have hhop := (four_factor_corner_hop_nat hlt.le hbd).1
    have hpb_le : p_b ≤ p_c * p_d - p_a * p_b := by
      rw [hhop]; exact le_trans (by simpa using Nat.mul_le_mul_right p_b (Nat.sub_pos_of_lt hlt)) (Nat.le_add_left _ _)
    have hdiff_ub : p_c * p_d - p_a * p_b < 2 * S := by
      have hsq : (S + 1) ^ 2 = S ^ 2 + 2 * S + 1 := by ring
      zify [Nat.mul_le_mul hlt.le hbd] at hab_lo hcd_hi hsq ⊢; linarith
    have h2b_lo : S ^ 2 + 1 ≤ 2 * p_b := by rw [hpa2] at hab_lo; exact hab_lo
    have hS4 : 4 * S ≤ S ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right S hS
    linarith
  · exact identity8_hyperbola_cross_ordering_odd (by linarith) hpa hpb hpc hpd
      hord_ab hord_cd hpa_ge3 hab_lo hab_hi hcd_lo hcd_hi hlt

/-- **Identity `#8` `S = 3` Sharpness Boundary (`10 = 2 * 5 < 15 = 3 * 5`):** `2 < 3` with `5 = 5`. -/
theorem identity8_three_boundary_witness :
    Nat.Prime 2 ∧ Nat.Prime 3 ∧ Nat.Prime 5 ∧ 2 ≤ 5 ∧ 3 ≤ 5 ∧
    3 ^ 2 < 2 * 5 ∧ 2 * 5 < (3 + 1) ^ 2 ∧ 3 ^ 2 < 3 * 5 ∧ 3 * 5 < (3 + 1) ^ 2 ∧
    2 < 3 ∧ ¬ (5 < 5) ∧ ((3 : ℤ) * 5 - 2 * 5 = (5 - 5) * 3 + (3 - 2) * 5) :=
  ⟨Nat.prime_two, Nat.prime_three, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
   by norm_num, by norm_num, by norm_num, Nat.lt_irrefl 5, four_factor_corner_hop_ring (2 : ℤ) 5 3 5⟩

-- SECTION 4: IDENTITIES `#10/#12` VS `G2.63`, `#043` 7-QUOTA & COFACTOR BOUNDS
/-- **`G2.63` `mixedTriprimeCap S 1` Ceiling on `T_{z4}(S)` Triprimes (`S ≥ 1`):** -/
theorem tz4_triprime_smallest_and_mixedSq_le_cap {S n p₁ p₂ p₃ : ℕ} (hS : 1 ≤ S)
    (hn : n ∈ fourthRootCarrier S) (hp₁ : Nat.Prime p₁) (hp₂ : Nat.Prime p₂) (hp₃ : Nat.Prime p₃)
    (h12 : p₁ ≤ p₂) (h23 : p₂ ≤ p₃) (hprod : n = p₁ * p₂ * p₃) :
    p₁ ≤ mixedTriprimeCap S 1 ∧ ((p₁ = p₂ ∨ p₂ = p₃) → p₂ ≤ mixedTriprimeCap S 1) := by
  have _ := And.intro hS (And.intro hp₂.pos h23)
  obtain ⟨_, hn_hi, hrough⟩ := fourthRootCarrier_bounds hn
  have hlt_S1 : n < (S + 1) ^ 2 := by simpa [sq] using hn_hi
  have hp₁_gt : Nat.sqrt S + 1 ≤ p₁ := Nat.lt_of_not_ge fun hle => hrough p₁ hp₁ hle ⟨p₂ * p₃, by rw [hprod]; ring⟩
  have hp₃_gt : Nat.sqrt S + 1 ≤ p₃ := Nat.lt_of_not_ge fun hle => hrough p₃ hp₃ hle ⟨p₁ * p₂, by rw [hprod]; ring⟩
  have hp₁_le : p₁ ≤ mixedTriprimeCap S 1 := by
    have hmul : p₁ ^ 2 * (1 * Nat.sqrt S + 1) ≤ (S + 1) ^ 2 := by
      have h1 := Nat.mul_le_mul (Nat.mul_le_mul_left p₁ h12) hp₃_gt
      rw [one_mul, sq]; rw [← hprod] at h1; exact le_trans h1 hlt_S1.le
    exact Nat.le_sqrt.mpr ((Nat.le_div_iff_mul_le (Nat.succ_pos (1 * Nat.sqrt S))).mpr (by simpa [sq] using hmul))
  refine ⟨hp₁_le, fun hmix => ?_⟩
  rcases hmix with rfl | rfl
  · exact hp₁_le
  · have hmul : p₂ ^ 2 * (1 * Nat.sqrt S + 1) ≤ (S + 1) ^ 2 := by
      have h1 := Nat.mul_le_mul_left (p₂ * p₂) hp₁_gt; rw [one_mul, sq]
      exact le_trans (le_trans h1 (by rw [show p₂ * p₂ * p₁ = p₁ * p₂ * p₂ by ring, ← hprod])) hlt_S1.le
    exact Nat.le_sqrt.mpr ((Nat.le_div_iff_mul_le (Nat.succ_pos (1 * Nat.sqrt S))).mpr (by simpa [sq] using hmul))

private theorem sum_range_three {R : Type*} [AddCommMonoid R] (f : ℕ → R) :
    ∑ i ∈ Finset.range 3, f i = f 0 + f 1 + f 2 := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
private theorem prod_range_two {R : Type*} [CommMonoid R] (f : ℕ → R) :
    ∏ i ∈ Finset.range 2, f i = f 0 * f 1 := by rw [Finset.prod_range_succ, Finset.prod_range_one]
private theorem prod_range_three {R : Type*} [CommMonoid R] (f : ℕ → R) :
    ∏ i ∈ Finset.range 3, f i = f 0 * f 1 * f 2 := by rw [Finset.prod_range_succ, prod_range_two]
private theorem prod_Ico_1_3 {R : Type*} [CommMonoid R] (f : ℕ → R) :
    ∏ i ∈ Finset.Ico 1 3, f i = f 1 * f 2 := by
  rw [Finset.prod_Ico_succ_top (by norm_num : 1 ≤ 2), Finset.prod_Ico_succ_top (by norm_num : 1 ≤ 1),
      Finset.Ico_self, Finset.prod_empty, one_mul]
private theorem prod_Ico_2_3 {R : Type*} [CommMonoid R] (f : ℕ → R) :
    ∏ i ∈ Finset.Ico 2 3, f i = f 2 := by
  rw [Finset.prod_Ico_succ_top (by norm_num : 2 ≤ 2), Finset.Ico_self, Finset.prod_empty, one_mul]

/-- **Identity `#10` Anchor-Power Gaps & Recursive Peeling on `T_{z4}` Triprimes (`M1`):** -/
theorem tz4_triprime_id10_anchor_and_peeling {p₁ p₂ p₃ : ℕ} (h12 : p₁ ≤ p₂) (h23 : p₂ ≤ p₃) :
    (p₁ * p₂ * p₃ - p₁ ^ 3 = (p₂ - p₁) * p₁ ^ 2 + (p₃ - p₁) * p₁ * p₂) ∧
    (p₁ * p₂ * p₃ - p₁ ^ 3 = p₁ * (p₂ * p₃ - p₁ ^ 2)) ∧
    (p₃ ^ 3 - p₁ * p₂ * p₃ = (p₃ - p₁) * p₂ * p₃ + (p₃ - p₂) * p₃ ^ 2) := by
  let p : ℕ → ℕ := fun i => if i = 0 then p₁ else if i = 1 then p₂ else p₃
  have hlo : ∀ i < 3, p₁ ≤ p i := fun i hi => by
    rcases i with _ | _ | _ | i' <;> [exact le_rfl; exact h12; exact le_trans h12 h23; linarith]
  have hhi : ∀ i < 3, p i ≤ p₃ := fun i hi => by
    rcases i with _ | _ | _ | i' <;> [exact le_trans h12 h23; exact h23; exact le_rfl; linarith]
  have hgaps := anchor_power_gaps_nat 3 p₁ p₃ p hlo hhi; have hpeel := anchor_power_recursive_peeling_nat 2 p
  rw [prod_range_three] at hgaps hpeel; obtain ⟨h1, h2⟩ := hgaps; rw [sum_range_three] at h1 h2
  rw [Finset.prod_range_zero, Finset.prod_range_one, prod_range_two] at h1
  rw [prod_Ico_1_3, prod_Ico_2_3, Finset.Ico_self, Finset.prod_empty] at h2
  exact ⟨by simpa [p, show p₁ * p₁ = p₁ ^ 2 by ring, mul_assoc] using h1,
    by simpa [prod_range_two, p, mul_assoc] using hpeel.1,
    by simpa [p, show p₃ * p₃ = p₃ ^ 2 by ring, mul_assoc] using h2⟩

/-- **Identity `#12` 3-Factor Multilinear Corner-Swap on `T_{z4}` Triprimes (`M1`, `ℤ` & `ℕ`-Safe):** -/
theorem tz4_triprime_id12_corner_swap (a₁ a₂ a₃ b₁ b₂ b₃ : ℕ) :
    ((b₁ : ℤ) * b₂ * b₃ - (a₁ : ℤ) * a₂ * a₃ =
      ((b₁ : ℤ) - a₁) * a₂ * a₃ + ((b₂ : ℤ) - a₂) * b₁ * a₃ + ((b₃ : ℤ) - a₃) * b₁ * b₂) ∧
    (a₁ ≤ b₁ → a₂ ≤ b₂ → a₃ ≤ b₃ →
      b₁ * b₂ * b₃ - a₁ * a₂ * a₃ = (b₁ - a₁) * a₂ * a₃ + (b₂ - a₂) * b₁ * a₃ + (b₃ - a₃) * b₁ * b₂) := by
  let aZ : ℕ → ℤ := fun i => if i = 0 then a₁ else if i = 1 then a₂ else a₃
  let bZ : ℕ → ℤ := fun i => if i = 0 then b₁ else if i = 1 then b₂ else b₃
  have hZ := multilinear_corner_swap_ring 3 aZ bZ
  rw [prod_range_three, prod_range_three, sum_range_three] at hZ
  rw [Finset.prod_range_zero, Finset.prod_range_one, prod_range_two,
      prod_Ico_1_3, prod_Ico_2_3, Finset.Ico_self, Finset.prod_empty] at hZ
  refine ⟨by simpa [aZ, bZ, mul_assoc] using hZ, fun h1 h2 h3 => ?_⟩
  let aN : ℕ → ℕ := fun i => if i = 0 then a₁ else if i = 1 then a₂ else a₃
  let bN : ℕ → ℕ := fun i => if i = 0 then b₁ else if i = 1 then b₂ else b₃
  have hN := multilinear_corner_swap_nat 3 aN bN fun i hi => by
    rcases i with _ | _ | _ | i' <;> [exact h1; exact h2; exact h3; linarith]
  rw [prod_range_three, prod_range_three, sum_range_three] at hN
  rw [Finset.prod_range_zero, Finset.prod_range_one, prod_range_two,
      prod_Ico_1_3, prod_Ico_2_3, Finset.Ico_self, Finset.prod_empty] at hN
  simpa [aN, bN, mul_assoc] using hN

private theorem pow_sum_le_prod_pow (b : ℕ) (f : ℕ → ℕ) (s : Finset ℕ) (hb : ∀ p ∈ s, b ≤ p) :
    b ^ (∑ p ∈ s, f p) ≤ ∏ p ∈ s, p ^ f p := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (hb a (Finset.mem_insert_self a t)) _)
      (ih fun p hp => hb p (Finset.mem_insert_of_mem hp))

private theorem sqInd_le_sqExp (e : ℕ) :
    ExactSpecies.PrimeEX.PrimeExDefinitions.sqInd e ≤ ExactSpecies.PrimeEX.PrimeExDefinitions.sqExp e := by
  unfold ExactSpecies.PrimeEX.PrimeExDefinitions.sqInd Topologies.Domains.NaturalNumbers.natMin
  rcases Nat.eq_zero_or_pos (ExactSpecies.PrimeEX.PrimeExDefinitions.sqExp e) with h0 | hpos
  · rw [h0]
  · rw [Nat.sub_eq_zero_of_le hpos, Nat.sub_zero]; exact hpos

private theorem classify5Tuple_tz4 (I : ExactSpecies.RSC_canonicalDefinitions.IndexedRSC5Tuple)
    (hno_sq : ¬ (I.k = 0 ∧ I.ell = 0)) (hs_j : I.s ≤ I.j) (hs_ell : I.s ≤ I.ell)
    (hj0 : I.j0 = I.j - I.s) (hjb : I.j ≤ I.B) (hsum : I.k + 2 * I.B + 3 * I.ell ≤ 3) :
    classify5Tuple I = .P_A ∨ classify5Tuple I = .P_B ∨ classify5Tuple I = .P_SQ ∨ classify5Tuple I = .C_A := by
  rcases I with ⟨k, j, j0, ell, c0, s, B⟩; dsimp only at *
  rcases ell with _ | _ | ell'
  · have hs0 : s = 0 := by linarith
    subst hs0; rw [Nat.sub_zero] at hj0; subst j0
    rcases j with _ | _ | j'
    · rcases k with _ | _ | k'
      · exact False.elim (hno_sq ⟨rfl, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · rcases k with _ | _ | k'
      · exact False.elim (hno_sq ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exfalso; linarith
    · exfalso; linarith
  · have hk0 : k = 0 := by linarith
    have hB0 : B = 0 := by linarith
    have hj_0 : j = 0 := by linarith
    have hs0 : s = 0 := by linarith
    subst hk0; subst hj_0; subst hs0; rw [Nat.sub_zero] at hj0; subst hj0; exact Or.inr (Or.inr (Or.inr rfl))
  · exfalso; linarith

/-- **`#043` `ExactSpecies14` & `bigOmega ≤ 3` Classification on `fourthRootCarrier S` (`S ≥ 1`):** -/
theorem tz4_bigOmega_le_three_and_species {S n : ℕ} (hS : 1 ≤ S) (hn : n ∈ fourthRootCarrier S) :
    Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega n ≤ 3 ∧
    (exactSpeciesOf n = .P_A ∨ exactSpeciesOf n = .P_B ∨ exactSpeciesOf n = .P_SQ ∨ exactSpeciesOf n = .C_A) := by
  have _ := hS; obtain ⟨hn_lo, hn_hi, hrough⟩ := fourthRootCarrier_bounds hn
  have hn1 : 1 ≤ n := by nlinarith
  have hn_lt4 : n < (Nat.sqrt S + 1) ^ 4 := by
    have h1 := Nat.pow_le_pow_left (by rw [sq]; exact Nat.lt_succ_sqrt S : S + 1 ≤ (Nat.sqrt S + 1) ^ 2) 2
    rw [show ((Nat.sqrt S + 1) ^ 2) ^ 2 = (Nat.sqrt S + 1) ^ 4 by ring, sq] at h1; exact lt_of_lt_of_le hn_hi h1
  set D := ExactSpecies.PrimeEX.DehydratingPrimeEx.dehydrateNat n
  have hreh := ExactSpecies.PrimeEX.RehydratingPrimeEx.rehydrateValue_dehydrateNat_eq hn1
  have hprod_eq : ∏ p ∈ Topologies.Domains.ExactExponentDomains_PrimeEx.primeDivisorSupport n,
      p ^ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p = n := by
    unfold ExactSpecies.PrimeEX.RehydratingPrimeEx.rehydrateValue ExactSpecies.PrimeEX.RehydratingPrimeEx.rehydrateR
      ExactSpecies.PrimeEX.RehydratingPrimeEx.rehydrateS ExactSpecies.PrimeEX.RehydratingPrimeEx.rehydrateC at hreh
    rw [(Finset.prod_pow _ 2 _).symm, (Finset.prod_pow _ 3 _).symm, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib] at hreh
    have hcon : (∏ p ∈ D.support, p ^ D.linMap p * (p ^ D.sqMap p) ^ 2 * (p ^ D.cbMap p) ^ 3) =
        ∏ p ∈ Topologies.Domains.ExactExponentDomains_PrimeEx.primeDivisorSupport n,
          p ^ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p :=
      Finset.prod_congr rfl fun p _ => by
        rw [← pow_mul, ← pow_mul, mul_comm _ 2, mul_comm _ 3, ← pow_add, ← pow_add,
            ExactSpecies.PrimeEX.DehydratingPrimeEx.dehydrateNat_exponent_sum_eq_eDepthExec]
    exact hcon.symm.trans hreh
  have hpow_le : (Nat.sqrt S + 1) ^ Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega n ≤ n := by
    unfold Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega; conv_rhs => rw [← hprod_eq]
    refine pow_sum_le_prod_pow _ _ _ fun p hp => ?_
    obtain ⟨hp_pr, hp_dvd⟩ := (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hn1).mp hp
    exact Nat.lt_of_not_ge fun hle => hrough p hp_pr hle hp_dvd
  have hbo3 : Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega n ≤ 3 := by
    by_contra hgt
    have hp4 := Nat.pow_le_pow_right (Nat.succ_pos (Nat.sqrt S)) (Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)); linarith
  refine ⟨hbo3, ?_⟩
  obtain ⟨hs_j, hs_ell, hj0, _, _, _, hbo_eq⟩ := indexedRSC5_omega_and_bigOmega_conservation hn1
  set I := indexedRSC5Of n
  have hno_sq : ¬ (I.k = 0 ∧ I.ell = 0) := by
    rintro ⟨hk0, hell0⟩
    have hk0' : ∑ p ∈ D.support, D.linMap p = 0 := hk0; have hell0' : ∑ p ∈ D.support, D.cbMap p = 0 := hell0
    have hr1 : ExactSpecies.PrimeEX.RehydratingPrimeEx.rehydrateR D = 1 :=
      Finset.prod_eq_one fun p hp => by rw [Finset.sum_eq_zero_iff.mp hk0' p hp, pow_zero]
    have hc1 : ExactSpecies.PrimeEX.RehydratingPrimeEx.rehydrateC D = 1 :=
      Finset.prod_eq_one fun p hp => by rw [Finset.sum_eq_zero_iff.mp hell0' p hp, pow_zero]
    have hsq_eq : (ExactSpecies.PrimeEX.RehydratingPrimeEx.rehydrateS D) ^ 2 = n := by
      have hr := hreh; unfold ExactSpecies.PrimeEX.RehydratingPrimeEx.rehydrateValue at hr
      rw [hr1, hc1, one_mul, one_pow, mul_one] at hr; exact hr
    set m := ExactSpecies.PrimeEX.RehydratingPrimeEx.rehydrateS D
    have hsq : m * m = n := by simpa [sq] using hsq_eq
    rcases le_or_gt m S with hm_le | hm_gt
    · have := Nat.mul_le_mul hm_le hm_le; linarith
    · have := Nat.mul_le_mul (Nat.succ_le_of_lt hm_gt) (Nat.succ_le_of_lt hm_gt); linarith
  have hjB : I.j ≤ I.B := by dsimp only [I, indexedRSC5Of]; exact Finset.sum_le_sum fun p _ => sqInd_le_sqExp _
  exact classify5Tuple_tz4 I hno_sq hs_j hs_ell hj0 hjB (by rw [hbo_eq]; exact hbo3)

/-- **`#043` `ExactFlicker` 7-Quota Conservation on `T ⊆ fourthRootCarrier S` (`S ≥ 1`):** -/
theorem tz4_exactFlicker_seven_quota_conservation {S : ℕ} (hS : 1 ≤ S)
    {T : Finset ℕ} (hT : T ⊆ fourthRootCarrier S) :
    let q := fun sp : ExactSpecies14 => (T.filter (fun n => exactSpeciesOf n = sp)).card
    q .UNIT = 0 ∧ (q .SQ_A + q .SQ_B + q .SQ_SQ = 0) ∧
    (q .SQ_A_C_A + q .SQ_B_C_A + q .C_C + q .P_C + q .SQ_C + q .P_SQ_C = 0) ∧
    q .P_A = (T.filter Nat.Prime).card ∧ q .P_A + (q .P_B + q .P_SQ) + q .C_A = T.card := by
  dsimp only; set q := fun sp : ExactSpecies14 => (T.filter (fun n => exactSpeciesOf n = sp)).card
  have hzero : ∀ sp : ExactSpecies14, sp ≠ .P_A → sp ≠ .P_B → sp ≠ .P_SQ → sp ≠ .C_A → q sp = 0 :=
    fun sp h1 h2 h3 h4 => Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun n hn => by
      have hsp := (Finset.mem_filter.mp hn).2
      rcases (tz4_bigOmega_le_three_and_species hS (hT (Finset.mem_filter.mp hn).1)).2 with ha | hb | hsq | hca
      · exact h1 (hsp.symm.trans ha)
      · exact h2 (hsp.symm.trans hb)
      · exact h3 (hsp.symm.trans hsq)
      · exact h4 (hsp.symm.trans hca))
  have hPA : q .P_A = (T.filter Nat.Prime).card := by
    dsimp only [q]; congr 1; ext n; simp only [Finset.mem_filter]
    exact ⟨fun ⟨hn, hsp⟩ => ⟨hn, (exactSpeciesOf_eq_PA_iff_prime (by nlinarith [hS, (fourthRootCarrier_bounds (hT hn)).1])).mp hsp⟩,
      fun ⟨hn, hpr⟩ => ⟨hn, (exactSpeciesOf_eq_PA_iff_prime (by nlinarith [hS, (fourthRootCarrier_bounds (hT hn)).1])).mpr hpr⟩⟩
  let S_all : Finset ExactSpecies14 := {.P_A, .P_B, .P_SQ, .C_A}
  have hsum : T.card = ∑ sp ∈ S_all, q sp := by
    apply Finset.card_eq_sum_card_fiberwise; intro n hn
    rcases (tz4_bigOmega_le_three_and_species hS (hT hn)).2 with h | h | h | h <;> simp [S_all, h]
  have hsum_expand : ∑ sp ∈ S_all, q sp = q .P_A + (q .P_B + q .P_SQ) + q .C_A := by
    dsimp only [S_all]; rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; ring
  change q .UNIT = 0 ∧ (q .SQ_A + q .SQ_B + q .SQ_SQ = 0) ∧ (q .SQ_A_C_A + q .SQ_B_C_A + q .C_C + q .P_C + q .SQ_C + q .P_SQ_C = 0) ∧ q .P_A = (T.filter Nat.Prime).card ∧ q .P_A + (q .P_B + q .P_SQ) + q .C_A = T.card
  refine ⟨hzero .UNIT (by simp) (by simp) (by simp) (by simp),
    by rw [hzero .SQ_A (by simp) (by simp) (by simp) (by simp), hzero .SQ_B (by simp) (by simp) (by simp) (by simp), hzero .SQ_SQ (by simp) (by simp) (by simp) (by simp)],
    by rw [hzero .SQ_A_C_A (by simp) (by simp) (by simp) (by simp), hzero .SQ_B_C_A (by simp) (by simp) (by simp) (by simp), hzero .C_C (by simp) (by simp) (by simp) (by simp), hzero .P_C (by simp) (by simp) (by simp) (by simp), hzero .SQ_C (by simp) (by simp) (by simp) (by simp), hzero .P_SQ_C (by simp) (by simp) (by simp) (by simp)],
    hPA, hsum_expand.symm.trans hsum.symm⟩

/-- **`#043` Affine `ExactFlickerCertificate` & Dual-Form Equality on Legendre Shell:** -/
theorem tz4_affine_exactFlicker_cert_and_dual_poly {A W S t_0 J r : ℕ}
    (hA : 1 ≤ A) (hW : 1 ≤ W) (hdvd : W ∣ A) (hr : 1 ≤ A * t_0 + r) (sp : ExactSpecies14) (hsp : sp ≠ .UNIT) :
    pulseGridFlickerPoly sp (fun _ => 1) A W ((S + 1) ^ 2 - 1) =
      quotientZoneFlickerPoly sp (fun _ => 1) A W ((S + 1) ^ 2 - 1) ∧
    (∃ C : ExactFlickerCertificate A t_0 J r,
      C.unitQuota + C.primePAQuota + C.pseudoSquareQuota + (C.chain3CubeQuota + C.lpfResidualQuota) = J) := by
  refine ⟨pulseGridFlickerPoly_eq_quotientZoneFlickerPoly sp hsp (fun _ => 1) hA hW hdvd, ?_⟩
  obtain ⟨C, _⟩ := exactFlicker_master_conservation hA hr
  exact ⟨C, by rw [C.h_other_split, C.h_conservation, C.h_card_eq]⟩

/-- **Universal Quadratic-Cofactor Linear Bounds (`d * (v₁ + v₂) ≤ v₁ * v₂ + d ^ 2`) & `#013` Bridge:** -/
theorem universal_quadratic_cofactor_linear_bounds {d v₁ v₂ : ℕ} (hd1 : d ≤ v₁) (hd2 : d ≤ v₂) :
    d * (v₁ + v₂) ≤ v₁ * v₂ + d ^ 2 ∧
    (d = 2 → 3 ≤ v₁ → 3 ≤ v₂ → 2 * (v₁ + v₂) ≤ v₁ * v₂ + 3) ∧
    (d = 3 → 3 * (v₁ + v₂) ≤ v₁ * v₂ + 9) := by
  have hgen : d * (v₁ + v₂) ≤ v₁ * v₂ + d ^ 2 := by
    have hnonneg : (0 : ℤ) ≤ ((v₁ : ℤ) - d) * ((v₂ : ℤ) - d) :=
      mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hd1)) (sub_nonneg.mpr (by exact_mod_cast hd2))
    exact_mod_cast (by zify; nlinarith : ((d * (v₁ + v₂) : ℕ) : ℤ) ≤ ((v₁ * v₂ + d ^ 2 : ℕ) : ℤ))
  refine ⟨hgen, fun hd_eq hv₁ hv₂ => ?_, fun hd_eq => ?_⟩
  · subst hd_eq
    have a1 : (1 : ℤ) ≤ (v₁ : ℤ) - 2 := by linarith [show (3 : ℤ) ≤ v₁ by exact_mod_cast hv₁]
    have a2 : (1 : ℤ) ≤ (v₂ : ℤ) - 2 := by linarith [show (3 : ℤ) ≤ v₂ by exact_mod_cast hv₂]
    have h1 : (1 : ℤ) ≤ ((v₁ : ℤ) - 2) * ((v₂ : ℤ) - 2) := by nlinarith
    exact_mod_cast (by zify; nlinarith : ((2 * (v₁ + v₂) : ℕ) : ℤ) ≤ ((v₁ * v₂ + 3 : ℕ) : ℤ))
  · subst hd_eq; linarith

/-- **`#013` `WaveShearQuotientWitness` Universal Quadratic-Cofactor Bridge:** -/
theorem waveShear_quadratic_cofactor_bound (W : WaveShearQuotientWitness) {v₁ v₂ : ℕ}
    (hu : W.u_cof = v₁ * v₂) (hd1 : W.d ≤ v₁) (hd2 : W.d ≤ v₂) :
    W.d * (v₁ + v₂) ≤ W.u_cof + W.d ^ 2 ∧ (W.isZeroFiberHit → W.cardinal = W.d * (v₁ * v₂)) :=
  ⟨hu ▸ (universal_quadratic_cofactor_linear_bounds hd1 hd2).1, fun hz => by rw [hz.2, hu]⟩

end

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.TwinPolignacCofactorAndCrossOrderingBridge

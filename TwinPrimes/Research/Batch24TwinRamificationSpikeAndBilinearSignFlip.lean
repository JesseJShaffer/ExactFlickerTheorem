module

public import TwinPrimes.Research.Batch23TwinSharpPhaseFloorBilateralChannelsAndStridePerm

set_option autoImplicit false

namespace ExactFlickerTheorem.TwinPrimes.Research.Batch24TwinRamificationSpikeAndBilinearSignFlip

open scoped BigOperators
open ExactFlickerTheorem.Topologies.CoordinateGridTopology
open ExactFlickerTheorem.Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard
open ExactFlickerTheorem.Topologies.Domains.PvenDomains
open ExactFlickerTheorem.Operations.OMC.QuotientWaveShearCRT
open ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet
open ExactFlickerTheorem.TwinPrimes.Research.Batch23TwinSharpPhaseFloorBilateralChannelsAndStridePerm

@[expose] public section

/-! # `R24` — Batch 24 Twin Ramification Spike & Bilinear Sign-Flip Law (Pure Discrete `LAW-4`) -/

-- ============================================================================
-- SECTION 1: `p`-ROUGH RESIDUE SET, RAMIFICATION PROFILE & NORMALIZED RATIO
-- ============================================================================

/-- `p`-rough twin residue set `{a ∈ ZMod p | a ≠ 0 ∧ a ≠ -2}`. -/
def pRoughSet (p : ℕ) [NeZero p] : Finset (ZMod p) :=
  Finset.univ.filter (fun a => a ≠ 0 ∧ a ≠ -2)

/-- Compatibility alias for `pRoughSet`. -/
abbrev roughCarrierZMod (p : ℕ) [NeZero p] : Finset (ZMod p) := pRoughSet p

/-- Twin ramification profile `ramProfile p t = |{a ∈ pRoughSet p | a + t ∈ pRoughSet p}|`. -/
def ramProfile (p : ℕ) [NeZero p] (t : ZMod p) : ℤ :=
  ((pRoughSet p).filter (fun a => a + t ∈ pRoughSet p)).card

/-- Normalized squared ramification coefficient `((p - 1) * (6p - 16)) / (p - 2)^4`. -/
def sigmaRamSqQ (p : ℚ) : ℚ :=
  ((p - 1) * (6 * p - 16)) / (p - 2) ^ 4

/-- Compatibility alias for `sigmaRamSqQ`. -/
abbrev sigmaRamSq (p : ℚ) : ℚ := sigmaRamSqQ p

private lemma zmod_two_ne_zero {p : ℕ} [NeZero p] (hp5 : 5 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h2_cast : (2 : ZMod p) = ((2 : ℕ) : ZMod p) := by push_cast; rfl
  rw [h2_cast, ZMod.natCast_eq_zero_iff] at h
  have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) h
  linarith

private lemma zmod_four_ne_zero {p : ℕ} [NeZero p] (hp5 : 5 ≤ p) : (4 : ZMod p) ≠ 0 := by
  intro h
  have h4_cast : (4 : ZMod p) = ((4 : ℕ) : ZMod p) := by push_cast; rfl
  rw [h4_cast, ZMod.natCast_eq_zero_iff] at h
  have hle : p ≤ 4 := Nat.le_of_dvd (by norm_num) h
  linarith

private lemma zmod_univ_sdiff_card {p : ℕ} [NeZero p] (S : Finset (ZMod p)) :
    ((Finset.univ \ S : Finset (ZMod p)).card : ℤ) = (p : ℤ) - (S.card : ℤ) := by
  have hsub : S ⊆ (Finset.univ : Finset (ZMod p)) := Finset.subset_univ S
  have huniv : (Finset.univ : Finset (ZMod p)).card = p := by
    rw [Finset.card_univ, ZMod.card]
  have hle : S.card ≤ p := (Finset.card_le_card hsub).trans_eq huniv
  rw [Finset.card_sdiff_of_subset hsub, huniv, Nat.cast_sub hle]

private lemma ramProfile_eq_sdiff (p : ℕ) [NeZero p] (t : ZMod p) :
    ramProfile p t = ((Finset.univ \ ({0, -2, -t, -2 - t} : Finset (ZMod p))).card : ℤ) := by
  unfold ramProfile
  refine congrArg (fun S : Finset (ZMod p) => (S.card : ℤ)) ?_
  ext a
  have h1 : a + t = 0 ↔ a = -t :=
    ⟨fun h => calc a = a + t - t := by ring
       _ = 0 - t := by rw [h]
       _ = -t := by ring,
     fun h => by rw [h]; ring⟩
  have h2 : a + t = -2 ↔ a = -2 - t :=
    ⟨fun h => calc a = a + t - t := by ring
       _ = -2 - t := by rw [h],
     fun h => by rw [h]; ring⟩
  have h1n : a + t ≠ 0 ↔ a ≠ -t := not_congr h1
  have h2n : a + t ≠ -2 ↔ a ≠ -2 - t := not_congr h2
  simp only [Finset.mem_filter, pRoughSet, Finset.mem_univ, true_and,
    Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
  rw [h1n, h2n]
  exact ⟨fun ⟨⟨h0, hm2⟩, hmt, hm2t⟩ => ⟨h0, hm2, hmt, hm2t⟩,
    fun ⟨h0, hm2, hmt, hm2t⟩ => ⟨⟨h0, hm2⟩, hmt, hm2t⟩⟩

-- ============================================================================
-- SECTION 2: EXACT RAMIFICATION PROFILE, SUM & SCALED VARIANCE (`6p - 16`)
-- ============================================================================

/-- **Exact `p`-Rough Ramification Profile, Sum, Scaled Variance (`6p - 16`) & Normalized Ratio (`R24.1`).** -/
theorem twin_pRough_ramification_profile_exact (p : ℕ) [NeZero p] (hp5 : 5 ≤ p) :
    ramProfile p 0 = (p : ℤ) - 2 ∧
    ramProfile p 2 = (p : ℤ) - 3 ∧
    ramProfile p (-2) = (p : ℤ) - 3 ∧
    (∀ t : ZMod p, t ≠ 0 → t ≠ 2 → t ≠ -2 → ramProfile p t = (p : ℤ) - 4) ∧
    (∑ t : ZMod p, ramProfile p t = ((p : ℤ) - 2) ^ 2) ∧
    (∑ t : ZMod p, ramProfile p t ^ 2 =
      ((p : ℤ) - 2) ^ 2 + 2 * ((p : ℤ) - 3) ^ 2 + ((p : ℤ) - 3) * ((p : ℤ) - 4) ^ 2) ∧
    phaseScaledVarZMod p (ramProfile p) = 6 * (p : ℤ) - 16 ∧
    ((p : ℚ) - 1) * (phaseScaledVarZMod p (ramProfile p) : ℚ) /
      (∑ t : ZMod p, ramProfile p t : ℚ) ^ 2 = sigmaRamSqQ (p : ℚ) := by
  have h2 : (2 : ZMod p) ≠ 0 := zmod_two_ne_zero hp5
  have hm2 : (-2 : ZMod p) ≠ 0 := neg_ne_zero.mpr h2
  have h0m2 : (0 : ZMod p) ≠ -2 := hm2.symm
  have h4 : (4 : ZMod p) ≠ 0 := zmod_four_ne_zero hp5
  have h2m2 : (2 : ZMod p) ≠ -2 := fun h => h4 (by
    calc (4 : ZMod p) = 2 + 2 := by ring
      _ = -2 + 2 := congrArg (· + 2) h
      _ = 0 := by ring)
  have h0 : ramProfile p 0 = (p : ℤ) - 2 := by
    have hs : ({0, -2, -(0 : ZMod p), -2 - 0} : Finset (ZMod p)) = {0, -2} := by
      ext a; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inl (by ring)
        · exact Or.inr (by ring)
      · rintro (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
    rw [ramProfile_eq_sdiff, zmod_univ_sdiff_card, hs, Finset.card_pair h0m2]
    norm_num
  have hp2 : ramProfile p 2 = (p : ℤ) - 3 := by
    have hs : ({0, -2, -(2 : ZMod p), -2 - 2} : Finset (ZMod p)) = {0, -2, -4} := by
      ext a; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (by ring))
      · rintro (rfl | rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr (by ring)))
    have h0m4 : (0 : ZMod p) ≠ -4 := fun h => h4 (by
      calc (4 : ZMod p) = -(-4 : ZMod p) := by ring
        _ = -0 := by rw [← h]
        _ = 0 := by ring)
    have hm2m4 : (-2 : ZMod p) ≠ -4 := fun h => h2 (by
      calc (2 : ZMod p) = (-2) - (-4) := by ring
        _ = (-4) - (-4) := by rw [h]
        _ = 0 := by ring)
    have hc : ({0, -2, -4} : Finset (ZMod p)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h0m2, h0m4]), Finset.card_pair hm2m4]
    rw [ramProfile_eq_sdiff, zmod_univ_sdiff_card, hs, hc]
    norm_num
  have hm2_prof : ramProfile p (-2) = (p : ℤ) - 3 := by
    have hs : ({0, -2, -(-2 : ZMod p), -2 - (-2)} : Finset (ZMod p)) = {0, -2, 2} := by
      ext a; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (by ring))
        · exact Or.inl (by ring)
      · rintro (rfl | rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl (by ring)))
    have hc : ({0, -2, 2} : Finset (ZMod p)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h0m2, h2.symm]), Finset.card_pair h2m2.symm]
    rw [ramProfile_eq_sdiff, zmod_univ_sdiff_card, hs, hc]
    norm_num
  have hgen : ∀ t : ZMod p, t ≠ 0 → t ≠ 2 → t ≠ -2 → ramProfile p t = (p : ℤ) - 4 := by
    intro t ht0 ht2 htm2
    have h0_mt : (0 : ZMod p) ≠ -t := fun h => ht0 (by
      calc t = -(-t) := by ring
        _ = -0 := by rw [← h]
        _ = 0 := by ring)
    have h0_m2t : (0 : ZMod p) ≠ -2 - t := fun h => htm2 (by
      calc t = -((-2 - t) + 2) := by ring
        _ = -(0 + 2) := by rw [← h]
        _ = -2 := by ring)
    have hm2_mt : (-2 : ZMod p) ≠ -t := fun h => ht2 (by
      calc t = -(-t) := by ring
        _ = -(-2) := by rw [← h]
        _ = 2 := by ring)
    have hm2_m2t : (-2 : ZMod p) ≠ -2 - t := fun h => ht0 (by
      calc t = (-2) - (-2 - t) := by ring
        _ = (-2) - (-2) := by rw [← h]
        _ = 0 := by ring)
    have hmt_m2t : (-t : ZMod p) ≠ -2 - t := fun h => h2 (by
      calc (2 : ZMod p) = (-t) - (-2 - t) := by ring
        _ = (-2 - t) - (-2 - t) := by rw [h]
        _ = 0 := by ring)
    have hc : ({0, -2, -t, -2 - t} : Finset (ZMod p)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [h0m2, h0_mt, h0_m2t]),
        Finset.card_insert_of_notMem (by simp [hm2_mt, hm2_m2t]),
        Finset.card_pair hmt_m2t]
    rw [ramProfile_eq_sdiff, zmod_univ_sdiff_card, hc]
    norm_num
  let U : Finset (ZMod p) := (((Finset.univ : Finset (ZMod p)).erase 0).erase 2).erase (-2)
  have h2_mem : (2 : ZMod p) ∈ (Finset.univ : Finset (ZMod p)).erase 0 :=
    Finset.mem_erase.mpr ⟨h2, Finset.mem_univ _⟩
  have hm2_mem : (-2 : ZMod p) ∈ ((Finset.univ : Finset (ZMod p)).erase 0).erase 2 :=
    Finset.mem_erase.mpr ⟨h2m2.symm, Finset.mem_erase.mpr ⟨hm2, Finset.mem_univ _⟩⟩
  have hsum_split : ∀ g : ZMod p → ℤ,
      (∑ t : ZMod p, g t) = g 0 + g 2 + g (-2) + ∑ t ∈ U, g t := fun g => by
    rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ 0),
      ← Finset.add_sum_erase ((Finset.univ : Finset (ZMod p)).erase 0) g h2_mem,
      ← Finset.add_sum_erase (((Finset.univ : Finset (ZMod p)).erase 0).erase 2) g hm2_mem]
    dsimp only [U]; ring
  have hU_card : (U.card : ℤ) = (p : ℤ) - 3 := by
    have hc : U.card = p - 3 := by
      dsimp only [U]
      rw [Finset.card_erase_of_mem hm2_mem, Finset.card_erase_of_mem h2_mem,
        Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card]
      exact (congrArg (· - 1) (Nat.sub_sub p 1 1)).trans (Nat.sub_sub p (1 + 1) 1)
    rw [hc, Nat.cast_sub (by linarith)]
    norm_num
  have hsum_U : ∑ t ∈ U, ramProfile p t = ((p : ℤ) - 3) * ((p : ℤ) - 4) := by
    have hcongr : ∑ t ∈ U, ramProfile p t = ∑ _t ∈ U, ((p : ℤ) - 4) :=
      Finset.sum_congr rfl fun t ht => by
        simp only [U, Finset.mem_erase, Finset.mem_univ, and_true] at ht
        exact hgen t ht.2.2 ht.2.1 ht.1
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, hU_card]
  have hsumsq_U : ∑ t ∈ U, (ramProfile p t) ^ 2 = ((p : ℤ) - 3) * ((p : ℤ) - 4) ^ 2 := by
    have hcongr : ∑ t ∈ U, (ramProfile p t) ^ 2 = ∑ _t ∈ U, ((p : ℤ) - 4) ^ 2 :=
      Finset.sum_congr rfl fun t ht => by
        simp only [U, Finset.mem_erase, Finset.mem_univ, and_true] at ht
        rw [hgen t ht.2.2 ht.2.1 ht.1]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, hU_card]
  have hsum_all : ∑ t : ZMod p, ramProfile p t = ((p : ℤ) - 2) ^ 2 := by
    rw [hsum_split (ramProfile p), h0, hp2, hm2_prof, hsum_U]; ring
  have hsumsq : ∑ t : ZMod p, ramProfile p t ^ 2 =
      ((p : ℤ) - 2) ^ 2 + 2 * ((p : ℤ) - 3) ^ 2 + ((p : ℤ) - 3) * ((p : ℤ) - 4) ^ 2 := by
    rw [hsum_split (fun t => ramProfile p t ^ 2), h0, hp2, hm2_prof, hsumsq_U]; ring
  have hvar : phaseScaledVarZMod p (ramProfile p) = 6 * (p : ℤ) - 16 := by
    unfold phaseScaledVarZMod
    rw [hsumsq, hsum_all]
    ring
  have hsigma : ((p : ℚ) - 1) * (phaseScaledVarZMod p (ramProfile p) : ℚ) /
      (∑ t : ZMod p, ramProfile p t : ℚ) ^ 2 = sigmaRamSqQ (p : ℚ) := by
    have hsumQ : (∑ t : ZMod p, ramProfile p t : ℚ) = ((p : ℚ) - 2) ^ 2 := by
      exact_mod_cast hsum_all
    have hvarQ : (phaseScaledVarZMod p (ramProfile p) : ℚ) = 6 * (p : ℚ) - 16 := by
      exact_mod_cast hvar
    have hp2_ne : (p : ℚ) - 2 ≠ 0 := by
      have hpq : (5 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp5
      linarith
    rw [hsumQ, hvarQ]
    unfold sigmaRamSqQ
    field_simp [hp2_ne]
  exact ⟨h0, hp2, hm2_prof, hgen, hsum_all, hsumsq, hvar, hsigma⟩

-- ============================================================================
-- SECTION 3: NORMALIZED RAMIFICATION CERTIFICATE & `p=13` VS `p=37` DICHOTOMY
-- ============================================================================

/-- **Normalized Ramification Certificate & Exact `p = 13` vs `p = 37` Dichotomy (`R24.2`).** -/
theorem twin_ramification_normalized_cert_and_p13_vs_p37_dichotomy :
    (∀ (p s V L : ℕ), 1 ≤ p →
      (L < ceilDivNat (s - Nat.sqrt ((p - 1) * V)) p ↔
        (p * L < s ∧ (p - 1) * V < (s - p * L) ^ 2))) ∧
    (∀ (p : ℕ) (s V : ℚ) (L : ℕ), 1 ≤ p → 0 < s → (0 : ℚ) ≤ V →
      (((p : ℚ) * (L : ℚ) < s ∧ ((p : ℚ) - 1) * V < (s - (p : ℚ) * (L : ℚ)) ^ 2) ↔
        ((p : ℚ) * (L : ℚ) / s < 1 ∧
          ((p : ℚ) - 1) * V / s ^ 2 < ((1 : ℚ) - (p : ℚ) * (L : ℚ) / s) ^ 2))) ∧
    (∀ (p s V L : ℕ), 1 ≤ p → 0 < s →
      (L < ceilDivNat (s - Nat.sqrt ((p - 1) * V)) p ↔
        ((p * L : ℚ) / (s : ℚ) < 1 ∧
          ((p - 1 : ℚ) * (V : ℚ)) / (s : ℚ) ^ 2 <
            ((1 : ℚ) - (p * L : ℚ) / (s : ℚ)) ^ 2))) ∧
    (sigmaRamSqQ 13 = 744 / 14641 ∧ (225 / 1000 : ℚ) ^ 2 < sigmaRamSqQ 13) ∧
    (sigmaRamSqQ 37 = 7416 / 1500625 ∧ sigmaRamSqQ 37 < (71 / 1000 : ℚ) ^ 2) ∧
    (sigmaRamSqQ 37 < sigmaRamSqQ 13 ∧
      (323 / 1000 : ℚ) < 1 - (11 / 13 : ℚ) * (1 - 225 / 1000) ∧
      (1 - (13 / 11 : ℚ) * (1 - 323 / 1000)) ^ 2 < sigmaRamSqQ 13 ∧
      1 - (35 / 37 : ℚ) * (1 - 71 / 1000) < (323 / 1000 : ℚ) ∧
      sigmaRamSqQ 37 < (1 - (37 / 35 : ℚ) * (1 - 323 / 1000)) ^ 2) := by
  have hnat := twin_sharp_integer_cauchySchwarz_phaseFloor_and_strictSurplus_iff.2.1
  have hrat : ∀ (p : ℕ) (s V : ℚ) (L : ℕ), 1 ≤ p → 0 < s → (0 : ℚ) ≤ V →
      (((p : ℚ) * (L : ℚ) < s ∧ ((p : ℚ) - 1) * V < (s - (p : ℚ) * (L : ℚ)) ^ 2) ↔
        ((p : ℚ) * (L : ℚ) / s < 1 ∧
          ((p : ℚ) - 1) * V / s ^ 2 < ((1 : ℚ) - (p : ℚ) * (L : ℚ) / s) ^ 2)) := by
    intro p s V L _ hs _
    have hs_ne : s ≠ 0 := ne_of_gt hs
    have hs2_pos : (0 : ℚ) < s ^ 2 := sq_pos_of_pos hs
    have hlt1 : (p : ℚ) * (L : ℚ) < s ↔ (p : ℚ) * (L : ℚ) / s < 1 := by
      rw [div_lt_iff₀ hs, one_mul]
    have hsq_eq : ((1 : ℚ) - (p : ℚ) * (L : ℚ) / s) ^ 2 =
        (s - (p : ℚ) * (L : ℚ)) ^ 2 / s ^ 2 := by
      field_simp [hs_ne]
    have hcancel : (s - (p : ℚ) * (L : ℚ)) ^ 2 / s ^ 2 * s ^ 2 =
        (s - (p : ℚ) * (L : ℚ)) ^ 2 := by
      field_simp [hs_ne]
    have hlt2 : ((p : ℚ) - 1) * V < (s - (p : ℚ) * (L : ℚ)) ^ 2 ↔
        ((p : ℚ) - 1) * V / s ^ 2 < ((1 : ℚ) - (p : ℚ) * (L : ℚ) / s) ^ 2 := by
      rw [hsq_eq, div_lt_iff₀ hs2_pos, hcancel]
    exact and_congr hlt1 hlt2
  refine ⟨hnat, hrat, fun p s V L hp hs => ?_, by norm_num [sigmaRamSqQ],
    by norm_num [sigmaRamSqQ], by norm_num [sigmaRamSqQ]⟩
  rw [hnat p s V L hp]
  have hcast_iff : (p * L < s ∧ (p - 1) * V < (s - p * L) ^ 2) ↔
      ((p : ℚ) * (L : ℚ) < (s : ℚ) ∧
        ((p : ℚ) - 1) * (V : ℚ) < ((s : ℚ) - (p : ℚ) * (L : ℚ)) ^ 2) := by
    constructor
    · rintro ⟨h1, h2⟩
      have hp_cast : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := by rw [Nat.cast_sub hp]; norm_num
      have hs_cast : ((s - p * L : ℕ) : ℚ) = (s : ℚ) - (p : ℚ) * (L : ℚ) := by
        rw [Nat.cast_sub (Nat.le_of_lt h1)]; push_cast; rfl
      have h1q : (p : ℚ) * (L : ℚ) < (s : ℚ) := by exact_mod_cast h1
      have h2q : (((p - 1) * V : ℕ) : ℚ) < (((s - p * L) ^ 2 : ℕ) : ℚ) := by exact_mod_cast h2
      rw [Nat.cast_mul, hp_cast, Nat.cast_pow, hs_cast] at h2q
      exact ⟨h1q, h2q⟩
    · rintro ⟨h1q, h2q⟩
      have h1 : p * L < s := by exact_mod_cast h1q
      have hp_cast : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := by rw [Nat.cast_sub hp]; norm_num
      have hs_cast : ((s - p * L : ℕ) : ℚ) = (s : ℚ) - (p : ℚ) * (L : ℚ) := by
        rw [Nat.cast_sub (Nat.le_of_lt h1)]; push_cast; rfl
      have h2q' : (((p - 1) * V : ℕ) : ℚ) < (((s - p * L) ^ 2 : ℕ) : ℚ) := by
        rw [Nat.cast_mul, hp_cast, Nat.cast_pow, hs_cast]; exact h2q
      exact ⟨h1, by exact_mod_cast h2q'⟩
  have hsq : (0 : ℚ) < (s : ℚ) := by exact_mod_cast hs
  have hVq : (0 : ℚ) ≤ (V : ℚ) := Nat.cast_nonneg V
  have hr := hrat p (s : ℚ) (V : ℚ) L hp hsq hVq
  simpa only [Nat.cast_mul] using hcast_iff.trans hr

-- ============================================================================
-- SECTION 4: BILINEAR RANK-1 POOLING VS ANTI-CORRELATION SIGN-FLIP LAW
-- ============================================================================

/-- **Bilinear Rank-1 Pooling vs Anti-Correlation Sign-Flip Law (`R24.3`).** -/
theorem twin_bilinear_rank1_pool_vs_anticorr_signFlip_law :
    (∀ (p : ℕ) [NeZero p] (N ε : ZMod p → ℤ) (a b c d : ℤ),
      phaseVarBilinearZMod p (fun i => a * N i + b * ε i) (fun i => c * N i + d * ε i) =
        a * c * phaseScaledVarZMod p N +
        (a * d + b * c) * phaseVarBilinearZMod p N ε +
        b * d * phaseScaledVarZMod p ε) ∧
    (∀ (p : ℕ) [NeZero p] (N ε : ZMod p → ℤ) (αn D ρn : ℤ),
      phaseVarBilinearZMod p N ε = 0 →
      phaseVarBilinearZMod p (fun i => αn * N i + D * ε i)
          (fun i => ρn * (D - αn) * N i - ρn * D * ε i) =
        αn * ρn * (D - αn) * phaseScaledVarZMod p N -
          ρn * D ^ 2 * phaseScaledVarZMod p ε) ∧
    (∀ (p : ℕ) [NeZero p] (N ε : ZMod p → ℤ) (αn D ρn : ℤ),
      phaseVarBilinearZMod p N ε = 0 →
      phaseScaledVarZMod p N = 0 → 0 < ρn → D ≠ 0 → 0 < phaseScaledVarZMod p ε →
      phaseVarBilinearZMod p (fun i => αn * N i + D * ε i)
        (fun i => ρn * (D - αn) * N i - ρn * D * ε i) < 0) ∧
    (∀ (p : ℕ) [NeZero p] (N ε : ZMod p → ℤ) (αn D ρn : ℤ),
      phaseVarBilinearZMod p N ε = 0 →
      0 < ρn → D ^ 2 * phaseScaledVarZMod p ε < αn * (D - αn) * phaseScaledVarZMod p N →
      0 < phaseVarBilinearZMod p (fun i => αn * N i + D * ε i)
        (fun i => ρn * (D - αn) * N i - ρn * D * ε i)) ∧
    (∀ (p : ℕ) [NeZero p] (N ε : ZMod p → ℤ) (α ρ : ℚ),
      phaseVarBilinearZMod p N ε = 0 →
      let xQ : ZMod p → ℚ := fun i => α * (N i : ℚ) + (ε i : ℚ)
      let zQ : ZMod p → ℚ := fun i => ρ * (1 - α) * (N i : ℚ) - ρ * (ε i : ℚ)
      let B_Q : ℚ := (p : ℚ) * (∑ i : ZMod p, xQ i * zQ i) -
        (∑ i : ZMod p, xQ i) * (∑ i : ZMod p, zQ i)
      B_Q = α * ρ * (1 - α) * (phaseScaledVarZMod p N : ℚ) -
        ρ * (phaseScaledVarZMod p ε : ℚ) ∧
      (phaseScaledVarZMod p N = 0 → 0 < ρ → 0 < phaseScaledVarZMod p ε → B_Q < 0) ∧
      (0 < ρ → (phaseScaledVarZMod p ε : ℚ) < α * (1 - α) * (phaseScaledVarZMod p N : ℚ) →
        0 < B_Q)) ∧
    (∀ (p : ℕ) [NeZero p] (a b c : ℤ) (N ε : ZMod p → ℤ),
      phaseVarBilinearZMod p (fun i => a * N i + ε i) (fun i => b * N i - c * ε i) =
        a * b * phaseScaledVarZMod p N - c * phaseScaledVarZMod p ε +
          (b - a * c) * phaseVarBilinearZMod p N ε) ∧
    (∀ (p : ℕ) [NeZero p] (a b c : ℤ) (N ε : ZMod p → ℤ),
      phaseScaledVarZMod p N = 0 → phaseVarBilinearZMod p N ε = 0 →
      0 < c → 0 < phaseScaledVarZMod p ε →
      phaseVarBilinearZMod p (fun i => a * N i + ε i) (fun i => b * N i - c * ε i) < 0) ∧
    (∀ (p : ℕ) [NeZero p] (a b c : ℤ) (N ε : ZMod p → ℤ),
      phaseVarBilinearZMod p N ε = 0 →
      c * phaseScaledVarZMod p ε < a * b * phaseScaledVarZMod p N →
      0 < phaseVarBilinearZMod p (fun i => a * N i + ε i) (fun i => b * N i - c * ε i)) := by
  have hZ_exp : ∀ (p : ℕ) [NeZero p] (N ε : ZMod p → ℤ) (a b c d : ℤ),
      phaseVarBilinearZMod p (fun i => a * N i + b * ε i) (fun i => c * N i + d * ε i) =
        a * c * phaseScaledVarZMod p N +
        (a * d + b * c) * phaseVarBilinearZMod p N ε +
        b * d * phaseScaledVarZMod p ε := by
    intro p _ N ε a b c d
    unfold phaseVarBilinearZMod phaseScaledVarZMod
    have hsum1 : ∑ i : ZMod p, (a * N i + b * ε i) =
        a * (∑ i : ZMod p, N i) + b * (∑ i : ZMod p, ε i) := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsum2 : ∑ i : ZMod p, (c * N i + d * ε i) =
        c * (∑ i : ZMod p, N i) + d * (∑ i : ZMod p, ε i) := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hprod : ∑ i : ZMod p, (a * N i + b * ε i) * (c * N i + d * ε i) =
        a * c * (∑ i : ZMod p, N i ^ 2) +
        (a * d + b * c) * (∑ i : ZMod p, N i * ε i) +
        b * d * (∑ i : ZMod p, ε i ^ 2) := by
      have hpt : (fun i : ZMod p => (a * N i + b * ε i) * (c * N i + d * ε i)) =
          (fun i : ZMod p =>
            a * c * (N i ^ 2) + (a * d + b * c) * (N i * ε i) + b * d * (ε i ^ 2)) :=
        funext fun i => by ring
      rw [hpt]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsum1, hsum2, hprod]
    ring
  have hZ_spec : ∀ (p : ℕ) [NeZero p] (N ε : ZMod p → ℤ) (αn D ρn : ℤ),
      phaseVarBilinearZMod p N ε = 0 →
      phaseVarBilinearZMod p (fun i => αn * N i + D * ε i)
          (fun i => ρn * (D - αn) * N i - ρn * D * ε i) =
        αn * ρn * (D - αn) * phaseScaledVarZMod p N -
          ρn * D ^ 2 * phaseScaledVarZMod p ε := by
    intro p _ N ε αn D ρn horth
    have heq : (fun i : ZMod p => ρn * (D - αn) * N i - ρn * D * ε i) =
        (fun i : ZMod p => (ρn * (D - αn)) * N i + (-(ρn * D)) * ε i) :=
      funext fun i => by ring
    rw [heq, hZ_exp p N ε αn D (ρn * (D - αn)) (-(ρn * D)), horth]
    ring
  have hZ_3param : ∀ (p : ℕ) [NeZero p] (a b c : ℤ) (N ε : ZMod p → ℤ),
      phaseVarBilinearZMod p (fun i => a * N i + ε i) (fun i => b * N i - c * ε i) =
        a * b * phaseScaledVarZMod p N - c * phaseScaledVarZMod p ε +
          (b - a * c) * phaseVarBilinearZMod p N ε := by
    intro p _ a b c N ε
    have heq1 : (fun i : ZMod p => a * N i + ε i) = (fun i => a * N i + 1 * ε i) :=
      funext fun i => by ring
    have heq2 : (fun i : ZMod p => b * N i - c * ε i) = (fun i => b * N i + (-c) * ε i) :=
      funext fun i => by ring
    rw [heq1, heq2, hZ_exp p N ε a 1 b (-c)]
    ring
  refine ⟨hZ_exp, hZ_spec, ?_, ?_, ?_, hZ_3param, ?_, ?_⟩
  · intro p _ N ε αn D ρn horth hVN0 hρ hD hVε
    rw [hZ_spec p N ε αn D ρn horth, hVN0, mul_zero, zero_sub]
    have hD2 : 0 < D ^ 2 := by
      rcases lt_or_gt_of_ne hD with hneg | hpos <;> nlinarith
    have hpos : 0 < ρn * D ^ 2 * phaseScaledVarZMod p ε := mul_pos (mul_pos hρ hD2) hVε
    linarith
  · intro p _ N ε αn D ρn horth hρ hgap
    rw [hZ_spec p N ε αn D ρn horth]
    nlinarith
  · intro p _ N ε α ρ horth xQ zQ B_Q
    have hx_sum : ∑ i : ZMod p, xQ i =
        α * (∑ i : ZMod p, (N i : ℚ)) + (∑ i : ZMod p, (ε i : ℚ)) := by
      simp only [xQ, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hz_sum : ∑ i : ZMod p, zQ i =
        ρ * (1 - α) * (∑ i : ZMod p, (N i : ℚ)) - ρ * (∑ i : ZMod p, (ε i : ℚ)) := by
      simp only [zQ, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hxz_sum : ∑ i : ZMod p, xQ i * zQ i =
        α * ρ * (1 - α) * (∑ i : ZMod p, (N i : ℚ) ^ 2) +
        ((1 - α) - α) * ρ * (∑ i : ZMod p, (N i : ℚ) * (ε i : ℚ)) -
        ρ * (∑ i : ZMod p, (ε i : ℚ) ^ 2) := by
      have hpt : (fun i : ZMod p => xQ i * zQ i) =
          (fun i : ZMod p =>
            (α * ρ * (1 - α) * ((N i : ℚ) ^ 2) +
              ((1 - α) - α) * ρ * ((N i : ℚ) * (ε i : ℚ))) -
            ρ * ((ε i : ℚ) ^ 2)) :=
        funext fun i => by dsimp only [xQ, zQ]; ring
      rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    have hB0 : (p : ℚ) * (∑ i : ZMod p, (N i : ℚ) * (ε i : ℚ)) -
        (∑ i : ZMod p, (N i : ℚ)) * (∑ i : ZMod p, (ε i : ℚ)) = 0 := by
      unfold phaseVarBilinearZMod at horth
      exact_mod_cast horth
    have hVN_cast : (phaseScaledVarZMod p N : ℚ) =
        (p : ℚ) * (∑ i : ZMod p, (N i : ℚ) ^ 2) - (∑ i : ZMod p, (N i : ℚ)) ^ 2 := by
      unfold phaseScaledVarZMod; push_cast; rfl
    have hVε_cast : (phaseScaledVarZMod p ε : ℚ) =
        (p : ℚ) * (∑ i : ZMod p, (ε i : ℚ) ^ 2) - (∑ i : ZMod p, (ε i : ℚ)) ^ 2 := by
      unfold phaseScaledVarZMod; push_cast; rfl
    have hBQ_eq : B_Q = α * ρ * (1 - α) * (phaseScaledVarZMod p N : ℚ) -
        ρ * (phaseScaledVarZMod p ε : ℚ) := by
      calc B_Q = (p : ℚ) * (∑ i : ZMod p, xQ i * zQ i) -
            (∑ i : ZMod p, xQ i) * (∑ i : ZMod p, zQ i) := rfl
        _ = α * ρ * (1 - α) * (phaseScaledVarZMod p N : ℚ) -
              ρ * (phaseScaledVarZMod p ε : ℚ) +
            ((1 - α) - α) * ρ *
              ((p : ℚ) * (∑ i : ZMod p, (N i : ℚ) * (ε i : ℚ)) -
                (∑ i : ZMod p, (N i : ℚ)) * (∑ i : ZMod p, (ε i : ℚ))) := by
          rw [hx_sum, hz_sum, hxz_sum, hVN_cast, hVε_cast]; ring
        _ = α * ρ * (1 - α) * (phaseScaledVarZMod p N : ℚ) -
              ρ * (phaseScaledVarZMod p ε : ℚ) := by
          rw [hB0]; ring
    refine ⟨hBQ_eq, ?_, ?_⟩
    · intro hVN0 hρ hVε
      have hVεq : (0 : ℚ) < (phaseScaledVarZMod p ε : ℚ) := by exact_mod_cast hVε
      rw [hBQ_eq, hVN0, Int.cast_zero, mul_zero, zero_sub]
      nlinarith
    · intro hρ hgap
      rw [hBQ_eq]
      nlinarith
  · intro p _ a b c N ε hVN hB hc hVε
    rw [hZ_3param p a b c N ε, hVN, hB, mul_zero, mul_zero, zero_sub, add_zero]
    have hcV : 0 < c * phaseScaledVarZMod p ε := mul_pos hc hVε
    linarith
  · intro p _ a b c N ε hB hgap
    rw [hZ_3param p a b c N ε, hB, mul_zero, add_zero]
    linarith

-- ============================================================================
-- SECTION 5: WAVE-GRID CARRIER LIFT (`#010`/`#013`/`#070`/`#064`) FOR `pRoughSet` & `ramProfile`
-- ============================================================================

private lemma zmod_pRoughSet_iff_not_dvd (p : ℕ) [NeZero p] (a : ℕ) :
    (a : ZMod p) ∈ pRoughSet p ↔ ¬ p ∣ a ∧ ¬ p ∣ (a + 2) := by
  simp only [pRoughSet, Finset.mem_filter, Finset.mem_univ, true_and]
  have h1 : (a : ZMod p) ≠ 0 ↔ ¬ p ∣ a := not_congr (ZMod.natCast_eq_zero_iff a p)
  have h2_eq : (a : ZMod p) = -2 ↔ ((a + 2 : ℕ) : ZMod p) = 0 := by
    constructor
    · intro h; push_cast; rw [h]; ring
    · intro h; push_cast at h
      calc (a : ZMod p) = ((a : ZMod p) + 2) - 2 := by ring
        _ = 0 - 2 := by rw [h]
        _ = -2 := by ring
  have h2 : (a : ZMod p) ≠ -2 ↔ ¬ p ∣ (a + 2) :=
    not_congr (h2_eq.trans (ZMod.natCast_eq_zero_iff (a + 2) p))
  rw [h1, h2]

/-- **Wave-Grid Carrier Lift of `pRoughSet p` and `ramProfile p` onto `#010`, `#013`, `#070`,
    and `#064` (`R24.4`).** -/
theorem twin_pRough_ramProfile_waveShearWitness_and_pairedAddress_lift :
    (∀ (p : ℕ) [NeZero p] (A a : ℕ), 1 ≤ A → 1 ≤ p →
      (∃ W_a W_b : WaveShearQuotientWitness,
        W_a.A = A ∧ W_a.d = p ∧ W_a.cardinal = a ∧
        W_b.A = A ∧ W_b.d = p ∧ W_b.cardinal = a + 2 ∧
        (((a : ZMod p) ∈ pRoughSet p) ↔ (¬ W_a.isZeroFiberHit ∧ ¬ W_b.isZeroFiberHit))) ∧
      (∀ (W_a W_b : WaveShearQuotientWitness),
        W_a.A = A → W_a.d = p → W_a.cardinal = a →
        W_b.A = A → W_b.d = p → W_b.cardinal = a + 2 →
        (((a : ZMod p) ∈ pRoughSet p) ↔ (¬ W_a.isZeroFiberHit ∧ ¬ W_b.isZeroFiberHit)) ∧
        A * W_a.t_wave + W_a.r_slot = p * W_a.u_cof + W_a.rem ∧
        A * W_b.t_wave + W_b.r_slot = p * W_b.u_cof + W_b.rem)) ∧
    (∀ (p : ℕ) [NeZero p] (hp : 1 ≤ p) (t_wave t_nat : ℕ),
      (∀ a ∈ Finset.Ico (p * t_wave) (p * (t_wave + 1)),
        (toGridCoord p hp a).t_wave = t_wave ∧
        p * (toGridCoord p hp a).t_wave + (toGridCoord p hp a).r_slot = a) ∧
      ((Finset.Ico (p * t_wave) (p * (t_wave + 1))).filter
        (fun a => ¬ p ∣ a ∧ ¬ p ∣ (a + 2))).card = (pRoughSet p).card ∧
      (((Finset.Ico (p * t_wave) (p * (t_wave + 1))).filter
        (fun a => ¬ p ∣ a ∧ ¬ p ∣ (a + 2) ∧ ¬ p ∣ (a + t_nat) ∧ ¬ p ∣ (a + t_nat + 2))).card : ℤ) =
        ramProfile p (t_nat : ZMod p) ∧
      (∀ (W₀ W₂ W_t W_t2 : WaveShearQuotientWitness) (a : ℕ),
        W₀.d = p → W₀.cardinal = a → W₂.d = p → W₂.cardinal = a + 2 →
        W_t.d = p → W_t.cardinal = a + t_nat → W_t2.d = p → W_t2.cardinal = a + t_nat + 2 →
        (((a : ZMod p) ∈ (pRoughSet p).filter (fun x => x + (t_nat : ZMod p) ∈ pRoughSet p)) ↔
          (¬ W₀.isZeroFiberHit ∧ ¬ W₂.isZeroFiberHit ∧
           ¬ W_t.isZeroFiberHit ∧ ¬ W_t2.isZeroFiberHit)))) ∧
    (∀ (A W a : ℕ), 1 ≤ A → 1 ≤ W → 2 ≤ a →
      let addr := mkPairedWaveShearAddress A W (a + 1) 1
      let s_lo := decodeFTDMSample A a
      let s_hi := decodeFTDMSample A (a + 2)
      Topologies.ModularTopologies.qrDecode W addr.lowerQR = a ∧
      Topologies.ModularTopologies.qrDecode W addr.upperQR = a + 2 ∧
      A * s_lo.waveQuot + s_lo.waveSlot = a ∧
      A * s_hi.waveQuot + s_hi.waveSlot = a + 2 ∧
      s_lo.lpfDivisor * s_lo.lpfCofactor = a ∧
      s_hi.lpfDivisor * s_hi.lpfCofactor = a + 2 ∧
      s_lo.gpfDivisor * s_lo.gpfCofactor = a ∧
      s_hi.gpfDivisor * s_hi.gpfCofactor = a + 2 ∧
      (a % 2 = 1 → s_lo.chi4 + s_hi.chi4 = 0) ∧
      (∀ (p : ℕ) [NeZero p], Nat.Prime p →
        (((a : ZMod p) ∈ pRoughSet p) ↔
          (¬ p ∣ (s_lo.lpfDivisor * s_lo.lpfCofactor) ∧
           ¬ p ∣ (s_hi.lpfDivisor * s_hi.lpfCofactor))) ∧
        (p < bilateralMinLPF a → (a : ZMod p) ∈ pRoughSet p) ∧
        ((a : ZMod p) ∈ pRoughSet p →
          s_lo.lpfDivisor ≠ p ∧ s_hi.lpfDivisor ≠ p ∧
          s_lo.gpfDivisor ≠ p ∧ s_hi.gpfDivisor ≠ p))) := by
  have hp0 : ∀ (p : ℕ) [NeZero p], (p : ZMod p) = 0 := fun p _ =>
    (ZMod.natCast_eq_zero_iff p p).mpr (dvd_refl p)
  refine ⟨fun p _ A a hA hp => ?_, fun p _ hp t_wave t_nat => ?_, fun A W a hA hW ha2 => ?_⟩
  · have hw_iff : ∀ (W_a W_b : WaveShearQuotientWitness),
        W_a.d = p → W_a.cardinal = a → W_b.d = p → W_b.cardinal = a + 2 →
        (((a : ZMod p) ∈ pRoughSet p) ↔ (¬ W_a.isZeroFiberHit ∧ ¬ W_b.isZeroFiberHit)) := by
      intro W_a W_b hda hca hdb hcb
      rw [zmod_pRoughSet_iff_not_dvd, zeroFiberHit_iff_dvd W_a, zeroFiberHit_iff_dvd W_b,
        hda, hca, hdb, hcb]
    refine ⟨?_, fun W_a W_b hAa hda hca hAb hdb hcb => ?_⟩
    · obtain ⟨W_a, hAa, hda, hca, _⟩ := mkWaveShearQuotientWitness A hA p hp a
      obtain ⟨W_b, hAb, hdb, hcb, _⟩ := mkWaveShearQuotientWitness A hA p hp (a + 2)
      exact ⟨W_a, W_b, hAa, hda, hca, hAb, hdb, hcb, hw_iff W_a W_b hda hca hdb hcb⟩
    · refine ⟨hw_iff W_a W_b hda hca hdb hcb, ?_, ?_⟩
      · have h := W_a.h_grid_eq; rwa [hAa, hda] at h
      · have h := W_b.h_grid_eq; rwa [hAb, hdb] at h
  · have hcoord : ∀ a ∈ Finset.Ico (p * t_wave) (p * (t_wave + 1)),
        (toGridCoord p hp a).t_wave = t_wave ∧
        p * (toGridCoord p hp a).t_wave + (toGridCoord p hp a).r_slot = a := by
      intro a ha
      obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp ha
      have hdiv_ge : t_wave ≤ a / p := (Nat.le_div_iff_mul_le hp).mpr (by rw [mul_comm]; exact hlo)
      have hdiv_lt : a / p < t_wave + 1 := (Nat.div_lt_iff_lt_mul hp).mpr (by rw [mul_comm]; exact hhi)
      have hdiv_eq : a / p = t_wave := by linarith
      exact ⟨hdiv_eq, Nat.div_add_mod a p⟩
    have hwave_bij : ∀ (Q : ℕ → Prop) [DecidablePred Q] (QZ : ZMod p → Prop) [DecidablePred QZ],
        (∀ a : ℕ, Q a ↔ QZ (a : ZMod p)) →
        ((Finset.Ico (p * t_wave) (p * (t_wave + 1))).filter Q).card =
          (Finset.univ.filter QZ).card := by
      intro Q _ QZ _ hiff
      refine Finset.card_bij (fun a _ => (a : ZMod p)) ?_ ?_ ?_
      · intro a ha
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff a).mp (Finset.mem_filter.mp ha).2⟩
      · intro a₁ ha₁ a₂ ha₂ heq
        have ha₁_ico := (Finset.mem_filter.mp ha₁).1
        have ha₂_ico := (Finset.mem_filter.mp ha₂).1
        have h1 := hcoord a₁ ha₁_ico
        have h2 := hcoord a₂ ha₂_ico
        have hr1 : a₁ % p = a₂ % p := by
          have hdm1 : ((p * t_wave + a₁ % p : ℕ) : ZMod p) = (a₁ : ZMod p) := by
            rw [← h1.1]
            change ((p * (a₁ / p) + a₁ % p : ℕ) : ZMod p) = (a₁ : ZMod p)
            rw [Nat.div_add_mod a₁ p]
          have hdm2 : ((p * t_wave + a₂ % p : ℕ) : ZMod p) = (a₂ : ZMod p) := by
            rw [← h2.1]
            change ((p * (a₂ / p) + a₂ % p : ℕ) : ZMod p) = (a₂ : ZMod p)
            rw [Nat.div_add_mod a₂ p]
          have hcast : ((a₁ % p : ℕ) : ZMod p) = ((a₂ % p : ℕ) : ZMod p) := by
            have hc1 : ((p * t_wave + a₁ % p : ℕ) : ZMod p) = ((a₁ % p : ℕ) : ZMod p) := by
              push_cast; rw [hp0 p, zero_mul, zero_add]
            have hc2 : ((p * t_wave + a₂ % p : ℕ) : ZMod p) = ((a₂ % p : ℕ) : ZMod p) := by
              push_cast; rw [hp0 p, zero_mul, zero_add]
            rw [← hc1, ← hc2, hdm1, hdm2, heq]
          have hv := congrArg ZMod.val hcast
          rwa [ZMod.val_natCast, ZMod.val_natCast,
            Nat.mod_eq_of_lt (Nat.mod_lt a₁ hp), Nat.mod_eq_of_lt (Nat.mod_lt a₂ hp)] at hv
        have hd1 : p * t_wave + a₁ % p = a₁ := by
          rw [← h1.1]; change p * (a₁ / p) + a₁ % p = a₁; exact Nat.div_add_mod a₁ p
        have hd2 : p * t_wave + a₂ % p = a₂ := by
          rw [← h2.1]; change p * (a₂ / p) + a₂ % p = a₂; exact Nat.div_add_mod a₂ p
        linarith
      · intro x hx
        refine ⟨p * t_wave + x.val, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by linarith, ?_⟩, ?_⟩, ?_⟩
        · have hv := ZMod.val_lt x
          have hexp : p * (t_wave + 1) = p * t_wave + p := by ring
          linarith
        · have hx_cast : ((p * t_wave + x.val : ℕ) : ZMod p) = x := by
            push_cast; rw [hp0 p, zero_mul, zero_add, ZMod.natCast_zmod_val]
          exact (hiff (p * t_wave + x.val)).mpr (by rw [hx_cast]; exact (Finset.mem_filter.mp hx).2)
        · push_cast; rw [hp0 p, zero_mul, zero_add, ZMod.natCast_zmod_val]
    have hcard_p : ((Finset.Ico (p * t_wave) (p * (t_wave + 1))).filter
        (fun a => ¬ p ∣ a ∧ ¬ p ∣ (a + 2))).card = (pRoughSet p).card :=
      hwave_bij (fun a => ¬ p ∣ a ∧ ¬ p ∣ (a + 2)) (fun x => x ≠ 0 ∧ x ≠ -2)
        (fun a => by simpa [pRoughSet] using (zmod_pRoughSet_iff_not_dvd p a).symm)
    have hiff_ram : ∀ a : ℕ, (¬ p ∣ a ∧ ¬ p ∣ (a + 2) ∧ ¬ p ∣ (a + t_nat) ∧ ¬ p ∣ (a + t_nat + 2)) ↔
        ((a : ZMod p) ∈ pRoughSet p ∧ (a : ZMod p) + (t_nat : ZMod p) ∈ pRoughSet p) := fun a => by
      have hcast : (a : ZMod p) + (t_nat : ZMod p) = ((a + t_nat : ℕ) : ZMod p) := by push_cast; rfl
      rw [hcast, zmod_pRoughSet_iff_not_dvd, zmod_pRoughSet_iff_not_dvd]; tauto
    have hcard_ram : ((Finset.Ico (p * t_wave) (p * (t_wave + 1))).filter
        (fun a => ¬ p ∣ a ∧ ¬ p ∣ (a + 2) ∧ ¬ p ∣ (a + t_nat) ∧ ¬ p ∣ (a + t_nat + 2))).card =
        ((pRoughSet p).filter (fun x => x + (t_nat : ZMod p) ∈ pRoughSet p)).card := by
      have heq := hwave_bij
        (fun a => ¬ p ∣ a ∧ ¬ p ∣ (a + 2) ∧ ¬ p ∣ (a + t_nat) ∧ ¬ p ∣ (a + t_nat + 2))
        (fun x => x ∈ pRoughSet p ∧ x + (t_nat : ZMod p) ∈ pRoughSet p) hiff_ram
      rw [heq]; congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hcoord, hcard_p, by unfold ramProfile; exact_mod_cast hcard_ram, ?_⟩
    intro W₀ W₂ W_t W_t2 a hd0 hc0 hd2 hc2 hdt hct hdt2 hct2
    simp only [Finset.mem_filter]
    rw [← hiff_ram a, zeroFiberHit_iff_dvd W₀, zeroFiberHit_iff_dvd W₂,
      zeroFiberHit_iff_dvd W_t, zeroFiberHit_iff_dvd W_t2, hd0, hc0, hd2, hc2, hdt, hct, hdt2, hct2]
  · dsimp only
    have hbr := twin_stridePerm_waveShearCarry_pairedAddress_and_chiralSample_bridge.2.2.2.1 A W a hA hW ha2
    dsimp only at hbr
    have hsnd_lo := decodeFTDMSample_reconstruct_and_rsc_sound (A := A) hA ha2
    have hsnd_hi := decodeFTDMSample_reconstruct_and_rsc_sound (A := A) hA (by linarith : 2 ≤ a + 2)
    refine ⟨hbr.1, hbr.2.1, hbr.2.2.1, hbr.2.2.2.1, hsnd_lo.2.2.1, hsnd_hi.2.2.1,
      hsnd_lo.2.2.2.1, hsnd_hi.2.2.2.1, fun ha_odd => (hbr.2.2.2.2.2 ha_odd).1, fun p _ hp_pr => ?_⟩
    have hlpf_lo_eq : (decodeFTDMSample A a).lpfDivisor * (decodeFTDMSample A a).lpfCofactor = a := hsnd_lo.2.2.1
    have hlpf_hi_eq : (decodeFTDMSample A (a + 2)).lpfDivisor * (decodeFTDMSample A (a + 2)).lpfCofactor = a + 2 := hsnd_hi.2.2.1
    have hrough_iff : ((a : ZMod p) ∈ pRoughSet p) ↔
        (¬ p ∣ ((decodeFTDMSample A a).lpfDivisor * (decodeFTDMSample A a).lpfCofactor) ∧
         ¬ p ∣ ((decodeFTDMSample A (a + 2)).lpfDivisor * (decodeFTDMSample A (a + 2)).lpfCofactor)) := by
      rw [hlpf_lo_eq, hlpf_hi_eq]; exact zmod_pRoughSet_iff_not_dvd p a
    refine ⟨hrough_iff, fun hlt => ?_, fun hmem => ?_⟩
    · rw [zmod_pRoughSet_iff_not_dvd]; constructor
      · intro hd
        have hle : bilateralMinLPF a ≤ p :=
          (min_le_left a.minFac (a + 2).minFac).trans (Nat.minFac_le_of_dvd hp_pr.two_le hd)
        linarith
      · intro hd
        have hle : bilateralMinLPF a ≤ p :=
          (min_le_right a.minFac (a + 2).minFac).trans (Nat.minFac_le_of_dvd hp_pr.two_le hd)
        linarith
    · rw [zmod_pRoughSet_iff_not_dvd] at hmem
      refine ⟨fun h => hmem.1 ⟨(decodeFTDMSample A a).lpfCofactor, by rw [← h, hlpf_lo_eq]⟩,
        fun h => hmem.2 ⟨(decodeFTDMSample A (a + 2)).lpfCofactor, by rw [← h, hlpf_hi_eq]⟩,
        fun h => hmem.1 ⟨(decodeFTDMSample A a).gpfCofactor, by rw [← h, hsnd_lo.2.2.2.1]⟩,
        fun h => hmem.2 ⟨(decodeFTDMSample A (a + 2)).gpfCofactor, by rw [← h, hsnd_hi.2.2.2.1]⟩⟩

end

end ExactFlickerTheorem.TwinPrimes.Research.Batch24TwinRamificationSpikeAndBilinearSignFlip

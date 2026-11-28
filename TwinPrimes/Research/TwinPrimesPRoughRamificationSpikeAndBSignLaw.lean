module

public import TwinPrimes.Research.Batch23TwinSharpPhaseFloorBilateralChannelsAndStridePerm

set_option autoImplicit false

namespace ExactFlickerTheorem.TwinPrimes.Research.TwinPrimesPRoughRamificationSpikeAndBSignLaw

open scoped BigOperators
open ExactFlickerTheorem.TwinPrimes.Research.Batch23TwinSharpPhaseFloorBilateralChannelsAndStridePerm

@[expose] public section

/-! # `R24` — Twin Primes `p`-Rough Ramification Spike & `B` Sign-Flip Law (Pure Discrete `LAW-4`) -/

-- ============================================================================
-- SECTION 1: `p`-ROUGH RESIDUE CARRIER, RAMIFICATION PROFILE & DISPERSION
-- ============================================================================

/-- `p`-rough twin residue carrier `R_p = (Finset.univ.erase 0).erase (-2)` in `ZMod p`. -/
def roughCarrierZMod (p : ℕ) [NeZero p] : Finset (ZMod p) :=
  (Finset.univ.erase (0 : ZMod p)).erase (-2 : ZMod p)

/-- Twin ramification shift profile `|{a ∈ ZMod p | a ≠ 0 ∧ a ≠ -2 ∧ a + t ≠ 0 ∧ a + t ≠ -2}|`. -/
def ramProfile (p : ℕ) [NeZero p] (t : ZMod p) : ℤ :=
  ((Finset.univ.filter (fun a : ZMod p => a ≠ 0 ∧ a ≠ -2 ∧ a + t ≠ 0 ∧ a + t ≠ -2)).card : ℤ)

/-- Rational squared ramification dispersion `((p - 1) * (6p - 16)) / (p - 2)^4`. -/
def sigmaRamSq (p : ℚ) : ℚ :=
  ((p - 1) * (6 * p - 16)) / (p - 2) ^ 4

private lemma zmod_two_ne_zero {p : ℕ} [NeZero p] (hp5 : 5 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have hcast : (2 : ZMod p) = ((2 : ℕ) : ZMod p) := by push_cast; rfl
  rw [hcast, ZMod.natCast_eq_zero_iff] at h
  have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) h
  lia

private lemma zmod_four_ne_zero {p : ℕ} [NeZero p] (hp5 : 5 ≤ p) : (4 : ZMod p) ≠ 0 := by
  intro h
  have hcast : (4 : ZMod p) = ((4 : ℕ) : ZMod p) := by push_cast; rfl
  rw [hcast, ZMod.natCast_eq_zero_iff] at h
  have hle : p ≤ 4 := Nat.le_of_dvd (by norm_num) h
  lia

private lemma erase_of_not_mem {α : Type*} [DecidableEq α] {s : Finset α} {x : α} (hx : x ∉ s) :
    s.erase x = s := by
  ext a
  simp only [Finset.mem_erase]
  exact ⟨fun h => h.2, fun ha => ⟨fun hax => hx (hax ▸ ha), ha⟩⟩

private lemma roughCarrierZMod_card {p : ℕ} [NeZero p] (hp5 : 5 ≤ p) :
    (roughCarrierZMod p).card = p - 2 := by
  have hm2_mem : (-2 : ZMod p) ∈ (Finset.univ : Finset (ZMod p)).erase 0 :=
    Finset.mem_erase.mpr ⟨neg_ne_zero.mpr (zmod_two_ne_zero hp5), Finset.mem_univ _⟩
  unfold roughCarrierZMod
  rw [Finset.card_erase_of_mem hm2_mem, Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod p)),
    Finset.card_univ, ZMod.card]
  lia

private lemma ramProfile_eq_double_erase (p : ℕ) [NeZero p] (t : ZMod p) :
    ramProfile p t = ((((roughCarrierZMod p).erase (-t)).erase (-2 - t)).card : ℤ) := by
  unfold ramProfile roughCarrierZMod
  refine congrArg (fun S : Finset (ZMod p) => (S.card : ℤ)) ?_
  ext a
  have h1 : a + t ≠ 0 ↔ a ≠ -t := not_congr
    ⟨fun h => calc a = a + t - t := by ring
       _ = 0 - t := by rw [h]
       _ = -t := by ring,
     fun h => by rw [h]; ring⟩
  have h2 : a + t ≠ -2 ↔ a ≠ -2 - t := not_congr
    ⟨fun h => calc a = a + t - t := by ring
       _ = -2 - t := by rw [h],
     fun h => by rw [h]; ring⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true, h1, h2]
  exact ⟨fun ⟨h0, hm2, hmt, hm2t⟩ => ⟨hm2t, hmt, hm2, h0⟩,
    fun ⟨hm2t, hmt, hm2, h0⟩ => ⟨h0, hm2, hmt, hm2t⟩⟩

private lemma zero_not_mem_roughCarrierZMod (p : ℕ) [NeZero p] :
    (0 : ZMod p) ∉ roughCarrierZMod p := by
  intro h
  unfold roughCarrierZMod at h
  exact (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl

private lemma ramProfile_at_zero {p : ℕ} [NeZero p] (hp5 : 5 ≤ p) :
    ramProfile p 0 = (p : ℤ) - 2 := by
  have h0_not : (0 : ZMod p) ∉ roughCarrierZMod p := zero_not_mem_roughCarrierZMod p
  have hm2_not : (-2 : ZMod p) ∉ roughCarrierZMod p := Finset.notMem_erase (-2) _
  rw [ramProfile_eq_double_erase, neg_zero, sub_zero,
    erase_of_not_mem h0_not, erase_of_not_mem hm2_not,
    roughCarrierZMod_card hp5, Nat.cast_sub (by lia)]
  norm_num

private lemma ramProfile_at_two {p : ℕ} [NeZero p] (hp5 : 5 ≤ p) :
    ramProfile p 2 = (p : ℤ) - 3 := by
  have h2 := zmod_two_ne_zero hp5
  have h4 := zmod_four_ne_zero hp5
  have hm2_not : (-2 : ZMod p) ∉ roughCarrierZMod p := Finset.notMem_erase (-2) _
  have hm4_ne_m2 : (-4 : ZMod p) ≠ -2 := fun h => h2 (by
    calc (2 : ZMod p) = (-2) - (-4) := by ring
      _ = (-2) - (-2) := by rw [h]
      _ = 0 := by ring)
  have hm4_ne_0 : (-4 : ZMod p) ≠ 0 := neg_ne_zero.mpr h4
  have hm4_mem : (-4 : ZMod p) ∈ roughCarrierZMod p :=
    Finset.mem_erase.mpr ⟨hm4_ne_m2, Finset.mem_erase.mpr ⟨hm4_ne_0, Finset.mem_univ _⟩⟩
  have hm22 : (-2 - (2 : ZMod p)) = -4 := by ring
  rw [ramProfile_eq_double_erase, erase_of_not_mem hm2_not, hm22,
    Finset.card_erase_of_mem hm4_mem, roughCarrierZMod_card hp5,
    Nat.cast_sub (by lia), Nat.cast_sub (by lia)]
  norm_num; ring

private lemma ramProfile_at_neg_two {p : ℕ} [NeZero p] (hp5 : 5 ≤ p) :
    ramProfile p (-2) = (p : ℤ) - 3 := by
  have h2 := zmod_two_ne_zero hp5
  have h4 := zmod_four_ne_zero hp5
  have h2_ne_m2 : (2 : ZMod p) ≠ -2 := fun h => h4 (by
    calc (4 : ZMod p) = 2 + 2 := by ring
      _ = -2 + 2 := congrArg (· + 2) h
      _ = 0 := by ring)
  have h2_mem : (2 : ZMod p) ∈ roughCarrierZMod p :=
    Finset.mem_erase.mpr ⟨h2_ne_m2, Finset.mem_erase.mpr ⟨h2, Finset.mem_univ _⟩⟩
  have h0_not : (0 : ZMod p) ∉ (roughCarrierZMod p).erase 2 := fun h =>
    zero_not_mem_roughCarrierZMod p (Finset.mem_of_mem_erase h)
  rw [ramProfile_eq_double_erase, neg_neg, sub_self,
    erase_of_not_mem h0_not, Finset.card_erase_of_mem h2_mem,
    roughCarrierZMod_card hp5, Nat.cast_sub (by lia), Nat.cast_sub (by lia)]
  norm_num; ring

private lemma ramProfile_generic {p : ℕ} [NeZero p] (hp5 : 5 ≤ p)
    {t : ZMod p} (ht0 : t ≠ 0) (ht2 : t ≠ 2) (htm2 : t ≠ -2) :
    ramProfile p t = (p : ℤ) - 4 := by
  have h2 := zmod_two_ne_zero hp5
  have hmt_ne_0 : (-t : ZMod p) ≠ 0 := neg_ne_zero.mpr ht0
  have hmt_ne_m2 : (-t : ZMod p) ≠ -2 := fun h => ht2 (by
    calc t = -(-t) := by ring
      _ = -(-2) := by rw [h]
      _ = 2 := by ring)
  have hmt_mem : (-t : ZMod p) ∈ roughCarrierZMod p :=
    Finset.mem_erase.mpr ⟨hmt_ne_m2, Finset.mem_erase.mpr ⟨hmt_ne_0, Finset.mem_univ _⟩⟩
  have hm2t_ne_mt : (-2 - t : ZMod p) ≠ -t := fun h => h2 (by
    calc (2 : ZMod p) = (-t) - (-2 - t) := by ring
      _ = (-t) - (-t) := by rw [h]
      _ = 0 := by ring)
  have hm2t_ne_m2 : (-2 - t : ZMod p) ≠ -2 := fun h => ht0 (by
    calc t = (-2) - (-2 - t) := by ring
      _ = (-2) - (-2) := by rw [h]
      _ = 0 := by ring)
  have hm2t_ne_0 : (-2 - t : ZMod p) ≠ 0 := fun h => htm2 (by
    calc t = -((-2 - t) + 2) := by ring
      _ = -(0 + 2) := by rw [h]
      _ = -2 := by ring)
  have hm2t_mem : (-2 - t : ZMod p) ∈ (roughCarrierZMod p).erase (-t) :=
    Finset.mem_erase.mpr ⟨hm2t_ne_mt,
      Finset.mem_erase.mpr ⟨hm2t_ne_m2, Finset.mem_erase.mpr ⟨hm2t_ne_0, Finset.mem_univ _⟩⟩⟩
  rw [ramProfile_eq_double_erase, Finset.card_erase_of_mem hm2t_mem,
    Finset.card_erase_of_mem hmt_mem, roughCarrierZMod_card hp5,
    Nat.cast_sub (by lia), Nat.cast_sub (by lia), Nat.cast_sub (by lia)]
  norm_num; ring

-- ============================================================================
-- SECTION 2: `p`-ROUGH RAMIFICATION PROFILE SUM, `6p - 16` VARIANCE & `13` VS `37`
-- ============================================================================

/-- **Exact `p`-Rough Ramification Profile, Sum, `6p - 16` Variance & `13` vs `37` Margin (`R24.1`).** -/
theorem twin_pRough_ramification_profile_sum_and_variance :
    (∀ (p : ℕ) [NeZero p], 5 ≤ p →
      ramProfile p 0 = (p : ℤ) - 2 ∧
      ramProfile p 2 = (p : ℤ) - 3 ∧
      ramProfile p (-2) = (p : ℤ) - 3 ∧
      (∀ t : ZMod p, t ≠ 0 → t ≠ 2 → t ≠ -2 → ramProfile p t = (p : ℤ) - 4) ∧
      (∑ t : ZMod p, ramProfile p t = ((p : ℤ) - 2) ^ 2) ∧
      (∑ t : ZMod p, ramProfile p t ^ 2 =
        ((p : ℤ) - 2) ^ 2 + 2 * ((p : ℤ) - 3) ^ 2 + ((p : ℤ) - 3) * ((p : ℤ) - 4) ^ 2) ∧
      phaseScaledVarZMod p (ramProfile p) = 6 * (p : ℤ) - 16 ∧
      ((p : ℚ) - 1) * (phaseScaledVarZMod p (ramProfile p) : ℚ) /
          (∑ t : ZMod p, ramProfile p t : ℚ) ^ 2 = sigmaRamSq (p : ℚ)) ∧
    (sigmaRamSq 13 = 744 / 14641 ∧ sigmaRamSq 37 = 7416 / 1500625 ∧
      sigmaRamSq 37 < sigmaRamSq 13 ∧
      ((225 / 1000 : ℚ) ^ 2 < sigmaRamSq 13 ∧
        (323 / 1000 : ℚ) < 1 - (11 / 13 : ℚ) * (1 - 225 / 1000) ∧
        (1 - (13 / 11 : ℚ) * (1 - 323 / 1000)) ^ 2 < sigmaRamSq 13) ∧
      (sigmaRamSq 37 < (71 / 1000 : ℚ) ^ 2 ∧
        1 - (35 / 37 : ℚ) * (1 - 71 / 1000) < (323 / 1000 : ℚ) ∧
        sigmaRamSq 37 < (1 - (37 / 35 : ℚ) * (1 - 323 / 1000)) ^ 2)) := by
  refine ⟨fun p _ hp5 => ?_, by norm_num [sigmaRamSq]⟩
  have h2 := zmod_two_ne_zero hp5
  have h4 := zmod_four_ne_zero hp5
  have hm2 : (-2 : ZMod p) ≠ 0 := neg_ne_zero.mpr h2
  have hm2_ne_2 : (-2 : ZMod p) ≠ 2 := fun h => h4 (by
    calc (4 : ZMod p) = 2 - (-2) := by ring
      _ = 2 - 2 := by rw [h]
      _ = 0 := by ring)
  have h0 := ramProfile_at_zero hp5
  have hp2 := ramProfile_at_two hp5
  have hm2p := ramProfile_at_neg_two hp5
  have hgen : ∀ t : ZMod p, t ≠ 0 → t ≠ 2 → t ≠ -2 → ramProfile p t = (p : ℤ) - 4 :=
    fun t ht0 ht2 htm2 => ramProfile_generic hp5 ht0 ht2 htm2
  let U : Finset (ZMod p) := (((Finset.univ : Finset (ZMod p)).erase 0).erase 2).erase (-2)
  have h2_mem : (2 : ZMod p) ∈ (Finset.univ : Finset (ZMod p)).erase 0 :=
    Finset.mem_erase.mpr ⟨h2, Finset.mem_univ _⟩
  have hm2_mem : (-2 : ZMod p) ∈ ((Finset.univ : Finset (ZMod p)).erase 0).erase 2 :=
    Finset.mem_erase.mpr ⟨hm2_ne_2, Finset.mem_erase.mpr ⟨hm2, Finset.mem_univ _⟩⟩
  have hsplit : ∀ g : ZMod p → ℤ,
      (∑ t : ZMod p, g t) = g 0 + g 2 + g (-2) + ∑ t ∈ U, g t := fun g => by
    rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ 0),
      ← Finset.add_sum_erase ((Finset.univ : Finset (ZMod p)).erase 0) g h2_mem,
      ← Finset.add_sum_erase (((Finset.univ : Finset (ZMod p)).erase 0).erase 2) g hm2_mem]
    dsimp only [U]
    ring
  have hU_card : (U.card : ℤ) = (p : ℤ) - 3 := by
    have hc : U.card = p - 3 := by
      dsimp only [U]
      rw [Finset.card_erase_of_mem hm2_mem, Finset.card_erase_of_mem h2_mem,
        Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod p)), Finset.card_univ, ZMod.card]
      lia
    rw [hc, Nat.cast_sub (by lia)]
    norm_num
  have hsum_U : ∑ t ∈ U, ramProfile p t = ((p : ℤ) - 3) * ((p : ℤ) - 4) := by
    have hcongr : ∑ t ∈ U, ramProfile p t = ∑ _t ∈ U, ((p : ℤ) - 4) :=
      Finset.sum_congr rfl fun t ht => by
        simp only [U, Finset.mem_erase, Finset.mem_univ, and_true] at ht
        exact hgen t ht.2.2 ht.2.1 ht.1
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, hU_card]
  have hsumsq_U : ∑ t ∈ U, ramProfile p t ^ 2 = ((p : ℤ) - 3) * ((p : ℤ) - 4) ^ 2 := by
    have hcongr : ∑ t ∈ U, ramProfile p t ^ 2 = ∑ _t ∈ U, ((p : ℤ) - 4) ^ 2 :=
      Finset.sum_congr rfl fun t ht => by
        simp only [U, Finset.mem_erase, Finset.mem_univ, and_true] at ht
        rw [hgen t ht.2.2 ht.2.1 ht.1]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, hU_card]
  have hsum : ∑ t : ZMod p, ramProfile p t = ((p : ℤ) - 2) ^ 2 := by
    rw [hsplit (ramProfile p), h0, hp2, hm2p, hsum_U]
    ring
  have hsumsq : ∑ t : ZMod p, ramProfile p t ^ 2 =
      ((p : ℤ) - 2) ^ 2 + 2 * ((p : ℤ) - 3) ^ 2 + ((p : ℤ) - 3) * ((p : ℤ) - 4) ^ 2 := by
    rw [hsplit (fun t => ramProfile p t ^ 2), h0, hp2, hm2p, hsumsq_U]
    ring
  have hvar : phaseScaledVarZMod p (ramProfile p) = 6 * (p : ℤ) - 16 := by
    unfold phaseScaledVarZMod
    rw [hsumsq, hsum]
    ring
  have hsigma : ((p : ℚ) - 1) * (phaseScaledVarZMod p (ramProfile p) : ℚ) /
      (∑ t : ZMod p, ramProfile p t : ℚ) ^ 2 = sigmaRamSq (p : ℚ) := by
    have hsumQ : (∑ t : ZMod p, ramProfile p t : ℚ) = ((p : ℚ) - 2) ^ 2 := by
      exact_mod_cast hsum
    have hvarQ : (phaseScaledVarZMod p (ramProfile p) : ℚ) = 6 * (p : ℚ) - 16 := by
      exact_mod_cast hvar
    have hp2_ne : (p : ℚ) - 2 ≠ 0 := by
      have hpq : (5 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp5
      linarith
    rw [hsumQ, hvarQ]
    unfold sigmaRamSq
    field_simp [hp2_ne]
  exact ⟨h0, hp2, hm2p, hgen, hsum, hsumsq, hvar, hsigma⟩

-- ============================================================================
-- SECTION 3: BILINEAR RANK-1 ORTHOGONAL SIGN-FLIP LAW
-- ============================================================================

/-- **Bilinear Rank-1 Orthogonal Expansion & Sign-Flip Law (`R24.2`).** -/
theorem twin_bilinear_rank1_orthogonal_signFlip_law :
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
  have hexp : ∀ (p : ℕ) [NeZero p] (a b c : ℤ) (N ε : ZMod p → ℤ),
      phaseVarBilinearZMod p (fun i => a * N i + ε i) (fun i => b * N i - c * ε i) =
        a * b * phaseScaledVarZMod p N - c * phaseScaledVarZMod p ε +
          (b - a * c) * phaseVarBilinearZMod p N ε := by
    intro p _ a b c N ε
    unfold phaseVarBilinearZMod phaseScaledVarZMod
    have hx : ∑ i : ZMod p, (a * N i + ε i) =
        a * (∑ i : ZMod p, N i) + ∑ i : ZMod p, ε i := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hz : ∑ i : ZMod p, (b * N i - c * ε i) =
        b * (∑ i : ZMod p, N i) - c * (∑ i : ZMod p, ε i) := by
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hxz : ∑ i : ZMod p, (a * N i + ε i) * (b * N i - c * ε i) =
        a * b * (∑ i : ZMod p, N i ^ 2) + (b - a * c) * (∑ i : ZMod p, N i * ε i) -
          c * (∑ i : ZMod p, ε i ^ 2) := by
      have hpt : (fun i : ZMod p => (a * N i + ε i) * (b * N i - c * ε i)) =
          (fun i : ZMod p =>
            (a * b * (N i ^ 2) + (b - a * c) * (N i * ε i)) - c * (ε i ^ 2)) :=
        funext fun i => by ring
      rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hx, hz, hxz]
    ring
  refine ⟨hexp, ?_, ?_⟩
  · intro p _ a b c N ε hVN hB hc hVε
    rw [hexp p a b c N ε, hVN, hB, mul_zero, mul_zero, zero_sub, add_zero]
    have hcV : 0 < c * phaseScaledVarZMod p ε := mul_pos hc hVε
    linarith
  · intro p _ a b c N ε hB hgap
    rw [hexp p a b c N ε, hB, mul_zero, add_zero]
    linarith

end

#print axioms twin_pRough_ramification_profile_sum_and_variance
#print axioms twin_bilinear_rank1_orthogonal_signFlip_law

end ExactFlickerTheorem.TwinPrimes.Research.TwinPrimesPRoughRamificationSpikeAndBSignLaw

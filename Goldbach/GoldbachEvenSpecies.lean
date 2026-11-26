module

public import ExactSpecies.SixRail_EvenSpecies
public import Goldbach.limits.PrimeToPrimeComplementRelationships

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.GoldbachEvenSpecies

@[expose] public section

/-- Count of odd bilateral candidate radii `r ∈ [1, M - 3]` (`(M - r) % 2 = 1`) landing in mirrored species cell `(sp_lo, sp_hi)`. -/
def mirroredSpeciesCellCount (M : ℕ)
    (sp_lo sp_hi : ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14) : ℕ :=
  ((Finset.Icc 1 (M - 3)).filter (fun r =>
    (M - r) % 2 = 1 ∧
    ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf (M - r) = sp_lo ∧
    ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf (M + r) = sp_hi)).card

/-- **Exact Integer Cross-Multiplied Chord Density Comparison & Catalan Factorization-Tree Count (`Primes Minus One Modulo` pp. 15, 28, 30):**
    - `IsStrictlyDenserChordRatio g₁ A₁ g₂ A₂` compares `G_ge7(E₁)/A(E₁) < G_ge7(E₂)/A(E₂)` in pure `ℕ` (`0` floats!),
    - `catalanTreeCount n = C_n = Choose(2n, n) / (n + 1)` tracks nonlinear `C_{Ω(z) - 1}` clustering (kept distinct from linear `R_intra` per Referee Trap 4). -/
def IsStrictlyDenserChordRatio (g₁ A₁ g₂ A₂ : ℕ) : Prop := g₁ * A₂ < g₂ * A₁
def catalanTreeCount (n : ℕ) : ℕ := Nat.choose (2 * n) n / (n + 1)

theorem mirroredSpecies_PA_PA_pos_imp_goldbachPrimePair {M : ℕ} (hM : 4 ≤ M)
    (h_pos : 1 ≤ mirroredSpeciesCellCount M .P_A .P_A) :
    Nonempty (limits.PrimeToPrimeComplementRelationships.GoldbachPrimePair (2 * M)) := by
  unfold mirroredSpeciesCellCount at h_pos
  obtain ⟨r, hr⟩ := Finset.card_pos.mp h_pos
  obtain ⟨hr_icc, _, hsp_lo, hsp_hi⟩ := Finset.mem_filter.mp hr
  obtain ⟨hr1, hr_hi⟩ := Finset.mem_Icc.mp hr_icc
  have hM_sub : M - 3 + 3 = M := Nat.sub_add_cancel (by linarith)
  have hlo2 : 2 ≤ M - r := by
    have hs := Nat.sub_le_sub_left hr_hi M
    linarith [Nat.sub_add_cancel (by linarith : r ≤ M)]
  have hp_lo : Nat.Prime (M - r) :=
    (FlickerWaveform.ExactSpeciesBridge.exactSpeciesOf_eq_PA_iff_prime hlo2).mp hsp_lo
  have hp_hi : Nat.Prime (M + r) :=
    (FlickerWaveform.ExactSpeciesBridge.exactSpeciesOf_eq_PA_iff_prime (by linarith)).mp hsp_hi
  obtain ⟨G, _, _⟩ :=
    limits.PrimeToPrimeComplementRelationships.goldbachPrimePair_of_mur_radius
      (by linarith) hp_lo hp_hi
  exact ⟨G⟩

/-- **`v1.5.5` Carrier Continuity: `mirroredSpeciesCellCount` Equals `BilateralFTDMPairCarrier` Cell Cardinality:** -/
theorem mirroredSpeciesCellCount_eq_bilateralFTDM_card
    {A W M : ℕ} (hW : 0 < W) (hM : 4 ≤ M)
    (sp_lo sp_hi : ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14) :
    let R_odd := (Finset.Icc 1 (M - 3)).filter (fun r => (M - r) % 2 = 1)
    let C := Operations.OMC.QuotientWaveShearCRT.buildBilateralFTDMPairCarrier A W M hW R_odd
    mirroredSpeciesCellCount M sp_lo sp_hi =
      (R_odd.filter (fun r =>
        (C.loSample r).species14 = sp_lo ∧ (C.hiSample r).species14 = sp_hi)).card := by
  dsimp only
  unfold mirroredSpeciesCellCount
  rw [← Finset.filter_filter]
  congr 1
  refine Finset.filter_congr fun r hr => ?_
  obtain ⟨hr_icc, _⟩ := Finset.mem_filter.mp hr
  obtain ⟨_, hr_hi⟩ := Finset.mem_Icc.mp hr_icc
  have hM_sub : M - 3 + 3 = M := Nat.sub_add_cancel (by linarith)
  have hrM : r ≤ M := by linarith
  have hlo2 : 2 ≤ M - r := by linarith [Nat.sub_add_cancel hrM]
  have hhi2 : 2 ≤ M + r := by linarith
  have h_lo_rsc :=
    (FTDM_Orthogonal_WaveModulator.ExactRSCBridge.ftdm_band_decoded_rsc_eq_canonical
      (by linarith : 1 ≤ M - r)).1
  have h_hi_rsc :=
    (FTDM_Orthogonal_WaveModulator.ExactRSCBridge.ftdm_band_decoded_rsc_eq_canonical
      (by linarith : 1 ≤ M + r)).1
  have h_lo_sp :
      ((Operations.OMC.QuotientWaveShearCRT.buildBilateralFTDMPairCarrier A W M hW
        ((Finset.Icc 1 (M - 3)).filter (fun r => (M - r) % 2 = 1))).loSample r).species14 =
        ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf (M - r) := by
    dsimp only [Operations.OMC.QuotientWaveShearCRT.buildBilateralFTDMPairCarrier,
      FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.buildFTDMLocalWindowSet,
      FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.decodeFTDMSample]
    rw [h_lo_rsc]; rfl
  have h_hi_sp :
      ((Operations.OMC.QuotientWaveShearCRT.buildBilateralFTDMPairCarrier A W M hW
        ((Finset.Icc 1 (M - 3)).filter (fun r => (M - r) % 2 = 1))).hiSample r).species14 =
        ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf (M + r) := by
    dsimp only [Operations.OMC.QuotientWaveShearCRT.buildBilateralFTDMPairCarrier,
      FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.buildFTDMLocalWindowSet,
      FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.decodeFTDMSample]
    rw [h_hi_rsc]; rfl
  rw [h_lo_sp, h_hi_sp]

/-- **`Primes Minus One Modulo` pp. 39–40, 44: Non-Squarefree Odd-Core Striker Boost & Coalescence (`S > 1 ∨ C > 1`):** -/
theorem nonSquarefree_oddCore_forces_active_striker_coalescence {E : ℕ}
    (hEven : E % 2 = 0) (hE : 18 ≤ E)
    (h_pow : ¬ Squarefree (ExactSpecies.SixRail_EvenSpecies.evenOddCore E)) :
    ∃ q : ℕ, q ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier ∧
      3 ≤ q ∧ 2 * (q * q) ≤ E ∧ q * q < E ∧
      q ≤ Topologies.Domains.NaturalNumbers.isqrtExec E ∧
      q ∣ (E / 2) ∧
      ∀ r : ℕ, r ≤ E / 2 → (q ∣ (E / 2 - r) ↔ q ∣ (E / 2 + r)) := by
  obtain ⟨hrec, hU_odd⟩ :=
    ExactSpecies.SixRail_EvenSpecies.even_reconstruct_twoAdic_mul_oddCore (by linarith) hEven
  set U := ExactSpecies.SixRail_EvenSpecies.evenOddCore E
  set α := ExactSpecies.SixRail_EvenSpecies.evenTwoAdicDepth E
  have hU_pos : 1 ≤ U := by
    by_contra h0; rw [Nat.eq_zero_of_not_pos h0, mul_zero] at hrec; linarith
  have hα_pos : 1 ≤ α := by
    by_contra h0
    have hα0 : α = 0 := Nat.eq_zero_of_not_pos h0
    rw [hα0, pow_zero, one_mul] at hrec
    rw [← hrec, hU_odd] at hEven
    norm_num at hEven
  have h_ex_sq : ∃ q : ℕ, Nat.Prime q ∧ q * q ∣ U := by
    by_contra h_all
    apply h_pow
    intro x hxx
    rcases lt_or_ge x 2 with hx2 | hx2
    · rcases eq_or_lt_of_le (Nat.zero_le x) with rfl | hx_pos
      · exfalso; rw [zero_mul, zero_dvd_iff] at hxx; linarith
      · have hx1 : x = 1 := by linarith
        rw [hx1]; exact isUnit_one
    · exfalso
      have hp_min : Nat.Prime x.minFac := Nat.minFac_prime (by linarith)
      have hmin_dvd : x.minFac ∣ x := Nat.minFac_dvd x
      exact h_all ⟨x.minFac, hp_min, dvd_trans (mul_dvd_mul hmin_dvd hmin_dvd) hxx⟩
  obtain ⟨q, hq_pr, hqq_dvd⟩ := h_ex_sq
  have hq_dvd_U : q ∣ U := dvd_trans (dvd_mul_right q q) hqq_dvd
  have hq3 : 3 ≤ q := by
    rcases eq_or_lt_of_le hq_pr.two_le with rfl | hgt2
    · exfalso
      rw [Nat.mod_eq_zero_of_dvd hq_dvd_U] at hU_odd
      norm_num at hU_odd
    · exact Nat.succ_le_of_lt hgt2
  have hqq_le_U : q * q ≤ U := Nat.le_of_dvd hU_pos hqq_dvd
  have h2_le_pow : 2 ≤ 2 ^ α := by
    have hp := Nat.pow_le_pow_right Nat.two_pos hα_pos
    rwa [pow_one] at hp
  have h2qq_le_E : 2 * (q * q) ≤ E := by
    calc 2 * (q * q) ≤ 2 * U := Nat.mul_le_mul_left 2 hqq_le_U
      _ ≤ 2 ^ α * U := Nat.mul_le_mul_right U h2_le_pow
      _ = E := hrec
  have hqq_lt_E : q * q < E := by nlinarith
  have hq_le_sqrt : q ≤ Topologies.Domains.NaturalNumbers.isqrtExec E := by
    by_contra hgt
    have hs1 : Topologies.Domains.NaturalNumbers.isqrtExec E + 1 ≤ q := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
    have hsq_gt := (Topologies.Domains.NaturalNumbers.isqrtExec_spec E).2
    have hle := Nat.mul_le_mul hs1 hs1
    nlinarith
  have hq_dvd_half : q ∣ E / 2 := by
    have hα_sub : α - 1 + 1 = α := Nat.sub_add_cancel hα_pos
    have hE_half : E / 2 = 2 ^ (α - 1) * U := by
      have hpow : 2 ^ α * U = 2 * (2 ^ (α - 1) * U) := by
        calc 2 ^ α * U = 2 ^ (α - 1 + 1) * U := by rw [hα_sub]
          _ = 2 * (2 ^ (α - 1) * U) := by rw [pow_succ']; ring
      rw [← hrec, hpow, Nat.mul_div_right _ Nat.two_pos]
    rw [hE_half]
    exact dvd_mul_of_dvd_right hq_dvd_U _
  refine ⟨q, hq_pr, hq3, h2qq_le_E, hqq_lt_E, hq_le_sqrt, hq_dvd_half, fun r hr => ?_⟩
  have hsub : E / 2 - r + r = E / 2 := Nat.sub_add_cancel hr
  constructor
  · intro hd_lo
    exact dvd_add hq_dvd_half ((Nat.dvd_add_right hd_lo).mp (hsub.symm ▸ hq_dvd_half))
  · intro hd_hi
    exact (Nat.dvd_add_left ((Nat.dvd_add_right hq_dvd_half).mp hd_hi)).mp (hsub.symm ▸ hq_dvd_half)

private theorem four_pow_succ_mod12_and_chord (d : ℕ) :
    (4 ^ (d + 1)) % 12 = 4 ∧
    12 * ((4 ^ (d + 1) - 4) / 6) + 8 = 2 * 4 ^ (d + 1) := by
  induction d with
  | zero => norm_num
  | succ k ih =>
    obtain ⟨hmod, hlin⟩ := ih
    set a := (4 ^ (k + 1) - 4) / 6
    have h4k_eq : 4 ^ (k + 1) = 6 * a + 4 := by linarith
    have hnext : 4 ^ (k + 1 + 1) = 4 * 4 ^ (k + 1) := by ring
    refine ⟨?_, ?_⟩
    · have hform : 4 ^ (k + 1 + 1) = 4 + 12 * (2 * a + 1) := by rw [hnext, h4k_eq]; ring
      rw [hform, Nat.add_mul_mod_self_left]
    · have hsub : 4 ^ (k + 1 + 1) - 4 = 6 * (4 * a + 2) := by
        apply Nat.sub_eq_of_eq_add
        rw [hnext, h4k_eq]; ring
      rw [hsub, Nat.mul_div_right _ (by norm_num : 0 < 6), hnext, h4k_eq]
      ring

private theorem prime_ge5_sq_mod12_eq_one {q : ℕ} (hq5 : 5 ≤ q) (hq : Nat.Prime q) :
    (q * q) % 12 = 1 := by
  have hodd : q % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one q with h0 | h1
    · exfalso
      have h2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp (Nat.dvd_of_mod_eq_zero h0)
      linarith
    · exact h1
  have hmod3 : q % 3 ≠ 0 := fun hm0 => by
    have h3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp (Nat.dvd_of_mod_eq_zero hm0)
    linarith
  have hd6 := Nat.div_add_mod q 6
  have hr6 : q % 6 < 6 := Nat.mod_lt q (by norm_num)
  have hr15 : q % 6 = 1 ∨ q % 6 = 5 := by
    rcases eq_or_lt_of_le (Nat.zero_le (q % 6)) with h0 | hp1
    · exfalso; have : q = 2 * (3 * (q / 6)) := by linarith
      rw [this, Nat.mul_mod_right] at hodd; norm_num at hodd
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hp1) with h1 | hp2
      · exact Or.inl h1.symm
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hp2) with h2 | hp3
        · exfalso; have : q = 2 * (3 * (q / 6) + 1) := by linarith
          rw [this, Nat.mul_mod_right] at hodd; norm_num at hodd
        · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hp3) with h3 | hp4
          · exfalso; have : q = 3 * (2 * (q / 6) + 1) := by linarith
            exact hmod3 (by rw [this, Nat.mul_mod_right])
          · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hp4) with h4 | hp5
            · exfalso; have : q = 2 * (3 * (q / 6) + 2) := by linarith
              rw [this, Nat.mul_mod_right] at hodd; norm_num at hodd
            · exact Or.inr (by linarith)
  set kq := q / 6
  have hkq_div : 6 * kq + q % 6 = q := Nat.div_add_mod q 6
  rcases hr15 with hr1 | hr5
  · have hq_eq : q = 6 * kq + 1 := by linarith
    have hsq : q * q = 1 + 12 * (3 * kq * kq + kq) := by rw [hq_eq]; ring
    rw [hsq, Nat.add_mul_mod_self_left]
  · have hq_eq : q = 6 * kq + 5 := by linarith
    have hsq : q * q = 1 + 12 * (3 * kq * kq + 5 * kq + 2) := by rw [hq_eq]; ring
    rw [hsq, Nat.add_mul_mod_self_left]

/-- **`Primes Minus One Modulo` pp. 14–15, 27–28: Dyadic `E = 2^{2m+1}` (`E_R8`) Closed Chords, Striker-Square Bijection & Klein/Chiral Lock:** -/
theorem dyadic_odd_power_E8_chords_squares_and_klein_orthogonality
    {m q z₁ z₇ T : ℕ} (hm1 : 1 ≤ m) :
    let E := 2 ^ (2 * m + 1)
    let M := 2 ^ (2 * m)
    E % 12 = 8 ∧ M % 12 = 4 ∧
    ExactSpecies.SixRail_EvenSpecies.closedFormChordCountGe7 E = (4 ^ m - 4) / 6 ∧
    ExactSpecies.SixRail_EvenSpecies.closedFormChordCountGe7 (4 * E) =
      4 * ExactSpecies.SixRail_EvenSpecies.closedFormChordCountGe7 E + 2 ∧
    (2 ≤ m → 5 ≤ q → Nat.Prime q → q * q ≤ E →
      7 ≤ E - q * q ∧ (q * q) % 12 = 1 ∧ (E - q * q) % 12 = 7 ∧ Nat.Coprime (E - q * q) 6) ∧
    (7 ≤ z₁ → 7 ≤ z₇ → z₁ + z₇ = E → z₁ % 12 = 1 → z₇ % 12 = 7 →
      Nat.Coprime z₁ z₇ ∧ z₇ ≠ T * T ∧
      ExactSpecies.FourRailPrimeSpecies.minusOneChiralBigOmega z₁ % 2 = 0 ∧
      ExactSpecies.FourRailPrimeSpecies.minusOneChiralBigOmega z₇ % 2 = 0) := by
  dsimp only
  set E := 2 ^ (2 * m + 1)
  set M := 2 ^ (2 * m)
  have hM_four : M = 4 ^ m := by dsimp [M]; rw [pow_mul]; norm_num
  have hE_twoM : E = 2 * M := by dsimp [E, M]; rw [pow_succ']
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, m = d + 1 := ⟨m - 1, (Nat.sub_add_cancel hm1).symm⟩
  obtain ⟨hM12_4, hE_lin⟩ := four_pow_succ_mod12_and_chord d
  have hM12 : M % 12 = 4 := by rwa [hM_four]
  have hE12 : E % 12 = 8 := by
    have hform : E = 8 + 12 * ((4 ^ (d + 1) - 4) / 6) := by rw [hE_twoM, hM_four]; linarith
    rw [hform, Nat.add_mul_mod_self_left]
  have hchord_E : ExactSpecies.SixRail_EvenSpecies.closedFormChordCountGe7 E = (4 ^ (d + 1) - 4) / 6 := by
    rcases eq_or_ne d 0 with rfl | hd_ne
    · have hE8 : E = 8 := rfl
      rw [hE8]; rfl
    · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd_ne
      have h4_ge16 : 16 ≤ 4 ^ (d + 1) := by
        have hp := Nat.pow_le_pow_right (by norm_num : 0 < 4) (Nat.add_le_add_right hd1 1)
        norm_num at hp; exact hp
      have hE_ge32 : 32 ≤ E := by rw [hE_twoM, hM_four]; linarith
      have hE_even : E % 2 = 0 := by rw [hE_twoM, Nat.mul_mod_right]
      have hE_div12 : E / 12 = (4 ^ (d + 1) - 4) / 6 := by
        have hform : E = 8 + ((4 ^ (d + 1) - 4) / 6) * 12 := by rw [hE_twoM, hM_four]; linarith
        rw [hform, Nat.add_mul_div_right _ _ (by norm_num : 0 < 12)]
        norm_num
      unfold ExactSpecies.SixRail_EvenSpecies.closedFormChordCountGe7
      have hnot_lt14 : ¬ (E < 14) := by linarith
      simp [hE_even, hnot_lt14, hE12, hE_div12]
  have hchord_4E :
      ExactSpecies.SixRail_EvenSpecies.closedFormChordCountGe7 (4 * E) =
        4 * ExactSpecies.SixRail_EvenSpecies.closedFormChordCountGe7 E + 2 := by
    set a := (4 ^ (d + 1) - 4) / 6
    have h4d_eq : 4 ^ (d + 1) = 6 * a + 4 := by linarith
    have h4E_ge32 : 32 ≤ 4 * E := by rw [hE_twoM, hM_four, h4d_eq]; linarith
    have h4E_even : (4 * E) % 2 = 0 := by
      have : 4 * E = 2 * (2 * E) := by ring
      rw [this, Nat.mul_mod_right]
    have h4E_form : 4 * E = 8 + (4 * a + 2) * 12 := by
      rw [hE_twoM, hM_four, h4d_eq]; ring
    have h4E_mod12 : (4 * E) % 12 = 8 := by rw [h4E_form, Nat.add_mul_mod_self_right]
    have h4E_div12 : (4 * E) / 12 = 4 * a + 2 := by
      rw [h4E_form, Nat.add_mul_div_right _ _ (by norm_num : 0 < 12)]; norm_num
    rw [hchord_E]
    unfold ExactSpecies.SixRail_EvenSpecies.closedFormChordCountGe7
    have hnot_lt14 : ¬ (4 * E < 14) := by linarith
    simp [h4E_even, hnot_lt14, h4E_mod12, h4E_div12, a]
  have h_cop6_of_mod12_17 : ∀ x : ℕ, (x % 12 = 1 ∨ x % 12 = 7) → Nat.Coprime x 6 := by
    intro x hx
    have hdiv := Nat.div_add_mod x 12
    have hnd2 : ¬ (2 ∣ x) := by
      rintro ⟨u, hu⟩
      rcases hx with h1 | h7
      · have hodd : x % 2 = 1 := by
          have : x = 1 + 2 * (6 * (x / 12)) := by linarith
          rw [this, Nat.add_mul_mod_self_left]
        rw [hu, Nat.mul_mod_right] at hodd; norm_num at hodd
      · have hodd : x % 2 = 1 := by
          have : x = 1 + 2 * (6 * (x / 12) + 3) := by linarith
          rw [this, Nat.add_mul_mod_self_left]
        rw [hu, Nat.mul_mod_right] at hodd; norm_num at hodd
    have hnd3 : ¬ (3 ∣ x) := by
      rintro ⟨u, hu⟩
      rcases hx with h1 | h7
      · have hm3 : x % 3 = 1 := by
          have : x = 1 + 3 * (4 * (x / 12)) := by linarith
          rw [this, Nat.add_mul_mod_self_left]
        rw [hu, Nat.mul_mod_right] at hm3; norm_num at hm3
      · have hm3 : x % 3 = 1 := by
          have : x = 1 + 3 * (4 * (x / 12) + 2) := by linarith
          rw [this, Nat.add_mul_mod_self_left]
        rw [hu, Nat.mul_mod_right] at hm3; norm_num at hm3
    simpa using ((Nat.prime_two.coprime_iff_not_dvd.mpr hnd2).symm).mul_right
      ((Nat.prime_three.coprime_iff_not_dvd.mpr hnd3).symm)
  refine ⟨hE12, hM12, hchord_E, hchord_4E, ?_, ?_⟩
  · intro _ hq5 hq hqq_le
    have hqq12 : (q * q) % 12 = 1 := prime_ge5_sq_mod12_eq_one hq5 hq
    have hsum : (E - q * q) + q * q = E := Nat.sub_add_cancel hqq_le
    have hqq_div := Nat.div_add_mod (q * q) 12
    have hE_div := Nat.div_add_mod E 12
    rw [hqq12] at hqq_div
    rw [hE12] at hE_div
    have hq_div_le : (q * q) / 12 ≤ E / 12 := by linarith
    have hq_div_sub : E / 12 - (q * q) / 12 + (q * q) / 12 = E / 12 := Nat.sub_add_cancel hq_div_le
    have hdiff_form : E - q * q = 7 + 12 * (E / 12 - (q * q) / 12) := by linarith
    have hdiff12 : (E - q * q) % 12 = 7 := by rw [hdiff_form, Nat.add_mul_mod_self_left]
    exact ⟨by linarith, hqq12, hdiff12, h_cop6_of_mod12_17 _ (Or.inr hdiff12)⟩
  · intro hz1_7 hz7_7 hsum hz1_12 hz7_12
    have hz1_cop6 := h_cop6_of_mod12_17 z₁ (Or.inl hz1_12)
    have hz7_cop6 := h_cop6_of_mod12_17 z₇ (Or.inr hz7_12)
    have hcop_z : Nat.Coprime z₁ z₇ := by
      refine Nat.coprime_of_dvd' fun p hp hp1 hp7 => ?_
      have hpE : p ∣ E := hsum ▸ dvd_add hp1 hp7
      have hp2 : p = 2 :=
        (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hpE)
      subst hp2
      exact absurd (hz1_cop6.gcd_eq_one ▸ Nat.dvd_gcd hp1 ⟨3, rfl⟩) Nat.prime_two.not_dvd_one
    have hnot_sq : z₇ ≠ T * T := by
      intro heq
      have hz7_mod4 : z₇ % 4 = 3 := by
        have hd := Nat.div_add_mod z₇ 12
        rw [hz7_12] at hd
        have : z₇ = 3 + 4 * (3 * (z₇ / 12) + 1) := by linarith
        rw [this, Nat.add_mul_mod_self_left]
      rw [heq] at hz7_mod4
      set kT := T / 2
      have hT_div : 2 * kT + T % 2 = T := Nat.div_add_mod T 2
      rcases Nat.mod_two_eq_zero_or_one T with hT0 | hT1
      · rw [hT0, add_zero] at hT_div
        have hTT : T * T = 4 * (kT * kT) := by rw [← hT_div]; ring
        rw [hTT, Nat.mul_mod_right] at hz7_mod4; norm_num at hz7_mod4
      · rw [hT1] at hT_div
        have hTT : T * T = 1 + 4 * (kT * kT + kT) := by rw [← hT_div]; ring
        rw [hTT, Nat.add_mul_mod_self_left] at hz7_mod4; norm_num at hz7_mod4
    have hch1 :=
      (ExactSpecies.FourRailPrimeSpecies.primeMinusOne_fourBuckets_klein_semiprime_and_chiral_parity
        (p := 2) (a := 0) (b := 0) (z := z₁) (ra := .R1) (rb := .R1)
        Nat.prime_two (by linarith) hz1_cop6).2.2.2.mp (Or.inl hz1_12)
    have hch7 :=
      (ExactSpecies.FourRailPrimeSpecies.primeMinusOne_fourBuckets_klein_semiprime_and_chiral_parity
        (p := 2) (a := 0) (b := 0) (z := z₇) (ra := .R1) (rb := .R1)
        Nat.prime_two (by linarith) hz7_cop6).2.2.2.mp (Or.inr hz7_12)
    exact ⟨hcop_z, hnot_sq, hch1, hch7⟩

end
end ExactFlickerTheorem.Goldbach.GoldbachEvenSpecies

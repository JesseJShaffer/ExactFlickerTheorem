module

public import ExactSpecies.Catalan.CatalanWeightingFunctions
public import ExactSpecies.PseudoExactSpeciesDefinitions
public import PrimePulseGenerator.PrimeWavePulseGeneratorSource

set_option autoImplicit false

namespace ExactFlickerTheorem.ExactSpecies.Catalan.AdditionalCatalan

@[expose] public section

/-- `Ω`-depth graded Catalan coefficient `a_k(q, U) = ∑_{N ≤ U odd, GPF(N) ≤ q, Ω(N) = k} χ_4(N) / N^2` (`ExactExtract.md` eq. 339). -/
def catalanBigOmegaCoeff (q U k : ℕ) : ℚ :=
  ∑ n ∈ (Finset.Icc 1 U).filter (fun m =>
      m % 2 == 1 ∧
      (∀ r ∈ Topologies.Domains.ExactExponentDomains_PrimeEx.primeDivisorSupport m, r ≤ q) ∧
      Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega m = k),
    CatalanWeightingFunctions.catalanWeightQ n

/-- Truncated `Ω`-depth Catalan polynomial `E_{q, K}(t) = ∏_{3 ≤ p ≤ q} (∑_{e=0}^K (χ_4(p) t / p^2)^e)` (`ExactExtract.md` eq. 331). -/
noncomputable def catalanOmegaDepthPoly (q K : ℕ) : Polynomial ℚ :=
  ∏ p ∈ (Finset.Icc 3 q).filter (fun r => Topologies.Domains.PvenDomains.detectionZeroSupport r == ∅),
    (∑ e ∈ Finset.range (K + 1),
      (Polynomial.C (CatalanWeightingFunctions.catalanWeightQ p) * (Polynomial.X : Polynomial ℚ)) ^ e)

/-- Finite smooth odd population `{n ≥ 1 odd | ∀ p ∣ n, p ∈ S ∧ v_p(n) ≤ E_max}` and 6-marker local truncated Euler factor. -/
def oddSmoothBoundedSet (S : Finset ℕ) (E_max : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (∏ p ∈ S.filter (2 ≤ ·), p ^ E_max)).filter (fun n =>
    n % 2 == 1 ∧
    ∀ p ∈ Topologies.Domains.ExactExponentDomains_PrimeEx.primeDivisorSupport n,
      p ∈ S ∧ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p ≤ E_max)

noncomputable def localCatalan6MarkerTrunc (p E_max : ℕ) : MvPolynomial (Fin 6) ℚ :=
  1 + ∑ e ∈ Finset.Icc 1 E_max,
    MvPolynomial.C (CatalanWeightingFunctions.catalanWeightQ (p ^ e)) *
      CatalanWeightingFunctions.localSpeciesMarker6
        (PrimeEX.PrimeExDefinitions.classifyLocalExponent e)

noncomputable def integerCatalan6MarkerTerm (n : ℕ) : MvPolynomial (Fin 6) ℚ :=
  MvPolynomial.C (CatalanWeightingFunctions.catalanWeightQ n) *
    ∏ p ∈ PrimeEX.DehydratingPrimeEx.primeSupportFinset n,
      CatalanWeightingFunctions.localSpeciesMarker6
        (PrimeEX.PrimeExDefinitions.classifyLocalExponent
          (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p))

/-- **Factorial-Offset LPF-Owned Marked Catalan Window Polynomial `A_{B, L, r}(x; u)` (`ExactExtract.md` eq. 676):** -/
noncomputable def factorialOffsetLPFCatalanPoly (B L r : ℕ) :
    Polynomial (MvPolynomial (Fin 6) ℚ) :=
  ∑ n ∈ (Finset.Icc (B + 1) (B + L)).filter (fun m =>
      r < m ∧ Topologies.Domains.PvenDomains.unitYV4 m = r),
    Polynomial.C (integerCatalan6MarkerTerm n) *
      (Polynomial.X : Polynomial (MvPolynomial (Fin 6) ℚ)) ^ (n - B)

/-- **`P(n+1)` Version 13 (`S1ML-EQ-150`): Finite Primorial Catalan Prefix Polynomial `C_W(x)` & Window Mass `C_W`:**
    `C_W(x) = ∑_{a ∈ U_W} (χ_4(a) / a^2) * x^a` (explicitly distinguished from the infinite-exponent smooth Euler product `G_q`). -/
noncomputable def catalanPrefixPoly (W : ℕ) : Polynomial ℚ :=
  ∑ a ∈ PrimePulseGenerator.PrimeWavePulseGeneratorSource.prefixSurvivors W,
    Polynomial.C (CatalanWeightingFunctions.catalanWeightQ a) * (Polynomial.X : Polynomial ℚ) ^ a

def catalanPrefixWindowMass (W : ℕ) : ℚ :=
  ∑ a ∈ PrimePulseGenerator.PrimeWavePulseGeneratorSource.prefixSurvivors W,
    CatalanWeightingFunctions.catalanWeightQ a

/-- **`P_n+1` Part II Version 7: Paired (`+2`) Prefix Indicator `I_W(x) = [gcd(x, W) = 1] * [gcd(x + 2, W) = 1]`:** -/
def pairedPrefixIndicator (W x : ℕ) : ℤ :=
  if x.gcd W == 1 && (x + 2).gcd W == 1 then 1 else 0

/-- `ExactExtract.md` eqs. (648)–(652): Next-prime marked Euler step `D_{q'}(u) = D_q(u) * L_{q'}(u)`
    and newly admitted GPF-`q'` species increment `D_{q'}(u) - D_q(u) = D_q(u) * (L_{q'}(u) - 1)`. -/
theorem nextPrime_marked_euler_step_increment {R : Type*} [CommRing R] (D_q L_q' : R) :
    D_q * L_q' - D_q = D_q * (L_q' - 1) := by
  ring

private theorem poly_rat_sum_comp {α : Type*} [DecidableEq α] (S : Finset α)
    (f : α → Polynomial ℚ) (g : Polynomial ℚ) :
    (∑ a ∈ S, f a).comp g = ∑ a ∈ S, (f a).comp g := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.add_comp, ih]

private theorem chi4_shift_mod4_two {a W : ℕ} (hW_mod4 : W % 4 = 2) (ha_odd : a % 2 = 1) (j : ℕ) :
    Topologies.ModularSignatures.chi4Nat (a + j * W) =
      ((-1 : ℤ) ^ j) * Topologies.ModularSignatures.chi4Nat a := by
  have hW_even : W % 2 = 0 := by
    rw [show W = 2 + (2 * (W / 4)) * 2 by linarith [Nat.div_add_mod W 4], Nat.add_mul_mod_self_right]
  have h_one : ∀ y : ℕ, y % 2 = 1 →
      Topologies.ModularSignatures.chi4Nat (y + W) = -Topologies.ModularSignatures.chi4Nat y := by
    intro y hy_odd
    have hyW_odd : (y + W) % 2 = 1 := by rw [Nat.add_mod, hW_even, add_zero, Nat.mod_mod, hy_odd]
    have hlt4 : y % 4 < 4 := Nat.mod_lt y (by norm_num)
    have hm2 : (y % 4) % 2 = 1 := by
      rw [← hy_odd]; conv_rhs => rw [show y = y % 4 + (2 * (y / 4)) * 2 by linarith [Nat.div_add_mod y 4]]
      exact (Nat.add_mul_mod_self_right _ _ _).symm
    unfold Topologies.ModularSignatures.chi4Nat
    rw [hy_odd, hyW_odd, Nat.add_mod y W 4, hW_mod4]
    rcases h_eq : y % 4 with _ | _ | _ | _ | u
    · rw [h_eq] at hm2; norm_num at hm2
    · norm_num
    · rw [h_eq] at hm2; norm_num at hm2
    · norm_num
    · rw [h_eq] at hlt4; linarith
  induction j with
  | zero => simp
  | succ k ih =>
    have hk_odd : (a + k * W) % 2 = 1 := by
      rw [Nat.add_mod, Nat.mul_mod, hW_even, mul_zero, Nat.zero_mod, add_zero, Nat.mod_mod, ha_odd]
    rw [show a + (k + 1) * W = (a + k * W) + W by ring, h_one _ hk_odd, ih, pow_succ]
    ring

/-- **`P_n+1` Part III §6 Coefficientwise Exact Species Hadamard Prefix-Wave Split (`P_{qW}(x) ⊙ F(x; u)`):**
    For any species-marked weight `F : ℕ → R` (`CommRing R`, e.g. `markedCatalanPowerSeriesTrunc`),
    replicated prefix positions split identically into `qW`-surviving species `C_{qW}` plus newly `q`-struck species `Z_{q, W}`! -/
theorem exact_species_hadamard_prefix_wave_split {R : Type*} [CommRing R]
    {W q : ℕ} (hq : Nat.Prime q) (hqW : ¬ (q ∣ W)) (F : ℕ → R) :
    (∑ m ∈ PrimePulseGenerator.PrimeWavePulseGeneratorSource.prefixSurvivors (q * W), F m) +
    (∑ a ∈ PrimePulseGenerator.PrimeWavePulseGeneratorSource.prefixSurvivors W, F (q * a)) =
      ∑ m ∈ PrimePulseGenerator.PrimeWavePulseGeneratorSource.replicatedPrefix W q, F m := by
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (PrimePulseGenerator.PrimeWavePulseGeneratorSource.replicatedPrefix W q) (fun m => q ∣ m) F
  rw [PrimePulseGenerator.PrimeWavePulseGeneratorSource.filter_dvd_replicatedPrefix hq hqW,
    PrimePulseGenerator.PrimeWavePulseGeneratorSource.filter_not_dvd_replicatedPrefix hq] at hsplit
  have hmap :
      (∑ m ∈ PrimePulseGenerator.PrimeWavePulseGeneratorSource.exactStrikeSet W q hq.pos, F m) =
        ∑ a ∈ PrimePulseGenerator.PrimeWavePulseGeneratorSource.prefixSurvivors W, F (q * a) := by
    unfold PrimePulseGenerator.PrimeWavePulseGeneratorSource.exactStrikeSet
    rw [Finset.sum_map]
    rfl
  rw [hmap, add_comm] at hsplit
  exact hsplit

/-- **`P(n+1)` Version 13 & `Step35.primorial_catalan_weighted_reindex` (`S1ML-EQ-150`):** -/
theorem primorial_catalan_weighted_pnPlusOne_recurrence {W q : ℕ}
    (hW : 2 ≤ W) (hW_mod4 : W % 4 = 2) (hq : Nat.Prime q) (hqW : ¬ (q ∣ W)) :
    (∑ m ∈ (PrimePulseGenerator.PrimeWavePulseGeneratorSource.replicatedPrefix W q).filter (fun m => q ∣ m),
      Polynomial.C (CatalanWeightingFunctions.catalanWeightQ m) * (Polynomial.X : Polynomial ℚ) ^ m) =
      Polynomial.C (CatalanWeightingFunctions.catalanWeightQ q) *
        (catalanPrefixPoly W).comp ((Polynomial.X : Polynomial ℚ) ^ q) ∧
    catalanPrefixWindowMass (q * W) =
      (∑ a ∈ PrimePulseGenerator.PrimeWavePulseGeneratorSource.prefixSurvivors W,
        (Topologies.ModularSignatures.chi4Nat a : ℚ) *
          ∑ j ∈ Finset.range q, ((-1 : ℚ) ^ j) / (((a + j * W : ℕ) : ℚ) ^ 2)) -
      CatalanWeightingFunctions.catalanWeightQ q * catalanPrefixWindowMass W := by
  have hW_pos : 0 < W := by linarith
  have h_part1 :
      (∑ m ∈ (PrimePulseGenerator.PrimeWavePulseGeneratorSource.replicatedPrefix W q).filter (fun m => q ∣ m),
        Polynomial.C (CatalanWeightingFunctions.catalanWeightQ m) * (Polynomial.X : Polynomial ℚ) ^ m) =
        Polynomial.C (CatalanWeightingFunctions.catalanWeightQ q) *
          (catalanPrefixPoly W).comp ((Polynomial.X : Polynomial ℚ) ^ q) := by
    rw [PrimePulseGenerator.PrimeWavePulseGeneratorSource.filter_dvd_replicatedPrefix hq hqW]
    have hmap_poly :
        (∑ m ∈ PrimePulseGenerator.PrimeWavePulseGeneratorSource.exactStrikeSet W q hq.pos,
          Polynomial.C (CatalanWeightingFunctions.catalanWeightQ m) * (Polynomial.X : Polynomial ℚ) ^ m) =
        ∑ a ∈ PrimePulseGenerator.PrimeWavePulseGeneratorSource.prefixSurvivors W,
          Polynomial.C (CatalanWeightingFunctions.catalanWeightQ (q * a)) *
            (Polynomial.X : Polynomial ℚ) ^ (q * a) := by
      unfold PrimePulseGenerator.PrimeWavePulseGeneratorSource.exactStrikeSet
      rw [Finset.sum_map]
      rfl
    unfold catalanPrefixPoly
    rw [hmap_poly, poly_rat_sum_comp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [CatalanWeightingFunctions.catalanWeightQ_mul, Polynomial.C_mul,
      Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      ← pow_mul, mul_comm q a]
    ring
  refine ⟨h_part1, ?_⟩
  have h_had := exact_species_hadamard_prefix_wave_split hq hqW CatalanWeightingFunctions.catalanWeightQ
  have h_struck :
      (∑ a ∈ PrimePulseGenerator.PrimeWavePulseGeneratorSource.prefixSurvivors W,
        CatalanWeightingFunctions.catalanWeightQ (q * a)) =
      CatalanWeightingFunctions.catalanWeightQ q * catalanPrefixWindowMass W := by
    unfold catalanPrefixWindowMass
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => CatalanWeightingFunctions.catalanWeightQ_mul q a
  have h_rep_bij :
      (∑ m ∈ PrimePulseGenerator.PrimeWavePulseGeneratorSource.replicatedPrefix W q,
        CatalanWeightingFunctions.catalanWeightQ m) =
      ∑ a ∈ PrimePulseGenerator.PrimeWavePulseGeneratorSource.prefixSurvivors W,
        (Topologies.ModularSignatures.chi4Nat a : ℚ) *
          ∑ j ∈ Finset.range q, ((-1 : ℚ) ^ j) / (((a + j * W : ℕ) : ℚ) ^ 2) := by
    have h_prod :
        (∑ m ∈ PrimePulseGenerator.PrimeWavePulseGeneratorSource.replicatedPrefix W q,
          CatalanWeightingFunctions.catalanWeightQ m) =
        ∑ aj ∈ PrimePulseGenerator.PrimeWavePulseGeneratorSource.prefixSurvivors W ×ˢ Finset.range q,
          CatalanWeightingFunctions.catalanWeightQ (aj.1 + aj.2 * W) := by
      refine Finset.sum_bij (fun m _ => (m % W, m / W)) ?_ ?_ ?_ ?_
      · intro m hm
        rw [PrimePulseGenerator.PrimeWavePulseGeneratorSource.replicatedPrefix,
          Finset.mem_filter, Finset.mem_range] at hm
        rw [Finset.mem_product, PrimePulseGenerator.PrimeWavePulseGeneratorSource.prefixSurvivors,
          Topologies.ModularTopologies.unitResidueFinset, Finset.mem_filter, Finset.mem_range,
          Finset.mem_range]
        refine ⟨⟨Nat.mod_lt m hW_pos, ?_⟩, (Nat.div_lt_iff_lt_mul hW_pos).mpr hm.1⟩
        rw [Nat.Coprime, ← Nat.gcd_rec W m, Nat.gcd_comm]
        exact hm.2
      · intro m₁ _ m₂ _ heq
        have h1 : m₁ % W = m₂ % W := congrArg Prod.fst heq
        have h2 : m₁ / W = m₂ / W := congrArg Prod.snd heq
        rw [← Nat.div_add_mod m₁ W, ← Nat.div_add_mod m₂ W, h1, h2]
      · rintro ⟨a, j⟩ haj
        rw [Finset.mem_product, PrimePulseGenerator.PrimeWavePulseGeneratorSource.prefixSurvivors,
          Topologies.ModularTopologies.unitResidueFinset, Finset.mem_filter, Finset.mem_range,
          Finset.mem_range] at haj
        rcases haj with ⟨⟨ha_lt, ha_cop⟩, hj_lt⟩
        refine ⟨a + j * W, ?_, ?_⟩
        · rw [PrimePulseGenerator.PrimeWavePulseGeneratorSource.replicatedPrefix,
            Finset.mem_filter, Finset.mem_range]
          refine ⟨?_, ?_⟩
          · calc
              a + j * W < W + j * W := Nat.add_lt_add_right ha_lt _
              _ = (j + 1) * W := by ring
              _ ≤ q * W := Nat.mul_le_mul_right W (Nat.succ_le_of_lt hj_lt)
          · simpa [Nat.Coprime, Nat.add_mul_mod_self_right] using ha_cop
        · apply Prod.ext
          · simp [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha_lt]
          · rw [Nat.add_mul_div_right _ _ hW_pos, Nat.div_eq_of_lt ha_lt, zero_add]
      · intro m _
        dsimp only
        rw [mul_comm (m / W) W, Nat.mod_add_div]
    rw [h_prod, Finset.sum_product]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mul_sum]
    have ha_odd : a % 2 = 1 := by
      rw [PrimePulseGenerator.PrimeWavePulseGeneratorSource.prefixSurvivors,
        Topologies.ModularTopologies.unitResidueFinset, Finset.mem_filter] at ha
      have h2_dvd_W : 2 ∣ W := by
        have hdm := Nat.div_add_mod W 4
        exact ⟨2 * (W / 4) + 1, by linarith⟩
      have hnot2 : ¬ (2 ∣ a) := fun h2a =>
        (by norm_num : ¬ (2 ∣ 1)) (ha.2 ▸ Nat.dvd_gcd h2a h2_dvd_W)
      have hlt2 : a % 2 < 2 := Nat.mod_lt a (by norm_num)
      rcases eq_or_lt_of_le (Nat.zero_le (a % 2)) with h0 | hp
      · exact absurd (Nat.dvd_of_mod_eq_zero h0.symm) hnot2
      · exact le_antisymm (Nat.lt_succ_iff.mp hlt2) (Nat.succ_le_of_lt hp)
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold CatalanWeightingFunctions.catalanWeightQ
    rw [chi4_shift_mod4_two hW_mod4 ha_odd j, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
    ring
  unfold catalanPrefixWindowMass at h_struck ⊢
  linarith

private theorem unique_strike_index {W q : ℕ} (hq : Nat.Prime q) (hqW : ¬ (q ∣ W)) (y : ℕ) :
    ∃ j₀ ∈ Finset.range q, q ∣ (y + j₀ * W) ∧
      ∀ j ∈ Finset.range q, q ∣ (y + j * W) ↔ j = j₀ := by
  have hcop : Nat.Coprime q W := hq.coprime_iff_not_dvd.mpr hqW
  have h_inj : Set.InjOn (fun j => (y + j * W) % q) (↑(Finset.range q) : Set ℕ) := by
    intro j₁ hj₁ j₂ hj₂ heq
    dsimp only at heq
    rw [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
    wlog hle : j₁ ≤ j₂ generalizing j₁ j₂
    · exact (this hj₂ hj₁ heq.symm (Nat.le_of_not_ge hle)).symm
    have hdm1 := Nat.div_add_mod (y + j₁ * W) q
    have hdm2 := Nat.div_add_mod (y + j₂ * W) q
    rw [heq] at hdm1
    have hq_le : (y + j₁ * W) / q ≤ (y + j₂ * W) / q :=
      Nat.div_le_div_right (Nat.add_le_add_left (Nat.mul_le_mul_right W hle) y)
    have hdiff_W : (j₂ - j₁) * W + (y + j₁ * W) = y + j₂ * W := by
      have hsub : (j₂ - j₁) * W + j₁ * W = j₂ * W := by rw [← add_mul, Nat.sub_add_cancel hle]
      linarith
    have hdiff_q :
        q * (((y + j₂ * W) / q) - ((y + j₁ * W) / q)) + q * ((y + j₁ * W) / q) =
          q * ((y + j₂ * W) / q) := by
      rw [← mul_add, Nat.sub_add_cancel hq_le]
    have hdvd_prod : q ∣ (j₂ - j₁) * W := ⟨_, by linarith⟩
    have hdvd_diff : q ∣ (j₂ - j₁) := hcop.dvd_of_dvd_mul_right hdvd_prod
    have hlt_q : j₂ - j₁ < q := lt_of_le_of_lt (Nat.sub_le j₂ j₁) hj₂
    have hdiff_zero : j₂ - j₁ = 0 := by
      by_contra hpos
      exact (Nat.not_le_of_gt hlt_q) (Nat.le_of_dvd (Nat.pos_of_ne_zero hpos) hdvd_diff)
    have := Nat.sub_add_cancel hle
    linarith
  have h_sub : (Finset.range q).image (fun j => (y + j * W) % q) ⊆ Finset.range q := by
    intro r hr
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_range.mpr (Nat.mod_lt _ hq.pos)
  have h_eq : (Finset.range q).image (fun j => (y + j * W) % q) = Finset.range q :=
    Finset.eq_of_subset_of_card_le h_sub (by rw [Finset.card_image_of_injOn h_inj])
  have h0 : 0 ∈ (Finset.range q).image (fun j => (y + j * W) % q) := by
    rw [h_eq]; exact Finset.mem_range.mpr hq.pos
  obtain ⟨j₀, hj₀_mem, hj₀_mod⟩ := Finset.mem_image.mp h0
  refine ⟨j₀, hj₀_mem, Nat.dvd_of_mod_eq_zero hj₀_mod, ?_⟩
  intro j hj_mem
  constructor
  · intro hdvd
    exact h_inj (Finset.mem_coe.mpr hj_mem) (Finset.mem_coe.mpr hj₀_mem)
      ((Nat.mod_eq_zero_of_dvd hdvd).trans hj₀_mod.symm)
  · rintro rfl
    exact Nat.dvd_of_mod_eq_zero hj₀_mod

private theorem alt_sum_odd_eq_one :
    ∀ k : ℕ, (∑ j ∈ Finset.range (2 * k + 1), (-1 : ℤ) ^ j) = 1 := by
  intro k
  induction k with
  | zero => simp
  | succ m ih =>
    have h1 : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by ring
    rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have hp1 : (-1 : ℤ) ^ (2 * m + 1) = -1 := by
      rw [pow_add, pow_mul]; norm_num
    have hp2 : (-1 : ℤ) ^ (2 * m + 1 + 1) = 1 := by
      have hev : 2 * m + 1 + 1 = 2 * (m + 1) := by ring
      rw [hev, pow_mul]; norm_num
    rw [hp1, hp2]
    ring

/-- **`P_n+1` Part II Version 7 (Catalan Signed Paired `+2` Recurrence, `{-1, 1, 3}` Law & `2qW` Period):** -/
theorem paired_catalan_signed_pnPlusOne_cycle {W q x : ℕ}
    (hW_mod4 : W % 4 = 2) (hq : Nat.Prime q) (hq3 : 3 ≤ q) (hqW : ¬ (q ∣ W)) :
    (∑ j ∈ Finset.range q, pairedPrefixIndicator (q * W) (x + j * W)) =
      ((q : ℤ) - 2) * pairedPrefixIndicator W x ∧
    Topologies.ModularSignatures.chi4Nat (x + 2 * q * W) *
      pairedPrefixIndicator (q * W) (x + 2 * q * W) =
      Topologies.ModularSignatures.chi4Nat x * pairedPrefixIndicator (q * W) x ∧
    (pairedPrefixIndicator W x = 1 →
      let S_alt := ∑ j ∈ Finset.range q, ((-1 : ℤ) ^ j) * pairedPrefixIndicator (q * W) (x + j * W)
      S_alt = -1 ∨ S_alt = 1 ∨ S_alt = 3) := by
  obtain ⟨a₀, ha₀_mem, ha₀_dvd, ha₀_iff⟩ := unique_strike_index hq hqW x
  obtain ⟨b₀, hb₀_mem, hb₀_dvd, hb₀_iff⟩ := unique_strike_index hq hqW (x + 2)
  have hab_ne : a₀ ≠ b₀ := fun heq => by
    subst heq
    have hsub : q ∣ 2 := by
      have hd := Nat.dvd_sub hb₀_dvd ha₀_dvd
      rwa [show x + 2 + a₀ * W = 2 + (x + a₀ * W) by ring, Nat.add_sub_cancel] at hd
    linarith [Nat.le_of_dvd (by norm_num) hsub]
  have h_ind_iff : ∀ M y : ℕ,
      pairedPrefixIndicator M y = 1 ↔ Nat.Coprime y M ∧ Nat.Coprime (y + 2) M := by
    intro M y; unfold pairedPrefixIndicator
    by_cases h : y.gcd M == 1 && (y + 2).gcd M == 1
    · simp only [h, ↓reduceIte, true_iff]; rwa [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h
    · simp only [h, Bool.false_eq_true, ↓reduceIte, zero_ne_one, false_iff]
      exact fun hc => h (by simp [hc.1, hc.2])
  have h_ind_01 : ∀ M y : ℕ, pairedPrefixIndicator M y = 1 ∨ pairedPrefixIndicator M y = 0 := by
    intro M y; unfold pairedPrefixIndicator; split_ifs <;> simp
  have h_ind_step : ∀ j ∈ Finset.range q,
      pairedPrefixIndicator (q * W) (x + j * W) =
        if pairedPrefixIndicator W x = 1 ∧ j ≠ a₀ ∧ j ≠ b₀ then 1 else 0 := by
    intro j hj
    have h_iff_qW : pairedPrefixIndicator (q * W) (x + j * W) = 1 ↔
        pairedPrefixIndicator W x = 1 ∧ j ≠ a₀ ∧ j ≠ b₀ := by
      rw [h_ind_iff, h_ind_iff, Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right]
      have hgx : Nat.Coprime (x + j * W) W ↔ Nat.Coprime x W := by simp [Nat.Coprime]
      have hgx2 : Nat.Coprime (x + j * W + 2) W ↔ Nat.Coprime (x + 2) W := by
        rw [show x + j * W + 2 = (x + 2) + j * W by ring]; simp [Nat.Coprime]
      have hq1 : Nat.Coprime (x + j * W) q ↔ j ≠ a₀ := by
        rw [Nat.coprime_comm, hq.coprime_iff_not_dvd, ha₀_iff j hj]
      have hq2 : Nat.Coprime (x + j * W + 2) q ↔ j ≠ b₀ := by
        rw [show x + j * W + 2 = (x + 2) + j * W by ring, Nat.coprime_comm, hq.coprime_iff_not_dvd, hb₀_iff j hj]
      rw [hgx, hgx2, hq1, hq2]; tauto
    rcases h_ind_01 (q * W) (x + j * W) with h1 | h0
    · simp [h1, h_iff_qW.mp h1]
    · have hnot : ¬ (pairedPrefixIndicator W x = 1 ∧ j ≠ a₀ ∧ j ≠ b₀) :=
        fun hc => by linarith [h_iff_qW.mpr hc]
      simp [h0, hnot]
  have hb_er : b₀ ∈ (Finset.range q).erase a₀ := Finset.mem_erase.mpr ⟨hab_ne.symm, hb₀_mem⟩
  have hfilt_eq : (Finset.range q).filter (fun j => j ≠ a₀ ∧ j ≠ b₀) = ((Finset.range q).erase a₀).erase b₀ := by
    ext j; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
  have h_part1 :
      (∑ j ∈ Finset.range q, pairedPrefixIndicator (q * W) (x + j * W)) =
        ((q : ℤ) - 2) * pairedPrefixIndicator W x := by
    rw [Finset.sum_congr rfl h_ind_step]
    by_cases hw1 : pairedPrefixIndicator W x = 1
    · rw [hw1, mul_one]; simp only [true_and, ← Finset.sum_filter, hfilt_eq]; simp only [Finset.sum_const, Int.nsmul_eq_mul, mul_one]
      have hc1 : ((Finset.range q).erase a₀).card + 1 = q := by simpa using Finset.card_erase_add_one ha₀_mem
      have hc2 := Finset.card_erase_add_one hb_er
      have hcard : (((Finset.range q).erase a₀).erase b₀).card + 2 = q := by linarith
      have hcz : ((((Finset.range q).erase a₀).erase b₀).card : ℤ) + 2 = (q : ℤ) := by exact_mod_cast hcard
      linarith
    · simp [(h_ind_01 W x).resolve_left hw1]
  have h_part2 :
      Topologies.ModularSignatures.chi4Nat (x + 2 * q * W) *
        pairedPrefixIndicator (q * W) (x + 2 * q * W) =
        Topologies.ModularSignatures.chi4Nat x * pairedPrefixIndicator (q * W) x := by
    have hdmW := Nat.div_add_mod W 4; rw [hW_mod4] at hdmW
    have ht4 : 2 * q * W = (q * (2 * (W / 4) + 1)) * 4 := by nlinarith
    have hchi : Topologies.ModularSignatures.chi4Nat (x + 2 * q * W) = Topologies.ModularSignatures.chi4Nat x := by
      unfold Topologies.ModularSignatures.chi4Nat
      rw [show (x + 2 * q * W) % 4 = x % 4 by rw [ht4, Nat.add_mul_mod_self_right],
        show (x + 2 * q * W) % 2 = x % 2 by rw [show 2 * q * W = (q * W) * 2 by ring, Nat.add_mul_mod_self_right]]
    have hind : pairedPrefixIndicator (q * W) (x + 2 * q * W) = pairedPrefixIndicator (q * W) x := by
      unfold pairedPrefixIndicator
      rw [show (x + 2 * q * W).gcd (q * W) = x.gcd (q * W) by rw [show x + 2 * q * W = x + 2 * (q * W) by ring]; simp,
        show (x + 2 * q * W + 2).gcd (q * W) = (x + 2).gcd (q * W) by rw [show x + 2 * q * W + 2 = (x + 2) + 2 * (q * W) by ring]; simp]
    rw [hchi, hind]
  refine ⟨h_part1, h_part2, fun hw1 => ?_⟩
  dsimp only
  have h_sum_rw :
      (∑ j ∈ Finset.range q, ((-1 : ℤ) ^ j) * pairedPrefixIndicator (q * W) (x + j * W)) =
        ∑ j ∈ ((Finset.range q).erase a₀).erase b₀, (-1 : ℤ) ^ j := by
    have hcongr : (∑ j ∈ Finset.range q, ((-1 : ℤ) ^ j) * pairedPrefixIndicator (q * W) (x + j * W)) =
        ∑ j ∈ Finset.range q, if j ≠ a₀ ∧ j ≠ b₀ then (-1 : ℤ) ^ j else 0 :=
      Finset.sum_congr rfl fun j hj => by rw [h_ind_step j hj]; simp only [hw1, true_and]; split_ifs <;> ring
    rw [hcongr, ← Finset.sum_filter, hfilt_eq]
  have h_peel1 := Finset.add_sum_erase ((Finset.range q).erase a₀) (fun j => (-1 : ℤ) ^ j) hb_er
  have h_peel2 := Finset.add_sum_erase (Finset.range q) (fun j => (-1 : ℤ) ^ j) ha₀_mem
  have hq_odd : q % 2 = 1 := hq.eq_two_or_odd.resolve_left (by linarith)
  have h_tot1 : (∑ j ∈ Finset.range q, (-1 : ℤ) ^ j) = 1 := by
    conv_lhs => rw [← Nat.div_add_mod q 2, hq_odd]
    exact alt_sum_odd_eq_one (q / 2)
  have h_pm : ∀ m : ℕ, (-1 : ℤ) ^ m = 1 ∨ (-1 : ℤ) ^ m = -1 := fun m => by
    induction m with
    | zero => exact Or.inl rfl
    | succ k ih => rw [pow_succ]; rcases ih with h | h <;> norm_num [h]
  rw [show (∑ j ∈ Finset.range q, ((-1 : ℤ) ^ j) * pairedPrefixIndicator (q * W) (x + j * W)) =
    1 - (-1 : ℤ) ^ a₀ - (-1 : ℤ) ^ b₀ by rw [h_sum_rw]; linarith]
  rcases h_pm a₀ with ha | ha <;> rcases h_pm b₀ with hb | hb <;> norm_num [ha, hb]

private theorem eDepthExec_prime_pow_self {q : ℕ} (hq : Nat.Prime q) (e : ℕ) :
    Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec (q ^ e) q = e := by
  obtain ⟨hd, hnot⟩ := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec (pow_pos hq.pos e) hq.two_le
  apply le_antisymm
  · by_contra hgt
    have hle := Nat.le_of_dvd (pow_pos hq.pos e) (dvd_trans (pow_dvd_pow q (Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt))) hd)
    have hlt : q ^ e < q ^ (e + 1) := by rw [pow_succ]; exact lt_mul_of_one_lt_right (pow_pos hq.pos e) hq.one_lt
    exact not_lt_of_ge hle hlt
  · by_contra hgt; exact hnot (pow_dvd_pow q (Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)))

private theorem eDepthExec_prime_pow_other {q p : ℕ} (hq : Nat.Prime q) (hp : Nat.Prime p) (hpq : p ≠ q) (e : ℕ) :
    Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec (q ^ e) p = 0 := by
  obtain ⟨hd, _⟩ := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec (pow_pos hq.pos e) hp.two_le
  by_contra hpos
  exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow (dvd_trans (dvd_pow_self p hpos) hd)))

private theorem mem_oddSmoothBoundedSet_iff
    {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p ∧ 3 ≤ p) {E_max n : ℕ} :
    n ∈ oddSmoothBoundedSet S E_max ↔
      1 ≤ n ∧
      ∀ p ∈ Topologies.Domains.ExactExponentDomains_PrimeEx.primeDivisorSupport n,
        p ∈ S ∧ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p ≤ E_max := by
  unfold oddSmoothBoundedSet
  simp only [Finset.mem_filter, Finset.mem_Icc, beq_iff_eq]
  refine ⟨fun ⟨⟨hn1, _⟩, _, hsm⟩ => ⟨hn1, hsm⟩, fun ⟨hn1, hsm⟩ => ?_⟩
  have hn_odd : n % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · exfalso
      have h2_mem := (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hn1).mpr
        ⟨by norm_num, Nat.dvd_of_mod_eq_zero h0⟩
      linarith [(hS 2 (hsm 2 h2_mem).1).2]
    · exact h1
  rw [Finset.filter_eq_self.mpr fun p hp => by linarith [(hS p hp).2]]
  have h_reh := PrimeEX.RehydratingPrimeEx.rehydrateValue_dehydrateNat_eq hn1
  unfold PrimeEX.RehydratingPrimeEx.rehydrateValue PrimeEX.RehydratingPrimeEx.rehydrateR
    PrimeEX.RehydratingPrimeEx.rehydrateS PrimeEX.RehydratingPrimeEx.rehydrateC at h_reh
  rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib] at h_reh
  have h_prod_n : (∏ p ∈ Topologies.Domains.ExactExponentDomains_PrimeEx.primeDivisorSupport n,
      p ^ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p) = n :=
    (Finset.prod_congr rfl fun p _ => PrimeEX.ExSquareExCubeAbsorbers.local_factors_prod_eq_pow p _).symm.trans h_reh
  refine ⟨⟨hn1, ?_⟩, hn_odd, hsm⟩
  rw [← h_prod_n]
  exact (Finset.prod_le_prod fun p hp => Nat.pow_le_pow_right (hS p (hsm p hp).1).1.pos (hsm p hp).2).trans
    (Finset.prod_le_prod_of_subset_of_one_le (fun p hp => (hsm p hp).1) fun p hp _ =>
      Nat.one_le_pow E_max p (hS p hp).1.pos)

private theorem oddSmoothBoundedSet_prod_induction {M : Type*} [CommSemiring M]
    (g : ℕ → M) (loc : ℕ → ℕ → M) (hg1 : g 1 = 1)
    (hg_mul : ∀ {m q e : ℕ}, 1 ≤ m → Nat.Prime q → 3 ≤ q → ¬ (q ∣ m) → 1 ≤ e →
      g (q ^ e * m) = g m * loc q e)
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p ∧ 3 ≤ p) (E_max : ℕ) :
    (∑ n ∈ oddSmoothBoundedSet S E_max, g n) =
      ∏ p ∈ S, (1 + ∑ e ∈ Finset.Icc 1 E_max, loc p e) := by
  induction S using Finset.induction_on with
  | empty =>
    have hset1 : oddSmoothBoundedSet ∅ E_max = {1} := by
      ext n; rw [mem_oddSmoothBoundedSet_iff (by simp), Finset.mem_singleton]
      refine ⟨fun ⟨hn1, hemp⟩ => ?_, fun h => ?_⟩
      · rcases eq_or_lt_of_le hn1 with rfl | hgt1
        · rfl
        · exact absurd (hemp n.minFac ((Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hn1).mpr
            ⟨Nat.minFac_prime (by linarith), Nat.minFac_dvd n⟩)).1 (Finset.notMem_empty _)
      · subst h; exact ⟨le_rfl, fun p hp => absurd
          ((Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff le_rfl).mp hp).2
          ((Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff le_rfl).mp hp).1.not_dvd_one⟩
    rw [hset1, Finset.sum_singleton, hg1, Finset.prod_empty]
  | @insert q s hqs ih =>
    have hq : Nat.Prime q ∧ 3 ≤ q := hS q (Finset.mem_insert_self q s)
    have hs : ∀ p ∈ s, Nat.Prime p ∧ 3 ≤ p := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert hqs, ← ih hs]
    have h_loc_eq : (1 + ∑ e ∈ Finset.Icc 1 E_max, loc q e) =
        ∑ e ∈ Finset.range (E_max + 1), if e = 0 then 1 else loc q e := by
      have hrng : Finset.range (E_max + 1) = insert 0 (Finset.Icc 1 E_max) := by
        ext e; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
        exact ⟨fun hlt => (eq_or_lt_of_le (Nat.zero_le e)).elim (fun h => Or.inl h.symm)
          (fun he1 => Or.inr ⟨Nat.succ_le_of_lt he1, Nat.lt_succ_iff.mp hlt⟩),
          fun h => h.elim (fun h0 => h0 ▸ Nat.succ_pos _) (fun ⟨_, he⟩ => Nat.lt_succ_of_le he)⟩
      rw [hrng, Finset.sum_insert (by simp)]; simp only [↓reduceIte]; congr 1
      exact Finset.sum_congr rfl fun e he => by simp [show e ≠ 0 by linarith [(Finset.mem_Icc.mp he).1]]
    rw [h_loc_eq, mul_comm _ (∑ n ∈ oddSmoothBoundedSet s E_max, g n), Finset.sum_mul]
    simp_rw [Finset.mul_sum, ← Finset.sum_product']
    refine Finset.sum_bij
      (fun n _ => (n / q ^ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n q,
        Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n q))
      ?_ ?_ ?_ ?_
    · intro n hn
      rcases (mem_oddSmoothBoundedSet_iff hS).mp hn with ⟨hn1, hn_sm⟩
      set e := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n q
      obtain ⟨hqe_dvd, hqe_not⟩ := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec hn1 hq.1.two_le
      have he_le : e ≤ E_max := (eq_or_lt_of_le (Nat.zero_le e)).elim (fun h => h ▸ Nat.zero_le _)
        fun he_pos => (hn_sm q ((Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hn1).mpr
          ⟨hq.1, dvd_trans (dvd_pow_self q (Nat.ne_of_gt he_pos)) hqe_dvd⟩)).2
      set m := n / q ^ e
      have hmul : q ^ e * m = n := Nat.mul_div_cancel' hqe_dvd
      have hm1 : 1 ≤ m := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hmul; linarith
      have hq_not_m : ¬ (q ∣ m) := fun hqm => by
        apply hqe_not; rw [pow_succ]; (conv_rhs => rw [← hmul]); exact mul_dvd_mul_left (q ^ e) hqm
      rw [Finset.mem_product, mem_oddSmoothBoundedSet_iff hs, Finset.mem_range]
      refine ⟨⟨hm1, fun p hp_m => ?_⟩, Nat.lt_succ_of_le he_le⟩
      obtain ⟨hp_pr, hp_dvd_m⟩ := (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hm1).mp hp_m
      have hp_ne_q : p ≠ q := fun heq => hq_not_m (heq ▸ hp_dvd_m)
      obtain ⟨hp_ins, hp_le⟩ := hn_sm p ((Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hn1).mpr
        ⟨hp_pr, dvd_trans hp_dvd_m ⟨q ^ e, by linarith⟩⟩)
      have he_eq : Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec m p =
          Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p := by
        conv_rhs => rw [← hmul]
        rw [Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_mul (pow_pos hq.1.pos e) hm1 hp_pr,
          eDepthExec_prime_pow_other hq.1 hp_pr hp_ne_q e, zero_add]
      exact ⟨(Finset.mem_insert.mp hp_ins).resolve_left hp_ne_q, he_eq ▸ hp_le⟩
    · intro n₁ hn₁ n₂ hn₂ heq
      rw [mem_oddSmoothBoundedSet_iff hS] at hn₁ hn₂
      obtain ⟨hd₁, _⟩ := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec hn₁.1 hq.1.two_le
      obtain ⟨hd₂, _⟩ := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec hn₂.1 hq.1.two_le
      have he1 := congrArg Prod.fst heq; have he2 := congrArg Prod.snd heq; dsimp only at he1 he2
      rw [← Nat.mul_div_cancel' hd₁, ← Nat.mul_div_cancel' hd₂, he1, he2]
    · rintro ⟨m, e⟩ hme
      rw [Finset.mem_product, mem_oddSmoothBoundedSet_iff hs, Finset.mem_range] at hme
      rcases hme with ⟨⟨hm1, hm_sm⟩, he_lt⟩
      have hq_not_m : ¬ (q ∣ m) := fun hqm => hqs (hm_sm q
        ((Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hm1).mpr ⟨hq.1, hqm⟩)).1
      have he_m0 : Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec m q = 0 := by
        obtain ⟨hd, _⟩ := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec hm1 hq.1.two_le
        by_contra hpos; exact hq_not_m (dvd_trans (dvd_pow_self q hpos) hd)
      have hn1 : 1 ≤ m * q ^ e := Nat.mul_pos hm1 (pow_pos hq.1.pos e)
      have he_prod : Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec (m * q ^ e) q = e := by
        rw [Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_mul hm1 (pow_pos hq.1.pos e) hq.1,
          he_m0, eDepthExec_prime_pow_self hq.1 e, zero_add]
      refine ⟨m * q ^ e, (mem_oddSmoothBoundedSet_iff hS).mpr ⟨hn1, fun p hp_mem => ?_⟩,
        Prod.ext (by simp [he_prod, Nat.mul_div_left m (pow_pos hq.1.pos e)]) he_prod⟩
      obtain ⟨hp_pr, hp_dvd⟩ := (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hn1).mp hp_mem
      by_cases hpq : p = q
      · rw [hpq, he_prod]; exact ⟨Finset.mem_insert_self q s, Nat.lt_succ_iff.mp he_lt⟩
      · rcases hp_pr.dvd_mul.mp hp_dvd with hpm | hpqe
        · have hpm_mem := (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hm1).mpr ⟨hp_pr, hpm⟩
          have he_p : Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec (m * q ^ e) p =
              Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec m p := by
            rw [Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_mul hm1 (pow_pos hq.1.pos e) hp_pr,
              eDepthExec_prime_pow_other hq.1 hp_pr hpq e, add_zero]
          exact ⟨Finset.mem_insert_of_mem (hm_sm p hpm_mem).1, he_p ▸ (hm_sm p hpm_mem).2⟩
        · exact absurd ((Nat.prime_dvd_prime_iff_eq hp_pr hq.1).mp (hp_pr.dvd_of_dvd_pow hpqe)) hpq
    · intro n hn
      rw [mem_oddSmoothBoundedSet_iff hS] at hn
      set e := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n q
      obtain ⟨hqe_dvd, hqe_not⟩ := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec hn.1 hq.1.two_le
      set m := n / q ^ e
      have hmul : q ^ e * m = n := Nat.mul_div_cancel' hqe_dvd
      have hm1 : 1 ≤ m := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hmul; linarith [hn.1]
      have hq_not_m : ¬ (q ∣ m) := fun hqm => by
        apply hqe_not; rw [pow_succ]; (conv_rhs => rw [← hmul]); exact mul_dvd_mul_left (q ^ e) hqm
      dsimp only
      rcases eq_or_lt_of_le (Nat.zero_le e) with he0 | he_pos
      · have hm_eq_n : m = n := by rw [← he0, pow_zero, one_mul] at hmul; exact hmul
        simp [← he0, hm_eq_n]
      · simp only [Nat.ne_of_gt he_pos, ↓reduceIte]; rw [← hmul]
        exact hg_mul hm1 hq.1 hq.2 hq_not_m (Nat.succ_le_of_lt he_pos)

private theorem prime_pow_eDepth_and_support {m q e : ℕ}
    (hm1 : 1 ≤ m) (hq : Nat.Prime q) (hq_not_m : ¬ (q ∣ m)) (he1 : 1 ≤ e) :
    PrimeEX.DehydratingPrimeEx.primeSupportFinset (q ^ e * m) =
      insert q (PrimeEX.DehydratingPrimeEx.primeSupportFinset m) ∧
    q ∉ PrimeEX.DehydratingPrimeEx.primeSupportFinset m ∧
    Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec (q ^ e * m) q = e ∧
    ∀ p ∈ PrimeEX.DehydratingPrimeEx.primeSupportFinset m,
      Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec (q ^ e * m) p =
        Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec m p := by
  have hn1 : 1 ≤ q ^ e * m := Nat.mul_pos (pow_pos hq.pos e) hm1
  have he_m0 : Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec m q = 0 := by
    obtain ⟨hd, _⟩ := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec hm1 hq.two_le
    by_contra hpos; exact hq_not_m (dvd_trans (dvd_pow_self q hpos) hd)
  have hq_notin : q ∉ PrimeEX.DehydratingPrimeEx.primeSupportFinset m := fun h =>
    hq_not_m ((Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hm1).mp h).2
  refine ⟨?_, hq_notin, ?_, ?_⟩
  · ext p; unfold PrimeEX.DehydratingPrimeEx.primeSupportFinset
    rw [Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hn1, Finset.mem_insert,
      Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hm1]
    constructor
    · rintro ⟨hp_pr, hpn⟩
      by_cases hpq : p = q
      · exact Or.inl hpq
      · refine Or.inr ⟨hp_pr, (hp_pr.dvd_mul.mp hpn).resolve_left fun h1 =>
          hpq ((Nat.prime_dvd_prime_iff_eq hp_pr hq).mp (hp_pr.dvd_of_dvd_pow h1))⟩
    · rintro (rfl | ⟨hp_pr, hpm⟩)
      · exact ⟨hq, dvd_mul_of_dvd_left (dvd_pow_self _ (Nat.ne_of_gt he1)) m⟩
      · exact ⟨hp_pr, dvd_mul_of_dvd_right hpm (q ^ e)⟩
  · rw [Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_mul (pow_pos hq.pos e) hm1 hq,
      eDepthExec_prime_pow_self hq e, he_m0, add_zero]
  · intro p hpm
    have hp_pr := ((Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hm1).mp hpm).1
    rw [Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_mul (pow_pos hq.pos e) hm1 hp_pr,
      eDepthExec_prime_pow_other hq hp_pr (fun h => hq_notin (h ▸ hpm)) e, zero_add]

/-- **`CC-2` (Physical Cardinal Series `F(1; u)` = Multiplicative Euler Product `D_6(u)` on Smooth Truncations):** -/
theorem cc2_smooth_cardinal_eval_one_eq_sixMarker_euler
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p ∧ 3 ≤ p) (E_max : ℕ) :
    (∑ n ∈ oddSmoothBoundedSet S E_max, integerCatalan6MarkerTerm n) =
      ∏ p ∈ S, localCatalan6MarkerTrunc p E_max := by
  have hg1 : integerCatalan6MarkerTerm 1 = 1 := by
    unfold integerCatalan6MarkerTerm PrimeEX.DehydratingPrimeEx.primeSupportFinset
    have hemp : Topologies.Domains.ExactExponentDomains_PrimeEx.primeDivisorSupport 1 = ∅ := by
      ext p; rw [Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff le_rfl]
      simp only [Finset.notMem_empty, iff_false, not_and]; exact fun hpr hd => hpr.not_dvd_one hd
    have hw1 : CatalanWeightingFunctions.catalanWeightQ 1 = 1 := by
      unfold CatalanWeightingFunctions.catalanWeightQ Topologies.ModularSignatures.chi4Nat; norm_num
    rw [hemp, hw1]; simp
  exact oddSmoothBoundedSet_prod_induction integerCatalan6MarkerTerm
    (fun p e => MvPolynomial.C (CatalanWeightingFunctions.catalanWeightQ (p ^ e)) *
      CatalanWeightingFunctions.localSpeciesMarker6 (PrimeEX.PrimeExDefinitions.classifyLocalExponent e))
    hg1
    (fun {m q e} hm1 hq _ hq_not_m he1 => by
      obtain ⟨hsupp, hq_notin, he_q, he_other⟩ := prime_pow_eDepth_and_support hm1 hq hq_not_m he1
      unfold integerCatalan6MarkerTerm
      rw [CatalanWeightingFunctions.catalanWeightQ_mul, mul_comm _ (CatalanWeightingFunctions.catalanWeightQ m),
        map_mul, hsupp, Finset.prod_insert hq_notin, he_q]
      have hcongr : (∏ p ∈ PrimeEX.DehydratingPrimeEx.primeSupportFinset m,
          CatalanWeightingFunctions.localSpeciesMarker6
            (PrimeEX.PrimeExDefinitions.classifyLocalExponent
              (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec (q ^ e * m) p))) =
        ∏ p ∈ PrimeEX.DehydratingPrimeEx.primeSupportFinset m,
          CatalanWeightingFunctions.localSpeciesMarker6
            (PrimeEX.PrimeExDefinitions.classifyLocalExponent
              (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec m p)) :=
        Finset.prod_congr rfl fun p hp => by rw [he_other p hp]
      rw [hcongr]; ring)
    S hS E_max

/-- `ExactExtract.md` eqs. (331)–(339): On any smooth cutoff `U ≥ ∏_{3 ≤ p ≤ q prime} p^K` and `k ≤ K`,
    the `t^k` coefficient of `catalanOmegaDepthPoly q K` equals `catalanBigOmegaCoeff q U k`. -/
theorem catalanOmegaDepthPoly_coeff_eq_catalanBigOmegaCoeff {q K U k : ℕ}
    (hkK : k ≤ K)
    (hU : (∏ p ∈ (Finset.Icc 3 q).filter
      (fun r => Topologies.Domains.PvenDomains.detectionZeroSupport r == ∅), p ^ K) ≤ U) :
    (catalanOmegaDepthPoly q K).coeff k = catalanBigOmegaCoeff q U k := by
  set S_q := (Finset.Icc 3 q).filter
    (fun r => Topologies.Domains.PvenDomains.detectionZeroSupport r == ∅)
  have hSq : ∀ p ∈ S_q, Nat.Prime p ∧ 3 ≤ p := by
    intro p hp
    obtain ⟨hp_icc, hp_det⟩ := Finset.mem_filter.mp hp
    have hp3 : 3 ≤ p := (Finset.mem_Icc.mp hp_icc).1
    have hdet_empty : Topologies.Domains.PvenDomains.detectionZeroSupport p = ∅ :=
      beq_iff_eq.mp hp_det
    exact ⟨(Topologies.Domains.PvenDomains.c04_prime_iff_unit_terminal (by linarith)).1.mpr hdet_empty, hp3⟩
  have hcw_pow : ∀ p e : ℕ,
      CatalanWeightingFunctions.catalanWeightQ (p ^ e) =
        (CatalanWeightingFunctions.catalanWeightQ p) ^ e := by
    intro p e; induction e with
    | zero =>
      unfold CatalanWeightingFunctions.catalanWeightQ Topologies.ModularSignatures.chi4Nat; norm_num
    | succ d ih => rw [pow_succ, CatalanWeightingFunctions.catalanWeightQ_mul, ih, pow_succ]
  have hpoly_eq : catalanOmegaDepthPoly q K =
      ∑ n ∈ oddSmoothBoundedSet S_q K,
        Polynomial.C (CatalanWeightingFunctions.catalanWeightQ n) *
          (Polynomial.X : Polynomial ℚ) ^ (Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega n) := by
    symm
    have hg1 : Polynomial.C (CatalanWeightingFunctions.catalanWeightQ 1) *
        (Polynomial.X : Polynomial ℚ) ^ (Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega 1) = 1 := by
      have hb0 : Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega 1 = 0 := rfl
      have hw1 : CatalanWeightingFunctions.catalanWeightQ 1 = 1 := by
        unfold CatalanWeightingFunctions.catalanWeightQ Topologies.ModularSignatures.chi4Nat; norm_num
      rw [hb0, hw1]; simp
    have hind := oddSmoothBoundedSet_prod_induction
      (fun n => Polynomial.C (CatalanWeightingFunctions.catalanWeightQ n) *
        (Polynomial.X : Polynomial ℚ) ^ (Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega n))
      (fun p e => (Polynomial.C (CatalanWeightingFunctions.catalanWeightQ p) * (Polynomial.X : Polynomial ℚ)) ^ e)
      hg1
      (fun {m p e} hm1 hp hp3 hp_not_m he1 => by
        obtain ⟨hsupp, hp_notin, he_p, he_other⟩ := prime_pow_eDepth_and_support hm1 hp hp_not_m he1
        have hbom : Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega (p ^ e * m) =
            e + Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega m := by
          unfold Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega
          unfold PrimeEX.DehydratingPrimeEx.primeSupportFinset at hsupp hp_notin he_other
          rw [hsupp, Finset.sum_insert hp_notin, he_p]
          congr 1
          exact Finset.sum_congr rfl fun r hr => he_other r hr
        rw [CatalanWeightingFunctions.catalanWeightQ_mul, hcw_pow, hbom,
          map_mul, map_pow, pow_add, mul_pow]
        ring)
      S_q hSq K
    rw [hind]
    unfold catalanOmegaDepthPoly
    refine Finset.prod_congr rfl fun p _ => ?_
    have hrng : Finset.range (K + 1) = insert 0 (Finset.Icc 1 K) := by
      ext e; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      exact ⟨fun hlt => (eq_or_lt_of_le (Nat.zero_le e)).elim (fun h => Or.inl h.symm)
        (fun he1 => Or.inr ⟨Nat.succ_le_of_lt he1, Nat.lt_succ_iff.mp hlt⟩),
        fun h => h.elim (fun h0 => h0 ▸ Nat.succ_pos _) (fun ⟨_, he⟩ => Nat.lt_succ_of_le he)⟩
    rw [hrng, Finset.sum_insert (by simp), pow_zero]
  rw [hpoly_eq]
  change Polynomial.lcoeff ℚ k (∑ n ∈ oddSmoothBoundedSet S_q K, _) = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
  unfold catalanBigOmegaCoeff
  congr 1
  ext m
  simp only [Finset.mem_filter, Finset.mem_Icc, beq_iff_eq]
  constructor
  · rintro ⟨hm_sm, hbm_k⟩
    obtain ⟨hm1, hsm⟩ := (mem_oddSmoothBoundedSet_iff hSq).mp hm_sm
    have hm_odd : m % 2 = 1 := by
      unfold oddSmoothBoundedSet at hm_sm
      exact beq_iff_eq.mp (Finset.mem_filter.mp hm_sm).2.1
    have hSq_filt : S_q.filter (2 ≤ ·) = S_q :=
      Finset.filter_eq_self.mpr fun p hp => by linarith [(hSq p hp).2]
    have hm_le_prod : m ≤ ∏ p ∈ S_q, p ^ K := by
      unfold oddSmoothBoundedSet at hm_sm
      have h := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm_sm).1).2
      rwa [hSq_filt] at h
    refine ⟨⟨hm1, hm_le_prod.trans hU⟩, hm_odd, fun r hr => ?_, hbm_k.symm⟩
    exact (Finset.mem_Icc.mp (Finset.mem_filter.mp (hsm r hr).1).1).2
  · rintro ⟨⟨hm1, _⟩, hm_odd, hr_le_q, hbm_k⟩
    refine ⟨(mem_oddSmoothBoundedSet_iff hSq).mpr ⟨hm1, fun p hp => ?_⟩, hbm_k.symm⟩
    obtain ⟨hp_pr, hp_dvd⟩ :=
      (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hm1).mp hp
    have hp_ne2 : p ≠ 2 := fun h2 => by
      have : m % 2 = 0 := Nat.mod_eq_zero_of_dvd (h2 ▸ hp_dvd)
      linarith
    have hp3 : 3 ≤ p := lt_of_le_of_ne hp_pr.two_le hp_ne2.symm
    have hp_det : Topologies.Domains.PvenDomains.detectionZeroSupport p == ∅ :=
      beq_iff_eq.mpr ((Topologies.Domains.PvenDomains.c04_prime_iff_unit_terminal (by linarith)).1.mp hp_pr)
    have hp_in_Sq : p ∈ S_q :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp3, hr_le_q p hp⟩, hp_det⟩
    have he_le_bm : Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec m p ≤
        Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega m :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hp
    exact ⟨hp_in_Sq, he_le_bm.trans (hbm_k ▸ hkK)⟩

/-- Coefficient extraction for `factorialOffsetLPFCatalanPoly` (`ExactExtract.md` eq. 676):
    for every `d ≥ 1`, `[x^d] A_{B, L, r}(x; u)` equals `integerCatalan6MarkerTerm (B + d)` iff `d ≤ L`,
    `r < B + d`, and `unitYV4 (B + d) = r`. -/
theorem factorialOffsetLPFCatalanPoly_coeff {B L r d : ℕ} (hd1 : 1 ≤ d) :
    (factorialOffsetLPFCatalanPoly B L r).coeff d =
      if d ≤ L ∧ r < B + d ∧ Topologies.Domains.PvenDomains.unitYV4 (B + d) = r then
        integerCatalan6MarkerTerm (B + d)
      else 0 := by
  unfold factorialOffsetLPFCatalanPoly
  change Polynomial.lcoeff (MvPolynomial (Fin 6) ℚ) d (∑ _ ∈ _, _) = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
  set F := (Finset.Icc (B + 1) (B + L)).filter
    (fun m => r < m ∧ Topologies.Domains.PvenDomains.unitYV4 m = r)
  by_cases hcond : d ≤ L ∧ r < B + d ∧ Topologies.Domains.PvenDomains.unitYV4 (B + d) = r
  · have hmem : B + d ∈ F :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by linarith, by linarith [hcond.1]⟩, hcond.2.1, hcond.2.2⟩
    rw [ite_eq_left_iff.mpr fun h => absurd hcond h,
      Finset.sum_eq_single (B + d)]
    · simp
    · intro n hn hne
      have hB_le : B + 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
      have hne_sub : d ≠ n - B := fun heq => hne (by linarith [Nat.sub_add_cancel (by linarith : B ≤ n)])
      simp [hne_sub]
    · intro hnot; exact absurd hmem hnot
  · rw [ite_eq_right_iff.mpr fun h => absurd h hcond]
    refine Finset.sum_eq_zero fun n hn => ?_
    obtain ⟨hn_icc, hnr, hny⟩ := Finset.mem_filter.mp hn
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hn_icc
    have hne_sub : d ≠ n - B := by
      intro heq
      have hn_eq : B + d = n := by linarith [Nat.sub_add_cancel (by linarith : B ≤ n)]
      exact hcond ⟨by linarith, hn_eq ▸ hnr, hn_eq ▸ hny⟩
    simp [hne_sub]

/-- **`ExactExtract.md` lines 870–880 (Factorial vs. Primorial `χ_4` Sign Inversion Law):** -/
theorem factorial_preserves_and_primorial_flips_chi4_sign {m W s : ℕ}
    (hm : 4 ≤ m) (hW_mod4 : W % 4 = 2) (hs_odd : s % 2 = 1) :
    Topologies.ModularSignatures.chi4Nat
      (PrimePulseGenerator.FactorialPrimorialGeneratorSource.factorialExec m + s) =
        Topologies.ModularSignatures.chi4Nat s ∧
    Topologies.ModularSignatures.chi4Nat (W + s) =
      - Topologies.ModularSignatures.chi4Nat s := by
  obtain ⟨k, hk⟩ : 4 ∣ PrimePulseGenerator.FactorialPrimorialGeneratorSource.factorialExec m :=
    (PrimePulseGenerator.FactorialPrimorialGeneratorSource.factorialExec_pos_and_dvd m).2
      4 (by norm_num) hm
  refine ⟨?_, by simpa [add_comm] using chi4_shift_mod4_two hW_mod4 hs_odd 1⟩
  unfold Topologies.ModularSignatures.chi4Nat
  have hm4 : (PrimePulseGenerator.FactorialPrimorialGeneratorSource.factorialExec m + s) % 4 = s % 4 := by
    rw [hk, add_comm, mul_comm 4 k, Nat.add_mul_mod_self_right]
  have hm2 : (PrimePulseGenerator.FactorialPrimorialGeneratorSource.factorialExec m + s) % 2 = s % 2 := by
    have h2 : PrimePulseGenerator.FactorialPrimorialGeneratorSource.factorialExec m + s = s + (2 * k) * 2 := by
      linarith
    rw [h2, Nat.add_mul_mod_self_right]
  rw [hm4, hm2]

end

end ExactFlickerTheorem.ExactSpecies.Catalan.AdditionalCatalan

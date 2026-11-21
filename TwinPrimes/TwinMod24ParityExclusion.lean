module

public import TwinPrimes.TwinReciprocalSegmentReduction
public import LimitsAndBounds.UniversalModularRestrictions

set_option autoImplicit false

namespace ExactFlickerTheorem.TwinPrimes.TwinMod24ParityExclusion

@[expose] public section

attribute [local instance 10] Classical.propDecidable

/-- **Lower-Rail PseudoSquare Polarity Immunity Theorem (`TP-CC.pdf` §4):**
    `6k - 1` is never a square at any scale `k ≥ 1`, permanently excluding all Chain-2 PseudoSquares (`SQ_A`, `SQ_B`, `SQ_SQ`). -/
theorem twin_minus_never_square {k T : ℕ} (hk : 1 ≤ k) :
    TwinWaveFunctions.TwinMinus k ≠ T * T := by
  intro heq
  have hm6 : TwinWaveFunctions.TwinMinus k % 6 = 5 := by
    have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
    have hrew : TwinWaveFunctions.TwinMinus k = 6 * (k - 1) + 5 := by
      unfold TwinWaveFunctions.TwinMinus
      exact Nat.sub_eq_of_eq_add (by linarith)
    rw [hrew, Nat.mul_add_mod]
  have hne := LimitsAndBounds.UniversalModularRestrictions.mod6_five_isSquareImmune T
  apply hne
  rw [← heq, hm6]

private theorem pseudoSpecies_PS_SQ_implies_square {n : ℕ}
    (h : ExactSpecies.PseudoExactSpeciesDefinitions.pseudoSpeciesOf n = .PS_SQ) :
    ∃ T : ℕ, n = T * T := by
  rcases lt_or_ge n 2 with hlt2 | hn2
  · have hu : ExactSpecies.PseudoExactSpeciesDefinitions.pseudoSpeciesOf n = .PS_UNIT := by
      interval_cases n <;> rfl
    rw [hu] at h; cases h
  · have hn1 : 1 ≤ n := by linarith
    set D := ExactSpecies.PrimeEX.DehydratingPrimeEx.dehydrateNat n
    set I := ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of n
    have hreh := ExactSpecies.PrimeEX.RehydratingPrimeEx.rehydrateValue_dehydrateNat_eq hn1
    unfold ExactSpecies.PrimeEX.RehydratingPrimeEx.rehydrateValue at hreh
    have hregs : I.k = 0 ∧ I.ell = 0 := by
      unfold ExactSpecies.PseudoExactSpeciesDefinitions.pseudoSpeciesOf
        ExactSpecies.PseudoExactSpeciesDefinitions.presenceCoarse9Of at h
      change (if I.k == 0 && I.j == 0 && I.ell == 0 then .PS_UNIT
        else if I.j == 0 && I.ell == 0 then (if I.k == 1 then .PS_PA else .PS_PB)
        else if I.k == 0 && I.ell == 0 then .PS_SQ
        else if I.k == 0 && I.j == 0 then .PS_C
        else if I.ell == 0 then .PS_P_SQ
        else if I.j == 0 then .PS_P_C
        else if I.k == 0 then .PS_SQ_C
        else .PS_P_SQ_C : ExactSpecies.PseudoExactSpeciesDefinitions.PseudoSpecies9) = .PS_SQ at h
      by_cases hk : I.k == 0 <;> by_cases hj : I.j == 0 <;> by_cases hl : I.ell == 0
      · simp [hk, hj, hl] at h
      · simp [hk, hj, hl] at h
      · exact ⟨beq_iff_eq.mp hk, beq_iff_eq.mp hl⟩
      · simp [hk, hj, hl] at h
      · by_cases hk1 : I.k == 1 <;> simp [hk, hj, hl, hk1] at h
      · simp [hk, hj, hl] at h
      · simp [hk, hj, hl] at h
      · simp [hk, hj, hl] at h
    dsimp only [I, ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of] at hregs
    have hR1 : ExactSpecies.PrimeEX.RehydratingPrimeEx.rehydrateR D = 1 := by
      unfold ExactSpecies.PrimeEX.RehydratingPrimeEx.rehydrateR
      refine Finset.prod_eq_one fun p hp => ?_
      have h0 := (Finset.sum_eq_zero_iff.mp hregs.1) p hp
      dsimp only [D, ExactSpecies.PrimeEX.DehydratingPrimeEx.dehydrateNat]
      rw [h0, pow_zero]
    have hC1 : ExactSpecies.PrimeEX.RehydratingPrimeEx.rehydrateC D = 1 := by
      unfold ExactSpecies.PrimeEX.RehydratingPrimeEx.rehydrateC
      refine Finset.prod_eq_one fun p hp => ?_
      have h0 := (Finset.sum_eq_zero_iff.mp hregs.2) p hp
      dsimp only [D, ExactSpecies.PrimeEX.DehydratingPrimeEx.dehydrateNat]
      rw [h0, pow_zero]
    rw [hR1, hC1, one_mul, one_pow, mul_one, sq] at hreh
    exact ⟨ExactSpecies.PrimeEX.RehydratingPrimeEx.rehydrateS D, hreh.symm⟩

theorem twin_minus_chain2_pseudoSquare_immune {k : ℕ} (hk : 1 ≤ k) :
    ExactSpecies.PseudoExactSpeciesDefinitions.pseudoSpeciesOf (TwinWaveFunctions.TwinMinus k) ≠ .PS_SQ := by
  intro hps
  obtain ⟨T, hT⟩ := pseudoSpecies_PS_SQ_implies_square hps
  exact twin_minus_never_square hk hT

/-- **`v1.5.5` Carrier Continuity: Modulated Lower-Rail `6k - 1` `.PS_SQ` Polarity Immunity (`decodeFTDMSample`):** -/
theorem twinModulated_lower_6k_sub_1_pseudoSq_immune {A k : ℕ} (hk : 1 ≤ k) :
    let s := FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.decodeFTDMSample A (TwinWaveFunctions.TwinMinus k)
    s.pseudo9 ≠ .PS_SQ ∧ (s.mod12Rail = some .R5 ∨ s.mod12Rail = some .R11) := by
  dsimp only
  have hm1 : 1 ≤ TwinWaveFunctions.TwinMinus k := by
    unfold TwinWaveFunctions.TwinMinus; linarith [Nat.sub_add_cancel (show 1 ≤ 6 * k by linarith)]
  have hrsc := (FTDM_Orthogonal_WaveModulator.ExactRSCBridge.ftdm_band_decoded_rsc_eq_canonical hm1).1
  refine ⟨?_, ?_⟩
  · change ExactSpecies.PseudoExactSpeciesDefinitions.presenceCoarse9Of
      (FTDM_Orthogonal_WaveModulator.ExactRSCBridge.bandDecodedIndexedRSC5 (TwinWaveFunctions.TwinMinus k)) ≠ .PS_SQ
    rw [hrsc]
    exact twin_minus_chain2_pseudoSquare_immune hk
  · change ExactSpecies.FourRailPrimeSpecies.mod12PrimeRailOf (TwinWaveFunctions.TwinMinus k) = some .R5 ∨
      ExactSpecies.FourRailPrimeSpecies.mod12PrimeRailOf (TwinWaveFunctions.TwinMinus k) = some .R11
    unfold ExactSpecies.FourRailPrimeSpecies.mod12PrimeRailOf
    have hdiv := Nat.div_add_mod k 2
    rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
    · right
      have hq1 : 1 ≤ k / 2 := by linarith
      have hrew : TwinWaveFunctions.TwinMinus k = 12 * (k / 2 - 1) + 11 := by
        unfold TwinWaveFunctions.TwinMinus
        have hsub : k / 2 - 1 + 1 = k / 2 := Nat.sub_add_cancel hq1
        exact Nat.sub_eq_of_eq_add (by linarith)
      have hm12 : TwinWaveFunctions.TwinMinus k % 12 = 11 := by rw [hrew, Nat.mul_add_mod]
      rw [hm12]; simp
    · left
      have hrew : TwinWaveFunctions.TwinMinus k = 12 * (k / 2) + 5 := by
        unfold TwinWaveFunctions.TwinMinus
        exact Nat.sub_eq_of_eq_add (by linarith)
      have hm12 : TwinWaveFunctions.TwinMinus k % 12 = 5 := by rw [hrew, Nat.mul_add_mod]
      rw [hm12]; simp

/-- **Mod-24 Upper-Rail Square Confinement:** any square `T * T` landing on `6k + 1` forces `k % 4 = 0` (`24 ∣ 6k`). -/
theorem twin_plus_square_forces_four_dvd_k {k T : ℕ}
    (h_eq : TwinWaveFunctions.TwinPlus k = T * T) :
    4 ∣ k ∧ (T * T) % 24 = 1 := by
  have hT_odd : T % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one T with h0 | h1
    · exfalso
      have hm : (T * T) % 2 = 0 := by rw [Nat.mul_mod, h0]
      rw [← h_eq] at hm
      unfold TwinWaveFunctions.TwinPlus at hm
      rw [show 6 * k + 1 = 2 * (3 * k) + 1 by ring, Nat.mul_add_mod] at hm
      norm_num at hm
    · exact h1
  have hmod8 : (T * T) % 8 = 1 :=
    LimitsAndBounds.UniversalModularRestrictions.odd_sq_mod8_eq_one hT_odd
  rw [← h_eq] at hmod8
  unfold TwinWaveFunctions.TwinPlus at hmod8
  have hdiv := Nat.div_add_mod k 4
  set r := k % 4 with hr_def
  have hr : r < 4 := Nat.mod_lt k (by norm_num)
  have h6k : 6 * k + 1 = 8 * (3 * (k / 4)) + (6 * r + 1) := by linarith
  rw [h6k, Nat.mul_add_mod] at hmod8
  have hr0 : r = 0 := by
    interval_cases r <;> (try rfl) <;> norm_num at hmod8
  have h4k : 4 ∣ k := Nat.dvd_of_mod_eq_zero hr0
  obtain ⟨m, rfl⟩ := h4k
  refine ⟨⟨m, rfl⟩, ?_⟩
  rw [← h_eq]
  unfold TwinWaveFunctions.TwinPlus
  rw [show 6 * (4 * m) + 1 = 24 * m + 1 by ring, Nat.mul_add_mod]

/-- **Strict First-Wave-Segment Pure-Square (`SQ_A`) Extinction (`TP-CC.pdf` §4):** -/
theorem strict_first_segment_no_prime_squares
    (A : FlickerWaveform.WaveSegmentDefinition.ConsecutivePrimeSegmentAnchor) {k q : ℕ}
    (hk_seg : TwinWaveFunctions.InFirstWaveSegment A k) (hq : Nat.Prime q) :
    TwinWaveFunctions.TwinMinus k ≠ q * q ∧ TwinWaveFunctions.TwinPlus k ≠ q * q := by
  obtain ⟨hk1, hlo, hhi⟩ := hk_seg
  have hm_lt_p : TwinWaveFunctions.TwinMinus k < TwinWaveFunctions.TwinPlus k := by
    unfold TwinWaveFunctions.TwinMinus TwinWaveFunctions.TwinPlus
    linarith [Nat.sub_add_cancel (show 1 ≤ 6 * k by linarith)]
  have hno_between : ∀ m : ℕ, A.p_curr * A.p_curr < m → m < A.p_next * A.p_next → m ≠ q * q := by
    intro m hm_lo hm_hi hmq
    rw [hmq] at hm_lo hm_hi
    have h1 : A.p_curr < q := by nlinarith
    have h2 : q < A.p_next := by nlinarith
    exact A.h_adjacent q h1 h2 hq
  exact ⟨hno_between _ hlo (lt_trans hm_lt_p hhi), hno_between _ (lt_trans hlo hm_lt_p) hhi⟩

private theorem prime_dvd_finset_prod_mem {s : Finset ℕ} {q : ℕ}
    (hq : Nat.Prime q) (hdvd : q ∣ ∏ d ∈ s, d) : ∃ d ∈ s, q ∣ d := by
  induction s using Finset.induction_on with
  | empty => simp [hq.not_dvd_one] at hdvd
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hq.dvd_mul.mp hdvd with hqa | hqt
    · exact ⟨a, Finset.mem_insert_self a t, hqa⟩
    · obtain ⟨d, hdt, hqd⟩ := ih hqt
      exact ⟨d, Finset.mem_insert_of_mem hdt, hqd⟩

private theorem primorialUpTo_mod4_eq_two {P : ℕ} (hP3 : 3 ≤ P) :
    PrimePulseGenerator.FactorialPrimorialGeneratorSource.primorialUpTo P % 4 = 2 := by
  have h2_mem : 2 ∈ PrimePulseGenerator.FactorialPrimorialGeneratorSource.derivedGeneratorFinset P :=
    PrimePulseGenerator.FactorialPrimorialGeneratorSource.mem_derivedGeneratorFinset_iff_prime.mpr
      ⟨by linarith, Nat.prime_two⟩
  unfold PrimePulseGenerator.FactorialPrimorialGeneratorSource.primorialUpTo
  rw [← Finset.mul_prod_erase _ _ h2_mem]
  set Q := ∏ d ∈ (PrimePulseGenerator.FactorialPrimorialGeneratorSource.derivedGeneratorFinset P).erase 2, d
  have hQ_odd : Q % 2 = 1 := by
    have hnd2 : ¬ (2 ∣ Q) := by
      intro hd2
      obtain ⟨d, hd_mem, hd2_d⟩ := prime_dvd_finset_prod_mem Nat.prime_two hd2
      have hd_ne2 := (Finset.mem_erase.mp hd_mem).1
      have hd_pr := (PrimePulseGenerator.FactorialPrimorialGeneratorSource.mem_derivedGeneratorFinset_iff_prime.mp
        (Finset.mem_erase.mp hd_mem).2).2
      exact hd_ne2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hd_pr).mp hd2_d).symm
    rcases Nat.mod_two_eq_zero_or_one Q with h0 | h1
    · exact False.elim (hnd2 (Nat.dvd_of_mod_eq_zero h0))
    · exact h1
  have hdiv := Nat.div_add_mod Q 2
  rw [hQ_odd] at hdiv
  rw [show 2 * Q = 4 * (Q / 2) + 2 by linarith, Nat.mul_add_mod]

private theorem even_gamma_mod4_slice_card {W t target : ℕ}
    (hW_mod4 : W % 4 = 2) (htgt : target = 0 ∨ target = 2) :
    ((Finset.range (2 * t * W)).filter
      (fun x => TwinWaveFunctions.StructuralAt W x ∧ (x + 1) % 4 = target)).card =
      t * (TwinWaveFunctions.pairedPrefixAdmissibleSlots W).card := by
  have hW_pos : 0 < W := by
    by_contra h0; rw [Nat.eq_zero_of_not_pos h0] at hW_mod4; norm_num at hW_mod4
  have h2W : 2 ∣ W := by
    have hdiv := Nat.div_add_mod W 4; rw [hW_mod4] at hdiv; exact ⟨2 * (W / 4) + 1, by linarith⟩
  set P_W := TwinWaveFunctions.pairedPrefixAdmissibleSlots W
  set S_c := fun r : ℕ => (Finset.range (2 * t)).filter (fun c => (c * W + r + 1) % 4 = target)
  have hcard_bij :
      ((Finset.range (2 * t * W)).filter
        (fun x => TwinWaveFunctions.StructuralAt W x ∧ (x + 1) % 4 = target)).card =
      (P_W.sigma S_c).card := by
    refine Finset.card_bij (fun x _ => ⟨x % W, x / W⟩) ?_ ?_ ?_
    · intro x hx
      obtain ⟨hx_rng, ⟨hc1, hc2⟩, hmod4⟩ := Finset.mem_filter.mp hx
      have hx_lt : x < 2 * t * W := Finset.mem_range.mp hx_rng
      have hdiv_lt : x / W < 2 * t := (Nat.div_lt_iff_lt_mul hW_pos).mpr hx_lt
      have hmod_lt : x % W < W := Nat.mod_lt x hW_pos
      have hx_eq : x / W * W + x % W = x := by rw [mul_comm]; exact Nat.div_add_mod x W
      have hc1_r : Nat.Coprime (x % W) W := by
        rw [Nat.Coprime, ← Nat.gcd_rec W x, Nat.gcd_comm]; exact hc1
      have hc2_r : Nat.Coprime (x % W + 2) W := by
        have hre : x / W * W + (x % W + 2) = x + 2 := by linarith
        rw [← hre, add_comm, Nat.Coprime, Nat.gcd_comm, Nat.gcd_add_mul_right_right, Nat.gcd_comm] at hc2
        exact hc2
      refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmod_lt, hc1_r, hc2_r⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hdiv_lt, by rwa [hx_eq]⟩⟩
    · intro x₁ _ x₂ _ heq
      have h1 : x₁ % W = x₂ % W := congrArg Sigma.fst heq
      have h2 : x₁ / W = x₂ / W := congrArg Sigma.snd heq
      have hx1 := Nat.div_add_mod x₁ W
      have hx2 := Nat.div_add_mod x₂ W
      rw [h1, h2] at hx1; linarith
    · rintro ⟨r, c⟩ hmem
      obtain ⟨hr_mem, hc_mem⟩ := Finset.mem_sigma.mp hmem
      obtain ⟨hr_rng, hrc1, hrc2⟩ := Finset.mem_filter.mp hr_mem
      obtain ⟨hc_rng, hmod4⟩ := Finset.mem_filter.mp hc_mem
      have hr_lt : r < W := Finset.mem_range.mp hr_rng
      have hc_lt : c < 2 * t := Finset.mem_range.mp hc_rng
      set x := c * W + r with hx_def
      have hx_lt : x < 2 * t * W := by
        have h1 : (c + 1) * W ≤ 2 * t * W := Nat.mul_le_mul_right W (Nat.succ_le_of_lt hc_lt)
        linarith [show (c + 1) * W = c * W + W by ring]
      have hxc1 : Nat.Coprime x W := by
        rw [show x = r + c * W by rw [hx_def]; ring, Nat.Coprime, Nat.gcd_comm,
          Nat.gcd_add_mul_right_right, Nat.gcd_comm]
        exact hrc1
      have hxc2 : Nat.Coprime (x + 2) W := by
        rw [show x + 2 = (r + 2) + c * W by rw [hx_def]; ring, Nat.Coprime, Nat.gcd_comm,
          Nat.gcd_add_mul_right_right, Nat.gcd_comm]
        exact hrc2
      refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx_lt, ⟨hxc1, hxc2⟩, hmod4⟩, ?_⟩
      have hx_mod : x % W = r := by
        rw [show x = r + W * c by rw [hx_def]; ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr_lt]
      have hx_div : x / W = c := by
        rw [show x = r + W * c by rw [hx_def]; ring, Nat.add_mul_div_left _ _ hW_pos,
          Nat.div_eq_of_lt hr_lt, zero_add]
      exact Sigma.ext hx_mod (heq_of_eq hx_div)
  rw [hcard_bij, Finset.card_sigma]
  have hfib : ∀ r ∈ P_W, (S_c r).card = t := by
    intro r hr
    have hr_odd : r % 2 = 1 := by
      have hcop := (Finset.mem_filter.mp hr).2.1
      rcases Nat.mod_two_eq_zero_or_one r with h0 | h1
      · exfalso; exact Nat.prime_two.not_dvd_one
          (hcop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) h2W)
      · exact h1
    have hr1_even : (r + 1) % 4 = 0 ∨ (r + 1) % 4 = 2 := by
      have hdiv := Nat.div_add_mod r 4
      set u := r % 4 with hu_def
      have hu : u < 4 := Nat.mod_lt r (by norm_num)
      have hu2 : u % 2 = 1 := by rw [← Nat.mod_mod_of_dvd r ⟨2, rfl⟩] at hr_odd; exact hr_odd
      rw [show r + 1 = 4 * (r / 4) + (u + 1) by linarith, Nat.mul_add_mod]
      interval_cases u <;> first | (left; rfl) | (right; rfl) | (norm_num at hu2)
    have hparity_iff : ∀ c : ℕ, ((c * W + r + 1) % 4 = target) ↔
        (if (r + 1) % 4 = target then c % 2 = 0 else c % 2 = 1) := by
      intro c
      have hcdiv := Nat.div_add_mod c 2
      have hWdiv := Nat.div_add_mod W 4
      rw [hW_mod4] at hWdiv
      have hcW : (c * W) % 4 = 2 * (c % 2) := by
        have hre : c * W = 4 * ((c / 2) * (2 * (W / 4) + 1) + (c % 2) * (W / 4)) + 2 * (c % 2) := by
          calc c * W = (2 * (c / 2) + c % 2) * (4 * (W / 4) + 2) := by rw [hcdiv, hWdiv]
            _ = 4 * ((c / 2) * (2 * (W / 4) + 1) + (c % 2) * (W / 4)) + 2 * (c % 2) := by ring
        rw [hre, Nat.mul_add_mod, Nat.mod_eq_of_lt (by linarith [Nat.mod_lt c (by norm_num : 0 < 2)])]
      have hfull : (c * W + r + 1) % 4 = (2 * (c % 2) + (r + 1) % 4) % 4 := by
        rw [add_assoc, Nat.add_mod, hcW]
      rw [hfull]
      rcases hr1_even with hr1 | hr1 <;> rcases htgt with ht | ht <;>
        rcases Nat.mod_two_eq_zero_or_one c with hc | hc <;> simp [hr1, ht, hc]
    have hfilt_eq : S_c r = (Finset.range (2 * t)).filter
        (fun c => if (r + 1) % 4 = target then c % 2 = 0 else c % 2 = 1) :=
      Finset.filter_congr fun c _ => hparity_iff c
    rw [hfilt_eq]
    by_cases hmatch : (r + 1) % 4 = target
    · simp only [hmatch, ↓reduceIte]
      conv_rhs => rw [← Finset.card_range t]
      refine Finset.card_bij (fun c _ => c / 2) ?_ ?_ ?_
      · intro c hc
        exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul (by norm_num)).mpr
          (by rw [mul_comm]; exact Finset.mem_range.mp (Finset.mem_filter.mp hc).1))
      · intro c₁ hc₁ c₂ hc₂ hdiv
        have h1 := Nat.div_add_mod c₁ 2; have h2 := Nat.div_add_mod c₂ 2
        rw [(Finset.mem_filter.mp hc₁).2] at h1; rw [(Finset.mem_filter.mp hc₂).2] at h2
        linarith
      · intro k hk
        refine ⟨2 * k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by linarith [Finset.mem_range.mp hk]),
          Nat.mul_mod_right 2 k⟩, Nat.mul_div_right k (by norm_num)⟩
    · simp only [hmatch, ↓reduceIte]
      conv_rhs => rw [← Finset.card_range t]
      refine Finset.card_bij (fun c _ => c / 2) ?_ ?_ ?_
      · intro c hc
        exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul (by norm_num)).mpr
          (by rw [mul_comm]; exact Finset.mem_range.mp (Finset.mem_filter.mp hc).1))
      · intro c₁ hc₁ c₂ hc₂ hdiv
        have h1 := Nat.div_add_mod c₁ 2; have h2 := Nat.div_add_mod c₂ 2
        rw [(Finset.mem_filter.mp hc₁).2] at h1; rw [(Finset.mem_filter.mp hc₂).2] at h2
        linarith
      · intro k hk
        refine ⟨2 * k + 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by linarith [Finset.mem_range.mp hk]),
          by rw [Nat.mul_add_mod]⟩, by rw [Nat.mul_add_div (by norm_num)]; norm_num⟩
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]

/-- **`U6` (`Proof Strategy` §3): Mod-3, Mod-4 & Mod-12 Twin-Center Laws and Odd-`Γ` Swap vs. Even-`Γ` Structural Balance:** -/
theorem twin_center_mod4_mod12_and_even_gamma_balance
    {p P Γ j u : ℕ} (hp3 : 3 < p) (htwin : TwinWaveFunctions.TwinAt p)
    (hP3 : 3 ≤ P) (_hΓ1 : 1 ≤ Γ) :
    let W := PrimePulseGenerator.FactorialPrimorialGeneratorSource.primorialUpTo P
    let B := Γ * W
    let m_j := TwinWaveFunctions.twinWaveLower B j u + 1
    let m_next := TwinWaveFunctions.twinWaveLower B (j + 1) u + 1
    p % 6 = 5 ∧ (p + 1) % 6 = 0 ∧ ((p + 1) % 12 = 0 ∨ (p + 1) % 12 = 6) ∧
    ((p + 1) % 4 = 0 ↔ (p % 4 = 3 ∧ (p + 2) % 4 = 1)) ∧
    ((p + 1) % 4 = 2 ↔ (p % 4 = 1 ∧ (p + 2) % 4 = 3)) ∧
    W % 4 = 2 ∧
    (Γ % 2 = 1 → m_next % 4 = (m_j + 2) % 4) ∧
    (2 ∣ Γ →
      m_next % 4 = m_j % 4 ∧
      ((Finset.range B).filter (fun x => TwinWaveFunctions.StructuralAt W x ∧ (x + 1) % 4 = 0)).card =
        (Γ / 2) * (TwinWaveFunctions.pairedPrefixAdmissibleSlots W).card ∧
      ((Finset.range B).filter (fun x => TwinWaveFunctions.StructuralAt W x ∧ (x + 1) % 4 = 2)).card =
        (Γ / 2) * (TwinWaveFunctions.pairedPrefixAdmissibleSlots W).card) := by
  dsimp only
  obtain ⟨hp_pr, hp2_pr⟩ := htwin
  have hp_mod2 : p % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one p with h0 | h1
    · exfalso
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp_pr).mp (Nat.dvd_of_mod_eq_zero h0)
      linarith
    · exact h1
  have hp_mod3 : p % 3 = 2 := by
    have hm3 := Nat.mod_lt p (by norm_num : 0 < 3)
    rcases eq_or_lt_of_le (Nat.zero_le (p % 3)) with h0 | hpos
    · exfalso
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp_pr).mp (Nat.dvd_of_mod_eq_zero h0.symm)
      linarith
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hpos) with h1 | hgt1
      · exfalso
        have hd3 : 3 ∣ p + 2 := by rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, h1.symm]
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp2_pr).mp hd3
        linarith
      · exact le_antisymm (Nat.le_of_lt_succ hm3) (Nat.succ_le_of_lt hgt1)
  have hp_mod6 : p % 6 = 5 := by
    set r := p % 6
    have hr : r < 6 := Nat.mod_lt p (by norm_num)
    have hr2 : r % 2 = 1 := by rw [← Nat.mod_mod_of_dvd p ⟨3, rfl⟩] at hp_mod2; exact hp_mod2
    have hr3 : r % 3 = 2 := by rw [← Nat.mod_mod_of_dvd p ⟨2, rfl⟩] at hp_mod3; exact hp_mod3
    interval_cases r
    · norm_num at hr2
    · norm_num at hr3
    · norm_num at hr2
    · norm_num at hr3
    · norm_num at hr2
    · rfl
  have hp1_mod6 : (p + 1) % 6 = 0 := by rw [Nat.add_mod, hp_mod6]
  have hp1_mod12 : (p + 1) % 12 = 0 ∨ (p + 1) % 12 = 6 := by
    set r := (p + 1) % 12
    have hr : r < 12 := Nat.mod_lt (p + 1) (by norm_num)
    have hr6 : r % 6 = 0 := by rw [← Nat.mod_mod_of_dvd (p + 1) ⟨2, rfl⟩] at hp1_mod6; exact hp1_mod6
    interval_cases r <;> first | (left; rfl) | (right; rfl) | (norm_num at hr6)
  have hmod4_laws :
      ((p + 1) % 4 = 0 ↔ (p % 4 = 3 ∧ (p + 2) % 4 = 1)) ∧
      ((p + 1) % 4 = 2 ↔ (p % 4 = 1 ∧ (p + 2) % 4 = 3)) := by
    set r := p % 4
    have hr : r < 4 := Nat.mod_lt p (by norm_num)
    have hp1_4 : (p + 1) % 4 = (r + 1) % 4 := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by norm_num : 1 < 4)]
    have hp2_4 : (p + 2) % 4 = (r + 2) % 4 := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by norm_num : 2 < 4)]
    rw [hp1_4, hp2_4]
    interval_cases r <;> simp
  have hW_mod4 : PrimePulseGenerator.FactorialPrimorialGeneratorSource.primorialUpTo P % 4 = 2 :=
    primorialUpTo_mod4_eq_two hP3
  set W := PrimePulseGenerator.FactorialPrimorialGeneratorSource.primorialUpTo P
  have hm_step : TwinWaveFunctions.twinWaveLower (Γ * W) (j + 1) u + 1 =
      (TwinWaveFunctions.twinWaveLower (Γ * W) j u + 1) + Γ * W := by
    unfold TwinWaveFunctions.twinWaveLower; ring
  refine ⟨hp_mod6, hp1_mod6, hp1_mod12, hmod4_laws.1, hmod4_laws.2, hW_mod4, ?_, ?_⟩
  · intro hΓ_odd
    have hΓW_mod4 : (Γ * W) % 4 = 2 := by
      have h1 := Nat.div_add_mod Γ 2; rw [hΓ_odd] at h1
      have h2 := Nat.div_add_mod W 4; rw [hW_mod4] at h2
      have hre : Γ * W = 4 * ((Γ / 2) * (2 * (W / 4) + 1) + W / 4) + 2 := by
        calc Γ * W = (2 * (Γ / 2) + 1) * (4 * (W / 4) + 2) := by rw [h1, h2]
          _ = 4 * ((Γ / 2) * (2 * (W / 4) + 1) + W / 4) + 2 := by ring
      rw [hre, Nat.mul_add_mod]
    rw [hm_step, Nat.add_mod, hΓW_mod4]
    conv_rhs => rw [Nat.add_mod]
  · intro h2Γ
    obtain ⟨t, rfl⟩ := h2Γ
    have h4B : 4 ∣ 2 * t * W := by
      have h2 := Nat.div_add_mod W 4; rw [hW_mod4] at h2
      refine ⟨t * (2 * (W / 4) + 1), ?_⟩
      calc 2 * t * W = 2 * t * (4 * (W / 4) + 2) := by rw [h2]
        _ = 4 * (t * (2 * (W / 4) + 1)) := by ring
    have hm_same : (TwinWaveFunctions.twinWaveLower (2 * t * W) (j + 1) u + 1) % 4 =
        (TwinWaveFunctions.twinWaveLower (2 * t * W) j u + 1) % 4 := by
      rw [hm_step, Nat.add_mod, Nat.mod_eq_zero_of_dvd h4B, add_zero, Nat.mod_mod]
    have hdiv2 : 2 * t / 2 = t := Nat.mul_div_right t (by norm_num)
    rw [hdiv2]
    exact ⟨hm_same,
      even_gamma_mod4_slice_card hW_mod4 (Or.inl rfl),
      even_gamma_mod4_slice_card hW_mod4 (Or.inr rfl)⟩

end
end ExactFlickerTheorem.TwinPrimes.TwinMod24ParityExclusion

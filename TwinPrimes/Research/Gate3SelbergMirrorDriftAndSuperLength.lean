module

public import TwinPrimes.Research.Gate3HalfResonantAndFejerBounds

set_option autoImplicit false

namespace ExactFlickerTheorem.TwinPrimes.Research.Gate3SelbergMirrorDriftAndSuperLength

open ExactFlickerTheorem.TwinPrimes.TwinWaveFunctions
open ExactFlickerTheorem.TwinPrimes.Research.HarmonicAntiSyncFourSpeciesCRT
open ExactFlickerTheorem.TwinPrimes.Research.Korial3SemiprimeBijectionAndWindowVariance
open ExactFlickerTheorem.TwinPrimes.Research.Gate23FubiniCancellationAndSubPoissonBounds
open ExactFlickerTheorem.TwinPrimes.Research.HarmonicParsevalAndSubPoissonInheritance
open ExactFlickerTheorem.TwinPrimes.Research.Gate3ModeEnergyAndCRTAutocorr
open ExactFlickerTheorem.TwinPrimes.Research.Gate3CrossRailCovAndOnePrimeStep
open ExactFlickerTheorem.TwinPrimes.Research.Gate3HalfResonantAndFejerBounds

@[expose] public section

attribute [local instance 10] Classical.propDecidable

/-- Arithmetic-progression Fejér-weighted kernel sum modulo `M`:
    `Φ_q(L; M, α) = ∑_{1 ≤ d < L, d % M = α} (L - d) * w_q(d)`. -/
def progFejerSum (step g q M α L : ℕ) : ℤ :=
  ∑ d ∈ (Finset.Ico 1 L).filter (fun d => d % M = α),
    ((L - d : ℕ) : ℤ) * onePrimeStepKernel step g q d

/-- Symmetric mirror-pair progression sum `Ψ_q(L; M, α) = Φ_q(L; M, α) + Φ_q(L; M, M - α)`. -/
def mirrorPairFejerSum (step g q M α L : ℕ) : ℤ :=
  progFejerSum step g q M α L + progFejerSum step g q M (M - α) L


-- ============================================================================
-- SECTION 4: MIRROR-PAIR EXACT PERIODICITY & DIAGONAL NEGATIVE LINEAR DRIFT
-- ============================================================================

/-- **`R9.5a`:** Exact Residue-Class Zero Mean (`mod M`) & Exact Mirror-Pair Periodicity (`Ψ_q(L + qM) = Ψ_q(L)`):
    1. Every residue class `α < M` (`Coprime q M`) has exact zero kernel sum over `[0, q * M)`;
    2. Every off-diagonal mirror pair `(α, M - α)` (`0 < α < M`) has exact zero first moment
       `∑_{S(α)} d * w_q(d) + ∑_{S(M - α)} d * w_q(d) = 0`;
    3. Every off-diagonal mirror pair is **STRICTLY PERIODIC IN `L` WITH ZERO LINEAR DRIFT**:
       `mirrorPairFejerSum step g q M α (L + q * M) = mirrorPairFejerSum step g q M α L`! -/
theorem step_kernel_zero_mean_mod_M_and_mirror_periodicity
    {q M step b₁ b₂ : ℕ} (hb : b₁ ≤ b₂) (hM : 1 ≤ M) (hcop_qM : Nat.Coprime q M)
    (hq : Nat.Prime q ∧ 5 ≤ q ∧ Nat.Coprime step q ∧ ¬ (q ∣ (b₂ - b₁))) :
    let g := b₂ - b₁
    (∀ α : ℕ, α < M →
      (∑ d ∈ (Finset.range (q * M)).filter (fun d => d % M = α),
        onePrimeStepKernel step g q d) = 0) ∧
    (∀ α : ℕ, 0 < α → α < M →
      (∑ d ∈ (Finset.range (q * M)).filter (fun d => d % M = α),
        (d : ℤ) * onePrimeStepKernel step g q d) +
      (∑ d ∈ (Finset.range (q * M)).filter (fun d => d % M = M - α),
        (d : ℤ) * onePrimeStepKernel step g q d) = 0) ∧
    (∀ α L : ℕ, 0 < α → α < M →
      mirrorPairFejerSum step g q M α (L + q * M) = mirrorPairFejerSum step g q M α L) := by
  dsimp only
  set g := b₂ - b₁
  have hM_pos : 0 < M := hM
  have hqM_pos : 0 < q * M := Nat.mul_pos hq.1.pos hM_pos
  have hzero_w : (∑ d ∈ Finset.range q, onePrimeStepKernel step g q d) = 0 := by
    have hQ0 : ∀ r ∈ (∅ : Finset ℕ), Nat.Prime r ∧ 5 ≤ r ∧ Nat.Coprime step r ∧ ¬ (r ∣ g) :=
      fun _ hr => False.elim (Finset.notMem_empty _ hr)
    exact (one_prime_variance_step_recurrence_and_zero_mean_kernel ∅ (L := 1)
      (Finset.notMem_empty q) hb hQ0 hq).1
  have hper_w : ∀ k d : ℕ, onePrimeStepKernel step g q (d + k * q) = onePrimeStepKernel step g q d :=
    fun k d => ((autocorr_and_step_kernel_periodicity_and_even_symmetry (∅ : Finset ℕ) (step := step)
      (g := g)).1 q k d).2
  have heven_w : ∀ k d : ℕ, d ≤ k * q →
      onePrimeStepKernel step g q (k * q - d) = onePrimeStepKernel step g q d :=
    fun k d hle => ((autocorr_and_step_kernel_periodicity_and_even_symmetry (∅ : Finset ℕ) (step := step)
      (g := g)).2.1 q k d hle).2
  have hmod_w : ∀ d : ℕ, onePrimeStepKernel step g q d = onePrimeStepKernel step g q (d % q) := by
    intro d
    have hdiv := Nat.div_add_mod d q
    have hrew : d = d % q + (d / q) * q := by linarith
    conv_lhs => rw [hrew]
    exact hper_w (d / q) (d % q)
  -- 1. Zero-mean on every residue class α < M over range (q * M) via CRT bijection d ↦ d % q!
  have hzero_modM : ∀ α : ℕ, α < M →
      (∑ d ∈ (Finset.range (q * M)).filter (fun d => d % M = α),
        onePrimeStepKernel step g q d) = 0 := by
    intro α hα
    have hbij : (∑ d ∈ (Finset.range (q * M)).filter (fun d => d % M = α),
        onePrimeStepKernel step g q d) =
        ∑ r ∈ Finset.range q, onePrimeStepKernel step g q r := by
      refine Finset.sum_bij (fun d _ => d % q) ?_ ?_ ?_ ?_
      · intro d _; exact Finset.mem_range.mpr (Nat.mod_lt d hq.1.pos)
      · intro d1 h1 d2 h2 heq
        obtain ⟨hr1, hm1⟩ := Finset.mem_filter.mp h1
        obtain ⟨hr2, hm2⟩ := Finset.mem_filter.mp h2
        have hlt1 : d1 < q * M := Finset.mem_range.mp hr1
        have hlt2 : d2 < q * M := Finset.mem_range.mp hr2
        have hmodM : d1 ≡ d2 [MOD M] := by change d1 % M = d2 % M; rw [hm1, hm2]
        have hm := (Nat.modEq_and_modEq_iff_modEq_mul hcop_qM).mp ⟨heq, hmodM⟩
        change d1 % (q * M) = d2 % (q * M) at hm
        rwa [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hm
      · intro r hr
        have hr_lt : r < q := Finset.mem_range.mp hr
        set cr := Nat.chineseRemainder hcop_qM r α
        set c := cr.val % (q * M)
        have hc_lt : c < q * M := Nat.mod_lt cr.val hqM_pos
        have hcq : c % q = r := by
          calc c % q = cr.val % q := Nat.mod_mod_of_dvd cr.val (dvd_mul_right q M)
            _ = r % q := cr.property.1
            _ = r := Nat.mod_eq_of_lt hr_lt
        have hcM : c % M = α := by
          calc c % M = cr.val % M := Nat.mod_mod_of_dvd cr.val (dvd_mul_left M q)
            _ = α % M := cr.property.2
            _ = α := Nat.mod_eq_of_lt hα
        exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc_lt, hcM⟩, hcq⟩
      · intro d _; exact hmod_w d
    rw [hbij, hzero_w]
  -- 2. Exact mirror-pair first-moment cancellation via involution d ↦ q * M - d!
  have hmirror_first : ∀ α : ℕ, 0 < α → α < M →
      (∑ d ∈ (Finset.range (q * M)).filter (fun d => d % M = α),
        (d : ℤ) * onePrimeStepKernel step g q d) +
      (∑ d ∈ (Finset.range (q * M)).filter (fun d => d % M = M - α),
        (d : ℤ) * onePrimeStepKernel step g q d) = 0 := by
    intro α hα0 hαM
    have hbij : (∑ d ∈ (Finset.range (q * M)).filter (fun d => d % M = M - α),
        (d : ℤ) * onePrimeStepKernel step g q d) =
        ∑ d ∈ (Finset.range (q * M)).filter (fun d => d % M = α),
          (((q * M : ℕ) : ℤ) * onePrimeStepKernel step g q d -
           (d : ℤ) * onePrimeStepKernel step g q d) := by
      refine Finset.sum_bij (fun d _ => q * M - d) ?_ ?_ ?_ ?_
      · intro d hd
        obtain ⟨hr, hm⟩ := Finset.mem_filter.mp hd
        have hd_lt : d < q * M := Finset.mem_range.mp hr
        have hd_pos : 0 < d := by
          rcases Nat.eq_zero_or_pos d with rfl | hp
          · simp at hm; linarith [Nat.sub_add_cancel (le_of_lt hαM)]
          · exact hp
        have hsub_lt : q * M - d < q * M := Nat.sub_lt hqM_pos hd_pos
        have hsub_mod : (q * M - d) % M = α := by
          have hdiv := Nat.div_add_mod d M
          rw [hm] at hdiv
          have hq_gt : d / M < q := by
            by_contra hge; push Not at hge
            have : q * M ≤ M * (d / M) := by nlinarith
            linarith
          have hk_sub : q - 1 - d / M + (d / M) + 1 = q := by
            have h1 := Nat.sub_add_cancel (show d / M ≤ q - 1 by
              have := Nat.sub_add_cancel hq.1.pos; linarith)
            have h2 := Nat.sub_add_cancel hq.1.pos
            linarith
          have hrew : q * M - d = α + (q - 1 - d / M) * M := by
            have h1 := Nat.sub_add_cancel (le_of_lt hd_lt)
            have h2 := Nat.sub_add_cancel (le_of_lt hαM)
            nlinarith
          rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hαM]
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hsub_lt, hsub_mod⟩
      · intro d1 h1 d2 h2 heq
        have hlt1 : d1 < q * M := Finset.mem_range.mp (Finset.mem_filter.mp h1).1
        have hlt2 : d2 < q * M := Finset.mem_range.mp (Finset.mem_filter.mp h2).1
        have h1' := Nat.sub_add_cancel (le_of_lt hlt1)
        have h2' := Nat.sub_add_cancel (le_of_lt hlt2)
        linarith
      · intro d hd
        obtain ⟨hr, hm⟩ := Finset.mem_filter.mp hd
        have hd_lt : d < q * M := Finset.mem_range.mp hr
        have hd_pos : 0 < d := by
          rcases Nat.eq_zero_or_pos d with rfl | hp
          · simp at hm; linarith
          · exact hp
        have hsub_lt : q * M - d < q * M := Nat.sub_lt hqM_pos hd_pos
        have hsub_mod : (q * M - d) % M = M - α := by
          have hdiv := Nat.div_add_mod d M
          rw [hm] at hdiv
          have hq_gt : d / M < q := by
            by_contra hge; push Not at hge
            have : q * M ≤ M * (d / M) := by nlinarith
            linarith
          have hk_sub : q - 1 - d / M + (d / M) + 1 = q := by
            have h1 := Nat.sub_add_cancel (show d / M ≤ q - 1 by
              have := Nat.sub_add_cancel hq.1.pos; linarith)
            have h2 := Nat.sub_add_cancel hq.1.pos
            linarith
          have hrew : q * M - d = (M - α) + (q - 1 - d / M) * M := by
            have h1 := Nat.sub_add_cancel (le_of_lt hd_lt)
            have h2 := Nat.sub_add_cancel (le_of_lt hαM)
            nlinarith
          have hma_lt : M - α < M := Nat.sub_lt hM_pos hα0
          rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hma_lt]
        refine ⟨q * M - d, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hsub_lt, hsub_mod⟩, ?_⟩
        have h1 := Nat.sub_add_cancel (le_of_lt hd_lt)
        have h2 := Nat.sub_add_cancel (show q * M - d ≤ q * M from Nat.sub_le _ _)
        linarith
      · intro d hd
        have hd_le : d ≤ q * M := le_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hd).1)
        have hsub_z : ((q * M - d : ℕ) : ℤ) = ((q * M : ℕ) : ℤ) - (d : ℤ) := Nat.cast_sub hd_le
        have hsym : onePrimeStepKernel step g q (q * M - d) = onePrimeStepKernel step g q d := by
          rw [mul_comm q M] at hd_le ⊢
          exact heven_w M d hd_le
        rw [hsym, hsub_z]; ring
    rw [hbij, Finset.sum_sub_distrib, ← Finset.mul_sum, hzero_modM α hαM, mul_zero, zero_sub]
    ring
  -- 3. Exact mirror-pair qM-periodicity!
  have hprog_shift : ∀ α L : ℕ, 0 < α → α < M →
      progFejerSum step g q M α (L + q * M) =
      progFejerSum step g q M α L -
        ∑ d ∈ (Finset.range (q * M)).filter (fun d => d % M = α),
          (d : ℤ) * onePrimeStepKernel step g q d := by
    intro α L hα0 hαM
    have hico_eq_range : ∀ N : ℕ,
        (Finset.Ico 1 N).filter (fun d => d % M = α) =
        (Finset.range N).filter (fun d => d % M = α) := by
      intro N; ext d; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range]
      constructor
      · rintro ⟨⟨_, hN⟩, hm⟩; exact ⟨hN, hm⟩
      · rintro ⟨hN, hm⟩
        have hd1 : 1 ≤ d := by
          rcases Nat.eq_zero_or_pos d with rfl | hp
          · simp at hm; linarith
          · exact hp
        exact ⟨⟨hd1, hN⟩, hm⟩
    unfold progFejerSum
    rw [hico_eq_range (L + q * M), hico_eq_range L]
    -- Split (range (L + q*M)).filter into d < q*M and q*M ≤ d!
    have hsplit : (∑ d ∈ (Finset.range (L + q * M)).filter (fun d => d % M = α),
          ((L + q * M - d : ℕ) : ℤ) * onePrimeStepKernel step g q d) =
        (∑ d ∈ (Finset.range (q * M)).filter (fun d => d % M = α),
          ((L + q * M - d : ℕ) : ℤ) * onePrimeStepKernel step g q d) +
        (∑ d ∈ (Finset.Ico (q * M) (L + q * M)).filter (fun d => d % M = α),
          ((L + q * M - d : ℕ) : ℤ) * onePrimeStepKernel step g q d) := by
      have hunion : (Finset.range (L + q * M)).filter (fun d => d % M = α) =
          (Finset.range (q * M)).filter (fun d => d % M = α) ∪
          (Finset.Ico (q * M) (L + q * M)).filter (fun d => d % M = α) := by
        ext d; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        constructor
        · rintro ⟨hd, hm⟩
          rcases lt_or_ge d (q * M) with hlt | hge
          · exact Or.inl ⟨hlt, hm⟩
          · exact Or.inr ⟨⟨hge, hd⟩, hm⟩
        · rintro (⟨hlt, hm⟩ | ⟨⟨_, hd⟩, hm⟩)
          · exact ⟨by linarith, hm⟩
          · exact ⟨hd, hm⟩
      have hdisj_f : Disjoint ((Finset.range (q * M)).filter (fun d => d % M = α))
          ((Finset.Ico (q * M) (L + q * M)).filter (fun d => d % M = α)) := by
        rw [Finset.disjoint_left]
        intro d h1 h2
        have hlt := Finset.mem_range.mp (Finset.mem_filter.mp h1).1
        have hge := (Finset.mem_Ico.mp (Finset.mem_filter.mp h2).1).1
        linarith
      rw [hunion, Finset.sum_union hdisj_f]
    rw [hsplit]
    have hhead : (∑ d ∈ (Finset.range (q * M)).filter (fun d => d % M = α),
          ((L + q * M - d : ℕ) : ℤ) * onePrimeStepKernel step g q d) =
        -(∑ d ∈ (Finset.range (q * M)).filter (fun d => d % M = α),
          (d : ℤ) * onePrimeStepKernel step g q d) := by
      have hpt : ∀ d ∈ (Finset.range (q * M)).filter (fun d => d % M = α),
          ((L + q * M - d : ℕ) : ℤ) * onePrimeStepKernel step g q d =
          ((L + q * M : ℕ) : ℤ) * onePrimeStepKernel step g q d -
          (d : ℤ) * onePrimeStepKernel step g q d := by
        intro d hd
        have hle : d ≤ L + q * M := by
          have := Finset.mem_range.mp (Finset.mem_filter.mp hd).1; linarith
        rw [Nat.cast_sub hle]; ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hzero_modM α hαM, mul_zero, zero_sub]
    have htail : (∑ d ∈ (Finset.Ico (q * M) (L + q * M)).filter (fun d => d % M = α),
          ((L + q * M - d : ℕ) : ℤ) * onePrimeStepKernel step g q d) =
        ∑ d ∈ (Finset.range L).filter (fun d => d % M = α),
          ((L - d : ℕ) : ℤ) * onePrimeStepKernel step g q d := by
      refine Finset.sum_bij (fun d _ => d - q * M) ?_ ?_ ?_ ?_
      · intro d hd
        obtain ⟨hico, hm⟩ := Finset.mem_filter.mp hd
        obtain ⟨hge, hlt⟩ := Finset.mem_Ico.mp hico
        have hsub := Nat.sub_add_cancel hge
        have hltL : d - q * M < L := by linarith
        have hmod : (d - q * M) % M = α := by
          have h1 : (d - q * M + q * M) % M = (d - q * M) % M := Nat.add_mul_mod_self_right _ q M
          rw [hsub, hm] at h1; exact h1.symm
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hltL, hmod⟩
      · intro d1 h1 d2 h2 heq
        have hge1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp h1).1).1
        have hge2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp h2).1).1
        linarith [Nat.sub_add_cancel hge1, Nat.sub_add_cancel hge2]
      · intro d hd
        obtain ⟨hr, hm⟩ := Finset.mem_filter.mp hd
        have hdL : d < L := Finset.mem_range.mp hr
        refine ⟨d + q * M, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
          ⟨Nat.le_add_left (q * M) d, Nat.add_lt_add_right hdL (q * M)⟩, ?_⟩,
          Nat.add_sub_cancel d (q * M)⟩
        rw [Nat.add_mul_mod_self_right, hm]
      · intro d hd
        obtain ⟨hge, hlt⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hd).1
        have hsub := Nat.sub_add_cancel hge
        have hdiff : L + q * M - d = L - (d - q * M) := by
          have h1 := Nat.sub_add_cancel (le_of_lt hlt)
          have h2 := Nat.sub_add_cancel (show d - q * M ≤ L by linarith)
          linarith
        have hwk : onePrimeStepKernel step g q d = onePrimeStepKernel step g q (d - q * M) := by
          have hrew : d = (d - q * M) + M * q := by linarith
          conv_lhs => rw [hrew]
          exact hper_w M (d - q * M)
        rw [hdiff, hwk]
    rw [hhead, htail]; ring
  have hmirror_per : ∀ α L : ℕ, 0 < α → α < M →
      mirrorPairFejerSum step g q M α (L + q * M) = mirrorPairFejerSum step g q M α L := by
    intro α L hα0 hαM
    unfold mirrorPairFejerSum
    have hma0 : 0 < M - α := Nat.sub_pos_of_lt hαM
    have hmaM : M - α < M := Nat.sub_lt hM_pos hα0
    rw [hprog_shift α L hα0 hαM, hprog_shift (M - α) L hma0 hmaM]
    have h0 := hmirror_first α hα0 hαM
    linarith
  exact ⟨hzero_modM, hmirror_first, hmirror_per⟩

/-- Helper for `R9.5b`: exact 0th and 1st moments of `w_q` on the diagonal period
    `H₀ = {d ∈ [1, q * M] : M ∣ d}` (`∑ w_q = 0` and `∑ d * w_q = q * M * (q - 2)`). -/
theorem step_kernel_diagonal_period_moments
    {q M step b₁ b₂ : ℕ} (hb : b₁ ≤ b₂) (hM : 1 ≤ M) (hcop_qM : Nat.Coprime q M)
    (hq : Nat.Prime q ∧ 5 ≤ q ∧ Nat.Coprime step q ∧ ¬ (q ∣ (b₂ - b₁))) :
    let g := b₂ - b₁
    let H0 := (Finset.Icc 1 (q * M)).filter (fun d => d % M = 0)
    (∑ d ∈ H0, onePrimeStepKernel step g q d) = 0 ∧
    (∑ d ∈ H0, (d : ℤ) * onePrimeStepKernel step g q d) =
      (q : ℤ) * (M : ℤ) * ((q - 2 : ℕ) : ℤ) := by
  dsimp only
  set g := b₂ - b₁
  set H0 := (Finset.Icc 1 (q * M)).filter (fun d => d % M = 0)
  set S0 := (Finset.range (q * M)).filter (fun d => d % M = 0)
  have hM_pos : 0 < M := hM
  have hqM_pos : 0 < q * M := Nat.mul_pos hq.1.pos hM_pos
  have hzero_modM := (step_kernel_zero_mean_mod_M_and_mirror_periodicity hb hM hcop_qM hq).1
  have hper_w : ∀ k d : ℕ, onePrimeStepKernel step g q (d + k * q) = onePrimeStepKernel step g q d :=
    fun k d => ((autocorr_and_step_kernel_periodicity_and_even_symmetry (∅ : Finset ℕ) (step := step)
      (g := g)).1 q k d).2
  have heven_w : ∀ k d : ℕ, d ≤ k * q →
      onePrimeStepKernel step g q (k * q - d) = onePrimeStepKernel step g q d :=
    fun k d hle => ((autocorr_and_step_kernel_periodicity_and_even_symmetry (∅ : Finset ℕ) (step := step)
      (g := g)).2.1 q k d hle).2
  have hw0_clean : onePrimeStepKernel step g q 0 = 2 * ((q - 2 : ℕ) : ℤ) := by
    have h0 := centeredWaveAutocorr_exact_values (d := 0) hb hq.1 hq.2.1 hq.2.2.1 hq.2.2.2
    have h1 := h0.1
    rw [h0.2.1 (dvd_zero q)] at h1
    have hq_ne : (q : ℤ) ≠ 0 := by exact_mod_cast hq.1.ne_zero
    unfold onePrimeStepKernel
    have heq : (q : ℤ) * ((q : ℤ) * ((q - twinAutocorrForbiddenCount step g q 0 : ℕ) : ℤ) -
        ((q - 2 : ℕ) : ℤ) ^ 2) = (q : ℤ) * (2 * ((q - 2 : ℕ) : ℤ)) := by linarith
    exact mul_left_cancel₀ hq_ne heq
  have hsum_H0_zero : (∑ d ∈ H0, onePrimeStepKernel step g q d) = 0 := by
    have hbij : (∑ d ∈ H0, onePrimeStepKernel step g q d) =
        ∑ d ∈ S0, onePrimeStepKernel step g q d := by
      refine Finset.sum_bij (fun d _ => if d = q * M then 0 else d) ?_ ?_ ?_ ?_
      · intro d hd
        obtain ⟨hicc, hm⟩ := Finset.mem_filter.mp hd
        obtain ⟨_, hle⟩ := Finset.mem_Icc.mp hicc
        by_cases he : d = q * M
        · simp only [eq_true he, ↓reduceIte]
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hqM_pos, Nat.zero_mod M⟩
        · simp only [eq_false he, ↓reduceIte]
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_of_le_of_ne hle he), hm⟩
      · intro d1 h1 d2 h2 heq
        have h1' := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).1
        have h2' := (Finset.mem_Icc.mp (Finset.mem_filter.mp h2).1).1
        by_cases e1 : d1 = q * M <;> by_cases e2 : d2 = q * M
        · rw [e1, e2]
        · simp only [eq_true e1, eq_false e2, ↓reduceIte] at heq; linarith
        · simp only [eq_false e1, eq_true e2, ↓reduceIte] at heq; linarith
        · simp only [eq_false e1, eq_false e2, ↓reduceIte] at heq; exact heq
      · intro d hd
        obtain ⟨hr, hm⟩ := Finset.mem_filter.mp hd
        have hlt := Finset.mem_range.mp hr
        by_cases hd0 : d = 0
        · subst hd0
          refine ⟨q * M, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hqM_pos, le_rfl⟩,
            Nat.mul_mod_left q M⟩, by simp⟩
        · refine ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
            ⟨Nat.pos_of_ne_zero hd0, le_of_lt hlt⟩, hm⟩, ?_⟩
          have hne : d ≠ q * M := ne_of_lt hlt
          simp only [eq_false hne, ↓reduceIte]
      · intro d _
        by_cases he : d = q * M
        · simp only [eq_true he, ↓reduceIte]
          rw [he, show q * M = 0 + M * q by ring, hper_w M 0]
        · simp only [eq_false he, ↓reduceIte]
    rw [hbij, hzero_modM 0 hM_pos]
  have hqM_mem : q * M ∈ H0 := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨hqM_pos, le_rfl⟩, Nat.mul_mod_left q M⟩
  set H0' := H0.erase (q * M)
  have hsum_H0'_w : (∑ d ∈ H0', onePrimeStepKernel step g q d) = -(2 * ((q - 2 : ℕ) : ℤ)) := by
    have hadd := Finset.add_sum_erase H0 (onePrimeStepKernel step g q) hqM_mem
    have htop : onePrimeStepKernel step g q (q * M) = 2 * ((q - 2 : ℕ) : ℤ) := by
      rw [show q * M = 0 + M * q by ring, hper_w M 0, hw0_clean]
    rw [htop, hsum_H0_zero] at hadd
    linarith
  have hmem_inv : ∀ d ∈ H0', q * M - d ∈ H0' := by
    intro d hd
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hd
    obtain ⟨hicc, hm⟩ := Finset.mem_filter.mp hmem
    obtain ⟨h1, hle⟩ := Finset.mem_Icc.mp hicc
    have hlt : d < q * M := lt_of_le_of_ne hle hne
    have hsub_ne : q * M - d ≠ q * M := by have := Nat.sub_add_cancel hle; linarith
    have hsub_pos : 1 ≤ q * M - d := Nat.sub_pos_of_lt hlt
    have hsub_mod : (q * M - d) % M = 0 := by
      obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hm
      have hrew : q * M - d = (q - k) * M := by rw [hk, mul_comm M k, ← Nat.sub_mul]
      rw [hrew, Nat.mul_mod_left]
    exact Finset.mem_erase.mpr ⟨hsub_ne, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hsub_pos, Nat.sub_le _ _⟩, hsub_mod⟩⟩
  have hinv_H0' : (∑ d ∈ H0', (d : ℤ) * onePrimeStepKernel step g q d) =
      ∑ d ∈ H0', (((q * M : ℕ) : ℤ) * onePrimeStepKernel step g q d -
        (d : ℤ) * onePrimeStepKernel step g q d) := by
    refine Finset.sum_bij (fun d _ => q * M - d) (fun d hd => hmem_inv d hd) ?_ ?_ ?_
    · intro d1 h1 d2 h2 heq
      have hle1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_erase.mp h1).2).1).2
      have hle2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_erase.mp h2).2).1).2
      linarith [Nat.sub_add_cancel hle1, Nat.sub_add_cancel hle2]
    · intro d hd
      have hle := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hd).2).1).2
      refine ⟨q * M - d, hmem_inv d hd, ?_⟩
      linarith [Nat.sub_add_cancel hle, Nat.sub_add_cancel (Nat.sub_le (q * M) d)]
    · intro d hd
      have hle := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hd).2).1).2
      have hsub_z : ((q * M - d : ℕ) : ℤ) = ((q * M : ℕ) : ℤ) - (d : ℤ) := Nat.cast_sub hle
      have hsym : onePrimeStepKernel step g q (q * M - d) = onePrimeStepKernel step g q d := by
        rw [mul_comm q M] at hle ⊢
        exact heven_w M d hle
      rw [hsym, hsub_z]; ring
  have hsum_H0'_d : (∑ d ∈ H0', (d : ℤ) * onePrimeStepKernel step g q d) =
      -((q : ℤ) * (M : ℤ) * ((q - 2 : ℕ) : ℤ)) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_H0'_w, Nat.cast_mul] at hinv_H0'
    linarith
  have hsum_H0_d : (∑ d ∈ H0, (d : ℤ) * onePrimeStepKernel step g q d) =
      (q : ℤ) * (M : ℤ) * ((q - 2 : ℕ) : ℤ) := by
    rw [← Finset.add_sum_erase H0 (fun d => (d : ℤ) * onePrimeStepKernel step g q d) hqM_mem]
    have htop : onePrimeStepKernel step g q (q * M) = 2 * ((q - 2 : ℕ) : ℤ) := by
      rw [show q * M = 0 + M * q by ring, hper_w M 0, hw0_clean]
    rw [htop, hsum_H0'_d, Nat.cast_mul]; ring
  exact ⟨hsum_H0_zero, hsum_H0_d⟩

/-- **`R9.5b`:** Exact Diagonal Negative Linear Drift (`α = 0`, `M ∣ d`):
    every diagonal progression `(M, 0)` (`Coprime q M`) drifts **STRICTLY NEGATIVELY** at rate
    `progFejerSum step g q M 0 (L + q * M) = progFejerSum step g q M 0 L - q * M * (q - 2)`! -/
theorem step_kernel_diagonal_negative_linear_drift
    {q M step b₁ b₂ : ℕ} (hb : b₁ ≤ b₂) (hM : 1 ≤ M) (hcop_qM : Nat.Coprime q M)
    (hq : Nat.Prime q ∧ 5 ≤ q ∧ Nat.Coprime step q ∧ ¬ (q ∣ (b₂ - b₁))) (L : ℕ) :
    let g := b₂ - b₁
    progFejerSum step g q M 0 (L + q * M) =
      progFejerSum step g q M 0 L - (q : ℤ) * (M : ℤ) * ((q - 2 : ℕ) : ℤ) := by
  dsimp only
  set g := b₂ - b₁
  have hmom := step_kernel_diagonal_period_moments hb hM hcop_qM hq
  have hper_w : ∀ k d : ℕ, onePrimeStepKernel step g q (d + k * q) = onePrimeStepKernel step g q d :=
    fun k d => ((autocorr_and_step_kernel_periodicity_and_even_symmetry (∅ : Finset ℕ) (step := step)
      (g := g)).1 q k d).2
  have hico_icc : ∀ N : ℕ,
      progFejerSum step g q M 0 N =
      ∑ d ∈ (Finset.Icc 1 N).filter (fun d => d % M = 0),
        ((N - d : ℕ) : ℤ) * onePrimeStepKernel step g q d := by
    intro N
    unfold progFejerSum
    cases N with
    | zero => simp
    | succ k =>
      have hsub : (Finset.Ico 1 (k + 1)).filter (fun d => d % M = 0) ⊆
          (Finset.Icc 1 (k + 1)).filter (fun d => d % M = 0) :=
        Finset.filter_subset_filter _ (fun x hx => by
          obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hx; exact Finset.mem_Icc.mpr ⟨h1, le_of_lt h2⟩)
      refine Finset.sum_subset hsub fun d hd hnot => ?_
      obtain ⟨hicc, hm⟩ := Finset.mem_filter.mp hd
      obtain ⟨h1, hle⟩ := Finset.mem_Icc.mp hicc
      have heq : d = k + 1 := by
        rcases eq_or_lt_of_le hle with h | hlt
        · exact h
        · exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h1, hlt⟩, hm⟩))
      rw [heq, Nat.sub_self, Nat.cast_zero, zero_mul]
  rw [hico_icc (L + q * M), hico_icc L]
  have hsplit : (∑ d ∈ (Finset.Icc 1 (L + q * M)).filter (fun d => d % M = 0),
        ((L + q * M - d : ℕ) : ℤ) * onePrimeStepKernel step g q d) =
      (∑ d ∈ (Finset.Icc 1 (q * M)).filter (fun d => d % M = 0),
        ((L + q * M - d : ℕ) : ℤ) * onePrimeStepKernel step g q d) +
      (∑ d ∈ (Finset.Icc (q * M + 1) (L + q * M)).filter (fun d => d % M = 0),
        ((L + q * M - d : ℕ) : ℤ) * onePrimeStepKernel step g q d) := by
    have hunion : (Finset.Icc 1 (L + q * M)).filter (fun d => d % M = 0) =
        (Finset.Icc 1 (q * M)).filter (fun d => d % M = 0) ∪
        (Finset.Icc (q * M + 1) (L + q * M)).filter (fun d => d % M = 0) := by
      ext d; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨h1, hle⟩, hm⟩
        rcases le_or_gt d (q * M) with h | h
        · exact Or.inl ⟨⟨h1, h⟩, hm⟩
        · exact Or.inr ⟨⟨h, hle⟩, hm⟩
      · rintro (⟨⟨h1, hle⟩, hm⟩ | ⟨⟨hgt, hle⟩, hm⟩)
        · exact ⟨⟨h1, Nat.le_add_left_of_le hle⟩, hm⟩
        · exact ⟨⟨le_trans (Nat.le_add_left 1 (q * M)) hgt, hle⟩, hm⟩
    have hdisj_f : Disjoint ((Finset.Icc 1 (q * M)).filter (fun d => d % M = 0))
        ((Finset.Icc (q * M + 1) (L + q * M)).filter (fun d => d % M = 0)) := by
      rw [Finset.disjoint_left]
      intro d h1 h2
      have hle := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
      have hgt := (Finset.mem_Icc.mp (Finset.mem_filter.mp h2).1).1
      linarith
    rw [hunion, Finset.sum_union hdisj_f]
  rw [hsplit]
  have htail : (∑ d ∈ (Finset.Icc (q * M + 1) (L + q * M)).filter (fun d => d % M = 0),
        ((L + q * M - d : ℕ) : ℤ) * onePrimeStepKernel step g q d) =
      ∑ d ∈ (Finset.Icc 1 L).filter (fun d => d % M = 0),
        ((L - d : ℕ) : ℤ) * onePrimeStepKernel step g q d := by
    refine Finset.sum_bij (fun d _ => d - q * M) ?_ ?_ ?_ ?_
    · intro d hd
      obtain ⟨hicc, hm⟩ := Finset.mem_filter.mp hd
      obtain ⟨hge, hle⟩ := Finset.mem_Icc.mp hicc
      have hsub := Nat.sub_add_cancel (show q * M ≤ d by linarith)
      have hmod : (d - q * M) % M = 0 := by
        have h1 : (d - q * M + q * M) % M = (d - q * M) % M := Nat.add_mul_mod_self_right _ q M
        rw [hsub, hm] at h1; exact h1.symm
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by linarith, by linarith⟩, hmod⟩
    · intro d1 h1 d2 h2 heq
      have hge1 : q * M ≤ d1 := by linarith [(Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).1]
      have hge2 : q * M ≤ d2 := by linarith [(Finset.mem_Icc.mp (Finset.mem_filter.mp h2).1).1]
      linarith [Nat.sub_add_cancel hge1, Nat.sub_add_cancel hge2]
    · intro d hd
      obtain ⟨hicc, hm⟩ := Finset.mem_filter.mp hd
      obtain ⟨h1, hle⟩ := Finset.mem_Icc.mp hicc
      refine ⟨d + q * M, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨by linarith, Nat.add_le_add_right hle (q * M)⟩, ?_⟩,
        Nat.add_sub_cancel d (q * M)⟩
      rw [Nat.add_mul_mod_self_right, hm]
    · intro d hd
      obtain ⟨hge, hle⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
      have hsub := Nat.sub_add_cancel (show q * M ≤ d by linarith)
      have hdiff : L + q * M - d = L - (d - q * M) := by
        have h1 := Nat.sub_add_cancel hle
        have h2 := Nat.sub_add_cancel (show d - q * M ≤ L by linarith)
        linarith
      have hwk : onePrimeStepKernel step g q d = onePrimeStepKernel step g q (d - q * M) := by
        have hrew : d = (d - q * M) + M * q := by linarith
        conv_lhs => rw [hrew]
        exact hper_w M (d - q * M)
      rw [hdiff, hwk]
  have hhead : (∑ d ∈ (Finset.Icc 1 (q * M)).filter (fun d => d % M = 0),
        ((L + q * M - d : ℕ) : ℤ) * onePrimeStepKernel step g q d) =
      -((q : ℤ) * (M : ℤ) * ((q - 2 : ℕ) : ℤ)) := by
    have hpt : ∀ d ∈ (Finset.Icc 1 (q * M)).filter (fun d => d % M = 0),
        ((L + q * M - d : ℕ) : ℤ) * onePrimeStepKernel step g q d =
        ((L + q * M : ℕ) : ℤ) * onePrimeStepKernel step g q d -
        (d : ℤ) * onePrimeStepKernel step g q d := by
      intro d hd
      have hle : d ≤ L + q * M := Nat.le_add_left_of_le (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2
      rw [Nat.cast_sub hle]; ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hmom.1, mul_zero, zero_sub, hmom.2]
  rw [hhead, htail]; ring

-- ============================================================================
-- SECTION 5: UNCONDITIONAL Var ≥ 0 AUTOCORR LOWER BOUND & SUPER-LENGTH q > L BAND
-- ============================================================================

/-- **`R9.6`:** Unconditional `Var ≥ 0` Autocorrelation Lower Bound & Super-Length (`q > L`) Band Criterion:
    1. For ANY finite prime set `Q` and ANY `L : ℕ`, `windowClippingVarianceInt ≥ 0` implies:
       `L^2 * Tw^2 - P * L * Tw ≤ 2 * P * ∑_{1 ≤ d < L} (L - d) * C_Q(d)`;
    2. For ANY new prime `q ∉ Q` with `L < q`, `¬ q ∣ (2 * g)`, and ANY finite set `R : Finset ℕ`
       covering the cross-resonant lags in `Ico 1 L` (covering ALL THREE super-length bands at once:
       `|R| = 0` for `q ≥ 3L - 1`, `|R| = 1` for `1.5 L < q < 3L - 1`, `|R| = 2` for `L < q ≤ 1.5 L`,
       where Probe 14 cleared `453/453` = `100%` of all primes `q > L`!):
       whenever `P * q * ∑_{d ∈ R} (L - d) * C_Q(d) ≤ 2 * (L^2 * Tw^2 - P * L * Tw)`,
       `Δ_step(q; Q, L) ≤ 0` AND (`Var(Q) ≤ P^2 * L * Tw ⇒ Var(insert q Q) ≤ P'^2 * L * Tw'`)! -/
theorem var_nonneg_autocorr_lower_bound_and_super_length_criterion
    (Q R : Finset ℕ) {q step b₁ b₂ L : ℕ} (hqnQ : q ∉ Q) (hb : b₁ ≤ b₂)
    (hQ : ∀ r ∈ Q, Nat.Prime r ∧ 5 ≤ r ∧ Nat.Coprime step r ∧ ¬ (r ∣ (b₂ - b₁)))
    (hq : Nat.Prime q ∧ 5 ≤ q ∧ Nat.Coprime step q ∧ ¬ (q ∣ (b₂ - b₁)))
    (hgap2 : ¬ (q ∣ (2 * (b₂ - b₁)))) :
    let g := b₂ - b₁
    let P := ∏ r ∈ Q, r
    let Tw := ∏ r ∈ Q, (r - 2)
    let Q' := insert q Q
    let P' := ∏ r ∈ Q', r
    let Tw' := ∏ r ∈ Q', (r - 2)
    let f := harmonicBothOpenInd Q step b₁ b₂
    let f' := harmonicBothOpenInd Q' step b₁ b₂
    let C_Q : ℕ → ℕ := fun d => ∏ r ∈ Q, (r - twinAutocorrForbiddenCount step g r d)
    let S_Q : ℕ := ∑ d ∈ Finset.Ico 1 L, (L - d) * C_Q d
    let Δ_step : ℤ := ∑ d ∈ Finset.Ico 1 L,
      ((L - d : ℕ) : ℤ) * (C_Q d : ℤ) * onePrimeStepKernel step g q d
    (L : ℤ) ^ 2 * (Tw : ℤ) ^ 2 - (P : ℤ) * (L : ℤ) * (Tw : ℤ) ≤ 2 * (P : ℤ) * (S_Q : ℤ) ∧
    (L < q →
      (∀ d ∈ Finset.Ico 1 L,
        (((q : ℤ) ∣ (step : ℤ) * (d : ℤ) - (g : ℤ)) ∨
         ((q : ℤ) ∣ (step : ℤ) * (d : ℤ) + (g : ℤ))) → d ∈ R) →
      (P : ℤ) * (q : ℤ) * (∑ d ∈ R, ((L - d : ℕ) : ℤ) * (C_Q d : ℤ)) ≤
        2 * ((L : ℤ) ^ 2 * (Tw : ℤ) ^ 2 - (P : ℤ) * (L : ℤ) * (Tw : ℤ)) →
      Δ_step ≤ 0 ∧
      (windowClippingVarianceInt P L f ≤ (P : ℤ) ^ 2 * (L : ℤ) * (Tw : ℤ) →
        windowClippingVarianceInt P' L f' ≤ (P' : ℤ) ^ 2 * (L : ℤ) * (Tw' : ℤ))) := by
  dsimp only
  set g := b₂ - b₁
  set P := ∏ r ∈ Q, r
  set Tw := ∏ r ∈ Q, (r - 2)
  set Q' := insert q Q
  set P' := ∏ r ∈ Q', r
  set Tw' := ∏ r ∈ Q', (r - 2)
  set f := harmonicBothOpenInd Q step b₁ b₂
  set f' := harmonicBothOpenInd Q' step b₁ b₂
  set C_Q : ℕ → ℕ := fun d => ∏ r ∈ Q, (r - twinAutocorrForbiddenCount step g r d)
  set S_Q : ℕ := ∑ d ∈ Finset.Ico 1 L, (L - d) * C_Q d
  set Δ_step : ℤ := ∑ d ∈ Finset.Ico 1 L,
    ((L - d : ℕ) : ℤ) * (C_Q d : ℤ) * onePrimeStepKernel step g q d
  have hP_pos : (0 : ℤ) < (P : ℤ) := by
    exact_mod_cast (Finset.prod_pos fun r hr => (hQ r hr).1.pos)
  have hcrit := closed_form_harmonic_window_survival_and_zero_desert_criterion Q (L := L) hb hQ
  have hvar_nn : (0 : ℤ) ≤ windowClippingVarianceInt P L f := by
    unfold windowClippingVarianceInt
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hvar_eq : windowClippingVarianceInt P L f =
      (P : ℤ) ^ 2 * ((L : ℤ) * (Tw : ℤ) + 2 * (S_Q : ℤ)) - (P : ℤ) * ((L : ℤ) * (Tw : ℤ)) ^ 2 := by
    rw [hcrit.2.2.1]; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; rfl
  have hS_lower : (L : ℤ) ^ 2 * (Tw : ℤ) ^ 2 - (P : ℤ) * (L : ℤ) * (Tw : ℤ) ≤ 2 * (P : ℤ) * (S_Q : ℤ) := by
    rw [hvar_eq] at hvar_nn
    have hfac : (0 : ℤ) ≤ (P : ℤ) * (2 * (P : ℤ) * (S_Q : ℤ) -
        ((L : ℤ) ^ 2 * (Tw : ℤ) ^ 2 - (P : ℤ) * (L : ℤ) * (Tw : ℤ))) := by linarith
    have h2 := nonneg_of_mul_nonneg_right hfac hP_pos
    linarith
  refine ⟨hS_lower, fun hLq hcov hcond => ?_⟩
  set A : ℕ → ℤ := fun d => ((L - d : ℕ) : ℤ) * (C_Q d : ℤ)
  have hA_nn : ∀ d : ℕ, (0 : ℤ) ≤ A d := fun d => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h3p := one_prime_step_kernel_three_progression_and_selberg_factor (step := step)
    hq.1 hq.2.1 hq.2.2.2 hgap2
  have hΔ_eq : Δ_step =
      (q : ℤ) *
        (2 * (∑ d ∈ (Finset.Ico 1 L).filter (fun d : ℕ => q ∣ d), A d) +
         (∑ d ∈ (Finset.Ico 1 L).filter (fun d : ℕ => (q : ℤ) ∣ (step : ℤ) * (d : ℤ) - (g : ℤ)), A d) +
         (∑ d ∈ (Finset.Ico 1 L).filter (fun d : ℕ => (q : ℤ) ∣ (step : ℤ) * (d : ℤ) + (g : ℤ)), A d)) -
      4 * (∑ d ∈ Finset.Ico 1 L, A d) := h3p.2.2.2 L A
  have hfilt0 : (Finset.Ico 1 L).filter (fun d : ℕ => q ∣ d) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro d hd hqd
    obtain ⟨hd1, hdL⟩ := Finset.mem_Ico.mp hd
    linarith [Nat.le_of_dvd (by linarith) hqd]
  set Sm := (Finset.Ico 1 L).filter (fun d : ℕ => (q : ℤ) ∣ (step : ℤ) * (d : ℤ) - (g : ℤ))
  set Sp := (Finset.Ico 1 L).filter (fun d : ℕ => (q : ℤ) ∣ (step : ℤ) * (d : ℤ) + (g : ℤ))
  have hSm_sub : Sm ⊆ R := fun d hd => hcov d (Finset.mem_filter.mp hd).1 (Or.inl (Finset.mem_filter.mp hd).2)
  have hSp_sub : Sp ⊆ R := fun d hd => hcov d (Finset.mem_filter.mp hd).1 (Or.inr (Finset.mem_filter.mp hd).2)
  have hdisj_mp : Disjoint Sm Sp := by
    rw [Finset.disjoint_left]
    intro d h1 h2
    exact (h3p.1 d).2 ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩
  have hsum_mp_le : (∑ d ∈ Sm, A d) + (∑ d ∈ Sp, A d) ≤ ∑ d ∈ R, A d := by
    rw [← Finset.sum_union hdisj_mp]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset hSm_sub hSp_sub)
      fun d _ _ => hA_nn d
  have hsumA_eq : (∑ d ∈ Finset.Ico 1 L, A d) = (S_Q : ℤ) := by
    dsimp only [S_Q, A]; rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun d _ => (Nat.cast_mul _ _).symm
  have hΔ_le_one : Δ_step ≤ (q : ℤ) * (∑ d ∈ R, A d) - 4 * (S_Q : ℤ) := by
    rw [hΔ_eq, hfilt0, Finset.sum_empty, mul_zero, zero_add, hsumA_eq]
    have hq_nn : (0 : ℤ) ≤ (q : ℤ) := Nat.cast_nonneg q
    nlinarith
  have hΔ_le0 : Δ_step ≤ 0 := by
    have hP_mul : (P : ℤ) * Δ_step ≤ (P : ℤ) * ((q : ℤ) * (∑ d ∈ R, A d) - 4 * (S_Q : ℤ)) :=
      mul_le_mul_of_nonneg_left hΔ_le_one (le_of_lt hP_pos)
    have hP_nonpos : (P : ℤ) * Δ_step ≤ 0 := by
      dsimp only [A] at hP_mul
      linarith
    have h1 : (0 : ℤ) ≤ (P : ℤ) * (-Δ_step) := by linarith
    have h2 := nonneg_of_mul_nonneg_right h1 hP_pos
    linarith
  refine ⟨hΔ_le0, fun hsub => ?_⟩
  exact (one_prime_variance_step_recurrence_and_zero_mean_kernel Q (L := L) hqnQ hb hQ hq).2.2 hsub hΔ_le0


end

#print axioms step_kernel_zero_mean_mod_M_and_mirror_periodicity
#print axioms step_kernel_diagonal_period_moments
#print axioms step_kernel_diagonal_negative_linear_drift
#print axioms var_nonneg_autocorr_lower_bound_and_super_length_criterion

end ExactFlickerTheorem.TwinPrimes.Research.Gate3SelbergMirrorDriftAndSuperLength

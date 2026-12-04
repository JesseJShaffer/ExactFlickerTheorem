module

public import Goldbach.Research.PairedContinuation.GCircuitDiodeAndRationalWeierstrassBridge
public import Goldbach.Research.PairedContinuation.OperationalWaveSumCommRingAndWalkBridge
public import ExactSpecies.RSC_canonicalDefinitions
public import Goldbach.Research.SemiprimeDifference
public import LimitsAndBounds.GPFownershipRules
public import ExactSpecies.PrimeEX.DehydratingPrimeEx
public import Goldbach.Research.PairedContinuation.ZeroOracleShadowWeaveAndKorialCalculusBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.AdditiveSemiprimeCompositeAndGPFShadowEnergyBridge

@[expose] public section

open scoped BigOperators
open ExactFlickerTheorem.Topologies.PureBaseN (scaleInvariantProcessionChart)
open ExactFlickerTheorem.Topologies.FiveUP_19UPSpace (numericSignature5UPOf)
open ExactFlickerTheorem.Topologies.EuclideanFractionSignatures (factorialAnchor radixAnchor)
open ExactFlickerTheorem.Topologies.Domains.ExactExponentDomains_PrimeEx (eDepthExec eDepthExec_spec eDepthExec_mul)
open ExactFlickerTheorem.PrimePulseGenerator.SquareOnsetWaveSumBridge (endpointSumFromTo)
open ExactFlickerTheorem.ExactSpecies.PrimeEX.DehydratingPrimeEx (primeSupportFinset dehydrateNat)
open ExactFlickerTheorem.ExactSpecies.PrimeEX.RehydratingPrimeEx (rehydrateR rehydrateS rehydrateC)
open ExactFlickerTheorem.ExactSpecies.PrimeEX.ExSquareExCubeAbsorbers (toSquareAbsorberPair fromSquareAbsorberPair)
open ExactFlickerTheorem.ExactSpecies.RSC_canonicalDefinitions (cc7_primeEX_to_indexedRSC_and_species_crosswalk)
open ExactFlickerTheorem.ExactSpecies.ExactSpecies_canonicalDefinitions (cc1_purePk_refines_PA_PB_and_semiprime)
open ExactFlickerTheorem.ExactSpecies.Catalan.CatalanWeightingFunctions (catalanWeightQ)
open ExactFlickerTheorem.LimitsAndBounds.GPFownershipRules
  (gpfOf gpfShellPrecursor mem_primeSupportFinset_iff mem_primeSupport_le_gpfOf gpfOf_mem_primeSupport
   eDepthExec_prime_eq fixedBase_species_progression_gap_and_power_step)
open ExactFlickerTheorem.Goldbach.Research.SemiprimeDifference
  (product_sub_shifted_predecessors totient_rectangle_iff_distinct_primes)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ZeroOracleShadowWeaveAndKorialCalculusBridge
  (korial)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.OperationalWaveSumCommRingAndWalkBridge
  (mul_sub_sq_left sq_right_sub_mul four_factor_corner_hop_nat multilinear_corner_swap_nat
   rsc_three_channel_telescope_ring sHat tHat)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.GCircuitDiodeAndRationalWeierstrassBridge
  (flexp flog anchorProcessionChart flexp_korial_absorption_and_scaleInvariantProcession
   mkBinocularSpeciesBundleQ flexpFloorWeightQ pexpFloorWeightQ binocular14Species_classical_vs_flexp_pexp)

/-!
# `16-M2` — Additive Semiprime / Higher-Composite Shells, GPF Chaining Dichotomy & Newtonian Shadow Energy

Pure discrete `ℕ / ℤ / ℚ` (`LAW-4` & `LAW-5` clean: zero continuous imports, fully constructive):
1. **Additive Semiprime & Higher-Composite Shell Bridge:** welds `mul_sub_sq_left`, `sq_right_sub_mul`,
   `four_factor_corner_hop_nat`, `multilinear_corner_swap_nat`, and `rsc_three_channel_telescope_ring`
   directly onto `15-M1`'s `anchorProcessionChart` / `flexp` / `korial` shells with explicit `1 ≤ korial (N₁ + 1) k`
   and zero `ℕ` subtraction underflow.
2. **Computable `gSmoothPrecursors` & Universal `m = 1` vs. `m > 1` GPF Chaining Dichotomy:**
   for ALL `e ≥ 1`, locks `gpfOf`, `eDepthExec`, `gpfShellPrecursor`, injectivity, diagonal onset `g^e`,
   strictly smaller LPF `minFac ≤ p < g` for `m > 1`, and the pre-diagonal `e = 1, 1 < m < g` corollary.
3. **Newtonian Shadow Energy Gap Dilation & Monotone Telescoping:** exact `g^e` gap dilation,
   `ℕ`-safe `(g - 1) * g^e * (m₂ - m₁)` step-up, monotone chain telescoping, `GPFownershipRules`
   fixed-base progression steps, and canonical `D * T^2` decomposition.
4. **Totient Rectangle Semiprime to Binocular 14-Species Bridge:** links `product_sub_shifted_predecessors`
   and `totient_rectangle_iff_distinct_primes` directly to `15-M1`'s `mkBinocularSpeciesBundleQ`
   (`D_SP_semiprime = D_PP_distinct + D_SQA` and `H_PQC = H_P * H_Q`).
-/

-- ============================================================================
-- Section 1: Additive Semiprime, Higher-Composite & `flexp`/`korial` Shell Bridge
-- ============================================================================

/-- Lower bound `1 ≤ korial (N₁ + 1) k` guaranteeing zero `ℕ` subtraction underflow on factorial steps. -/
theorem one_le_korial_succ (N₁ k : ℕ) : 1 ≤ korial (N₁ + 1) k := by
  unfold korial
  exact Finset.one_le_prod fun j _ => Nat.le_trans (Nat.succ_pos N₁) (Nat.le_add_right (N₁ + 1) j)

/-- **Theorem 1 (Additive Semiprime, Higher-Composite & `anchorProcessionChart`/`flexp`/`korial` Shell Bridge):** -/
theorem semiprime_and_higher_composite_additive_shell_bridge :
    (∀ N₁ k : ℕ, 1 ≤ korial (N₁ + 1) k) ∧
    (∀ N₁ N₃ : ℕ, N₁ ≤ N₃ →
      flexp N₁ ≤ flexp N₃ ∧
      1 ≤ korial (N₁ + 1) (N₃ - N₁) ∧
      flexp N₃ = flexp N₁ * korial (N₁ + 1) (N₃ - N₁) ∧
      flexp N₃ - flexp N₁ = flexp N₁ * (korial (N₁ + 1) (N₃ - N₁) - 1) ∧
      flexp N₁ * flexp N₃ - flexp N₁ * flexp N₁ =
        flexp N₁ * flexp N₁ * (korial (N₁ + 1) (N₃ - N₁) - 1) ∧
      flexp N₃ * flexp N₃ - flexp N₁ * flexp N₃ =
        flexp N₃ * flexp N₁ * (korial (N₁ + 1) (N₃ - N₁) - 1) ∧
      korial (N₁ + 1) (N₃ - N₁) = flexp (N₃ - N₁) * Nat.choose N₃ (N₃ - N₁)) ∧
    (∀ N : ℕ,
      anchorProcessionChart (radixAnchor 2 (by norm_num)) N = scaleInvariantProcessionChart N ∧
      anchorProcessionChart (radixAnchor 2 (by norm_num)) N = (numericSignature5UPOf N).scaleState ∧
      anchorProcessionChart factorialAnchor N = (N, flog N, N - flexp (flog N))) ∧
    (∀ {a b : ℕ}, a ≤ b →
      a * b - a * a = a * (b - a) ∧
      a * b = (2 * endpointSumFromTo 0 a - a) + a * (b - a) ∧
      b * b - a * b = b * (b - a) ∧
      (a * b - a * a) + (b * b - a * b) = 2 * endpointSumFromTo a b - (a + b)) ∧
    (∀ {a b c d : ℕ}, a ≤ c → b ≤ d →
      c * d - a * b = (d - b) * c + (c - a) * b ∧ a * b ≤ c * d) ∧
    (∀ (k : ℕ) (a b : ℕ → ℕ), (∀ i < k, a i ≤ b i) →
      (∏ i ∈ Finset.range k, b i) - (∏ i ∈ Finset.range k, a i) =
        ∑ j ∈ Finset.range k,
          (b j - a j) * (∏ i ∈ Finset.range j, b i) * (∏ i ∈ Finset.Ico (j + 1) k, a i)) ∧
    (∀ (R_A S_A C_A R_B S_B C_B : ℤ),
      R_B * S_B ^ 2 * C_B ^ 3 - R_A * S_A ^ 2 * C_A ^ 3 =
        (R_B - R_A) * S_A ^ 2 * C_A ^ 3 +
        (sHat S_A S_B - (S_A + S_B)) * R_B * C_A ^ 3 +
        (C_B - C_A) * (2 * tHat C_B - sHat C_A C_B + C_A - C_B + C_A * C_B) * R_B * S_B ^ 2) := by
  refine ⟨one_le_korial_succ, fun N₁ N₃ hle => ?_, fun N => ?_, fun {a b} hab => ?_,
    fun {a b c d} hac hbd => four_factor_corner_hop_nat hac hbd,
    fun k a b hle => multilinear_corner_swap_nat k a b hle,
    fun R_A S_A C_A R_B S_B C_B => rsc_three_channel_telescope_ring R_A S_A C_A R_B S_B C_B⟩
  · obtain ⟨hstep, hch⟩ := flexp_korial_absorption_and_scaleInvariantProcession.2.2.1 N₁ N₃ hle
    have hk1 : 1 ≤ korial (N₁ + 1) (N₃ - N₁) := one_le_korial_succ N₁ (N₃ - N₁)
    have hfle : flexp N₁ ≤ flexp N₃ := by
      calc flexp N₁ = flexp N₁ * 1 := (mul_one _).symm
        _ ≤ flexp N₁ * korial (N₁ + 1) (N₃ - N₁) := Nat.mul_le_mul_left _ hk1
        _ = flexp N₃ := hstep.symm
    have hdiff : flexp N₃ - flexp N₁ = flexp N₁ * (korial (N₁ + 1) (N₃ - N₁) - 1) := by
      calc flexp N₃ - flexp N₁
          = flexp N₁ * korial (N₁ + 1) (N₃ - N₁) - flexp N₁ * 1 := by rw [hstep, mul_one]
        _ = flexp N₁ * (korial (N₁ + 1) (N₃ - N₁) - 1) := (Nat.mul_sub_left_distrib _ _ _).symm
    have hlo : flexp N₁ * flexp N₃ - flexp N₁ * flexp N₁ =
        flexp N₁ * flexp N₁ * (korial (N₁ + 1) (N₃ - N₁) - 1) := by
      rw [(mul_sub_sq_left hfle).1, hdiff, mul_assoc]
    have hhi : flexp N₃ * flexp N₃ - flexp N₁ * flexp N₃ =
        flexp N₃ * flexp N₁ * (korial (N₁ + 1) (N₃ - N₁) - 1) := by
      rw [(sq_right_sub_mul hfle).1, hdiff, mul_assoc]
    exact ⟨hfle, hk1, hstep, hdiff, hlo, hhi, hch⟩
  · have hchart := flexp_korial_absorption_and_scaleInvariantProcession.1 N
    exact ⟨hchart.1, hchart.2, rfl⟩
  · have h1 := mul_sub_sq_left hab
    have h2 := sq_right_sub_mul hab
    exact ⟨h1.1, h1.2.2, h2.1, h2.2.2.1⟩

-- ============================================================================
-- Section 2: Computable `gSmoothPrecursors` & Universal GPF Chaining Dichotomy
-- ============================================================================

/-- Computable `g`-smooth shell precursors in `[1, X / g^e]` with all prime factors `< g`. -/
def gSmoothPrecursors (g X e : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (X / g ^ e)).filter (fun m => ∀ p ∈ primeSupportFinset m, p < g)

private lemma primeSupportFinset_one_empty : primeSupportFinset 1 = ∅ := by
  ext p
  rw [mem_primeSupportFinset_iff (le_refl 1)]
  exact ⟨fun ⟨hp, hd⟩ => False.elim (hp.not_dvd_one hd), fun h => False.elim (Finset.notMem_empty p h)⟩

private lemma eDepthExec_one_eq_zero {g : ℕ} (hg : Nat.Prime g) : eDepthExec 1 g = 0 := by
  obtain ⟨hd, _⟩ := eDepthExec_spec (le_refl 1) hg.two_le
  by_contra hne
  exact hg.not_dvd_one (dvd_trans (dvd_pow_self g hne) hd)

private lemma eDepthExec_prime_pow_self {g : ℕ} (hg : Nat.Prime g) (e : ℕ) :
    eDepthExec (g ^ e) g = e := by
  induction e with
  | zero => simpa using eDepthExec_one_eq_zero hg
  | succ k ih =>
    rw [pow_succ, eDepthExec_mul (pow_pos hg.pos k) hg.pos hg, ih, eDepthExec_prime_eq hg hg]
    simp

private lemma eDepthExec_eq_zero_of_all_support_lt {g m : ℕ} (hg : Nat.Prime g) (hm1 : 1 ≤ m)
    (hsmooth : ∀ p ∈ primeSupportFinset m, p < g) : eDepthExec m g = 0 := by
  obtain ⟨hd, _⟩ := eDepthExec_spec hm1 hg.two_le
  by_contra hne
  have hg_mem : g ∈ primeSupportFinset m :=
    (mem_primeSupportFinset_iff hm1).mpr ⟨hg, dvd_trans (dvd_pow_self g hne) hd⟩
  exact lt_irrefl g (hsmooth g hg_mem)

private lemma gpf_shell_core {g e m : ℕ} (hg : Nat.Prime g) (he : 1 ≤ e) (hm1 : 1 ≤ m)
    (hsmooth : ∀ p ∈ primeSupportFinset m, p < g) :
    2 ≤ g ^ e * m ∧
    gpfOf (g ^ e * m) = g ∧
    eDepthExec (g ^ e * m) g = e ∧
    gpfShellPrecursor (g ^ e * m) = m := by
  have hge_pos : 0 < g ^ e := pow_pos hg.pos e
  have hge2 : 2 ≤ g ^ e :=
    le_trans hg.two_le (by simpa [pow_one] using Nat.pow_le_pow_right hg.pos he)
  have hn2 : 2 ≤ g ^ e * m := by nlinarith
  have hn1 : 1 ≤ g ^ e * m := by linarith
  have hg_dvd_n : g ∣ g ^ e * m :=
    dvd_mul_of_dvd_left (dvd_pow_self g (by linarith : e ≠ 0)) m
  have hg_le : g ≤ gpfOf (g ^ e * m) :=
    mem_primeSupport_le_gpfOf ((mem_primeSupportFinset_iff hn1).mpr ⟨hg, hg_dvd_n⟩)
  have hgpf_le : gpfOf (g ^ e * m) ≤ g := by
    obtain ⟨hq_pr, hq_dvd⟩ := (mem_primeSupportFinset_iff hn1).mp (gpfOf_mem_primeSupport hn2)
    rcases hq_pr.dvd_mul.mp hq_dvd with hd_pow | hd_m
    · exact le_of_eq ((Nat.prime_dvd_prime_iff_eq hq_pr hg).mp (hq_pr.dvd_of_dvd_pow hd_pow))
    · exact le_of_lt (hsmooth _ ((mem_primeSupportFinset_iff hm1).mpr ⟨hq_pr, hd_m⟩))
  have hgpf : gpfOf (g ^ e * m) = g := le_antisymm hgpf_le hg_le
  have hdep : eDepthExec (g ^ e * m) g = e := by
    rw [eDepthExec_mul hge_pos hm1 hg, eDepthExec_prime_pow_self hg e,
      eDepthExec_eq_zero_of_all_support_lt hg hm1 hsmooth, add_zero]
  have hprec : gpfShellPrecursor (g ^ e * m) = m := by
    unfold gpfShellPrecursor
    rw [hgpf, hdep, Nat.mul_div_right m hge_pos]
  exact ⟨hn2, hgpf, hdep, hprec⟩

/-- **Theorem 2 (GPF Species Chaining, Universal `m = 1` vs. `m > 1` Dichotomy & Pre-Diagonal Onset):** -/
theorem gpf_species_chaining_precursor_dichotomy_and_onset {g X e : ℕ}
    (hg : Nat.Prime g) (he : 1 ≤ e) :
    (∀ m ∈ gSmoothPrecursors g X e,
      g ^ e * m ≤ X ∧
      2 ≤ g ^ e * m ∧
      gpfOf (g ^ e * m) = g ∧
      eDepthExec (g ^ e * m) g = e ∧
      gpfShellPrecursor (g ^ e * m) = m) ∧
    (Function.Injective (fun m : ℕ => g ^ e * m) ∧
      ((gSmoothPrecursors g X e).image (fun m => g ^ e * m)).card = (gSmoothPrecursors g X e).card) ∧
    ((g ^ e).minFac = g ∧ gpfOf (g ^ e) = g ∧
      (g.minFac = g ∧ gpfOf g = g) ∧
      ((g * g).minFac = g ∧ gpfOf (g * g) = g)) ∧
    (∀ m ∈ gSmoothPrecursors g X e, 1 < m →
      ∃ p ∈ primeSupportFinset m, (g ^ e * m).minFac ≤ p ∧ p < g ∧ gpfOf (g ^ e * m) = g) ∧
    (∀ m : ℕ, 1 < m → m < g →
      g * m < g ^ 2 ∧ (g * m).minFac < g ∧ gpfOf (g * m) = g) := by
  have hge_ne0 : g ^ e ≠ 0 := pow_ne_zero e hg.ne_zero
  have hinj : Function.Injective (fun m : ℕ => g ^ e * m) := fun _ _ h => mul_left_cancel₀ hge_ne0 h
  have hself : ∀ k : ℕ, 1 ≤ k → (g ^ k).minFac = g ∧ gpfOf (g ^ k) = g := fun k hk => by
    have hcore := gpf_shell_core hg hk (le_refl 1) (fun p hp => by
      rw [primeSupportFinset_one_empty] at hp; exact False.elim (Finset.notMem_empty p hp))
    rw [mul_one] at hcore
    have hq_pr : Nat.Prime (g ^ k).minFac := Nat.minFac_prime (by linarith [hcore.1])
    have hq_eq : (g ^ k).minFac = g :=
      (Nat.prime_dvd_prime_iff_eq hq_pr hg).mp (hq_pr.dvd_of_dvd_pow (Nat.minFac_dvd (g ^ k)))
    exact ⟨hq_eq, hcore.2.1⟩
  have hself1 := hself 1 (le_refl 1)
  have hself2 := hself 2 (by norm_num)
  rw [pow_one] at hself1
  rw [sq] at hself2
  refine ⟨fun m hm => ?_, ⟨hinj, Finset.card_image_of_injective _ hinj⟩,
    ⟨(hself e he).1, (hself e he).2, hself1, hself2⟩, fun m hm hm_gt1 => ?_, fun m hm1 hmg => ?_⟩
  · obtain ⟨hm_icc, hsmooth⟩ := Finset.mem_filter.mp hm
    obtain ⟨hm1, hm_le⟩ := Finset.mem_Icc.mp hm_icc
    have hbound : g ^ e * m ≤ X :=
      le_trans (Nat.mul_le_mul_left (g ^ e) hm_le) (Nat.mul_div_le X (g ^ e))
    obtain ⟨hn2, hgpf, hdep, hprec⟩ := gpf_shell_core hg he hm1 hsmooth
    exact ⟨hbound, hn2, hgpf, hdep, hprec⟩
  · obtain ⟨hm_icc, hsmooth⟩ := Finset.mem_filter.mp hm
    obtain ⟨hm1, _⟩ := Finset.mem_Icc.mp hm_icc
    have hgpf := (gpf_shell_core hg he hm1 hsmooth).2.1
    have hp_pr : Nat.Prime m.minFac := Nat.minFac_prime (by linarith)
    have hp_mem : m.minFac ∈ primeSupportFinset m :=
      (mem_primeSupportFinset_iff hm1).mpr ⟨hp_pr, Nat.minFac_dvd m⟩
    have hmin_le : (g ^ e * m).minFac ≤ m.minFac :=
      Nat.minFac_le_of_dvd hp_pr.two_le (dvd_mul_of_dvd_right (Nat.minFac_dvd m) (g ^ e))
    exact ⟨m.minFac, hp_mem, hmin_le, hsmooth m.minFac hp_mem, hgpf⟩
  · have hm_pos : 1 ≤ m := by linarith
    have hsmooth : ∀ p ∈ primeSupportFinset m, p < g := fun p hp =>
      lt_of_le_of_lt (Nat.le_of_dvd hm_pos ((mem_primeSupportFinset_iff hm_pos).mp hp).2) hmg
    have hcore := gpf_shell_core hg (le_refl 1) hm_pos hsmooth
    rw [pow_one] at hcore
    have hp_pr : Nat.Prime m.minFac := Nat.minFac_prime (by linarith)
    have hp_mem : m.minFac ∈ primeSupportFinset m :=
      (mem_primeSupportFinset_iff hm_pos).mpr ⟨hp_pr, Nat.minFac_dvd m⟩
    have hmin_le : (g * m).minFac ≤ m.minFac :=
      Nat.minFac_le_of_dvd hp_pr.two_le (dvd_mul_of_dvd_right (Nat.minFac_dvd m) g)
    have hlt_sq : g * m < g ^ 2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_left hmg hg.pos
    exact ⟨hlt_sq, lt_of_le_of_lt hmin_le (hsmooth m.minFac hp_mem), hcore.2.1⟩

-- ============================================================================
-- Section 3: Newtonian Shadow Energy Gap Dilation, Step-Up & Monotone Telescoping
-- ============================================================================

private lemma monotone_zero_le {m : ℕ → ℕ} :
    ∀ {k : ℕ}, (∀ i < k, m i ≤ m (i + 1)) → m 0 ≤ m k
  | 0, _ => le_rfl
  | k + 1, hm =>
    le_trans (monotone_zero_le fun i hi => hm i (Nat.lt_succ_of_lt hi)) (hm k (Nat.lt_succ_self k))

private lemma monotone_gap_telescope_aux (g e : ℕ) (m : ℕ → ℕ) :
    ∀ k : ℕ, (∀ i < k, m i ≤ m (i + 1)) →
      (∑ i ∈ Finset.range k, (g ^ e * m (i + 1) - g ^ e * m i)) = g ^ e * (m k - m 0)
  | 0, _ => by simp
  | k + 1, hm => by
    have hm_prev : ∀ i < k, m i ≤ m (i + 1) := fun i hi => hm i (Nat.lt_succ_of_lt hi)
    have h0k : m 0 ≤ m k := monotone_zero_le hm_prev
    have hkk1 : m k ≤ m (k + 1) := hm k (Nat.lt_succ_self k)
    have hadd_sub : (m k - m 0) + (m (k + 1) - m k) = m (k + 1) - m 0 := by
      linarith [Nat.sub_add_cancel h0k, Nat.sub_add_cancel hkk1,
        Nat.sub_add_cancel (le_trans h0k hkk1)]
    rw [Finset.sum_range_succ, monotone_gap_telescope_aux g e m k hm_prev,
      ← Nat.mul_sub_left_distrib, ← Nat.mul_add, hadd_sub]

/-- **Theorem 3 (Newtonian Shadow Energy Gap Dilation, Step-Up, Monotone Telescoping & `D * T^2` Weld):** -/
theorem newtonian_shadow_energy_gap_dilation_and_telescoping :
    (∀ g e m₁ m₂ : ℕ, g ^ e * m₂ - g ^ e * m₁ = g ^ e * (m₂ - m₁)) ∧
    (∀ g e m₁ m₂ : ℕ, m₁ ≤ m₂ → 2 ≤ g →
      g ^ e * m₂ - g ^ e * m₁ ≤ g ^ (e + 1) * m₂ - g ^ (e + 1) * m₁ ∧
      (g ^ (e + 1) * m₂ - g ^ (e + 1) * m₁) - (g ^ e * m₂ - g ^ e * m₁) =
        (g - 1) * g ^ e * (m₂ - m₁)) ∧
    (∀ (g e k : ℕ) (m : ℕ → ℕ), (∀ i < k, m i ≤ m (i + 1)) →
      (∑ i ∈ Finset.range k, (g ^ e * m (i + 1) - g ^ e * m i)) = g ^ e * (m k - m 0)) ∧
    (∀ {B e p q₁ q₂ : ℕ}, 1 ≤ B → 1 ≤ e → 1 ≤ p → 1 ≤ q₁ ∧ q₁ < q₂ →
      B * q₂ ^ e - B * q₁ ^ e = B * (q₂ ^ e - q₁ ^ e) ∧
      B * q₂ ^ e - B * q₁ ^ e - 1 = B * (q₂ ^ e - q₁ ^ e) - 1 ∧
      p * q₂ - p * q₁ - 1 = p * (q₂ - q₁) - 1 ∧
      q₂ ^ (e + 1) - q₂ ^ e = q₂ ^ e * (q₂ - 1)) ∧
    (∀ {x : ℕ}, 2 ≤ x →
      let D_nat := dehydrateNat x
      let R := rehydrateR D_nat
      let S := rehydrateS D_nat
      let C := rehydrateC D_nat
      let (A_sq, T) := toSquareAbsorberPair R S C
      A_sq * T ^ 2 = x ∧
      Squarefree A_sq ∧
      fromSquareAbsorberPair A_sq T = (R, S, C) ∧
      (¬ Squarefree x ↔ 2 ≤ T)) := by
  refine ⟨fun g e m₁ m₂ => (Nat.mul_sub_left_distrib (g ^ e) m₂ m₁).symm,
    fun g e m₁ m₂ _ hg2 => ?_,
    fun g e k m hm => monotone_gap_telescope_aux g e m k hm,
    fun hB he hp hq => fixedBase_species_progression_gap_and_power_step hB he hp hq,
    fun {x} hx => ?_⟩
  · have hle_pow : g ^ e ≤ g ^ (e + 1) := by
      rw [pow_succ']
      calc g ^ e = 1 * g ^ e := (one_mul _).symm
        _ ≤ g * g ^ e := Nat.mul_le_mul_right _ (by linarith)
    have hle_gap : g ^ e * m₂ - g ^ e * m₁ ≤ g ^ (e + 1) * m₂ - g ^ (e + 1) * m₁ := by
      rw [← Nat.mul_sub_left_distrib, ← Nat.mul_sub_left_distrib]
      exact Nat.mul_le_mul_right (m₂ - m₁) hle_pow
    have hstep : (g ^ (e + 1) * m₂ - g ^ (e + 1) * m₁) - (g ^ e * m₂ - g ^ e * m₁) =
        (g - 1) * g ^ e * (m₂ - m₁) := by
      calc (g ^ (e + 1) * m₂ - g ^ (e + 1) * m₁) - (g ^ e * m₂ - g ^ e * m₁)
          = g ^ (e + 1) * (m₂ - m₁) - g ^ e * (m₂ - m₁) := by
            rw [← Nat.mul_sub_left_distrib, ← Nat.mul_sub_left_distrib]
        _ = (g ^ (e + 1) - g ^ e) * (m₂ - m₁) := (Nat.mul_sub_right_distrib _ _ _).symm
        _ = (g * g ^ e - 1 * g ^ e) * (m₂ - m₁) := by rw [pow_succ', one_mul]
        _ = (g - 1) * g ^ e * (m₂ - m₁) := by rw [← Nat.mul_sub_right_distrib]
    exact ⟨hle_gap, hstep⟩
  · have hcc := cc7_primeEX_to_indexedRSC_and_species_crosswalk hx
    dsimp only at hcc ⊢
    obtain ⟨hDT2, hSqf, hRev⟩ := hcc.2.2.2.2.2.2.2.2
    refine ⟨hDT2, hSqf, hRev, ?_⟩
    set D_nat := dehydrateNat x
    set R := rehydrateR D_nat
    set S := rehydrateS D_nat
    set C := rehydrateC D_nat
    set A_sq := (toSquareAbsorberPair R S C).1
    set T := (toSquareAbsorberPair R S C).2
    constructor
    · intro hnsq
      by_contra hlt2
      have hle1 : T ≤ 1 := Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt2)
      rcases eq_or_lt_of_le (Nat.zero_le T) with h0 | hpos
      · rw [← h0] at hDT2; simp at hDT2; linarith
      · have hT1 : T = 1 := le_antisymm hle1 (Nat.succ_le_of_lt hpos)
        rw [hT1, one_pow, mul_one] at hDT2
        exact hnsq (hDT2 ▸ hSqf)
    · intro hT2 hsq
      have hdvd : T * T ∣ x := ⟨A_sq, by rw [← hDT2, sq, mul_comm]⟩
      have hunit : IsUnit T := hsq T hdvd
      have hT1 : T = 1 := Nat.isUnit_iff.mp hunit
      linarith

-- ============================================================================
-- Section 4: Totient Rectangle Semiprime to Binocular 14-Species Bridge
-- ============================================================================

/-- **Theorem 4 (Totient Rectangle Semiprime ↔ Diagonal `SQ_A` Split & `15-M1` Binocular 14-Species Bridge):** -/
theorem totient_rectangle_semiprime_to_binocular_bridge :
    (∀ {p q : ℕ}, 2 ≤ p → 2 ≤ q →
      p * q - ((p - 1) * (q - 1) - 1) = p + q ∧
      ((p * q).totient = (p - 1) * (q - 1) ↔ Nat.Prime p ∧ Nat.Prime q ∧ p ≠ q)) ∧
    (∀ {p q : ℕ}, Nat.Prime p → Nat.Prime q →
      (p ≠ q → (p * q).totient = (p - 1) * (q - 1) ∧ p * q - ((p * q).totient - 1) = p + q) ∧
      ((p * p).totient = p * (p - 1) ∧ (p * p).totient ≠ (p - 1) * (p - 1))) ∧
    (∀ (S : Finset ℕ) (w : ℕ → ℚ),
      let B := mkBinocularSpeciesBundleQ S w
      B.D_SP_semiprime = B.D_PP_distinct + B.D_SQA ∧
      2 * B.D_SP_semiprime = (∑ p ∈ S, w p) ^ 2 + B.D_SQA) ∧
    (∀ (S : Finset ℕ), (∀ p ∈ S, 2 ≤ p) →
      let B_L := mkBinocularSpeciesBundleQ S catalanWeightQ
      let B_F := mkBinocularSpeciesBundleQ S flexpFloorWeightQ
      let B_P := mkBinocularSpeciesBundleQ S pexpFloorWeightQ
      (B_L.D_SP_semiprime = B_L.D_PP_distinct + B_L.D_SQA ∧ B_L.H_PQC = B_L.H_P * B_L.H_Q) ∧
      (B_F.D_SP_semiprime = B_F.D_PP_distinct + B_F.D_SQA ∧ B_F.H_PQC = B_F.H_P * B_F.H_Q) ∧
      (B_P.D_SP_semiprime = B_P.D_PP_distinct + B_P.D_SQA ∧ B_P.H_PQC = B_P.H_P * B_P.H_Q)) := by
  refine ⟨fun {p q} hp hq =>
      ⟨product_sub_shifted_predecessors hp hq, totient_rectangle_iff_distinct_primes hp hq⟩,
    fun {p q} hp hq => ?_, fun S w => ?_, fun S hS => ?_⟩
  · have hpp_tot : (p * p).totient = p * (p - 1) := by
      rw [← sq, Nat.totient_prime_pow hp (by norm_num : 0 < 2)]
      simp only [Nat.reduceSub, pow_one]
    have hpp_ne : (p * p).totient ≠ (p - 1) * (p - 1) := fun h =>
      ((totient_rectangle_iff_distinct_primes hp.two_le hp.two_le).mp h).2.2 rfl
    refine ⟨fun hne => ?_, hpp_tot, hpp_ne⟩
    have htot := (totient_rectangle_iff_distinct_primes hp.two_le hq.two_le).mpr ⟨hp, hq, hne⟩
    exact ⟨htot, by rw [htot]; exact product_sub_shifted_predecessors hp.two_le hq.two_le⟩
  · have hcc := (cc1_purePk_refines_PA_PB_and_semiprime S
      (fun p => w p) (fun p => (w p) ^ 2) (fun p => (w p) ^ 4 / (1 - (w p) ^ 2))
      (fun p => (w p) ^ 3) (fun p => (w p) ^ 5) (fun p => (w p) ^ 7 / (1 - (w p) ^ 2))).2.2.2
      (fun _ _ => rfl)
    exact ⟨rfl, hcc⟩
  · have hbin := binocular14Species_classical_vs_flexp_pexp.1 S hS
    exact ⟨⟨rfl, hbin.1.2⟩, ⟨rfl, hbin.2.1.2⟩, ⟨rfl, hbin.2.2.2⟩⟩

end

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.AdditiveSemiprimeCompositeAndGPFShadowEnergyBridge

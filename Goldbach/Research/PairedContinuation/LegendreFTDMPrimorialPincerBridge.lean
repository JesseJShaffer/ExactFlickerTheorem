import Goldbach.Research.PairedContinuation.Batch14ActiveSupportFrechetAndCatalanProductTransfers
import Goldbach.Research.PairedContinuation.PrimorialPkLimitsAndAllKReciprocityTower
import Goldbach.Research.PairedContinuation.DiscreteAbelAndPincerCalculus
import LegendreClosure.LegendreSingleSquareShellCapstone
import LegendreClosure.LegendreWaveSumAndPvenFreeWindow
import LegendreClosure.KorialFTDMFilterBank
import FlickerWaveform.ExactFlicker

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreFTDMPrimorialPincerBridge

open scoped BigOperators
open ExactFlickerTheorem.Topologies.EuclideanFractionSignatures
  (RationalPincer pincerWidthQ)
open ExactFlickerTheorem.Topologies.Domains.ExactExponentDomains_PrimeEx
  (mem_primeDivisorSupport_iff)
open ExactFlickerTheorem.ExactSpecies.PrimeEX.DehydratingPrimeEx
  (primeSupportFinset)
open ExactFlickerTheorem.FlickerWaveform.ExactFlicker
  (gpfMaxPrime)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Batch14ActiveSupportFrechetAndCatalanProductTransfers
  (clipped_quotient_clock_gcd_and_onset depthBandH_complete_period_zero_and_t1_hull
   h1_guarded_product_membership_and_support_invariance
   cauchy_schwarz_uncentered_and_centered_prime_floors fine14_exponent_register_partition)
open ExactFlickerTheorem.FlickerWaveform.EuclideanAnchorBridge
  (nativePrimeAt)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Mod12BilateralWaveAndGram
  (depthBandH)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.PrimorialPkLimitsAndAllKReciprocityTower
  (korialPrimeProd korial_rough_first_Pk_and_omega_bound
   all_k_exact_zero_slack_primorial_inclusion_exclusion)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.DiscreteAbelAndPincerCalculus
  (pincerLoQ pincerHiQ memPincerQ pincerLoQ_eq_div pincerHiQ_eq_div pincerWidthQ_eq_sub
   pincerSub pincerSub_mem)
open ExactFlickerTheorem.LegendreClosure.LegendreSingleSquareShellCapstone
  (LegendreConjectureTarget LegendreThreeBandMarginAbove SingleSquareShell
   bp1RoughSurvivors bp2Primes bp2OwnerFiberOnSubset
   prime_in_subset_of_owner_budget_lt legendre_conjecture_of_threeBandMargin)
open ExactFlickerTheorem.LegendreClosure.LegendreWaveSumAndPvenFreeWindow
  (legendre_open_window_zero_squares legendre_composite_owned_by_pven_le_n)
open ExactFlickerTheorem.LegendreClosure.KorialFTDMFilterBank
  (wOrthZ wOrthZ_ac_zero_mean_on_uncaptured parsevalE2Q parsevalE2Q_nonneg)

attribute [local instance 10] Classical.propDecidable

/-!
# `G2.50` (Option 3) — Pure-Discrete Legendre `T1` + `T3` Upgrade via FTDM Clocks, Primorial `P_k#` Caps & `#150` Euclidean / Fractional Pincers

Strictly pure discrete `ℕ / ℤ / ℚ` (`LAW-4` & `LAW-5` clean: zero `ℝ`/`ℂ`/`Analysis` imports,
zero forbidden tactics or kernel limit overrides):

1. **Track `T3` Euclidean Active-Support Bracket & `#143` Zero-Square Shell (`legendre_shell_euclidean_active_support_bracket`):**
   Exact integer quotient bracket `S² < p q k < (S + 1)² ↔ S² / (p k) + 1 ≤ q ∧ q ≤ ((S + 1)² - 1) / (p k)`,
   `#143` zero-square open shell exclusion, and Batch 14 zero-hit support invariance (`Q` and `L_C`).
2. **Track `T3` Fine-14, Primorial/K-orial Contributor Cap & Disjoint LPF/GPF Partitions (`legendre_shell_fine14_primorial_and_lpf_gpf_partition`):**
   Combines `(S + 1)² ≤ korialPrimeProd m (K + 1) ⇒ ω(n) ≤ K`, `Fine-14` `e = ρ + 2s + 3c`,
   `#143` `n.minFac ≤ S` on every shell composite, and zero-overlap LPF (`Nat.minFac`) / GPF (`gpfMaxPrime`) slices.
3. **Track `T1` `#150` Ratio Pincers, `#017` Clocks & `#125` Complete-Period Cancellation (`pincerOfRatioBounds`, `legendre_t1_clipped_block_ftdm_and_pincer`):**
   Constructs computable `#150` `RationalPincer` brackets `[lo/m, hi/m]` on `K / m` and `C̄ / (m + 1)`,
   proving `(C̄ / (m + 1) < K / m)` directly from `0 < pincerLoQ (pincerSub I_Km I_Cm)` alongside
   `#017` clocks, `#125` AC zero-mean & `parsevalE2Q ≥ 0`, and `Batch14` `depthBandH` orthogonality.
4. **Unified `T1`+`T3` Primorial / Cauchy–Schwarz Transfer to `#128` Gate `G6` (`legendre_t1_t3_primorial_cauchy_schwarz_to_gateG6`):**
   Connects `cauchy_schwarz_uncentered_and_centered_prime_floors` and `all_k_exact_zero_slack_primorial_inclusion_exclusion`
   cleanly into `#128` `prime_in_subset_of_owner_budget_lt` and `legendre_conjecture_of_threeBandMargin`.
-/

-- ============================================================================
-- Section 1 (`T3`): Euclidean Active-Support Bracket, `#143` & Fine-14 / Primorial
-- ============================================================================

private lemma lt_mul_iff_div_add_one_le {a m q : ℕ} (hm : 0 < m) :
    a < q * m ↔ a / m + 1 ≤ q := by
  have hdm := Nat.div_add_mod a m
  have hlt := Nat.mod_lt a hm
  constructor
  · intro h
    by_contra hlt_q
    have hq_le : q ≤ a / m := by lia
    have hqm : q * m ≤ (a / m) * m := Nat.mul_le_mul_right m hq_le
    rw [mul_comm] at hqm
    lia
  · intro h
    have hqm : m * (a / m + 1) ≤ m * q := Nat.mul_le_mul_left m h
    rw [mul_add, mul_one] at hqm
    rw [mul_comm q m]
    lia

private lemma gpfMaxPrime_spec_leg {n : ℕ} (hn2 : 2 ≤ n) :
    Nat.Prime (gpfMaxPrime n) ∧ gpfMaxPrime n ∣ n ∧
    ∀ q : ℕ, Nat.Prime q → q ∣ n → q ≤ gpfMaxPrime n := by
  have hp_dvd := Nat.minFac_dvd n
  have hp_pr : Nat.Prime n.minFac := Nat.minFac_prime (by lia)
  have hmem : n.minFac ∈ primeSupportFinset n := by
    unfold primeSupportFinset
    exact (mem_primeDivisorSupport_iff (by lia)).mpr ⟨hp_pr, hp_dvd⟩
  have hne : (primeSupportFinset n).Nonempty := ⟨n.minFac, hmem⟩
  have hgpf : gpfMaxPrime n = (primeSupportFinset n).max' hne := by
    unfold gpfMaxPrime
    simp only [hne, ↓reduceDIte]
  rw [hgpf]
  have hspec := (mem_primeDivisorSupport_iff (by lia)).mp ((primeSupportFinset n).max'_mem hne)
  exact ⟨hspec.1, hspec.2, fun q hq hqn => (primeSupportFinset n).le_max' q (by
    unfold primeSupportFinset
    exact (mem_primeDivisorSupport_iff (by lia)).mpr ⟨hq, hqn⟩)⟩

/-- **Track `T3.1` (`#143` Zero-Square Shell + Euclidean Active-Support Bracket + Batch 14 Support Invariance):**
    1. Exact quotient bracket `S² < p q k < (S + 1)² ↔ S² / (p k) + 1 ≤ q ∧ q ≤ ((S + 1)² - 1) / (p k)`;
    2. `#143` zero squares inside `(S², (S + 1)²)`;
    3. Guarded range bounds `c < q ∧ p q ≤ B_dense ∧ q ≤ p k` and zero-hit support invariance `Q, L_C`. -/
theorem legendre_shell_euclidean_active_support_bracket
    (S p k c B_dense q : ℕ) (hp : 0 < p) (hk : 0 < k) (C : Finset ℕ) (m : ℕ → ℕ)
    (hQ : 0 < ∑ j ∈ C, m j) :
    ((S ^ 2 < p * q * k ∧ p * q * k < (S + 1) ^ 2) ↔
      (S ^ 2 / (p * k) + 1 ≤ q ∧ q ≤ ((S + 1) ^ 2 - 1) / (p * k))) ∧
    ((S ^ 2 < p * q * k ∧ p * q * k < (S + 1) ^ 2 ∧ c < q ∧ p * q ≤ B_dense ∧ q ≤ p * k) ↔
      (max (c + 1) (((S ^ 2 + 1) + p * k - 1) / (p * k)) ≤ q ∧
        q ≤ min (((S + 1) ^ 2 - 1) / (p * k)) (min (B_dense / p) (p * k)))) ∧
    (∀ T : ℕ, S * S < T → T < (S + 1) * (S + 1) → ∀ r : ℕ, T ≠ r * r) ∧
    (let C_pos := C.filter (fun j => 0 < m j)
     let Q := ∑ j ∈ C, m j
     let L_C := ∑ j ∈ C, (m j) ^ 2
     Q = (∑ j ∈ C_pos, m j) ∧ L_C = (∑ j ∈ C_pos, (m j) ^ 2) ∧
     1 ≤ ((C_pos.card : ℚ) * (L_C : ℚ)) / (Q : ℚ) ^ 2) := by
  have hpk : 0 < p * k := Nat.mul_pos hp hk
  have h1 : (S ^ 2 < p * q * k ∧ p * q * k < (S + 1) ^ 2) ↔
      (S ^ 2 / (p * k) + 1 ≤ q ∧ q ≤ ((S + 1) ^ 2 - 1) / (p * k)) := by
    have hmul : p * q * k = q * (p * k) := by ring
    have hpos_sq : 1 ≤ (S + 1) ^ 2 := Nat.one_le_pow 2 (S + 1) (Nat.succ_pos S)
    rw [hmul, lt_mul_iff_div_add_one_le hpk, show q * (p * k) < (S + 1) ^ 2 ↔ q * (p * k) ≤ (S + 1) ^ 2 - 1 by lia,
      ← Nat.le_div_iff_mul_le hpk]
  have h2 := h1_guarded_product_membership_and_support_invariance p k c (S ^ 2 + 1) ((S + 1) ^ 2 - 1) B_dense q hp hk C m hQ
  have h2_eq : (S ^ 2 < p * q * k ∧ p * q * k < (S + 1) ^ 2 ∧ c < q ∧ p * q ≤ B_dense ∧ q ≤ p * k) ↔
      (max (c + 1) (((S ^ 2 + 1) + p * k - 1) / (p * k)) ≤ q ∧
        q ≤ min (((S + 1) ^ 2 - 1) / (p * k)) (min (B_dense / p) (p * k))) := by
    have hpos_sq : 1 ≤ (S + 1) ^ 2 := Nat.one_le_pow 2 (S + 1) (Nat.succ_pos S)
    rw [← h2.1]
    constructor
    · rintro ⟨hl, hr, hrest⟩; exact ⟨hl, by lia, hrest⟩
    · rintro ⟨hl, hr, hrest⟩; exact ⟨hl, by lia, hrest⟩
  exact ⟨h1, h2_eq, fun T hlo hhi r hr =>
    legendre_open_window_zero_squares S r ⟨hr ▸ hlo, hr ▸ hhi⟩, h2.2⟩

/-- **Track `T3.2` (`G2.49` K-orial Contributor Limit + `Fine-14` + `#143` Disjoint LPF/GPF Partition):**
    Whenever `(S + 1)² ≤ korialPrimeProd m (K + 1)`:
    1. Every `m`-rough integer `n` in `(S², (S + 1)²)` has `n.primeFactors.card ≤ K` (`0` `P-(K+1)` leakage);
    2. Every exponent `e` decomposes via `Fine-14` (`e = ρ + 2s + 3c`, `ρ, s ∈ {0, 1}`);
    3. Every composite `n` in `(S², (S + 1)²)` satisfies `2 ≤ n.minFac ≤ S` (`#143`),
       and shell composites partition with zero overlap by both LPF (`minFac ≤ S`) and GPF (`gpfMaxPrime`). -/
theorem legendre_shell_fine14_primorial_and_lpf_gpf_partition
    (S m K : ℕ) (hS : 1 ≤ S) (hm_bound : (S + 1) ^ 2 ≤ korialPrimeProd m (K + 1)) :
    let shellComps := (Finset.Ioo (S ^ 2) ((S + 1) ^ 2)).filter (fun n => ¬ Nat.Prime n)
    (∀ n ∈ Finset.Ioo (S ^ 2) ((S + 1) ^ 2),
      (∀ p ∈ n.primeFactors, nativePrimeAt m ≤ p) → n.primeFactors.card ≤ K) ∧
    (∀ n : ℕ, ∀ p : ℕ, let e := n.factorization p
      let rho := if e = 1 then 1 else 0
      let c := if 3 ≤ e ∧ e % 2 = 1 then 1 else 0
      let s := e / 2 - c
      e = rho + 2 * s + 3 * c ∧ (rho = 0 ∨ rho = 1) ∧ (c = 0 ∨ c = 1)) ∧
    (∀ n ∈ shellComps, 2 ≤ n.minFac ∧ n.minFac ≤ S) ∧
    shellComps.card = ∑ q ∈ Finset.Icc 2 S, (shellComps.filter (fun n => n.minFac = q)).card ∧
    shellComps.card = ∑ q ∈ Finset.Icc 2 ((S + 1) ^ 2 - 1), (shellComps.filter (fun n => gpfMaxPrime n = q)).card := by
  dsimp only
  set shellComps := (Finset.Ioo (S ^ 2) ((S + 1) ^ 2)).filter (fun n => ¬ Nat.Prime n)
  have hS2 : ∀ n ∈ Finset.Ioo (S ^ 2) ((S + 1) ^ 2), 2 ≤ n := fun n hn => by
    have h1 := (Finset.mem_Ioo.mp hn).1
    have hS1 : 1 ≤ S ^ 2 := Nat.one_le_pow 2 S hS
    lia
  have hrough : ∀ n ∈ Finset.Ioo (S ^ 2) ((S + 1) ^ 2),
      (∀ p ∈ n.primeFactors, nativePrimeAt m ≤ p) → n.primeFactors.card ≤ K := by
    intro n hn hr
    have h1 := (Finset.mem_Ioo.mp hn).1
    have h2 := (Finset.mem_Ioo.mp hn).2
    have hpos : 1 ≤ n := by have := Nat.one_le_pow 2 S hS; lia
    exact ((korial_rough_first_Pk_and_omega_bound m K).2.2.2 n hpos hr).2
      (lt_of_lt_of_le h2 hm_bound)
  have hfine : ∀ n p : ℕ, let e := n.factorization p
      let rho := if e = 1 then 1 else 0
      let c := if 3 ≤ e ∧ e % 2 = 1 then 1 else 0
      let s := e / 2 - c
      e = rho + 2 * s + 3 * c ∧ (rho = 0 ∨ rho = 1) ∧ (c = 0 ∨ c = 1) := fun n p => by
    have hf := fine14_exponent_register_partition (n.factorization p)
    refine ⟨hf, ?_, ?_⟩ <;> split_ifs <;> simp
  have hmin : ∀ n ∈ shellComps, 2 ≤ n.minFac ∧ n.minFac ≤ S := by
    intro n hn
    have hn_ioo := (Finset.mem_filter.mp hn).1
    have hn_np := (Finset.mem_filter.mp hn).2
    have h2 := hS2 n hn_ioo
    have hlo : S * S < n := by rw [← sq]; exact (Finset.mem_Ioo.mp hn_ioo).1
    have hhi : n < (S + 1) * (S + 1) := by rw [← sq]; exact (Finset.mem_Ioo.mp hn_ioo).2
    have hown := legendre_composite_owned_by_pven_le_n hlo hhi hn_np
    exact ⟨(Nat.minFac_prime (by lia)).two_le, hown.2.1⟩
  have hlpf : shellComps.card = ∑ q ∈ Finset.Icc 2 S, (shellComps.filter (fun n => n.minFac = q)).card := by
    have hmaps : ∀ n ∈ shellComps, n.minFac ∈ Finset.Icc 2 S := fun n hn => by
      have hm := hmin n hn
      exact Finset.mem_Icc.mpr hm
    rw [Finset.card_eq_sum_card_fiberwise (f := Nat.minFac) (s := shellComps) (t := Finset.Icc 2 S) hmaps]
  have hgpf : shellComps.card =
      ∑ q ∈ Finset.Icc 2 ((S + 1) ^ 2 - 1), (shellComps.filter (fun n => gpfMaxPrime n = q)).card := by
    have hmaps : ∀ n ∈ shellComps, gpfMaxPrime n ∈ Finset.Icc 2 ((S + 1) ^ 2 - 1) := fun n hn => by
      have hn_ioo := (Finset.mem_filter.mp hn).1
      have h2 := hS2 n hn_ioo
      have hhi := (Finset.mem_Ioo.mp hn_ioo).2
      obtain ⟨hg_pr, hg_dvd, _⟩ := gpfMaxPrime_spec_leg h2
      exact Finset.mem_Icc.mpr ⟨hg_pr.two_le, le_trans (Nat.le_of_dvd (by lia) hg_dvd) (by lia)⟩
    rw [Finset.card_eq_sum_card_fiberwise (f := gpfMaxPrime)
      (s := shellComps) (t := Finset.Icc 2 ((S + 1) ^ 2 - 1)) hmaps]
  exact ⟨hrough, hfine, hmin, hlpf, hgpf⟩

-- ============================================================================
-- Section 2 (`T1` & Gate `G6`): `#150` Ratio Pincers, `#017`/`#125` Clocks & Bridge
-- ============================================================================

/-- Computable `#150` `RationalPincer` enclosing integer ratio `K / m` whenever `lo ≤ K ≤ hi` (`0 < m`). -/
def pincerOfRatioBounds (lo hi : ℤ) (m : ℕ) (hm : 0 < m) (hle : lo ≤ hi) : RationalPincer where
  loNum := lo
  loDen := m
  hiNum := hi
  hiDen := m
  hlo := hm
  hhi := hm
  hord := mul_le_mul_of_nonneg_right hle (Int.natCast_nonneg m)

theorem pincerOfRatioBounds_mem_and_width (lo K hi : ℤ) (m : ℕ) (hm : 0 < m) (hle : lo ≤ hi)
    (hlo : lo ≤ K) (hhi : K ≤ hi) :
    memPincerQ ((K : ℚ) / (m : ℚ)) (pincerOfRatioBounds lo hi m hm hle) ∧
    pincerWidthQ (pincerOfRatioBounds lo hi m hm hle) = ((hi : ℚ) - (lo : ℚ)) / (m : ℚ) := by
  have hmQ : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr hm
  have hloQ : (lo : ℚ) ≤ (K : ℚ) := by exact_mod_cast hlo
  have hhiQ : (K : ℚ) ≤ (hi : ℚ) := by exact_mod_cast hhi
  constructor
  · unfold memPincerQ
    rw [pincerLoQ_eq_div, pincerHiQ_eq_div]
    unfold pincerOfRatioBounds; dsimp only
    exact ⟨div_le_div_of_nonneg_right hloQ hmQ.le, div_le_div_of_nonneg_right hhiQ hmQ.le⟩
  · rw [pincerWidthQ_eq_sub, pincerLoQ_eq_div, pincerHiQ_eq_div]
    unfold pincerOfRatioBounds; dsimp only
    ring

/-- **Track `T1` (`#017` Clocks + `#125` Complete-Period Orthogonality + `#150` Ratio Difference Pincer):**
    1. Encloses `K / m` and `C̄ / (m + 1)` in `#150` pincers `I_Km, I_Cm` and proves
       `0 < pincerLoQ (pincerSub I_Km I_Cm) → C̄ / (m + 1) < K / m`;
    2. Bundles `#017` gcd-reduced clipped clock congruence, `#125` `wOrthZ_ac_zero_mean_on_uncaptured`
       & `0 ≤ parsevalE2Q`, and Batch 14 `depthBandH` complete-period cancellation! -/
theorem legendre_t1_clipped_block_ftdm_and_pincer
    {loK K hiK loC Cbar hiC : ℤ} {m : ℕ} (hm : 0 < m)
    (hleK : loK ≤ hiK) (hK_mem : loK ≤ K ∧ K ≤ hiK)
    (hleC : loC ≤ hiC) (hC_mem : loC ≤ Cbar ∧ Cbar ≤ hiC) :
    let I_Km := pincerOfRatioBounds loK hiK m hm hleK
    let I_Cm := pincerOfRatioBounds loC hiC (m + 1) (Nat.succ_pos m) hleC
    memPincerQ ((K : ℚ) / (m : ℚ) - (Cbar : ℚ) / ((m + 1 : ℕ) : ℚ)) (pincerSub I_Km I_Cm) ∧
    (0 < pincerLoQ (pincerSub I_Km I_Cm) → (Cbar : ℚ) / ((m + 1 : ℕ) : ℚ) < (K : ℚ) / (m : ℚ)) ∧
    (∀ (A p e t r a b : ℕ), 0 < p →
      let g := Nat.gcd A (p ^ e); let T := (p ^ e) / g
      (p ^ e ∣ (A * t + r) ↔ g ∣ r ∧ T ∣ ((A / g) * t + r / g)) ∧
      ((a ≤ A * t + r ∧ A * t + r < b) ↔ A * t + r ∈ Finset.Ico a b)) ∧
    (∀ (q R u : ℕ), 1 ≤ q → Nat.Coprime q R →
      ∑ j ∈ Finset.range q, wOrthZ q (j * R + u) = 0) ∧
    (∀ (R Q : Finset ℕ), 0 ≤ parsevalE2Q R Q) ∧
    (∀ (A p q e r tMin : ℕ), Nat.Prime p → Nat.Prime q → 1 ≤ e →
      Nat.Coprime A (p ^ e) → Nat.Coprime A p → Nat.Coprime A q →
      (∑ t ∈ Finset.Ico tMin (tMin + p ^ e), depthBandH p e (A * t + r)) = 0) := by
  dsimp only
  set I_Km := pincerOfRatioBounds loK hiK m hm hleK
  set I_Cm := pincerOfRatioBounds loC hiC (m + 1) (Nat.succ_pos m) hleC
  have hKm := (pincerOfRatioBounds_mem_and_width loK K hiK m hm hleK hK_mem.1 hK_mem.2).1
  have hCm := (pincerOfRatioBounds_mem_and_width loC Cbar hiC (m + 1) (Nat.succ_pos m) hleC hC_mem.1 hC_mem.2).1
  have hsub := pincerSub_mem hKm hCm
  refine ⟨hsub, fun hpos => ?_, ?_, fun q R u hq hcop => wOrthZ_ac_zero_mean_on_uncaptured hq hcop u,
    fun R Q => parsevalE2Q_nonneg R Q, fun A p q e r tMin hp hq he hcp hcp1 hcq1 =>
      (depthBandH_complete_period_zero_and_t1_hull (E := 0) hp hq he hcp hcp1 hcq1).1⟩
  · have hlt : 0 < (K : ℚ) / (m : ℚ) - (Cbar : ℚ) / ((m + 1 : ℕ) : ℚ) := lt_of_lt_of_le hpos hsub.1
    linarith
  · intro A p e t r a b hp
    have hc := clipped_quotient_clock_gcd_and_onset (e := e) (t := t) (r := r) (a := a) (b := b) A hp
    exact ⟨hc.1, hc.2.2.1⟩

/-- **Unified `T1 + T3` Transfer to `#128` Gate `G6` (`LegendreConjectureTarget`):**
    1. Combines Batch 14 uncentered & centered Cauchy–Schwarz prime floors with `G2.49` all-`k` zero-slack
       primorial inclusion–exclusion (`korial_rough_first_Pk_and_omega_bound` + `all_k_exact_zero_slack_primorial_inclusion_exclusion`);
    2. Transfers directly to `#128` `prime_in_subset_of_owner_budget_lt` on any rough subset `T` and
       `legendre_conjecture_of_threeBandMargin` (`S₀ ≤ 33`). -/
theorem legendre_t1_t3_primorial_cauchy_schwarz_to_gateG6
    (S S_P S_C T Q_act : Finset ℕ) (m_fn : ℕ → ℕ) (K_cap : ℕ)
    (hpart : S_P ∪ S_C = S) (hdisj : Disjoint S_P S_C) (ha : 0 < S.card)
    (hQ : ∀ q ∈ Q_act, Nat.Prime q) (hT2 : ∀ n ∈ T, 2 ≤ n)
    (hPrime_iff : ∀ n ∈ T, Nat.Prime n ↔ (Q_act.filter (· ∣ n)).card = 0)
    (hCard_le : ∀ n ∈ T, (Q_act.filter (· ∣ n)).card ≤ K_cap)
    (hLPF : ∀ n ∈ T, ¬ Nat.Prime n → n.minFac ∈ Q_act) :
    let a := S.card; let G := S_P.card; let Q_P := ∑ k ∈ S_P, m_fn k
    let N := ∑ k ∈ S, m_fn k; let L₂ := ∑ k ∈ S, (m_fn k) ^ 2
    (N ^ 2 ≤ a * L₂ ∧ N - Nat.sqrt ((a - G) * L₂) ≤ Q_P ∧
      G * N ≤ a * Q_P + Nat.sqrt (G * (a - G) * (a * L₂ - N ^ 2))) ∧
    (((T.filter Nat.Prime).card : ℤ) = (T.card : ℤ) -
        ∑ U ∈ Q_act.powerset.filter (fun U => 1 ≤ U.card ∧ U.card ≤ K_cap),
          (-1 : ℤ) ^ (U.card - 1) * ((T.filter (fun n => (∏ q ∈ U, q) ∣ n)).card : ℤ)) ∧
    (∀ {W_s z₃ Sh A B : ℕ} {T_sub : Finset ℕ},
      SingleSquareShell Sh A B → B < (z₃ + 1) ^ 3 → T_sub ⊆ bp1RoughSurvivors W_s z₃ A B →
      (∑ q ∈ bp2Primes z₃ Sh, (bp2OwnerFiberOnSubset T_sub q).card) < T_sub.card →
      ∃ n ∈ T_sub, Nat.Prime n) ∧
    (∀ {S₀ : ℕ}, S₀ ≤ 33 → LegendreThreeBandMarginAbove S₀ → LegendreConjectureTarget) := by
  exact ⟨cauchy_schwarz_uncentered_and_centered_prime_floors S S_P S_C m_fn hpart hdisj ha,
    (all_k_exact_zero_slack_primorial_inclusion_exclusion T Q_act K_cap hQ hT2 hPrime_iff hCard_le hLPF).1,
    fun hSh hCube hSub hMargin => prime_in_subset_of_owner_budget_lt hSh hCube hSub hMargin,
    fun hS₀ hM => legendre_conjecture_of_threeBandMargin hS₀ hM⟩

#print axioms legendre_shell_euclidean_active_support_bracket
#print axioms legendre_shell_fine14_primorial_and_lpf_gpf_partition
#print axioms pincerOfRatioBounds_mem_and_width
#print axioms legendre_t1_clipped_block_ftdm_and_pincer
#print axioms legendre_t1_t3_primorial_cauchy_schwarz_to_gateG6

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreFTDMPrimorialPincerBridge

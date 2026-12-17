import Goldbach.Research.OptionCThreeBurners.Burner1_GoldbachLPFPartitionAndTwoRayBonfBridge
import Goldbach.Research.LegendreFirstOwner.BilateralLegendreCrossArmAndMultiVarStrippingBridge

set_option autoImplicit false

/-!
# Neon Path 06 (`v3.74.0`) · Option 1A — Burner 1 (Goldbach): Raised-Cutoff Cube-Root Zero-Triprime Identity, Split-Band `#052` Triprime Localization, Bilateral `2N²` Mirror Collapse, & Anchored/2-Ray Dominance

Pure discrete `ℕ` / `ℤ` / `Finset` (`0` `ℝ`/`ℂ` imports, `0` forbidden tokens, `0` `Classical.` syntax).

Promotes the verified Phase-1 Goldbach discoveries from
`V374_ThreeBurnerRaisedCutoffAndTunedBaseLab/probe1_goldbach_raised_cutoff_triprime_and_bilateral_2N2.py`:
  1. **Cube-Root Zero-Triprime Goldbach Identity (`goldbach_cubeRoot_no_triprimes`,
     `goldbach_annulusLin_cubeRoot_exact_eq_pi`):**
     Whenever `1 ≤ b` and `E < (b + 1)^3` (e.g., `b = ⌊∛E⌋`), EVERY surviving mirror arm has
     `ω(E - a) ≤ 2` (`0` triprimes!), collapsing the Level-1 linear score to **100.00% exact equality**:
       `2 * M - C₁ - Q_pow = π_mirror` (ZERO triprime defect, ZERO `C₂`!).
  2. **Split-Band `#052` Disjoint-LPF Triprime Localization (`goldbach_triprime_minFac_in_split_band`,
     `goldbach_triprime_card_eq_sum_tdm_lpf_split_band`):**
     For any cutoff `1 ≤ b`, every mirror triprime (`ω(E - a) = 3`) has its unique `#052` prime owner
     `q = (E - a).minFac` strictly inside the narrow band `b < q` and `q^3 ≤ E`, with cofactor
     `u = (E - a) / q ≥ q^2` (explaining the `7×–137×` triprime collapse when raising `b` from
     `E^(1/4)` to `E^(3/10)`!).
  3. **Bilateral Goldbach `E = 2N²` Mirror Receiver & Cube-Root Extinction (`goldbach_bilateral_2N2_primePair`,
     `goldbach_bilateral_2N2_linJoin_le_piBoth`, `goldbach_bilateral_2N2_cubeRoot_exact_zero_triprimes`):**
     Links `v3.73.0`'s bilateral `N² ± r` carrier (`#150 scaleGcd r N = 1`, zero cross-arm `#052`
     crosstalk) directly to `GoldbachPrimePair (2 * N ^ 2)`, proving universal Level-1 join soundness
     (`3M - C₁,₋ - C₁,₊ - Q₋ - Q₊ ≤ π_both(2N²)`) and exact zero-triprime collapse at
     `N² + 2N < (b + 1)^3` (`join = π₋ + π₊ - M`).
  4. **Phase-Anchored Sub-Wheel & Exact 2-Ray Bonferroni Dominance (`goldbach_anchored_and_twoRay_dominance`):**
     Proves `|U \ ⋃_{q ∈ B_full} S_q| ≤ min(|U \ ⋃_{q ∈ B_sub} S_q|, |U| - ∑|S_q| + ∑_{i<j}|S_i ∩ S_j|)`
     for every finite sub-bank `B_sub ⊆ B_full`.
-/

namespace ExactFlickerTheorem.Research.OptionCThreeBurners

open Finset
open Goldbach.limits.PrimeToPrimeComplementRelationships (GoldbachPrimePair)
open ExactSpecies.RSC_canonicalDefinitions
open ExactFlickerTheorem.Research.LemniscateOuroboros
open ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.TimeDivisionGapMultiplexor

section

variable {P_acc : ℕ → Prop} [DecidablePred P_acc] {E b a : ℕ}

-- ============================================================================
-- Section 1: Cube-Root Zero-Triprime Collapse (`E < (b + 1)^3`)
-- ============================================================================

private lemma goldbachCarrier_primeFactors_gt_b (ha : a ∈ goldbachMirrorCarrier P_acc E b) :
    ∀ q ∈ (E - a).primeFactors, b < q := by
  have hrough := (mem_filter.mp ha).2.2.2.1
  intro q hq
  obtain ⟨hqp, hqd, _⟩ := Nat.mem_primeFactors.mp hq
  by_contra hle
  exact hrough q (mem_Icc.mpr ⟨hqp.two_le, Nat.not_lt.mp hle⟩) hqp hqd

/-- **Cube-Root Zero-Triprime Bound on Goldbach Mirrors (`E < (b + 1)^3`):**
whenever `1 ≤ b` and `E < (b + 1)^3`, every mirror arm `E - a` in `goldbachMirrorCarrier P_acc E b`
has at most `2` distinct prime factors (`0` triprimes!). -/
theorem goldbach_cubeRoot_no_triprimes (hb : 1 ≤ b) (hpow3 : E < (b + 1) ^ 3)
    (ha : a ∈ goldbachMirrorCarrier P_acc E b) :
    (E - a).primeFactors.card ≤ 2 := by
  obtain ⟨_, _, hy1, _⟩ := goldbachMirrorCarrier_props hb ha
  have hrough : ∀ q ∈ (E - a).primeFactors, b < q := goldbachCarrier_primeFactors_gt_b ha
  have hmin_pr : (E - a).minFac.Prime := Nat.minFac_prime (by linarith)
  have hmin_mem : (E - a).minFac ∈ (E - a).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hmin_pr, Nat.minFac_dvd (E - a), by linarith⟩
  have hmin_gt : b + 1 ≤ (E - a).minFac := Nat.succ_le_of_lt (hrough _ hmin_mem)
  have hcube : E < (E - a).minFac ^ 3 :=
    lt_of_lt_of_le hpow3 (Nat.pow_le_pow_left hmin_gt 3)
  exact goldbach_high_lpf_above_cbrt_le_two hb ha hcube

/-- **100% Exact Cube-Root Goldbach Conservation (`2M - C₁ - Q_pow = π_mirror`):**
at `E < (b + 1)^3`, ZERO triprimes survive in `goldbachMirrorCarrier`, so the Level-1 linear score
equals `π_mirror` identically (with ZERO `C₂` and ZERO triprime penalty)! -/
theorem goldbach_annulusLin_cubeRoot_exact_eq_pi (P_acc : ℕ → Prop) [DecidablePred P_acc]
    (hb : 1 ≤ b) (hpow3 : E < (b + 1) ^ 3) :
    2 * (goldbachM P_acc E b : ℤ) - (goldbachC1 P_acc E b : ℤ) - goldbachQPow P_acc E b =
      (((goldbachMirrorCarrier P_acc E b).filter fun a => (E - a).Prime).card : ℤ) := by
  have hb1 : 1 ≤ b + 1 := Nat.le_add_left 1 b
  have hpow4 : E < (b + 1) ^ 4 :=
    lt_of_lt_of_le hpow3 (Nat.pow_le_pow_right hb1 (by norm_num : 3 ≤ 4))
  rw [goldbach_annulusLin_fourthRoot_eq_pi_sub_two_mul_triprimes P_acc hb hpow4]
  have hempty : (goldbachMirrorCarrier P_acc E b).filter (fun a => (E - a).primeFactors.card = 3) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro a ha h3
    have hle2 := goldbach_cubeRoot_no_triprimes hb hpow3 ha
    linarith
  rw [hempty, Finset.card_empty]
  ring

-- ============================================================================
-- Section 2: Split-Band `#052` Disjoint-LPF Triprime Localization (`b < q ≤ ∛E`)
-- ============================================================================

/-- **Exact Split-Band Localization & Cofactor Bound for Goldbach Mirror Triprimes:**
every `a ∈ goldbachMirrorCarrier P_acc E b` (`1 ≤ b`) whose mirror arm has `ω(E - a) = 3`
has its unique `#052` LPF owner `q = (E - a).minFac` strictly inside the narrow band `b < q`
and `q^3 ≤ E`, with cofactor `u = (E - a) / q ≥ q^2`! -/
theorem goldbach_triprime_minFac_in_split_band (hb : 1 ≤ b)
    (ha : a ∈ goldbachMirrorCarrier P_acc E b)
    (h3 : (E - a).primeFactors.card = 3) :
    let q := (E - a).minFac
    let u := (E - a) / q
    q.Prime ∧ b < q ∧ q ^ 3 ≤ E ∧ q * u = E - a ∧ q ^ 2 ≤ u := by
  intro q u
  obtain ⟨_, _, hy1, _⟩ := goldbachMirrorCarrier_props hb ha
  have hrough : ∀ r ∈ (E - a).primeFactors, b < r := goldbachCarrier_primeFactors_gt_b ha
  have hqp : q.Prime := Nat.minFac_prime (by linarith)
  have hqmem : q ∈ (E - a).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hqp, Nat.minFac_dvd (E - a), by linarith⟩
  have hqgt : b < q := hrough q hqmem
  have hmul : q * u = E - a := Nat.mul_div_cancel' (Nat.minFac_dvd (E - a))
  have hq3_le_y : q ^ 3 ≤ E - a := by
    have hy_pos : 0 < E - a := lt_trans Nat.zero_lt_one hy1
    have hprod_le : ∏ r ∈ (E - a).primeFactors, r ≤ E - a :=
      Nat.le_of_dvd hy_pos (Nat.prod_primeFactors_dvd (E - a))
    have hmin_le : ∀ r ∈ (E - a).primeFactors, q ≤ r := fun r hr => by
      obtain ⟨hrp, hrd, _⟩ := Nat.mem_primeFactors.mp hr
      exact Nat.minFac_le_of_dvd hrp.two_le hrd
    have hpow_le : q ^ (E - a).primeFactors.card ≤ ∏ r ∈ (E - a).primeFactors, r := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod hmin_le
    rw [h3] at hpow_le
    exact le_trans hpow_le hprod_le
  have hq3_le_E : q ^ 3 ≤ E := le_trans hq3_le_y (Nat.sub_le E a)
  have hq2_le_u : q ^ 2 ≤ u := by
    have hq_pos : 0 < q := hqp.pos
    have hmul_le : q * q ^ 2 ≤ q * u := by
      calc q * q ^ 2 = q ^ 3 := by ring
        _ ≤ E - a := hq3_le_y
        _ = q * u := hmul.symm
    exact Nat.le_of_mul_le_mul_left hmul_le hq_pos
  exact ⟨hqp, hqgt, hq3_le_E, hmul, hq2_le_u⟩

/-- **Disjoint `#052` LPF Partition of ALL Goldbach Mirror Triprimes Over `(b, ∛E]`:**
raising `b` from `⌊E^(1/4)⌋` to `⌊E^(3/10)⌋` shrinks the owner band `(Icc (b+1) E).filter (q.Prime ∧ q^3 ≤ E)`
without double-counting a single triprime! -/
theorem goldbach_triprime_card_eq_sum_tdm_lpf_split_band (P_acc : ℕ → Prop) [DecidablePred P_acc]
    (hb : 1 ≤ b) :
    (((goldbachMirrorCarrier P_acc E b).filter fun a => (E - a).primeFactors.card = 3).card : ℤ) =
      ∑ q ∈ (Finset.Icc (b + 1) E).filter (fun q => q.Prime ∧ q ^ 3 ≤ E),
        ∑ a ∈ (goldbachMirrorCarrier P_acc E b).filter (fun a => (E - a).primeFactors.card = 3),
          chiLPF (E - a) q := by
  rw [Finset.sum_comm, Finset.card_eq_sum_ones]
  push_cast
  refine Finset.sum_congr rfl fun a ha => ?_
  obtain ⟨ha_mem, h3⟩ := mem_filter.mp ha
  obtain ⟨_, _, hy1, _⟩ := goldbachMirrorCarrier_props hb ha_mem
  obtain ⟨hqp, hqgt, hq3E, _, _⟩ := goldbach_triprime_minFac_in_split_band hb ha_mem h3
  have hq_le_E : (E - a).minFac ≤ E := le_trans (Nat.minFac_le (by linarith)) (Nat.sub_le E a)
  have hmem_band : (E - a).minFac ∈ (Finset.Icc (b + 1) E).filter (fun q => q.Prime ∧ q ^ 3 ≤ E) :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.succ_le_of_lt hqgt, hq_le_E⟩, hqp, hq3E⟩
  symm
  rw [Finset.sum_eq_single_of_mem (E - a).minFac hmem_band]
  · have h2le : 2 ≤ E - a := by linarith
    simp [chiLPF, h2le]
  · intro q _ hne
    unfold chiLPF
    exact ite_eq_right_iff.mpr fun h => absurd h.2.symm hne

-- ============================================================================
-- Section 3: Bilateral Goldbach `E = 2N²` Mirror Bridge & Cube-Root Extinction
-- ============================================================================

/-- Bilateral odd `b`-rough carrier around `N²`: offsets `r ∈ (0, 2N)` with `r % 2 = 1`,
`Nat.Coprime r N`, and both arms `N² - r` and `N² + r` strictly `b`-rough. -/
def bilateralGoldbach2N2Carrier (N b : ℕ) : Finset ℕ :=
  letI : DecidablePred (fun r : ℕ => ∀ q ∈ (N ^ 2 - r).primeFactors, b < q) :=
    fun _ => Finset.decidableDforallFinset
  letI : DecidablePred (fun r : ℕ => ∀ q ∈ (N ^ 2 + r).primeFactors, b < q) :=
    fun _ => Finset.decidableDforallFinset
  (Finset.Ioo 0 (2 * N)).filter fun r =>
    r % 2 = 1 ∧ Nat.Coprime r N ∧
      (∀ q ∈ (N ^ 2 - r).primeFactors, b < q) ∧
      (∀ q ∈ (N ^ 2 + r).primeFactors, b < q)

/-- Any simultaneous prime bilateral pair `(N² - r, N² + r)` (`r < N²`) is directly a
`GoldbachPrimePair (2 * N ^ 2)` witness! -/
theorem goldbach_bilateral_2N2_primePair {N r : ℕ} (hr : r < N ^ 2)
    (hlo : (N ^ 2 - r).Prime) (hhi : (N ^ 2 + r).Prime) :
    Nonempty (GoldbachPrimePair (2 * N ^ 2)) := by
  refine ⟨⟨N ^ 2 - r, N ^ 2 + r, hlo, hhi, le_trans (Nat.sub_le _ _) (Nat.le_add_right _ _), ?_⟩⟩
  exact (bilateral_cayley_lock1_pythagorean_and_mirror hr.le).1

/-- **Universal Bilateral Goldbach `2N²` Simultaneous Join Soundness & Prime-Pair Receiver (`∀ b`):**
on `bilateralGoldbach2N2Carrier N b`, the simultaneous Level-1 join
`∑_{r ∈ S} (armLinScoreNat (N² - r) + armLinScoreNat (N² + r) - 1)` is bounded above by the exact
simultaneous Goldbach `2N²` prime-pair count, and strict positivity extracts `GoldbachPrimePair (2 * N ^ 2)`! -/
theorem goldbach_bilateral_2N2_linJoin_le_piBoth {N : ℕ} (b : ℕ) :
    (∑ r ∈ bilateralGoldbach2N2Carrier N b,
        (armLinScoreNat (N ^ 2 - r) + armLinScoreNat (N ^ 2 + r) - 1)) ≤
      (((bilateralGoldbach2N2Carrier N b).filter fun r => (N ^ 2 - r).Prime ∧ (N ^ 2 + r).Prime).card : ℤ) := by
  have hpi : (((bilateralGoldbach2N2Carrier N b).filter fun r => (N ^ 2 - r).Prime ∧ (N ^ 2 + r).Prime).card : ℤ) =
      ∑ r ∈ bilateralGoldbach2N2Carrier N b, if (N ^ 2 - r).Prime ∧ (N ^ 2 + r).Prime then (1 : ℤ) else 0 := by
    rw [Finset.sum_boole]
  rw [hpi]
  refine Finset.sum_le_sum fun r _ => ?_
  exact (bilateral_level1_pointwise_soundness (N ^ 2 - r) (N ^ 2 + r)).2.2

/-- Strict positivity of the bilateral Level-1 simultaneous join extracts `GoldbachPrimePair (2 * N ^ 2)`. -/
theorem exists_goldbachPrimePair_2N2_of_bilateral_linJoin_pos {N : ℕ} (hN : 2 ≤ N) (b : ℕ)
    (hpos : 0 < ∑ r ∈ bilateralGoldbach2N2Carrier N b,
      (armLinScoreNat (N ^ 2 - r) + armLinScoreNat (N ^ 2 + r) - 1)) :
    Nonempty (GoldbachPrimePair (2 * N ^ 2)) := by
  have hle := goldbach_bilateral_2N2_linJoin_le_piBoth (N := N) b
  have hcard_pos : 0 < ((bilateralGoldbach2N2Carrier N b).filter fun r =>
      (N ^ 2 - r).Prime ∧ (N ^ 2 + r).Prime).card := by
    have : (0 : ℤ) < (((bilateralGoldbach2N2Carrier N b).filter fun r =>
        (N ^ 2 - r).Prime ∧ (N ^ 2 + r).Prime).card : ℤ) :=
      lt_of_lt_of_le hpos hle
    exact_mod_cast this
  obtain ⟨r, hr⟩ := Finset.card_pos.mp hcard_pos
  obtain ⟨hr_mem, hlo, hhi⟩ := mem_filter.mp hr
  have hr_lt_2N : r < 2 * N := (mem_Ioo.mp (mem_filter.mp hr_mem).1).2
  have hr_lt_N2 : r < N ^ 2 := by nlinarith
  exact goldbach_bilateral_2N2_primePair hr_lt_N2 hlo hhi

/-- **Bilateral Goldbach `2N²` Cube-Root Zero-Triprime Extinction (`N² + 2N < (b + 1)^3`):**
whenever the bilateral cutoff satisfies `N² + 2N < (b + 1)^3` (in particular `b = ⌊∛(2N²)⌋`),
BOTH arms `N² - r` and `N² + r` have ZERO triprimes (`|ω₋ = 3| = 0 ∧ |ω₊ = 3| = 0`), collapsing
the simultaneous join identically to `π₋ + π₊ - M`! -/
theorem goldbach_bilateral_2N2_cubeRoot_exact_zero_triprimes {N : ℕ} (hN : 2 ≤ N)
    (hpow3 : N ^ 2 + 2 * N < (b + 1) ^ 3) :
    ((bilateralGoldbach2N2Carrier N b).filter fun r => (N ^ 2 - r).primeFactors.card = 3).card = 0 ∧
    ((bilateralGoldbach2N2Carrier N b).filter fun r => (N ^ 2 + r).primeFactors.card = 3).card = 0 ∧
    (∑ r ∈ bilateralGoldbach2N2Carrier N b,
        (armLinScoreNat (N ^ 2 - r) + armLinScoreNat (N ^ 2 + r) - 1)) =
      (((bilateralGoldbach2N2Carrier N b).filter fun r => (N ^ 2 - r).Prime).card : ℤ) +
      (((bilateralGoldbach2N2Carrier N b).filter fun r => (N ^ 2 + r).Prime).card : ℤ) -
      ((bilateralGoldbach2N2Carrier N b).card : ℤ) := by
  have hb1 : 1 ≤ b + 1 := Nat.le_add_left 1 b
  have hno_tri_arm : ∀ {y : ℕ}, 2 ≤ y → y < (b + 1) ^ 3 → (∀ q ∈ y.primeFactors, b < q) →
      y.primeFactors.card ≤ 2 := by
    intro y hy2 hy3 hrough
    have hy_pos : 0 < y := by linarith
    have hprod_le : ∏ q ∈ y.primeFactors, q ≤ y :=
      Nat.le_of_dvd hy_pos (Nat.prod_primeFactors_dvd y)
    have hge : ∀ q ∈ y.primeFactors, b + 1 ≤ q := fun q hq => Nat.succ_le_of_lt (hrough q hq)
    have hpow_le : (b + 1) ^ y.primeFactors.card ≤ ∏ q ∈ y.primeFactors, q := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod hge
    by_contra hgt
    have h3 : 3 ≤ y.primeFactors.card := Nat.lt_of_not_ge hgt
    have h3le : (b + 1) ^ 3 ≤ (b + 1) ^ y.primeFactors.card := Nat.pow_le_pow_right hb1 h3
    linarith
  have hzero_lo : ((bilateralGoldbach2N2Carrier N b).filter fun r =>
      (N ^ 2 - r).primeFactors.card = 3).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro r hr h3
    obtain ⟨hIoo, _, _, hr_rough_lo, _⟩ := mem_filter.mp hr
    by_cases h1 : N ^ 2 - r ≤ 1
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with h0 | h1eq
      · rw [h0] at h3; norm_num at h3
      · rw [h1eq] at h3; norm_num at h3
    · have h2lo : 2 ≤ N ^ 2 - r := Nat.lt_of_not_ge h1
      have hlt3 : N ^ 2 - r < (b + 1) ^ 3 := lt_of_le_of_lt (Nat.sub_le _ _) (by linarith)
      have hle2 := hno_tri_arm h2lo hlt3 hr_rough_lo
      linarith
  have hzero_hi : ((bilateralGoldbach2N2Carrier N b).filter fun r =>
      (N ^ 2 + r).primeFactors.card = 3).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro r hr h3
    obtain ⟨hIoo, _, _, _, hr_rough_hi⟩ := mem_filter.mp hr
    have hr_lt_2N : r < 2 * N := (mem_Ioo.mp hIoo).2
    have h2hi : 2 ≤ N ^ 2 + r := by nlinarith
    have hlt3 : N ^ 2 + r < (b + 1) ^ 3 := by linarith
    have hle2 := hno_tri_arm h2hi hlt3 hr_rough_hi
    linarith
  refine ⟨hzero_lo, hzero_hi, ?_⟩
  have hsum_lo : ∑ r ∈ bilateralGoldbach2N2Carrier N b, armLinScoreNat (N ^ 2 - r) =
      (((bilateralGoldbach2N2Carrier N b).filter fun r => (N ^ 2 - r).Prime).card : ℤ) := by
    rw [← Finset.sum_boole]
    have hpt : ∀ r ∈ bilateralGoldbach2N2Carrier N b,
        armLinScoreNat (N ^ 2 - r) = if (N ^ 2 - r).Prime then (1 : ℤ) else 0 := by
      intro r hr
      obtain ⟨_, _, _, hr_rough_lo, _⟩ := mem_filter.mp hr
      by_cases h1 : N ^ 2 - r ≤ 1
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with h0 | h1eq
        · rw [h0]; unfold armLinScoreNat; norm_num
        · rw [h1eq]; unfold armLinScoreNat; norm_num
      · have h2lo : 2 ≤ N ^ 2 - r := Nat.lt_of_not_ge h1
        have hlt3 : N ^ 2 - r < (b + 1) ^ 3 := lt_of_le_of_lt (Nat.sub_le _ _) (by linarith)
        have hle2 := hno_tri_arm h2lo hlt3 hr_rough_lo
        have hex := armLinScoreNat_fourth_root_exact h2lo (le_trans hle2 (by norm_num : 2 ≤ 3))
        have hne3 : (N ^ 2 - r).primeFactors.card ≠ 3 := by linarith
        simpa [hne3] using hex
    exact Finset.sum_congr rfl hpt
  have hsum_hi : ∑ r ∈ bilateralGoldbach2N2Carrier N b, armLinScoreNat (N ^ 2 + r) =
      (((bilateralGoldbach2N2Carrier N b).filter fun r => (N ^ 2 + r).Prime).card : ℤ) := by
    rw [← Finset.sum_boole]
    have hpt : ∀ r ∈ bilateralGoldbach2N2Carrier N b,
        armLinScoreNat (N ^ 2 + r) = if (N ^ 2 + r).Prime then (1 : ℤ) else 0 := by
      intro r hr
      obtain ⟨hIoo, _, _, _, hr_rough_hi⟩ := mem_filter.mp hr
      have hr_lt_2N : r < 2 * N := (mem_Ioo.mp hIoo).2
      have h2hi : 2 ≤ N ^ 2 + r := by nlinarith
      have hlt3 : N ^ 2 + r < (b + 1) ^ 3 := by linarith
      have hle2 := hno_tri_arm h2hi hlt3 hr_rough_hi
      have hex := armLinScoreNat_fourth_root_exact h2hi (le_trans hle2 (by norm_num : 2 ≤ 3))
      have hne3 : (N ^ 2 + r).primeFactors.card ≠ 3 := by linarith
      simpa [hne3] using hex
    exact Finset.sum_congr rfl hpt
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsum_lo, hsum_hi]

-- ============================================================================
-- Section 4: Phase-Anchored Sub-Wheel & Exact 2-Ray Bonferroni Dominance
-- ============================================================================

/-- **Combined Anchored Sub-Wheel & Exact 2-Ray Bonferroni Dominance on Goldbach Mirrors:**
for ANY finite carrier `U : Finset ℕ`, even `E`, prime bank `qs : Fin k → ℕ`, and anchored sub-bank
`I_sub : Finset (Fin k)`, exact mirror survivors are bounded simultaneously by BOTH the anchored
sub-wheel count (`I_sub`) AND the Exact 2-Ray Bonferroni bound over all `k` primes! -/
theorem goldbach_anchored_and_twoRay_dominance {k : ℕ}
    (U : Finset ℕ) (E : ℕ) (qs : Fin k → ℕ) (I_sub : Finset (Fin k)) :
    ((U \ (Finset.univ.biUnion fun i => goldbachMirrorStrikeSet U E (qs i))).card : ℤ) ≤
      ((U \ (I_sub.biUnion fun i => goldbachMirrorStrikeSet U E (qs i))).card : ℤ) ∧
    ((U \ (Finset.univ.biUnion fun i => goldbachMirrorStrikeSet U E (qs i))).card : ℤ) ≤
      (U.card : ℤ) - (∑ i : Fin k, ((U ∩ goldbachMirrorStrikeSet U E (qs i)).card : ℤ)) +
        ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun pq : Fin k × Fin k => pq.1 < pq.2),
          ((U ∩ goldbachMirrorStrikeSet U E (qs p.1) ∩ goldbachMirrorStrikeSet U E (qs p.2)).card : ℤ) := by
  constructor
  · have hmono : U \ (Finset.univ.biUnion fun i => goldbachMirrorStrikeSet U E (qs i)) ⊆
        U \ (I_sub.biUnion fun i => goldbachMirrorStrikeSet U E (qs i)) := by
      intro x hx
      obtain ⟨hxU, hxnot⟩ := mem_sdiff.mp hx
      refine mem_sdiff.mpr ⟨hxU, fun hmem => hxnot ?_⟩
      obtain ⟨i, _, hxi⟩ := mem_biUnion.mp hmem
      exact mem_biUnion.mpr ⟨i, mem_univ i, hxi⟩
    exact_mod_cast Finset.card_le_card hmono
  · exact goldbach_twoRay_bonferroni_mirror_strike_ub U E qs

end
end ExactFlickerTheorem.Research.OptionCThreeBurners

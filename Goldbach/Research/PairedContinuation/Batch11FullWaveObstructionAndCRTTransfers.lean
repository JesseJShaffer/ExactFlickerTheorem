import FlickerWaveform.WaveSegmentDefinition
import FlickerWaveform.FactorialPrimorial_Anchor_Lighthouse
import Goldbach.Research.ForwardBitmapStepping
import Goldbach.Research.PairedContinuation.V39SiblingSingleHitSemiprimeBandsAndPerKillCap
import Mathlib.Data.Nat.Totient

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Batch11FullWaveObstructionAndCRTTransfers

open scoped BigOperators
open ExactFlickerTheorem.Topologies.CoordinateGridTopology (waveGridFinset)
open ExactFlickerTheorem.FlickerWaveform.FactorialPrimorial_Anchor_Lighthouse
  (factorialLighthouse lighthouse_dipole_prime_free_corridor)
open ExactFlickerTheorem.PrimePulseGenerator.FactorialPrimorialGeneratorSource
  (factorialExec_pos_and_dvd IsNextPrimeAboveCutoff)
open ExactFlickerTheorem.Goldbach.Research.FlickerFTDMTransmission (frameWinners)
open ExactFlickerTheorem.Goldbach.Research.ForwardBitmapStepping
  (mem_frameWinners gapReaches first_gap_reaching_ten)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.V39SiblingSingleHitSemiprimeBandsAndPerKillCap
  (cubic_carrier_zero_slack_chen_vs_ambient_semiprime_bridge)

attribute [local instance 10] Classical.propDecidable

/-!
# `G2.45a` — Batch 11 `T4` Full-Wave Alignment, Nested-Width Transfer, Odd Reflection & CRT Obstruction

Strictly pure discrete `ℕ / ℤ / ℚ` (`LAW-4` & `LAW-5` clean: zero `ℝ`/`ℂ`/`Analysis` imports,
zero prohibited tactics or kernel limit overrides):
1. **Whole-Wave Carrier & Exact Alignment Criterion:** `fullWaveTile W q = [q * W, (q + 1) * W)`,
   equality with canonical `waveGridFinset W q`, phase-sensitive open-gap containment
   `FullWaveFitsOpenGap W q P Q ↔ (P / W + 2) * W ≤ Q ↔ 2 * W - P % W ≤ Q - P`,
   necessary `W < Q - P`, and phase-free sufficiency `2 * W ≤ Q - P`.
2. **Batch 11 `T4` Odd-Reflection & Zero-Phase Alignment:** Reflecting `fullWaveTile W k` across
   even `E` gives `[E - (k + 1) * W + 1, E - k * W + 1)`; when `W ∣ E` (with `W` even), its odd
   elements coincide identically with the odd elements of `fullWaveTile W (E / W - (k + 1))`.
3. **Batch 11 `T4` Nested-Width Transfer & Divisibility-Chain Monotonicity:** Whenever `0 < W₁` and
   `W₁ ∣ W₂`, every `W₂`-tile partitions disjointly into `W₂ / W₁` aligned `W₁`-tiles, transferring
   zero-miss prime/witness coverage along `(6 | 24 | 120 | 720 | 5040)`, `(6 | 30 | 210 | 2310)`,
   and K-orial `7!/3! = 840`.
4. **Factorial-Lighthouse & Explicit CRT Full-Wave Obstruction (`Batch 11 T4` + `FullWaveGap`):**
   Existence and well-orderedness of a first primal-blocked wave from any starting quotient `q₀`,
   explicit CRT construction of arbitrarily far aligned blocked `W`-tiles for ANY fixed even `W ≥ 2`
   (proving symbolic all-scale survival requires a growing width `W(X)`), zero-phase Repeating-Middle
   both-aligned embedding at `E = 3 * k * W`, and concrete witnesses `113..127` / `E = 46, W = 6`.
-/

-- ============================================================================
-- Section 1: Whole-Wave Carrier & Phase-Sensitive Alignment Criterion
-- ============================================================================

/-- Half-open aligned physical wave tile `[q * W, (q + 1) * W)` (`= waveGridFinset W q`). -/
def fullWaveTile (W q : ℕ) : Finset ℕ :=
  Finset.Ico (q * W) ((q + 1) * W)

theorem fullWaveTile_eq_waveGridFinset (W q : ℕ) :
    fullWaveTile W q = waveGridFinset W q := rfl

theorem card_fullWaveTile (W q : ℕ) :
    (fullWaveTile W q).card = W := by
  simp [fullWaveTile, Nat.card_Ico, Nat.add_mul]

/-- Native prime bank on a full aligned wave tile `[q * W, (q + 1) * W)`. -/
def fullWavePrimes (W q : ℕ) : Finset ℕ :=
  (fullWaveTile W q).filter Nat.Prime

/-- Native paired MUR winners whose lower address lies in `[q * W, (q + 1) * W)`. -/
def fullWaveMURWinners (A E W q : ℕ) : Finset ℕ :=
  (fullWavePrimes W q).filter (fun a => a ∈ frameWinners A E)

/-- Complete physical wave contains zero primes. -/
def PrimalFullWaveBlocked (W q : ℕ) : Prop :=
  fullWavePrimes W q = ∅

/-- Fixed-target MUR wave contains zero paired PA-PA winners. -/
def MURFullWaveBlocked (A E W q : ℕ) : Prop :=
  fullWaveMURWinners A E W q = ∅

/-- Whole-wave placement inside an open gap `(P, Q)` excludes both endpoints. -/
def FullWaveFitsOpenGap (W q P Q : ℕ) : Prop :=
  fullWaveTile W q ⊆ Finset.Ioo P Q

/-- Least blocked wave quotient starting from `q₀`. -/
def IsFirstPrimalBlockedWaveFrom (W q₀ q : ℕ) : Prop :=
  IsLeast {j | q₀ ≤ j ∧ PrimalFullWaveBlocked W j} q

/-- Exact ceiling division `(a + b - 1) / b` (pure `ℕ` subtraction-safe arithmetic). -/
def ceilDivNat (a b : ℕ) : ℕ :=
  (a + b - 1) / b

theorem mem_fullWaveTile_iff_div {W q n : ℕ} (hW : 0 < W) :
    n ∈ fullWaveTile W q ↔ n / W = q := by
  simp only [fullWaveTile, Finset.mem_Ico]
  constructor
  · rintro ⟨hlo, hhi⟩
    have hl : q ≤ n / W := (Nat.le_div_iff_mul_le hW).mpr hlo
    have hh : n / W < q + 1 := (Nat.div_lt_iff_lt_mul hW).mpr hhi
    linarith
  · intro h
    refine ⟨(Nat.le_div_iff_mul_le hW).mp (by rw [h]),
      (Nat.div_lt_iff_lt_mul hW).mp (by rw [h]; exact Nat.lt_succ_self q)⟩

theorem fullWave_prime_nonprime_balance (W q : ℕ) :
    (fullWavePrimes W q).card +
      ((fullWaveTile W q).filter (fun n => ¬ n.Prime)).card = W := by
  have hpart := Finset.sum_filter_add_sum_filter_not (fullWaveTile W q) Nat.Prime (fun _ => (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one, card_fullWaveTile] at hpart
  exact hpart

theorem primalFullWaveBlocked_iff {W q : ℕ} :
    PrimalFullWaveBlocked W q ↔ ∀ n ∈ fullWaveTile W q, ¬ n.Prime := by
  rw [PrimalFullWaveBlocked, fullWavePrimes]
  constructor
  · intro h n hn hp
    have hm : n ∈ (fullWaveTile W q).filter Nat.Prime := Finset.mem_filter.mpr ⟨hn, hp⟩
    rw [h] at hm
    exact Finset.notMem_empty n hm
  · intro h
    refine Finset.eq_empty_iff_forall_notMem.mpr fun n hn => ?_
    obtain ⟨hnT, hp⟩ := Finset.mem_filter.mp hn
    exact h n hnT hp

theorem primal_blocked_implies_mur_blocked {A E W q : ℕ}
    (h : PrimalFullWaveBlocked W q) : MURFullWaveBlocked A E W q := by
  change (fullWavePrimes W q).filter (fun a => a ∈ frameWinners A E) = ∅
  rw [h]
  exact Finset.filter_empty _

theorem fullWaveFitsOpenGap_iff {W q P Q : ℕ} (hW : 0 < W) :
    FullWaveFitsOpenGap W q P Q ↔ P < q * W ∧ (q + 1) * W ≤ Q := by
  have hEnd : 1 ≤ (q + 1) * W := by nlinarith
  have hPred : (q + 1) * W - 1 + 1 = (q + 1) * W := Nat.sub_add_cancel hEnd
  constructor
  · intro h
    have hfirst : q * W ∈ fullWaveTile W q := Finset.mem_Ico.mpr ⟨le_rfl, by nlinarith⟩
    have hlast : (q + 1) * W - 1 ∈ fullWaveTile W q :=
      Finset.mem_Ico.mpr ⟨Nat.le_sub_of_add_le (by nlinarith), by linarith⟩
    exact ⟨(Finset.mem_Ioo.mp (h hfirst)).1, by
      have hh := (Finset.mem_Ioo.mp (h hlast)).2
      linarith⟩
  · rintro ⟨hlo, hhi⟩ n hn
    obtain ⟨hnlo, hnhi⟩ := Finset.mem_Ico.mp hn
    exact Finset.mem_Ioo.mpr ⟨hlo.trans_le hnlo, hnhi.trans_le hhi⟩

theorem exists_fullWaveFitsOpenGap_iff (W P Q : ℕ) (hW : 0 < W) :
    (∃ q, FullWaveFitsOpenGap W q P Q) ↔ (P / W + 2) * W ≤ Q := by
  constructor
  · rintro ⟨q, hq⟩
    obtain ⟨hlo, hhi⟩ := (fullWaveFitsOpenGap_iff hW).mp hq
    have hqlo : P / W < q := (Nat.div_lt_iff_lt_mul hW).mpr hlo
    exact (Nat.mul_le_mul_right W (by linarith : P / W + 2 ≤ q + 1)).trans hhi
  · intro h
    refine ⟨P / W + 1, (fullWaveFitsOpenGap_iff hW).mpr ⟨?_, ?_⟩⟩
    · exact (Nat.div_lt_iff_lt_mul hW).mp (Nat.lt_succ_self (P / W))
    · simpa only [Nat.add_assoc, Nat.reduceAdd] using h

theorem ceilDivNat_succ_eq_div_add_one (P W : ℕ) (hW : 0 < W) :
    ceilDivNat (P + 1) W = P / W + 1 := by
  unfold ceilDivNat
  have hsub : P + 1 + W - 1 = P + W := by
    rw [show P + 1 + W = P + W + 1 by ring, Nat.add_sub_cancel]
  have hd := Nat.div_add_mod P W
  have h1 : P + 1 + W - 1 = P % W + (P / W + 1) * W := by
    rw [hsub]; linarith
  have hlt : P % W < W := Nat.mod_lt P hW
  rw [h1, Nat.add_mul_div_right _ _ hW, Nat.div_eq_zero_iff.mpr (Or.inr hlt), zero_add]

theorem exists_fullWaveFitsOpenGap_iff_ceiling (W P Q : ℕ) (hW : 0 < W) :
    (∃ q, FullWaveFitsOpenGap W q P Q) ↔ (ceilDivNat (P + 1) W + 1) * W ≤ Q := by
  rw [ceilDivNat_succ_eq_div_add_one P W hW]
  simpa only [Nat.add_assoc, Nat.reduceAdd] using exists_fullWaveFitsOpenGap_iff W P Q hW

theorem exists_fullWaveFitsOpenGap_iff_remainder (W P Q : ℕ) (hW : 0 < W) (hPQ : P ≤ Q) :
    (∃ q, FullWaveFitsOpenGap W q P Q) ↔ 2 * W - P % W ≤ Q - P := by
  rw [exists_fullWaveFitsOpenGap_iff W P Q hW]
  have hmod : P % W < W := Nat.mod_lt P hW
  have hdiv : W * (P / W) + P % W = P := Nat.div_add_mod P W
  have hsub : 2 * W - P % W + P % W = 2 * W := Nat.sub_add_cancel (by linarith)
  have heq : (P / W + 2) * W = P + (2 * W - P % W) := by nlinarith
  rw [heq, Nat.le_sub_iff_add_le hPQ]
  exact ⟨fun h => by simpa only [Nat.add_comm] using h,
    fun h => by simpa only [Nat.add_comm] using h⟩

theorem fullWaveFitsOpenGap_requires_width_gt {W q P Q : ℕ}
    (hW : 0 < W) (h : FullWaveFitsOpenGap W q P Q) : W < Q - P := by
  obtain ⟨hlo, hhi⟩ := (fullWaveFitsOpenGap_iff hW).mp h
  have hPQ : P ≤ Q := by nlinarith
  have hg := (exists_fullWaveFitsOpenGap_iff_remainder W P Q hW hPQ).mp ⟨q, h⟩
  have hm : P % W < W := Nat.mod_lt P hW
  have hs : 2 * W - P % W + P % W = 2 * W := Nat.sub_add_cancel (by linarith)
  linarith

theorem fullWaveFitsOpenGap_of_double_width (W P Q : ℕ) (hW : 0 < W) (hPQ : P ≤ Q)
    (hwidth : 2 * W ≤ Q - P) : ∃ q, FullWaveFitsOpenGap W q P Q :=
  (exists_fullWaveFitsOpenGap_iff_remainder W P Q hW hPQ).mpr ((Nat.sub_le _ _).trans hwidth)

-- ============================================================================
-- Section 2: Odd-Reflection Alignment & Nested-Width Transfer (Batch 11 T4)
-- ============================================================================

/-- **Exact Reflection of a Full Wave Tile (`Batch 11 T4`):**
    Under `a ↦ E - a` (`(k + 1) * W ≤ E`), `fullWaveTile W k` maps bijectively onto
    `Finset.Ico (E - (k + 1) * W + 1) (E - k * W + 1)`. -/
theorem fullWaveTile_reflection_image {E W k : ℕ} (hhi : (k + 1) * W ≤ E) (hW : 0 < W) :
    (fullWaveTile W k).image (fun a => E - a) =
      Finset.Ico (E - (k + 1) * W + 1) (E - k * W + 1) := by
  ext b
  simp only [fullWaveTile, Finset.mem_image, Finset.mem_Ico]
  constructor
  · rintro ⟨a, ⟨hal, hau⟩, rfl⟩
    have hkW : k * W ≤ E := (Nat.mul_le_mul_right W (Nat.le_succ k)).trans hhi
    have haE : a ≤ E := (le_of_lt hau).trans hhi
    have h1 : E - (k + 1) * W + 1 ≤ E - a := by lia
    have h2 : E - a < E - k * W + 1 := by lia
    exact ⟨h1, h2⟩
  · rintro ⟨hbl, hbu⟩
    have hbE : b ≤ E := by lia
    refine ⟨E - b, ⟨?_, ?_⟩, Nat.sub_sub_self hbE⟩
    · lia
    · lia

/-- **Zero-Phase Odd-Reflection Rule (`Batch 11 T4`):**
    For even `W` and even `E` with `W ∣ E` and `(k + 1) * W ≤ E`, the odd elements of the
    reflected tile `(fullWaveTile W k).image (E - ·)` coincide identically with the odd elements of
    the zero-phase aligned tile `fullWaveTile W (E / W - (k + 1))`. -/
theorem odd_reflection_aligned_iff_dvd {E W k : ℕ} (hWpos : 0 < W) (hWeven : 2 ∣ W)
    (hEdvd : W ∣ E) (hbound : (k + 1) * W ≤ E) :
    ((fullWaveTile W k).image (fun a => E - a)).filter (fun b => b % 2 = 1) =
      (fullWaveTile W (E / W - (k + 1))).filter (fun b => b % 2 = 1) := by
  have hEeven : E % 2 = 0 := by
    rcases hWeven with ⟨u, hu⟩
    rcases hEdvd with ⟨v, hv⟩
    rw [hv, hu, show 2 * u * v = 2 * (u * v) by ring]
    exact Nat.mul_mod_right 2 (u * v)
  have hEW : E / W * W = E := Nat.div_mul_cancel hEdvd
  have hkEW : k + 1 ≤ E / W := by
    have hmul : (k + 1) * W ≤ E / W * W := by rw [hEW]; exact hbound
    exact Nat.le_of_mul_le_mul_right hmul hWpos
  have hlo_eq : E - (k + 1) * W = (E / W - (k + 1)) * W := by
    rw [Nat.sub_mul, hEW]
  have hhi_eq : E - k * W = (E / W - (k + 1) + 1) * W := by
    have h1 : E / W - (k + 1) + 1 = E / W - k := by lia
    rw [h1, Nat.sub_mul, hEW]
  rw [fullWaveTile_reflection_image hbound hWpos]
  ext b
  simp only [fullWaveTile, Finset.mem_filter, Finset.mem_Ico]
  rw [← hlo_eq, ← hhi_eq]
  constructor
  · rintro ⟨⟨hbl, hbu⟩, hbodd⟩
    refine ⟨⟨?_, ?_⟩, hbodd⟩
    · have hlt : E - (k + 1) * W < b := by lia
      exact hlt.le
    · have hmod_hi : (E - k * W) % 2 = 0 := by
        have hkW_even : (k * W) % 2 = 0 := by
          rcases hWeven with ⟨u, hu⟩
          rw [hu, show k * (2 * u) = 2 * (k * u) by ring]
          exact Nat.mul_mod_right 2 (k * u)
        have hkW_le : k * W ≤ E := by
          have : k * W ≤ (k + 1) * W := Nat.mul_le_mul_right W (Nat.le_succ k)
          exact this.trans hbound
        have hdm : (E - k * W) + k * W = E := Nat.sub_add_cancel hkW_le
        lia
      by_contra hnot
      have hbeq : b = E - k * W := by lia
      rw [hbeq] at hbodd
      lia
  · rintro ⟨⟨hbl, hbu⟩, hbodd⟩
    refine ⟨⟨?_, ?_⟩, hbodd⟩
    · have hmod_lo : (E - (k + 1) * W) % 2 = 0 := by
        rcases hWeven with ⟨u, hu⟩
        rw [hlo_eq, show W = 2 * u from hu,
          show (E / (2 * u) - (k + 1)) * (2 * u) = 2 * ((E / (2 * u) - (k + 1)) * u) by ring]
        exact Nat.mul_mod_right 2 _
      have hne : b ≠ E - (k + 1) * W := by
        intro heq; rw [heq] at hbodd; lia
      have hlt : E - (k + 1) * W < b := lt_of_le_of_ne hbl hne.symm
      exact Nat.succ_le_of_lt hlt
    · exact Nat.lt_succ_of_lt hbu

/-- **Nested-Width Partition & Transfer (`Batch 11 T4`):**
    If `0 < W₁` and `W₁ ∣ W₂` with `m := W₂ / W₁`, then every aligned `W₂`-tile partitions
    disjointly into `m` aligned `W₁`-tiles `[ (q * m + j) * W₁, ... )`.
    Hence uniform prime/witness presence at `W₁` transfers directly to `W₂` along every
    divisibility chain (`6 | 24 | 120 | 720 | 5040`, `6 | 30 | 210 | 2310`, `7!/3! = 840`). -/
theorem nested_width_tile_partition_and_transfer {W₁ W₂ q : ℕ}
    (hW₁ : 0 < W₁) (hW₂ : 0 < W₂) (hdvd : W₁ ∣ W₂) :
    let m := W₂ / W₁
    fullWaveTile W₂ q = (Finset.range m).biUnion (fun j => fullWaveTile W₁ (q * m + j)) ∧
    (∀ j₁ j₂ : ℕ, j₁ ≠ j₂ → Disjoint (fullWaveTile W₁ (q * m + j₁)) (fullWaveTile W₁ (q * m + j₂))) ∧
    ((∀ j ∈ Finset.range m, (fullWavePrimes W₁ (q * m + j)).Nonempty) →
      (fullWavePrimes W₂ q).Nonempty) ∧
    (∀ P : ℕ → Prop, [DecidablePred P] →
      (∀ j ∈ Finset.range m, ((fullWaveTile W₁ (q * m + j)).filter P).Nonempty) →
      ((fullWaveTile W₂ q).filter P).Nonempty) := by
  intro m
  have hmW : m * W₁ = W₂ := Nat.div_mul_cancel hdvd
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm_zero : m = 0 := Nat.eq_zero_of_not_pos hm0
    rw [hm_zero, zero_mul] at hmW
    exact hW₂.ne' hmW.symm
  have hpart : fullWaveTile W₂ q =
      (Finset.range m).biUnion (fun j => fullWaveTile W₁ (q * m + j)) := by
    ext n
    simp only [fullWaveTile, Finset.mem_Ico, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · rintro ⟨hlo, hhi⟩
      have hsub : q * m * W₁ ≤ n := by
        calc q * m * W₁ = q * (m * W₁) := by ring
          _ = q * W₂ := by rw [hmW]
          _ ≤ n := hlo
      have hsup : n < (q * m + m) * W₁ := by
        calc n < (q + 1) * W₂ := hhi
          _ = (q + 1) * (m * W₁) := by rw [hmW]
          _ = (q * m + m) * W₁ := by ring
      have hdiv_lo : q * m ≤ n / W₁ := (Nat.le_div_iff_mul_le hW₁).mpr hsub
      have hdiv_hi : n / W₁ < q * m + m := (Nat.div_lt_iff_lt_mul hW₁).mpr hsup
      refine ⟨n / W₁ - q * m, by lia, ?_, ?_⟩
      · have hqeq : q * m + (n / W₁ - q * m) = n / W₁ := by lia
        rw [hqeq]
        exact Nat.div_mul_le_self n W₁
      · have hqeq : q * m + (n / W₁ - q * m) + 1 = n / W₁ + 1 := by lia
        rw [hqeq]
        exact (Nat.div_lt_iff_lt_mul hW₁).mp (Nat.lt_succ_self (n / W₁))
    · rintro ⟨j, hj, hlo, hhi⟩
      have h1 : q * W₂ ≤ (q * m + j) * W₁ := by
        calc q * W₂ = q * (m * W₁) := by rw [hmW]
          _ = q * m * W₁ := by ring
          _ ≤ (q * m + j) * W₁ := Nat.mul_le_mul_right W₁ (Nat.le_add_right _ _)
      have h2 : (q * m + j + 1) * W₁ ≤ (q + 1) * W₂ := by
        calc (q * m + j + 1) * W₁ ≤ (q * m + m) * W₁ :=
              Nat.mul_le_mul_right W₁ (by lia)
          _ = (q + 1) * (m * W₁) := by ring
          _ = (q + 1) * W₂ := by rw [hmW]
      exact ⟨h1.trans hlo, hhi.trans_le h2⟩
  have hdisj : ∀ j₁ j₂ : ℕ, j₁ ≠ j₂ →
      Disjoint (fullWaveTile W₁ (q * m + j₁)) (fullWaveTile W₁ (q * m + j₂)) := by
    intro j₁ j₂ hne
    refine Finset.disjoint_left.mpr fun n hn1 hn2 => hne ?_
    have d1 := (mem_fullWaveTile_iff_div hW₁).mp hn1
    have d2 := (mem_fullWaveTile_iff_div hW₁).mp hn2
    lia
  refine ⟨hpart, hdisj, ?_, ?_⟩
  · intro hall
    obtain ⟨p, hp⟩ := hall 0 (Finset.mem_range.mpr hm_pos)
    obtain ⟨hpT, hpP⟩ := Finset.mem_filter.mp hp
    refine ⟨p, Finset.mem_filter.mpr ⟨?_, hpP⟩⟩
    rw [hpart]
    exact Finset.mem_biUnion.mpr ⟨0, Finset.mem_range.mpr hm_pos, hpT⟩
  · intro P _ hall
    obtain ⟨w, hw⟩ := hall 0 (Finset.mem_range.mpr hm_pos)
    obtain ⟨hwT, hwP⟩ := Finset.mem_filter.mp hw
    refine ⟨w, Finset.mem_filter.mpr ⟨?_, hwP⟩⟩
    rw [hpart]
    exact Finset.mem_biUnion.mpr ⟨0, Finset.mem_range.mpr hm_pos, hwT⟩

/-- **Batch 11 `T4` Divisibility-Chain Witnesses:** Both primorial/factorial chains
    `(6 | 24 | 120 | 720 | 5040)` and `(6 | 30 | 210 | 2310)`, plus K-orial `7!/3! = 840` (`6 | 24 | 120 | 840`),
    obey exact nested-width transfer (`W₁ ∣ W₂`). -/
theorem batch11_chains_and_korial_divisibility :
    (6 ∣ 24 ∧ 24 ∣ 120 ∧ 120 ∣ 720 ∧ 720 ∣ 5040) ∧
    (6 ∣ 30 ∧ 30 ∣ 210 ∧ 210 ∣ 2310) ∧
    (6 ∣ 24 ∧ 24 ∣ 120 ∧ 120 ∣ Nat.factorial 7 / Nat.factorial 3) ∧
    Nat.factorial 7 / Nat.factorial 3 = 840 := by
  norm_num [Nat.factorial]

/-- Fixed-width prefix obstruction monotonicity: if a cover failure already occurred by scan cap
    `Q₁`, it persists at every larger cap `Q₂ ≥ Q₁`. -/
theorem fixed_width_obstruction_mono_in_cap {W q₀ Q₁ Q₂ : ℕ} (hQ : Q₁ ≤ Q₂)
    (h : ∃ q, q₀ ≤ q ∧ q ≤ Q₁ ∧ PrimalFullWaveBlocked W q) :
    ∃ q, q₀ ≤ q ∧ q ≤ Q₂ ∧ PrimalFullWaveBlocked W q := by
  rcases h with ⟨q, h1, h2, hblk⟩
  exact ⟨q, h1, h2.trans hQ, hblk⟩

-- ============================================================================
-- Section 3: Factorial-Lighthouse & Explicit CRT Full-Wave Obstructions
-- ============================================================================

theorem primalFullWaveBlocked_of_prime_gap {W q P Q : ℕ}
    (hNext : IsNextPrimeAboveCutoff P Q) (hFit : FullWaveFitsOpenGap W q P Q) :
    PrimalFullWaveBlocked W q := by
  rw [primalFullWaveBlocked_iff]
  intro n hn
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ioo.mp (hFit hn)
  exact hNext.2.2 n hlo hhi

theorem exists_primalBlockedWave_after (W q₀ : ℕ) (hW : 0 < W) :
    ∃ q, q₀ ≤ q ∧ PrimalFullWaveBlocked W q := by
  let N := 2 * W + q₀ * W + 2
  let B := factorialLighthouse N
  have hN : 1 ≤ N := by dsimp only [N]; nlinarith
  have hFact := factorialExec_pos_and_dvd N
  have hNB : N ≤ B := Nat.le_of_dvd hFact.1 (hFact.2 N hN le_rfl)
  have hBase : q₀ * W ≤ B := by dsimp only [N] at hNB; nlinarith
  have hWidth : 2 * W ≤ (B + N + 1) - (B + 1) := by
    rw [show B + N + 1 = (B + 1) + N by ring, Nat.add_sub_cancel_left]
    dsimp only [N]; nlinarith
  obtain ⟨q, hFit⟩ := fullWaveFitsOpenGap_of_double_width W (B + 1) (B + N + 1) hW (by lia) hWidth
  have hStart := ((fullWaveFitsOpenGap_iff hW).mp hFit).1
  refine ⟨q, ?_, ?_⟩
  · by_contra h
    have hqle : q ≤ q₀ := (lt_of_not_ge h).le
    have hmul := Nat.mul_le_mul_right W hqle
    linarith
  · rw [primalFullWaveBlocked_iff]
    intro n hn
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioo.mp (hFit hn)
    have hBn : B ≤ n := by lia
    have hComp : ¬ (B + (n - B)).Prime :=
      (lighthouse_dipole_prime_free_corridor (N := N) (k := n - B) (by lia) (by lia)).1
    simpa only [Nat.add_sub_of_le hBn] using hComp

theorem exists_first_primalBlockedWaveFrom (W q₀ : ℕ) (hW : 0 < W) :
    ∃ q, IsFirstPrimalBlockedWaveFrom W q₀ q := by
  classical
  have h := exists_primalBlockedWave_after W q₀ hW
  exact ⟨Nat.find h, Nat.find_spec h, fun _ hj => Nat.find_min' h hj⟩

private theorem exists_distinct_primes_above (B : ℕ) :
    ∀ L : List ℕ, L.Nodup →
      ∃ q : ℕ → ℕ, (∀ r ∈ L, (q r).Prime ∧ B < q r) ∧ L.Pairwise (fun r₁ r₂ => q r₁ ≠ q r₂)
  | [], _ => ⟨fun _ => 2, by simp, List.Pairwise.nil⟩
  | r :: rs, hnd => by
      obtain ⟨hr_not, hrs_nd⟩ := List.nodup_cons.mp hnd
      obtain ⟨q', hq'P, hq'pw⟩ := exists_distinct_primes_above B rs hrs_nd
      let M := B + (rs.map q').sum
      obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (M + 1)
      have hp_gt_B : B < p := by
        have hBM : B ≤ M := Nat.le_add_right _ _
        lia
      have hp_gt_q' : ∀ x ∈ rs, q' x < p := fun x hx => by
        have hle : q' x ≤ (rs.map q').sum :=
          List.le_sum_of_mem (List.mem_map.mpr ⟨x, hx, rfl⟩)
        have hleM : q' x ≤ M := hle.trans (Nat.le_add_left _ B)
        lia
      refine ⟨fun x => if x = r then p else q' x, fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hxrs
        · simp only [↓reduceIte]; exact ⟨hp_prime, hp_gt_B⟩
        · have hne : x ≠ r := fun h => hr_not (h ▸ hxrs)
          simp only [hne, ↓reduceIte]; exact hq'P x hxrs
      · refine List.pairwise_cons.mpr ⟨fun x hx => ?_, ?_⟩
        · have hne : x ≠ r := fun h => hr_not (h ▸ hx)
          simp only [↓reduceIte, hne]
          exact (hp_gt_q' x hx).ne'
        · refine hq'pw.imp_of_mem fun {x y} hx hy hxy => ?_
          have hxr : x ≠ r := fun h => hr_not (h ▸ hx)
          have hyr : y ≠ r := fun h => hr_not (h ▸ hy)
          simp only [hxr, hyr, ↓reduceIte]
          exact hxy

private theorem solve_linear_mod_prime {W q r : ℕ} (hcop : W.Coprime q) (hq : 0 < q) :
    ∃ a_r : ℕ, q ∣ a_r * W + r := by
  let invW : ℤ := Nat.gcdA W q
  let target : ℤ := (-(r : ℤ) * invW) % (q : ℤ)
  have hqZ : (0 : ℤ) < q := by exact_mod_cast hq
  have ht_nn : 0 ≤ target := Int.emod_nonneg _ hqZ.ne'
  have ht_lt : target < q := Int.emod_lt_of_pos _ hqZ
  have hcast : (target.toNat : ℤ) = target := Int.toNat_of_nonneg ht_nn
  refine ⟨target.toNat, ?_⟩
  have hInv : (W : ℤ) * invW ≡ 1 [ZMOD (q : ℤ)] := by
    simpa [invW, hcop.gcd_eq_one] using Int.gcd_a_modEq W q
  have hTarget : target ≡ -(r : ℤ) * invW [ZMOD (q : ℤ)] := Int.mod_modEq _ _
  have hMod : (target.toNat : ℤ) * W + r ≡ 0 [ZMOD (q : ℤ)] := by
    have haZ : (target.toNat : ℤ) ≡ -(r : ℤ) * invW [ZMOD (q : ℤ)] := by
      rw [hcast]; exact hTarget
    have hm1 : (target.toNat : ℤ) * W ≡ (-(r : ℤ) * invW) * W [ZMOD (q : ℤ)] := haZ.mul_right W
    have hm2 : (-(r : ℤ) * invW) * W ≡ -(r : ℤ) [ZMOD (q : ℤ)] := by
      calc (-(r : ℤ) * invW) * W = -(r : ℤ) * ((W : ℤ) * invW) := by ring
        _ ≡ -(r : ℤ) * 1 [ZMOD (q : ℤ)] := hInv.mul_left _
        _ = -(r : ℤ) := mul_one _
    simpa using (hm1.trans hm2).add_right (r : ℤ)
  rw [← Int.natCast_dvd_natCast]
  push_cast
  exact Int.modEq_zero_iff_dvd.mp hMod

private theorem crtOfList_exists (a s : ℕ → ℕ) :
    ∀ L : List ℕ, L.Pairwise (fun i j => Nat.Coprime (s i) (s j)) →
      ∃ k : ℕ, ∀ i ∈ L, k ≡ a i [MOD s i]
  | [], _ => ⟨0, fun _ h => False.elim (List.not_mem_nil h)⟩
  | i :: L, hpw => by
      obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hpw
      obtain ⟨k', hk'⟩ := crtOfList_exists a s L htail
      let P := (L.map s).prod
      have hcop : Nat.Coprime (s i) P := by
        dsimp only [P]
        exact Nat.coprime_list_prod_right_iff.mpr fun m hm => by
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hm
          exact hhead j hj
      obtain ⟨k, hk1, hk2⟩ := Nat.chineseRemainder hcop (a i) k'
      refine ⟨k, fun j hj => ?_⟩
      rcases List.mem_cons.mp hj with rfl | hjL
      · exact hk1
      · have hmod_j : k ≡ k' [MOD s j] := by
          have hdvd : s j ∣ P := List.dvd_prod (List.mem_map.mpr ⟨j, hjL, rfl⟩)
          exact Nat.ModEq.of_dvd hdvd hk2
        exact hmod_j.trans (hk' j hjL)

/-- **Explicit CRT Full-Wave Obstruction (`Batch 11 T4`):**
    For EVERY fixed even width `W ≥ 2` and EVERY cutoff `k₀`, there exists `k ≥ k₀` and a family
    of distinct primes `q r > W` (for the `Nat.totient W` rough offsets `r < W`, `Coprime r W`)
    such that `q r ∣ k * W + r` on every rough slot and every non-rough slot shares a factor `≥ 2`
    with `W`, forcing `PrimalFullWaveBlocked W k` AND distinct LPF ownership partition.
    Hence symbolic all-scale survival MUST grow `W(X)` with scale! -/
theorem crt_aligned_fullWave_obstruction_arbitrarily_far {W : ℕ} (hW : 2 ≤ W) (k₀ : ℕ) :
    let R_W := (Finset.range W).filter (fun r => Nat.Coprime r W)
    R_W.card = Nat.totient W ∧
    ∃ k : ℕ, k₀ ≤ k ∧ 2 ≤ k ∧ PrimalFullWaveBlocked W k ∧
      ∃ q : ℕ → ℕ,
        (∀ r ∈ R_W, (q r).Prime ∧ W < q r ∧ q r ∣ k * W + r ∧ q r < k * W + r) ∧
        (∀ r₁ ∈ R_W, ∀ r₂ ∈ R_W, r₁ ≠ r₂ → q r₁ ≠ q r₂) := by
  intro R_W
  have htot : R_W.card = Nat.totient W := by
    rw [Nat.totient_eq_card_coprime]
    congr 1; ext r; dsimp only [R_W]; simp only [Finset.mem_filter, Finset.mem_range, Nat.coprime_comm]
  refine ⟨htot, ?_⟩
  obtain ⟨q, hq_spec, hq_pw⟩ := exists_distinct_primes_above W R_W.toList R_W.nodup_toList
  have hq_mem : ∀ r ∈ R_W, (q r).Prime ∧ W < q r := fun r hr =>
    hq_spec r (Finset.mem_toList.mpr hr)
  have hq_inj : ∀ r₁ ∈ R_W, ∀ r₂ ∈ R_W, r₁ ≠ r₂ → q r₁ ≠ q r₂ := by
    have : Std.Symm (fun r₁ r₂ => q r₁ ≠ q r₂) := ⟨fun _ _ h => h.symm⟩
    intro r₁ hr₁ r₂ hr₂ hne
    exact hq_pw.forall (Finset.mem_toList.mpr hr₁) (Finset.mem_toList.mpr hr₂) hne
  have hcop_W : ∀ r ∈ R_W, W.Coprime (q r) := fun r hr => by
    obtain ⟨hqP, hWlt⟩ := hq_mem r hr
    have hndvd : ¬ q r ∣ W := fun hd => (not_lt_of_ge (Nat.le_of_dvd (by lia) hd)) hWlt
    exact (hqP.coprime_iff_not_dvd.mpr hndvd).symm
  let a_fn : ℕ → ℕ := fun r =>
    if h : r ∈ R_W then Classical.choose (solve_linear_mod_prime (r := r) (hcop_W r h) (hq_mem r h).1.pos) else 0
  have ha_dvd : ∀ r ∈ R_W, q r ∣ a_fn r * W + r := fun r hr => by
    dsimp only [a_fn]
    rw [dite_eq_left hr]
    exact Classical.choose_spec (solve_linear_mod_prime (r := r) (hcop_W r hr) (hq_mem r hr).1.pos)
  have hq_pw_cop : R_W.toList.Pairwise (fun r₁ r₂ => Nat.Coprime (q r₁) (q r₂)) := by
    refine hq_pw.imp_of_mem fun {r₁ r₂} hr₁ hr₂ hne => ?_
    exact (Nat.coprime_primes (hq_mem r₁ (Finset.mem_toList.mp hr₁)).1
      (hq_mem r₂ (Finset.mem_toList.mp hr₂)).1).mpr hne
  obtain ⟨k_rem, hk_rem⟩ := crtOfList_exists a_fn q R_W.toList hq_pw_cop
  let P_q := ∏ r ∈ R_W, q r
  have hP_pos : 0 < P_q := Finset.prod_pos fun r hr => (hq_mem r hr).1.pos
  let k := k_rem + (k₀ + 2) * P_q
  have hk_ge : k₀ ≤ k := by
    have h1 : k₀ + 2 ≤ (k₀ + 2) * P_q := Nat.le_mul_of_pos_right _ hP_pos
    lia
  have hk_ge2 : 2 ≤ k := by
    have h1 : 2 ≤ (k₀ + 2) * P_q := Nat.le_mul_of_pos_right _ hP_pos |>.trans' (by lia)
    lia
  have hrough_dvd : ∀ r ∈ R_W, q r ∣ k * W + r ∧ q r < k * W + r := fun r hr => by
    have hqrP : q r ∣ P_q := Finset.dvd_prod_of_mem q hr
    have hk_mod : k ≡ a_fn r [MOD q r] := by
      have hm1 : k ≡ k_rem [MOD q r] := by
        rcases hqrP with ⟨m, hm⟩
        change (k_rem + (k₀ + 2) * P_q) % q r = k_rem % q r
        rw [hm, show (k₀ + 2) * (q r * m) = q r * ((k₀ + 2) * m) by ring, Nat.add_mul_mod_self_left]
      exact hm1.trans (hk_rem r (Finset.mem_toList.mpr hr))
    have hmul_mod : k * W + r ≡ a_fn r * W + r [MOD q r] := (hk_mod.mul_right W).add_right r
    have hdvd_k : q r ∣ k * W + r :=
      (Nat.modEq_zero_iff_dvd.mp ((Nat.modEq_zero_iff_dvd.mpr (ha_dvd r hr)).symm.trans hmul_mod.symm).symm)
    have hlt_k : q r < k * W + r := by
      have hleP : q r ≤ P_q := Nat.le_of_dvd hP_pos hqrP
      have hPk : P_q ≤ k := by
        have : P_q ≤ (k₀ + 2) * P_q := Nat.le_mul_of_pos_left P_q (by lia)
        lia
      nlinarith
    exact ⟨hdvd_k, hlt_k⟩
  refine ⟨k, hk_ge, hk_ge2, ?_, q, ?_, hq_inj⟩
  · rw [primalFullWaveBlocked_iff]
    intro n hn hnP
    obtain ⟨hnlo, hnhi⟩ := Finset.mem_Ico.mp hn
    let r := n - k * W
    have hr_lt : r < W := by lia
    have hn_eq : k * W + r = n := by lia
    by_cases hcop : Nat.Coprime r W
    · have hrR : r ∈ R_W := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr_lt, hcop⟩
      obtain ⟨hdvd, hlt⟩ := hrough_dvd r hrR
      rw [hn_eq] at hdvd hlt
      rcases hnP.eq_one_or_self_of_dvd _ hdvd with h1 | heq
      · exact (hq_mem r hrR).1.ne_one h1
      · lia
    · let d := Nat.gcd r W
      have hd2 : 2 ≤ d := by
        have hd0 : 0 < d := Nat.gcd_pos_of_pos_right r (by lia)
        have hne1 : d ≠ 1 := hcop
        lia
      have hd_W : d ∣ W := Nat.gcd_dvd_right r W
      have hd_r : d ∣ r := Nat.gcd_dvd_left r W
      have hd_n : d ∣ n := by
        rw [← hn_eq]
        exact dvd_add (dvd_mul_of_dvd_right hd_W k) hd_r
      have hd_lt_n : d < n := by
        have hdW : d ≤ W := Nat.le_of_dvd (by lia) hd_W
        nlinarith
      rcases hnP.eq_one_or_self_of_dvd d hd_n with h1 | heq
      · lia
      · lia
  · intro r hr
    obtain ⟨hqP, hWlt⟩ := hq_mem r hr
    obtain ⟨hdvd, hlt⟩ := hrough_dvd r hr
    exact ⟨hqP, hWlt, hdvd, hlt⟩

/-- **Zero-Phase Repeating-Middle Both-Aligned Embedding (`Batch 11 T4`):**
    If `fullWaveTile W k` is primal blocked (`k ≥ 2`) and we set `H = 4 * k * W` with
    `E = 3 * k * W` (or any midpoint target `E = m * W` placing both `[k*W, (k+1)*W)` and its
    reflected zero-phase tile `[(E/W - (k+1))*W, (E/W - k)*W)` inside `[H/4, 3*H/4]`),
    then `E` is even, `W ∣ E`, `MURFullWaveBlocked A E W k` holds identically, and BOTH tiles
    stay strictly inside `[H/4, 3*H/4]`! -/
theorem crt_both_aligned_middle_obstruction {A W k : ℕ} (hW : 2 ≤ W) (hWeven : 2 ∣ W)
    (hk : 2 ≤ k) (hblk : PrimalFullWaveBlocked W k) :
    let E := 3 * k * W
    let H := 4 * k * W
    2 ∣ E ∧ W ∣ E ∧ MURFullWaveBlocked A E W k ∧
    fullWaveTile W k ⊆ Finset.Icc (H / 4) (3 * H / 4) ∧
    fullWaveTile W (E / W - (k + 1)) ⊆ Finset.Icc (H / 4) (3 * H / 4) := by
  intro E H
  have hWpos : 0 < W := by lia
  have hE2 : 2 ∣ E := dvd_mul_of_dvd_right hWeven (3 * k)
  have hEW : W ∣ E := ⟨3 * k, by simp only [E]; ring⟩
  have hMUR : MURFullWaveBlocked A E W k := primal_blocked_implies_mur_blocked hblk
  have hH4 : H / 4 = k * W := by
    dsimp only [H]
    rw [show 4 * k * W = 4 * (k * W) by ring, Nat.mul_div_right _ (by norm_num)]
  have h3H4 : 3 * H / 4 = 3 * k * W := by
    dsimp only [H]
    rw [show 3 * (4 * k * W) = 4 * (3 * k * W) by ring, Nat.mul_div_right _ (by norm_num)]
  have hEW_eq : E / W = 3 * k := by
    dsimp only [E]
    rw [Nat.mul_div_cancel _ hWpos]
  refine ⟨hE2, hEW, hMUR, ?_, ?_⟩
  · intro n hn
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hn
    rw [Finset.mem_Icc, hH4, h3H4]
    refine ⟨h1, ?_⟩
    have hle : (k + 1) * W ≤ 3 * k * W := by nlinarith
    exact (le_of_lt h2).trans hle
  · intro n hn
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hn
    rw [hEW_eq] at h1 h2
    rw [Finset.mem_Icc, hH4, h3H4]
    have hlo : k * W ≤ (3 * k - (k + 1)) * W := Nat.mul_le_mul_right W (by lia)
    have hhi : (3 * k - (k + 1) + 1) * W ≤ 3 * k * W := Nat.mul_le_mul_right W (by lia)
    exact ⟨hlo.trans h1, (le_of_lt h2).trans hhi⟩

-- ============================================================================
-- Section 4: Concrete Gap Witnesses (`113..127` & `E = 46, W = 6`)
-- ============================================================================

/-- Native first width-10 gap `113..127` fails aligned full-wave fit (`130 > 127`). -/
theorem native_first_length_gap_not_full_wave :
    IsLeast {p | gapReaches 10 p} 113 ∧
    IsNextPrimeAboveCutoff 113 127 ∧
    ¬ ∃ q, FullWaveFitsOpenGap 10 q 113 127 := by
  refine ⟨first_gap_reaching_ten, ⟨by norm_num, by norm_num, fun n h1 h2 hp => ?_⟩, ?_⟩
  · interval_cases n <;> norm_num at hp
  · rw [exists_fullWaveFitsOpenGap_iff 10 113 127 (by norm_num)]
    norm_num

/-- Paired full-wave blockage does not imply primal blockage (`E = 46, W = 6, q = 1` has `7, 11`). -/
theorem mur_full_wave_blockage_need_not_be_primal :
    MURFullWaveBlocked 1 46 6 1 ∧ ¬ PrimalFullWaveBlocked 6 1 := by
  constructor
  · refine Finset.eq_empty_iff_forall_notMem.mpr fun n hn => ?_
    obtain ⟨hnPr, hnW⟩ := Finset.mem_filter.mp hn
    obtain ⟨hnTile, hnp⟩ := Finset.mem_filter.mp hnPr
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hnTile
    have hrefP := ((mem_frameWinners (by norm_num : 0 < (1 : ℕ))).mp hnW).2.2
    norm_num at hlo hhi
    interval_cases n <;> norm_num at hnp <;> norm_num at hrefP
  · intro hblk
    have h7 : 7 ∈ fullWavePrimes 6 1 :=
      Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
    rw [hblk] at h7
    exact Finset.notMem_empty 7 h7

#print axioms fullWaveFitsOpenGap_iff
#print axioms odd_reflection_aligned_iff_dvd
#print axioms nested_width_tile_partition_and_transfer
#print axioms exists_first_primalBlockedWaveFrom
#print axioms crt_aligned_fullWave_obstruction_arbitrarily_far
#print axioms crt_both_aligned_middle_obstruction
#print axioms native_first_length_gap_not_full_wave
#print axioms mur_full_wave_blockage_need_not_be_primal

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Batch11FullWaveObstructionAndCRTTransfers


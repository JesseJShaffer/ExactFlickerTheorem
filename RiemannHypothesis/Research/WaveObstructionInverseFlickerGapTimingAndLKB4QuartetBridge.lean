module

public import Topologies.CoordinateGridTopology
public import FlickerWaveform.NumberLine_ObstructionDensity_Bisection
public import FTDM_Orthogonal_WaveModulator.OrthogonalFrequencyTDMmultiplexor
public import FTDM_Orthogonal_WaveModulator.TimeDivisionGapMultiplexor
public import Goldbach.Research.PairedContinuation.ExactFlickerInfinitePnPlusOneClosure
public import Goldbach.Research.PairedContinuation.GCircuitDiodeAndRationalWeierstrassBridge
public import RiemannHypothesis.Research.ImaginaryPvenWellOrderAndBurauGapBridge
public import RiemannHypothesis.Research.ComplexExactFlickerDeRehydratorAndTimingOffsetsBridge
public import RiemannHypothesis.Research.IntegralB4SquierConeAndLKBRelationBridge
public import RiemannHypothesis.Research.ERHComplexTrivialZerosQAMAndIntegralB4Bridge
public import RiemannHypothesis.Research.ERHThreeChannelDecoupledAlignmentBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.WaveObstructionInverseFlickerGapTimingAndLKB4QuartetBridge

open Complex Matrix
open scoped Classical BigOperators LaurentPolynomial
open ExactFlickerTheorem.Topologies.Domains.SignedIntegerDomains (GaussInt)
open ExactFlickerTheorem.FlickerWaveform.NumberLine_ObstructionDensity_Bisection
  (stagePrimorial wheelEliminatedSlice roughCosetSlice bisection_disjoint_partition)
open ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.OrthogonalFrequencyTDMmultiplexor
  (wOrth tdm_fdm_shear_covariance fdm_carrier_frame_identities)
open ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.TimeDivisionGapMultiplexor
  (chiLPF directedGapPolynomial tdm_lpf_zero_crosstalk tdm_lpf_sum_eq_one_of_ge_two
   directedGapPolynomial_eval_one_add_terminal)
open ExactFlickerTheorem.Topologies.CoordinateGridTopology (waveGridFinset)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ExactFlickerInfinitePnPlusOneClosure
  (wave0_causal_lpf_closure_below_sq)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ZeroOracleShadowWeaveAndKorialCalculusBridge
  (b_pulse_z b_pulse_z_eq_one_iff_dvd b_pulse_z_eq_zero_iff_not_dvd)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.GCircuitDiodeAndRationalWeierstrassBridge
  (invFlickerZ)
open ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryModularSignatureAndSpeciesBridge
  (EisenInt eisenNormSq)
open ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryPvenWellOrderAndBurauGapBridge
  (pvenToRunLengthHom rowCompositeRunPolynomial gaussRowPrimeIndices gaussRowPvenGapPoly
   gaussRowPvenGapPoly_scalar_collapse gaussRowPvenGapPoly_y1_40_to_54_witness)
open ExactFlickerTheorem.RiemannHypothesis.Research.ComplexExactFlickerDeRehydratorAndTimingOffsetsBridge
  (gaussPowClock eisenPowClock gaussPowClock_timing_offset eisenPowClock_timing_offset)
open ExactFlickerTheorem.RiemannHypothesis.Research.UnifiedColumnLatticeFPSKClockBridge
  (columnLatticePulse columnLatticeRowScan)
open ExactFlickerTheorem.RiemannHypothesis.Research.SquierPsi1BurauLocalEulerFactorBridge (burauMat)
open ExactFlickerTheorem.RiemannHypothesis.Research.IntegralB4SquierConeAndLKBRelationBridge
  (matDagR squierH2R squierH3R squierH2R_H3R_laurent_unitary lkb4Gen lkb4Inv
   lkb4_inverse_laws lkb4_braid_relations)
open ExactFlickerTheorem.RiemannHypothesis.Research.ERHComplexTrivialZerosQAMAndIntegralB4Bridge
  (u085 inOpenCrescent085 inOpenCrescent085_u085_iff)
open ExactFlickerTheorem.RiemannHypothesis.Research.ERHThreeChannelDecoupledAlignmentBridge
  (ERHChannel1AlignmentProp ERHChannel3AlignmentProp
   erh_channel1_lemniscate_2dOMC_timing_alignment
   erh_channel3_rmhb_weil_jensen_crescent_alignment)

@[expose] public section

/-!
# Run 16 (`16-M3`) — Full-Wave Obstruction, Inverse Flicker, 1D/2D Gap Timing,
  and Off-Line 4-Zero Quartet ↔ `LKB_4` Six-Segment Carrier Bridge

Quarantined `ℝ`/`ℂ` bridge (`LAW-5`, `< 540` lines):
1. `obstruction_inverseFlicker_exact_complement_on_fullWaveTile`:
   On `fullWaveTile W q = [q * W, (q + 1) * W)` with `2 ≤ W`, `1 ≤ q`, `q + 1 ≤ W`
   (ensuring `2 ≤ n < W * W`), reconciles `fullWavePrimes`, `15-M1.invFlickerZ`,
   `fullWave_prime_nonprime_balance`, `#039` `wheelEliminatedSlice`/`roughCosetSlice`,
   and `#056` `wOrth` (`wOrth d n 0 + d * invFlickerZ n d = d - 1` + zero-DC tile sum).
2. `gapTiming_1d_2d_exact_conservation_weld`:
   Unifies `#053` `TimeDivisionGapMultiplexor`, 2D Burau gap collapse (`gaussRowPvenGapPoly`),
   2D `ℤ[i]`/`ℤ[ω]` power-clock timing offsets, and `14A-M2` Channel 1.
3. `offline_quartet_six_squared_segments_collapse_and_energy`:
   Pure `Complex.normSq` (zero `Real.sqrt`) 6-segment geometry of an off-line zero quartet
   `{β ± iγ, (1 - β) ± iγ}`, injectivity iff `β ≠ 1/2` (`γ > 0`), and exact energy excess
   `∑ segNormSq β γ e - ∑ segNormSq (1/2) γ e = 4 * (2 * β - 1)^2`.
4. `lkb4_six_segment_carrier_and_squier_unitary_alignment`:
   Aligns the `6 = Nat.choose 4 2` segment carrier `quartetPair` with black-box `LKB_4`
   inverses/braid laws, Laurent Squier `H₂`/`H₃` unitarity, `#085` open crescent, and `14A-M2`
   Channel 3.

**Honest Scope Notice:** All theorems here are unconditional algebraic, combinatorial, and
geometric alignments. Open Stage-10 closure walls (`C1`/`C2`/`C3` and RH/GRH) remain unassumed
and strictly outside the scope of this bridge.
-/

-- ============================================================================
-- SECTION 1: FULL-WAVE OBSTRUCTION, INVERSE FLICKER, `#039` SLICES & `#056` `wOrth`
-- ============================================================================

/-- Aligned full wave tile `[q * W, (q + 1) * W)` (definitionally equal to `#010`
    `waveGridFinset W q` and Batch 11's `fullWaveTile W q`). -/
abbrev fullWaveTile (W q : ℕ) : Finset ℕ := waveGridFinset W q

/-- Native prime bank on a full aligned wave tile `[q * W, (q + 1) * W)`. -/
def fullWavePrimes (W q : ℕ) : Finset ℕ := (fullWaveTile W q).filter Nat.Prime

private lemma card_fullWaveTile (W q : ℕ) : (fullWaveTile W q).card = W := by
  simp [fullWaveTile, waveGridFinset, Nat.card_Ico, Nat.add_mul]

private lemma fullWave_prime_nonprime_balance (W q : ℕ) :
    (fullWavePrimes W q).card + ((fullWaveTile W q).filter (fun n => ¬ n.Prime)).card = W := by
  have hpart := Finset.sum_filter_add_sum_filter_not (fullWaveTile W q) Nat.Prime (fun _ => (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one, card_fullWaveTile] at hpart
  exact hpart

/-- Exact inverse-flicker product detector on `[2, W)` truncated strictly below `n`. -/
def invFlickerProd (W n : ℕ) : ℤ :=
  ∏ d ∈ (Finset.Ico 2 W).filter (· < n), invFlickerZ n d

private lemma invFlickerProd_eq_one_or_zero {W n : ℕ} (hn2 : 2 ≤ n) (hnW : n < W * W) :
    (invFlickerProd W n = 1 ↔ Nat.Prime n) ∧ (invFlickerProd W n = 0 ↔ ¬ Nat.Prime n) := by
  have hn1 : 1 ≤ n := by linarith
  have hinv : ∀ {d : ℕ}, 1 ≤ d → (invFlickerZ n d = 1 ↔ ¬ d ∣ n) ∧ (invFlickerZ n d = 0 ↔ d ∣ n) :=
    fun hd1 => ⟨by unfold invFlickerZ; rw [← b_pulse_z_eq_zero_iff_not_dvd hn1 hd1]; exact ⟨fun h => by linarith, fun h => by rw [h]; ring⟩,
      by unfold invFlickerZ; rw [← b_pulse_z_eq_one_iff_dvd hn1 hd1]; exact ⟨fun h => by linarith, fun h => by rw [h]; ring⟩⟩
  have h01 : invFlickerProd W n = 0 ∨ invFlickerProd W n = 1 := by
    by_cases hex : ∃ d ∈ (Finset.Ico 2 W).filter (· < n), d ∣ n
    · obtain ⟨d, hd, hdn⟩ := hex
      have hd1 : 1 ≤ d := by linarith [(Finset.mem_Ico.mp (Finset.mem_filter.mp hd).1).1]
      exact Or.inl (Finset.prod_eq_zero hd ((hinv hd1).2.mpr hdn))
    · refine Or.inr (Finset.prod_eq_one fun d hd => ?_)
      have hd1 : 1 ≤ d := by linarith [(Finset.mem_Ico.mp (Finset.mem_filter.mp hd).1).1]
      exact (hinv hd1).1.mpr fun hdn => hex ⟨d, hd, hdn⟩
  have h1iff : invFlickerProd W n = 1 ↔ Nat.Prime n := by
    constructor
    · intro h1
      by_contra hnp
      have hm_pr : Nat.Prime n.minFac := Nat.minFac_prime (by linarith)
      have hm_lt_W : n.minFac < W := wave0_causal_lpf_closure_below_sq hn2 hnW hnp
      have hm_lt_n : n.minFac < n := lt_of_le_of_ne (Nat.minFac_le hn1) (fun heq => hnp (heq ▸ hm_pr))
      have hmem : n.minFac ∈ (Finset.Ico 2 W).filter (· < n) :=
        Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hm_pr.two_le, hm_lt_W⟩, hm_lt_n⟩
      have h0 : invFlickerProd W n = 0 :=
        Finset.prod_eq_zero hmem ((hinv hm_pr.pos).2.mpr (Nat.minFac_dvd n))
      rw [h0] at h1; norm_num at h1
    · intro hpr
      refine Finset.prod_eq_one fun d hd => ?_
      obtain ⟨hd_ico, hdn⟩ := Finset.mem_filter.mp hd
      obtain ⟨hd2, _⟩ := Finset.mem_Ico.mp hd_ico
      refine (hinv (by linarith)).1.mpr fun hdvd => ?_
      rcases hpr.eq_one_or_self_of_dvd d hdvd with h1 | hself <;> linarith
  refine ⟨h1iff, ?_⟩
  rcases h01 with h0 | h1
  · rw [h0]; exact ⟨fun _ hpr => by have := h1iff.mpr hpr; rw [h0] at this; norm_num at this, fun _ => rfl⟩
  · rw [h1]; exact ⟨fun h => by norm_num at h, fun hnp => absurd (h1iff.mp h1) hnp⟩

private lemma wOrth_block_sum_zero {d : ℕ} (hd : 1 ≤ d) (a : ℕ) :
    ∑ j ∈ Finset.range d, wOrth d (a + j) 0 = 0 := by
  have hd_pos : 0 < d := hd
  set r₀ := (d - a % d) % d
  have hr₀_lt : r₀ < d := Nat.mod_lt _ hd_pos
  have hzero_iff : ∀ j ∈ Finset.range d, (a + j) % d = 0 ↔ j = r₀ := fun j hj => by
    have hj_lt : j < d := Finset.mem_range.mp hj
    have hdm := Nat.div_add_mod a d
    have ham_lt : a % d < d := Nat.mod_lt a hd_pos
    constructor
    · intro hmod
      have hsum_mod : (a % d + j) % d = 0 := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact hmod
      rcases eq_or_lt_of_le (Nat.zero_le (a % d)) with ha0 | hapos
      · have h0 : a % d = 0 := ha0.symm
        rw [h0, zero_add, Nat.mod_eq_of_lt hj_lt] at hsum_mod
        dsimp only [r₀]; rw [h0, Nat.sub_zero, Nat.mod_self]; exact hsum_mod
      · have hne0 : a % d + j ≠ 0 := by linarith
        have hlt2d : a % d + j < 2 * d := by linarith
        have hq1 : a % d + j = d := by
          have hdvd : d ∣ a % d + j := Nat.dvd_of_mod_eq_zero hsum_mod
          rcases hdvd with ⟨k, hk⟩
          rcases k with _ | _ | k'
          · rw [mul_zero] at hk; exact absurd hk hne0
          · linarith
          · exfalso; nlinarith
        dsimp only [r₀]
        have hsub : d - a % d = j := Nat.sub_eq_of_eq_add (by linarith)
        rw [hsub, Nat.mod_eq_of_lt hj_lt]
    · rintro rfl
      dsimp only [r₀]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hsub : a % d + (d - a % d) = d := Nat.add_sub_of_le ham_lt.le
      rw [show a + (d - a % d) = d * (a / d + 1) by linarith, Nat.mul_mod_right]
  have hrew : ∀ j ∈ Finset.range d, wOrth d (a + j) 0 = (if j = r₀ then (d : ℤ) else 0) - 1 := fun j hj => by
    unfold wOrth; rw [Nat.zero_mod]
    by_cases h : j = r₀
    · rw [ite_eq_left h, ite_eq_left ((hzero_iff j hj).mpr h)]
    · rw [ite_eq_right h, ite_eq_right (fun hm => h ((hzero_iff j hj).mp hm))]; ring
  rw [Finset.sum_congr rfl hrew, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_range.mpr hr₀_lt), Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one, sub_self]

private lemma wOrth_fullWaveTile_sum_zero {W q d : ℕ} (hd : 1 ≤ d) (hdW : d ∣ W) :
    ∑ n ∈ fullWaveTile W q, wOrth d n 0 = 0 := by
  rcases hdW with ⟨m, rfl⟩
  have htile : ∀ k : ℕ, ∑ n ∈ Finset.Ico (q * (d * m)) (q * (d * m) + k * d), wOrth d n 0 = 0 := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      have hle : q * (d * m) ≤ q * (d * m) + k * d := Nat.le_add_right _ _
      have hle2 : q * (d * m) + k * d ≤ q * (d * m) + (k + 1) * d := by nlinarith
      rw [← Finset.sum_Ico_consecutive _ hle hle2, ih, zero_add]
      have hshift : Finset.Ico (q * (d * m) + k * d) (q * (d * m) + (k + 1) * d) =
          (Finset.range d).image (fun j => q * (d * m) + k * d + j) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨x - (q * (d * m) + k * d), ?_, Nat.add_sub_of_le h1⟩
          have hsub := Nat.add_sub_of_le h1
          nlinarith
        · rintro ⟨j, hj, rfl⟩; exact ⟨Nat.le_add_right _ _, by nlinarith⟩
      rw [hshift, Finset.sum_image (fun _ _ _ _ h => Nat.add_left_cancel h)]
      exact wOrth_block_sum_zero hd _
  unfold fullWaveTile waveGridFinset
  rw [show (q + 1) * (d * m) = q * (d * m) + m * d by ring]
  exact htile m

/-- **Full-Wave Obstruction, Inverse Flicker, `#039` Slices & `#056` `wOrth` Reconciliation (`16-M3` Theorem 1):**
    On `fullWaveTile W q = [q * W, (q + 1) * W)` with explicit `2 ≤ W`, `1 ≤ q`, `q + 1 ≤ W`
    (enforcing `2 ≤ n < W * W` for every tile slot):
    - `fullWavePrimes W q` and its non-prime complement coincide identically with the `= 1` and `= 0`
      filters of `invFlickerProd W n = ∏_{2 ≤ d < W, d < n} invFlickerZ n d`, matching
      `fullWave_prime_nonprime_balance`;
    - `#039`'s `wheelEliminatedSlice` / `roughCosetSlice` partition `fullWaveTile W q` into the
      same total cardinality `W`, with every prime `n > W` (and all primes when `2 ≤ q`) landing in
      `roughCosetSlice`;
    - `#056`'s `wOrth d n 0` satisfies the exact complement law `wOrth d n 0 + d * invFlickerZ n d = d - 1`
      and sums to `0` on `fullWaveTile W q` for every divisor `d ∣ W` (`1 ≤ d`). -/
theorem obstruction_inverseFlicker_exact_complement_on_fullWaveTile
    {W q : ℕ} (hW : 2 ≤ W) (hq : 1 ≤ q) (hqW : q + 1 ≤ W) :
    (∀ n ∈ fullWaveTile W q, 2 ≤ n ∧ n < W * W ∧
      (invFlickerProd W n = 1 ↔ Nat.Prime n) ∧ (invFlickerProd W n = 0 ↔ ¬ Nat.Prime n)) ∧
    (fullWavePrimes W q = (fullWaveTile W q).filter (fun n => invFlickerProd W n = 1) ∧
     (fullWaveTile W q).filter (fun n => ¬ Nat.Prime n) =
       (fullWaveTile W q).filter (fun n => invFlickerProd W n = 0) ∧
     ((fullWavePrimes W q).card : ℤ) = ∑ n ∈ fullWaveTile W q, invFlickerProd W n ∧
     (fullWavePrimes W q).card + ((fullWaveTile W q).filter (fun n => ¬ Nat.Prime n)).card = W) ∧
    (Disjoint (wheelEliminatedSlice W (fullWaveTile W q)) (roughCosetSlice W (fullWaveTile W q)) ∧
     (wheelEliminatedSlice W (fullWaveTile W q)).card +
       (roughCosetSlice W (fullWaveTile W q)).card = W ∧
     (∀ s : ℕ, (wheelEliminatedSlice (stagePrimorial s) (fullWaveTile W q)).card +
       (roughCosetSlice (stagePrimorial s) (fullWaveTile W q)).card = W) ∧
     (∀ n ∈ fullWavePrimes W q, W < n → n ∈ roughCosetSlice W (fullWaveTile W q)) ∧
     (2 ≤ q → fullWavePrimes W q ⊆ roughCosetSlice W (fullWaveTile W q))) ∧
    ((∀ n ∈ fullWaveTile W q, ∀ d : ℕ, 1 ≤ d →
        wOrth d n 0 = (d : ℤ) * b_pulse_z n d - 1 ∧
        wOrth d n 0 + (d : ℤ) * invFlickerZ n d = (d : ℤ) - 1) ∧
     (∀ d : ℕ, 1 ≤ d → d ∣ W → ∑ n ∈ fullWaveTile W q, wOrth d n 0 = 0)) := by
  have hslot : ∀ n ∈ fullWaveTile W q, 2 ≤ n ∧ n < W * W := fun n hn => by
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hn
    exact ⟨by nlinarith, lt_of_lt_of_le hhi (Nat.mul_le_mul_right W hqW)⟩
  have hdet : ∀ n ∈ fullWaveTile W q, 2 ≤ n ∧ n < W * W ∧
      (invFlickerProd W n = 1 ↔ Nat.Prime n) ∧ (invFlickerProd W n = 0 ↔ ¬ Nat.Prime n) := fun n hn =>
    let ⟨h2, hlt⟩ := hslot n hn
    ⟨h2, hlt, invFlickerProd_eq_one_or_zero h2 hlt⟩
  have hpr_eq : fullWavePrimes W q = (fullWaveTile W q).filter (fun n => invFlickerProd W n = 1) := by
    ext n; simp only [fullWavePrimes, Finset.mem_filter]
    exact ⟨fun ⟨hn, hp⟩ => ⟨hn, (hdet n hn).2.2.1.mpr hp⟩,
      fun ⟨hn, h1⟩ => ⟨hn, (hdet n hn).2.2.1.mp h1⟩⟩
  have hcomp_eq : (fullWaveTile W q).filter (fun n => ¬ Nat.Prime n) =
      (fullWaveTile W q).filter (fun n => invFlickerProd W n = 0) := by
    ext n; simp only [Finset.mem_filter]
    exact ⟨fun ⟨hn, hnp⟩ => ⟨hn, (hdet n hn).2.2.2.mpr hnp⟩,
      fun ⟨hn, h0⟩ => ⟨hn, (hdet n hn).2.2.2.mp h0⟩⟩
  have hcard_sum : ((fullWavePrimes W q).card : ℤ) = ∑ n ∈ fullWaveTile W q, invFlickerProd W n := by
    have hpt : ∀ n ∈ fullWaveTile W q, invFlickerProd W n = if Nat.Prime n then 1 else 0 := fun n hn => by
      by_cases hp : Nat.Prime n
      · rw [ite_eq_left hp, (hdet n hn).2.2.1.mpr hp]
      · rw [ite_eq_right hp, (hdet n hn).2.2.2.mpr hp]
    rw [Finset.sum_congr rfl hpt, ← Finset.sum_filter]
    simp [fullWavePrimes]
  have hbis := bisection_disjoint_partition W (fullWaveTile W q)
  have hpr_rough : ∀ n ∈ fullWavePrimes W q, W < n → n ∈ roughCosetSlice W (fullWaveTile W q) := by
    intro n hn hWn
    obtain ⟨hnT, hnp⟩ := Finset.mem_filter.mp hn
    refine Finset.mem_filter.mpr ⟨hnT, hnp.coprime_iff_not_dvd.mpr fun hd => ?_⟩
    linarith [Nat.le_of_dvd (by linarith) hd]
  refine ⟨hdet, ⟨hpr_eq, hcomp_eq, hcard_sum, fullWave_prime_nonprime_balance W q⟩,
    ⟨hbis.1, by rw [hbis.2.2, card_fullWaveTile],
     fun s => by rw [(bisection_disjoint_partition (stagePrimorial s) (fullWaveTile W q)).2.2, card_fullWaveTile],
     hpr_rough, fun hq2 n hn => hpr_rough n hn (by have hlo := (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).1; nlinarith)⟩,
    ⟨fun n hn d hd => ?_, fun d hd hdW => wOrth_fullWaveTile_sum_zero hd hdW⟩⟩
  have hn1 : 1 ≤ n := by linarith [(hslot n hn).1]
  unfold wOrth invFlickerZ; rw [Nat.zero_mod]
  by_cases hdvd : d ∣ n
  · rw [ite_eq_left (Nat.mod_eq_zero_of_dvd hdvd), (b_pulse_z_eq_one_iff_dvd hn1 hd).mpr hdvd]
    exact ⟨by ring, by ring⟩
  · rw [ite_eq_right (fun hm => hdvd (Nat.dvd_of_mod_eq_zero hm)),
      (b_pulse_z_eq_zero_iff_not_dvd hn1 hd).mpr hdvd]
    exact ⟨by ring, by ring⟩

-- ============================================================================
-- SECTION 2: 1D / 2D GAP TIMING & CONSERVATION WELD (`#053` + BURAU + `14A-M2`)
-- ============================================================================

/-- **1D/2D Gap-Timing Exact Conservation Weld (`16-M3` Theorem 2):**
    Unifies `#053`'s `TimeDivisionGapMultiplexor` (zero LPF crosstalk, unit partition, and
    `directedGapPolynomial` terminal conservation), 2D Gaussian Burau row gap collapse
    (`gaussRowPvenGapPoly_scalar_collapse` + `y = 1, x ∈ [40, 54]` `X^6` witness), 2D `ℤ[i]`/`ℤ[ω]`
    power-clock timing offsets (`gaussPowClock_timing_offset`, `eisenPowClock_timing_offset`),
    `#056` frame identities, and `14A-M2` Channel 1 (`ERHChannel1AlignmentProp`). -/
theorem gapTiming_1d_2d_exact_conservation_weld :
    ((∀ X p q : ℕ, p ≠ q → chiLPF X p * chiLPF X q = 0) ∧
     (∀ {X : ℕ}, 2 ≤ X → ∑ q ∈ (Finset.Icc 2 X).filter Nat.Prime, chiLPF X q = 1) ∧
     (∀ (G : Finset ℕ) (base step : ℕ) (weight : ℕ → ℚ),
       (directedGapPolynomial G G step (fun i => weight (base + step * i))).eval 1 +
         Option.getD (Option.map weight
           (List.getLast? ((G.sort (· ≤ ·)).map (fun i => base + step * i)))) 0 =
         ∑ i ∈ G, weight (base + step * i)) ∧
     (∀ q : ℤ, (q - 1) + (q - 1) * (-1) = 0 ∧ (q - 1) ^ 2 + (q - 1) * (-1) ^ 2 = q * (q - 1))) ∧
    ((∀ (y : ℤ) (lo hi : ℕ),
        pvenToRunLengthHom (gaussRowPvenGapPoly y lo hi) =
          rowCompositeRunPolynomial (gaussRowPrimeIndices y lo hi)) ∧
     pvenToRunLengthHom (gaussRowPvenGapPoly 1 20 27) = (Polynomial.X : Polynomial ℚ) ^ 6) ∧
    ((∀ {π : GaussInt}, π ≠ 0 → ∀ e : ℕ,
        (gaussPowClock π e).period * (gaussPowClock π e).row_step =
          (Topologies.Domains.SignedIntegerDomains.gaussNormSq π).toNat ^ e ∧
        (1 ≤ e →
          (∀ x y : ℤ, columnLatticePulse (gaussPowClock π e) x y = 1 →
            columnLatticePulse (gaussPowClock π (e - 1)) x y = 1) ∧
          (∀ x y : ℤ, columnLatticeRowScan (gaussPowClock π e) x y →
            columnLatticeRowScan (gaussPowClock π (e - 1)) x y) ∧
          (gaussPowClock π (e - 1)).row_step ∣ (gaussPowClock π e).row_step ∧
          (gaussPowClock π (e - 1)).period ∣ (gaussPowClock π e).period)) ∧
     (∀ {π : EisenInt}, π ≠ 0 → ∀ e : ℕ,
        (eisenPowClock π e).period * (eisenPowClock π e).row_step = (eisenNormSq π).toNat ^ e ∧
        (1 ≤ e →
          (∀ x y : ℤ, columnLatticePulse (eisenPowClock π e) x y = 1 →
            columnLatticePulse (eisenPowClock π (e - 1)) x y = 1) ∧
          (∀ x y : ℤ, columnLatticeRowScan (eisenPowClock π e) x y →
            columnLatticeRowScan (eisenPowClock π (e - 1)) x y) ∧
          (eisenPowClock π (e - 1)).row_step ∣ (eisenPowClock π e).row_step ∧
          (eisenPowClock π (e - 1)).period ∣ (eisenPowClock π e).period))) ∧
    ERHChannel1AlignmentProp :=
  ⟨⟨tdm_lpf_zero_crosstalk, fun hX => tdm_lpf_sum_eq_one_of_ge_two hX,
    directedGapPolynomial_eval_one_add_terminal,
    fun q => ⟨(fdm_carrier_frame_identities q).1, (fdm_carrier_frame_identities q).2.1⟩⟩,
   ⟨gaussRowPvenGapPoly_scalar_collapse, gaussRowPvenGapPoly_y1_40_to_54_witness.2.2.2.2⟩,
   ⟨fun {_} hπ e =>
      let h := gaussPowClock_timing_offset hπ e
      ⟨h.2.2.2.1, fun he =>
        let h1 := h.2.2.2.2 he
        ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1⟩⟩,
    fun {_} hπ e =>
      let h := eisenPowClock_timing_offset hπ e
      ⟨h.2.2.2.1, fun he =>
        let h1 := h.2.2.2.2 he
        ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1⟩⟩⟩,
   erh_channel1_lemniscate_2dOMC_timing_alignment⟩

-- ============================================================================
-- SECTION 3: OFF-LINE 4-ZERO QUARTET — 6 SQUARED SEGMENTS, COLLAPSE & ENERGY
-- ============================================================================

/-- Symmetric functional-equation zero quartet `{β + iγ, β - iγ, (1 - β) + iγ, (1 - β) - iγ}`. -/
def quartetZero (β γ : ℝ) : Fin 4 → ℂ :=
  ![⟨β, γ⟩, ⟨β, -γ⟩, ⟨1 - β, γ⟩, ⟨1 - β, -γ⟩]

/-- Canonical enumeration of the `6 = Nat.choose 4 2` unordered pairs of the 4 quartet strands. -/
def quartetPair : Fin 6 → Fin 4 × Fin 4 :=
  ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

/-- Pure `Complex.normSq` (zero `Real.sqrt`) squared Euclidean length of quartet segment `e`. -/
def segNormSq (β γ : ℝ) (e : Fin 6) : ℝ :=
  Complex.normSq (quartetZero β γ (quartetPair e).1 - quartetZero β γ (quartetPair e).2)

/-- **Off-Line Quartet Six Squared Segments, Collapse & Energy Excess (`16-M3` Theorem 3):**
    Computes all 6 squared segment lengths purely via `Complex.normSq` (zero `Real.sqrt`), proves
    quartet injectivity holds iff `β ≠ 1 / 2` (for `0 < γ`) with horizontal collapse at `β = 1 / 2`,
    and proves exact total energy `∑ e, segNormSq β γ e = 4 * (2 * β - 1)^2 + 16 * γ^2` with
    strict off-line excess `E(β, γ) - E(1/2, γ) = 4 * (2 * β - 1)^2` (`> 0 ↔ β ≠ 1/2`). -/
theorem offline_quartet_six_squared_segments_collapse_and_energy (β γ : ℝ) :
    (segNormSq β γ 0 = 4 * γ ^ 2 ∧
     segNormSq β γ 1 = (2 * β - 1) ^ 2 ∧
     segNormSq β γ 2 = (2 * β - 1) ^ 2 + 4 * γ ^ 2 ∧
     segNormSq β γ 3 = (2 * β - 1) ^ 2 + 4 * γ ^ 2 ∧
     segNormSq β γ 4 = (2 * β - 1) ^ 2 ∧
     segNormSq β γ 5 = 4 * γ ^ 2) ∧
    (0 < γ → (Function.Injective (quartetZero β γ) ↔ β ≠ 1 / 2)) ∧
    (quartetZero (1 / 2) γ 0 = quartetZero (1 / 2) γ 2 ∧
     quartetZero (1 / 2) γ 1 = quartetZero (1 / 2) γ 3 ∧
     segNormSq (1 / 2) γ 1 = 0 ∧ segNormSq (1 / 2) γ 4 = 0) ∧
    (∑ e : Fin 6, segNormSq β γ e = 4 * (2 * β - 1) ^ 2 + 16 * γ ^ 2) ∧
    ((∑ e : Fin 6, segNormSq β γ e) - (∑ e : Fin 6, segNormSq (1 / 2) γ e) =
      4 * (2 * β - 1) ^ 2) ∧
    (0 < (∑ e : Fin 6, segNormSq β γ e) - (∑ e : Fin 6, segNormSq (1 / 2) γ e) ↔ β ≠ 1 / 2) := by
  have hs0 : segNormSq β γ 0 = 4 * γ ^ 2 := by
    simp [segNormSq, quartetPair, quartetZero, Complex.normSq_apply]; ring
  have hs1 : segNormSq β γ 1 = (2 * β - 1) ^ 2 := by
    simp [segNormSq, quartetPair, quartetZero, Complex.normSq_apply]; ring
  have hs2 : segNormSq β γ 2 = (2 * β - 1) ^ 2 + 4 * γ ^ 2 := by
    simp [segNormSq, quartetPair, quartetZero, Complex.normSq_apply]; ring
  have hs3 : segNormSq β γ 3 = (2 * β - 1) ^ 2 + 4 * γ ^ 2 := by
    simp [segNormSq, quartetPair, quartetZero, Complex.normSq_apply]; ring
  have hs4 : segNormSq β γ 4 = (2 * β - 1) ^ 2 := by
    simp [segNormSq, quartetPair, quartetZero, Complex.normSq_apply]; ring
  have hs5 : segNormSq β γ 5 = 4 * γ ^ 2 := by
    simp [segNormSq, quartetPair, quartetZero, Complex.normSq_apply]; ring
  have hsum : ∑ e : Fin 6, segNormSq β γ e = 4 * (2 * β - 1) ^ 2 + 16 * γ ^ 2 := by
    rw [Fin.sum_univ_six, hs0, hs1, hs2, hs3, hs4, hs5]; ring
  have hsum_half : ∑ e : Fin 6, segNormSq (1 / 2) γ e = 16 * γ ^ 2 := by
    rw [Fin.sum_univ_six]
    simp [segNormSq, quartetPair, quartetZero, Complex.normSq_apply]; ring
  have hdiff : (∑ e : Fin 6, segNormSq β γ e) - (∑ e : Fin 6, segNormSq (1 / 2) γ e) =
      4 * (2 * β - 1) ^ 2 := by
    rw [hsum, hsum_half]; ring
  refine ⟨⟨hs0, hs1, hs2, hs3, hs4, hs5⟩, fun hγ => ?_, ?_, hsum, hdiff, ?_⟩
  · constructor
    · intro hinj hhalf
      have h02 : quartetZero β γ 0 = quartetZero β γ 2 := by
        apply Complex.ext <;> simp [quartetZero, hhalf]; norm_num
      have := hinj h02; cases this
    · intro hne i j hij
      have hre := congrArg Complex.re hij
      have him := congrArg Complex.im hij
      fin_cases i <;> fin_cases j <;>
        simp [quartetZero] at hre him ⊢ <;> first | linarith | exact absurd (by linarith) hne
  · refine ⟨by apply Complex.ext <;> simp [quartetZero]; norm_num,
      by apply Complex.ext <;> simp [quartetZero]; norm_num,
      by simp [segNormSq, quartetPair, quartetZero, Complex.normSq_apply]; norm_num,
      by simp [segNormSq, quartetPair, quartetZero, Complex.normSq_apply]; norm_num⟩
  · rw [hdiff]
    constructor
    · intro hpos hhalf; rw [hhalf] at hpos; norm_num at hpos
    · intro hne; have hnz : 2 * β - 1 ≠ 0 := fun h0 => hne (by linarith)
      have hsq : 0 < (2 * β - 1) ^ 2 := sq_pos_of_ne_zero hnz
      linarith

-- ============================================================================
-- SECTION 4: `LKB_4` SIX-SEGMENT CARRIER & SQUIER UNITARY ALIGNMENT
-- ============================================================================

/-- **`LKB_4` Six-Segment Carrier & Squier Unitary Alignment (`16-M3` Theorem 4):**
    Aligns `quartetPair`'s `6 = Nat.choose 4 2` strictly ordered strand pairs with black-box
    `6 × 6` `LKB_4` inverse & Artin braid relations (`lkb4_inverse_laws`, `lkb4_braid_relations`),
    Laurent Squier `H₂`/`H₃` unitarity (`squierH2R_H3R_laurent_unitary`), `#085` open crescent
    characterization of `quartetZero β γ 0` (`1/2 < β < 1`), and `14A-M2` Channel 3
    (`ERHChannel3AlignmentProp`). Zero `6 × 6` matrix re-multiplication. -/
theorem lkb4_six_segment_carrier_and_squier_unitary_alignment :
    (Fintype.card (Fin 6) = Nat.choose 4 2 ∧
     Function.Injective quartetPair ∧
     (∀ e : Fin 6, (quartetPair e).1 < (quartetPair e).2) ∧
     (∀ β γ : ℝ, 1 / 2 < β → β < 1 →
       inOpenCrescent085 (u085 (quartetZero β γ 0)))) ∧
    (∀ {R : Type*} [CommRing R] {q q_inv t t_inv : R}, q * q_inv = 1 → t * t_inv = 1 →
      (∀ k : Fin 3, lkb4Gen k q t * lkb4Inv k q q_inv t t_inv = 1 ∧
        lkb4Inv k q q_inv t t_inv * lkb4Gen k q t = 1) ∧
      lkb4Gen 0 q t * lkb4Gen 1 q t * lkb4Gen 0 q t =
        lkb4Gen 1 q t * lkb4Gen 0 q t * lkb4Gen 1 q t ∧
      lkb4Gen 1 q t * lkb4Gen 2 q t * lkb4Gen 1 q t =
        lkb4Gen 2 q t * lkb4Gen 1 q t * lkb4Gen 2 q t ∧
      lkb4Gen 0 q t * lkb4Gen 2 q t = lkb4Gen 2 q t * lkb4Gen 0 q t) ∧
    (let barL : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹] := (LaurentPolynomial.invert (R := ℤ)).toRingHom
     let s : ℤ[T;T⁻¹] := LaurentPolynomial.T 1
     (∀ x, barL (barL x) = x) ∧
     (∀ j : Fin 2, burauMat 2 j (s ^ 2) * squierH2R barL s * matDagR barL (burauMat 2 j (s ^ 2)) =
       squierH2R barL s) ∧
     (∀ j : Fin 3, burauMat 3 j (s ^ 2) * squierH3R barL s * matDagR barL (burauMat 3 j (s ^ 2)) =
       squierH3R barL s)) ∧
    ERHChannel3AlignmentProp := by
  have hpair_inj : Function.Injective quartetPair := by
    intro e₁ e₂ h
    fin_cases e₁ <;> fin_cases e₂ <;> simp [quartetPair] at h ⊢
  have hpair_lt : ∀ e : Fin 6, (quartetPair e).1 < (quartetPair e).2 := by
    intro e; fin_cases e <;> simp [quartetPair]
  have hcresc : ∀ β γ : ℝ, 1 / 2 < β → β < 1 → inOpenCrescent085 (u085 (quartetZero β γ 0)) := by
    intro β γ hlo hhi
    have hre : (quartetZero β γ 0).re = β := rfl
    have hne : quartetZero β γ 0 ≠ 0 := fun h0 => by
      have := congrArg Complex.re h0; rw [hre, Complex.zero_re] at this; linarith
    exact (inOpenCrescent085_u085_iff hne).mpr ⟨by rw [hre]; exact hlo, by rw [hre]; exact hhi⟩
  exact ⟨⟨by norm_num [Nat.choose], hpair_inj, hpair_lt, hcresc⟩,
    fun {_} _ {_ _ _ _} hq ht =>
      ⟨lkb4_inverse_laws hq ht, (lkb4_braid_relations _ _).1,
       (lkb4_braid_relations _ _).2.1, (lkb4_braid_relations _ _).2.2⟩,
    squierH2R_H3R_laurent_unitary,
    erh_channel3_rmhb_weil_jensen_crescent_alignment⟩

end
end ExactFlickerTheorem.RiemannHypothesis.Research.WaveObstructionInverseFlickerGapTimingAndLKB4QuartetBridge

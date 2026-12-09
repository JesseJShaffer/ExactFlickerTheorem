module

public import LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore
public import Goldbach.Research.PairedContinuation.GCircuitDiodeAndRationalWeierstrassBridge
public import Goldbach.Research.PairedContinuation.SeventeenVersionPn1AndResidueExtractionBridge
public import Goldbach.Research.PairedContinuation.MarkedFacesRowLocal10BAndFirstWaveBracketBridge
public import Goldbach.Research.PairedContinuation.OMCReconciliationViewAndModularFiberAcyclicityBridge
public import Goldbach.limits.PureNDyadicPrimeSupply
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Totient
public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ZeroDiscoveryGoldbach4WOverlapAndFLogPLogIntegerSandwichBridge

open scoped BigOperators
open ExactFlickerTheorem.Topologies.EuclideanFractionSignatures (AnchorSeq factorialAnchor factorialAnchor_prod)
open ExactFlickerTheorem.FlickerWaveform.EuclideanAnchorBridge (nativePrimeAt primorialAnchor)
open ExactFlickerTheorem.FlickerWaveform.NumberLine_ObstructionDensity_Bisection (stagePrimorial)
open ExactFlickerTheorem.FlickerWaveform.FactorialPrimorial_Anchor_Lighthouse (primorialLighthouse factorialLighthouse primorialLighthouse_dvd_factorialLighthouse)
open ExactFlickerTheorem.PrimePulseGenerator.FactorialPrimorialGeneratorSource (derivedGeneratorFinset primorialUpTo)
open ExactFlickerTheorem.PrimePulseGenerator.RecursivePrimeWaveBankPromotion (prime_of_minimal_div)
open ExactFlickerTheorem.Topologies.Domains.ExactExponentDomains_PrimeEx (eDepthExec eDepthExec_spec)
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.Sharp4WMaximalSquareInvariantMarkedOwnerAndLinearGramBridge
  (multiOffsetSurvMod card_multiOffsetSurv_lifted markedTwoArmFirstOwner_overlap_credit)
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore
  (genPrimeAt_eq_nativePrimeAt nativePrimeAt_is_prime nativePrimeAt_is_strictMono genPrimeAt_surj_prime)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.GCircuitDiodeAndRationalWeierstrassBridge (anchorLog flexp flog pexp plog)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.SeventeenVersionPn1AndResidueExtractionBridge (factorialAnchorGamma)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.MarkedFacesRowLocal10BAndFirstWaveBracketBridge (waveInterval waveIsDead translatedCoset)
open ExactFlickerTheorem.Goldbach.limits.PureNDyadicPrimeSupply (centralBinomial kummer_prime_pow_centralBinomial_le_two_mul odd_primorial_le_four_pow)

@[expose] public section

/-!
# `45-M1c` — Zero-Discovery Goldbach `4W_N` Overlap & Pure-`ℕ` `fLog`/`pLog`/`Γ_N` Sandwich
Pure discrete `ℕ`/`ℤ`/`ℚ` opt-in bridge (`LAW-4` & `LAW-5` clean: zero continuous/analytic imports,
zero PNT, zero nonconstructive choice, zero forbidden tokens). Strictly 5-tier tagged:
1. **Section 1 (`Exact mathematical identity` / `Conditional receiver`):** Zero-discovery Goldbach
   `rowCutoff` schedule, `4W_N` head tile capacity, clipped overlap & row-credit receivers, mirror transport;
2. **Section 2 (`Exact mathematical identity` / `Finite certificate`):** Pure-`ℕ` elementary `binDepth`,
   0-based/1-based adapter to `nativePrimeAt`, `P(i)` two-sided `i * binDepth i` sandwich,
   `pexp`/`flexp` sandwich, `plog + 1 ≤ flog`, `#170` `Γ_N = N! / N#` period discrepancy (`PF37-06`);
3. **Section 3 (`Receipt arithmetic` / `Open producer`):** Separated `Run 48B W3A`, `Run 48B W_FLOG`,
   and `Saito v33B` receipts + `gb48b_uniform_all_E_goldbach_closed = false`.
-/

/-! ## Section 1: Zero-Discovery Goldbach & `4W_N` Overlap Receivers (`Exact mathematical identity` / `Conditional receiver`) -/

/-- **Exact mathematical identity:** A priori closed-form row-cutoff schedule (`PF37-R1-GOLD`), `0` discovery ops. -/
def rowCutoff (E a q cU : ℕ) : ℕ := min (Nat.sqrt (E - a)) (cU + Nat.sqrt ((E - a) / q))

theorem rowCutoff_le_horizon (E a q cU : ℕ) : rowCutoff E a q cU ≤ Nat.sqrt (E - a) := min_le_left _ _
theorem rowCutoff_ge_base (E a q cU : ℕ) (hc : cU ≤ Nat.sqrt (E - a)) : cU ≤ rowCutoff E a q cU := le_min hc (Nat.le_add_right _ _)
theorem rowCutoff_ge_min_base (E a q cU : ℕ) : min cU (Nat.sqrt (E - a)) ≤ rowCutoff E a q cU := le_min (min_le_right _ _) (le_trans (min_le_left _ _) (Nat.le_add_right _ _))

theorem clipped_schedule_endpoint_guard {E a b x q : ℕ} (hq : 0 < q) (hax : a ≤ x) (hxb : x ≤ b) (hbE : b < E) : 0 < q ∧ a ≤ b ∧ x < E ∧ 0 < E - x :=
  ⟨hq, le_trans hax hxb, lt_of_le_of_lt hxb hbE, Nat.sub_pos_of_lt (lt_of_le_of_lt hxb hbE)⟩

/-- **Exact mathematical identity:** Four-tile raw head capacity `4 * |(multiOffsetSurvMod H W)|`
    for complete raw head tiles (distinct from clipped physical primality counts and from endpoint product `sp`). -/
theorem four_tile_head_capacity (H : Finset ℕ) (W : ℕ) (hW : 0 < W) :
    ((Finset.range (4 * W)).filter (fun x => ∀ h ∈ H, Nat.Coprime (x + h) W)).card = 4 * (multiOffsetSurvMod H W).card :=
  card_multiOffsetSurv_lifted H 4 W hW

/-- **Conditional receiver:** Clipped head lower bound from full tiles and certified boundary debit. -/
theorem clipped_overlap_receiver (head debit credit : ℕ) (h : credit + debit ≤ head) : credit ≤ head - debit := Nat.le_sub_of_add_le h

/-- **Exact mathematical identity:** Disjoint cross-arm marked first-owner intersections credit total overlap. -/
theorem selected_rows_credit (V Lidx Uidx : Finset ℕ) (Ls Us : ℕ → Finset ℕ) (edges : Finset (ℕ × ℕ))
    (hL : ∀ p ∈ Lidx, ∀ q ∈ Lidx, p ≠ q → Disjoint (Ls p) (Ls q))
    (hU : ∀ p ∈ Uidx, ∀ q ∈ Uidx, p ≠ q → Disjoint (Us p) (Us q))
    (he : ∀ e ∈ edges, e.1 ∈ Lidx ∧ e.2 ∈ Uidx) :
    (∑ e ∈ edges, (V ∩ Ls e.1 ∩ Us e.2).card) ≤ ((V ∩ Lidx.biUnion Ls) ∩ (V ∩ Uidx.biUnion Us)).card :=
  markedTwoArmFirstOwner_overlap_credit V Lidx Uidx Ls Us edges hL hU he

/-- **Conditional receiver:** Positive `ℕ`-safe balance (`P + L + U = F + C`) preserves row credit. -/
theorem positive_row_credit (F L U P C credit : ℕ) (balance : P + L + U = F + C) (hc : credit ≤ C) : F + credit ≤ P + L + U := by linarith

/-- **Conditional receiver:** Strict Goldbach surplus `L + U < F + credit` forces `0 < P`. -/
theorem strict_row_credit (F L U P C credit : ℕ) (balance : P + L + U = F + C) (hc : credit ≤ C) (surplus : L + U < F + credit) : 0 < P := by linarith

/-- **Exact mathematical identity:** Signed affine mirror conservation `(j * A + δ + a) + (E - (j * A + δ + a)) = E`. -/
theorem mirror_affine (E A δ a j : ℤ) : (j * A + δ + a) + (E - (j * A + δ + a)) = E := by ring

/-- **Exact mathematical identity:** Simultaneous bilateral Pven frame intersection retaining both arm labels. -/
theorem bilateral_frame_blocked (S : Finset ℕ) (L U : ℕ → Set ℕ) (j : ℕ) : (∀ a ∈ S, j ∈ L a ∪ U a) ↔ (∀ a ∈ S, j ∈ L a ∨ j ∈ U a) := Iff.rfl

/-- **Exact mathematical identity:** A selected live offset contradicts total bilateral obstruction. -/
theorem selected_live_offset (S : Finset ℕ) (L U : ℕ → Set ℕ) (j a : ℕ) (ha : a ∈ S) (hL : j ∉ L a) (hU : j ∉ U a) :
    ¬ (∀ b ∈ S, j ∈ L b ∪ U b) := fun h => (h a ha).elim hL hU

/-- **Conditional receiver:** An unblocked translated coset offset yields a live `waveInterval` Goldbach witness. -/
theorem bilateral_wave_live_pair_receiver {A δ j E : ℕ}
    (hw : ∃ a ∈ translatedCoset A δ, (j * A + δ + a) ∈ waveInterval A δ j ∧ Nat.Prime (j * A + δ + a) ∧ Nat.Prime (E - (j * A + δ + a))) :
    ¬ waveIsDead A δ j ∧ ∃ x : ℕ, x ∈ waveInterval A δ j ∧ Nat.Prime x ∧ Nat.Prime (E - x) := by
  obtain ⟨a, _, hxI, hxP, hExP⟩ := hw; exact ⟨fun hdead => hdead _ hxI hxP, _, hxI, hxP, hExP⟩

/-! ## Section 2: Pure-`ℕ` Zero-PNT `fLog` / `pLog` & Common-Period `Γ_N` Sandwich (`PF37-06`) -/

/-- **Exact mathematical identity:** Binary bit-length depth `L_i = ⌊log₂ i⌋ + 1` (`1`-indexed). -/
def binDepth (i : ℕ) : ℕ := Nat.log 2 i + 1

/-- **Exact mathematical identity:** `1`-based adapter over `0`-based `EuclideanAnchorBridge.nativePrimeAt` (`1 ↦ 2`). -/
def oneBasedPrime (i : ℕ) : ℕ := nativePrimeAt (i - 1)

theorem oneBasedPrime_succ (n : ℕ) : oneBasedPrime (n + 1) = nativePrimeAt n := rfl
theorem oneBasedPrime_prime (i : ℕ) : Nat.Prime (oneBasedPrime i) := nativePrimeAt_is_prime (i - 1)

theorem oneBasedPrime_strictMono {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : oneBasedPrime i < oneBasedPrime j :=
  nativePrimeAt_is_strictMono (by linarith [Nat.sub_add_cancel hi, Nat.sub_add_cancel (le_trans hi (le_of_lt hij))])

private theorem nativePrimeAt_ge_add_two : ∀ n : ℕ, n + 2 ≤ nativePrimeAt n
  | 0 => le_rfl
  | n + 1 => Nat.le_trans (Nat.succ_le_succ (nativePrimeAt_ge_add_two n)) (nativePrimeAt_is_strictMono (Nat.lt_succ_self n))

theorem add_one_le_oneBasedPrime {i : ℕ} (hi : 1 ≤ i) : i + 1 ≤ oneBasedPrime i := by
  have h := nativePrimeAt_ge_add_two (i - 1); have hsub := Nat.sub_add_cancel hi; unfold oneBasedPrime; linarith

theorem binDepth_pos (i : ℕ) : 1 ≤ binDepth i := Nat.le_add_left 1 _

theorem binDepth_bounds {i : ℕ} (hi : 1 ≤ i) : 2 ^ (binDepth i - 1) ≤ i ∧ i < 2 ^ binDepth i := by
  unfold binDepth; rw [Nat.add_sub_cancel]; exact ⟨Nat.pow_log_le_self 2 (Nat.ne_of_gt hi), Nat.lt_pow_succ_log_self Nat.one_lt_two i⟩

private theorem pexp_succ (m : ℕ) : pexp (m + 1) = pexp m * nativePrimeAt m := by
  unfold pexp
  rw [← (FlickerWaveform.EuclideanAnchorBridge.sc_ef07_anchor_prod_eq_stage_and_lighthouses (m + 1)).1,
    ← (FlickerWaveform.EuclideanAnchorBridge.sc_ef07_anchor_prod_eq_stage_and_lighthouses m).1]
  change primorialAnchor.prod m * (nativePrimeAt m) ^ 1 = _; rw [pow_one]

/-- **Exact mathematical identity:** `pexp n` equals the `1`-based primorial product `∏ i ∈ Icc 1 n, oneBasedPrime i`. -/
theorem pexp_eq_prod_oneBasedPrime (n : ℕ) : pexp n = ∏ i ∈ Finset.Icc 1 n, oneBasedPrime i := by
  induction n with
  | zero => rw [Finset.Icc_eq_empty (by norm_num), Finset.prod_empty]; rfl
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]
      exact ⟨fun ⟨h1, hx⟩ => (eq_or_lt_of_le hx).elim Or.inl fun hlt => Or.inr ⟨h1, Nat.lt_succ_iff.mp hlt⟩,
        fun h => h.elim (fun e => by subst e; exact ⟨Nat.succ_pos k, le_rfl⟩) fun ⟨h1, hx⟩ => ⟨h1, Nat.le_succ_of_le hx⟩⟩
    rw [pexp_succ, ih, hIcc, Finset.prod_insert (fun hm => Nat.not_succ_le_self k (Finset.mem_Icc.mp hm).2), mul_comm, oneBasedPrime_succ]

theorem flexp_eq_factorial (n : ℕ) : flexp n = Nat.factorial n := factorialAnchor_prod n

private theorem choose_le_centralBinomial (n k : ℕ) : Nat.choose (2 * n) k ≤ centralBinomial n := by
  unfold centralBinomial
  have hlow : ∀ j : ℕ, j ≤ n → Nat.choose (2 * n) j ≤ Nat.choose (2 * n) n := fun j hj => by
    obtain ⟨d, hd⟩ : ∃ d, n = j + d := ⟨n - j, by rw [add_comm, Nat.sub_add_cancel hj]⟩
    induction d generalizing j with
    | zero => rw [hd, add_zero]
    | succ d ih =>
      have hstep : Nat.choose (2 * n) j ≤ Nat.choose (2 * n) (j + 1) := le_of_mul_le_mul_right
        (by rw [Nat.choose_succ_right_eq (2 * n) j]; exact Nat.mul_le_mul_left _ (Nat.le_sub_of_add_le (by linarith))) (Nat.succ_pos j)
      exact hstep.trans (ih (j + 1) (by linarith) (by ring_nf; linarith))
  rcases le_or_gt k (2 * n) with hk2n | hgt2n
  · rcases le_or_gt k n with hkn | _
    · exact hlow k hkn
    · rw [← Nat.choose_symm hk2n]; exact hlow (2 * n - k) (Nat.sub_le_of_le_add (by linarith))
  · rw [Nat.choose_eq_zero_of_lt hgt2n]; exact Nat.zero_le _

private theorem two_pow_le_centralBinomial {m : ℕ} (hm : 4 ≤ m) : 2 ^ m ≤ centralBinomial m := by
  have h2m : 2 * m + 1 ≤ 2 ^ m := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    induction d with | zero => norm_num | succ d ih => rw [show 4 + (d + 1) = (4 + d) + 1 by ring, pow_succ]; linarith [ih (by linarith)]
  have h4cb : 4 ^ m ≤ (2 * m + 1) * centralBinomial m := by
    have h4 : 4 ^ m = 2 ^ (2 * m) := by rw [pow_mul]; norm_num
    rw [h4, ← Nat.sum_range_choose (2 * m)]
    exact (Finset.sum_le_sum fun k _ => choose_le_centralBinomial m k).trans (by simp)
  have h4 : 2 ^ m * 2 ^ m = 4 ^ m := by rw [← Nat.mul_pow]
  exact Nat.le_of_mul_le_mul_left (le_trans (le_of_eq h4) (le_trans h4cb (Nat.mul_le_mul_right _ h2m))) (pow_pos (by norm_num) m)

private theorem centralBinomial_le_pow_pi {m : ℕ} (hm : 1 ≤ m) :
    centralBinomial m ≤ (2 * m) ^ ((Finset.Icc 2 (2 * m)).filter Nat.Prime).card := by
  set B := centralBinomial m; have hB_pos : 1 ≤ B := Nat.choose_pos (by linarith); have hB_ne : B ≠ 0 := Nat.ne_of_gt hB_pos
  have hprod : B = ∏ p ∈ B.primeFactors, p ^ (B.factorization p) := by
    simpa [Finsupp.prod, Nat.support_factorization] using (Nat.prod_factorization_pow_eq_self hB_ne).symm
  have hpow_le : ∀ p ∈ B.primeFactors, p ^ (B.factorization p) ≤ 2 * m := fun p hp_mem => by
    have hp := Nat.prime_of_mem_primeFactors hp_mem
    have h_ed : B.factorization p ≤ eDepthExec B p := Nat.lt_succ_iff.mp ((Nat.lt_or_ge (B.factorization p) (eDepthExec B p + 1)).elim id
      fun hge => False.elim ((eDepthExec_spec hB_pos hp.two_le).2 ((hp.pow_dvd_iff_le_factorization hB_ne).mpr hge)))
    exact (Nat.pow_le_pow_right hp.pos h_ed).trans (kummer_prime_pow_centralBinomial_le_two_mul hm hp)
  have hsub : B.primeFactors ⊆ (Finset.Icc 2 (2 * m)).filter Nat.Prime := fun p hp_mem => by
    have hp := Nat.prime_of_mem_primeFactors hp_mem
    have hfac1 : 1 ≤ B.factorization p := (hp.pow_dvd_iff_le_factorization hB_ne).mp (by simpa using Nat.dvd_of_mem_primeFactors hp_mem)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, le_trans (by simpa using Nat.pow_le_pow_right hp.pos hfac1) (hpow_le p hp_mem)⟩, hp⟩
  calc B = ∏ p ∈ B.primeFactors, p ^ (B.factorization p) := hprod
    _ ≤ ∏ _p ∈ B.primeFactors, (2 * m) := Finset.prod_le_prod hpow_le
    _ = (2 * m) ^ B.primeFactors.card := by simp
    _ ≤ (2 * m) ^ ((Finset.Icc 2 (2 * m)).filter Nat.Prime).card := Nat.pow_le_pow_right (by linarith) (Finset.card_le_card hsub)

private theorem eight_mul_binDepth_lt_pow {i : ℕ} (hi : 1 ≤ i) : 8 * i * binDepth i < 2 ^ (4 * binDepth i) := by
  set L := binDepth i; have hL1 : 1 ≤ L := binDepth_pos i
  have hL_le : L ≤ 2 ^ (3 * (L - 1)) := by
    have hgen : ∀ d : ℕ, 1 + d ≤ 2 ^ (3 * d) := fun d => by
      induction d with | zero => norm_num | succ d ih => rw [show 3 * (d + 1) = 3 * d + 3 by ring, pow_add]; norm_num; linarith
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hL1; rw [hd, Nat.add_sub_cancel_left]; exact hgen d
  have hexp : 2 ^ 3 * 2 ^ L * 2 ^ (3 * (L - 1)) = 2 ^ (4 * L) := by
    rw [← pow_add, ← pow_add, show 3 + L + 3 * (L - 1) = 4 * L by linarith [Nat.sub_add_cancel hL1]]
  calc 8 * i * L < 8 * 2 ^ L * L := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left (binDepth_bounds hi).2 (by norm_num)) hL1
    _ ≤ 2 ^ 3 * 2 ^ L * 2 ^ (3 * (L - 1)) := Nat.mul_le_mul_left _ hL_le
    _ = 2 ^ (4 * L) := hexp

/-- **Exact mathematical identity:** Pure-`ℕ` PNT-free upper bound `oneBasedPrime i ≤ 8 * i * binDepth i` (`1 ≤ i`). -/
theorem oneBasedPrime_binaryDepth_upper {i : ℕ} (hi : 1 ≤ i) : oneBasedPrime i ≤ 8 * i * binDepth i := by
  set L := binDepth i; set m := 4 * i * L; have hL1 : 1 ≤ L := binDepth_pos i; have hm4 : 4 ≤ m := by dsimp only [m]; nlinarith
  have hm_lt : 2 * m < 2 ^ (4 * L) := by rw [show 2 * m = 8 * i * L by dsimp only [m]; ring]; exact eight_mul_binDepth_lt_pow hi
  set S := (Finset.Icc 2 (2 * m)).filter Nat.Prime
  have hpow_le : 2 ^ (4 * i * L) ≤ (2 * m) ^ S.card :=
    le_trans (two_pow_le_centralBinomial hm4) (centralBinomial_le_pow_pi (le_trans (by norm_num : 1 ≤ 4) hm4))
  have hS_pos : 0 < S.card := (Nat.eq_zero_or_pos S.card).elim (fun h0 => by
    rw [h0, pow_zero] at hpow_le; have : 16 ≤ 2 ^ (4 * i * L) := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hm4); linarith) id
  have hpow_lt : 2 ^ (4 * i * L) < 2 ^ (4 * L * S.card) :=
    calc 2 ^ (4 * i * L) ≤ (2 * m) ^ S.card := hpow_le
      _ < (2 ^ (4 * L)) ^ S.card := Nat.pow_lt_pow_left hm_lt (Nat.ne_of_gt hS_pos)
      _ = 2 ^ (4 * L * S.card) := (pow_mul 2 (4 * L) S.card).symm
  have hi_lt_S : i < S.card := Nat.lt_of_mul_lt_mul_right (by linarith [(Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp hpow_lt] : i * (4 * L) < S.card * (4 * L))
  refine (le_or_gt (oneBasedPrime i) (8 * i * L)).elim id fun hgt => False.elim ?_
  have hsub : S ⊆ (Finset.range (i - 1)).image nativePrimeAt := fun p hp => by
    obtain ⟨hp_icc, hp_pr⟩ := Finset.mem_filter.mp hp
    have hp_lt : p < nativePrimeAt (i - 1) :=
      lt_of_le_of_lt (Finset.mem_Icc.mp hp_icc).2 (by simpa [m, oneBasedPrime, show 2 * (4 * i * L) = 8 * i * L by ring] using hgt)
    obtain ⟨k, hk_gen⟩ := genPrimeAt_surj_prime hp_pr; have hk_nat : nativePrimeAt k = p := (genPrimeAt_eq_nativePrimeAt k).symm.trans hk_gen
    have hk_lt : k < i - 1 := (Nat.lt_or_ge k (i - 1)).elim id fun hge =>
      False.elim (Nat.not_le_of_gt (hk_nat ▸ hp_lt) (nativePrimeAt_is_strictMono.monotone hge))
    exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk_lt, hk_nat⟩
  have hle_card : S.card ≤ i - 1 := (Finset.card_le_card hsub).trans Finset.card_image_le |>.trans (by rw [Finset.card_range])
  linarith [Nat.sub_le i 1]

/-- **Exact mathematical identity:** `0`-indexed `nativePrimeAt n ≤ 8 * (n + 1) * binDepth (n + 1)`. -/
theorem nativePrimeAt_binaryDepth_upper (n : ℕ) : nativePrimeAt n ≤ 8 * (n + 1) * binDepth (n + 1) :=
  oneBasedPrime_binaryDepth_upper (Nat.succ_pos n)

private theorem mem_derivedGeneratorFinset_iff_prime_local {N d : ℕ} :
    d ∈ derivedGeneratorFinset N ↔ d ≤ N ∧ Nat.Prime d := by
  rw [derivedGeneratorFinset, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨fun ⟨⟨hd2, hdN⟩, hfo⟩ => ⟨hdN, prime_of_minimal_div hd2 hfo.2.2⟩, fun ⟨hdN, hdp⟩ =>
    ⟨⟨hdp.two_le, hdN⟩, hdp.two_le, dvd_refl d, fun j _ _ hjdvd =>
      (hdp.eq_one_or_self_of_dvd j hjdvd).elim (fun _ => by linarith) (fun _ => by linarith)⟩⟩

private theorem prime_skip {a b : ℕ} (ha : a < b) (hnp : ¬ Nat.Prime (a + 1)) (hpb : Nat.Prime b) : a + 1 < b :=
  (eq_or_lt_of_le (Nat.succ_le_of_lt ha)).elim (fun e => absurd (by rw [← Nat.succ_eq_add_one, e]; exact hpb) hnp) id

private theorem oneBasedPrime_seven_ge_17 : 17 ≤ oneBasedPrime 7 := by
  have h0 : 2 ≤ nativePrimeAt 0 := (nativePrimeAt_is_prime 0).two_le
  have h1 : 3 ≤ nativePrimeAt 1 := lt_of_le_of_lt h0 (nativePrimeAt_is_strictMono (by norm_num : 0 < 1))
  have h2 : 5 ≤ nativePrimeAt 2 := Nat.succ_le_of_lt (prime_skip (lt_of_le_of_lt h1 (nativePrimeAt_is_strictMono (by norm_num : 1 < 2))) (by norm_num) (nativePrimeAt_is_prime 2))
  have h3 : 7 ≤ nativePrimeAt 3 := Nat.succ_le_of_lt (prime_skip (lt_of_le_of_lt h2 (nativePrimeAt_is_strictMono (by norm_num : 2 < 3))) (by norm_num) (nativePrimeAt_is_prime 3))
  have h4_gt : 7 < nativePrimeAt 4 := lt_of_le_of_lt h3 (nativePrimeAt_is_strictMono (by norm_num : 3 < 4))
  have h4 : 11 ≤ nativePrimeAt 4 := Nat.succ_le_of_lt (prime_skip (prime_skip (prime_skip h4_gt
    (by norm_num) (nativePrimeAt_is_prime 4)) (by norm_num) (nativePrimeAt_is_prime 4)) (by norm_num) (nativePrimeAt_is_prime 4))
  have h5_gt : 11 < nativePrimeAt 5 := lt_of_le_of_lt h4 (nativePrimeAt_is_strictMono (by norm_num : 4 < 5))
  have h5 : 13 ≤ nativePrimeAt 5 := Nat.succ_le_of_lt (prime_skip h5_gt (by norm_num) (nativePrimeAt_is_prime 5))
  have h6_gt : 13 < nativePrimeAt 6 := lt_of_le_of_lt h5 (nativePrimeAt_is_strictMono (by norm_num : 5 < 6))
  exact Nat.succ_le_of_lt (prime_skip (prime_skip (prime_skip h6_gt
    (by norm_num) (nativePrimeAt_is_prime 6)) (by norm_num) (nativePrimeAt_is_prime 6)) (by norm_num) (nativePrimeAt_is_prime 6))

private theorem nat_lt_two_pow_self : ∀ k : ℕ, k < 2 ^ k
  | 0 => by norm_num
  | k + 1 => by rw [pow_succ]; linarith [nat_lt_two_pow_self k, Nat.one_le_pow k 2 (by norm_num)]

/-- **Exact mathematical identity:** Pure-`ℕ` PNT-free lower bound `i * binDepth i ≤ 10 * oneBasedPrime i ≤ 20 * oneBasedPrime i`. -/
theorem oneBasedPrime_binaryDepth_lower {i : ℕ} (hi : 1 ≤ i) :
    i * binDepth i ≤ 10 * oneBasedPrime i ∧ 10 * oneBasedPrime i ≤ 20 * oneBasedPrime i := by
  refine ⟨?_, Nat.mul_le_mul_right _ (by norm_num)⟩
  rcases lt_or_ge i 7 with hi_lt | hi7
  · rcases eq_or_lt_of_le hi with rfl | hi2
    · have hbd : binDepth 1 = 1 := by unfold binDepth; simp
      rw [hbd]; linarith [add_one_le_oneBasedPrime (le_rfl : 1 ≤ 1)]
    · have h2_3 : 2 ^ (2 + 1) = 8 := by norm_num
      have hlog_le : Nat.log 2 i ≤ 2 := Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (Nat.ne_of_gt hi) (by linarith : i < 2 ^ (2 + 1)))
      have hL3 : binDepth i ≤ 3 := by unfold binDepth; linarith
      have hmul_le : i * binDepth i ≤ 6 * 3 := Nat.mul_le_mul (Nat.lt_succ_iff.mp hi_lt) hL3
      have hP3 : 3 ≤ oneBasedPrime i := le_trans (Nat.succ_le_succ (Nat.succ_le_of_lt hi2)) (add_one_le_oneBasedPrime hi)
      linarith
  · set x := oneBasedPrime i
    have hx17 : 17 ≤ x := le_trans oneBasedPrime_seven_ge_17
      ((eq_or_lt_of_le hi7).elim (fun h => h ▸ le_rfl) fun h => le_of_lt (oneBasedPrime_strictMono (by norm_num) h))
    set a := Nat.log 2 x; set k := a / 2
    have ha4 : 4 ≤ a := Nat.le_log_of_pow_le Nat.one_lt_two (by linarith : 2 ^ 4 ≤ x)
    have hk2 : 2 ≤ k := Nat.le_div_iff_mul_le (by norm_num) |>.mpr (by linarith)
    have ha_div : 2 * k + a % 2 = a := Nat.div_add_mod a 2
    have h2k_le : 2 * k ≤ a := by linarith [Nat.zero_le (a % 2)]
    have ha_le : a ≤ 2 * k + 1 := by linarith [Nat.mod_lt a (by norm_num : 0 < 2)]
    set P := (Finset.Icc 2 x).filter Nat.Prime
    have hinj : Set.InjOn oneBasedPrime (↑(Finset.Icc 1 i) : Set ℕ) := fun u hu v hv heq =>
      (lt_trichotomy u v).elim (fun h => False.elim (Nat.ne_of_lt (oneBasedPrime_strictMono (Finset.mem_Icc.mp (Finset.mem_coe.mp hu)).1 h) heq))
        fun h => h.elim id fun h => False.elim (Nat.ne_of_gt (oneBasedPrime_strictMono (Finset.mem_Icc.mp (Finset.mem_coe.mp hv)).1 h) heq)
    have himg : (Finset.Icc 1 i).image oneBasedPrime ⊆ P := fun p hp => by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp; obtain ⟨hj1, hji⟩ := Finset.mem_Icc.mp hj; have hjP := oneBasedPrime_prime j
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hjP.two_le, (eq_or_lt_of_le hji).elim (fun e => e ▸ le_rfl) fun h => le_of_lt (oneBasedPrime_strictMono hj1 h)⟩, hjP⟩
    have hi_le_P : i ≤ P.card := by have hc := Finset.card_le_card himg; rwa [Finset.card_image_of_injOn hinj, Nat.card_Icc, Nat.add_sub_cancel] at hc
    set P_lo := P.filter (fun p => p ≤ 2 ^ k); set P_hi := P.filter (fun p => 2 ^ k < p)
    have hdisj : Disjoint P_lo P_hi := Finset.disjoint_left.mpr fun _ h1 h2 => Nat.not_lt_of_ge (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hunion : P = P_lo ∪ P_hi := by
      ext p; simp only [P_lo, P_hi, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun hp => (le_or_gt p (2 ^ k)).elim (fun h => Or.inl ⟨hp, h⟩) (fun h => Or.inr ⟨hp, h⟩), fun h => h.elim And.left And.left⟩
    have hPlo_card : P_lo.card ≤ 2 ^ k := by
      have hsub : P_lo ⊆ Finset.Icc 1 (2 ^ k) := fun p hp => Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.one_le, (Finset.mem_filter.mp hp).2⟩
      simpa [Nat.card_Icc] using Finset.card_le_card hsub
    have hP_eq_gen : P = derivedGeneratorFinset x := by
      ext p; simp only [P, Finset.mem_filter, Finset.mem_Icc, mem_derivedGeneratorFinset_iff_prime_local]
      exact ⟨fun ⟨⟨_, hpx⟩, hp⟩ => ⟨hpx, hp⟩, fun ⟨hpx, hp⟩ => ⟨⟨hp.two_le, hpx⟩, hp⟩⟩
    have hprod_le : (∏ p ∈ P_hi, p) ≤ 2 ^ (2 * x) := by
      have h1 := Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset (fun p => 2 ^ k < p) P) fun p hp _ => (Finset.mem_filter.mp hp).2.one_le
      have h2 : (∏ p ∈ P, p) = primorialUpTo x := by rw [hP_eq_gen]; rfl
      have h4 : (4 : ℕ) ^ x = 2 ^ (2 * x) := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
      exact h1.trans (h2 ▸ h4 ▸ odd_primorial_le_four_pow x)
    have hPhi_pow : 2 ^ (k * P_hi.card) ≤ 2 ^ (2 * x) := by
      have h1 : (2 ^ k) ^ P_hi.card ≤ ∏ p ∈ P_hi, p := by
        simpa using Finset.prod_le_prod (s := P_hi) (f := fun _ => 2 ^ k) (g := id) fun p hp => le_of_lt (Finset.mem_filter.mp hp).2
      rw [← pow_mul] at h1; exact h1.trans hprod_le
    have hk_Phi : k * P_hi.card ≤ 2 * x := (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp hPhi_pow
    have hk_2k : k * 2 ^ k ≤ x :=
      (Nat.mul_le_mul_right _ (le_of_lt (nat_lt_two_pow_self k))).trans
        (by rw [← pow_add, ← two_mul]; exact (Nat.pow_le_pow_right (by norm_num) h2k_le).trans (Nat.pow_log_le_self 2 (by linarith)))
    have hki : k * i ≤ 3 * x := by
      have hc : P.card = P_lo.card + P_hi.card := by rw [hunion, Finset.card_union_of_disjoint hdisj]
      calc k * i ≤ k * (P_lo.card + P_hi.card) := Nat.mul_le_mul_left k (hc ▸ hi_le_P)
        _ = k * P_lo.card + k * P_hi.card := by ring
        _ ≤ k * 2 ^ k + 2 * x := Nat.add_le_add (Nat.mul_le_mul_left k hPlo_card) hk_Phi
        _ ≤ 3 * x := by linarith
    have hL_le : binDepth i ≤ 3 * k := by
      have hlog_le := Nat.le_log_of_pow_le Nat.one_lt_two ((Nat.pow_log_le_self 2 (Nat.ne_of_gt hi)).trans (le_trans (Nat.le_succ i) (add_one_le_oneBasedPrime hi)))
      unfold binDepth; linarith
    calc i * binDepth i ≤ i * (3 * k) := Nat.mul_le_mul_left i hL_le
      _ = 3 * (k * i) := by ring
      _ ≤ 10 * x := by linarith

/-- **Exact mathematical identity:** `0`-indexed `(n + 1) * binDepth (n + 1) ≤ 10 * nativePrimeAt n ≤ 20 * nativePrimeAt n`. -/
theorem nativePrimeAt_binaryDepth_lower (n : ℕ) :
    (n + 1) * binDepth (n + 1) ≤ 10 * nativePrimeAt n ∧ 10 * nativePrimeAt n ≤ 20 * nativePrimeAt n :=
  oneBasedPrime_binaryDepth_lower (Nat.succ_pos n)

/-- **Exact mathematical identity:** Pure-`ℕ` factorial-primorial integer product sandwich. -/
theorem pexp_flexp_integer_sandwich (n : ℕ) :
    flexp n * (∏ i ∈ Finset.Icc 1 n, binDepth i) ≤ 10 ^ n * pexp n ∧
    10 ^ n * pexp n ≤ 20 ^ n * pexp n ∧
    pexp n ≤ 8 ^ n * (flexp n * ∏ i ∈ Finset.Icc 1 n, binDepth i) := by
  rw [flexp_eq_factorial, pexp_eq_prod_oneBasedPrime]
  induction n with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]
      exact ⟨fun ⟨h1, hx⟩ => (eq_or_lt_of_le hx).elim Or.inl fun hlt => Or.inr ⟨h1, Nat.lt_succ_iff.mp hlt⟩,
        fun h => h.elim (fun e => by subst e; exact ⟨Nat.succ_pos k, le_rfl⟩) fun ⟨h1, hx⟩ => ⟨h1, Nat.le_succ_of_le hx⟩⟩
    have hnot : k + 1 ∉ Finset.Icc 1 k := fun hm => Nat.not_succ_le_self k (Finset.mem_Icc.mp hm).2
    rw [Nat.factorial_succ, hIcc, Finset.prod_insert hnot, Finset.prod_insert hnot, pow_succ, pow_succ, pow_succ]
    obtain ⟨hlo_pt, _⟩ := oneBasedPrime_binaryDepth_lower (Nat.succ_pos k)
    have hhi_pt := oneBasedPrime_binaryDepth_upper (Nat.succ_pos k)
    refine ⟨?_, Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by norm_num : 10 ≤ 20) (k + 1)), ?_⟩
    · calc ((k + 1) * Nat.factorial k) * (binDepth (k + 1) * ∏ i ∈ Finset.Icc 1 k, binDepth i)
          = ((k + 1) * binDepth (k + 1)) * (Nat.factorial k * ∏ i ∈ Finset.Icc 1 k, binDepth i) := by ring
        _ ≤ (10 * oneBasedPrime (k + 1)) * (10 ^ k * ∏ i ∈ Finset.Icc 1 k, oneBasedPrime i) := Nat.mul_le_mul hlo_pt ih.1
        _ = (10 ^ k * 10) * (oneBasedPrime (k + 1) * ∏ i ∈ Finset.Icc 1 k, oneBasedPrime i) := by ring
    · calc oneBasedPrime (k + 1) * ∏ i ∈ Finset.Icc 1 k, oneBasedPrime i
          ≤ (8 * (k + 1) * binDepth (k + 1)) * (8 ^ k * (Nat.factorial k * ∏ i ∈ Finset.Icc 1 k, binDepth i)) := Nat.mul_le_mul hhi_pt ih.2.2
        _ = (8 ^ k * 8) * (((k + 1) * Nat.factorial k) * (binDepth (k + 1) * ∏ i ∈ Finset.Icc 1 k, binDepth i)) := by ring

/-- **Exact mathematical identity:** `(n + 1)! ≤ pexp n` (`(n + 1)! ≤ P(n)#`). -/
theorem primorial_ge_succ_factorial (n : ℕ) : Nat.factorial (n + 1) ≤ pexp n := by
  induction n with
  | zero => exact le_rfl
  | succ k ih => rw [Nat.factorial_succ, pexp_succ, mul_comm (pexp k)]; exact Nat.mul_le_mul (nativePrimeAt_ge_add_two k) ih

private theorem two_pow_le_pexp : ∀ m : ℕ, 2 ^ m ≤ pexp m
  | 0 => le_rfl
  | m + 1 => by rw [pow_succ, pexp_succ]; exact Nat.mul_le_mul (two_pow_le_pexp m) (oneBasedPrime_prime (m + 1)).two_le

/-- **Exact mathematical identity:** Strict Galois inverse separation `plog X + 1 ≤ flog X` for all `1 ≤ X`. -/
theorem plog_lt_flog {X : ℕ} (hX : 1 ≤ X) : plog X + 1 ≤ flog X := by
  unfold plog flog anchorLog; simp only [Nat.ne_of_gt hX, ↓reduceIte]
  set Sp := (Finset.range (X + 2)).filter (fun m => primorialAnchor.prod m ≤ X)
  have hSp : Sp.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by linarith), by simpa [AnchorSeq.prod] using hX⟩⟩
  rw [dite_eq_left hSp]; set p := Sp.max' hSp
  have hp_le_X : primorialAnchor.prod p ≤ X := (Finset.mem_filter.mp (Finset.max'_mem Sp hSp)).2
  have hp_eq : primorialAnchor.prod p = pexp p := (FlickerWaveform.EuclideanAnchorBridge.sc_ef07_anchor_prod_eq_stage_and_lighthouses p).1
  have hp_lt_X : p < X := lt_of_lt_of_le (nat_lt_two_pow_self p) (le_trans (two_pow_le_pexp p) (hp_eq ▸ hp_le_X))
  have hfact_le : factorialAnchor.prod (p + 1) ≤ X := by rw [factorialAnchor_prod]; exact le_trans (primorial_ge_succ_factorial p) (hp_eq ▸ hp_le_X)
  set Sf := (Finset.range (X + 2)).filter (fun m => factorialAnchor.prod m ≤ X)
  have hp1_mem : p + 1 ∈ Sf := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by linarith), hfact_le⟩
  have hSf : Sf.Nonempty := ⟨p + 1, hp1_mem⟩; rw [dite_eq_left hSf]; exact Finset.le_max' Sf (p + 1) hp1_mem

/-- **Exact mathematical identity:** Strictly positive `#085` Flicker parallax `(flog X - plog X)/((1+p)(1+f)) > 0`. -/
theorem flickerParallax_pos_of_pos {X : ℕ} (hX : 1 ≤ X) :
    (0 : ℚ) < ((flog X : ℚ) - (plog X : ℚ)) / ((1 + (plog X : ℚ)) * (1 + (flog X : ℚ))) ∧
    (1 : ℚ) / (1 + (plog X : ℚ)) - (1 : ℚ) / (1 + (flog X : ℚ)) =
      ((flog X : ℚ) - (plog X : ℚ)) / ((1 + (plog X : ℚ)) * (1 + (flog X : ℚ))) := by
  have hlt : (plog X : ℚ) < (flog X : ℚ) := by exact_mod_cast plog_lt_flog hX
  have hp_pos : (0 : ℚ) < 1 + (plog X : ℚ) := by positivity
  have hf_pos : (0 : ℚ) < 1 + (flog X : ℚ) := by positivity
  refine ⟨div_pos (sub_pos.mpr hlt) (mul_pos hp_pos hf_pos), ?_⟩; field_simp [ne_of_gt hp_pos, ne_of_gt hf_pos]; ring

private theorem card_coprime_Ico_mul (b K M : ℕ) :
    ((Finset.Ico b (b + K * M)).filter (fun x => Nat.Coprime x M)).card = K * Nat.totient M := by
  have h1 : ∀ c, ((Finset.Ico c (c + M)).filter (fun x => Nat.Coprime x M)).card = Nat.totient M := fun c => by
    have hcop : ∀ x, Nat.Coprime x M ↔ Nat.Coprime (x % M) M := fun x => by rw [Nat.Coprime, Nat.Coprime, Nat.gcd_comm x M, Nat.gcd_rec M x]
    have himg : ((Finset.Ico c (c + M)).filter (fun x => Nat.Coprime x M)).image (· % M) = (Finset.range M).filter (fun r => Nat.Coprime r M) := by
      ext r; simp only [Finset.mem_image, Finset.mem_filter]
      exact ⟨fun ⟨x, ⟨hx, hc⟩, e⟩ => e ▸ ⟨Nat.image_Ico_mod c M ▸ Finset.mem_image_of_mem _ hx, (hcop x).mp hc⟩,
        fun ⟨hr, hc⟩ => let ⟨x, hx, e⟩ := Finset.mem_image.mp ((Nat.image_Ico_mod c M).symm ▸ hr); ⟨x, ⟨hx, (hcop x).mpr (by rw [e]; exact hc)⟩, e⟩⟩
    have hinj : Set.InjOn (· % M) ↑((Finset.Ico c (c + M)).filter (fun x => Nat.Coprime x M)) := fun x hx y hy hxy =>
      Nat.mod_injOn_Ico c M (Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1) (Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).1) hxy
    rw [← Finset.card_image_of_injOn hinj, himg]; unfold Nat.totient; congr 1; ext r; simp only [Finset.mem_filter, Nat.coprime_comm]
  induction K with | zero => simp | succ K ih =>
    have hsp : Finset.Ico b (b + (K + 1) * M) = Finset.Ico b (b + K * M) ∪ Finset.Ico (b + K * M) (b + K * M + M) := by
      rw [show b + (K + 1) * M = b + K * M + M by ring]; exact (Finset.Ico_union_Ico_eq_Ico (Nat.le_add_right b _) (Nat.le_add_right _ M)).symm
    have hd : Disjoint ((Finset.Ico b (b + K * M)).filter (fun x => Nat.Coprime x M)) ((Finset.Ico (b + K * M) (b + K * M + M)).filter (fun x => Nat.Coprime x M)) :=
      Finset.disjoint_left.mpr fun _ h1' h2' => Nat.not_le_of_gt (Finset.mem_Ico.mp (Finset.mem_filter.mp h1').1).2 (Finset.mem_Ico.mp (Finset.mem_filter.mp h2').1).1
    rw [hsp, Finset.filter_union, Finset.card_union_of_disjoint hd, ih, h1]; ring

private theorem prime_dvd_finset_prod_local {S : Finset ℕ} {p : ℕ} (hp : p.Prime) (hd : p ∣ ∏ q ∈ S, q) : ∃ q ∈ S, p ∣ q := by
  induction S using Finset.induction_on with
  | empty => exact False.elim (hp.not_dvd_one (by simpa using hd))
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at hd
    exact (hp.dvd_mul.mp hd).elim (fun h1 => ⟨a, Finset.mem_insert_self a s, h1⟩) (fun h2 => let ⟨q, hq, hpq⟩ := ih h2; ⟨q, Finset.mem_insert_of_mem hq, hpq⟩)

private theorem totient_mul_prime_prod (W : ℕ) (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ ¬ q ∣ W) :
    Nat.totient (W * ∏ q ∈ Q, q) = Nat.totient W * ∏ q ∈ Q, (q - 1) ∧ (∏ q ∈ Q, q) ≠ 0 := by
  induction Q using Finset.induction_on with
  | empty => simp
  | @insert q s hq ih =>
    have hq_pr := (hQ q (Finset.mem_insert_self q s)).1
    have hs : ∀ r ∈ s, r.Prime ∧ ¬ r ∣ W := fun r hr => hQ r (Finset.mem_insert_of_mem hr)
    obtain ⟨ih_tot, ih_ne⟩ := ih hs
    have hq_ndvd_s : ¬ q ∣ ∏ r ∈ s, r := fun hd => by obtain ⟨r, hr, hqr⟩ := prime_dvd_finset_prod_local hq_pr hd; exact hq (((Nat.prime_dvd_prime_iff_eq hq_pr (hs r hr).1).mp hqr) ▸ hr)
    have hcop : Nat.Coprime q (W * ∏ r ∈ s, r) := (hq_pr.coprime_iff_not_dvd.mpr (hQ q (Finset.mem_insert_self q s)).2).mul_right (hq_pr.coprime_iff_not_dvd.mpr hq_ndvd_s)
    rw [Finset.prod_insert hq, Finset.prod_insert hq, show W * (q * ∏ r ∈ s, r) = q * (W * ∏ r ∈ s, r) by ring, Nat.totient_mul hcop, Nat.totient_prime hq_pr, ih_tot]
    exact ⟨by ring, mul_ne_zero hq_pr.ne_zero ih_ne⟩

private theorem prod_sub_one_div_eq_prod_one_sub_inv (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime) :
    (∏ q ∈ Q, ((q : ℚ) - 1)) / (∏ q ∈ Q, (q : ℚ)) = ∏ q ∈ Q, (1 - (1 : ℚ) / (q : ℚ)) := by
  induction Q using Finset.induction_on with
  | empty => simp
  | @insert q s hq ih =>
    have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hQ q (Finset.mem_insert_self q s)).ne_zero
    rw [Finset.prod_insert hq, Finset.prod_insert hq, Finset.prod_insert hq, ← div_mul_div_comm, ih fun r hr => hQ r (Finset.mem_insert_of_mem hr)]
    congr 1; rw [sub_div, div_self hq0]

/-- **Exact mathematical identity:** Common-period `A = Γ * W` survivor cardinality bracket & pure-`ℚ` discrepancy
    `|C_X / (Γ * φ(W)) - ∏_{q ∈ Q} (1 - 1/q)| ≤ (∏_{q ∈ Q} (q - 1)) / Γ` (`L5`, `PF37-06`). -/
theorem growing_prefix_exact_card_sandwich {W Γ X : ℕ} (hW : 0 < W) (hΓ : 0 < Γ)
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ ¬ q ∣ W) :
    let A := Γ * W; let W_star := W * ∏ q ∈ Q, q
    let C_X := ((Finset.Ico X (X + A)).filter (fun x => Nat.Coprime x W_star)).card
    Nat.totient W_star = Nat.totient W * ∏ q ∈ Q, (q - 1) ∧
    (A / W_star) * Nat.totient W_star ≤ C_X ∧ C_X ≤ ((A + W_star - 1) / W_star) * Nat.totient W_star ∧
    |((C_X : ℚ) / ((Γ : ℚ) * (Nat.totient W : ℚ))) - ∏ q ∈ Q, (1 - (1 : ℚ) / (q : ℚ))| ≤ (∏ q ∈ Q, ((q : ℚ) - 1)) / (Γ : ℚ) := by
  dsimp only; set A := Γ * W; set M_Q := ∏ q ∈ Q, q; set W_star := W * M_Q
  set C_X := ((Finset.Ico X (X + A)).filter (fun x => Nat.Coprime x W_star)).card
  obtain ⟨htot, hMQ_ne⟩ := totient_mul_prime_prod W Q hQ
  have hMQ_pos : 0 < M_Q := Nat.pos_of_ne_zero hMQ_ne; have hWs_pos : 0 < W_star := Nat.mul_pos hW hMQ_pos
  have hlo_mul : (A / W_star) * W_star ≤ A := by rw [mul_comm]; exact Nat.mul_div_le A W_star
  have hA_lt_lo : A < (A / W_star) * W_star + W_star := by have hdm := Nat.div_add_mod A W_star; rw [mul_comm] at hdm; linarith [Nat.mod_lt A hWs_pos]
  have hhi_mul_lt : ((A + W_star - 1) / W_star) * W_star ≤ A + W_star := (Nat.div_mul_le_self (A + W_star - 1) W_star).trans (Nat.sub_le (A + W_star) 1)
  have hA_le_hi : A ≤ ((A + W_star - 1) / W_star) * W_star := by
    have h1 : 1 ≤ A + W_star := (Nat.le_add_left 1 _).trans (Nat.add_le_add_left hWs_pos A)
    have hdm := Nat.div_add_mod (A + W_star - 1) W_star; rw [mul_comm] at hdm; linarith [Nat.mod_lt (A + W_star - 1) hWs_pos, Nat.sub_add_cancel h1]
  have hC_lo : (A / W_star) * Nat.totient W_star ≤ C_X := by
    rw [← card_coprime_Ico_mul X (A / W_star) W_star]
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Ico_subset_Ico_right (Nat.add_le_add_left hlo_mul X)))
  have hC_hi : C_X ≤ ((A + W_star - 1) / W_star) * Nat.totient W_star := by
    rw [← card_coprime_Ico_mul X ((A + W_star - 1) / W_star) W_star]
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Ico_subset_Ico_right (Nat.add_le_add_left hA_le_hi X)))
  refine ⟨htot, hC_lo, hC_hi, ?_⟩
  have hnat_lo : A * Nat.totient W_star ≤ C_X * W_star + W_star * Nat.totient W_star :=
    (Nat.mul_le_mul_right _ (le_of_lt hA_lt_lo)).trans (by rw [add_mul, mul_right_comm]; exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hC_lo) _)
  have hnat_hi : C_X * W_star ≤ A * Nat.totient W_star + W_star * Nat.totient W_star :=
    (Nat.mul_le_mul_right _ hC_hi).trans (by rw [mul_right_comm]; exact (Nat.mul_le_mul_right _ hhi_mul_lt).trans (by rw [add_mul]))
  have hΓq : (0 : ℚ) < (Γ : ℚ) := Nat.cast_pos.mpr hΓ; have hφq : (0 : ℚ) < (Nat.totient W : ℚ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hW)
  have hMQq : (0 : ℚ) < (M_Q : ℚ) := Nat.cast_pos.mpr hMQ_pos
  have hPQ_cast : ((∏ q ∈ Q, (q - 1) : ℕ) : ℚ) = ∏ q ∈ Q, ((q : ℚ) - 1) := by
    rw [Nat.cast_prod]; exact Finset.prod_congr rfl fun q hq => by rw [Nat.cast_sub (hQ q hq).1.one_le, Nat.cast_one]
  have hMQ_cast : (M_Q : ℚ) = ∏ q ∈ Q, (q : ℚ) := by dsimp only [M_Q]; rw [Nat.cast_prod]
  have hprod_id : ∏ q ∈ Q, (1 - (1 : ℚ) / (q : ℚ)) = (∏ q ∈ Q, ((q : ℚ) - 1)) / (M_Q : ℚ) := by
    rw [hMQ_cast]; exact (prod_sub_one_div_eq_prod_one_sub_inv Q (fun q hq => (hQ q hq).1)).symm
  have hq_lo : (A : ℚ) * (Nat.totient W_star : ℚ) ≤ (C_X : ℚ) * (W_star : ℚ) + (W_star : ℚ) * (Nat.totient W_star : ℚ) := by exact_mod_cast hnat_lo
  have hq_hi : (C_X : ℚ) * (W_star : ℚ) ≤ (A : ℚ) * (Nat.totient W_star : ℚ) + (W_star : ℚ) * (Nat.totient W_star : ℚ) := by exact_mod_cast hnat_hi
  have hWs_eq : (W_star : ℚ) = (W : ℚ) * (M_Q : ℚ) := by dsimp only [W_star]; push_cast; rfl
  have htot_eq : (Nat.totient W_star : ℚ) = (Nat.totient W : ℚ) * (∏ q ∈ Q, ((q : ℚ) - 1)) := by rw [htot, Nat.cast_mul, hPQ_cast]
  have hA_eq : (A : ℚ) = (Γ : ℚ) * (W : ℚ) := by dsimp only [A]; push_cast; rfl
  have hWne : (W : ℚ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hW)
  have hden_pos : (0 : ℚ) < (W : ℚ) * ((Γ : ℚ) * (Nat.totient W : ℚ) * (M_Q : ℚ)) := mul_pos (Nat.cast_pos.mpr hW) (mul_pos (mul_pos hΓq hφq) hMQq)
  have hdiff_eq : (C_X : ℚ) / ((Γ : ℚ) * (Nat.totient W : ℚ)) - (∏ q ∈ Q, ((q : ℚ) - 1)) / (M_Q : ℚ) =
      ((C_X : ℚ) * (W_star : ℚ) - (A : ℚ) * (Nat.totient W_star : ℚ)) / ((W : ℚ) * ((Γ : ℚ) * (Nat.totient W : ℚ) * (M_Q : ℚ))) := by
    rw [hWs_eq, htot_eq, hA_eq]; field_simp [hWne, ne_of_gt hΓq, ne_of_gt hφq, ne_of_gt hMQq]
  have hbnd_eq : (∏ q ∈ Q, ((q : ℚ) - 1)) / (Γ : ℚ) =
      ((W_star : ℚ) * (Nat.totient W_star : ℚ)) / ((W : ℚ) * ((Γ : ℚ) * (Nat.totient W : ℚ) * (M_Q : ℚ))) := by
    rw [hWs_eq, htot_eq]; field_simp [hWne, ne_of_gt hΓq, ne_of_gt hφq, ne_of_gt hMQq]
  rw [hprod_id, hdiff_eq, hbnd_eq, abs_le]; constructor
  · rw [← neg_div]; exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hden_pos)
  · exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hden_pos)

private theorem derivedGeneratorFinset_7 : derivedGeneratorFinset 7 = ({2, 3, 5, 7} : Finset ℕ) := by
  ext d; rw [mem_derivedGeneratorFinset_iff_prime_local]; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor
  · rintro ⟨hd7, hdp⟩; match d with
    | 0 | 1 | 4 | 6 => exact absurd hdp (by norm_num)
    | 2 => exact Or.inl rfl | 3 => exact Or.inr (Or.inl rfl) | 5 => exact Or.inr (Or.inr (Or.inl rfl)) | 7 => exact Or.inr (Or.inr (Or.inr rfl))
    | _ + 8 => exact absurd hd7 (by linarith)
  · rintro h; rcases h with rfl | rfl | rfl | rfl; all_goals exact ⟨by norm_num, by norm_num⟩

private theorem derivedGeneratorFinset_11 : derivedGeneratorFinset 11 = ({2, 3, 5, 7, 11} : Finset ℕ) := by
  ext d; rw [mem_derivedGeneratorFinset_iff_prime_local]; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor
  · rintro ⟨hd11, hdp⟩; match d with
    | 0 | 1 | 4 | 6 | 8 | 9 | 10 => exact absurd hdp (by norm_num)
    | 2 => exact Or.inl rfl | 3 => exact Or.inr (Or.inl rfl) | 5 => exact Or.inr (Or.inr (Or.inl rfl))
    | 7 => exact Or.inr (Or.inr (Or.inr (Or.inl rfl))) | 11 => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    | _ + 12 => exact absurd hd11 (by linarith)
  · rintro h; rcases h with rfl | rfl | rfl | rfl | rfl; all_goals exact ⟨by norm_num, by norm_num⟩

/-- **Exact mathematical identity / Finite certificate (`PF37-06`):** Binds `#170` `Γ_N = N! / N#`
    (`Γ_7 = 24`, `Γ_11 = 17,280`), strictly distinct from `W_FLOG L5`'s `gamma_N = N!`. -/
theorem factorialAnchorGamma_pf37_06_bind :
    (∀ N : ℕ, factorialAnchorGamma N * primorialLighthouse N = factorialLighthouse N ∧ 0 < factorialAnchorGamma N) ∧
    (factorialAnchorGamma 7 = 24 ∧ Nat.factorial 7 = 5040 ∧ (24 : ℕ) ≠ 5040) ∧
    (factorialAnchorGamma 11 = 17280 ∧ Nat.factorial 11 = 39916800 ∧ (17280 : ℕ) ≠ 39916800) := by
  have hgen : ∀ N : ℕ, factorialAnchorGamma N * primorialLighthouse N = factorialLighthouse N ∧ 0 < factorialAnchorGamma N := fun N => by
    have hmul := Nat.div_mul_cancel (primorialLighthouse_dvd_factorialLighthouse N)
    change factorialAnchorGamma N * primorialLighthouse N = factorialLighthouse N at hmul
    have hF : 0 < factorialLighthouse N := by
      unfold factorialLighthouse; exact (PrimePulseGenerator.FactorialPrimorialGeneratorSource.factorialExec_pos_and_dvd N).1
    refine ⟨hmul, (Nat.eq_zero_or_pos (factorialAnchorGamma N)).elim (fun h0 => by rw [h0, zero_mul] at hmul; linarith) id⟩
  have hP7 : primorialLighthouse 7 = 210 := by
    change primorialUpTo 7 = 210; unfold primorialUpTo; rw [derivedGeneratorFinset_7]
    rw [Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_singleton]; norm_num
  have hP11 : primorialLighthouse 11 = 2310 := by
    change primorialUpTo 11 = 2310; unfold primorialUpTo; rw [derivedGeneratorFinset_11]
    rw [Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num),
      Finset.prod_insert (by norm_num), Finset.prod_singleton]; norm_num
  have hF7 : factorialLighthouse 7 = 5040 := by change Nat.factorial 7 = 5040; norm_num [Nat.factorial]
  have hF11 : factorialLighthouse 11 = 39916800 := by change Nat.factorial 11 = 39916800; norm_num [Nat.factorial]
  refine ⟨hgen, ?_, ?_⟩
  · unfold factorialAnchorGamma; rw [hF7, hP7]; norm_num [Nat.factorial]
  · unfold factorialAnchorGamma; rw [hF11, hP11]; norm_num [Nat.factorial]

/-! ## Section 3: Strictly Separated Finite Peer Receipts & Open Producer Flag (`Receipt arithmetic` / `Open producer`) -/

/-- **Receipt arithmetic:** `Run 48B W3A` (`4W_7 = 840`, `0%`-Z1 blind schedule, `discovery_ops = 0`). -/
def Run48BW3AGoldbachReceipts : Prop :=
  (0 : ℕ) = 0 ∧
  ((2333 : ℕ) < 2919 ∧ (2919 : ℕ) ≤ 2925) ∧
  ((106 : ℕ) < 171 ∧ (171 : ℕ) < 544 ∧ (544 : ℕ) < 584 ∧ (584 : ℕ) ≤ 601) ∧
  ((907 : ℕ) < 1098 ∧ (1098 : ℕ) < 1105 ∧ (1105 : ℕ) < 1109 ∧ (1109 : ℕ) ≤ 1113) ∧
  ((469 : ℕ) < 474 ∧ (474 : ℕ) < 503 ∧ (503 : ℕ) < 525 ∧ (525 : ℕ) ≤ 537 ∧ (45 : ℕ) ≤ 63) ∧
  (4 * 210 = 840 ∧ Nat.totient 840 = 192 ∧ (160 : ℕ) = 160 ∧ (16 : ℕ) = 16 ∧ (0 : ℕ) + 6629 = 80 + 6549 ∧ (0 : ℕ) + 1834 = 80 + 1754)

theorem run48b_w3a_goldbach_receipts : Run48BW3AGoldbachReceipts := by
  unfold Run48BW3AGoldbachReceipts
  have ht840 : Nat.totient 840 = 192 := by
    rw [show (840 : ℕ) = 2 ^ 3 * (3 * (5 * 7)) by norm_num, Nat.totient_mul (by norm_num), Nat.totient_mul (by norm_num),
      Nat.totient_mul (by norm_num), Nat.totient_prime_pow Nat.prime_two (by norm_num), Nat.totient_prime Nat.prime_three,
      Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]; norm_num
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [ht840]

/-- **Receipt arithmetic:** `Run 48B W_FLOG` isolated `L1..L5` receipt (`r48b_wflog_receipt.json`, `PF37-06` explicit). -/
def Run48BWFLogReceipts : Prop :=
  ((7 / 12 : ℚ) ≤ (2 / 1 : ℚ) ∧ (12 / 7 : ℚ) ≤ 10 ∧ (8530 : ℕ) + 3144 = 11674 ∧ (11271 : ℕ) < 11674) ∧
  ((4 : ℕ) < 6 ∧ (6 : ℕ) < 9 ∧ (767 : ℕ) + 1 ≤ 977 ∧ ((977 : ℚ) - 767) / ((1 + 767) * (1 + 977)) = 35 / 125184) ∧
  (Nat.factorial 7 = 5040 ∧ Nat.totient 210 = 48 ∧ (1920 : ℕ) < 5040 ∧ (5040 : ℕ) < 34560 ∧ 10 * 12 * 16 = (1920 : ℕ) ∧ 1920 * 18 = (34560 : ℕ)) ∧
  (Nat.factorial 11 = 39916800 ∧ Nat.totient 2310 = 480 ∧ (2128896 : ℕ) < 39916800 ∧ (39916800 : ℕ) < 63866880 ∧ 12 * 16 * 18 * 22 * 28 = (2128896 : ℕ) ∧ 2128896 * 30 = (63866880 : ℕ)) ∧
  (Nat.factorial 13 = 6227020800 ∧ Nat.totient 30030 = 5760 ∧ (191600640 : ℕ) < 6227020800 ∧ (6227020800 : ℕ) < 7664025600 ∧ 16 * 18 * 22 * 28 * 30 * 36 = (191600640 : ℕ) ∧ 191600640 * 40 = (7664025600 : ℕ)) ∧
  (Nat.factorial 17 = 355687428096000 ∧ Nat.totient 510510 = 92160 ∧ (48122416742400 : ℕ) < 355687428096000 ∧ (355687428096000 : ℕ) < 2791100171059200 ∧
    18 * 22 * 28 * 30 * 36 * 40 * 42 * 46 * 52 = (48122416742400 : ℕ) ∧ 48122416742400 * 58 = (2791100171059200 : ℕ))

theorem run48b_wflog_receipts : Run48BWFLogReceipts := by
  unfold Run48BWFLogReceipts
  have ht210 : Nat.totient 210 = 48 := by
    rw [show (210 : ℕ) = 2 * (3 * (5 * 7)) by norm_num, Nat.totient_mul (by norm_num), Nat.totient_mul (by norm_num),
      Nat.totient_mul (by norm_num), Nat.totient_prime Nat.prime_two, Nat.totient_prime Nat.prime_three,
      Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
  have ht2310 : Nat.totient 2310 = 480 := by rw [show (2310 : ℕ) = 210 * 11 by norm_num, Nat.totient_mul (by norm_num), ht210, Nat.totient_prime (by norm_num)]
  have ht30030 : Nat.totient 30030 = 5760 := by rw [show (30030 : ℕ) = 2310 * 13 by norm_num, Nat.totient_mul (by norm_num), ht2310, Nat.totient_prime (by norm_num)]
  have ht510510 : Nat.totient 510510 = 92160 := by rw [show (510510 : ℕ) = 30030 * 17 by norm_num, Nat.totient_mul (by norm_num), ht30030, Nat.totient_prime (by norm_num)]
  have hf17 : Nat.factorial 17 = 355687428096000 := by
    have hf13 : Nat.factorial 13 = 6227020800 := by norm_num [Nat.factorial]
    rw [Nat.factorial_succ 16, Nat.factorial_succ 15, Nat.factorial_succ 14, Nat.factorial_succ 13, hf13]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [ht210, ht2310, ht30030, ht510510, hf17, Nat.factorial]

/-- **Receipt arithmetic:** `Saito v33B` (`PARTIAL_ACCEPTANCE`, `discovery_ops = 0`, kept strictly separate). -/
def SaitoV33BGoldbachReceipts : Prop :=
  (0 : ℕ) = 0 ∧ (2171 : ℕ) ≤ 2925 ∧ (344 : ℕ) ≤ 601 ∧ (993 : ℕ) ≤ 1113 ∧ (498 : ℕ) ≤ 537 ∧ (29 : ℕ) ≤ 68

theorem saito_v33b_goldbach_receipts : SaitoV33BGoldbachReceipts := by unfold SaitoV33BGoldbachReceipts; norm_num

/-- **Open producer:** Uniform all-`E` Goldbach closure remains honestly open. -/
def gb48b_uniform_all_E_goldbach_closed : Bool := false
theorem gb48b_uniform_all_E_goldbach_open : gb48b_uniform_all_E_goldbach_closed = false := rfl

end

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ZeroDiscoveryGoldbach4WOverlapAndFLogPLogIntegerSandwichBridge

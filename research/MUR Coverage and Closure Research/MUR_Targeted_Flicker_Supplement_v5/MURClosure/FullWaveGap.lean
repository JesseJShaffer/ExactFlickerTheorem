import MURClosure.FullPvenLedger
import FlickerWaveform.WaveSegmentDefinition
import FlickerWaveform.FactorialPrimorial_Anchor_Lighthouse
import Goldbach.Research.ForwardBitmapStepping

/-!
# Full physical wave gaps and paired MUR blockage

The carrier is the existing native waveGridFinset W q = [q*W,(q+1)*W).
Both width and quotient are retained.  The native raster reads every prime
in that physical interval, including the lower prime prefix when present.

A primal blocked wave has no prime address.  A MUR blocked wave has no
native paired winner for the fixed target.  Their meanings are distinct.
The paired loss identity applies to waves inside the native lower frame.

Open prime-gap endpoints are excluded.  A full wave fits only when its
actual grid alignment fits; a gap-width threshold alone does not identify
the first such event.
-/

set_option autoImplicit false

namespace FiveUP.MUR.ReciprocalCofactor

open scoped BigOperators
open ExactFlickerTheorem.Topologies.CoordinateGridTopology (waveGridFinset)
open ExactFlickerTheorem.Goldbach.Research.FlickerFTDMTransmission (frameWinners)
open ExactFlickerTheorem.PrimePulseGenerator.FactorialPrimorialGeneratorSource
  (IsNextPrimeAboveCutoff)

/-- The native FTDM prime bank on the entire physical wave. Zero and one are
outside the prime raster; no prime seed or unit residue is discarded. -/
def fullWavePrimeBank (A W q : ℕ) : Finset ℕ :=
  nativeRasterPrimeBank A (max 2 (q * W)) ((q + 1) * W - 1) (le_max_left _ _)

/-- Native paired winners whose first physical address lies in this wave. -/
def fullWaveFrameWinners (A E W q : ℕ) : Finset ℕ :=
  (fullWavePrimeBank A W q).filter (fun a => a ∈ frameWinners A E)

/-- The complete physical wave has no prime address. -/
def PrimalFullWaveBlocked (A W q : ℕ) : Prop :=
  fullWavePrimeBank A W q = ∅

/-- The fixed-target MUR read has no native winner in this physical wave. -/
def MURFullWaveBlocked (A E W q : ℕ) : Prop :=
  fullWaveFrameWinners A E W q = ∅

/-- Full-wave placement inside an open interval retains both excluded endpoints. -/
def FullWaveFitsOpenGap (W q P Q : ℕ) : Prop :=
  waveGridFinset W q ⊆ Finset.Ioo P Q

/-- A first blocked wave is indexed from an explicit starting quotient. -/
def IsFirstPrimalBlockedWaveFrom (A W q₀ q : ℕ) : Prop :=
  IsLeast {j | q₀ ≤ j ∧ PrimalFullWaveBlocked A W j} q

theorem mem_fullWavePrimeBank {A W q n : ℕ} (hW : 0 < W) :
    n ∈ fullWavePrimeBank A W q ↔
      q * W ≤ n ∧ n < (q + 1) * W ∧ n.Prime := by
  rw [fullWavePrimeBank, mem_nativeRasterPrimeBank]
  have hEnd : 1 ≤ (q + 1) * W := by nlinarith
  have hPred : (q + 1) * W - 1 + 1 = (q + 1) * W :=
    Nat.sub_add_cancel hEnd
  constructor
  · rintro ⟨hlo, hhi, hp⟩
    exact ⟨(le_max_right _ _).trans hlo, by linarith, hp⟩
  · rintro ⟨hlo, hhi, hp⟩
    exact ⟨max_le hp.two_le hlo, Nat.le_sub_of_add_le (by linarith), hp⟩

/-- The raster prime bank is exactly the prime filter of the native whole-wave carrier. -/
theorem fullWavePrimeBank_eq_prime_filter (A W q : ℕ) (hW : 0 < W) :
    fullWavePrimeBank A W q = (waveGridFinset W q).filter Nat.Prime := by
  ext n
  rw [mem_fullWavePrimeBank hW]
  simp only [waveGridFinset, Finset.mem_filter, Finset.mem_Ico]
  tauto

theorem card_fullWaveGrid (W q : ℕ) :
    (waveGridFinset W q).card = W := by
  simp [waveGridFinset, Nat.card_Ico, Nat.add_mul]

theorem fullWaveGrid_nonempty {W q : ℕ} (hW : 0 < W) :
    (waveGridFinset W q).Nonempty := by
  apply Finset.card_pos.mp
  rw [card_fullWaveGrid]
  exact hW

/-- Exact prime supply in one full wave, including the wave-zero prime prefix. -/
theorem card_fullWavePrimeBank (A W q : ℕ) :
    (fullWavePrimeBank A W q).card =
      Nat.primeCounting ((q + 1) * W - 1) -
        Nat.primeCounting (max 2 (q * W) - 1) :=
  card_nativeRasterPrimeBank A _ _ _

theorem fullWavePrimeBank_nonempty_iff (A W q : ℕ) :
    (fullWavePrimeBank A W q).Nonempty ↔
      Nat.primeCounting (max 2 (q * W) - 1) <
        Nat.primeCounting ((q + 1) * W - 1) := by
  rw [← Finset.card_pos, card_fullWavePrimeBank, Nat.sub_pos_iff_lt]

theorem primalFullWaveBlocked_iff (A W q : ℕ) (hW : 0 < W) :
    PrimalFullWaveBlocked A W q ↔
      ∀ n ∈ waveGridFinset W q, ¬ n.Prime := by
  rw [PrimalFullWaveBlocked, fullWavePrimeBank_eq_prime_filter A W q hW]
  constructor
  · intro h n hn hp
    have hm : n ∈ (waveGridFinset W q).filter Nat.Prime :=
      Finset.mem_filter.mpr ⟨hn, hp⟩
    rw [h] at hm
    exact Finset.notMem_empty n hm
  · intro h
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro n hn
    obtain ⟨hnW, hp⟩ := Finset.mem_filter.mp hn
    exact h n hnW hp

/-- Nonprime slots are counted explicitly; below two they are not called proper composites. -/
theorem fullWave_prime_nonprime_balance (A W q : ℕ) (hW : 0 < W) :
    (fullWavePrimeBank A W q).card +
      ((waveGridFinset W q).filter (fun n => ¬ n.Prime)).card = W := by
  rw [fullWavePrimeBank_eq_prime_filter A W q hW,
    Finset.card_filter_add_card_filter_not, card_fullWaveGrid]

theorem primalFullWaveBlocked_iff_nonprime_coverage (A W q : ℕ) (hW : 0 < W) :
    PrimalFullWaveBlocked A W q ↔
      ((waveGridFinset W q).filter (fun n => ¬ n.Prime)).card = W := by
  have h := fullWave_prime_nonprime_balance A W q hW
  change fullWavePrimeBank A W q = ∅ ↔ _
  rw [← Finset.card_eq_zero]
  constructor <;> intro h' <;> linarith

theorem primal_blocked_implies_mur_blocked {A E W q : ℕ}
    (h : PrimalFullWaveBlocked A W q) : MURFullWaveBlocked A E W q := by
  change (fullWavePrimeBank A W q).filter (fun a => a ∈ frameWinners A E) = ∅
  rw [h]
  exact Finset.filter_empty _

/-- Exact all-rank reflected loss ledger on a full wave inside the native lower frame. -/
theorem fullWave_fullPven_balance
    (A E W q : ℕ) (hA : 0 < A)
    (hFrame : (q + 1) * W - 1 ≤ E / 2) :
    (fullWaveFrameWinners A E W q).card +
      ∑ p ∈ fullPvenOwnerPrimes (E - max 2 (q * W)),
        (alignedOwnedPvenCofactors E (fullWavePrimeBank A W q)
          (E - ((q + 1) * W - 1)) (E - max 2 (q * W)) p).card =
      (fullWavePrimeBank A W q).card := by
  exact native_fullPven_cofactor_balance (fullWavePrimeBank A W q)
    (E - ((q + 1) * W - 1)) (E - max 2 (q * W)) hA
    (by
      intro a ha
      obtain ⟨_, hhi, hp⟩ := (mem_nativeRasterPrimeBank (le_max_left 2 (q * W))).mp ha
      exact ⟨hp, hhi.trans hFrame⟩)
    (by
      intro a ha
      obtain ⟨hlo, hhi, _⟩ := (mem_nativeRasterPrimeBank (le_max_left 2 (q * W))).mp ha
      exact ⟨Nat.sub_le_sub_left hhi E, Nat.sub_le_sub_left hlo E⟩)

/-- Paired blockage means that actual reflected owner rows exhaust this wave's prime bank. -/
theorem murFullWaveBlocked_iff_full_loss_coverage
    (A E W q : ℕ) (hA : 0 < A)
    (hFrame : (q + 1) * W - 1 ≤ E / 2) :
    MURFullWaveBlocked A E W q ↔
      (∑ p ∈ fullPvenOwnerPrimes (E - max 2 (q * W)),
        (alignedOwnedPvenCofactors E (fullWavePrimeBank A W q)
          (E - ((q + 1) * W - 1)) (E - max 2 (q * W)) p).card) =
        (fullWavePrimeBank A W q).card := by
  have h := fullWave_fullPven_balance A E W q hA hFrame
  change fullWaveFrameWinners A E W q = ∅ ↔ _
  rw [← Finset.card_eq_zero]
  constructor <;> intro h' <;> linarith

/-- A paired winner exists precisely when the full reflected losses leave a strict remainder. -/
theorem fullWaveFrameWinners_nonempty_iff
    (A E W q : ℕ) (hA : 0 < A)
    (hFrame : (q + 1) * W - 1 ≤ E / 2) :
    (fullWaveFrameWinners A E W q).Nonempty ↔
      (∑ p ∈ fullPvenOwnerPrimes (E - max 2 (q * W)),
        (alignedOwnedPvenCofactors E (fullWavePrimeBank A W q)
          (E - ((q + 1) * W - 1)) (E - max 2 (q * W)) p).card) <
        (fullWavePrimeBank A W q).card := by
  have h := fullWave_fullPven_balance A E W q hA hFrame
  rw [← Finset.card_pos]
  constructor <;> intro h' <;> linarith

/-- Whole-wave membership determines the quotient, not merely the residue slot. -/
theorem mem_fullWaveGrid_iff_div {W q n : ℕ} (hW : 0 < W) :
    n ∈ waveGridFinset W q ↔ n / W = q := by
  simp only [waveGridFinset, Finset.mem_Ico]
  constructor
  · rintro ⟨hlo, hhi⟩
    have hl : q ≤ n / W := (Nat.le_div_iff_mul_le hW).mpr hlo
    have hh : n / W < q + 1 := (Nat.div_lt_iff_lt_mul hW).mpr hhi
    linarith
  · intro h
    constructor
    · apply (Nat.le_div_iff_mul_le hW).mp
      rw [h]
    · apply (Nat.div_lt_iff_lt_mul hW).mp
      rw [h]
      exact Nat.lt_succ_self q

/-- Consecutive blocked waves are exactly a prime-free physical interval. -/
theorem consecutive_primal_blocked_iff_prime_free
    (A W q₀ K : ℕ) (hW : 0 < W) :
    (∀ q ∈ Finset.Ico q₀ (q₀ + K), PrimalFullWaveBlocked A W q) ↔
      ∀ n ∈ Finset.Ico (q₀ * W) ((q₀ + K) * W), ¬ n.Prime := by
  constructor
  · intro h n hn
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hn
    have hq : n / W ∈ Finset.Ico q₀ (q₀ + K) :=
      Finset.mem_Ico.mpr
        ⟨(Nat.le_div_iff_mul_le hW).mpr hlo, (Nat.div_lt_iff_lt_mul hW).mpr hhi⟩
    exact (primalFullWaveBlocked_iff A W (n / W) hW).mp (h _ hq) n
      ((mem_fullWaveGrid_iff_div hW).mpr rfl)
  · intro h q hq
    apply (primalFullWaveBlocked_iff A W q hW).mpr
    intro n hn
    obtain ⟨hqlo, hqhi⟩ := Finset.mem_Ico.mp hq
    obtain ⟨hnlo, hnhi⟩ := Finset.mem_Ico.mp hn
    exact h n (Finset.mem_Ico.mpr
      ⟨(Nat.mul_le_mul_right W hqlo).trans hnlo,
        hnhi.trans_le (Nat.mul_le_mul_right W (Nat.succ_le_of_lt hqhi))⟩)

/-- Above the two boundary, prime-free consecutive waves consist entirely of proper composites. -/
theorem consecutive_primal_blocked_proper_composites
    (A W q₀ K : ℕ) (hW : 0 < W) (hlo : 2 ≤ q₀ * W)
    (h : ∀ q ∈ Finset.Ico q₀ (q₀ + K), PrimalFullWaveBlocked A W q) :
    ∀ n ∈ Finset.Ico (q₀ * W) ((q₀ + K) * W), 2 ≤ n ∧ ¬ n.Prime := by
  intro n hn
  exact ⟨hlo.trans (Finset.mem_Ico.mp hn).1,
    (consecutive_primal_blocked_iff_prime_free A W q₀ K hW).mp h n hn⟩

/-- A half-open full wave lies in an open gap exactly when both grid edges fit. -/
theorem fullWaveFitsOpenGap_iff {W q P Q : ℕ} (hW : 0 < W) :
    FullWaveFitsOpenGap W q P Q ↔ P < q * W ∧ (q + 1) * W ≤ Q := by
  have hEnd : 1 ≤ (q + 1) * W := by nlinarith
  have hPred : (q + 1) * W - 1 + 1 = (q + 1) * W := Nat.sub_add_cancel hEnd
  constructor
  · intro h
    have hfirst : q * W ∈ waveGridFinset W q :=
      Finset.mem_Ico.mpr ⟨le_rfl, by nlinarith⟩
    have hlast : (q + 1) * W - 1 ∈ waveGridFinset W q :=
      Finset.mem_Ico.mpr
        ⟨Nat.le_sub_of_add_le (by nlinarith), by linarith⟩
    exact ⟨(Finset.mem_Ioo.mp (h hfirst)).1, by
      have hh := (Finset.mem_Ioo.mp (h hlast)).2
      linarith⟩
  · rintro ⟨hlo, hhi⟩ n hn
    obtain ⟨hnlo, hnhi⟩ := Finset.mem_Ico.mp hn
    exact Finset.mem_Ioo.mpr ⟨hlo.trans_le hnlo, hnhi.trans_le hhi⟩

/-- The earliest admissible starting quotient is floor(P/W)+1. -/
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

/-- Ceiling placement uses P+1 because the left endpoint of the prime gap is excluded. -/
theorem ceilDiv_successor_eq_next_quotient (P W : ℕ) (hW : 0 < W) :
    ceilDiv (P + 1) W = P / W + 1 := by
  apply le_antisymm
  · apply (ceilDiv_le_iff hW).mpr
    exact Nat.succ_le_of_lt ((strict_lower_bound_iff hW).mp le_rfl)
  · apply (strict_lower_bound_iff hW).mpr
    exact Nat.lt_of_succ_le ((ceilDiv_le_iff hW).mp le_rfl)

/-- Exact ceiling alignment criterion for an ordinary open gap. -/
theorem exists_fullWaveFitsOpenGap_iff_ceiling (W P Q : ℕ) (hW : 0 < W) :
    (∃ q, FullWaveFitsOpenGap W q P Q) ↔
      (ceilDiv (P + 1) W + 1) * W ≤ Q := by
  rw [ceilDiv_successor_eq_next_quotient P W hW]
  simpa only [Nat.add_assoc, Nat.reduceAdd] using exists_fullWaveFitsOpenGap_iff W P Q hW

/-- Phase-sensitive endpoint-gap threshold: the left endpoint residue changes the required span. -/
theorem exists_fullWaveFitsOpenGap_iff_remainder
    (W P Q : ℕ) (hW : 0 < W) (hPQ : P ≤ Q) :
    (∃ q, FullWaveFitsOpenGap W q P Q) ↔ 2 * W - P % W ≤ Q - P := by
  rw [exists_fullWaveFitsOpenGap_iff W P Q hW]
  have hmod : P % W < W := Nat.mod_lt P hW
  have hdiv : W * (P / W) + P % W = P := Nat.div_add_mod P W
  have hsub : 2 * W - P % W + P % W = 2 * W :=
    Nat.sub_add_cancel (by linarith)
  have heq : (P / W + 2) * W = P + (2 * W - P % W) := by nlinarith
  rw [heq, Nat.le_sub_iff_add_le hPQ]
  exact ⟨fun h => by simpa only [Nat.add_comm] using h,
    fun h => by simpa only [Nat.add_comm] using h⟩

/-- W integer slots require at least W+1 between excluded gap endpoints. -/
theorem fullWaveFitsOpenGap_requires_width_gt {W q P Q : ℕ}
    (hW : 0 < W) (h : FullWaveFitsOpenGap W q P Q) : W < Q - P := by
  obtain ⟨hlo, hhi⟩ := (fullWaveFitsOpenGap_iff hW).mp h
  have hPQ : P ≤ Q := by nlinarith
  have hg := (exists_fullWaveFitsOpenGap_iff_remainder W P Q hW hPQ).mp ⟨q, h⟩
  have hm : P % W < W := Nat.mod_lt P hW
  have hs : 2 * W - P % W + P % W = 2 * W := Nat.sub_add_cancel (by linarith)
  linarith

/-- A gap of endpoint width at least 2W always contains a whole aligned wave.
Equivalently, at least 2W-1 interior integers suffice without a phase premise. -/
theorem fullWaveFitsOpenGap_of_double_width
    (W P Q : ℕ) (hW : 0 < W) (hPQ : P ≤ Q) (hwidth : 2 * W ≤ Q - P) :
    ∃ q, FullWaveFitsOpenGap W q P Q := by
  apply (exists_fullWaveFitsOpenGap_iff_remainder W P Q hW hPQ).mpr
  exact (Nat.sub_le _ _).trans hwidth

/-- A complete wave inside a certified gap before the next prime is primal blocked. -/
theorem primalFullWaveBlocked_of_prime_gap {A W q P Q : ℕ}
    (hW : 0 < W) (hNext : IsNextPrimeAboveCutoff P Q)
    (hFit : FullWaveFitsOpenGap W q P Q) : PrimalFullWaveBlocked A W q := by
  apply (primalFullWaveBlocked_iff A W q hW).mpr
  intro n hn
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ioo.mp (hFit hn)
  exact hNext.2.2 n hlo hhi

theorem blocked_fullWave_exists_of_long_prime_gap
    (A W P Q : ℕ) (hW : 0 < W) (hNext : IsNextPrimeAboveCutoff P Q)
    (hwidth : 2 * W ≤ Q - P) :
    ∃ q, FullWaveFitsOpenGap W q P Q ∧ PrimalFullWaveBlocked A W q := by
  obtain ⟨q, hq⟩ := fullWaveFitsOpenGap_of_double_width W P Q hW hNext.2.1.le hwidth
  exact ⟨q, hq, primalFullWaveBlocked_of_prime_gap hW hNext hq⟩

/-- The native factorial corridor contains a blocked full wave after any prescribed quotient. -/
theorem exists_primalBlockedWave_after (A W q₀ : ℕ) (hW : 0 < W) :
    ∃ q, q₀ ≤ q ∧ PrimalFullWaveBlocked A W q := by
  let N := 2 * W + q₀ * W + 2
  let B := ExactFlickerTheorem.FlickerWaveform.FactorialPrimorial_Anchor_Lighthouse.factorialLighthouse N
  have hN : 1 ≤ N := by dsimp only [N]; nlinarith
  have hFact : 1 ≤ B ∧ ∀ k : ℕ, 1 ≤ k → k ≤ N → k ∣ B :=
    ExactFlickerTheorem.PrimePulseGenerator.FactorialPrimorialGeneratorSource.factorialExec_pos_and_dvd N
  have hNB : N ≤ B := Nat.le_of_dvd hFact.1 (hFact.2 N hN le_rfl)
  have hBase : q₀ * W ≤ B := by dsimp only [N] at hNB; nlinarith
  have hWidth : 2 * W ≤ (B + N + 1) - (B + 1) := by
    rw [show B + N + 1 = (B + 1) + N by ring, Nat.add_sub_cancel_left]
    dsimp only [N]
    nlinarith
  obtain ⟨q, hFit⟩ := fullWaveFitsOpenGap_of_double_width W (B + 1) (B + N + 1)
    hW (by linarith) hWidth
  have hStart := ((fullWaveFitsOpenGap_iff hW).mp hFit).1
  refine ⟨q, ?_, ?_⟩
  · by_contra h
    have hqle : q ≤ q₀ := (lt_of_not_ge h).le
    have hmul := Nat.mul_le_mul_right W hqle
    linarith
  · apply (primalFullWaveBlocked_iff A W q hW).mpr
    intro n hn
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioo.mp (hFit hn)
    have hBn : B ≤ n := by linarith
    have hsub : n - B + B = n := Nat.sub_add_cancel hBn
    have hComposite : ¬ (B + (n - B)).Prime :=
      (ExactFlickerTheorem.FlickerWaveform.FactorialPrimorial_Anchor_Lighthouse.lighthouse_dipole_prime_free_corridor
        (N := N) (k := n - B) (by linarith) (by linarith)).1
    simpa only [Nat.add_sub_of_le hBn] using hComposite

/-- Once some blocked quotient exists, its least quotient is well defined. -/
theorem exists_first_primalBlockedWaveFrom_of_witness (A W q₀ : ℕ)
    (h : ∃ q, q₀ ≤ q ∧ PrimalFullWaveBlocked A W q) :
    ∃ q, IsFirstPrimalBlockedWaveFrom A W q₀ q := by
  classical
  exact ⟨Nat.find h, Nat.find_spec h, fun j hj => Nat.find_min' h hj⟩

/-- Every positive-width grid has a first primal blocked wave from any chosen starting quotient. -/
theorem exists_first_primalBlockedWaveFrom (A W q₀ : ℕ) (hW : 0 < W) :
    ∃ q, IsFirstPrimalBlockedWaveFrom A W q₀ q :=
  exists_first_primalBlockedWaveFrom_of_witness A W q₀ (exists_primalBlockedWave_after A W q₀ hW)

/-- Before the first primal blocked wave every whole wave has a prime;
this statement supplies no paired winner for a different fixed target. -/
theorem primeBank_nonempty_before_first_blocked {A W q₀ q j : ℕ}
    (hfirst : IsFirstPrimalBlockedWaveFrom A W q₀ q)
    (hj₀ : q₀ ≤ j) (hjq : j < q) : (fullWavePrimeBank A W j).Nonempty := by
  apply Finset.nonempty_iff_ne_empty.mpr
  intro hempty
  exact hjq.not_ge (hfirst.2 ⟨hj₀, hempty⟩)

/-- The native first gap reaching width ten is 113..127, but its phase admits no full width-ten wave. -/
theorem native_first_length_gap_not_full_wave :
    IsLeast {P | ExactFlickerTheorem.Goldbach.Research.ForwardBitmapStepping.gapReaches 10 P} 113 ∧
      IsNextPrimeAboveCutoff 113 127 ∧
      ¬ ∃ q, FullWaveFitsOpenGap 10 q 113 127 := by
  refine ⟨ExactFlickerTheorem.Goldbach.Research.ForwardBitmapStepping.first_gap_reaching_ten,
    ?_, ?_⟩
  · refine ⟨by norm_num, by norm_num, ?_⟩
    intro n hlo hhi hp
    interval_cases n <;> norm_num at hp
  · rw [exists_fullWaveFitsOpenGap_iff 10 113 127 (by norm_num)]
    norm_num

/-- Paired full-wave blockage can occur while that full physical wave still has primes. -/
theorem mur_full_wave_blockage_need_not_be_primal :
    MURFullWaveBlocked 1 46 6 1 ∧ ¬ PrimalFullWaveBlocked 1 6 1 := by
  constructor
  · apply Finset.eq_empty_iff_forall_notMem.mpr
    intro n hn
    obtain ⟨hnBank, hnFrame⟩ := Finset.mem_filter.mp hn
    obtain ⟨hlo, hhi, hp⟩ := (mem_fullWavePrimeBank (by norm_num : 0 < 6)).mp hnBank
    have hrefPrime :=
      (ExactFlickerTheorem.Goldbach.Research.ForwardBitmapStepping.mem_frameWinners
        (by norm_num : 0 < (1 : ℕ))).mp hnFrame |>.2.2
    norm_num at hlo hhi
    interval_cases n <;> norm_num at hp <;> norm_num at hrefPrime
  · intro h
    have hseven : 7 ∈ fullWavePrimeBank 1 6 1 :=
      (mem_fullWavePrimeBank (by norm_num : 0 < 6)).mpr (by norm_num)
    rw [h] at hseven
    exact Finset.notMem_empty 7 hseven

end FiveUP.MUR.ReciprocalCofactor


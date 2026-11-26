import Goldbach.Research.ForwardBitmapStepping
import Goldbach.Research.PvenChannelPartition
import Goldbach.Research.PrimorialContinuation
import Goldbach.Research.PairedContinuation.CayleyPeanoPromotion
import FlickerWaveform.Evolution.PnPlusOneFlickerEvolution
import LimitsAndBounds.PrimeProgressionPnPlusOneRules
import Mathlib.NumberTheory.PrimeCounting

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.UpperRasterPromotionAndFrameTransport

open scoped BigOperators
open ExactFlickerTheorem.FlickerWaveform.Evolution.PnPlusOneFlickerEvolution
  (PnPlusOneEvolutionStep)
open ExactFlickerTheorem.PrimePulseGenerator.FactorialPrimorialGeneratorSource
  (primorialUpTo primorialUpTo_pos prime_dvd_primorialUpTo_iff
   exists_unique_nextPrimeAboveCutoff IsNextPrimeAboveCutoff)
open ExactFlickerTheorem.LimitsAndBounds.PrimeProgressionPnPlusOneRules
  (exists_boundedNextPrimeClamp)
open ExactFlickerTheorem.Goldbach.Research.FlickerFTDMTransmission (frameWinners)
open ExactFlickerTheorem.Goldbach.Research.ForwardBitmapStepping (mem_frameWinners)
open ExactFlickerTheorem.Goldbach.Research.PairedFTDMWave (firstPulseOwner_eq)
open ExactFlickerTheorem.Goldbach.Research.PrimorialContinuation
  (finalPrimeCofactors finalOwner_composite_iff)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation
  (earlierOwnersClear earlierOwnersClear_iff prime_at_square_stop)

attribute [local instance 10] Classical.propDecidable

/-!
# `G2.45b` — Pure-`ℕ` Upper-Raster LPF Promotion Ledger, Square-Horizon Capacity, Credit Telescoping & Decoupled Frame Transport

Strictly pure discrete `ℕ` (`LAW-4` & `LAW-5` clean: zero `ℝ`/`ℂ`/`Analysis` imports, zero
prohibited tactics or kernel limit overrides, preserving all 8 ExactFlickerTheorem invariants):
1. **Exact All-Rank Strict Upper-Bank LPF Balance (`MUR v5 UpperRasterMUR`):**
   On `murUpperPrimeBank M := [M + 1, 2 * M - 3] ∩ ℙ` (`M ≥ 3`), every composite reflection
   `2 * M - g` belongs to a unique `LPF` owner `p ≤ √(M - 1)` with `¬ (p ∣ 2 * M)` (seed absence
   and resonant extinction proved automatically, arbitrary cofactor rank retained):
   `|frameWinners A (2*M) ∩ (< M)| + ∑_{p^2 ≤ M-1, p ∤ 2M} |alignedUpperOwnerRow M p| = π(2M-3) - π(M)`.
2. **Canonical Square-Horizon Final Source & Reciprocal Capacity (`MUR v5 SquareHorizonStage` + `LastSourceCapacity` + `PromotionOwnerLedger`):**
   Constructs `s : PnPlusOneEvolutionStep` internally for every `M ≥ 26` (`q^2 ≤ M - 1 < r^2`
   and `r^2 < q^3` via `exists_boundedNextPrimeClamp`), isolates the exact earlier-clear candidate
   balance, proves the guarded reciprocal prime-cofactor capacity
   `K_q(M) = if q ∣ 2M then 0 else π(⌊(M-1)/q⌋) - π(q-1)` (`≤ 1` before `q * r`), and discharges
   a strict native off-midpoint winner from `B_<q + K_q(M) < π(2M-3) - π(M)`.
3. **Exact Headroom-Adjusted Credit Telescoping (`MUR v5 CreditBankGrowth`):**
   Exact natural-number headroom conservation `min b (n - d) + (d - (n - b)) = min b n` (`d ≤ n`)
   and finite-path admission telescoping over any owner bank.
4. **Pure-`ℕ` Decoupled Upper-Donor Frame Transport (`MUR v5 MURFrameTransport`, ZERO `ℝ`!):**
   Exact `Retained / Removed / Newborn` finite-set partition for arbitrary `M ↦ M + d` (`d ≥ 0`),
   exact `Nat.primeCounting` cardinality balance, injective radius transport `ρ ↦ ρ - d`, reflected
   shift `a ↦ a + 2 * d`, exact quotient/remainder carry at EVERY `q > 0`, and shifted-winner iff!
-/

-- ============================================================================
-- Section 1: Pure `Nat.primeCounting` Interval Bridges & Strict Upper-Bank LPF Balance
-- ============================================================================

/-- Native interval prime bank `[lo, hi] ∩ ℙ` purely on `Finset ℕ`. -/
noncomputable def primeIntervalFinset (lo hi : ℕ) : Finset ℕ :=
  (Finset.Icc lo hi).filter Nat.Prime

/-- Strict upper MUR prime bank `(M, 2 * M - 3] ∩ ℙ = [M + 1, 2 * M - 3] ∩ ℙ`. -/
noncomputable def murUpperPrimeBank (M : ℕ) : Finset ℕ :=
  primeIntervalFinset (M + 1) (2 * M - 3)

/-- Complete all-rank LPF owner primes through `⌊√U⌋`. -/
noncomputable def fullOwnerPrimes (U : ℕ) : Finset ℕ :=
  (Finset.Icc 2 U).filter (fun p => p.Prime ∧ p * p ≤ U)

/-- Strict upper prime donors whose composite reflection has least prime factor `p`. -/
noncomputable def alignedUpperOwnerRow (E : ℕ) (D : Finset ℕ) (p : ℕ) : Finset ℕ :=
  D.filter (fun g => ¬ (E - g).Prime ∧ (E - g).minFac = p)

theorem mem_primeIntervalFinset {lo hi g : ℕ} :
    g ∈ primeIntervalFinset lo hi ↔ lo ≤ g ∧ g ≤ hi ∧ g.Prime := by
  simp only [primeIntervalFinset, Finset.mem_filter, Finset.mem_Icc]
  tauto

theorem card_primeIntervalFinset (lo hi : ℕ) (hlo : 1 ≤ lo) :
    (primeIntervalFinset lo hi).card = Nat.primeCounting hi - Nat.primeCounting (lo - 1) := by
  by_cases hord : lo - 1 ≤ hi
  · have hEq : primeIntervalFinset lo hi = Nat.primesLE hi \ Nat.primesLE (lo - 1) := by
      ext g
      simp only [mem_primeIntervalFinset, Finset.mem_sdiff, Nat.mem_primesLE]
      constructor
      · rintro ⟨hlg, hgh, hp⟩
        exact ⟨⟨hgh, hp⟩, fun ⟨hle, _⟩ => by lia⟩
      · rintro ⟨⟨hgh, hp⟩, hnot⟩
        refine ⟨?_, hgh, hp⟩
        by_contra hlt
        exact hnot ⟨by lia, hp⟩
    rw [hEq, Finset.card_sdiff_of_subset (Nat.primesLE_mono hord),
      Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting]
  · have hhi_lt : hi < lo := by lia
    have hEq : primeIntervalFinset lo hi = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro g hg
      obtain ⟨h1, h2, _⟩ := mem_primeIntervalFinset.mp hg
      lia
    have hcnt : Nat.primeCounting hi ≤ Nat.primeCounting (lo - 1) :=
      Nat.monotone_primeCounting (Nat.le_of_not_ge hord)
    rw [hEq, Finset.card_empty, Nat.sub_eq_zero_of_le hcnt]

theorem mem_murUpperPrimeBank {M g : ℕ} :
    g ∈ murUpperPrimeBank M ↔ M < g ∧ g ≤ 2 * M - 3 ∧ g.Prime := by
  rw [murUpperPrimeBank, mem_primeIntervalFinset, Nat.add_one_le_iff]

theorem card_murUpperPrimeBank (M : ℕ) :
    (murUpperPrimeBank M).card = Nat.primeCounting (2 * M - 3) - Nat.primeCounting M := by
  rw [murUpperPrimeBank, card_primeIntervalFinset (M + 1) (2 * M - 3) (Nat.succ_pos M),
    Nat.add_sub_cancel]

theorem mem_fullOwnerPrimes {U p : ℕ} :
    p ∈ fullOwnerPrimes U ↔ p.Prime ∧ p * p ≤ U := by
  simp only [fullOwnerPrimes, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨_, hp, hsq⟩; exact ⟨hp, hsq⟩
  · rintro ⟨hp, hsq⟩
    have hp1 : p ≤ p * p := Nat.le_mul_self p
    exact ⟨⟨hp.two_le, hp1.trans hsq⟩, hp, hsq⟩

theorem upperRaster_owner_seed_absent {M p : ℕ} (hp : p ∈ fullOwnerPrimes (M - 1)) :
    p ∉ murUpperPrimeBank M := by
  intro hpD
  obtain ⟨hpP, hsq⟩ := mem_fullOwnerPrimes.mp hp
  obtain ⟨hMp, _, _⟩ := mem_murUpperPrimeBank.mp hpD
  have hle : p * p ≤ M - 1 := hsq
  have hM1 : M - 1 < M := Nat.sub_lt (by have := hpP.two_le; lia) Nat.one_pos
  have hp_lt_pp : p < p * p := by nlinarith [hpP.two_le]
  lia

theorem upperRaster_reflection_eq_frameWinners (A M : ℕ) (hA : 0 < A) (hM : 3 ≤ M) :
    ((murUpperPrimeBank M).filter (fun g => (2 * M - g).Prime)).image (fun g => 2 * M - g) =
      (frameWinners A (2 * M)).filter (fun a => a < M) := by
  ext a
  simp only [Finset.mem_image, Finset.mem_filter, mem_murUpperPrimeBank]
  constructor
  · rintro ⟨g, ⟨⟨hMg, hgU, hgP⟩, haP⟩, rfl⟩
    have hg2M : g ≤ 2 * M := hgU.trans (Nat.sub_le (2 * M) 3)
    have hhalf : 2 * M - g ≤ 2 * M / 2 := by
      rw [Nat.mul_div_cancel_left M (by norm_num : 0 < 2)]
      lia
    have href : 2 * M - (2 * M - g) = g := Nat.sub_sub_self hg2M
    exact ⟨(mem_frameWinners hA).mpr ⟨⟨haP.two_le, hhalf⟩, haP, by rwa [href]⟩, by lia⟩
  · rintro ⟨haW, haM⟩
    obtain ⟨⟨ha2, _⟩, haP, hrefP⟩ := (mem_frameWinners hA).mp haW
    have ha3 : 3 ≤ a := by
      by_contra hlt
      have haeq : a = 2 := by lia
      have hd2 : 2 ∣ 2 * M - 2 := Nat.dvd_sub (dvd_mul_right 2 M) (dvd_refl 2)
      have hp2 : (2 * M - 2).Prime := by simpa only [haeq] using hrefP
      have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp2).mp hd2
      lia
    have ha2M : a ≤ 2 * M := by lia
    have href : 2 * M - (2 * M - a) = a := Nat.sub_sub_self ha2M
    refine ⟨2 * M - a, ⟨⟨by lia, Nat.sub_le_sub_left ha3 (2 * M), hrefP⟩, by rwa [href]⟩, href⟩

theorem card_upperRaster_reflection_eq_strict_winners (A M : ℕ) (hA : 0 < A) (hM : 3 ≤ M) :
    ((murUpperPrimeBank M).filter (fun g => (2 * M - g).Prime)).card =
      ((frameWinners A (2 * M)).filter (fun a => a < M)).card := by
  rw [← upperRaster_reflection_eq_frameWinners A M hA hM]
  symm
  refine Finset.card_image_of_injOn fun g₁ hg₁ g₂ hg₂ heq => ?_
  have hg1 : g₁ ≤ 2 * M :=
    ((mem_murUpperPrimeBank.mp (Finset.mem_filter.mp hg₁).1).2.1).trans (Nat.sub_le _ _)
  have hg2 : g₂ ≤ 2 * M :=
    ((mem_murUpperPrimeBank.mp (Finset.mem_filter.mp hg₂).1).2.1).trans (Nat.sub_le _ _)
  have hsub := congrArg (fun n => 2 * M - n) heq
  simpa only [Nat.sub_sub_self hg1, Nat.sub_sub_self hg2] using hsub

theorem alignedUpperOwnerRow_eq_empty_of_dvd (M p : ℕ) (hp : p ∈ fullOwnerPrimes (M - 1))
    (hdvd : p ∣ 2 * M) :
    alignedUpperOwnerRow (2 * M) (murUpperPrimeBank M) p = ∅ := by
  refine Finset.eq_empty_iff_forall_notMem.mpr fun g hg => ?_
  obtain ⟨hgD, hcomp, hmin⟩ := Finset.mem_filter.mp hg
  obtain ⟨hMg, hgU, hgP⟩ := mem_murUpperPrimeBank.mp hgD
  obtain ⟨hpP, _⟩ := mem_fullOwnerPrimes.mp hp
  have hp_dvd_sub : p ∣ 2 * M - g := hmin ▸ Nat.minFac_dvd (2 * M - g)
  have hg2M : g ≤ 2 * M := hgU.trans (Nat.sub_le _ _)
  have hp_dvd_g : p ∣ g := by
    have hsum : 2 * M - g + g = 2 * M := Nat.sub_add_cancel hg2M
    exact (Nat.dvd_add_right hp_dvd_sub).mp (hsum.symm ▸ hdvd)
  have heq := (Nat.prime_dvd_prime_iff_eq hpP hgP).mp hp_dvd_g
  exact absurd (heq ▸ hgD) (upperRaster_owner_seed_absent hp)

/-- **Exact Full-Rank Upper-Bank LPF Balance (`MUR v5 UpperRasterMUR`):**
    No cubic cutoff, no omitted composite ranks: every non-winner donor in `(M, 2M-3] ∩ ℙ`
    has a unique least prime factor `p ≤ √(M - 1)` with `¬ p ∣ 2 * M`. -/
theorem murUpperPrimeBank_full_lpf_balance (A M : ℕ) (hA : 0 < A) (hM : 3 ≤ M) :
    ((frameWinners A (2 * M)).filter (fun a => a < M)).card +
      ∑ p ∈ (fullOwnerPrimes (M - 1)).filter (fun p => ¬ p ∣ 2 * M),
        (alignedUpperOwnerRow (2 * M) (murUpperPrimeBank M) p).card =
      Nat.primeCounting (2 * M - 3) - Nat.primeCounting M := by
  let D := murUpperPrimeBank M
  let P_nr := (fullOwnerPrimes (M - 1)).filter (fun p => ¬ p ∣ 2 * M)
  let Bad := D.filter (fun g => ¬ (2 * M - g).Prime)
  have hmaps : Set.MapsTo (fun g => (2 * M - g).minFac) Bad P_nr := by
    intro g hg
    obtain ⟨hgD, hnp⟩ := Finset.mem_filter.mp hg
    obtain ⟨hMg, hgU, _⟩ := mem_murUpperPrimeBank.mp hgD
    have hM3 : 2 * M - 3 + 3 = 2 * M := Nat.sub_add_cancel (by lia)
    have href_pos : 0 < 2 * M - g := by lia
    have href_ge3 : 3 ≤ 2 * M - g := by lia
    have href_le : 2 * M - g ≤ M - 1 := by lia
    have hmp : (2 * M - g).minFac.Prime := Nat.minFac_prime (by lia)
    have hmsq_pow := Nat.minFac_sq_le_self href_pos hnp
    rw [sq] at hmsq_pow
    have hmsq : (2 * M - g).minFac * (2 * M - g).minFac ≤ M - 1 := hmsq_pow.trans href_le
    have hpfull : (2 * M - g).minFac ∈ fullOwnerPrimes (M - 1) :=
      mem_fullOwnerPrimes.mpr ⟨hmp, hmsq⟩
    refine Finset.mem_filter.mpr ⟨hpfull, fun hdvd => ?_⟩
    have hmem : g ∈ alignedUpperOwnerRow (2 * M) D (2 * M - g).minFac :=
      Finset.mem_filter.mpr ⟨hgD, hnp, rfl⟩
    rw [alignedUpperOwnerRow_eq_empty_of_dvd M _ hpfull hdvd] at hmem
    exact Finset.notMem_empty g hmem
  have hfiber : Bad.card = ∑ p ∈ P_nr, (alignedUpperOwnerRow (2 * M) D p).card := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun p _ => congrArg Finset.card ?_
    ext g
    simp only [Bad, alignedUpperOwnerRow, Finset.mem_filter]
    tauto
  have hsplit := Finset.card_filter_add_card_filter_not (s := D) (fun g => (2 * M - g).Prime)
  change ((murUpperPrimeBank M).filter (fun g => (2 * M - g).Prime)).card + Bad.card =
    (murUpperPrimeBank M).card at hsplit
  rw [card_murUpperPrimeBank, card_upperRaster_reflection_eq_strict_winners A M hA hM] at hsplit
  rw [← hfiber]
  exact hsplit

-- ============================================================================
-- Section 2: Square-Horizon Stage & Final-Source Reciprocal Capacity
-- ============================================================================

/-- Canonical last prime source `q ≤ √(M - 1)` for midpoint `M`. -/
def squareHorizonLastPrime (M : ℕ) : ℕ :=
  Nat.findGreatest Nat.Prime (M - 1).sqrt

theorem squareHorizonLastPrime_spec (M : ℕ) (hM : 26 ≤ M) :
    (squareHorizonLastPrime M).Prime ∧ 5 ≤ squareHorizonLastPrime M ∧
      squareHorizonLastPrime M ≤ (M - 1).sqrt ∧
      ∀ p : ℕ, p.Prime → p ^ 2 ≤ M - 1 → p ≤ squareHorizonLastPrime M := by
  have h5sqrt : 5 ≤ (M - 1).sqrt := Nat.le_sqrt.mpr (by lia)
  have h5prime : Nat.Prime 5 := by norm_num
  refine ⟨Nat.findGreatest_spec h5sqrt h5prime, Nat.le_findGreatest h5sqrt h5prime,
    Nat.findGreatest_le _, fun p hp hsq => Nat.le_findGreatest (Nat.le_sqrt'.mpr hsq) hp⟩

theorem exists_square_horizon_stage (M : ℕ) (hM : 26 ≤ M) :
    ∃ s : PnPlusOneEvolutionStep,
      s.p_next = squareHorizonLastPrime M ∧
      s.W_n = primorialUpTo (s.p_next - 1) ∧
      5 ≤ s.p_next ∧ s.p_next ^ 2 ≤ M - 1 ∧ M - 1 < s.p_after ^ 2 := by
  obtain ⟨hqprime, hq5, hqroot, hmax⟩ := squareHorizonLastPrime_spec M hM
  let q := squareHorizonLastPrime M
  obtain ⟨r, hr, _⟩ := exists_unique_nextPrimeAboveCutoff q
  have hrootr : (M - 1).sqrt < r := by
    by_contra h
    have hrq : r ≤ q := hmax r hr.1 (Nat.le_sqrt'.mp (le_of_not_gt h))
    exact hr.2.1.not_ge hrq
  have hWpos : 0 < primorialUpTo (q - 1) := primorialUpTo_pos (q - 1)
  have hWtwo : 2 ≤ primorialUpTo (q - 1) :=
    Nat.le_of_dvd hWpos ((prime_dvd_primorialUpTo_iff Nat.prime_two).mpr (by lia))
  have hnot : ¬ q ∣ primorialUpTo (q - 1) := by
    intro hd
    have hle := (prime_dvd_primorialUpTo_iff hqprime).mp hd
    lia
  have hsmall : ∀ p : ℕ, p.Prime → p ∣ primorialUpTo (q - 1) → p < q := by
    intro p hp hd
    have hle := (prime_dvd_primorialUpTo_iff hp).mp hd
    lia
  refine ⟨{ W_n := primorialUpTo (q - 1)
            p_next := q
            p_after := r
            hW_pos := hWtwo
            hp_next := hqprime
            hp_after := hr.1
            h_not_dvd := hnot
            h_primes_lt := hsmall
            h_lt := hr.2.1
            h_adj := hr.2.2 }, rfl, rfl, hq5, Nat.le_sqrt'.mp hqroot, Nat.sqrt_lt'.mp hrootr⟩

theorem native_last_source_square_lt_cube (s : PnPlusOneEvolutionStep) (hq : 5 ≤ s.p_next) :
    s.p_after ^ 2 < s.p_next ^ 3 := by
  obtain ⟨C, hC⟩ := exists_boundedNextPrimeClamp s.hp_next (by lia)
  have hlt : s.p_next < C.anchor.p_next := by simpa only [hC] using C.anchor.h_lt
  have hafter : s.p_after ≤ C.anchor.p_next := by
    by_contra h
    exact s.h_adj _ hlt (lt_of_not_ge h) C.anchor.h_next_prime
  have htwo : s.p_after < 2 * s.p_next :=
    hafter.trans_lt (by simpa only [hC] using C.h_bertrand)
  have hsq : s.p_after ^ 2 < 4 * s.p_next ^ 2 := by nlinarith
  have hcube : 4 * s.p_next ^ 2 ≤ s.p_next ^ 3 := by
    have hmul := Nat.mul_le_mul_right (s.p_next ^ 2) (show 4 ≤ s.p_next by lia)
    simpa only [pow_succ, mul_comm] using hmul
  exact hsq.trans_le hcube

/-- Upper prime donors whose reflected endpoint clears all earlier owners `< q`. -/
noncomputable def promotionUpperCandidates (A q M : ℕ) : Finset ℕ :=
  (murUpperPrimeBank M).filter (fun g => earlierOwnersClear A q (2 * M - g))

/-- Earlier nonresonant prime owners strictly below `q`. -/
noncomputable def promotionEarlierOwners (M q : ℕ) : Finset ℕ :=
  (fullOwnerPrimes (M - 1)).filter (fun p => p < q ∧ ¬ p ∣ 2 * M)

theorem not_earlierOwnersClear_iff_composite_minFac {A q n : ℕ} (hn : 2 ≤ n) :
    ¬ earlierOwnersClear A q n ↔ ¬ n.Prime ∧ n.minFac < q := by
  rw [earlierOwnersClear, firstPulseOwner_eq hn]
  constructor
  · intro h
    refine ⟨fun hp => h (Or.inl hp.minFac_eq), lt_of_not_ge fun hq => h (Or.inr hq)⟩
  · rintro ⟨hc, hlt⟩ (he | hq)
    · exact hc (Nat.prime_def_minFac.mpr ⟨hn, he⟩)
    · exact hlt.not_ge hq

theorem promotion_candidates_add_earlier_owners_eq_supply (A M q : ℕ) (hM : 6 ≤ M) :
    (promotionUpperCandidates A q M).card +
      ∑ p ∈ promotionEarlierOwners M q,
        (alignedUpperOwnerRow (2 * M) (murUpperPrimeBank M) p).card =
      Nat.primeCounting (2 * M - 3) - Nat.primeCounting M := by
  let D := murUpperPrimeBank M
  let F := D.filter (fun g => ¬ earlierOwnersClear A q (2 * M - g))
  have hmaps : Set.MapsTo (fun g => (2 * M - g).minFac) F (promotionEarlierOwners M q) := by
    intro g hg
    obtain ⟨hgD, hfail⟩ := Finset.mem_filter.mp hg
    obtain ⟨hMg, hgU, _⟩ := mem_murUpperPrimeBank.mp hgD
    have hM3 : 2 * M - 3 + 3 = 2 * M := Nat.sub_add_cancel (by lia)
    have href2 : 2 ≤ 2 * M - g := by lia
    have href_le : 2 * M - g ≤ M - 1 := by lia
    obtain ⟨hcomp, hlt⟩ := (not_earlierOwnersClear_iff_composite_minFac href2).mp hfail
    have hmsq' := Nat.minFac_sq_le_self (show 0 < 2 * M - g by lia) hcomp
    rw [sq] at hmsq'
    have hpfull : (2 * M - g).minFac ∈ fullOwnerPrimes (M - 1) :=
      mem_fullOwnerPrimes.mpr ⟨Nat.minFac_prime (by lia), hmsq'.trans href_le⟩
    refine Finset.mem_filter.mpr ⟨hpfull, hlt, fun hdvd => ?_⟩
    have hmem : g ∈ alignedUpperOwnerRow (2 * M) D (2 * M - g).minFac :=
      Finset.mem_filter.mpr ⟨hgD, hcomp, rfl⟩
    rw [alignedUpperOwnerRow_eq_empty_of_dvd M _ hpfull hdvd] at hmem
    exact Finset.notMem_empty g hmem
  have hfiber : F.card =
      ∑ p ∈ promotionEarlierOwners M q, (alignedUpperOwnerRow (2 * M) D p).card := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun p hp => congrArg Finset.card ?_
    ext g
    dsimp only [F, alignedUpperOwnerRow]
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hgD, hfail⟩, heq⟩
      obtain ⟨hMg, hgU, _⟩ := mem_murUpperPrimeBank.mp hgD
      have hM3 : 2 * M - 3 + 3 = 2 * M := Nat.sub_add_cancel (by lia)
      have hcomp := (not_earlierOwnersClear_iff_composite_minFac (by lia)).mp hfail |>.1
      exact ⟨hgD, hcomp, heq⟩
    · rintro ⟨hgD, hcomp, heq⟩
      obtain ⟨hMg, hgU, _⟩ := mem_murUpperPrimeBank.mp hgD
      have hM3 : 2 * M - 3 + 3 = 2 * M := Nat.sub_add_cancel (by lia)
      refine ⟨⟨hgD, (not_earlierOwnersClear_iff_composite_minFac (by lia)).mpr ⟨hcomp, ?_⟩⟩, heq⟩
      rw [heq]
      exact (Finset.mem_filter.mp hp).2.1
  rw [← hfiber, ← card_murUpperPrimeBank]
  exact Finset.card_filter_add_card_filter_not (s := D) (fun g => earlierOwnersClear A q (2 * M - g))

theorem card_finalPrimeCofactors (q H : ℕ) :
    (finalPrimeCofactors q H).card = Nat.primeCounting (H / q) - Nat.primeCounting (q - 1) := by
  by_cases hq0 : q = 0
  · subst hq0
    simp [finalPrimeCofactors, Nat.not_prime_zero, Nat.primeCounting_zero]
  · rw [finalPrimeCofactors, ← card_primeIntervalFinset q (H / q) (Nat.pos_of_ne_zero hq0)]
    rfl

theorem last_source_failure_card_le_guarded (s : PnPlusOneEvolutionStep)
    {A M : ℕ} (hA : 0 < A) (hM : 6 ≤ M) (hq : 5 ≤ s.p_next) (hstop : M - 1 < s.p_after ^ 2) :
    ((promotionUpperCandidates A s.p_next M).filter
      (fun g => 2 * M - g ∉ frameWinners A (2 * M))).card ≤
      if s.p_next ∣ 2 * M then 0 else
        Nat.primeCounting ((M - 1) / s.p_next) - Nat.primeCounting (s.p_next - 1) := by
  let D := promotionUpperCandidates A s.p_next M
  have hphys : ∀ g ∈ D, g.Prime ∧ g ≤ 2 * M ∧ 3 ≤ 2 * M - g ∧ 2 * M - g ≤ M - 1 ∧
      earlierOwnersClear A s.p_next (2 * M - g) := by
    intro g hg
    obtain ⟨hgD, hclear⟩ := Finset.mem_filter.mp hg
    obtain ⟨hMg, hgU, hgP⟩ := mem_murUpperPrimeBank.mp hgD
    have hM3 : 2 * M - 3 + 3 = 2 * M := Nat.sub_add_cancel (by lia)
    exact ⟨hgP, by lia, by lia, by lia, hclear⟩
  have hnext : IsNextPrimeAboveCutoff s.p_next s.p_after := ⟨s.hp_after, s.h_lt, s.h_adj⟩
  have hfail_iff : ∀ g ∈ D, 2 * M - g ∉ frameWinners A (2 * M) ↔
      ∃ k ∈ finalPrimeCofactors s.p_next (M - 1), 2 * M - g = s.p_next * k := by
    intro g hg
    obtain ⟨hgP, hg2M, _, hhi, hclear⟩ := hphys g hg
    have hhalf : 2 * M - g ≤ 2 * M / 2 := by
      rw [Nat.mul_div_cancel_left M (by norm_num : 0 < 2)]; lia
    have href : 2 * M - (2 * M - g) = g := Nat.sub_sub_self hg2M
    have hwin : 2 * M - g ∈ frameWinners A (2 * M) ↔ (2 * M - g).Prime := by
      rw [mem_frameWinners hA, href]
      simp only [show 2 ≤ 2 * M - g by lia, hhalf, hgP, and_true, true_and]
    rw [hwin]
    have hrough : ¬ (2 * M - g).Prime → s.p_next ≤ (2 * M - g).minFac := fun hcomp => by
      rw [earlierOwnersClear, firstPulseOwner_eq (by lia)] at hclear
      rcases hclear with hself | hle
      · exact False.elim (hcomp (Nat.prime_def_minFac.mpr ⟨by lia, hself⟩))
      · exact hle
    constructor
    · intro hcomp
      exact (finalOwner_composite_iff s.hp_next hnext hstop
        (hstop.trans (native_last_source_square_lt_cube s hq)) (by lia) (hrough hcomp) hhi).mp hcomp
    · rintro ⟨k, hk, hprod⟩
      rw [hprod]
      exact Nat.not_prime_mul s.hp_next.ne_one (Finset.mem_filter.mp hk).2.ne_one
  by_cases hres : s.p_next ∣ 2 * M
  · rw [ite_eq_left hres]
    have hempty : D.filter (fun g => 2 * M - g ∉ frameWinners A (2 * M)) = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun g hg => ?_
      obtain ⟨hgD, hfail⟩ := Finset.mem_filter.mp hg
      obtain ⟨k, hk, hprod⟩ := (hfail_iff g hgD).mp hfail
      obtain ⟨hgP, hg2M, _, hhi, _⟩ := hphys g hgD
      have hqk := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
      have hsq : s.p_next * s.p_next ≤ M - 1 := by
        calc s.p_next * s.p_next ≤ s.p_next * k := Nat.mul_le_mul_left _ hqk
          _ = 2 * M - g := hprod.symm
          _ ≤ M - 1 := hhi
      have hdiv_g : s.p_next ∣ g := by
        have hsum : 2 * M - g + g = 2 * M := Nat.sub_add_cancel hg2M
        exact (Nat.dvd_add_right ⟨k, hprod⟩).mp (hsum.symm ▸ hres)
      have heq := (Nat.prime_dvd_prime_iff_eq s.hp_next hgP).mp hdiv_g
      have hMg := (mem_murUpperPrimeBank.mp (Finset.mem_filter.mp hgD).1).1
      have hpp : s.p_next ≤ s.p_next * s.p_next := Nat.le_mul_self _
      have hM1 : M - 1 ≤ M := Nat.sub_le M 1
      lia
    rw [hempty, Finset.card_empty]
  · rw [ite_eq_right hres, ← card_finalPrimeCofactors]
    refine Finset.card_le_card_of_injOn (fun g => (2 * M - g) / s.p_next) ?_ ?_
    · intro g hg
      obtain ⟨hgD, hfail⟩ := Finset.mem_filter.mp hg
      obtain ⟨k, hk, hprod⟩ := (hfail_iff g hgD).mp hfail
      change (2 * M - g) / s.p_next ∈ finalPrimeCofactors s.p_next (M - 1)
      simpa only [hprod, Nat.mul_div_cancel_left _ s.hp_next.pos] using hk
    · intro g₁ hg₁ g₂ hg₂ heq
      obtain ⟨k₁, _, hprod₁⟩ := (hfail_iff g₁ (Finset.mem_filter.mp hg₁).1).mp
        (Finset.mem_filter.mp hg₁).2
      obtain ⟨k₂, _, hprod₂⟩ := (hfail_iff g₂ (Finset.mem_filter.mp hg₂).1).mp
        (Finset.mem_filter.mp hg₂).2
      change (2 * M - g₁) / s.p_next = (2 * M - g₂) / s.p_next at heq
      rw [hprod₁, hprod₂, Nat.mul_div_cancel_left _ s.hp_next.pos,
        Nat.mul_div_cancel_left _ s.hp_next.pos] at heq
      have hs1 := Nat.sub_add_cancel (hphys g₁ (Finset.mem_filter.mp hg₁).1).2.1
      have hs2 := Nat.sub_add_cancel (hphys g₂ (Finset.mem_filter.mp hg₂).1).2.1
      rw [hprod₁] at hs1
      rw [hprod₂, ← heq] at hs2
      lia

/-- **Canonical Square-Horizon Guarded Capacity Winner (`MUR v5 SquareHorizonStage` × `LastSourceCapacity`):**
    For ANY `M ≥ 26`, selects `q = squareHorizonLastPrime M` internally; any upper bound `B_lt` on
    earlier nonresonant owner losses `p < q` obeying
    `B_lt + K_q(M) < π(2 * M - 3) - π(M)` certifies an actual native off-midpoint Goldbach winner! -/
theorem square_horizon_guarded_capacity_winner {A M B_lt : ℕ} (hA : 0 < A) (hM : 26 ≤ M)
    (hB : ∑ p ∈ promotionEarlierOwners M (squareHorizonLastPrime M),
      (alignedUpperOwnerRow (2 * M) (murUpperPrimeBank M) p).card ≤ B_lt)
    (hmargin : B_lt + (if squareHorizonLastPrime M ∣ 2 * M then 0 else
      Nat.primeCounting ((M - 1) / squareHorizonLastPrime M) -
        Nat.primeCounting (squareHorizonLastPrime M - 1)) <
      Nat.primeCounting (2 * M - 3) - Nat.primeCounting M) :
    ∃ a, a ∈ frameWinners A (2 * M) ∧ a < M := by
  obtain ⟨s, hq, _, hq5, _, hstop⟩ := exists_square_horizon_stage M hM
  have hbal := promotion_candidates_add_earlier_owners_eq_supply A M s.p_next (by lia)
  have hfail := last_source_failure_card_le_guarded s hA (by lia) hq5 hstop
  rw [hq] at hbal hfail
  let D := promotionUpperCandidates A (squareHorizonLastPrime M) M
  have hsplit := Finset.card_filter_add_card_filter_not (s := D)
    (fun g => 2 * M - g ∈ frameWinners A (2 * M))
  have hwin_pos : 0 < (D.filter (fun g => 2 * M - g ∈ frameWinners A (2 * M))).card := by
    change _ + _ = D.card at hsplit
    lia
  obtain ⟨g, hg⟩ := Finset.card_pos.mp hwin_pos
  obtain ⟨hgD, hgW⟩ := Finset.mem_filter.mp hg
  have hMg := (mem_murUpperPrimeBank.mp (Finset.mem_filter.mp hgD).1).1
  have hM3 : 2 * M - 3 + 3 = 2 * M := Nat.sub_add_cancel (by lia)
  have hgU := (mem_murUpperPrimeBank.mp (Finset.mem_filter.mp hgD).1).2.1
  exact ⟨2 * M - g, hgW, by lia⟩

-- ============================================================================
-- Section 3: Exact Headroom-Adjusted Credit Telescoping (`CreditBankGrowth`)
-- ============================================================================

/-- Exact headroom-adjusted minimum-cap subtraction balance on `ℕ`. -/
theorem min_sub_admission_balance (b n d : ℕ) (hd : d ≤ n) :
    min b (n - d) + (d - (n - b)) = min b n := by
  by_cases hnb : n ≤ b
  · have hnew : n - d ≤ b := (Nat.sub_le n d).trans hnb
    rw [min_eq_right hnew, min_eq_right hnb, Nat.sub_eq_zero_of_le hnb,
      Nat.sub_zero, Nat.sub_add_cancel hd]
  · have hbn : b ≤ n := le_of_lt (lt_of_not_ge hnb)
    have hnbal := Nat.sub_add_cancel hbn
    have hdbal := Nat.sub_add_cancel hd
    by_cases hhead : d ≤ n - b
    · have hnew : b ≤ n - d := by lia
      rw [min_eq_left hnew, min_eq_left hbn, Nat.sub_eq_zero_of_le hhead, Nat.add_zero]
    · have hheadle : n - b ≤ d := le_of_lt (lt_of_not_ge hhead)
      have hgain := Nat.sub_add_cancel hheadle
      have hnew : n - d ≤ b := by lia
      rw [min_eq_right hnew, min_eq_left hbn]
      lia

/-- Novel proper credit added by source `r` outside an existing union bank `Q`. -/
def rowNovelCredit {α : Type*} [DecidableEq α] (J : Finset α) (C : ℕ → Finset α)
    (Q : Finset ℕ) (r : ℕ) : Finset α :=
  (J ∩ C r) \ (J ∩ Q.biUnion C)

/-- Exact headroom-adjusted row cap reduction along an arbitrary finite bank `Q`. -/
def rowCreditCap {α : Type*} [DecidableEq α] (J : Finset α) (C : ℕ → Finset α)
    (b : ℕ) (Q : Finset ℕ) : ℕ :=
  min b (J.card - (J ∩ Q.biUnion C).card)

def rowAdmissionGain {α : Type*} [DecidableEq α] (J : Finset α) (C : ℕ → Finset α)
    (b : ℕ) (Q : Finset ℕ) (r : ℕ) : ℕ :=
  (rowNovelCredit J C Q r).card - ((J.card - (J ∩ Q.biUnion C).card) - b)

def pathAdmissionTotalGain {α : Type*} [DecidableEq α] (owners : Finset ℕ)
    (J : ℕ → Finset α) (C : ℕ → ℕ → Finset α) (b : ℕ → ℕ) :
    Finset ℕ → List ℕ → ℕ
  | _, [] => 0
  | Q, r :: rs =>
    (∑ p ∈ owners, rowAdmissionGain (J p) (C p) (b p) Q r) +
      pathAdmissionTotalGain owners J C b (insert r Q) rs

theorem rowCreditCap_insert_balance {α : Type*} [DecidableEq α]
    (J : Finset α) (C : ℕ → Finset α) (b : ℕ) (Q : Finset ℕ) (r : ℕ) :
    rowCreditCap J C b (insert r Q) + rowAdmissionGain J C b Q r = rowCreditCap J C b Q := by
  let Xold := J ∩ Q.biUnion C
  let Xnew := J ∩ (insert r Q).biUnion C
  let D := rowNovelCredit J C Q r
  have hXnew : Xnew = D ∪ Xold := by
    ext x
    simp only [Xnew, Xold, D, rowNovelCredit, Finset.mem_inter, Finset.mem_union,
      Finset.mem_sdiff, Finset.biUnion_insert]
    tauto
  have hdisj : Disjoint D Xold := Finset.disjoint_left.mpr fun _ hx ho => (Finset.mem_sdiff.mp hx).2 ho
  have hcard : Xnew.card = D.card + Xold.card := by
    rw [hXnew, Finset.card_union_of_disjoint hdisj]
  have hle_old : Xold.card ≤ J.card := Finset.card_le_card Finset.inter_subset_left
  have hle_new : Xnew.card ≤ J.card := Finset.card_le_card Finset.inter_subset_left
  have hd_le : D.card ≤ J.card - Xold.card := by lia
  have hsub_eq : J.card - Xnew.card = (J.card - Xold.card) - D.card := by lia
  unfold rowCreditCap rowAdmissionGain
  rw [show J ∩ (insert r Q).biUnion C = Xnew by rfl, show J ∩ Q.biUnion C = Xold by rfl, hsub_eq]
  exact min_sub_admission_balance b (J.card - Xold.card) D.card hd_le

/-- **Exact Path-Telescoping Admission Balance (`CreditBankGrowth`):**
    For ANY finite owner set `owners`, inherited row collision caps `b p`, and admission list `rs`:
    `∑ p ∈ owners, rowCreditCap (J p) (C p) (b p) (Q ∪ rs.toFinset) + pathAdmissionTotalGain ... = ∑ p, rowCreditCap ... Q`. -/
theorem creditCap_admission_path_balance {α : Type*} [DecidableEq α]
    (owners : Finset ℕ) (J : ℕ → Finset α) (C : ℕ → ℕ → Finset α) (b : ℕ → ℕ)
    (Q : Finset ℕ) (rs : List ℕ) :
    (∑ p ∈ owners, rowCreditCap (J p) (C p) (b p) (Q ∪ rs.toFinset)) +
      pathAdmissionTotalGain owners J C b Q rs =
        ∑ p ∈ owners, rowCreditCap (J p) (C p) (b p) Q := by
  induction rs generalizing Q with
  | nil => simp [pathAdmissionTotalGain]
  | cons r rs ih =>
      have hbank : Q ∪ (r :: rs).toFinset = insert r Q ∪ rs.toFinset := by
        ext t
        simp only [Finset.mem_union, List.mem_toFinset, List.mem_cons, Finset.mem_insert]
        tauto
      rw [hbank]
      dsimp only [pathAdmissionTotalGain]
      have htail := ih (insert r Q)
      have hstep : (∑ p ∈ owners, rowCreditCap (J p) (C p) (b p) (insert r Q)) +
          ∑ p ∈ owners, rowAdmissionGain (J p) (C p) (b p) Q r =
            ∑ p ∈ owners, rowCreditCap (J p) (C p) (b p) Q := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun p _ => rowCreditCap_insert_balance (J p) (C p) (b p) Q r
      lia

-- ============================================================================
-- Section 4: Pure-`ℕ` Decoupled Upper-Donor Frame Transport (`MUR v5 MURFrameTransport`)
-- ============================================================================

/-- Physical upper prime donors present in both frames `M` and `M + d`. -/
noncomputable def retainedUpperPrimeBank (M d : ℕ) : Finset ℕ :=
  murUpperPrimeBank M ∩ murUpperPrimeBank (M + d)

/-- Old physical upper prime donors leaving the strict upper bank at `M + d`. -/
noncomputable def removedUpperPrimeBank (M d : ℕ) : Finset ℕ :=
  murUpperPrimeBank M \ murUpperPrimeBank (M + d)

/-- New-frame upper prime donors entering the strict upper bank at `M + d`. -/
noncomputable def newbornUpperPrimeBank (M d : ℕ) : Finset ℕ :=
  murUpperPrimeBank (M + d) \ murUpperPrimeBank M

/-- Pure-`ℕ` upper prime radius bank `{g - M | g ∈ murUpperPrimeBank M}` (zero `ℝ`!). -/
noncomputable def murUpperRadii (M : ℕ) : Finset ℕ :=
  (murUpperPrimeBank M).image (fun g => g - M)

theorem mem_retainedUpperPrimeBank {M d g : ℕ} :
    g ∈ retainedUpperPrimeBank M d ↔ M + d < g ∧ g ≤ 2 * M - 3 ∧ g.Prime := by
  simp only [retainedUpperPrimeBank, Finset.mem_inter, mem_murUpperPrimeBank]
  constructor
  · rintro ⟨⟨_, h2, hp⟩, h1, _, _⟩; exact ⟨h1, h2, hp⟩
  · rintro ⟨h1, h2, hp⟩
    have hupper : 2 * M - 3 ≤ 2 * (M + d) - 3 := Nat.sub_le_sub_right (by lia) 3
    exact ⟨⟨by lia, h2, hp⟩, h1, h2.trans hupper, hp⟩

theorem upperPrimeBank_frame_card_balance (M d : ℕ) :
    (murUpperPrimeBank (M + d)).card + (removedUpperPrimeBank M d).card =
      (murUpperPrimeBank M).card + (newbornUpperPrimeBank M d).card := by
  have hold : murUpperPrimeBank M = retainedUpperPrimeBank M d ∪ removedUpperPrimeBank M d := by
    ext g; simp only [retainedUpperPrimeBank, removedUpperPrimeBank, Finset.mem_union,
      Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hnew : murUpperPrimeBank (M + d) = retainedUpperPrimeBank M d ∪ newbornUpperPrimeBank M d := by
    ext g; simp only [retainedUpperPrimeBank, newbornUpperPrimeBank, Finset.mem_union,
      Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hdold : Disjoint (retainedUpperPrimeBank M d) (removedUpperPrimeBank M d) :=
    Finset.disjoint_left.mpr fun _ hr hm => (Finset.mem_sdiff.mp hm).2 (Finset.mem_inter.mp hr).2
  have hdnew : Disjoint (retainedUpperPrimeBank M d) (newbornUpperPrimeBank M d) :=
    Finset.disjoint_left.mpr fun _ hr hn => (Finset.mem_sdiff.mp hn).2 (Finset.mem_inter.mp hr).1
  rw [hold, hnew, Finset.card_union_of_disjoint hdold, Finset.card_union_of_disjoint hdnew]
  ac_rfl

theorem card_retained_removed_newborn_upperPrimeBank (M d : ℕ) :
    (retainedUpperPrimeBank M d).card =
      Nat.primeCounting (2 * M - 3) - Nat.primeCounting (M + d) ∧
    (removedUpperPrimeBank M d).card =
      Nat.primeCounting (min (2 * M - 3) (M + d)) - Nat.primeCounting M ∧
    (newbornUpperPrimeBank M d).card =
      Nat.primeCounting (2 * (M + d) - 3) - Nat.primeCounting (max (2 * M - 3) (M + d)) := by
  have hret : retainedUpperPrimeBank M d = primeIntervalFinset (M + d + 1) (2 * M - 3) := by
    ext g; simp only [mem_retainedUpperPrimeBank, mem_primeIntervalFinset, Nat.add_one_le_iff]
  have hrem : removedUpperPrimeBank M d = primeIntervalFinset (M + 1) (min (2 * M - 3) (M + d)) := by
    ext g
    simp only [removedUpperPrimeBank, Finset.mem_sdiff, mem_murUpperPrimeBank,
      mem_primeIntervalFinset, Nat.add_one_le_iff, le_min_iff]
    constructor
    · rintro ⟨⟨h1, h2, hp⟩, hnot⟩
      have hle : g ≤ M + d := by
        by_contra hlt
        exact hnot ⟨by lia, h2.trans (Nat.sub_le_sub_right (by lia) 3), hp⟩
      exact ⟨h1, ⟨h2, hle⟩, hp⟩
    · rintro ⟨h1, ⟨h2, hle⟩, hp⟩
      exact ⟨⟨h1, h2, hp⟩, fun ⟨hlo, _, _⟩ => (not_lt_of_ge hle) hlo⟩
  have hnew : newbornUpperPrimeBank M d =
      primeIntervalFinset (max (2 * M - 3) (M + d) + 1) (2 * (M + d) - 3) := by
    ext g
    simp only [newbornUpperPrimeBank, Finset.mem_sdiff, mem_murUpperPrimeBank,
      mem_primeIntervalFinset, Nat.add_one_le_iff, max_lt_iff]
    constructor
    · rintro ⟨⟨h1, h2, hp⟩, hnot⟩
      have hgt : 2 * M - 3 < g := by
        by_contra hle
        exact hnot ⟨by lia, le_of_not_gt hle, hp⟩
      exact ⟨⟨hgt, h1⟩, h2, hp⟩
    · rintro ⟨⟨hgt, h1⟩, h2, hp⟩
      exact ⟨⟨h1, h2, hp⟩, fun ⟨_, hhi, _⟩ => (not_lt_of_ge hhi) hgt⟩
  rw [hret, hrem, hnew,
    card_primeIntervalFinset _ _ (by lia),
    card_primeIntervalFinset _ _ (by lia),
    card_primeIntervalFinset _ _ (by lia),
    Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.add_sub_cancel]
  exact ⟨rfl, rfl, rfl⟩

/-- **Pure-`ℕ` Retained-Donor Radius, Endpoint, Quotient/Remainder Carry & Winner Transport (`MUR v5 MURFrameTransport`):**
    1. Injective radius shift `ρ_new = (g - M) - d`, `(g - (M + d)) ∈ murUpperRadii (M + d)`;
    2. Reflected endpoint advances by `2 * d`: `2 * (M + d) - g = (2 * M - g) + 2 * d`;
    3. Exact quotient & remainder carry at every modulus `q > 0`;
    4. Exact proper-strike signature transport `(q^2 ≤ a_new ∧ q ∣ a_new)`;
    5. Shifted lower endpoint belongs to `frameWinners A (2 * (M + d))` iff it is prime. -/
theorem retained_donor_transport_bundle {A M d g : ℕ} (hA : 0 < A) (hM : 3 ≤ M)
    (hg : g ∈ retainedUpperPrimeBank M d) :
    (d < g - M ∧ g - (M + d) = (g - M) - d ∧ g - (M + d) ∈ murUpperRadii (M + d)) ∧
    2 * (M + d) - g = (2 * M - g) + 2 * d ∧
    (∀ q : ℕ, 0 < q →
      (2 * (M + d) - g) / q = (2 * M - g) / q + ((2 * M - g) % q + 2 * d) / q ∧
      (2 * (M + d) - g) % q = ((2 * M - g) % q + 2 * d) % q ∧
      ((q * q ≤ 2 * (M + d) - g ∧ q ∣ 2 * (M + d) - g) ↔
        q * q ≤ (2 * M - g) + 2 * d ∧ ((2 * M - g) % q + 2 * d) % q = 0)) ∧
    ((2 * M - g) + 2 * d ∈ frameWinners A (2 * (M + d)) ↔ ((2 * M - g) + 2 * d).Prime) := by
  obtain ⟨hlo, hhi, hp⟩ := mem_retainedUpperPrimeBank.mp hg
  have hg_gt_M : M < g := by lia
  have hrad : d < g - M ∧ g - (M + d) = (g - M) - d ∧ g - (M + d) ∈ murUpperRadii (M + d) :=
    ⟨by lia, (Nat.sub_sub g M d).symm,
      Finset.mem_image.mpr ⟨g, (Finset.mem_inter.mp hg).2, rfl⟩⟩
  have hM3 : 2 * M - 3 + 3 = 2 * M := Nat.sub_add_cancel (by lia)
  have hg2M : g ≤ 2 * M := by lia
  have hend : 2 * (M + d) - g = (2 * M - g) + 2 * d := by lia
  refine ⟨hrad, hend, fun q hq => ?_, ?_⟩
  · have hdiv : ((2 * M - g) + 2 * d) / q =
        (2 * M - g) / q + ((2 * M - g) % q + 2 * d) / q := by
      have h1 : (2 * M - g) + 2 * d = ((2 * M - g) % q + 2 * d) + q * ((2 * M - g) / q) := by
        have hdm := Nat.div_add_mod (2 * M - g) q
        lia
      rw [h1, Nat.add_mul_div_left _ _ hq, Nat.add_comm]
    have hmod : ((2 * M - g) + 2 * d) % q = ((2 * M - g) % q + 2 * d) % q := by
      calc ((2 * M - g) + 2 * d) % q = ((2 * M - g) % q + (2 * d) % q) % q := Nat.add_mod _ _ q
        _ = ((2 * M - g) % q + 2 * d) % q := by
            simpa only [Nat.mod_mod] using (Nat.add_mod ((2 * M - g) % q) (2 * d) q).symm
    rw [hend]
    refine ⟨hdiv, hmod, ?_⟩
    rw [Nat.dvd_iff_mod_eq_zero, hmod]
  · obtain ⟨hloN, hhiN, _⟩ := mem_murUpperPrimeBank.mp (Finset.mem_inter.mp hg).2
    have hMd : 3 ≤ M + d := by lia
    have hE3 : 2 * (M + d) - 3 + 3 = 2 * (M + d) := Nat.sub_add_cancel (by lia)
    have hlow : 2 ≤ 2 * (M + d) - g := by lia
    have hhalf : 2 * (M + d) - g ≤ 2 * (M + d) / 2 := by
      rw [Nat.mul_div_cancel_left (M + d) (by norm_num : 0 < 2)]; lia
    have href : 2 * (M + d) - (2 * (M + d) - g) = g := Nat.sub_sub_self (by lia)
    rw [← hend, mem_frameWinners hA, href]
    simp only [hlow, hhalf, hp, true_and, and_true]

#print axioms murUpperPrimeBank_full_lpf_balance
#print axioms exists_square_horizon_stage
#print axioms promotion_candidates_add_earlier_owners_eq_supply
#print axioms last_source_failure_card_le_guarded
#print axioms square_horizon_guarded_capacity_winner
#print axioms creditCap_admission_path_balance
#print axioms upperPrimeBank_frame_card_balance
#print axioms retained_donor_transport_bundle

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.UpperRasterPromotionAndFrameTransport

module

public import Goldbach.Research.JhObstruction.JhOptionC
public import Goldbach.Research.JhObstruction.JhGapSix
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.FirstWave

@[expose] public section

open Topologies.ModularTopologies FlickerWaveform.PrefixCoset_Definition
open LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore
open LimitsAndBounds.PrimeGaps.WavePrefixCausalConesAndNestedSubwaves
open LimitsAndBounds.CompositeKnowledgeRules LimitsAndBounds.LPFownershipRules
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion PrimePulseGenerator.PrimeWavePulseGeneratorSource


/-- A finite lower bound on the first obstructed square-gap start
can cover a whole root interval by checking its farthest mark. -/
theorem anchor_interval {W N h M J : ℕ} (hw : 2 ≤ W) (hh : 0 < h)
    (hl : (h+1)*W ≤ 2*N) (hu : N ≤ M) (hf : M*M < (J-1)*W)
    (hj : J ≤ JhSq W h) : ShellPrime N := by
  have hw' : 0 < W := by linarith
  apply marked_shell_prime hw hh (half_width_fit hw' hl)
  have he := (Nat.div_lt_iff_lt_mul hw').mpr hf
  have hm := markStart_mono (W := W) hu
  have hp := Nat.lt_of_sub_pos ((Nat.zero_le _).trans_lt he)
  unfold markStart waveIndex0 at *
  linarith [Nat.sub_add_cancel (show 1 ≤ J by linarith)]

theorem first_thirty_shells {N : ℕ} (hn : 1 ≤ N) (hu : N < 30) : ShellPrime N := by
  rcases lt_or_ge N 6 with h | h
  · interval_cases N
    · exact ⟨2,by norm_num,by norm_num⟩
    · exact ⟨5,by norm_num,by norm_num⟩
    · exact ⟨11,by norm_num,by norm_num⟩
    · exact ⟨17,by norm_num,by norm_num⟩
    · exact ⟨29,by norm_num,by norm_num⟩
  rcases lt_or_ge N 9 with hl | hl
  · exact anchor_interval (M := 8) (by norm_num) (by norm_num) (by linarith)
      (by linarith) (by norm_num) six_squareless_single.ge
  rcases lt_or_ge N 17 with hm | hm
  · exact anchor_interval (M := 16) (by norm_num) (by norm_num) (by linarith)
      (by linarith) (by norm_num) six_squareless_dual.ge
  · interval_cases N
    · exact ⟨293,by norm_num,by norm_num⟩
    · exact ⟨331,by norm_num,by norm_num⟩
    · exact ⟨367,by norm_num,by norm_num⟩
    · exact ⟨401,by norm_num,by norm_num⟩
    · exact ⟨443,by norm_num,by norm_num⟩
    · exact ⟨487,by norm_num,by norm_num⟩
    · exact ⟨541,by norm_num,by norm_num⟩
    · exact ⟨577,by norm_num,by norm_num⟩
    · exact ⟨631,by norm_num,by norm_num⟩
    · exact ⟨677,by norm_num,by norm_num⟩
    · exact ⟨733,by norm_num,by norm_num⟩
    · exact ⟨787,by norm_num,by norm_num⟩
    · exact ⟨853,by norm_num,by norm_num⟩

/-- The numerical cutoffs are explicit inputs. No evaluator result is
installed in Lean as an assumption of the environment. -/
def PrefixAnchors : Prop :=
  523 ≤ JhSq 30 1 ∧ 4484 ≤ JhSq 30 2 ∧ 57174 ≤ JhSq 210 2

theorem three_ruler_prefix (ha : PrefixAnchors) {N : ℕ} (hn : 1 ≤ N)
    (hu : N < 3465) : ShellPrime N := by
  rcases lt_or_ge N 30 with h | h
  · exact first_thirty_shells hn h
  rcases lt_or_ge N 45 with h' | h'
  · exact anchor_interval (M := 44) (by norm_num) (by norm_num) (by linarith)
      (by linarith) (by norm_num) ha.1
  rcases lt_or_ge N 315 with h'' | h''
  · exact anchor_interval (M := 314) (by norm_num) (by norm_num) (by linarith)
      (by linarith) (by norm_num) ha.2.1
  · exact anchor_interval (M := 3464) (by norm_num) (by norm_num) (by linarith)
      (by linarith) (by norm_num) ha.2.2

theorem ruler_2310 : genPrimorial 4 = 2310 := by
  rw [genPrimorial_succ 3,genPrimeAt_small_values.2.2.2.2.2]
  have he : genPrimeAt (3+1) = 11 := rfl
  rw [he]

/-- All-N Option C beginning at N = W with heights 1, 3, 5, ... -/
theorem ordinary_relay (ha : PrefixAnchors)
    (step : ∀ n, 4 ≤ n → ∀ m, 1 ≤ m → m < genPrimeAt (n+1) →
      markStart (genPrimorial n) ((m+1)*genPrimorial n-1) < JhSq (genPrimorial n) (2*m-1)) :
    ∀ N, 1 ≤ N → ShellPrime N := by
  apply option_c_relay (d := 2) (b := 4) (by norm_num)
  · intro N hn hu
    rw [ruler_2310] at hu
    exact three_ruler_prefix ha hn (by linarith)
  · intro n hn
    apply integer_bands_to_stage (d := 1) (by norm_num)
    simpa using step n hn

/-- Begin at 1.5W, with heights 2, 3, 4, ... on successive half-bands. -/
theorem dual_first_relay (ha : PrefixAnchors)
    (step : ∀ n, 4 ≤ n → ∀ k, 3 ≤ k → k < 3*genPrimeAt (n+1) →
      HalfBandPass (genPrimorial n) k) :
    ∀ N, 1 ≤ N → ShellPrime N := by
  apply option_c_relay (d := 3) (b := 4) (by norm_num)
  · intro N hn hu
    rw [ruler_2310] at hu
    exact three_ruler_prefix ha hn (by linarith)
  · exact fun n hn => half_bands_to_stage (by norm_num) (step n hn)

/-- Begin at 2W. Extending the 210 anchor to N=4619 costs one finite
triple-wave bound. No single or double starts enter the stage hypotheses. -/
theorem triple_first_relay (ha : PrefixAnchors) (ht : 101598 ≤ JhSq 210 3)
    (step : ∀ n, 4 ≤ n → ∀ k, 4 ≤ k → k < 4*genPrimeAt (n+1) →
      HalfBandPass (genPrimorial n) k) :
    ∀ N, 1 ≤ N → ShellPrime N := by
  apply option_c_relay (d := 4) (b := 4) (by norm_num)
  · intro N hn hu
    rw [ruler_2310] at hu
    rcases lt_or_ge N 3465 with hl | hl
    · exact three_ruler_prefix ha hn hl
    · exact anchor_interval (M := 4619) (by norm_num) (by norm_num) (by linarith)
        (by linarith) (by norm_num) ht
  · exact fun n hn => half_bands_to_stage (by norm_num) (step n hn)

end

end ExactFlickerTheorem.Research.FirstWave

module

public import Goldbach.Research.JhObstruction.JhM6Frontier
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.FirstWave

@[expose] public section

open PrimePulseGenerator.RecursivePrimeWaveBankPromotion
open LimitsAndBounds.PrimeGaps.WavePrefixCausalConesAndNestedSubwaves
open FLogPLogGLogCurves
open Goldbach.Research.PairedContinuation.GCircuitDiodeAndRationalWeierstrassBridge
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

/-- Iterate on generated stages. The block height is arbitrary. -/
theorem gap_prefix_induction {b h : ℕ} (hh : 1 ≤ h)
    (base : scanEnd b h < JhSq (genPrimorial b) h)
    (test : ∀ n, b < n → TroughPass n h) :
    ∀ n, b ≤ n → scanEnd n h < JhSq (genPrimorial n) h := by
  intro n hn
  induction n,hn using Nat.le_induction with
  | base => exact base
  | succ i hi ih => exact extend_gap_prefix hh ih (test (i+1) (by linarith))

/-- The outward endpoint covers the first mark of every selected shell. -/
theorem prefix_stage_pass {n h : ℕ} (hh : 1 ≤ h)
    (hm : scanEnd n h < JhSq (genPrimorial n) h) : StagePass (h+1) n := by
  apply (m6_stage_pass (n := n) (Nat.succ_pos h)).mpr
  intro N ha
  obtain ⟨hl,hu⟩ := (relay_stage_iff (Nat.succ_pos h) _ _).mp ha
  have hw := genPrimorial_two_le n
  exact (scan_covers hu).trans_lt
    (hm.trans_le (JhSq_height_mono hw hh (half_width_fit (by linarith) hl)))

theorem thirty_dual_seed : scanEnd 2 2 < JhSq (genPrimorial 2) 2 := by
  unfold scanEnd
  rw [genPrimeAt_small_values.2.2.2.2.1,genPrimeAt_small_values.2.2.1]
  exact lt_of_lt_of_le (by norm_num) m6_dual_thirty

/-- The first instance n=3 pays the whole 210 anchor. No external
    computation or equality of measured head sizes enters the theorem. -/
theorem dual_prefix_from_troughs (test : ∀ n, 3 ≤ n → TroughPass n 2) :
    ∀ n, 2 ≤ n → scanEnd n 2 < JhSq (genPrimorial n) 2 :=
  gap_prefix_induction (by norm_num) thirty_dual_seed test

theorem prefix_from_troughs (test : ∀ n, 3 ≤ n → TroughPass n 2) : PrefixAnchors := by
  have ht := dual_prefix_from_troughs test 3 (by norm_num)
  unfold scanEnd at ht
  rw [genPrimeAt_small_values.2.2.2.2.2,show genPrimeAt (3+1) = 11 by rfl] at ht
  apply m6_prefix
  rw [genPrimeAt_small_values.2.2.2.2.2]
  exact ht

/-- The single open hypothesis concerns only new square-gap minima.
    The active ruler is selected by the integer primorial cut. -/
theorem m6_dual_relay (test : ∀ n, 3 ≤ n → TroughPass n 2) :
    ∀ N, 1 ≤ N → ShellPrime N := by
  intro N hn
  rcases lt_or_ge (2*N) (3*genPrimorial 4) with hs|hs
  · rw [ruler_2310] at hs
    exact three_ruler_prefix (prefix_from_troughs test) hn (by linarith)
  obtain ⟨hn',ha,_⟩ := m6_stage_at (by norm_num : 0 < 3) hs
  let n := plog (2*N/3)-1
  have hp := prefix_stage_pass (by norm_num : 1 ≤ 2)
    (dual_prefix_from_troughs test n (by linarith))
  have hm := (m6_stage_pass (n := n) (by norm_num : 0 < 3)).mp hp N ha
  have hl := ((relay_stage_iff (by norm_num : 0 < 3) n N).mp ha).1
  have hw := genPrimorial_two_le n
  have hf : 2 ≤ markHeight (genPrimorial n) N := half_width_fit (by linarith) hl
  exact marked_shell_prime hw (by linarith) le_rfl hm

end

end ExactFlickerTheorem.Research.FirstWave

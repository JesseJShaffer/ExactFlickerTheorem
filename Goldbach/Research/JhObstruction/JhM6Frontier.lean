module

public import Goldbach.Research.JhObstruction.JhM6Rulers
public import Goldbach.Research.JhObstruction.JhM6Trough
public import Goldbach.Research.JhObstruction.JhM6Thirty
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.FirstWave

@[expose] public section

open PrimePulseGenerator.RecursivePrimeWaveBankPromotion
open LimitsAndBounds.PrimeGaps.WavePrefixCausalConesAndNestedSubwaves
open FLogPLogGLogCurves
open Goldbach.Research.PairedContinuation.GCircuitDiodeAndRationalWeierstrassBridge
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

/-- Last scanned start, rounded outwards. Freeze the cube cut there. -/
def scanEnd (n h : ℕ) :=
  ((h+1)^2 * genPrimeAt (n+1)^2 * genPrimorial n + 3) / 4

def scanCut (n h : ℕ) :=
  icbrtNat ((scanEnd n h+h)*genPrimorial n-1)

/-- At 30 the dual packet certifies through 4483, past the nominal 3308. -/
def inheritedEnd (n h : ℕ) :=
  max (scanEnd n h) (if n = 2 ∧ h = 2 then 4483 else 0)

theorem inherited_prefix {n h : ℕ} (old : scanEnd n h < JhSq (genPrimorial n) h) :
    inheritedEnd n h < JhSq (genPrimorial n) h := by
  refine max_lt old ?_
  split
  · rename_i he
    obtain ⟨rfl,rfl⟩ := he
    rw [genPrimeAt_small_values.2.2.2.2.1]
    exact m6_dual_thirty
  · exact lt_of_le_of_lt (Nat.zero_le _) old

theorem inherited_210 : 641 ≤ JhSq 210 2 := by
  have hh := JhSq_height_mono (W := 30) (h := 2) (k := 2*7)
    (by norm_num) (by norm_num) (by norm_num)
  exact promoted_gap_floor (W := 30) (q := 7) (t := 640) (h := 2)
    (by norm_num) (by norm_num) (by norm_num)
    (lt_of_lt_of_le (by norm_num : 640*7 < 4484) (m6_dual_thirty.trans hh))

/-- The previous stage covers the first h old waves whenever t·p ≤ T.
    This is weaker than requiring the complete expanded block in range. -/
def freshGaps (n h : ℕ) :=
  (Finset.Icc 1 (scanEnd n h)).filter fun t =>
    inheritedEnd (n-1) h < t*genPrimeAt n ∧ SquareGap (genPrimorial n) t h

theorem scan_covers {n h N : ℕ} (hn : 2*N < (h+1)*genPrimorial (n+1)) :
    markStart (genPrimorial n) N ≤ scanEnd n h := by
  rw [genPrimorial_succ] at hn
  have hq := Nat.div_mul_le_self (N*N) (genPrimorial n)
  have hs := Nat.mul_self_lt_mul_self hn
  have he : 4*(N*N/genPrimorial n) < (h+1)^2*genPrimeAt (n+1)^2*genPrimorial n := by
    apply Nat.lt_of_mul_lt_mul_right (a := genPrimorial n)
    nlinarith only [hs,hq]
  apply (Nat.le_div_iff_mul_le (by norm_num : 0 < 4)).mpr
  unfold markStart waveIndex0
  linarith

theorem scan_cube {n h t : ℕ} (ht : t ≤ scanEnd n h) :
    (t+h)*genPrimorial n-1 < (scanCut n h+1)*(scanCut n h+1)*(scanCut n h+1) := by
  have hc := (icbrtNat_spec ((scanEnd n h+h)*genPrimorial n-1)).2
  rw [pow_succ,pow_two] at hc
  exact (Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (Nat.add_le_add_right ht h)) 1).trans_lt hc

theorem fresh_past_width {n h t : ℕ} (hh : 1 ≤ h) (ht : t ∈ freshGaps (n+1) h) :
    genPrimorial (n+1) < t := by
  have hm := (Finset.mem_filter.mp ht).2.1
  rw [Nat.add_sub_cancel] at hm
  have hm' : scanEnd n h < t*genPrimeAt (n+1) := (le_max_left _ _).trans_lt hm
  have hp := Nat.mul_le_mul_right (genPrimeAt (n+1)^2*genPrimorial n)
    (show 4 ≤ (h+1)^2 by nlinarith)
  apply Nat.lt_of_mul_lt_mul_right (a := genPrimeAt (n+1))
  rw [genPrimorial_succ]
  refine lt_of_le_of_lt ?_ hm'
  apply (Nat.le_div_iff_mul_le (by norm_num : 0 < 4)).mpr
  nlinarith only [hp]

/-- A stage-wide ceiling on the wide head. The factor three allows the
    small 210 ruler to use the same condition as every later stage. -/
def TroughPass (n h : ℕ) : Prop :=
  let W := genPrimorial n
  let q := genPrimeAt (n+1)
  let z := scanCut n h
  let A := fun t => headSupply W t h q z
  ∃ y, y ≤ 3*W.sqrt ∧ y ≤ z ∧
    let B := fun t => splitBill W t h q z y
    ∀ t ∈ freshGaps n h, marginTrough (freshGaps n h) A B t → B t < A t

theorem fresh_headroom {n h t y R : ℕ} (hh : 1 ≤ h) (ht : t ∈ freshGaps (n+1) h)
    (hy : y ≤ 3*(genPrimorial (n+1)).sqrt) (hr : 0 < R) (hn : plog ((3*R)^6) ≤ n+1) :
    R*y ≤ scanCut (n+1) h := by
  have hu := (Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1).2
  have hz : icbrtNat ((t+h)*genPrimorial (n+1)-1) ≤ scanCut (n+1) h := by
    apply (cube_head_iff _ _).mpr
    exact (icbrtNat_spec _).1.trans (Nat.sub_le_sub_right
      (Nat.mul_le_mul_right _ (Nat.add_le_add_right hu h)) 1)
  have hc := (m6_block_head (show 0 < 3*R by linarith) hn
    (fresh_past_width hh ht).le hh (le_refl _) hz).1
  refine le_trans (Nat.mul_le_mul_left R hy) ?_
  rw [show R*(3*(genPrimorial (n+1)).sqrt) = 3*R*(genPrimorial (n+1)).sqrt by ring]
  exact hc

theorem fresh_live {n h t : ℕ} (hp : TroughPass n h) (ht : t ∈ freshGaps n h) :
    ¬ Blocked (genPrimorial n) t h := by
  obtain ⟨y,_,hy,htest⟩ := hp
  dsimp only at htest
  have hbill := (trough_reduction _ _ _).mp htest t ht
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1
  have hw := genPrimorial_two_le n
  have he := split_balance (generatedStage_invariant n).2.2.1.symm hl (scan_cube hu) hy
  dsimp only at he
  have hs : 0 < blockPure (genPrimorial n) t h := by linarith
  rw [← prime_fiber_count (by linarith : 0 < genPrimorial n)] at hs
  obtain ⟨x,hx⟩ := Finset.card_pos.mp hs
  have hb := (Finset.mem_filter.mp hx).1
  exact fun hd => hd x (Finset.mem_filter.mp hb).1
    ((prime_lane_mem (board_lower hw hl hb).2).mp hx).2

theorem extend_gap_prefix {n h : ℕ} (hh : 1 ≤ h)
    (old : scanEnd n h < JhSq (genPrimorial n) h) (hp : TroughPass (n+1) h) :
    scanEnd (n+1) h < JhSq (genPrimorial (n+1)) h := by
  let j := JhSq (genPrimorial (n+1)) h
  obtain ⟨ht,hb,hg,_⟩ := first_gap_obstruction (genPrimorial_two_le (n+1)) hh
  by_contra! hj
  rcases le_or_gt (j*genPrimeAt (n+1)) (inheritedEnd n h) with hl|hl
  · have hq := (genPrimeAt_prime (n+1)).two_le
    have he := JhSq_height_mono (genPrimorial_two_le n) hh
      (Nat.le_mul_of_pos_right h (by linarith : 0 < genPrimeAt (n+1)))
    have ha := promoted_gap_floor (genPrimorial_two_le n) hq hh (hl.trans_lt ((inherited_prefix old).trans_le he))
    rw [← genPrimorial_succ] at ha
    exact (lt_irrefl j) ha
  · exact fresh_live hp (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ht,hj⟩,
      by simpa only [Nat.add_sub_cancel] using hl,hg⟩) hb

end

end ExactFlickerTheorem.Research.FirstWave

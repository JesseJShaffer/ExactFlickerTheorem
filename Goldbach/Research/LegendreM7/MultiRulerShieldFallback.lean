module

public import Goldbach.Research.JhObstruction.JhBoard
public import Goldbach.Research.JhObstruction.JhM6Vertical
public import Goldbach.Research.JhObstruction.JhShellGrid
public import Goldbach.Research.JhObstruction.JhMarkRelay
public import Goldbach.Research.JhObstruction.JhSquareGap
public import Goldbach.Research.JhObstruction.JhM6Split
public import Goldbach.Research.JhObstruction.JhHeadTurnover
public import Goldbach.Research.FLogCurves.StageRulers
public import Goldbach.Research.FLogCurves.HeadScales
public import Goldbach.Research.PairedContinuation.GCircuitDiodeAndRationalWeierstrassBridge
public import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
public import PrimePulseGenerator.RecursivePrimeWaveBankPromotion

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreM7

@[expose] public section

open FirstWave FLogPLogGLogCurves PrimePulseGenerator.RecursivePrimeWaveBankPromotion
open Goldbach.Research.PairedContinuation.GCircuitDiodeAndRationalWeierstrassBridge
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

variable {N n h : ℕ}

/-- A single level suffices. Overlapping levels never add prime counts. -/
theorem shield_fallback_shell_prime (_hn : 1 ≤ N)
    (hs : ∃ k, 1 ≤ markHeight (genPrimorial k) N ∧
      markStart (genPrimorial k) N < JhSq (genPrimorial k) (markHeight (genPrimorial k) N)) :
    ShellPrime N := by
  obtain ⟨k,hh,hg⟩ := hs
  exact marked_shell_prime (genPrimorial_two_le k) hh le_rfl hg

/-- Certificate format used by the finite replay. Cover every eligible
    earlier start through the chosen mark, including the mark itself. -/
theorem shield_by_prefix (hn : 1 ≤ N) (k : ℕ) (hh : 1 ≤ markHeight (genPrimorial k) N)
    (live : let W := genPrimorial k
            let H := markHeight W N
            ∀ t, 1 ≤ t → t ≤ markStart W N → SquareGap W t H →
              ∃ x ∈ spanW W t H, Nat.Prime x) : ShellPrime N := by
  refine shield_fallback_shell_prime hn ⟨k,hh,?_⟩
  by_contra! he
  obtain ⟨ht,hb,hg,_⟩ := first_gap_obstruction (genPrimorial_two_le k) hh
  obtain ⟨x,hx,hp⟩ := live _ ht he hg
  exact hb x hx hp

/-- The two marginal runs have less than one promoted wave apiece. -/
theorem shield_overhang {p W : ℕ} (hp : 0 < p) (hh : 0 < markHeight (p*W) N) :
    ∃ l r : ℕ, l < p ∧ r < p ∧
      markHeight W N = l + markHeight (p*W) N * p + r := by
  have hf : N*N/(p*W)+1 ≤ (N+1)*(N+1)/(p*W) := (Nat.lt_of_sub_pos hh).le
  obtain ⟨_,_,_,he,hl,hr⟩ := vertical_overhang hp rfl rfl hf
  refine ⟨_,_,hl,hr,?_⟩
  change (N+1)*(N+1)/W - (N*N/W+1) =
    _ + ((N+1)*(N+1)/(p*W) - (N*N/(p*W)+1)) * p + _
  rw [Nat.sub_mul]
  exact he.symm

theorem shield_height_step_down (hn : 1 ≤ n) (hh : h ≤ markHeight (genPrimorial n) N) :
    h * genPrimeAt n ≤ markHeight (genPrimorial (n-1)) N := by
  cases n with
  | zero => exact False.elim ((Nat.not_succ_le_zero _) hn)
  | succ k =>
    rw [genPrimorial_succ] at hh
    rcases Nat.eq_zero_or_pos h with he | he
    · rw [he,zero_mul]
      exact Nat.zero_le _
    obtain ⟨l,r,_,_,hb⟩ := shield_overhang (genPrimeAt_prime (k+1)).pos (he.trans_le hh)
    change h * genPrimeAt (k+1) ≤ markHeight (genPrimorial k) N
    rw [hb]
    exact (Nat.mul_le_mul_right _ hh).trans ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))

/-- At the largest fitting ruler W ≤ N the predecessor always fits a triple,
    even when a dual cannot be aligned at W. -/
theorem shield_triple_fit (hn : 1 ≤ n) (hw : genPrimorial n ≤ N) :
    3 ≤ markHeight (genPrimorial (n-1)) N := by
  have hi := genPrimeAt_strictMono (show 0 < n from hn)
  have hp : 3 ≤ genPrimeAt n := (genPrimeAt_prime 0).two_le.trans_lt hi
  have h1 : 1 ≤ markHeight (genPrimorial n) N :=
    half_width_fit ((genPrimorial_two_le n).trans' (by norm_num)) (by linarith)
  have he := shield_height_step_down hn h1
  rw [one_mul] at he
  exact hp.trans he

theorem shield_predecessor_prime (hn : 1 ≤ n) (hw : genPrimorial n ≤ N)
    (hh : 1 ≤ h) (ht : h ≤ 3)
    (hj : markStart (genPrimorial (n-1)) N < JhSq (genPrimorial (n-1)) h) :
    ShellPrime N := by
  have hf := ht.trans (shield_triple_fit hn hw)
  have hN := (genPrimorial_two_le n).trans hw
  exact shield_fallback_shell_prime (by linarith) ⟨n-1,hh.trans hf,
    hj.trans_le (JhSq_height_mono (genPrimorial_two_le _) hh hf)⟩

/-- Equal cuts give the same three reads. Only the overhang can add positions. -/
theorem shield_preserves_read {t z : ℕ} (ht : 1 ≤ t) (hz : genPrimeAt (n+2) ≤ z+1)
    (hh : h ≤ markHeight (genPrimorial (n+1)) N) (y : ℕ) :
    let W := genPrimorial n
    let V := genPrimorial (n+1)
    let p := genPrimeAt (n+1)
    let q := genPrimeAt (n+2)
    h*p ≤ markHeight W N ∧
    blockPure V t h = blockPure W (t*p) (h*p) ∧
    headSpill V t h q z y = headSpill W (t*p) (h*p) p z y ∧
    wideSpill V t h q z y = wideSpill W (t*p) (h*p) p z y :=
  ⟨shield_height_step_down (Nat.succ_pos _) hh,generated_vertical_read ht hz h y⟩

/-- A scaled ruler chosen by pLog simultaneously supplies the marked window and
    the cube headroom at the first fully contained block. -/
theorem shield_head_fit {R y : ℕ} (hh : 1 ≤ h)
    (hs : plog (2*N/(h+1)) = n+1) (hr : 0 < R) (hn : plog (R^6) ≤ n)
    (hy : y ≤ (genPrimorial n).sqrt) :
    let W := genPrimorial n
    h ≤ markHeight W N ∧ R*y ≤ icbrtNat ((markStart W N + h)*W-1) := by
  have hl := ((relay_stage_iff (Nat.succ_pos h) n N).mp hs).1
  have hw : 0 < genPrimorial n := lt_of_lt_of_le (by norm_num) (genPrimorial_two_le n)
  refine ⟨half_width_fit hw hl,?_⟩
  have he := relay_head_separation (show 2 ≤ h+1 by linarith) hs hr hn hh hy
  rw [sq] at he
  exact he

end
end ExactFlickerTheorem.Research.LegendreM7

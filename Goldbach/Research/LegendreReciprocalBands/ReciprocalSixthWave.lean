import Goldbach.Research.LegendreReciprocalBands.ReciprocalDepthRead
import Goldbach.Research.LegendreReciprocalBands.ReciprocalWaveRead
import Goldbach.Research.JhObstruction.JhSquareGap

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock FirstWave
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

variable {N W t h y z : ℕ}

/-- Use the integer cube roots of the root and of the last address.
    Their successor product crosses the entire square procession. -/
theorem sixth_cuts (N : ℕ) :
    let y := icbrtNat N
    let z := icbrtNat (N*N+2*N)
    y ≤ N ∧ z ≤ N ∧ N < (y+1)*(z+1) := by
  intro y z
  have hy : N < (y+1)^3 := (icbrtNat_spec N).2
  have hz : N*N+2*N < (z+1)^3 := (icbrtNat_spec (N*N+2*N)).2
  have hyN : y < N+1 := icbrtNat_lt_of_lt_cube (by nlinarith [Nat.zero_le (N^3)])
  have hzN : z < N+1 := icbrtNat_lt_of_lt_cube (by nlinarith [Nat.zero_le (N^3)])
  refine ⟨Nat.le_of_lt_succ hyN,Nat.le_of_lt_succ hzN,lt_of_not_ge fun hh => ?_⟩
  have h3 := Nat.pow_le_pow_left hh 3
  rw [mul_pow] at h3
  have hc := Nat.mul_lt_mul_of_lt_of_le hy
    ((Nat.le_add_right (N*N) (2*N)).trans hz.le) (by positivity)
  exact hc.not_ge (by rw [show N*(N*N) = N^3 by ring]; exact h3)

theorem wave_inside_shell (hg : SquareGap W t h) :
    spanW W t h ⊆ shellSet (t*W).sqrt := by
  intro x hx
  obtain ⟨hl,hu⟩ := mem_Ico.mp hx
  exact mem_Ioc.mpr ⟨hg.1.trans_le hl,by nlinarith [hu.trans_le hg.2]⟩

/-- Exact P-1 count on every aligned run fitting between consecutive squares.
    All credit beyond the distinct mixed table comes from the lower columns. -/
theorem sixth_wave_balance (hw : 0 < W) (hW : 2 ∣ W) (hg : SquareGap W t h) :
    let N := (t*W).sqrt
    let y := icbrtNat N
    let z := icbrtNat (N*N+2*N)
    let A := (board W t h).filter (isZRough y)
    blockPure W t h + sourceBill A z =
      A.card + (crossTable A z).card + ∑ x ∈ A, depthCredit N z x := by
  intro N y z A
  obtain ⟨hy,hz,he⟩ := sixth_cuts N
  have hf : board W t h ⊆ shellSet N :=
    fun _ hx => wave_inside_shell hg (mem_filter.mp hx).1
  have ha := screen_on_grid (y := y) hW hf
  have hb := cross_table_partial_head ha he (icbrtNat_spec (N*N+2*N)).2
  rw [screened_prime_read hw hf hy] at hb
  refine hb.trans ?_
  apply congrArg (A.card + (crossTable A z).card + ·)
  apply sum_congr rfl
  intro x hx
  obtain ⟨hl,ho,hc⟩ := ha x hx
  exact (sixth_depth_credit hl ho hc he (icbrtNat_spec N).2
    (icbrtNat_spec (N*N+2*N)).1 hz).symm

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

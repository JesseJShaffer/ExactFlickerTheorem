import ArcProjection
import ArcOnset
import CrossoverFloor
import Goldbach.Research.FLogCurves.RulerCuts
import Goldbach.Research.PairedContinuation.GCircuitDiodeAndRationalWeierstrassBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset FLogPLogGLogCurves Goldbach.Research.PairedContinuation.GCircuitDiodeAndRationalWeierstrassBridge
variable {m N : ℕ}

theorem arc_scale_floor (hm : m = plog (N*N+2*N)) (hp : 0 < m)
    (hn : 512*m^3 ≤ N) :
    2*N < arcScale m * (fullRows N).card := by
  let H := N/(128*m^2)
  have hs : 4*m ≤ H := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < 128*m^2)).mpr
    nlinarith only [hn]
  have hh : H ≤ N := Nat.div_le_self _ _
  have hk : 4*plog N ≤ 4*m := by
    rw [hm]
    exact Nat.mul_le_mul_left _ (plog_mono (by nlinarith))
  have hu : 8*(4*m)^2*H ≤ N := by
    rw [show 8*(4*m)^2 = 128*m^2 by ring]
    exact Nat.mul_div_le _ _
  have hw := arc_full_supply hh hs hk hu
  rw [←hm] at hw
  have ht : N < 128*m^2*(H+1) := Nat.lt_mul_div_succ _ (by positivity : 0 < 128*m^2)
  have hj : H+1 ≤ 2*H := by linarith
  have hq := ht.trans_le (Nat.mul_le_mul_left _ hj)
  unfold arcScale
  nlinarith only [hq,Nat.mul_le_mul_left m hw]

theorem arc_large_supply (hn : 2 ≤ N) (hm : arcScale (plog (N*N+2*N))^3 ≤ N) :
    8*N^2 < (fullRows N).card^3 := by
  let m := plog (N*N+2*N)
  have ht : pexp 1 = 2 := rfl
  have hp : 1 ≤ m := (plog_galois (by positivity : 0 < N*N+2*N) 1).mp (by rw [ht]; nlinarith)
  have hs : 8*m ≤ arcScale m := by
    unfold arcScale
    nlinarith [Nat.le_mul_of_pos_right (256*m) (Nat.two_pow_pos m)]
  have hw : 512*m^3 ≤ N := by
    rw [show 512*m^3 = (8*m)^3 by ring]
    exact (Nat.pow_le_pow_left hs _).trans hm
  have hh := Nat.pow_lt_pow_left (arc_scale_floor rfl hp hw) (by norm_num : 3 ≠ (0:ℕ))
  rw [mul_pow,mul_pow] at hh
  apply Nat.lt_of_mul_lt_mul_left (a := N)
  nlinarith only [hh,Nat.mul_le_mul_right ((fullRows N).card^3) hm]

theorem arc_eventual_supply (hn : arcScale 256 ^ 3 ≤ N) :
    8*N^2 < (fullRows N).card^3 := by
  have hh : 2 ≤ arcScale 256 ^ 3 := by norm_num [arcScale]
  exact arc_large_supply (hh.trans hn) (arc_eventual hn)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

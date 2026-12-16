import Goldbach.Research.FLogCurves.RulerSandwich
import Goldbach.limits.PureNDyadicPrimeSupply
import Goldbach.Research.FLogCurves.RulerCuts
import Goldbach.Research.PairedContinuation.GCircuitDiodeAndRationalWeierstrassBridge
import Goldbach.Research.PairedContinuation.ZeroDiscoveryGoldbach4WOverlapAndFLogPLogIntegerSandwichBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open FLogPLogGLogCurves
open Goldbach.Research.PairedContinuation.GCircuitDiodeAndRationalWeierstrassBridge
open Goldbach.Research.PairedContinuation.ZeroDiscoveryGoldbach4WOverlapAndFLogPLogIntegerSandwichBridge

def arcScale (m : ℕ) := 256*m*2^m

theorem arc_factorial_step {n i j : ℕ} (hn : 4 ≤ n) (hi : 2^i ≤ n.factorial)
    (hj : n*2^j ≤ 4^n*(2^i)^2) : 2^j ≤ (2*n).factorial := by
  have hh : (2*n).factorial = n.centralBinom*(n.factorial)^2 := by
    simpa only [flexp_eq_factorial,Goldbach.limits.PureNDyadicPrimeSupply.centralBinomial,
      Nat.centralBinom_eq_two_mul_choose] using central_factor n
  rw [hh]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < n by linarith)
  rw [←mul_assoc]
  exact hj.trans (Nat.mul_le_mul (Nat.four_pow_lt_mul_centralBinom n hn).le
    (Nat.pow_le_pow_left hi _))

theorem arc_double_price {n i j h : ℕ} (hn : n = 2^h) (he : h+j ≤ 2*n+i*2) :
    n*2^j ≤ 4^n*(2^i)^2 := by
  calc
    _ = 2^(h+j) := by rw [pow_add,←hn]
    _ ≤ 2^(2*n+i*2) := Nat.pow_le_pow_right (by norm_num) he
    _ = _ := by rw [pow_add,pow_mul,pow_mul]; rfl

theorem arc_factorial_base : arcScale 256 ^ 6 ≤ Nat.factorial 256 := by
  have h1 : 2^117 ≤ Nat.factorial 32 := by norm_num [Nat.factorial]
  have h2 : 2^293 ≤ Nat.factorial (2*32) :=
    arc_factorial_step (by norm_num) h1 (arc_double_price (h := 5) rfl (by norm_num))
  have h3 : 2^708 ≤ Nat.factorial (2*64) :=
    arc_factorial_step (by norm_num) h2 (arc_double_price (h := 6) rfl (by norm_num))
  have h4 : 2^1665 ≤ Nat.factorial (2*128) :=
    arc_factorial_step (by norm_num) h3 (arc_double_price (h := 7) rfl (by norm_num))
  have he : arcScale 256 ^ 6 = 2^((8+8+256)*6) := by
    rw [pow_mul,pow_add,pow_add]
    rfl
  rw [he]
  have hs (a b c : ℕ) (h : a ≤ b) (hg : 2^b ≤ c) : 2^a ≤ c :=
    (Nat.pow_le_pow_right Nat.zero_lt_two h).trans hg
  exact hs _ 1665 _ (by norm_num) h4

theorem arc_factorial_bound {m : ℕ} (hm : 256 ≤ m) :
    arcScale m ^ 6 ≤ m.factorial := by
  induction m,hm using Nat.le_induction with
  | base => exact arc_factorial_base
  | succ n hn ih =>
    have h : 8*arcScale (n+1) ≤ 17*arcScale n := by
      unfold arcScale
      rw [pow_succ]
      nlinarith only [Nat.mul_le_mul_right (2^n) (show 16 ≤ n by linarith)]
    have ht : (17:ℕ)^6 ≤ 8^6*(n+1) := by norm_num; linarith
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (8:ℕ)^6 by norm_num)
    rw [←mul_pow,Nat.factorial_succ,←mul_assoc]
    refine (Nat.pow_le_pow_left h _).trans ?_
    rw [mul_pow]
    exact Nat.mul_le_mul ht ih

theorem arc_scale_monotone : Monotone arcScale := by
  intro m n h
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ h) (Nat.pow_le_pow_right (by norm_num) h)

theorem arc_eventual {N : ℕ} (hn : arcScale 256 ^ 3 ≤ N) :
    arcScale (plog (N*N+2*N)) ^ 3 ≤ N := by
  let U := N*N+2*N
  have hx : 0 < N := lt_of_lt_of_le (by unfold arcScale; positivity) hn
  have hu : 0 < U := by unfold U; positivity
  rcases le_total (plog U) 256 with h|h
  · exact (Nat.pow_le_pow_left (arc_scale_monotone h) _).trans hn
  have hb : (plog U).factorial ≤ U := by
    rw [←flexp_eq_factorial]
    exact (flog_galois hu _).mpr ((Nat.le_succ _).trans (plog_lt_flog hu))
  have hs : (arcScale (plog U)^3)^2 ≤ U := by
    rw [←pow_mul]
    exact (arc_factorial_bound h).trans hb
  exact Nat.le_of_lt_succ (lt_of_not_ge fun he =>
    (show U < (N+1)^2 by unfold U; nlinarith).not_ge ((Nat.pow_le_pow_left he 2).trans hs))

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

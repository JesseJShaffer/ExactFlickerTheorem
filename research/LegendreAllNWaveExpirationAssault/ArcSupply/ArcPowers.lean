import ArcOnset
import ArcFloor
import CrossoverFloor
import Goldbach.Research.FLogCurves.RulerCuts
import Goldbach.Research.PairedContinuation.GCircuitDiodeAndRationalWeierstrassBridge
import Goldbach.Research.PairedContinuation.ZeroDiscoveryGoldbach4WOverlapAndFLogPLogIntegerSandwichBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open FLogPLogGLogCurves
open Goldbach.Research.PairedContinuation.GCircuitDiodeAndRationalWeierstrassBridge
open Goldbach.Research.PairedContinuation.ZeroDiscoveryGoldbach4WOverlapAndFLogPLogIntegerSandwichBridge

def arcRung (k : ℕ) := 2*(2^(4*k))^2

variable {k N m : ℕ}

theorem arc_short_scale (hm : 12 ≤ m) : arcScale m ≤ 2^(2*m) := by
  have h : 256*m ≤ 2^m := by
    induction m,hm using Nat.le_induction with
    | base => norm_num
    | succ n hh ih => rw [pow_succ]; linarith
  rw [two_mul,pow_add]
  exact Nat.mul_le_mul_right _ h

theorem arc_rung_cost (hk : 3 ≤ k) (hm : arcRung k ≤ m) :
    (arcScale m)^(2*k) ≤ m.factorial := by
  let a := 2^(4*k)
  have ha : 4 ≤ a := (show 4 ≤ 2^2 by norm_num).trans
    (Nat.pow_le_pow_right Nat.zero_lt_two (by linarith))
  change 2*a^2 ≤ m at hm
  have hb : a^2 ≤ m := by linarith
  calc
    _ ≤ (2^(2*m))^(2*k) := Nat.pow_le_pow_left (arc_short_scale (by nlinarith)) _
    _ = a^m := by unfold a; rw [←pow_mul,←pow_mul]; ring_nf
    _ ≤ (a^2)^(m-a^2) := by
      rw [←pow_mul a 2 (m-a^2)]
      exact Nat.pow_le_pow_right (show 0 < a by linarith) (by linarith [Nat.sub_add_cancel hb])
    _ ≤ (a^2).factorial*(a^2)^(m-a^2) := Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
    _ ≤ _ := Nat.factorial_mul_pow_sub_le_factorial hb

theorem arc_power_room (hk : 3 ≤ k) (hn : arcScale (arcRung k)^k ≤ N) :
    arcScale (plog (N*N+2*N))^k ≤ N := by
  let U := N*N+2*N
  have hx : 0 < N := lt_of_lt_of_le (by unfold arcScale arcRung; positivity) hn
  have hu : 0 < U := by unfold U; positivity
  rcases le_total (plog U) (arcRung k) with h|h
  · exact (Nat.pow_le_pow_left (arc_scale_monotone h) _).trans hn
  have hb : (plog U).factorial ≤ U := by
    rw [←flexp_eq_factorial]
    exact (flog_galois hu _).mpr ((Nat.le_succ _).trans (plog_lt_flog hu))
  have hs : (arcScale (plog U)^k)^2 ≤ U := by
    rw [←pow_mul, mul_comm k]
    exact (arc_rung_cost hk h).trans hb
  exact Nat.le_of_lt_succ (lt_of_not_ge fun he =>
    (show U < (N+1)^2 by unfold U; nlinarith).not_ge ((Nat.pow_le_pow_left he 2).trans hs))

/-- Every fixed integer power gives a separate unconditional lower bound
on the number of different full denominators. -/
theorem arc_all_powers (hk : 3 ≤ k) (hN : 2 ≤ N) (hn : arcScale (arcRung k)^k ≤ N) :
    2^k*N^(k-1) < (fullRows N).card^k := by
  let m := plog (N*N+2*N)
  have hp : 1 ≤ m := (plog_galois (by positivity : 0 < N*N+2*N) 1).mp
    (by rw [show pexp 1 = 2 by rfl]; nlinarith)
  have hs : 8*m ≤ arcScale m := by
    unfold arcScale
    nlinarith [Nat.le_mul_of_pos_right (256*m) (Nat.two_pow_pos m)]
  have hroom := arc_power_room hk hn
  have hw : 512*m^3 ≤ N := by
    rw [show 512*m^3 = (8*m)^3 by ring]
    exact (Nat.pow_le_pow_left hs _).trans ((Nat.pow_le_pow_right (by linarith) hk).trans hroom)
  have hh := Nat.pow_lt_pow_left (arc_scale_floor rfl hp hw) (show k ≠ 0 by linarith)
  rw [mul_pow,mul_pow] at hh
  apply Nat.lt_of_mul_lt_mul_right (a := N)
  rw [mul_assoc,←pow_succ,Nat.sub_add_cancel (show 1 ≤ k by linarith),mul_comm _ N]
  exact hh.trans_le (Nat.mul_le_mul_right _ hroom)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

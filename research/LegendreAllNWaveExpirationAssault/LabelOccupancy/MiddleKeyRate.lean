import RungWeight
import LagBudget
import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
variable {N s a z : ℕ}

theorem middle_rung_fit (hs : 4 ≤ s) (hb : s < 2^(a+1))
    (hz : z^3 ≤ (s+1)^4) : z ≤ 2^((a+4)/3)*s := by
  have ha : a+2 ≤ (a+4)/3*3 := by
    have h := Nat.lt_div_mul_add (a:=a+4) (show 0 < 3 by norm_num)
    linarith
  have he : (s+1)^3 ≤ 2*s^3 := by
    nlinarith only [Nat.pow_le_pow_left (show 4*(s+1) ≤ 5*s by linarith) 3,
      Nat.zero_le (s^3)]
  have ht := Nat.mul_le_mul he (show s+1 ≤ 2^(a+1) from hb)
  apply le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by positivity)
  rw [mul_pow,←pow_mul]
  refine hz.trans ?_
  rw [pow_succ]
  apply ht.trans
  rw [show 2*s^3*2^(a+1) = 2^(a+2)*s^3 by rw [pow_succ 2 (a+1)];ring]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) ha)

theorem rung_slack (ha : 4 ≤ a) : a+10 ≤ 2^a := by
  induction a, ha using Nat.le_induction with
  | base => norm_num
  | succ a _ ih => rw [pow_succ]; linarith

/-- A finite, explicit rate for the full key mass. -/
theorem key_mass_rate (hn : 256 ≤ N) :
    let a := Nat.log 2 N.sqrt
    3*(a:ℚ)*keyMass N ≤ a+11 := by
  let s := N.sqrt
  let a := Nat.log 2 s
  let d := (a+4)/3
  have hs : 16 ≤ s := Nat.le_sqrt.mpr hn
  have hp : 0 < s := by linarith
  have ha : 4 ≤ a := Nat.le_log_of_pow_le (by norm_num) hs
  have hb : 2^a ≤ s := Nat.pow_log_le_self _ hp.ne'
  have hz : (gridRoot N)^3 ≤ (s+1)^4 := by
    have hl : N+1 ≤ (s+1)*(s+1) := Nat.lt_succ_sqrt N
    apply le_trans (icbrtNat_spec (N*N+2*N)).1
    nlinarith only [Nat.mul_le_mul hl hl]
  have hd : gridRoot N ≤ 2^d*s :=
    middle_rung_fit (by linarith : 4 ≤ s) (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) s) hz
  have h1 : (a:ℚ)*s*keyMass N ≤ (s+1:ℚ)*(d+2:ℚ) :=
    rung_predecessor_bound hb (filter_subset _ _) (fun _ h => (mem_filter.mp h).2) hd
  have h2 : 3*(d+2:ℚ) ≤ a+10 := by
    exact_mod_cast (show 3*(d+2) ≤ a+10 by unfold d; linarith [Nat.div_mul_le_self (a+4) 3])
  have h3 : (a:ℚ)+10 ≤ s := by exact_mod_cast (rung_slack ha).trans hb
  change 3*(a:ℚ)*keyMass N ≤ a+11
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℚ) < s)
  nlinarith only [h1,h3,mul_le_mul_of_nonneg_left h2 (show 0 ≤ (s:ℚ)+1 by positivity)]

theorem half_key_mass (hn : 2^44 ≤ N) : keyMass N ≤ 1/2 := by
  have h := key_mass_rate (show 256 ≤ N by linarith)
  have ha : 22 ≤ Nat.log 2 N.sqrt := Nat.le_log_of_pow_le (by norm_num) (Nat.le_sqrt.mpr hn)
  have he : (22:ℚ) ≤ Nat.log 2 N.sqrt := by exact_mod_cast ha
  dsimp only at h
  nlinarith

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

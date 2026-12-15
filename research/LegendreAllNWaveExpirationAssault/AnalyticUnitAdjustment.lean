import AnalyticOwnerIdentity
import AnalyticExteriorLift
import AnalyticOutsideCost
import AnalyticPivotRates
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


noncomputable def primeRise (W : ℕ) :=
  ∑ p ∈ W.primeFactors, Real.log p/((p:ℝ)-1)

noncomputable def adjustedRead (N H L W d : ℕ) :=
  (W:ℝ)*d*rulerRead N H L W d -
    W.totient*(outsideLog N H L 1 + (L:ℝ)*H*(primeRise W - Real.log d))

theorem prime_rise_step {W q : ℕ} (hw : 1 ≤ W) (hq : q.Prime) (hc : q.Coprime W) :
    primeRise (q*W) = Real.log q/((q:ℝ)-1) + primeRise W := by
  have hv : q ∉ W.primeFactors :=
    fun h => (hq.coprime_iff_not_dvd.mp hc) (Nat.mem_primeFactors.mp h).2.1
  rw [primeRise,Nat.primeFactors_mul hq.ne_zero (Nat.ne_of_gt hw),hq.primeFactors,
    singleton_union,sum_insert hv,primeRise]

theorem adjusted_read_step {W q d : ℕ} (hw : 1 ≤ W) (hd : 1 ≤ d)
    (hq : q.Prime) (hc : q.Coprime W) (hdq : q.Coprime d) (N H L : ℕ) :
    adjustedRead N H L (q*W) d =
      q*adjustedRead N H L W d - adjustedRead N H L W (q*d) := by
  have hq1 : (1:ℝ) < q := by exact_mod_cast hq.one_lt
  have hd1 : (0:ℝ) < d := by exact_mod_cast hd
  have hv : (0:ℝ) < q := by linarith only [hq1]
  have hr : (q:ℝ)-1 ≠ 0 := (sub_pos.mpr hq1).ne'
  unfold adjustedRead
  rw [ruler_read_promote hd hq hdq,Nat.totient_mul hc,Nat.totient_prime hq,
    prime_rise_step hw hq hc,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hq.pos,
    Nat.cast_one,Real.log_mul hv.ne' hd1.ne']
  field_simp
  ring

theorem adjusted_read_start {F N e d H L : ℕ} (hf : 2 ≤ F)
    (he : 2840 ≤ e) (hs : F^e ≤ N)
    (hd : 1 ≤ d) (hd' : d ≤ F) (hh : H+L ≤ 2*N) :
    (F:ℝ)^2 * |adjustedRead N H L 1 d| ≤ transferCost N := by
  have hu : adjustedRead N H L 1 d =
      -(outsideLog N H L 1 - d*outsideLog N H L d - L*H*Real.log d) := by
    rw [adjustedRead,ruler_read_first hd,primeRise,Nat.primeFactors_one,sum_empty,
      Nat.totient_one,Nat.cast_one]
    ring
  rw [hu,abs_neg]
  exact exterior_log_lift hf he hs hd hd' hh

theorem transfer_nonneg (N : ℕ) : 0 ≤ transferCost N := by
  unfold transferCost
  have := source_rate_nonneg N
  positivity

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

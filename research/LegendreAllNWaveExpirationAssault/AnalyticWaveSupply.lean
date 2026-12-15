import GeneratedSupply
import Goldbach.Research.JhObstruction.JhHeadTurnover
import Goldbach.Research.JhObstruction.JhBoard
import Goldbach.Research.JhObstruction.JhSquareGap
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Filter Finset

/-- The precision is fixed before choosing the lower threshold for the whole tail. -/
theorem relative_mark_tail (r : ℕ) (hr : 1 ≤ r) :
    ∃ M : ℕ, 2 ≤ M ∧ ∀ x : ℕ, M ≤ x →
      (r:ℝ)*|Chebyshev.theta x - x| < x := by
  have ht := Chebyshev.tendsto_theta_div_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have h0 : (0:ℝ) < r := by exact_mod_cast hr
  obtain ⟨m,hm⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp ht) (1/(r:ℝ)) (by positivity))
  refine ⟨max m 2,le_max_right _ _,fun x hx => ?_⟩
  have hpos : (0:ℝ) < x := by exact_mod_cast (show 0 < x by linarith [(max_le_iff.mp hx).2])
  have h : dist (Chebyshev.theta x / x) 1 < (1:ℝ)/r := hm x (max_le_iff.mp hx).1
  rw [Real.dist_eq,div_sub_one hpos.ne',abs_div,abs_of_pos hpos,
    div_lt_div_iff₀ hpos h0] at h
  linarith only [h]

theorem mark_raise {K X Y : ℕ} (hx : X < Y) (hr : X ≤ K*(Y-X))
    (ha : (8*K+4 : ℝ) * |Chebyshev.theta X-X| < X)
    (hb : (8*K+4 : ℝ) * |Chebyshev.theta Y-Y| < Y) :
    3*((Y:ℝ)-X) < 4*(Chebyshev.theta Y - Chebyshev.theta X) := by
  have he : (X:ℝ) ≤ K*((Y:ℝ)-X) := by
    rw [← Nat.cast_sub hx.le]
    exact_mod_cast hr
  have hk : (0:ℝ) < 2*K+1 := by positivity
  apply lt_of_mul_lt_mul_left _ hk.le
  have hd : (0:ℝ) ≤ 8*K+4 := by positivity
  linarith only [ha,hb,he,
    mul_le_mul_of_nonneg_left (le_abs_self (Chebyshev.theta X - X)) hd,
    mul_le_mul_of_nonneg_left (neg_le_abs (Chebyshev.theta Y - Y)) hd]

theorem mark_width {X Y : ℕ} (hxy : X ≤ Y) :
    4*(Chebyshev.theta Y - Chebyshev.theta X) ≤
      3 * ((Nat.log 2 Y : ℝ) + 1) * ((Y.primesLE \ X.primesLE).card : ℝ) := by
  rw [Chebyshev.theta_eq_sum_primesLE_log,Chebyshev.theta_eq_sum_primesLE_log,
    ← sum_sdiff (Nat.primesLE_mono hxy),add_sub_cancel_right,Finset.mul_sum,mul_comm (3*_)]
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun p hp => ?_
  have hv := Nat.mem_primesLE.mp (mem_sdiff.mp hp).1
  have hs : (p:ℝ) < 2^(Nat.log 2 Y+1) := by
    exact_mod_cast hv.1.trans_lt (Nat.lt_pow_succ_log_self (by norm_num : 1<2) Y)
  have hl := Real.log_lt_log (by exact_mod_cast hv.2.pos : (0:ℝ) < p) hs
  rw [Real.log_pow,Nat.cast_add,Nat.cast_one] at hl
  have h2 : Real.log 2 < 3/4 := Real.log_two_lt_d9.trans (by norm_num)
  linarith only [hl,mul_lt_mul_of_pos_left h2 (show (0:ℝ) < Nat.log 2 Y+1 by positivity)]

theorem eventual_interval_supply (K : ℕ) :
    ∃ M : ℕ, 2 ≤ M ∧ ∀ X Y : ℕ, M ≤ X → X < Y → X ≤ K*(Y-X) →
      Y-X < (Nat.log 2 Y+1)*(Y.primesLE \ X.primesLE).card := by
  obtain ⟨M,hM,h⟩ := relative_mark_tail (8*K+4) (by linarith)
  push_cast at h
  refine ⟨M,hM,fun X Y hX hY hK => ?_⟩
  have hi := (mark_raise hY hK (h X hX) (h Y (hX.trans hY.le))).trans_le (mark_width hY.le)
  have hr : (↑(Y-X) : ℝ) < (Nat.log 2 Y+1 : ℝ) * ((Y.primesLE \ X.primesLE).card : ℝ) := by
    rw [Nat.cast_sub hY.le]
    linarith only [hi]
  exact_mod_cast hr

open FirstWave PrimePulseGenerator.RecursivePrimeWaveBankPromotion

/-- All lengths simultaneously, with the scale multiplier chosen before the stage. -/
theorem unbounded_generated_ratio (K : ℕ) :
    ∃ M : ℕ, ∀ n : ℕ, M ≤ n → ∀ h : ℕ, 1 ≤ h →
      (K*h+1 ≤ Jh (genPrimorial n) h ∧ K*h+1 ≤ JhSq (genPrimorial n) h) ∧
      (∀ t : ℕ, 1 ≤ t → t ≤ K*h →
        h*genPrimorial n <
          (Nat.log 2 ((t+h)*genPrimorial n)+1)*blockPure (genPrimorial n) t h) := by
  obtain ⟨M,_,hs⟩ := eventual_interval_supply K
  exact ⟨M,fun _ hn _ hh =>
    ⟨generated_limit hs hn hh,fun _ ht hk => generated_supply hs hn ht hh hk⟩⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

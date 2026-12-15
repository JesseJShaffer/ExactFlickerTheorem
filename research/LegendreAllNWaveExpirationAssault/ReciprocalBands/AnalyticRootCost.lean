import AnalyticTerminalBill
import ReciprocalRootCover
import ReciprocalRootWindows
import ReciprocalRootRoom
import Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset
open Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge

noncomputable section

variable {N b y d j m : ℕ}

theorem root_harmonic_upper (D : ℕ) : (harmonicQ D:ℝ) ≤ (D:ℝ) := by
  unfold harmonicQ
  rw [Rat.cast_sum]
  have he : (∑ _ ∈ Icc 1 D, (1:ℝ)) = D := by simp
  refine le_trans (sum_le_sum fun i hi => ?_) he.le
  have h : 1 ≤ (i:ℝ) := by exact_mod_cast (mem_Icc.mp hi).1
  push_cast
  exact div_le_self (by norm_num) h

theorem root_cost_scalar {V Z B L J R : ℝ} (hv : 0 ≤ V) (hz : 30 ≤ Z)
    (hc : B*Z^2 ≤ 2*V*Z + (Z + 4*R)) (hd : Z ≤ R) (hr : R ≤ V)
    (hb : 0 ≤ B) (hl : L ≤ 6*J*Z) (hj : 0 ≤ J) :
    B*L ≤ 13*V*J := by
  have hw : B*Z ≤ 13/6*V := by
    apply le_of_mul_le_mul_right _ (by linarith : 0 < Z)
    linarith only [hc,hd,hr,mul_le_mul_of_nonneg_right hz hv]
  linarith only [mul_le_mul_of_nonneg_left hl hb,mul_le_mul_of_nonneg_right hw hj]

theorem root_column_cost (hn : 1 ≤ N) (hy : y^(2*d+1) ≤ N*N)
    (h1 : 1 ≤ y) (hl : 120 ≤ Real.log y) (hj : j ∈ Icc 1 d)
    (hm : m ∈ rootColumns b y j) :
    (rootCost N m:ℝ)*Real.log N ≤ 13*N*(j:ℝ)*(1/(m:ℝ)) := by
  let D := columnDepth N m
  let Z : ℝ := harmonicQ D
  obtain ⟨hsm,hs,hu,hh⟩ := root_room hy h1 (mem_Icc.mp hj).2 hm
  have hmp := (column_size hm).1
  have hc := terminal_column_bound N D hmp
  have ht : (D:ℝ)^2 ≤ N*(1/(m:ℝ)) := by
    rw [←mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
    exact_mod_cast hs
  have hd : Z ≤ (D:ℝ)^2 := by
    have h : 1 ≤ (D:ℝ) :=
      by exact_mod_cast (Nat.sqrt_pos.mpr (Nat.div_pos hsm hmp) : 1 ≤ D)
    exact (root_harmonic_upper D).trans (by nlinarith)
  have hv := log_rung_below D
  have hz : 30 ≤ Z := by
    have h := Real.log_le_log (by exact_mod_cast h1 : 0 < (y:ℝ))
      (show (y:ℝ) ≤ ((D:ℝ)+1)^4 by exact_mod_cast hu.le)
    rw [Real.log_pow] at h
    norm_num at h
    unfold Z
    linarith only [hv,hl,h]
  have hj' : 1 ≤ (j:ℝ) := by exact_mod_cast (mem_Icc.mp hj).1
  have hp : Real.log N ≤ 6*(j:ℝ)*Z := by
    have h := Real.log_le_log (by exact_mod_cast hn : 0 < (N:ℝ))
      (show (N:ℝ) ≤ ((D:ℝ)+1)^(4*j+2) by exact_mod_cast hh.le)
    rw [Real.log_pow] at h
    push_cast at h
    exact h.trans ((mul_le_mul_of_nonneg_left hv (by positivity)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by linarith : 0 ≤ Z)))
  have hpos : 0 ≤ (rootCost N m:ℝ) := by
    exact_mod_cast ((Nat.cast_nonneg _).trans (exterior_cost hmp hsm))
  have he := root_cost_scalar (V := (N:ℝ)*(1/(m:ℝ))) (by positivity) hz
    (by unfold rootCost; dsimp [D,Z] at hc ⊢; simpa only [mul_assoc] using hc :
      (rootCost N m:ℝ)*Z^2 ≤ 2*((N:ℝ)*(1/(m:ℝ)))*Z+(Z+4*(D:ℝ)^2))
    hd ht hpos hp (Nat.cast_nonneg j)
  exact he.trans_eq (by ring)

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

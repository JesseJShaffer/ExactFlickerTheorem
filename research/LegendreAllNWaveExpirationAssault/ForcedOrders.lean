import DistinctGrowth
import DistinctLabelProducts
import ColumnSupport
import ColumnTranspose
import OctaveObstruction
import LabelEnergy
import TripleSurplus
import PrefixColumns
import Goldbach.Research.JhObstruction.JhMarkRelay
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset FirstWave

def orderRange (N : ℕ) := N / (320000 * (Nat.log 2 N)^3)

theorem orderRange_sqrt {N : ℕ} (hn : 2^128 ≤ N) : N.sqrt ≤ orderRange N := by
  have hk := Nat.le_log_of_pow_le (by norm_num : 1 < 2) hn
  apply (Nat.le_div_iff_mul_le (by positivity)).mpr
  have ht : 320000 * (Nat.log 2 N)^3 ≤ N.sqrt :=
    le_trans (Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_right (by linarith)
      (by norm_num))) (octave_root hn)
  exact (Nat.mul_le_mul_left N.sqrt ht).trans (Nat.sqrt_le N)

theorem label_cost_control {N : ℕ} (hn : 2^128 ≤ N) (K : ℕ)
    {j : ℕ} (hj : j ≤ orderRange N) :
    32*(j:ℤ)*(∑ p ∈ columnLabels N, labelRead N K p ^ 2) ≤ ((N:ℤ)^2)^2 ∧
    ∀ p : ℕ, 8*(j:ℤ)*|labelRead N K p| ≤ (N:ℤ)^2 := by
  have hk := Nat.le_log_of_pow_le (by norm_num : 1 < 2) hn
  have hv : 320000 * (Nat.log 2 N)^3 * j ≤ N := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le (by positivity)).mp hj
  have ht : 320000 * (Nat.log 2 N : ℤ)^3 * j ≤ N := by exact_mod_cast hv
  have hl : 320 * Nat.log 2 N * j ≤ N :=
    le_trans (Nat.mul_le_mul_right j (Nat.mul_le_mul (by norm_num)
      (Nat.le_self_pow (by norm_num) _))) hv
  have hl' : 320 * (Nat.log 2 N : ℤ) * j ≤ N := by exact_mod_cast hl
  have hd : N ≤ 2*N := by linarith
  constructor
  · linarith only [mul_le_mul_of_nonneg_left (label_square_cap hn le_rfl hd K)
      (Nat.cast_nonneg (α:=ℤ) j),mul_le_mul_of_nonneg_right ht
        (show 0 ≤ (N:ℤ)^3 by positivity)]
  intro p
  linarith only [mul_le_mul_of_nonneg_left (label_read_cap hn le_rfl hd K p)
    (Nat.cast_nonneg (α:=ℤ) j),mul_le_mul_of_nonneg_right hl' (Nat.cast_nonneg (α:=ℤ) N)]

theorem pressure_orders {N K : ℕ} (hn : 2^128 ≤ N) (hk : K ≤ N)
    (he : (N:ℤ)^2 ≤ 2*cutExcess N K) {j : ℕ} (hj : j ≤ orderRange N) :
    0 < distinctRead (labelRead N K) j (columnLabels N) ∧
    (N:ℤ)^2 * distinctRead (labelRead N K) j (columnLabels N) ≤
      4 * distinctRead (labelRead N K) (j+1) (columnLabels N) := by
  obtain ⟨ha,hb⟩ := label_cost_control hn K hj
  rw [transpose_cut hk] at he
  obtain ⟨hp,hu,_⟩ := distinct_growth (by
    have : 0<N := by linarith
    positivity) he j ha
    (fun p _ => hb p)
  exact ⟨hp,hu⟩

theorem missed_orders {N K : ℕ} (hn : 2^128 ≤ N) (hd : ¬ShellPrime N) (hk : K ≤ N)
    (hl : 7*N ≤ 8*K) {j : ℕ} (hj : j ≤ orderRange N) :
    (N:ℤ)^(2*j) ≤ 4^j * distinctRead (labelRead N K) j (columnLabels N) := by
  induction j with
  | zero => simp [distinctRead]
  | succ j ih =>
    have hj' := (Nat.le_succ j).trans hj
    have hh := (pressure_orders hn hk (broad_cut_cost (by linarith) hd hk hl) hj').2
    rw [Nat.mul_succ,pow_add,pow_succ (4:ℤ)]
    linarith only [mul_le_mul_of_nonneg_right (ih hj') (sq_nonneg (N:ℤ)),
      mul_le_mul_of_nonneg_left hh (show 0 ≤ (4:ℤ)^j by positivity)]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

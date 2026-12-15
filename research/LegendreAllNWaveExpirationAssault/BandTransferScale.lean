import StackedPressure
import PrefixColumns
import Goldbach.Research.JhObstruction.JhMarkRelay
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

open FirstWave

def turnScale (N : ℕ) := 2^(Nat.log 2 N/34)

theorem block_floor {N : ℕ} (hl : 1020 ≤ Nat.log 2 N) :
    16*(turnScale N)^33 ≤ N ∧ 336000*(Nat.log 2 N+1) ≤ turnScale N ∧
      16*262144^33 ≤ N := by
  let j := Nat.log 2 N/34
  have hj : 30 ≤ j := (Nat.le_div_iff_mul_le (by norm_num : 0 < 34)).mpr hl
  have hh : 34*j ≤ Nat.log 2 N := Nat.mul_div_le _ _
  have hv : Nat.log 2 N+1 ≤ 34*(j+1) := by
    have h := (Nat.div_lt_iff_lt_mul (by norm_num : 0 < 34)).mp (Nat.lt_succ_self j)
    linarith
  have hpos : N ≠ 0 := fun h => by simp [h] at hl
  have he : 16*turnScale N^33 ≤ N := by
    change 2^4*(2^j)^33 ≤ N
    rw [←pow_mul,←pow_add]
    exact (Nat.pow_le_pow_right (by norm_num : 0 < 2)
      (by linarith : 4+j*33 ≤ Nat.log 2 N)).trans (Nat.pow_log_le_self _ hpos)
  have ha : ∀ k : ℕ, 30 ≤ k → 336000*(34*(k+1)) ≤ 2^k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ n _ ih => rw [pow_succ]; linarith
  have hc := (Nat.mul_le_mul_left 336000 hv).trans (ha j hj)
  refine ⟨he,hc,?_⟩
  have hd : 262144 ≤ turnScale N := by unfold turnScale; exact (by linarith only [hc,hl] : 262144 ≤ 2^j)
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd 33)).trans he

theorem short_cut_edges {N : ℕ} (hl : 1020 ≤ Nat.log 2 N) :
    5 ≤ N/turnScale N ∧ N ≤ turnScale N*(N/turnScale N+1) := by
  obtain ⟨hs,ht,_⟩ := block_floor hl
  have hp : 0 < turnScale N := by linarith
  refine ⟨(Nat.le_div_iff_mul_le hp).mpr ?_,?_⟩
  · linarith only [Nat.le_self_pow (by norm_num : 33 ≠ 0) (turnScale N),hs,hp]
  rw [mul_comm]
  exact ((Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)).le

theorem full_pressure {N : ℕ} (hn : 16*262144^33 ≤ N) (hd : ¬ ShellPrime N) :
    11*(N:ℤ)^2 < 3*cutExcess N N := by
  have he := stacked_effective hn hd (by linarith : N ≤ 2*N) le_rfl
  have hp : 0 < (N:ℤ) := by exact_mod_cast (lt_of_lt_of_le (by positivity) hn : 0 < N)
  apply lt_of_mul_lt_mul_left _ hp.le
  linarith only [he]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

import OwnerPairs
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

def rimCut (N D : ℕ) := (N+2)/D

theorem rim_cut_bracket {N D : ℕ} (hd : 2 ≤ D) (hn : D ≤ N) :
    let J := rimCut N D
    1 ≤ J ∧ J ≤ N ∧ D*J ≤ 2*N ∧ N ≤ 2*(D*J) ∧ N ≤ D*(J+1) := by
  intro J
  have hp : 0 < D := by linarith
  have hj : 1 ≤ J := (Nat.le_div_iff_mul_le hp).mpr (by linarith)
  have hh : D*J ≤ N+2 := Nat.mul_div_le ..
  have hu : N+2 < D*(J+1) := Nat.lt_mul_div_succ (N+2) hp
  have ho := Nat.mul_le_mul_left D hj
  refine ⟨hj,?_,by linarith,by linarith,by linarith⟩
  linarith only [Nat.mul_le_mul_right J hd,hh,hn,hd]

/-- No missed boundary address when the exterior source cutoff and
the cofactor cutoff change hands. -/
theorem near_owner_source {N D : ℕ} {v : ℕ × ℕ} (hd : 1 ≤ D)
    (hv : v ∈ ownerPairs N) (hj : rimCut N D < v.2+1) : v.1 ≤ N*D := by
  have hx := (paid_pair_spec hv).2.2.2.2.2
  have ht := (Nat.div_lt_iff_lt_mul hd).mp hj
  apply le_of_mul_le_mul_right _ (Nat.succ_pos v.2)
  rw [mul_assoc N D, mul_comm D]
  apply hx.trans
  rw [mul_comm 2 N, ←mul_add]
  exact Nat.mul_le_mul_left N ht.le

theorem remote_owner_source {N D : ℕ} {v : ℕ × ℕ}
    (hv : v ∈ ownerPairs N) (hj : v.2+1 ≤ rimCut N D) (hn : 2 ≤ N) :
    N*D < 2*v.1 := by
  have hp := (paid_pair_spec hv).2.2.2.2.1
  have hm : D*(v.2+1) ≤ 2*N :=
    ((Nat.mul_le_mul_left D hj).trans (Nat.mul_div_le ..)).trans (by linarith)
  by_contra! he
  unfold pairAddress at hp
  linarith only [hp, Nat.mul_le_mul_left N hm, Nat.mul_le_mul_right (v.2+1) he]
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

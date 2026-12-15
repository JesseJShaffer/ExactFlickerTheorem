import ExactSpecies.SignedRSC_CarrierBridge
import ChargedColumns
import ColumnSupport
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

open ExactSpecies.SignedRSC_CarrierBridge

def priorTower (N q e : ℕ) :=
  if q^e ≤ N then powerStrikeInterval (N*N) (N*N+2*N) (q^e) else ∅

theorem priorTower_cap {N q e : ℕ} (hq : 0 < q) :
    q^e * (priorTower N q e).card ≤ 3*N := by
  rw [priorTower]
  split
  next h =>
    have he : 0 < q^e := pow_pos hq _
    rw [powerStrikeInterval_card_eq_floor_diff (Nat.le_add_right _ _) he]
    have hu := marked_count he (N*N) (2*N)
    rw [markedColumn,Nat.card_Ioc] at hu
    exact (Nat.mul_le_mul_left _ hu).trans (by
      linarith only [h,Nat.mul_div_le (2*N) (q^e)])
  simp

theorem power_increment (z r : ℕ) :
    (z+1)*z^r+r*z^r ≤ (z+1)*(z+1)^r := by
  induction r with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,pow_succ]
    linarith only [Nat.mul_le_mul_right (z+1) ih,Nat.zero_le (k*z^k),Nat.zero_le (z^k)]

theorem power_fold_step {N z r x y : ℕ} (_hz : 0 < z)
    (hx : (z+1)^(r+1)*x ≤ 3*N) (hy : r*(z+1)^r*y ≤ 3*N) :
    r*z^r*(x+y) ≤ 3*N := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (z+1)^r by positivity)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < z+1 from Nat.succ_pos _)
  rw [pow_succ] at hx
  linarith only [Nat.mul_le_mul_right (r*z^r) hx,Nat.mul_le_mul_right ((z+1)*z^r) hy,
    Nat.mul_le_mul_right (3*N) (power_increment z r)]

theorem priorTower_sum {N z r : ℕ} (hz : 0 < z) (L : ℕ) :
    r*z^r*(∑ i ∈ range L,(priorTower N (z+1+i) (r+1)).card) ≤ 3*N := by
  induction L generalizing z with
  | zero => simp
  | succ l ih =>
    rw [sum_range_succ',add_comm _ (priorTower _ _ _).card,Nat.add_zero]
    simp_rw [←add_assoc]
    simp_rw [add_right_comm (z+1) _ 1]
    exact power_fold_step hz (priorTower_cap (Nat.succ_pos z)) (ih (Nat.succ_pos z))

def ownerPowerTail (N z r : ℕ) :=
  (range N).biUnion fun i => priorTower N (z+1+i) (r+1)

theorem ownerPowerTail_bound {N z r : ℕ} (hz : 0 < z) :
    r*z^r*(ownerPowerTail N z r).card ≤ 3*N := by
  exact (Nat.mul_le_mul_left _ card_biUnion_le).trans (priorTower_sum hz N)

theorem ownerPowerTail_contains {N z r q p j : ℕ} (hj : 0 < j)
    (hu : j ≤ N) (ha : N*N < p*j) (hb : p*j ≤ N*N+2*N)
    (hg : z < q) (hd : q^(r+1) ∣ j) : p*j ∈ ownerPowerTail N z r := by
  have he := (Nat.le_of_dvd hj hd).trans hu
  have hq : q ≤ N := (Nat.le_self_pow (Nat.succ_ne_zero r) q).trans he
  obtain ⟨i,h⟩ := Nat.exists_eq_add_of_le hg
  refine mem_biUnion.mpr ⟨i, mem_range.mpr (by linarith), ?_⟩
  rw [←h,priorTower,ite_eq_left he]
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨ha,hb⟩,dvd_mul_of_dvd_right hd p⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

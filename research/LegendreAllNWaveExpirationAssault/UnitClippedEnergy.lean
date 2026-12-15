import UnitDensityPacking
import PackedUnitBudget
import ColumnSupport
import ChargedColumns
import PrefixUnitCrest
import UnitColumnPacking
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset PrimePulseGenerator.RecursivePrimeWaveBankPromotion

/-- Multiplicity counts physical cells, including both hits by one label. -/
def slotCount (N i : ℕ) := (markedColumn (N*N) (2*N) (i+1)).card

theorem slot_total (N : ℕ) :
    (∑ i ∈ range N, slotCount N i) ≤ (2*Nat.log 2 N+5)*N := by
  have he := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N
  refine le_trans (sum_le_sum (fun i _ => marked_count (Nat.succ_pos i) (N*N) (2*N))) ?_
  rw [sum_add_distrib,sum_const,card_range,smul_eq_mul,mul_one]
  have hb : (∑ i ∈ range N, 2*N/(i+1)) ≤ (Nat.log 2 N+1+1)*(2*N) :=
    le_trans (sum_le_sum_of_subset_of_nonneg (range_mono he.le) fun _ _ _ => Nat.zero_le _)
      (octave_charge _ _)
  linarith only [hb]

theorem unitVisits_small {N n k : ℕ} (hd : 2^k ≤ genPrimeAt n) (hl : 2^k ≤ N) :
    (k+2)*unitVisits N (genPrimorial n) ≤ 12*N*(Nat.log 2 N + 1) := by
  have hk := Nat.le_log_of_pow_le (by norm_num : 1 < 2) hl
  have h : 2^k*N < 2^(k+Nat.log 2 N+1) := by
    rw [add_assoc,pow_add]
    exact Nat.mul_lt_mul_of_pos_left
      (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N) (by positivity)
  have hn : 0 < N := lt_of_lt_of_le (by positivity) hl
  have he := Nat.log_lt_of_lt_pow (show 2^k*N ≠ 0 by positivity) h
  apply (packed_stage_visits hd).trans
  linarith only [Nat.mul_le_mul_left N (show Nat.log 2 (2^k*N) ≤ 2*Nat.log 2 N by linarith)]

theorem nonunit_energy {n k : ℕ} (hd : 2^k ≤ genPrimeAt n) (hk : 2 ≤ k) :
    let W := genPrimorial n
    ((k:ℤ)+2)*(W.totient:ℤ)^2 ≤ 4*((W:ℤ)-W.totient)^2 := by
  intro W
  have hh := Int.ofNat_le.mpr (unit_stage_drop hd)
  rw [Nat.cast_mul,Nat.cast_mul,Int.ofNat_sub (Nat.totient_lt _ (genPrimorial_two_le n)).le] at hh
  change (k:ℤ)*W.totient ≤ ↑(2:ℕ)*((W:ℤ)-W.totient) at hh
  norm_num at hh
  have ht : (2:ℤ) ≤ k := by exact_mod_cast hk
  have h : (W.totient:ℤ) ≤ (W:ℤ)-W.totient := by
    linarith only [hh,mul_le_mul_of_nonneg_right ht (Int.natCast_nonneg W.totient)]
  linarith only [mul_le_mul_of_nonneg_right hh (Int.natCast_nonneg W.totient),
    mul_le_mul_of_nonneg_right h (Int.natCast_nonneg W.totient),
    mul_le_mul_of_nonneg_right h ((Int.natCast_nonneg W.totient).trans h)]

def clippedEnergy (W N : ℕ) :=
  ∑ i ∈ range N, (slotCount N i:ℤ)*(unitJump W (i+1))^2

theorem clipped_unit_bound {N n k : ℕ} (hd : 2^k ≤ genPrimeAt n) (hl : 2^k ≤ N) (hk : 2 ≤ k) :
    let W := genPrimorial n
    ((k:ℤ)+2)*clippedEnergy W N ≤
      (20*(Nat.log 2 N:ℤ)+32)*N*((W:ℤ)-W.totient)^2 := by
  intro W
  let D := ((W:ℤ)-W.totient)^2
  have h : ((k:ℤ)+2)*clippedEnergy W N ≤
      (((k:ℤ)+2)*unitVisits N W+4*↑(∑ i ∈ range N, slotCount N i))*D := by
    rw [clippedEnergy,unitVisits,unitColumns,sum_filter,Nat.cast_sum,Nat.cast_sum,
      mul_sum,mul_sum,mul_sum,←sum_add_distrib,sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [unitJump,prefix_indicator]
    by_cases hc : (i+1).Coprime W
    · rw [ite_eq_left hc,ite_eq_left hc]
      simp only [Nat.cast_one,mul_one,slotCount,D]
      linarith only [mul_nonneg (Int.natCast_nonneg (markedColumn (N*N) (2*N) (i+1)).card) (sq_nonneg ((W:ℤ)-W.totient))]
    rw [ite_eq_right hc,ite_eq_right hc]
    simp only [Nat.cast_zero,mul_zero,zero_sub,neg_sq,zero_add]
    unfold D
    linarith only [mul_le_mul_of_nonneg_left (nonunit_energy hd hk)
      (Int.natCast_nonneg (slotCount N i))]
  apply h.trans
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have h1 := Int.ofNat_le.mpr (unitVisits_small hd hl)
  have h2 := Int.ofNat_le.mpr (slot_total N)
  push_cast at h1 h2
  unfold W
  rw [Nat.cast_sum]
  linarith only [h1,h2]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

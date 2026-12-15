import ShiftOwnerCells
import ReversePrices
import ShiftFourth
import DyadicLoss
import OrderedPayments

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

def ownerTilt (N m b p : ℕ) : ℤ :=
  ∑ i ∈ range m, (ownerScore N (b+i) p - ownerScore N (b+i+m) p)

def ownerContrast (N k i j p : ℕ) : ℤ :=
  2^(k-(i+1))*ownerTilt N (shiftLength N i) (2*j*shiftLength N i) p

theorem owners_on_scale (N k i j : ℕ) :
    scaleRead N k i j = ∑ p ∈ oldExterior N, ownerContrast N k i j p := by
  unfold scaleRead ownerContrast ownerTilt localTilt
  rw [← mul_sum,sum_comm (s := oldExterior N)]
  simp only [clip_owners,sum_sub_distrib]

theorem owner_tilt_variance {N : ℕ} (hn : 2 ≤ N) (m b : ℕ) :
    ∑ p ∈ oldExterior N, (ownerTilt N m b p)^2 ≤
      (2*(m:ℤ))^2 * (3200*(N:ℤ)*(Nat.log 2 N : ℤ)^2) := by
  let h := fun i p => ownerScore N (b+i) p - ownerScore N (b+i+m) p
  let V : ℤ := 3200*(N:ℤ)*(Nat.log 2 N : ℤ)^2
  have hp (p : ℕ) : (ownerTilt N m b p)^2 ≤ (m:ℤ) * ∑ i ∈ range m, (h i p)^2 := by
    simpa [ownerTilt,h] using sum_mul_sq_le_sq_mul_sq (range m) (fun _ => (1:ℤ))
      (fun i => h i p)
  have hh (i : ℕ) : ∑ p ∈ oldExterior N, (h i p)^2 ≤ 4*V := by
    calc
      _ ≤ ∑ p ∈ oldExterior N, (2*(ownerScore N (b+i) p)^2 + 2*(ownerScore N (b+i+m) p)^2) := by
        refine sum_le_sum fun p _ => ?_
        unfold h
        linarith only [sq_nonneg (ownerScore N (b+i) p+ownerScore N (b+i+m) p)]
      _ ≤ _ := by
        rw [sum_add_distrib,← mul_sum,← mul_sum]
        unfold V
        linarith only [clip_owner_variance hn (b+i),clip_owner_variance hn (b+i+m)]
  refine le_trans (sum_le_sum (s := oldExterior N) (fun p _ => hp p)) ?_
  rw [← mul_sum,sum_comm]
  have ht := sum_le_sum (s := range m) (fun i _ => hh i)
  rw [sum_const,card_range,nsmul_eq_mul] at ht
  exact (mul_le_mul_of_nonneg_left ht (Int.natCast_nonneg m)).trans_eq (by unfold V;ring)

theorem owner_scale_factor {N k i : ℕ} (hi : i < k) :
    (2:ℤ)^(k-(i+1)) * (2*shiftLength N i) = shiftLength N k := by
  have he : k-(i+1)+(i+1) = k := Nat.sub_add_cancel hi
  calc
    _ = (firstWidth N : ℤ) * 2^(k-(i+1)+(i+1)) := by
      rw [pow_add,pow_succ,shiftLength,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]; ring
    _ = _ := by rw [he,shiftLength,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]

theorem owner_contrast_bound {N k i : ℕ} (hn : 2 ≤ N) (hi : i < k) (j : ℕ) :
    ∑ p ∈ oldExterior N, (ownerContrast N k i j p)^2 ≤
      (shiftLength N k : ℤ)^2 * (3200*(N:ℤ)*(Nat.log 2 N : ℤ)^2) := by
  unfold ownerContrast
  simp only [mul_pow]
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left (owner_tilt_variance hn _ _) (sq_nonneg _)).trans_eq
  rw [← mul_assoc,← mul_pow,owner_scale_factor hi]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

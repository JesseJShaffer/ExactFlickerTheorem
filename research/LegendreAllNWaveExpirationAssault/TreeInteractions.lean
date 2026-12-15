import OwnerContrasts
import OrderedFourOwners
import OrderedPayments
import ShiftFourth
import DyadicLoss
import TripleSurplus
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

def treeFour (N k : ℕ) :=
  ∑ i ∈ range k, ∑ j ∈ range (2^(k-(i+2))),
    orderedFour (oldExterior N) (ownerContrast N k i j)

def repeatCost (N k : ℕ) : ℤ :=
  114*((shiftLength N k : ℤ)^2 * (3200*(N:ℤ)*(Nat.log 2 N : ℤ)^2))^2

theorem scale_split {N : ℕ} (hn : 2 ≤ N) (k : ℕ) :
    scaleCost N k ≤ 2*treeFour N k + (k:ℤ)*2^k*repeatCost N k := by
  let one := fun i j => orderedFour (oldExterior N) (ownerContrast N k i j)
  have hp (i : ℕ) (hi : i ∈ range k) :
      ∑ j ∈ range (2^(k-(i+2))), (scaleRead N k i j)^4 ≤
        2*∑ j ∈ range (2^(k-(i+2))), one i j + 2^k*repeatCost N k := by
    calc
      _ ≤ ∑ j ∈ range (2^(k-(i+2))), (2*one i j+repeatCost N k) := by
        refine sum_le_sum fun j _ => ?_
        rw [owners_on_scale]
        refine (quartic_loss _ _).trans (add_le_add le_rfl ?_)
        apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℤ) ≤ 114)
        exact pow_le_pow_left₀ (sum_nonneg (fun _ _ => sq_nonneg _))
          (owner_contrast_bound hn (mem_range.mp hi) j) 2
      _ ≤ _ := by
        rw [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)) (by unfold repeatCost;positivity))
  have h := sum_le_sum hp
  rw [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,← mul_assoc] at h
  exact h

theorem level_eight {N : ℕ} (hn : 2^128 ≤ N) :
    64 * (shiftLevels N)^4 * 2^(shiftLevels N) * 114 * 3200^2 * (Nat.log 2 N)^4 ≤ N^2 := by
  let l := Nat.log 2 N
  have hl : 128 ≤ l := Nat.le_log_of_pow_le (by norm_num : 1 < 2) hn
  have he : 2^66*l^8 ≤ N :=
    (octave_eight hl).trans (Nat.pow_log_le_self 2 (by linarith))
  have hh : 2^(shiftLevels N) ≤ 64*N := by
    rw [shiftLevels,pow_add]
    linarith only [Nat.pow_log_le_self 2 (by linarith : N ≠ 0)]
  have hd : shiftLevels N ≤ 2*l := by change l+6 ≤ 2*l;linarith
  have h := Nat.mul_le_mul (Nat.pow_le_pow_left hd 4) hh
  have ha := Nat.mul_le_mul_right (l^4) h
  change 64 * (shiftLevels N)^4 * 2^(shiftLevels N) * 114 * 3200^2 * l^4 ≤ N^2
  linarith only [ha,Nat.mul_le_mul_right N he,Nat.zero_le (l^8*N)]

theorem tree_repeat_payment {N : ℕ} (hn : 2^128 ≤ N) :
    let d := shiftLevels N
    64 * (d:ℤ)^3 * ((d:ℤ)*2^d*repeatCost N d) ≤
      ((N:ℤ)*shiftLength N d)^4 := by
  intro d
  have h : 64 * (d:ℤ)^4 * 2^d * 114 * 3200^2 * (Nat.log 2 N : ℤ)^4 ≤ (N:ℤ)^2 :=
    by exact_mod_cast level_eight hn
  unfold repeatCost
  have ht := mul_le_mul_of_nonneg_right h
    (by positivity : (0:ℤ) ≤ (N:ℤ)^2*(shiftLength N d:ℤ)^4)
  linarith only [ht]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

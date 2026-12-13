module

public import MatchedPower

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



open Goldbach.Research.PairedContinuation.CenteredDivisorPhaseAndGrowingWheelBridge

def matchedClear (D x : ℕ) := ∀ p ∈ rungPrimes D, ¬p ∣ x

instance matchedClearTest (D x : ℕ) : Decidable (matchedClear D x) := by
  unfold matchedClear
  infer_instance

def matchedLow (N D x : ℕ) : ℚ :=
  8*(matchedPower D x + repHeight N 32 x) + if matchedClear D x then 1 else 0

theorem matched_low_pos (N D x : ℕ) : 0 ≤ matchedLow N D x :=
  add_nonneg (mul_nonneg (by norm_num) (add_nonneg (matched_power_pos _ _)
    (rep_height_pos _ _ _))) (by split <;> norm_num)

theorem matched_clear_clip {N a : ℕ} (ha : 1350000 ≤ a) (hs : 2^(4*a+128) ≤ N)
    (L : ℕ) :
    1000000*(∑ x ∈ Finset.Ioc L (L+N),if matchedClear (2^a) x then (1:ℚ) else 0) ≤ 2*N := by
  let D := (2:ℕ)^a
  have hd : 0 < D := by unfold D; positivity
  have hp : 675000 ≤ rungPrice D (rungPrimes D) := by
    have he : (1350000:ℚ) ≤ a := by exact_mod_cast ha
    unfold D
    linarith only [he,rung_price_octaves a]
  have hw := harmonic_mask_clip L N (by norm_num : 0 < 1) hd
    (Finset.Subset.refl (rungPrimes D))
  rw [Nat.div_one,Nat.div_one,Nat.cast_one,div_one] at hw
  have hb := div_le_div_of_nonneg_left (Nat.cast_nonneg (α:=ℚ) N) (by norm_num) hp
  rw [Finset.sum_boole]
  change 1000000*(sieveCoprimeCount (rungPrimes D) L (L+N):ℚ) ≤ _
  have hv : 2^128*(D:ℚ)^4 ≤ N := (matched_size hs).2.2
  linarith only [hw,hb,hv,show 0 ≤ (D:ℚ)^4 by positivity]

theorem matched_low_clip {N a i : ℕ} (ha : 1350000 ≤ a) (hs : 2^(4*a+128) ≤ N)
    (hi : i ∈ Finset.range N) :
    1000000*(∑ j ∈ Finset.range N,matchedLow N (2^a) (N*N+i+j+1)) ≤ 53*N := by
  have hv : ((2:ℕ)^32)^3 ≤ N := by
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by norm_num) (show 32*3≤4*a+128 by linarith)).trans hs
  have he := rep_height_clip hv hi
  rw [slot_rank_translate] at he ⊢
  unfold matchedLow
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_add_distrib]
  norm_num at he
  linarith only [matched_power_clip ha hs (N*N+i),matched_clear_clip ha hs (N*N+i),
    he,Nat.cast_nonneg (α:=ℚ) N]

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

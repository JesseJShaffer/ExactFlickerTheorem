import UnitColumnPacking
import PrefixUnitCrest
import FlickerWaveform.PrefixCoset_Definition
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset FlickerWaveform.PrefixCoset_Definition PrimePulseGenerator.RecursivePrimeWaveBankPromotion

def multipleSlots (W D i : ℕ) :=
  ((range (W*(D/(i+1)))).filter (fun a => a.Coprime W)).image (fun a => (i+1)*a)

theorem multipleSlots_count {W : ℕ} (hw : 1 ≤ W) (D i : ℕ) :
    (multipleSlots W D i).card = D/(i+1)*W.totient := by
  have h := sum_bFilterW_eq_conditionalAnchorCapacity hw (dvd_mul_right W (D/(i+1)))
  rw [conditionalAnchorCapacity,Nat.mul_div_cancel_left _ hw] at h
  simp only [prefix_indicator,←sum_filter,sum_const,smul_eq_mul,mul_one] at h
  rw [multipleSlots,card_image_of_injective]
  · exact h
  exact fun _ _ he => Nat.eq_of_mul_eq_mul_left (Nat.succ_pos _) he

theorem multipleSlots_density {W D : ℕ} (hw : 1 ≤ W)
    (hb : ∀ p : ℕ, p.Prime → p ≤ D → p ∣ W) :
    earlyProduction D * W.totient ≤ W * D := by
  have hd : Set.PairwiseDisjoint (↑(range D)) (multipleSlots W D) := by
    intro a ha b hb' hh
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨j,hj,ej⟩ := mem_image.mp hx
    obtain ⟨l,hl,el⟩ := mem_image.mp hy
    have he := inflation_unique hb (Nat.succ_pos _) (Nat.succ_pos _) (mem_range.mp ha)
      (mem_range.mp hb') (mem_filter.mp hj).2 (mem_filter.mp hl).2 (ej.trans el.symm)
    exact hh (Nat.succ.inj he.1)
  have hs : (range D).biUnion (multipleSlots W D) ⊆ range (W*D) := by
    intro x hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    have ht := Nat.mul_lt_mul_of_pos_left (mem_range.mp (mem_filter.mp hj).1)
      (Nat.succ_pos i)
    exact mem_range.mpr (ht.trans_le (by
      rw [mul_left_comm]
      exact Nat.mul_le_mul_left W (Nat.mul_div_le _ _)))
  have hh := card_le_card hs
  rw [card_biUnion hd,card_range] at hh
  simp only [multipleSlots_count hw,←sum_mul] at hh
  exact hh

theorem unit_stage_drop {n k : ℕ} (hd : 2^k ≤ genPrimeAt n) :
    k*(genPrimorial n).totient ≤ 2*(genPrimorial n-(genPrimorial n).totient) := by
  have h := multipleSlots_density (D := 2^k) (le_trans (by norm_num : 1 ≤ 2)
    (genPrimorial_two_le n)) (fun p hp h =>
      ((genPrimeAt_and_genPrimorial_spec n).2.2.2.1 p hp).mpr (h.trans hd))
  have hh := Nat.mul_le_mul_right (genPrimorial n).totient (early_lower k)
  apply Nat.le_of_mul_le_mul_left _ (show 0<2^k by positivity)
  have hv := Nat.sub_add_cancel (Nat.totient_lt _ (genPrimorial_two_le n)).le
  linarith only [h,hh,congrArg (fun x => 2^k*x) hv]

theorem unit_squares_at_stage {n k : ℕ} (hd : 2^k ≤ genPrimeAt n) (m : ℕ) :
    let W := genPrimorial n
    k*(∑ j ∈ range (W*m), unitJump W j ^ 2) ≤
      2*(W:ℤ)*m*((W:ℤ)-W.totient)^2 := by
  intro W
  have hw := genPrimorial_two_le n
  have hh := Int.ofNat_le.mpr (unit_stage_drop hd)
  rw [Nat.cast_mul,Nat.cast_mul,Int.ofNat_sub (Nat.totient_lt _ hw).le] at hh
  rw [unitJump_square (le_trans (by norm_num : 1 ≤ 2) hw)]
  have h : 0 ≤ (W:ℤ)-W.totient := sub_nonneg.mpr
    (Int.ofNat_le.mpr (Nat.totient_lt _ hw).le)
  dsimp [W] at *
  linarith only [mul_le_mul_of_nonneg_right hh (mul_nonneg
    (show 0 ≤ (genPrimorial n:ℤ)*m by positivity) h)]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

import CrossingPriceBand
import OwnerCrossingLabel
import OwnerPrice
import LabelRankBalance
import AxisSlotBudget
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

theorem crossing_label_divisor {D a p : ℕ} (ha : a ∈ crossingLabels p D) :
    a ∈ p.divisors := (mem_filter.mp (mem_filter.mp ha).1).1

theorem crossing_count {M U : ℕ} (hm : M ≤ U) (N D : ℕ) :
    ∑ p ∈ Ioc N M, (crossingLabels p D).card ≤ (Nat.log 2 U+2)*U := by
  have hr (p : ℕ) (hp : p ∈ Ioc N M) :
      (crossingLabels p D).card =
        ∑ i ∈ range U, if i+1 ∈ crossingLabels p D then 1 else 0 := by
    rw [←sum_filter,sum_const,smul_eq_mul,mul_one]
    symm
    refine card_bij (fun i _ => i+1) (fun _ h => (mem_filter.mp h).2)
      (fun _ _ _ _ he => Nat.add_right_cancel he) ?_
    intro a ha
    have hd := crossing_label_divisor ha
    have h0 := Nat.pos_of_mem_divisors hd
    have h1 := (Nat.divisor_le hd).trans ((mem_Ioc.mp hp).2.trans hm)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
    exact ⟨j,mem_filter.mpr ⟨mem_range.mpr h1,ha⟩,rfl⟩
  rw [sum_congr rfl hr,sum_comm]
  apply le_trans _ (axis_slots_total U 0 U)
  refine sum_le_sum fun i _ => ?_
  rw [zero_add,←sum_filter,sum_const,smul_eq_mul,mul_one]
  let S := (Ioc N M).filter fun p => i+1 ∈ crossingLabels p D
  have hs (p : ℕ) (hp : p ∈ S) : 0 < p/(i+1) ∧ p/(i+1) ≤ U/(i+1) ∧ (i+1)*(p/(i+1))=p := by
    obtain ⟨h,ha⟩ := mem_filter.mp hp
    have hd := crossing_label_divisor ha
    exact ⟨Nat.div_pos (Nat.divisor_le hd) (Nat.succ_pos _),
      Nat.div_le_div_right ((mem_Ioc.mp h).2.trans hm),Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1⟩
  have he : S.card ≤ (Ioc 0 (U/(i+1))).card := by
    refine card_le_card_of_injOn (fun p => p/(i+1))
      (fun p h => mem_Ioc.mpr ⟨(hs p h).1,(hs p h).2.1⟩) ?_
    intro p h q g hh
    exact (hs p h).2.2.symm.trans ((congrArg ((i+1)*·) hh).trans (hs q g).2.2)
  simpa only [Nat.card_Ioc,Nat.sub_zero] using he

theorem crossing_price_cap {p U : ℕ} (hu : p ≤ U) (D : ℕ) :
    |crossingPrice D p| ≤ (ownerPrice U:ℤ)*(crossingLabels p D).card := by
  rw [crossingPrice,abs_mul,abs_of_nonneg (Int.natCast_nonneg _)]
  have hh : ownerPrice p ≤ ownerPrice U := Nat.log_mono_right (Nat.pow_le_pow_left hu 20)
  refine mul_le_mul (by exact_mod_cast hh) ((abs_sum_le_sum_abs ..).trans ?_) (abs_nonneg _)
    (Int.natCast_nonneg _)
  simp [labelSpin,abs_pow]

theorem crossing_price_edge {p U D : ℕ} (hu : p ≤ U) (hd : D^4 < p) :
    |crossingPrice D p| ≤ (ownerPrice U:ℤ)*U.sqrt := by
  have he : crossingLabels p D ⊆ Ioc 0 U.sqrt := by
    intro a ha
    have hp := Nat.pos_of_mem_divisors (crossing_label_divisor ha)
    have h1 : D^3 < p := by
      rcases D.eq_zero_or_pos with h|h
      · simpa [h] using hd
      exact lt_of_le_of_lt (Nat.pow_le_pow_right h (by norm_num : 3 ≤ 4)) hd
    refine mem_Ioc.mpr ⟨hp,?_⟩
    rcases (crossing_axes h1 ha).2.2.2.2 with h|h
    · exact h.2.trans (Nat.sqrt_le_sqrt hu)
    exact h.trans (Nat.le_sqrt.mpr (by rw [←pow_add];exact hd.le.trans hu))
  have hh := card_le_card he
  rw [Nat.card_Ioc,Nat.sub_zero] at hh
  exact (crossing_price_cap hu D).trans (Int.mul_le_mul_of_nonneg_left
    (Int.ofNat_le.mpr hh) (Int.natCast_nonneg _))

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

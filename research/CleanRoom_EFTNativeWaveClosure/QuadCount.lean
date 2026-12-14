module

public import QuadNewton

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



open Goldbach.Research.PairedContinuation.CenteredDivisorPhaseAndGrowingWheelBridge
open Goldbach.Research.PairedContinuation.FourthRootGeodeFacesAndRankTwoSpeciesBridge

theorem quad_exchange (h : ℕ) (f : ℕ → ℚ) :
    (∑ m ∈ Finset.Icc 1 h, ∑ d ∈ packedLabels h m, f d) =
      ∑ d ∈ Finset.Icc 1 h,(↑(h/d):ℚ)*f d := by
  simp only [packedLabels,Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  have he : Finset.Icc 1 h = Finset.Ioc 0 h := by
    ext x
    rw [Finset.mem_Icc,Finset.mem_Ioc];rfl
  rw [he,divisible_Ioc_card_eq _ _ _ (Nat.zero_le h) (Finset.mem_Icc.mp hd).1,
    Nat.zero_div,Nat.sub_zero]

theorem quad_taper_floor {h m : ℕ} (hm : m ∈ Finset.Icc 1 h) :
    (h:ℚ)*quadTaper h m ≤ ↑(h/m) := by
  obtain ⟨hp,hb⟩ := Finset.mem_Icc.mp hm
  have hp' : 0 < m := hp
  have hh : 0 < h := hp.trans hb
  have he : (h:ℚ) < ↑(h/m)*m+m := by exact_mod_cast Nat.lt_div_mul_add hp'
  rw [quadTaper,mul_sub,mul_one_div,mul_one_div,div_self (by positivity)]
  exact (sub_le_iff_le_add.mpr ((div_le_iff₀ (by positivity : (0:ℚ)<m)).mpr
    (by linarith only [he])))

theorem quad_single_charge {h : ℕ} (hh : 0 < h) :
    (∑ m ∈ Finset.Icc 1 h,quadTaper h m*quadSingle h m) ≤ slotH h := by
  apply le_of_mul_le_mul_left _ (show (0:ℚ) < h by positivity)
  rw [Finset.mul_sum]
  refine le_trans (b:=∑ m ∈ Finset.Icc 1 h,(↑(h/m):ℚ)*quadSingle h m) ?_ ?_
  · refine Finset.sum_le_sum fun m hm => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (quad_taper_floor hm) (quad_single_pos _ _)
  rw [← quad_exchange]
  have hv := Finset.sum_le_sum (s:=Finset.Icc 1 h) (fun m hm =>
    quad_newton_rows (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hm).2)
  rw [Finset.sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel] at hv
  exact hv


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

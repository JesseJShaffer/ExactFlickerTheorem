import AnalyticNearPrice
import AnalyticLogSlot
import AnalyticReferenceHead
import CofactorPulseArea
import ChargedColumns
import Goldbach.Research.PairedContinuation.ZeroOracleShadowWeaveAndKorialCalculusBridge
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

open Goldbach.Research.PairedContinuation.ZeroOracleShadowWeaveAndKorialCalculusBridge

noncomputable def nearRead (N D : ℕ) : (ℕ → ℤ) →+ ℝ where
  toFun f := ∑ p ∈ (Ioc N (N*D)).filter Nat.Prime,
    (↑(∑ s ∈ range (N/3), ∑ j ∈ markedColumn (N*N+s) (2*N-N/3) p, f j):ℝ)*Real.log p
  map_zero' := by simp
  map_add' f g := by simp only [Pi.add_apply,sum_add_distrib,Int.cast_add,add_mul]

theorem near_monotone (N D : ℕ) {f g : ℕ → ℤ} (h : ∀ i, 1 ≤ i → f i ≤ g i) :
    nearRead N D f ≤ nearRead N D g := by
  simp only [nearRead,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
  refine sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (Int.cast_le.mpr ?_)
    (Real.log_natCast_nonneg _)
  exact sum_le_sum fun s _ => sum_le_sum fun j hj =>
    h j ((Nat.zero_le _).trans_lt (mem_Ioc.mp hj).1)

theorem near_dominates (N D : ℕ) (f g : ℕ → ℤ)
    (h : ∀ j, 1 ≤ j → |f j| ≤ g j) : |nearRead N D f| ≤ nearRead N D g := by
  have h1 (i : ℕ) (hi : 1 ≤ i) : (-g) i ≤ f i := (abs_le.mp (h i hi)).1
  have hh := near_monotone N D h1
  rw [map_neg] at hh
  exact abs_le.mpr ⟨hh,near_monotone N D (fun j hj => (abs_le.mp (h j hj)).2)⟩

theorem near_read_shift (N D : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    d*nearRead N D (fun j => b_pulse_z j d) - heldVolume N*nearPrice N D =
      ∑ p ∈ (Ioc N (N*D)).filter Nat.Prime,
        slotCharge (N*N) (2*N-N/3) (N/3) d p*Real.log p := by
  simp only [nearRead,nearPrice,heldVolume,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Nat.cast_mul,
    mul_sum,←sum_sub_distrib]
  refine sum_congr rfl fun p hp => ?_
  rw [cofactor_pulse_area (mem_filter.mp hp).2.pos hd,Int.cast_natCast,slotCharge]
  ring
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

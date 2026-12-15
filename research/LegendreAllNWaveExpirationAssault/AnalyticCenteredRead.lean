import AnalyticOwnerFunctional
import AnalyticOutsideCost
import AnalyticReferenceHead
import AnalyticReferenceTail
import ReferenceSubrulers
import ShiftedCrestBudget
import Goldbach.Research.PairedContinuation.ZeroOracleShadowWeaveAndKorialCalculusBridge
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


open Goldbach.Research.PairedContinuation.ZeroOracleShadowWeaveAndKorialCalculusBridge

noncomputable def gridFunctional (N : ℕ) : (ℕ → ℤ) →+ ℝ where
  toFun f := ↑(∑ i ∈ range N, f (i+1)*rimArea N (i+1))
  map_zero' := by simp
  map_add' f g := by simp [add_mul,sum_add_distrib]

noncomputable def centeredRead (N : ℕ) :=
  ownerFunctional N (2*N-N/3) (N/3) - gridFunctional N

theorem centered_read_eq {f g : ℕ → ℤ} (N : ℕ)
    (h : ∀ j, 1 ≤ j → f j = g j) : centeredRead N f = centeredRead N g := by
  have he : gridFunctional N f = gridFunctional N g := by
    simp only [gridFunctional,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
    congr 1
    exact sum_congr rfl fun i _ => by rw [h _ (Nat.succ_pos _)]
  rw [centeredRead,AddMonoidHom.sub_apply,AddMonoidHom.sub_apply,
    he,owner_functional_eq _ _ _ h]

noncomputable def centeredCost (N : ℕ) := transferCost N + 33*(N:ℝ)^2

noncomputable def centeredPulse (N d : ℕ) := centeredRead N (fun j => b_pulse_z j d)

theorem centered_pulse_saving {F N e d : ℕ} (hf : 2 ≤ F)
    (he : 2840 ≤ e) (hs : F^e ≤ N) (hd : 1 ≤ d) (hd' : d ≤ F) :
    (F:ℝ)^2 * |centeredPulse N 1 - d*centeredPulse N d| ≤ centeredCost N := by
  have hh : 2*N-N/3+N/3 ≤ 2*N := le_of_eq (Nat.sub_add_cancel
    ((Nat.div_le_self ..).trans (Nat.le_mul_of_pos_left N (by norm_num))))
  have h1 := exterior_log_lift hf he hs hd hd' hh
  have h2 := reference_subruler hf he hs hd hd'
  have hb (j : ℕ) : gridFunctional N (fun k => b_pulse_z k j) = referenceLine N N j := rfl
  simp only [centeredPulse,centeredRead,centeredCost,AddMonoidHom.sub_apply,hb]
  rw [owner_at_pulse _ _ _ (le_refl 1),owner_at_pulse _ _ _ hd]
  rw [heldVolume,Nat.cast_mul] at h2
  have hx (t : ℝ) : (F:ℝ)^2 * |t| = |(F:ℝ)^2*t| :=
    by rw [abs_mul,abs_of_nonneg (sq_nonneg (F:ℝ))]
  rw [hx,abs_le] at h1 h2 ⊢
  constructor <;> linarith only [h1,h2]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

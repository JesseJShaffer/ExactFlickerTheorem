import ReciprocalTensorClip
import AnalyticShortWindow
import AnalyticBandReserve
import ChargedColumns

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

noncomputable section

variable {F d p : ℕ} {S : Finset ℕ} {T B : ℝ}

def pinnedTensor (d : ℕ) (S : Finset ℕ) (c : ℕ → ℚ) (u : ℕ) :=
  if d ∣ u then pulseTensor S c u else 0

def gridBit (d u : ℕ) : ℚ := if d ∣ u then 1 else 0

theorem pinned_tensor_step (h : p ∉ S) (hp : Nat.Coprime p d) (c : ℕ → ℚ) :
    pinnedTensor d (insert p S) c = pinnedTensor d S c + c p • pinnedTensor (p*d) S c := by
  funext u
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,pinnedTensor,pulseTensor,prod_insert h]
  have he : p*d ∣ u ↔ p ∣ u ∧ d ∣ u := ⟨fun hh => ⟨(dvd_mul_right p d).trans hh,
    (dvd_mul_left d p).trans hh⟩,fun hh => hp.mul_dvd_of_dvd_of_dvd hh.1 hh.2⟩
  by_cases ha : d ∣ u <;> by_cases hb : p ∣ u <;> simp [he,ha,hb] ; ring

/-- The active prime and shift can remain in the measure. Each tensor uses
    the error on every one of its own subproducts. -/
theorem lifted_tensor_error (L : (ℕ → ℚ) →ₗ[ℚ] ℝ) (c : ℕ → ℚ)
    (h : ∀ m : ℕ, 1 ≤ m → m ≤ F → |L (gridBit m) - T/m| ≤ B)
    (hs : ∀ p ∈ S, p.Prime) (hd : 1 ≤ d) (hc : ∀ p ∈ S, ¬p ∣ d)
    (hw : d*(∏ p ∈ S, p) ≤ F) :
    |L (pinnedTensor d S c) - T/d * (tensorDC S c:ℝ)| ≤ B * (tensorBill S c:ℝ) := by
  induction S using Finset.induction_on generalizing d with
  | empty =>
    simp only [prod_empty,mul_one] at hw
    rw [show pinnedTensor d ∅ c = gridBit d by funext u; simp [pinnedTensor,gridBit,pulseTensor]]
    simpa only [tensorDC,tensorBill,prod_empty,
      Rat.cast_one,mul_one] using h d hd hw
  | @insert p S hp ih =>
    have hq := hs p (mem_insert_self ..)
    have hv : 0 < p := hq.pos
    have ht : ∀ a ∈ S, a.Prime := fun a ha => hs a (mem_insert_of_mem ha)
    have he : ∀ a ∈ S, ¬a ∣ d := fun a ha => hc a (mem_insert_of_mem ha)
    have he' : ∀ a ∈ S, ¬a ∣ p*d := by
      intro a ha h'
      have ha' := (ht a ha).dvd_mul.mp h'
      exact hp (((Nat.prime_dvd_prime_iff_eq (ht a ha) hq).mp
        (ha'.resolve_right (he a ha))) ▸ ha)
    rw [prod_insert hp,←mul_assoc,mul_comm d] at hw
    have h1 := ih ht hd he ((Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left d hv)).trans hw)
    have h2 := ih ht (Nat.mul_pos hv hd) he' hw
    have h3 : T/d * (tensorDC (insert p S) c:ℝ) =
        T/d * (tensorDC S c:ℝ) + (c p:ℝ)*(T/(↑(p*d):ℝ)*(tensorDC S c:ℝ)) := by
      rw [tensorDC,prod_insert hp,tensorDC]
      push_cast
      field_simp
    rw [pinned_tensor_step hp (hq.coprime_iff_not_dvd.mpr (hc p (mem_insert_self ..))),
      map_add,map_smul,Rat.smul_def,h3,add_sub_add_comm,←mul_sub]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,tensorBill,prod_insert hp,Rat.cast_mul,Rat.cast_add,Rat.cast_abs,Rat.cast_one]
    unfold tensorBill at h1 h2
    linarith only [h1,mul_le_mul_of_nonneg_left h2 (abs_nonneg (c p:ℝ))]

def rayRead (N A L : ℕ) : (ℕ → ℚ) →ₗ[ℚ] ℝ where
  toFun f := ∑ p ∈ priceBand A N,
    (↑(∑ s ∈ range L, ∑ j ∈ markedColumn (N*N+s) (2*N-L) p, f j):ℝ)*Real.log p
  map_add' f g := by simp only [Pi.add_apply,sum_add_distrib,Rat.cast_add,add_mul]
  map_smul' t f := by
    simp only [Pi.smul_apply,smul_eq_mul,←mul_sum,Rat.cast_mul,Rat.smul_def,
      RingHom.id_apply,mul_assoc]

theorem ray_read_integer (N A L : ℕ) (f : ℕ → ℤ) :
    rayRead N A L (fun u => (f u:ℚ)) = internalRead N A L f := by
  simp [rayRead,internalRead]

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

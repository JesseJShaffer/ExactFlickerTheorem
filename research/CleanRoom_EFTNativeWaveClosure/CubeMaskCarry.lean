module

public import CubeMaskPartner

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



open Goldbach.Research.PairedContinuation.CenteredDivisorPhaseAndGrowingWheelBridge
open Goldbach.Research.PairedContinuation.SelbergLambdaSquaredAndReversePlacementBridge
open Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge
theorem cube_unit_amplitude {D : ℕ} {s : Finset ℕ}
    (hg : 0 < selbergG (squarefreeSubsets D)) :
    |selbergOptWeight (squarefreeSubsets D) s| ≤ 1 := by
  let F := squarefreeSubsets D
  let f (t : Finset ℕ) : ℚ := 1 / phiProd t
  have hf (t : Finset ℕ) : 0 ≤ f t :=
    div_nonneg zero_le_one (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
  let B := ∑ t ∈ F.filter (fun t => s ⊆ t), f t
  have hb0 : 0 ≤ B := Finset.sum_nonneg fun t _ => hf t
  let d := ∏ p ∈ s,(p:ℚ)
  have hd0 : 0 ≤ d := Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _
  have he : selbergG F * selbergOptWeight F s = (-1:ℚ)^s.card * d * B := by
    rw [selbergOptWeight,← mul_assoc,mul_div_cancel₀ _ hg.ne',Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    have hphi : phiProd t = phiProd (t \ s) * phiProd s :=
      (Finset.prod_sdiff (Finset.mem_filter.mp ht).2).symm
    unfold d f
    rw [hphi]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  apply le_of_mul_le_mul_left _ hg
  change selbergG F * |selbergOptWeight F s| ≤ _
  rw [← abs_of_pos hg,← abs_mul,he,abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,
    one_mul,abs_of_nonneg hd0,abs_of_nonneg hb0,abs_of_pos hg,mul_one]
  exact cube_weight_product D s

theorem cube_window (L H D : ℕ) {m : ℕ} (hm : 0 < m) (hD : 1 ≤ D) :
    (collarClearCount L H m D : ℚ) ≤ H/(m:ℚ) / slotH D + (D:ℚ)^2 := by
  let F := squarefreeSubsets D
  let w := selbergOptWeight F
  have hg : slotH D ≤ selbergG F := selberg_G_ge_harmonic_D D
  have hd : 0 < slotH D := lt_of_lt_of_le (by simp [slotH] : 0 < slotH 1) (slotH_mono hD)
  have hp := hd.trans_le hg
  let K := (H:ℚ)/m
  have hmain : K * selbergQuadForm F w ≤ K / slotH D := by
    rw [show selbergQuadForm F w = _ from (collar_mask_normalized D hD).2,
      ← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_left (by unfold K; positivity) hd hg
  have herror : (∑ _s ∈ F, ∑ _t ∈ F,(↑(1:ℕ):ℚ)^2) ≤ (D:ℚ)^2 := by
    have hh : (F.card:ℚ) ≤ D := by exact_mod_cast collar_mask_size D
    simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_one,mul_one,pow_two]
    exact mul_le_mul hh hh (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  refine (collar_union_hits L H m D hD).trans (le_trans ?_ (add_le_add hmain herror))
  unfold selbergQuadForm
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s hs => Finset.sum_le_sum fun t ht => ?_
  have hd : 0 < ∏ p ∈ s ∪ t,p := Finset.prod_pos fun p h =>
    ((Finset.mem_union.mp h).elim (collar_mask_labels hs p) (collar_mask_labels ht p)).pos
  rw [← Nat.cast_prod]
  exact collar_quadratic_cell L H hm hd (R:=1)
    (by simpa using cube_unit_amplitude (s:=s) hp) (by simpa using cube_unit_amplitude (s:=t) hp)



end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

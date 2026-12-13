module

public import HarmonicResidualFloor

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



open Goldbach.Research.PairedContinuation.CenteredDivisorPhaseAndGrowingWheelBridge
open Goldbach.Research.PairedContinuation.SelbergLambdaSquaredAndReversePlacementBridge
open Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge

def cubeLayer (D : ℕ) (s : Finset ℕ) :=
  (squarefreeSubsets D).filter (fun u => s ⊆ u)

def cubePrice (D : ℕ) (s : Finset ℕ) : ℚ :=
  ∑ u ∈ cubeLayer D s,1/phiProd u

/-- The erased partner remains in the same family and cannot be charged twice. -/
theorem cube_mask_release {D p : ℕ} {s : Finset ℕ} (hp : p ∉ s) :
    (p:ℚ)*cubePrice D (insert p s) ≤ cubePrice D s := by
  let Y := cubeLayer D (insert p s)
  let f := fun u : Finset ℕ => u.erase p
  have hs {u : Finset ℕ} (hu : u ∈ Y) : insert p s ⊆ u := (Finset.mem_filter.mp hu).2
  have hpu {u : Finset ℕ} (hu : u ∈ Y) : p ∈ u := hs hu (Finset.mem_insert_self _ _)
  have hi : Set.InjOn f ↑Y := by
    intro u hu v hv he
    have h := congrArg (insert p) he
    simpa [f,Finset.insert_erase (hpu hu),Finset.insert_erase (hpu hv)] using h
  have hd : Disjoint Y (Y.image f) := by
    refine Finset.disjoint_left.mpr fun u h ht => ?_
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp ht
    exact Finset.notMem_erase p v (hpu h)
  have hsub : Y ∪ Y.image f ⊆ cubeLayer D s := by
    intro u h
    rcases Finset.mem_union.mp h with hu|hu
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1,
        (Finset.subset_insert _ _).trans (hs hu)⟩
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hu
    have hh := (Finset.mem_filter.mp ht).1
    have hh' := Finset.mem_filter.mp hh
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      ((Finset.erase_subset p t).trans (Finset.mem_powerset.mp hh'.1)),?_⟩,?_⟩
    · exact (Finset.prod_le_prod_of_subset_of_one_le (Finset.erase_subset p t)
        (fun v h _ => (collar_mask_labels hh v h).pos)).trans hh'.2
    · intro v hv
      exact Finset.mem_erase.mpr ⟨fun he => hp (he ▸ hv),hs ht (Finset.mem_insert_of_mem hv)⟩
  have he : (∑ u ∈ Y ∪ Y.image f,1/phiProd u) ≤ cubePrice D s :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun t _ _ => rung_inv_nonneg t)
  rw [Finset.sum_union hd,Finset.sum_image hi,← Finset.sum_add_distrib] at he
  unfold cubePrice
  rw [Finset.mul_sum]
  refine le_trans (le_of_eq ?_) he
  refine Finset.sum_congr rfl fun t ht => ?_
  have hm := hpu ht
  have hp' := (collar_mask_labels (Finset.mem_filter.mp ht).1 p hm).two_le
  have hpos : (p:ℚ)-1 ≠ 0 := by
    have : (2:ℚ) ≤ p := by exact_mod_cast hp'
    linarith
  have hh : phiProd t = ((p:ℚ)-1)*phiProd (f t) := by
    unfold phiProd f
    rw [← Finset.mul_prod_erase t (fun j => ((j-1:ℕ):ℚ)) hm,Nat.cast_sub (by linarith : 1 ≤ p),
      Nat.cast_one]
  rw [hh,div_mul_eq_div_div,← mul_div_assoc,← add_div]
  congr 1
  field_simp
  ring

theorem cube_weight_product (D : ℕ) (s : Finset ℕ) :
    (∏ p ∈ s,(p:ℚ))*cubePrice D s ≤ selbergG (squarefreeSubsets D) := by
  induction s using Finset.induction_on with
  | empty => simp [cubePrice,cubeLayer,selbergG]
  | @insert p s h ih =>
    rw [Finset.prod_insert h,mul_comm (p:ℚ),mul_assoc]
    exact (mul_le_mul_of_nonneg_left (cube_mask_release h)
      (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)).trans ih


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

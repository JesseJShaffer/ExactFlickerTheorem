module

public import CoupledRungPlacement

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

open Goldbach.Research.PairedContinuation.SelbergLambdaSquaredAndReversePlacementBridge

@[expose] public section

/-- A mask is a set, even when several subsets can make the transfer.
The forced labels stay on the short axis. -/
def transferableMasks (P F : Finset ℕ) (B H T : ℕ) : Finset (Finset ℕ) :=
  P.powerset.filter fun s => maskProduct (s ∩ F) ≤ T ∧
    ∃ v ∈ s.powerset, Disjoint v F ∧ maskProduct v ≤ B ∧ maskProduct (s \ v) ≤ H*H

private theorem subproduct_le {s t : Finset ℕ} (hst : s ⊆ t) (hp : ∀ p ∈ t, 0 < p) :
    maskProduct s ≤ maskProduct t :=
  Finset.prod_le_prod_of_subset_of_one_le hst fun p h _ => hp p h

theorem transferable_down {P F s r : Finset ℕ} {B H T : ℕ} (hp : ∀ p ∈ P, p.Prime)
    (hs : s ∈ transferableMasks P F B H T) (hr : r ⊆ s) :
    r ∈ transferableMasks P F B H T := by
  obtain ⟨hsP,hf,v,hv,hd,hb,hh⟩ := Finset.mem_filter.mp hs
  have hsub := Finset.mem_powerset.mp hsP
  have pos (p : ℕ) (h : p ∈ s) := (hp p (hsub h)).pos
  refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hr.trans hsub),
    (subproduct_le (Finset.inter_subset_inter hr (Finset.Subset.refl _))
      (fun p h => pos p (Finset.mem_inter.mp h).1)).trans hf,
    r ∩ v, Finset.mem_powerset.mpr Finset.inter_subset_left,
    Disjoint.mono_left Finset.inter_subset_right hd,
    (subproduct_le Finset.inter_subset_right fun p h => pos p (Finset.mem_powerset.mp hv h)).trans hb,?_⟩
  have hsub' : r \ (r ∩ v) ⊆ s \ v := by
    intro p h
    obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp h
    exact Finset.mem_sdiff.mpr ⟨hr h1,fun hv' => h2 (Finset.mem_inter.mpr ⟨h1,hv'⟩)⟩
  exact (subproduct_le hsub' fun p h => pos p (Finset.mem_sdiff.mp h).1).trans hh

theorem transferable_euler {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime)
    (F : Finset ℕ) {B H T : ℕ} (hb : 1 ≤ B) (hh : 1 ≤ H) (ht : 1 ≤ T) :
    let S := transferableMasks P F B H T
    selbergOptWeight S ∅ = 1 ∧
      selbergQuadForm S (selbergOptWeight S) = 1 / selbergG S := by
  intro S
  have h0 : ∅ ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),?_,
      ∅, Finset.mem_powerset.mpr (Finset.empty_subset _), by simp, ?_, ?_⟩
    · simpa [maskProduct] using ht
    · simpa [maskProduct] using hb
    · simpa [maskProduct] using Nat.mul_le_mul hh hh
  have ge : ∀ s ∈ S, ∀ p ∈ s, 2 ≤ p := by
    intro s hs p h
    exact (hp p (Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1 h)).two_le
  obtain ⟨h1,h2,_⟩ := selberg_optimal_weight_with_euler_ratio S h0
    (fun _ hs _ hr => transferable_down hp hs hr) ge
  exact ⟨h1,h2⟩

theorem rung_subset_transferable {P F U : Finset ℕ} {B H T : ℕ}
    (hp : ∀ p ∈ P, p.Prime) (ht : T ≤ H) (hf : F ⊆ U)
    (hu : ∀ p ∈ U, T*p ≤ H*H) :
    rungMaskFamily P F U B H T ⊆ transferableMasks P F B H T := by
  intro s hs
  obtain ⟨hsub,h1,h2,h3⟩ := Finset.mem_filter.mp hs
  obtain ⟨d,hd,hf',_,hh,hb⟩ := mask_rung_split
    (fun p h => (hp p (Finset.mem_powerset.mp hsub h)).pos) ht hf hu h1 h2 h3
  refine Finset.mem_filter.mpr ⟨hsub,h2,s \ d,Finset.mem_powerset.mpr Finset.sdiff_subset,
    Finset.disjoint_left.mpr ?_,hb,?_⟩
  · intro p h h'
    exact (Finset.mem_sdiff.mp h).2 (hf' (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp h).1,h'⟩))
  · rwa [Finset.sdiff_sdiff_eq_self hd]

/-- A whole reserved group may contain one, two or more primes.
Only one occurrence of each label pays into the short product. -/
theorem reserved_group_addition {P F s d : Finset ℕ} {B H T : ℕ}
    (hp : ∀ p ∈ P, p.Prime) (hs : s ⊆ P) (hd : d ⊆ s)
    (ht : maskProduct (s ∩ F) ≤ T) (hb : maskProduct (s \ d) ≤ B)
    (hh : T * maskProduct d ≤ H*H) (hex : B*H < maskProduct s) (U : Finset ℕ) :
    s ∈ transferableMasks P F B H T \ rungMaskFamily P F U B H T := by
  let D := (s ∩ F) ∪ d
  have hD : D ⊆ s := Finset.union_subset Finset.inter_subset_left hd
  have pos (p : ℕ) (h : p ∈ s) := (hp p (hs h)).pos
  have hpos : 0 < maskProduct ((s ∩ F) ∩ d) :=
    Finset.prod_pos fun p h => pos p (hd (Finset.mem_inter.mp h).2)
  have bound : maskProduct D ≤ H*H := by
    calc
      _ ≤ maskProduct D * maskProduct ((s ∩ F) ∩ d) := Nat.le_mul_of_pos_right _ hpos
      _ = maskProduct (s ∩ F) * maskProduct d := Finset.prod_union_inter
      _ ≤ _ := (Nat.mul_le_mul_right _ ht).trans hh
  have sub : s \ D ⊆ s \ d := fun _ h =>
    Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp h).1,fun h' =>
      (Finset.mem_sdiff.mp h).2 (Finset.mem_union_right _ h')⟩
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr hs,ht,s \ D,Finset.mem_powerset.mpr Finset.sdiff_subset,
      Finset.disjoint_left.mpr ?_,
      (subproduct_le sub fun p h => pos p (Finset.mem_sdiff.mp h).1).trans hb,?_⟩,
    fun he => hex.not_ge (Finset.mem_filter.mp he).2.1⟩
  · intro p h h'
    exact (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left d
      (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp h).1,h'⟩))
  · rwa [Finset.sdiff_sdiff_eq_self hD]

/-- The relative product estimate and the actual quotient grid use one
choice of moved labels. No coprimality between the two masks is needed. -/
theorem transferable_placement {P F s t : Finset ℕ} {B H T : ℕ}
    (hp : ∀ p ∈ P, p.Prime) (hs : s ∈ transferableMasks P F B H T)
    (ht : t ∈ transferableMasks P F B H T) (hle : maskProduct t ≤ maskProduct s)
    {m : ℕ} (hm : 0 < m) (W i r : ℕ) :
    ∃ v ⊆ s, Disjoint v F ∧ maskProduct v ≤ B ∧
      let j := maskProduct ((s ∪ t) \ v)
      let a := m * maskProduct v
      let x := W*i+r
      j ≤ maskProduct v * (H*H)*(H*H) ∧
      j*a = m*maskProduct (s ∪ t) ∧ x/(j*a) = x/a/j ∧ x%(j*a) = x%a + a*(x/a%j) := by
  obtain ⟨hsP,_,v,hv,hf,hb,hh⟩ := Finset.mem_filter.mp hs
  have hv' := Finset.mem_powerset.mp hv
  have htP := Finset.mem_powerset.mp (Finset.mem_filter.mp ht).1
  have hu (p : ℕ) (h : p ∈ s ∪ t) := hp p (Finset.union_subset (Finset.mem_powerset.mp hsP) htP h)
  have hrel := rung_relative_product Finset.sdiff_subset
    (fun p h => (hp p (htP h)).pos) hle hh
  rw [Finset.sdiff_sdiff_eq_self hv'] at hrel
  obtain ⟨he,hq,hr⟩ := rung_union_wave_shear hv' hu hm W i r
  exact ⟨v,hv',hf,hb,hrel,he,by rw [he]; exact hq,by rw [he]; exact hr⟩

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

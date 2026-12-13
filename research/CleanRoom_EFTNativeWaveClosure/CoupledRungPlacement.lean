module

public import SplitWaveMask

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

private theorem pooled_union_bound {s t : Finset ℕ} (ht : ∀ p ∈ t, 0 < p) :
    maskProduct (s ∪ t) ≤ maskProduct s * maskProduct t := by
  have h : 0 < maskProduct (s ∩ t) := Finset.prod_pos fun p hp => ht p (Finset.mem_inter.mp hp).2
  exact (Nat.le_mul_of_pos_right _ h).trans_eq Finset.prod_union_inter

/-- Transfer the complement of the reserved labels. The shorter side is
bounded relative to the transferred product on each union individually. -/
theorem rung_relative_product {s t d : Finset ℕ} {H : ℕ}
    (hd : d ⊆ s) (ht : ∀ p ∈ t, 0 < p) (hle : maskProduct t ≤ maskProduct s)
    (hh : maskProduct d ≤ H*H) :
    let v := s \ d
    maskProduct ((s ∪ t) \ v) ≤ maskProduct v * (H*H)*(H*H) := by
  intro v
  have h₁ : maskProduct (t \ v) ≤ maskProduct t :=
    Finset.prod_le_prod_of_subset_of_one_le Finset.sdiff_subset (fun p h _ => ht _ h)
  have h₂ : maskProduct s = maskProduct v * maskProduct d := (Finset.prod_sdiff hd).symm
  have h₃ : (s ∪ t) \ v = d ∪ (t \ v) := by
    rw [Finset.union_sdiff_distrib]
    congr 1
    exact Finset.sdiff_sdiff_eq_self hd
  rw [h₃]
  calc
    _ ≤ maskProduct d * maskProduct (t \ v) :=
      pooled_union_bound fun p h => ht p (Finset.mem_sdiff.mp h).1
    _ ≤ H*H * maskProduct s := Nat.mul_le_mul hh (h₁.trans hle)
    _ ≤ H*H * (maskProduct v * (H*H)) := by
      rw [h₂]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hh)
    _ = _ := mul_comm _ _

/-- Price both simultaneous restrictions on the same physical union.
The scalar B can remain small while the auxiliary rung H grows. -/
theorem rung_relative_placement {P F U s t : Finset ℕ} {B H T : ℕ}
    (hp : ∀ p ∈ P, p.Prime) (ht : T ≤ H) (hf : F ⊆ U)
    (hu : ∀ p ∈ U, T*p ≤ H*H)
    (hs : s ∈ rungMaskFamily P F U B H T) (ht' : t ∈ rungMaskFamily P F U B H T)
    (horder : maskProduct t ≤ maskProduct s) :
    ∃ v ⊆ s, Disjoint v F ∧ maskProduct v ≤ B ∧
      maskProduct ((s ∪ t) \ v) ≤ maskProduct v * (H*H)*(H*H) := by
  obtain ⟨d,hd,hf',_,hb,_,hh,_⟩ := rung_union_placements hp ht hf hu hs ht' horder
  have hpos (p : ℕ) (h : p ∈ t) := (hp p
    (Finset.mem_powerset.mp (Finset.mem_filter.mp ht').1 h)).pos
  refine ⟨s \ d,Finset.sdiff_subset,?_,hb,rung_relative_product hd hpos horder hh⟩
  refine Finset.disjoint_left.mpr fun p h h' => ?_
  exact (Finset.mem_sdiff.mp h).2 (hf' (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp h).1,h'⟩))

/-- Minimax of two rational affine branches, with the reserved thousandth.
Below four fifths use the elementary triangular branch. -/
theorem relative_axis_room {t l h j : ℚ} (hs : 4*h+633/1000 ≤ t) (hj : j ≤ l+4*h) :
    let a := t+l
    (a ≤ 4/5 ∧ j+1/1000 ≤ 998/1000-3*a/4) ∨
    (4/5 ≤ a ∧ j+1/1000 ≤ max (-3271/21000+a/2) (-9711/11000+139*a/110)) := by
  intro a
  have hab : j+633/1000 ≤ a := by unfold a; linarith
  rcases le_total a (4/5) with hl|hr
  · exact Or.inl ⟨hl,by linarith⟩
  refine Or.inr ⟨hr,?_⟩
  rcases le_total a (3359/3528) with hc|hc
  · exact le_trans (by linarith) (le_max_left _ _)
  · exact le_trans (by linarith) (le_max_right _ _)

/-- A tier of transferable labels from both sets is one pool. The same
physical label cannot be moved twice, even when it belongs to both sets. -/
private theorem pooled_cross {U : Finset ℕ} {H : ℕ} (hh : 1 ≤ H)
    (hp : ∀ p ∈ U, 0 < p ∧ p ≤ H*H) :
    ∃ v ⊆ U, maskProduct v ≤ H*H ∧ (H ≤ maskProduct v ∨ v = U) := by
  induction U using Finset.induction_on with
  | empty =>
    exact ⟨∅,Finset.Subset.refl _,by simpa [maskProduct] using Nat.mul_le_mul hh hh,Or.inr rfl⟩
  | @insert p U h ih =>
    obtain ⟨_,h₁⟩ := hp p (Finset.mem_insert_self _ _)
    rcases le_total H p with h₂|h₂
    · refine ⟨{p},Finset.singleton_subset_iff.mpr (Finset.mem_insert_self p U),?_,Or.inl ?_⟩
      · simpa [maskProduct] using h₁
      · simpa [maskProduct] using h₂
    obtain ⟨v,hv,hb,hc⟩ := ih (fun i hi => hp i (Finset.mem_insert_of_mem hi))
    rcases hc with hc|rfl
    · exact ⟨v,hv.trans (Finset.subset_insert _ _),hb,Or.inl hc⟩
    rcases le_total H (maskProduct v) with ht|ht
    · exact ⟨v,Finset.subset_insert _ _,hb,Or.inl ht⟩
    refine ⟨insert p v,Finset.Subset.refl _,?_,Or.inr rfl⟩
    rw [show maskProduct (insert p v) = p * maskProduct v from Finset.prod_insert h]
    exact Nat.mul_le_mul h₂ ht

/-- Each mask has its own cap outside the pool. Exhaustion pays the base
price. On a crossing, keep the actual joint product including overlap. -/
theorem pooled_match_placement {s t U : Finset ℕ} {B H D : ℕ} (hh : 1 ≤ H)
    (hp : ∀ p ∈ s ∪ t, 0 < p) (hu : ∀ p ∈ U, p ≤ H*H)
    (hs : maskProduct s ≤ D) (ht : maskProduct t ≤ D)
    (h₁ : maskProduct (s \ U) ≤ B) (h₂ : maskProduct (t \ U) ≤ B) :
    ∃ v ⊆ (s ∪ t) ∩ U, maskProduct v ≤ H*H ∧
      (maskProduct ((s ∪ t) \ v) ≤ B*B ∨
       H ≤ maskProduct v ∧ maskProduct ((s ∪ t) \ v)*maskProduct v ≤ D*D) := by
  obtain ⟨v,hv,hb,hc⟩ := pooled_cross (U := (s ∪ t) ∩ U) hh (fun p h =>
    ⟨hp p (Finset.mem_inter.mp h).1,hu p (Finset.mem_inter.mp h).2⟩)
  refine ⟨v,hv,hb,?_⟩
  rcases hc with hc|rfl
  · refine Or.inr ⟨hc,?_⟩
    have hprod : maskProduct ((s ∪ t) \ v)*maskProduct v = maskProduct (s ∪ t) :=
      Finset.prod_sdiff (hv.trans Finset.inter_subset_left)
    rw [hprod]
    exact (pooled_union_bound (fun p h => hp p (Finset.mem_union_right s h))).trans (Nat.mul_le_mul hs ht)
  · left
    have he : (s ∪ t) \ ((s ∪ t) ∩ U) = (s \ U) ∪ (t \ U) := by
      ext p
      simp only [Finset.mem_union,Finset.mem_sdiff,Finset.mem_inter]
      tauto
    rw [he]
    exact (pooled_union_bound (fun p h => hp p
      (Finset.mem_union_right s (Finset.mem_sdiff.mp h).1))).trans (Nat.mul_le_mul h₁ h₂)

/-- Attached allowance takes the better of two increasing affine branches
after the threshold is crossed. Comparisons are pure rational arithmetic. -/
theorem pooled_match_room {a t h v R d j : ℚ} (hv : 0 ≤ v)
    (hr : 2*R+a+1/1000 ≤ -9711/11000+139*t/110)
    (hd : 2*(R+d)+a+1/1000 ≤ h +
      max (-9711/11000+139*(t+h)/110) (-4549/2125+173*(t+h)/68))
    (hj : j ≤ 2*R ∨ h ≤ v ∧ j+v ≤ 2*(R+d)) :
    j+a+1/1000 ≤ max (-9711/11000+139*(t+v)/110) (-4549/2125+173*(t+v)/68) := by
  rcases hj with hj|⟨hle,hj⟩
  · exact le_trans (by linarith) (le_max_left _ _)
  have hinc := max_le_max (show -9711/11000+139*(t+h)/110 ≤ -9711/11000+139*(t+v)/110 by linarith)
    (show -4549/2125+173*(t+h)/68 ≤ -4549/2125+173*(t+v)/68 by linarith)
  exact (show j+a+1/1000 ≤ max (-9711/11000+139*(t+h)/110)
    (-4549/2125+173*(t+h)/68) by linarith only [hj,hle,hd]).trans hinc

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

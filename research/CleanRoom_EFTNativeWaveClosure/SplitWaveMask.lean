module

public import SimplexPairReuse
public import PrimeSourcePhaseEnvelope
public import LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

open Goldbach.Research.PairedContinuation.SelbergLambdaSquaredAndReversePlacementBridge
open LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence

@[expose] public section

/-- Work with distinct strike labels. Every set represents a squarefree modulus. -/
def maskProduct (s : Finset ℕ) : ℕ := ∏ p ∈ s, p

private theorem mask_mono {s t : Finset ℕ} (hst : s ⊆ t)
    (hp : ∀ p ∈ t, 1 ≤ p) : maskProduct s ≤ maskProduct t :=
  Finset.prod_le_prod_of_subset_of_one_le hst fun p h _ => hp p h

private theorem mask_difference {s t : Finset ℕ} (hst : s ⊆ t) :
    maskProduct (t \ s) * maskProduct s = maskProduct t :=
  Finset.prod_sdiff hst

private theorem mask_union_le {s t : Finset ℕ} (ht : ∀ p ∈ t, 1 ≤ p) :
    maskProduct (s ∪ t) ≤ maskProduct s * maskProduct t := by
  have h : 1 ≤ maskProduct (s ∩ t) :=
    show 0 < ∏ p ∈ s ∩ t, p from Finset.prod_pos fun p hp => ht p (Finset.mem_inter.mp hp).2
  calc
    _ ≤ maskProduct (s ∪ t) * maskProduct (s ∩ t) := Nat.le_mul_of_pos_right _ h
    _ = _ := Finset.prod_union_inter

/-- Greedy selection from an unordered source set. One label past H
can be selected immediately. Otherwise meeting H costs at most H squared. -/
private theorem mask_greedy (s : Finset ℕ) {L H : ℕ} (hl : 1 ≤ L) (hh : L ≤ H)
    (hp : ∀ p ∈ s, L*p ≤ H*H) :
    ∃ d ⊆ s, L * maskProduct d ≤ H*H ∧ (H ≤ L * maskProduct d ∨ d = s) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨∅, Finset.Subset.refl _, ?_, Or.inr rfl⟩
    simpa [maskProduct] using hh.trans (Nat.le_mul_of_pos_right H (hl.trans hh))
  | @insert p s hps ih =>
    by_cases h : H ≤ p
    · refine ⟨{p}, Finset.singleton_subset_iff.mpr (Finset.mem_insert_self p s), ?_, Or.inl ?_⟩
      · simpa [maskProduct] using hp p (Finset.mem_insert_self p s)
      · simpa [maskProduct] using h.trans (Nat.le_mul_of_pos_left p hl)
    obtain ⟨d,hd,hb,hdone⟩ := ih (fun i hi => hp i (Finset.mem_insert_of_mem hi))
    rcases hdone with hdone|rfl
    · exact ⟨d,hd.trans (Finset.subset_insert p s),hb,Or.inl hdone⟩
    by_cases ha : H ≤ L * maskProduct d
    · exact ⟨d,Finset.subset_insert p d,hb,Or.inl ha⟩
    refine ⟨insert p d, Finset.Subset.refl _, ?_, Or.inr rfl⟩
    have he : maskProduct (insert p d) = p * maskProduct d := Finset.prod_insert hps
    rw [he, mul_left_comm]
    exact Nat.mul_le_mul (le_of_not_ge h) (le_of_not_ge ha)

/-- The forced set F stays in d. Labels outside U stay in its complement.
The construction works on a clipped support with no assumptions on its density. -/
theorem mask_rung_split {s F U : Finset ℕ} {B H T : ℕ}
    (hpos : ∀ p ∈ s, 1 ≤ p) (ht : T ≤ H) (hf : F ⊆ U)
    (hu : ∀ p ∈ U, T * p ≤ H * H)
    (hs : maskProduct s ≤ B * H)
    (ha : maskProduct (s ∩ F) ≤ T) (hz : maskProduct (s \ U) ≤ B) :
    ∃ d ⊆ s, s ∩ F ⊆ d ∧ d ⊆ U ∧ maskProduct d ≤ H*H ∧
      maskProduct (s \ d) ≤ B := by
  let a := s ∩ F
  let b := (s ∩ U) \ a
  have haU : a ⊆ s ∩ U := Finset.inter_subset_inter (Finset.Subset.refl _) hf
  have h1 : 1 ≤ maskProduct a :=
    show 0 < ∏ p ∈ a, p from Finset.prod_pos fun p hp => hpos p (Finset.mem_inter.mp hp).1
  have hb : ∀ p ∈ b, maskProduct a * p ≤ H*H := by
    intro p hp
    exact (Nat.mul_le_mul_right p ha).trans (hu p (Finset.mem_inter.mp (Finset.mem_sdiff.mp hp).1).2)
  obtain ⟨m,hm,hbnd,hdone⟩ := mask_greedy b h1 (ha.trans ht) hb
  have hsub : a ∪ m ⊆ s ∩ U := Finset.union_subset haU (hm.trans Finset.sdiff_subset)
  have hds : a ∪ m ⊆ s := hsub.trans Finset.inter_subset_left
  have he : maskProduct (a ∪ m) = maskProduct a * maskProduct m :=
    Finset.prod_union (Finset.disjoint_left.mpr fun _ h h' => (Finset.mem_sdiff.mp (hm h')).2 h)
  refine ⟨a ∪ m,hds,Finset.subset_union_left,hsub.trans Finset.inter_subset_right,
    he.trans_le hbnd,?_⟩
  rcases hdone with hdone|hdone
  · apply Nat.le_of_mul_le_mul_right _ (h1.trans (ha.trans ht))
    calc
      _ ≤ maskProduct (s \ (a ∪ m)) * maskProduct (a ∪ m) :=
        Nat.mul_le_mul_left _ (hdone.trans_eq he.symm)
      _ = maskProduct s := mask_difference hds
      _ ≤ _ := hs
  · have eq : s \ (a ∪ m) = s \ U := by
      rw [hdone]
      ext i
      simp only [a,b,Finset.mem_inter,Finset.mem_union,Finset.mem_sdiff]
      have hf' : i ∈ F → i ∈ U := fun h => hf h
      tauto
    rwa [eq]

def rungMaskFamily (P F U : Finset ℕ) (B H T : ℕ) : Finset (Finset ℕ) :=
  P.powerset.filter fun s =>
    maskProduct s ≤ B*H ∧ maskProduct (s ∩ F) ≤ T ∧ maskProduct (s \ U) ≤ B

/-- A clipped factor support remains downward closed, so it has its
own exact quadratic Euler value even when the product cutoff is enlarged. -/
theorem rung_mask_euler {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (F U : Finset ℕ) {B H T : ℕ} (hb : 1 ≤ B) (hh : 1 ≤ H) (ht : 1 ≤ T) :
    let S := rungMaskFamily P F U B H T
    selbergOptWeight S ∅ = 1 ∧
      selbergQuadForm S (selbergOptWeight S) = 1 / selbergG S := by
  let S := rungMaskFamily P F U B H T
  have h0 : ∅ ∈ S := by
    have hp : 1 ≤ B*H := hb.trans (Nat.le_mul_of_pos_right _ hh)
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),?_⟩
    simpa only [maskProduct, Finset.empty_inter,Finset.empty_sdiff,Finset.prod_empty] using
      And.intro hp (And.intro ht hb)
  have down : ∀ s ∈ S, ∀ r ⊆ s, r ∈ S := by
    intro s hs r hr
    obtain ⟨hsub,h1,h2,h3⟩ := Finset.mem_filter.mp hs
    have hl := Finset.mem_powerset.mp hsub
    have hge : ∀ p ∈ s, 1 ≤ p := fun p h => (hP p (hl h)).pos
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hr.trans hl),
      (mask_mono hr hge).trans h1, ?_, ?_⟩
    · exact (mask_mono (Finset.inter_subset_inter hr (Finset.Subset.refl F))
        fun p h => hge p (Finset.mem_inter.mp h).1).trans h2
    · have he : r \ U ⊆ s \ U := by
        intro p h
        obtain ⟨ha,hb'⟩ := Finset.mem_sdiff.mp h
        exact Finset.mem_sdiff.mpr ⟨hr ha,hb'⟩
      exact (mask_mono he fun p h => hge p (Finset.mem_sdiff.mp h).1).trans h3
  have ge : ∀ s ∈ S, ∀ p ∈ s, 2 ≤ p := by
    intro s hs p hp
    exact (hP p ((Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1) hp)).two_le
  obtain ⟨h1,h2,_⟩ := selberg_optimal_weight_with_euler_ratio S h0 down ge
  exact ⟨h1,h2⟩

/-- Both orientations on the same union. In the first, move the complement
of d. In the second, move d itself. A shared label moves at most once. -/
theorem rung_union_placements {P F U s t : Finset ℕ} {B H T : ℕ}
    (hp : ∀ p ∈ P, p.Prime) (ht : T ≤ H) (hf : F ⊆ U)
    (hu : ∀ p ∈ U, T*p ≤ H*H)
    (hs : s ∈ rungMaskFamily P F U B H T) (ht' : t ∈ rungMaskFamily P F U B H T)
    (horder : maskProduct t ≤ maskProduct s) :
    ∃ d ⊆ s, s ∩ F ⊆ d ∧ d ⊆ U ∧
      maskProduct (s \ d) ≤ B ∧ maskProduct ((s ∪ t) \ (s \ d)) ≤ B * H * H * H ∧
      maskProduct d ≤ H*H ∧ maskProduct ((s ∪ t) \ d) ≤ B*B*maskProduct d := by
  obtain ⟨hS,h1,h2,h3⟩ := Finset.mem_filter.mp hs
  obtain ⟨hT,h4,_⟩ := Finset.mem_filter.mp ht'
  have pos : ∀ p ∈ s, 1 ≤ p := fun p h => (hp p (Finset.mem_powerset.mp hS h)).pos
  have posT : ∀ p ∈ t, 1 ≤ p := fun p h => (hp p (Finset.mem_powerset.mp hT h)).pos
  obtain ⟨d,hd,ha,hb,hc,hz⟩ := mask_rung_split pos ht hf hu h1 h2 h3
  have le (v : Finset ℕ) : maskProduct ((s ∪ t) \ v) ≤ maskProduct (s \ v) * maskProduct t := by
    rw [Finset.union_sdiff_distrib]
    exact (mask_union_le (fun p h => posT p (Finset.mem_sdiff.mp h).1)).trans
      (Nat.mul_le_mul_left _ (mask_mono Finset.sdiff_subset posT))
  refine ⟨d,hd,ha,hb,hz,?_,hc,?_⟩
  · have h := le (s \ d)
    rw [Finset.sdiff_sdiff_eq_self hd] at h
    exact h.trans ((Nat.mul_le_mul hc h4).trans_eq (by ring))
  · calc
      _ ≤ _ := le d
      _ ≤ B * maskProduct s := Nat.mul_le_mul hz horder
      _ = B * (maskProduct (s \ d) * maskProduct d) :=
        congrArg (B * ·) (mask_difference hd).symm
      _ ≤ B * (B * maskProduct d) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hz)
      _ = _ := by ring

/-- Transport the union modulus through a chosen long factor. The equality
also holds at the endpoints and at addresses with no strike. -/
theorem rung_union_wave_shear {s t v : Finset ℕ} (hv : v ⊆ s)
    (hp : ∀ p ∈ s ∪ t, p.Prime) {m : ℕ} (hm : 0 < m)
    (W i r : ℕ) :
    let P := m * maskProduct v
    let Q := maskProduct ((s ∪ t) \ v)
    let x := W*i+r
    Q*P = m*maskProduct (s ∪ t) ∧
    x/(m*maskProduct (s ∪ t)) = x/P/Q ∧
    x%(m*maskProduct (s ∪ t)) = x%P + P*(x/P%Q) := by
  intro P Q x
  have h := hv.trans (Finset.subset_union_left (s₁ := s) (s₂ := t))
  have hvp : 0 < P := Nat.mul_pos hm (Finset.prod_pos fun p h' => (hp p (h h')).pos)
  have hqp : 0 < Q := by
    unfold Q maskProduct
    exact Finset.prod_pos fun p h' => (hp p (Finset.mem_sdiff.mp h').1).pos
  have he : Q * P = m * maskProduct (s ∪ t) := by
    unfold P Q
    rw [mul_left_comm,mask_difference h]
  rw [← he]
  exact ⟨rfl,lifted_quotient_eq x P Q hvp hqp,lifted_remainder_eq x P Q hvp hqp⟩

/-- In exponent coordinates the BA1 branch gains more room than the
factor shifted off the attached mask costs. -/
theorem matching_rung_room {t a v R : ℚ} (hv : 0 ≤ v)
    (hr : 2*R + a ≤ -9711/11000 + 139/110*t - 1/1000) :
    2*R+v+a ≤ -9711/11000 + 139/110*(t+v) - 1/1000 := by
  linarith

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

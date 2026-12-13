module

public import CollarCofactorMask

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section


open Goldbach.Research.PairedContinuation.CenteredDivisorPhaseAndGrowingWheelBridge
open Goldbach.Research.PairedContinuation.SelbergLambdaSquaredAndReversePlacementBridge
open Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge

open PrimePulseGenerator.PrimePulseGeneratorSource (bPulse_eq_one_iff_dvd)

/-- The pair ledger pays once for each unordered pair. -/
theorem collar_pair_half (P : Finset ℕ) :
    2 * (∑ t ∈ P.powersetCard 2, (1:ℚ) / (↑(∏ p ∈ t,p):ℚ)) ≤
      bandReciprocals P ^ 2 := by
  induction P using Finset.induction_on with
  | empty =>
    have he : (∅ : Finset ℕ).powersetCard 2 = ∅ := Finset.eq_empty_of_forall_notMem fun t ht => by
      obtain ⟨h,h'⟩ := Finset.mem_powersetCard.mp ht
      simp [Finset.subset_empty.mp h] at h'
    simp [bandReciprocals,he]
  | @insert p P hp ih =>
    let h := fun r => ({p,r} : Finset ℕ)
    have hh : (insert p P).powersetCard 2 = P.powersetCard 2 ∪ P.image h := by
      rw [Finset.powersetCard_succ_insert hp 1]
      congr 1
      ext t
      simp only [Finset.mem_image,Finset.mem_powersetCard]
      constructor
      · rintro ⟨v,⟨hs,h1⟩,rfl⟩
        obtain ⟨r,rfl⟩ := Finset.card_eq_one.mp h1
        exact ⟨r,Finset.singleton_subset_iff.mp hs,rfl⟩
      · rintro ⟨r,hr,rfl⟩
        exact ⟨{r},⟨Finset.singleton_subset_iff.mpr hr,Finset.card_singleton _⟩,rfl⟩
    have hd : Disjoint (P.powersetCard 2) (P.image h) := by
      apply Finset.disjoint_left.mpr
      intro t ht ht'
      obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp ht'
      exact hp ((Finset.mem_powersetCard.mp ht).1 (Finset.mem_insert_self _ _))
    have hi : Set.InjOn h P := by
      intro r hr s _ he
      have hne : r ≠ p := fun h => hp (h ▸ hr)
      exact (Finset.mem_singleton.mp ((Finset.mem_insert.mp
        (show r ∈ h s from he ▸ (show r ∈ h r by simp [h]))).resolve_left hne))
    have hsum : (∑ r ∈ P,(1:ℚ)/(↑(∏ i ∈ h r,i):ℚ)) =
        1/(p:ℚ)*bandReciprocals P := by
      rw [bandReciprocals,Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hne : p ≠ r := fun he => hp (he.symm ▸ hr)
      simp [h,hne,div_eq_mul_inv,mul_comm]
    rw [hh,Finset.sum_union hd,Finset.sum_image hi,hsum,
      show bandReciprocals (insert p P) = 1/(p:ℚ)+bandReciprocals P from Finset.sum_insert hp]
    nlinarith only [ih,sq_nonneg (1/(p:ℚ))]

theorem collar_band_geometry {A U Y Z x p r : ℕ} (hA : 0 < A)
    (hx : x ≤ U) (hy : Y*U ≤ A^2) (hz : U^2 ≤ Z*A^3)
    (h : A*(p*r) < x) (hp : A < p*r*p) (hr : A < p*r*r) :
    Y < p ∧ p ≤ Z := by
  have hu := Nat.zero_lt_of_lt (h.trans_le hx)
  have hg := Nat.mul_lt_mul_of_pos_left hp hA
  rw [← mul_assoc] at hg
  have hlo : Y < p := Nat.lt_of_mul_lt_mul_right ((hy.trans_lt (by
    rw [pow_two]
    exact hg.trans_le (Nat.mul_le_mul_right p (h.trans_le hx).le))).trans_eq (mul_comm U p))
  have hu2 := Nat.pow_le_pow_left (h.trans_le hx).le 2
  have hm : A^3 * p ≤ U^2 := by
    calc
      _ = (A^2*p)*A := by ring
      _ ≤ (A^2*p)*(p*r*r) := Nat.mul_le_mul_left _ hr.le
      _ = (A*(p*r))^2 := by ring
      _ ≤ _ := hu2
  exact ⟨hlo,Nat.le_of_mul_le_mul_left ((hm.trans hz).trans_eq (mul_comm Z _)) (pow_pos hA 3)⟩

theorem collar_pair_in_band {N x A U Y Z : ℕ} (hA : 0 < A) (hx : x ≤ U)
    (hy : Y*U ≤ A^2) (hz : U^2 ≤ Z*A^3)
    {t : Finset ℕ} (ht : t ∈ (sharpFrontierSources N x).powerset)
    (hc : pairCollar A x t) :
    t ∈ (collarBand Y Z).powersetCard 2 := by
  obtain ⟨h2,h1,h0,_⟩ := hc
  obtain ⟨p,r,hne,rfl⟩ := Finset.card_eq_two.mp h2
  have hp := (Finset.mem_filter.mp (Finset.mem_powerset.mp ht (Finset.mem_insert_self _ _))).2.1
  have hr := (Finset.mem_filter.mp (Finset.mem_powerset.mp ht (Finset.mem_insert_of_mem
    (Finset.mem_singleton_self _)))).2.1
  simp only [Finset.prod_insert (show p ∉ ({r}:Finset ℕ) by simp [hne]),Finset.prod_singleton] at h1 h0
  have hp' := h1.trans_le (Nat.mul_le_mul_left (p*r)
    (Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p r)))
  have hr' := h1.trans_le (Nat.mul_le_mul_left (p*r)
    (Nat.minFac_le_of_dvd hr.two_le (dvd_mul_left r p)))
  have hpb := collar_band_geometry hA hx hy hz h0 hp' hr'
  rw [mul_comm p r] at h0 hp' hr'
  have hrb := collar_band_geometry hA hx hy hz h0 hr' hp'
  exact Finset.mem_powersetCard.mpr ⟨Finset.insert_subset
    (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr hpb,hp⟩)
    (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr hrb,hr⟩)),h2⟩



def collarLabels (N x A : ℕ) : Finset (Finset ℕ) :=
  (sharpFrontierSources N x).powerset.filter (pairCollar A x)

theorem collar_unroll_cell {N L H U A Y D : ℕ} (hA : 0 < A) (hy : Y*U ≤ A^2)
    (hD : D ≤ Y) (X : Finset ℕ)
    (hx : ∀ x ∈ X, N*N < x ∧ x ≤ U ∧ L < x ∧ x ≤ L+H)
    (t : Finset ℕ) :
    (X.filter (fun x => t ∈ collarLabels N x A)).card ≤
      collarClearCount L H (∏ p ∈ t,p) D := by
  let m := ∏ p ∈ t,p
  have hg (x : ℕ) (h : x ∈ X.filter (fun x => t ∈ collarLabels N x A)) :
      m ∣ x ∧ 0 < m := by
    obtain ⟨hX,ht⟩ := Finset.mem_filter.mp h
    have hd := collar_label_dvd (hx x hX).1 (Finset.mem_powerset.mp (Finset.mem_filter.mp ht).1)
    exact ⟨hd,Nat.pos_of_dvd_of_pos hd (Nat.zero_lt_of_lt (hx x hX).1)⟩
  unfold collarClearCount sieveCoprimeCount
  refine Finset.card_le_card_of_injOn (fun x => x/m) ?_ ?_
  · intro x h
    obtain ⟨hd,hm⟩ := hg x h
    obtain ⟨hX,ht⟩ := Finset.mem_filter.mp h
    obtain ⟨_,hU,hL,hH⟩ := hx x hX
    obtain ⟨_,_,hh,hclear⟩ := (Finset.mem_filter.mp ht).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
      ⟨(Nat.div_lt_iff_lt_mul hm).mpr (by rw [Nat.div_mul_cancel hd]; exact hL),
        Nat.div_le_div_right hH⟩,?_⟩
    intro p hp hd'
    obtain ⟨hb,hp'⟩ := Finset.mem_filter.mp hp
    have hpD := (Finset.mem_Icc.mp hb).2.trans hD
    have hy' : Y*m ≤ A := by
      apply Nat.le_of_mul_le_mul_right _ hA
      rw [mul_assoc,mul_comm m A]
      exact (Nat.mul_le_mul_left Y (hh.trans_le hU).le).trans (hy.trans_eq (pow_two A))
    have hpY := hpD.trans ((Nat.le_div_iff_mul_le hm).mpr hy')
    have hu : 1 ≤ x/m := Nat.div_pos (Nat.le_of_dvd (Nat.zero_lt_of_lt hL) hd) hm
    exact hclear p (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp'.two_le,hpY⟩,hp'⟩)
      ((bPulse_eq_one_iff_dvd hp'.pos hu).mpr hd')
  · intro x hx' z hz he
    change x/m = z/m at he
    rw [← Nat.div_mul_cancel (hg x hx').1,← Nat.div_mul_cancel (hg z hz).1,he]

theorem collar_pair_projection {N L H U A Y Z D : ℕ} (hA : 0 < A)
    (hy : Y*U ≤ A^2) (hz : U^2 ≤ Z*A^3) (hD : D ≤ Y)
    (X : Finset ℕ) (hx : ∀ x ∈ X, N*N < x ∧ x ≤ U ∧ L < x ∧ x ≤ L+H) :
    (∑ x ∈ X,singleCost N x A) ≤
      ∑ t ∈ (collarBand Y Z).powersetCard 2, (collarClearCount L H (∏ p ∈ t,p) D:ℚ) := by
  let B := (collarBand Y Z).powersetCard 2
  have he : ∀ x ∈ X, singleCost N x A =
      ∑ t ∈ B, if t ∈ collarLabels N x A then (1:ℚ) else 0 := by
    intro x h
    have heq : B.filter (fun t => t ∈ collarLabels N x A) = collarLabels N x A := by
      ext t
      rw [Finset.mem_filter]
      exact ⟨And.right,fun ht => ⟨collar_pair_in_band hA (hx x h).2.1 hy hz
        (Finset.mem_filter.mp ht).1 (Finset.mem_filter.mp ht).2,ht⟩⟩
    rw [← Finset.sum_filter,heq,Finset.sum_const,nsmul_eq_mul,mul_one]
    rfl
  rw [Finset.sum_congr rfl he,Finset.sum_comm]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  exact Nat.cast_le.mpr (collar_unroll_cell hA hy hD X hx t)


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

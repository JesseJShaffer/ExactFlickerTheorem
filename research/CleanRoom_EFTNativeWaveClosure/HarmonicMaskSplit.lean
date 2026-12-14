module

public import HarmonicMaskCount

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



open Goldbach.Research.PairedContinuation.CenteredDivisorPhaseAndGrowingWheelBridge
open Goldbach.Research.PairedContinuation.SelbergLambdaSquaredAndReversePlacementBridge
open Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge


theorem rung_price_split {D : ℕ} {P : Finset ℕ} (hP : P ⊆ rungPrimes D)
    (Y : Finset ℕ) :
    rungPrice D P ≤ rungPrice D (P \ Y) * rungPrice D (P ∩ Y) := by
  let F (t : Finset ℕ) := (t \ Y,t ∩ Y)
  let c (t : Finset ℕ) : ℚ := 1 / phiProd t
  have ht {t v Q : Finset ℕ} (h : t ∈ rungFaces D P) (hs : v ⊆ t) (hv : v ⊆ Q) :
      v ∈ rungFaces D Q := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hv,?_⟩
    apply le_trans _ (Finset.mem_filter.mp h).2
    exact Finset.prod_le_prod_of_subset_of_one_le hs fun p hp _ =>
      (collar_mask_labels (rung_face_sub hP h) p hp).pos
  have hinj : Set.InjOn F ↑(rungFaces D P) := by
    intro s _ t _ h
    simpa only [F,Finset.sdiff_union_inter] using congrArg
      (fun a : Finset ℕ × Finset ℕ => a.1 ∪ a.2) h
  have him : (rungFaces D P).image F ⊆
      rungFaces D (P \ Y) ×ˢ rungFaces D (P ∩ Y) := by
    intro u hu
    obtain ⟨t,h,rfl⟩ := Finset.mem_image.mp hu
    have hs := Finset.mem_powerset.mp (Finset.mem_filter.mp h).1
    exact Finset.mem_product.mpr ⟨ht h Finset.sdiff_subset (fun _ hp =>
      Finset.mem_sdiff.mpr ⟨hs (Finset.mem_sdiff.mp hp).1,(Finset.mem_sdiff.mp hp).2⟩),
      ht h Finset.inter_subset_left (Finset.inter_subset_inter hs (Finset.Subset.refl _))⟩
  have hb : (∑ t ∈ rungFaces D P,c t) ≤
      ∑ u ∈ rungFaces D (P \ Y) ×ˢ rungFaces D (P ∩ Y),c u.1*c u.2 := by
    refine Finset.sum_le_sum_of_injOn F hinj him (fun s _ => ?_)
      (fun u _ _ => mul_nonneg (rung_inv_nonneg _) (rung_inv_nonneg _))
    have hp : phiProd (s \ Y) * phiProd (s ∩ Y) = phiProd s := by
      have h : s \ (s ∩ Y) = s \ Y := by rw [Finset.inter_comm,Finset.sdiff_inter_self_right]
      unfold phiProd
      rw [← h,Finset.prod_sdiff Finset.inter_subset_left]
    change 1/phiProd s ≤ 1/phiProd (s \ Y)*(1/phiProd (s ∩ Y))
    rw [div_mul_div_comm,one_mul,hp]
  rw [Finset.sum_product] at hb
  change (∑ t ∈ rungFaces D P,c t) ≤ (∑ t ∈ rungFaces D (P \ Y),c t) *
    (∑ t ∈ rungFaces D (P ∩ Y),c t)
  rw [Finset.sum_mul_sum]
  exact hb

theorem rung_price_mean {D : ℕ} {P : Finset ℕ} (hP : P ⊆ rungPrimes D)
    {M : ℚ} (hm : M*M ≤ rungPrice D P) :
    (2:ℚ)^P.card * M ≤ ∑ Y ∈ P.powerset,rungPrice D Y := by
  have hval (Y : Finset ℕ) : 0 ≤ rungPrice D Y := Finset.sum_nonneg fun s _ => rung_inv_nonneg s
  have hsub (Y : Finset ℕ) (h : Y ∈ P.powerset) :
      M+M ≤ rungPrice D (P \ Y) + rungPrice D Y := by
    have he := hm.trans (rung_price_split hP Y)
    rw [Finset.inter_eq_right.mpr (Finset.mem_powerset.mp h)] at he
    nlinarith only [he,hval (P \ Y),hval Y,
      sq_nonneg (rungPrice D (P \ Y)-rungPrice D Y)]
  have hx := Finset.sum_le_sum hsub
  rw [Finset.sum_const,Finset.sum_add_distrib,three_complement P (rungPrice D),
    nsmul_eq_mul,Finset.card_powerset,Nat.cast_pow,Nat.cast_ofNat] at hx
  linarith only [hx]

theorem rung_price_octaves (a : ℕ) :
    1+(a:ℚ)/2 ≤ rungPrice (2^a) (rungPrimes (2^a)) :=
  (collar_harmonic_octaves a).trans (selberg_G_ge_harmonic_D _)


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

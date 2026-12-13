module

public import HarmonicMaskFamily

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



open Goldbach.Research.PairedContinuation.CenteredDivisorPhaseAndGrowingWheelBridge
open Goldbach.Research.PairedContinuation.SelbergLambdaSquaredAndReversePlacementBridge
open Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge

theorem harmonic_mask_normalized {P : Finset ℕ} (D : ℕ) (hp0 : P ⊆ rungPrimes D) (hd : 1 ≤ D) :
    let F := rungFaces D P
    selbergOptWeight F ∅ = 1 ∧ selbergQuadForm F (selbergOptWeight F) = 1 / selbergG F := by
  intro F
  have h0 : ∅ ∈ F := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),by simpa using hd⟩
  have hdown : ∀ s ∈ F, ∀ t ⊆ s,t ∈ F := by
    intro s hs t ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (ht.trans (Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1)),
      (Finset.prod_le_prod_of_subset_of_one_le ht (fun p hp _ =>
        (collar_mask_labels (rung_face_sub hp0 hs) p hp).one_le)).trans (Finset.mem_filter.mp hs).2⟩
  have hh := selberg_optimal_weight_with_euler_ratio F h0 hdown
    (fun _ h p hp => (collar_mask_labels (rung_face_sub hp0 h) p hp).two_le)
  exact ⟨hh.1,hh.2.1⟩

theorem harmonic_union_hits (L H m D : ℕ) {P : Finset ℕ} (hp0 : P ⊆ rungPrimes D) (hd : 1 ≤ D) :
    let F := rungFaces D P
    (sieveCoprimeCount P (L/m) ((L+H)/m) : ℚ) ≤
      ∑ s ∈ F, ∑ t ∈ F, selbergOptWeight F s * selbergOptWeight F t *
        (((L+H)/m/(∏ p ∈ s ∪ t,p) - L/m/(∏ p ∈ s ∪ t,p) : ℕ):ℚ) := by
  intro F
  let w := fun s => if s ∈ F then selbergOptWeight F s else 0
  have h0 : ∅ ∈ F := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),by simpa using hd⟩
  have hw : w ∅ = 1 := by simp only [w,ite_eq_left h0,(harmonic_mask_normalized D hp0 hd).1,F]
  have hp : ∀ p ∈ (∅ : Finset ℕ) ∪ P, p.Prime := by
    rw [Finset.empty_union]
    exact fun _ h => (Finset.mem_filter.mp (hp0 h)).2
  have hg := anchoredCore_selbergSq_singleSum_upper_bound ∅ P (Finset.disjoint_empty_left P)
    hp w hw (L/m) ((L+H)/m)
  rw [Finset.empty_union] at hg
  refine hg.trans_eq ?_
  have sub : F ⊆ P.powerset := Finset.filter_subset _ _
  rw [← Finset.sum_subset sub fun s _ hs => by simp [w,hs]]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [← Finset.sum_subset sub fun t _ ht => by simp [w,ht]]
  exact Finset.sum_congr rfl fun t ht => by simp [w,hs,ht,sieveCoprimeCount,Nat.card_Ioc]


theorem harmonic_mask_clip (L H : ℕ) {m D : ℕ} (hm : 0 < m) (hD : 0 < D)
    {P : Finset ℕ} (hP : P ⊆ rungPrimes D) :
    (sieveCoprimeCount P (L/m) ((L+H)/m) : ℚ) ≤ H/(m:ℚ) / rungPrice D P + (D:ℚ)^4 := by
  let F := rungFaces D P
  let w := selbergOptWeight F
  let K := (H:ℚ)/m
  have hp : 0 < selbergG F := rung_price_pos hD _
  have hmain : K * selbergQuadForm F w ≤ K / rungPrice D P := by
    rw [show selbergQuadForm F w = _ from (harmonic_mask_normalized D hP hD).2,
      ← mul_div_assoc,mul_one]
    exact le_rfl
  have herror : (∑ _s ∈ F, ∑ _t ∈ F,(D:ℚ)^2) ≤ (D:ℚ)^4 := by
    have hh : (F.card:ℚ) ≤ D := by exact_mod_cast (rung_face_size hP)
    simp only [Finset.sum_const,nsmul_eq_mul]
    refine le_trans (mul_le_mul_of_nonneg_right hh (by positivity)) ?_
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh
      (sq_nonneg (D:ℚ))) (Nat.cast_nonneg _)).trans_eq (by ring)
  refine (harmonic_union_hits L H m D hP hD).trans (le_trans ?_ (add_le_add hmain herror))
  unfold selbergQuadForm
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s hs => Finset.sum_le_sum fun t ht => ?_
  have hd : 0 < ∏ p ∈ s ∪ t,p := Finset.prod_pos fun p h =>
    ((Finset.mem_union.mp h).elim (collar_mask_labels (rung_face_sub hP hs) p) (collar_mask_labels (rung_face_sub hP ht) p)).pos
  rw [← Nat.cast_prod]
  exact collar_quadratic_cell L H hm hd (harmonic_mask_amplitude hs hp) (harmonic_mask_amplitude ht hp)


theorem harmonic_mask_price (L H : ℕ) {D : ℕ} (hd : 0 < D) {P : Finset ℕ}
    (hp : P ⊆ rungPrimes D) :
    (sieveCoprimeCount P L (L+H):ℚ)*rungPrice D P ≤ H+(D:ℚ)^5 := by
  have ht := harmonic_mask_clip L H (m:=1) (by norm_num) hd hp
  rw [Nat.div_one,Nat.div_one,Nat.cast_one,div_one] at ht
  have hpos := rung_price_pos hd P
  have he : rungPrice D P ≤ (D:ℚ) :=
    (rung_price_card hp).trans (by exact_mod_cast rung_face_size hp)
  refine (mul_le_mul_of_nonneg_right ht hpos.le).trans ?_
  rw [add_mul,div_mul_cancel₀ _ hpos.ne',pow_succ (D:ℚ) 4]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left he (by positivity))


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

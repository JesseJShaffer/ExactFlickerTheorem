module

public import HarmonicOddFold

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



open Goldbach.Research.PairedContinuation.CenteredDivisorPhaseAndGrowingWheelBridge
open Goldbach.Research.PairedContinuation.SelbergLambdaSquaredAndReversePlacementBridge
open Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge

def rungPrimes (D : ℕ) := (Finset.Icc 1 D).filter Nat.Prime

def rungFaces (D : ℕ) (P : Finset ℕ) :=
  P.powerset.filter (fun s => (∏ p ∈ s,p) ≤ D)

def rungPrice (D : ℕ) (P : Finset ℕ) := selbergG (rungFaces D P)

theorem rung_face_sub {P : Finset ℕ} {D : ℕ} (hp : P ⊆ rungPrimes D) :
    rungFaces D P ⊆ squarefreeSubsets D := by
  intro t ht
  obtain ⟨hs,hd⟩ := Finset.mem_filter.mp ht
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
    ((Finset.mem_powerset.mp hs).trans hp),hd⟩

theorem rung_face_size {P : Finset ℕ} {D : ℕ} (hp : P ⊆ rungPrimes D) :
    (rungFaces D P).card ≤ D :=
  (Finset.card_le_card (rung_face_sub hp)).trans (collar_mask_size D)

theorem rung_inv_nonneg (t : Finset ℕ) : (0:ℚ) ≤ 1 / phiProd t :=
  div_nonneg zero_le_one (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)

theorem rung_price_pos {D : ℕ} (hd : 0 < D) (P : Finset ℕ) : 0 < rungPrice D P := by
  have hh : ∅ ∈ rungFaces D P := by simpa [rungFaces] using (show 1 ≤ D from hd)
  exact Finset.sum_pos' (fun _ _ => rung_inv_nonneg _) ⟨∅,hh,by simp [phiProd]⟩

theorem rung_price_card {P : Finset ℕ} {D : ℕ} (hp : P ⊆ rungPrimes D) :
    rungPrice D P ≤ ((rungFaces D P).card:ℚ) := by
  calc
    _ ≤ ∑ _s ∈ rungFaces D P,(1:ℚ) := by
      refine Finset.sum_le_sum fun s hs => ?_
      have hphi : 1 ≤ phiProd s := by
        rw [phiProd,← Nat.cast_prod]
        have hh : 1 ≤ ∏ p ∈ s,(p-1) := Finset.one_le_prod (fun p h =>
          Nat.le_sub_of_add_le (collar_mask_labels (rung_face_sub hp hs) p h).two_le)
        exact_mod_cast hh
      exact one_div_le_one_div_of_le zero_lt_one hphi |>.trans_eq (one_div_one)
    _ = _ := by simp

theorem rung_price_binary {P : Finset ℕ} {D : ℕ} (hp : P ⊆ rungPrimes D) :
    rungPrice D P ≤ (2:ℚ)^P.card := by
  refine (rung_price_card hp).trans ?_
  have ht : (rungFaces D P).card ≤ P.powerset.card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  rw [Finset.card_powerset] at ht
  exact_mod_cast ht

theorem harmonic_mask_amplitude {D : ℕ} {P : Finset ℕ} {s : Finset ℕ}
    (hs : s ∈ rungFaces D P) (hg : 0 < selbergG (rungFaces D P)) :
    |selbergOptWeight (rungFaces D P) s| ≤ (D:ℚ) := by
  let F := rungFaces D P
  let f (t : Finset ℕ) : ℚ := 1 / phiProd t
  have hf (t : Finset ℕ) : 0 ≤ f t :=
    div_nonneg zero_le_one (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
  let B := ∑ t ∈ F.filter (fun t => s ⊆ t), f t
  have hb : B ≤ selbergG F := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun t _ _ => hf t)
  have hb0 : 0 ≤ B := Finset.sum_nonneg fun t _ => hf t
  let d := ∏ p ∈ s,(p:ℚ)
  have hd : d ≤ (D:ℚ) := by
    unfold d
    rw [← Nat.cast_prod]
    exact_mod_cast (Finset.mem_filter.mp hs).2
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
    one_mul,abs_of_nonneg hd0,abs_of_nonneg hb0,abs_of_pos hg,mul_comm (selbergG F)]
  exact mul_le_mul hd hb hb0 (Nat.cast_nonneg _)



end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

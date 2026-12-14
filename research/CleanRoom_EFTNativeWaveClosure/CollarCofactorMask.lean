module

public import CollarMaskCarry

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section


open Goldbach.Research.PairedContinuation.CenteredDivisorPhaseAndGrowingWheelBridge
open Goldbach.Research.PairedContinuation.SelbergLambdaSquaredAndReversePlacementBridge
open Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge

def collarClearCount (L H m D : ℕ) : ℕ :=
  sieveCoprimeCount ((Finset.Icc 1 D).filter Nat.Prime) (L/m) ((L+H)/m)

theorem collar_mask_normalized (D : ℕ) (hd : 1 ≤ D) :
    let F := squarefreeSubsets D
    selbergOptWeight F ∅ = 1 ∧ selbergQuadForm F (selbergOptWeight F) = 1 / selbergG F := by
  intro F
  have h0 : ∅ ∈ F := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),by simpa using hd⟩
  have hdown : ∀ s ∈ F, ∀ t ⊆ s,t ∈ F := by
    intro s hs t ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (ht.trans (Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1)),
      (Finset.prod_le_prod_of_subset_of_one_le ht (fun p hp _ =>
        (collar_mask_labels hs p hp).one_le)).trans (Finset.mem_filter.mp hs).2⟩
  have hh := selberg_optimal_weight_with_euler_ratio F h0 hdown
    (fun _ h p hp => (collar_mask_labels h p hp).two_le)
  exact ⟨hh.1,hh.2.1⟩

theorem collar_union_hits (L H m D : ℕ) (hd : 1 ≤ D) :
    let F := squarefreeSubsets D
    (collarClearCount L H m D : ℚ) ≤
      ∑ s ∈ F, ∑ t ∈ F, selbergOptWeight F s * selbergOptWeight F t *
        (((L+H)/m/(∏ p ∈ s ∪ t,p) - L/m/(∏ p ∈ s ∪ t,p) : ℕ):ℚ) := by
  intro F
  let P := (Finset.Icc 1 D).filter Nat.Prime
  let w := fun s => if s ∈ F then selbergOptWeight F s else 0
  have h0 : ∅ ∈ F := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),by simpa using hd⟩
  have hw : w ∅ = 1 := by simp only [w,ite_eq_left h0,(collar_mask_normalized D hd).1,F]
  have hp : ∀ p ∈ (∅ : Finset ℕ) ∪ P, p.Prime := by
    rw [Finset.empty_union]
    exact fun _ h => (Finset.mem_filter.mp h).2
  have hg := anchoredCore_selbergSq_singleSum_upper_bound ∅ P (Finset.disjoint_empty_left P)
    hp w hw (L/m) ((L+H)/m)
  rw [Finset.empty_union] at hg
  refine hg.trans_eq ?_
  have sub : F ⊆ P.powerset := Finset.filter_subset _ _
  rw [← Finset.sum_subset sub fun s _ hs => by simp [w,hs]]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [← Finset.sum_subset sub fun t _ ht => by simp [w,ht]]
  exact Finset.sum_congr rfl fun t ht => by simp [w,hs,ht,sieveCoprimeCount,Nat.card_Ioc]

/-- One cofactor cell, scaled back to the original physical interval.
The error comes from the joint lifted modulus m times the union product. -/
theorem collar_window_bound (L H a : ℕ) {m : ℕ} (hm : 0 < m) :
    let D := 2^a
    (collarClearCount L H m D : ℚ) ≤ H/(m:ℚ) / (1+(a:ℚ)/2) + (D:ℚ)^4 := by
  intro D
  let F := squarefreeSubsets D
  let w := selbergOptWeight F
  have hD : 1 ≤ D := Nat.one_le_pow a _ (by norm_num)
  have hg : 1 + (a:ℚ)/2 ≤ selbergG F :=
    (collar_harmonic_octaves a).trans (selberg_G_ge_harmonic_D D)
  have hp : 0 < selbergG F := lt_of_lt_of_le (by positivity) hg
  let K := (H:ℚ)/m
  have hmain : K * selbergQuadForm F w ≤ K / (1+(a:ℚ)/2) := by
    rw [show selbergQuadForm F w = _ from (collar_mask_normalized D hD).2,
      ← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_left (by unfold K; positivity) (by positivity) hg
  have herror : (∑ _s ∈ F, ∑ _t ∈ F,(D:ℚ)^2) ≤ (D:ℚ)^4 := by
    have hh : (F.card:ℚ) ≤ D := by exact_mod_cast collar_mask_size D
    simp only [Finset.sum_const,nsmul_eq_mul]
    refine le_trans (mul_le_mul_of_nonneg_right hh (by positivity)) ?_
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh
      (sq_nonneg (D:ℚ))) (Nat.cast_nonneg _)).trans_eq (by ring)
  refine (collar_union_hits L H m D hD).trans (le_trans ?_ (add_le_add hmain herror))
  unfold selbergQuadForm
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s hs => Finset.sum_le_sum fun t ht => ?_
  have hd : 0 < ∏ p ∈ s ∪ t,p := Finset.prod_pos fun p h =>
    ((Finset.mem_union.mp h).elim (collar_mask_labels hs p) (collar_mask_labels ht p)).pos
  rw [← Nat.cast_prod]
  exact collar_quadratic_cell L H hm hd (collar_mask_amplitude hs hp) (collar_mask_amplitude ht hp)


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

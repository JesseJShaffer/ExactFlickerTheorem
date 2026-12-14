module

public import CollarOctaveMass
public import NearSquarePhaseCarry

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section


open Goldbach.Research.PairedContinuation.CenteredDivisorPhaseAndGrowingWheelBridge
open Goldbach.Research.PairedContinuation.SelbergLambdaSquaredAndReversePlacementBridge
open Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge

theorem collar_mask_labels {D : ℕ} {s : Finset ℕ} (hs : s ∈ squarefreeSubsets D)
    (p : ℕ) (hp : p ∈ s) : p.Prime :=
  (Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1 hp)).2

theorem collar_mask_size (D : ℕ) : (squarefreeSubsets D).card ≤ D := by
  have hcard : (squarefreeSubsets D).card ≤ (Finset.Icc 1 D).card := by
    refine Finset.card_le_card_of_injOn (fun t => ∏ p ∈ t,p) ?_ ?_
    · intro s hs
      exact Finset.mem_Icc.mpr ⟨Finset.prod_pos fun p h => (collar_mask_labels hs p h).pos,
        (Finset.mem_filter.mp hs).2⟩
    · intro s hs t ht he
      ext p
      constructor
      · intro h
        apply (port_dvd_labels (collar_mask_labels hs p h) (collar_mask_labels ht)).mp
        rw [← show (∏ i ∈ s,i) = ∏ i ∈ t,i from he]
        exact Finset.dvd_prod_of_mem id h
      · intro h
        apply (port_dvd_labels (collar_mask_labels ht p h) (collar_mask_labels hs)).mp
        rw [show (∏ i ∈ s,i) = ∏ i ∈ t,i from he]
        exact Finset.dvd_prod_of_mem id h
  simpa using hcard

theorem collar_mask_amplitude {D : ℕ} {s : Finset ℕ}
    (hs : s ∈ squarefreeSubsets D) (hg : 0 < selbergG (squarefreeSubsets D)) :
    |selbergOptWeight (squarefreeSubsets D) s| ≤ (D:ℚ) := by
  let F := squarefreeSubsets D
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

theorem collar_phase_error (L H : ℕ) {d : ℕ} (hd : 0 < d) :
    |(((L+H)/d - L/d : ℕ) : ℚ) - H/(d:ℚ)| ≤ 1 := by
  have he := quotient_window_signed_phase_lt_period L H d hd
  have hle : L/d ≤ (L+H)/d := Nat.div_le_div_right (Nat.le_add_right L H)
  have hd' : (0:ℚ) < d := by exact_mod_cast hd
  have he' : -(d:ℚ) < (d:ℚ)*(((L+H)/d : ℕ):ℚ) - (d:ℚ)*((L/d:ℕ):ℚ) - H ∧
      (d:ℚ)*(((L+H)/d : ℕ):ℚ) - (d:ℚ)*((L/d:ℕ):ℚ) - H < d := by exact_mod_cast he
  rw [Nat.cast_sub hle,abs_le]
  constructor <;> field_simp <;> linarith only [he'.1,he'.2]

theorem collar_quadratic_cell (L H : ℕ) {m d R : ℕ} (hm : 0 < m) (hd : 0 < d)
    {a b : ℚ} (ha : |a| ≤ R) (hb : |b| ≤ R) :
    a*b*(((L+H)/m/d - L/m/d : ℕ):ℚ) ≤ (H/(m:ℚ)) * (a*b/d) + (R:ℚ)^2 := by
  have h1 := collar_phase_error L H (Nat.mul_pos hm hd)
  have hg : |a*b| ≤ (R:ℚ)^2 := by
    rw [abs_mul,pow_two]
    exact mul_le_mul ha hb (abs_nonneg _) (Nat.cast_nonneg _)
  rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul]
  have hh := (le_abs_self _).trans (by
    rw [abs_mul]
    exact (mul_le_mul hg h1 (abs_nonneg _) (sq_nonneg _)).trans_eq (mul_one _)
    : |a*b*((((L+H)/(m*d)-L/(m*d):ℕ):ℚ)-H/((m*d:ℕ):ℚ))| ≤ (R:ℚ)^2)
  rw [Nat.cast_mul,mul_sub] at hh
  rw [show H/(m:ℚ)*(a*b/d) = a*b*(H/((m:ℚ)*d)) by ring]
  linarith only [hh]


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

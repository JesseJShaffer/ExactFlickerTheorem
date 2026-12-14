module

public import RotationMasks

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



open Goldbach.Research.PairedContinuation.SelbergLambdaSquaredAndReversePlacementBridge
open Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge
open Goldbach.Research.PairedContinuation.LegendreDoubleLargeCofactorAndFirstStrikeBridge

theorem turn_coefficient_cap {D : ℕ} (hg : 0 < selbergG (squarefreeSubsets D))
    (a : Finset ℕ × Finset ℕ) : |turnCoeff D a| ≤ 1 := by
  have h (s : Finset ℕ) : |turnMask D s| ≤ 1 := by
    rw [turnMask]; split
    · exact cube_unit_amplitude hg
    norm_num
  rw [turnCoeff,abs_mul]
  exact (mul_le_mul (h _) (h _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem turn_double_price {N D Y L : ℕ} (hD : 1 ≤ D) (hN : D^64 ≤ N)
    (hY : N ≤ Y*D) (hy : Y ≤ N) (hl : N*N ≤ L) (hu : L+N ≤ 2*(N*N)) :
    nearSourcePhaseEnvelope L (L+N) Y N (rungPrimes D) (turnMask D) ≤
      N*(slotH N-slotH Y)/(slotH D)^2 + 60*N/(D:ℚ) := by
  let F := turnFamily D
  let G := selbergG (squarefreeSubsets D)
  let main := (N:ℚ)*(slotH N-slotH Y)
  let E := 60*N/(D:ℚ)^5
  let f := fun a => turnCoeff D a/(turnModulus a:ℚ)
  have hd : 0 < D := hD
  have hg : slotH D ≤ G := selberg_G_ge_harmonic_D D
  have hm : 0 ≤ main := mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (slotH_mono hy))
  have hk : 0 < slotH D := lt_of_lt_of_le (by simp [slotH] : 0 < slotH 1) (slotH_mono hD)
  have hg' := hk.trans_le hg
  have he : 0 ≤ E := by unfold E; positivity
  have hcell (a : Finset ℕ × Finset ℕ) (ha : a ∈ F)
      (b : Finset ℕ × Finset ℕ) (hb : b ∈ F) :
      turnCoeff D a * turnCoeff D b *
        (nearSourceLiftedCount L (L+N) Y N (turnModulus a) (turnModulus b):ℚ) ≤
      main * (f a*f b)+E := by
    obtain ⟨ha1,ha2⟩ := turn_mask_period ha
    obtain ⟨hb1,hb2⟩ := turn_mask_period hb
    have h0 := turn_cell hD hN ha1 hb1 ha2 hb2 hY hy hl hu
    have h1 : |turnCoeff D a * turnCoeff D b| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul (turn_coefficient_cap hg' _) (turn_coefficient_cap hg' _)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have h2 := le_trans (mul_le_mul h1 h0 (abs_nonneg _) zero_le_one) (one_mul E).le
    rw [← abs_mul,abs_le] at h2
    have h3 := h2.2
    rw [mul_sub] at h3
    rw [show main*(f a*f b) = turnCoeff D a * turnCoeff D b *
          (N*(slotH N-slotH Y)/((turnModulus a:ℚ)*turnModulus b)) by unfold main f; ring]
    linarith only [h3]
  have hmain : (∑ a ∈ F, ∑ b ∈ F, main*(f a*f b)) ≤ main/(slotH D)^2 := by
    have hh : (∑ a ∈ F,f a) = 1/G := turn_mask_main hD
    simp only [← Finset.mul_sum]
    rw [← Finset.sum_mul,hh]
    refine le_trans (le_of_eq (show main*(1/G*(1/G))=main/G^2 by ring)) ?_
    gcongr
  have hcost : (∑ _a ∈ F, ∑ _b ∈ F, E) ≤ 60*N/(D:ℚ) := by
    have hc : (F.card:ℚ) ≤ (D:ℚ)^2 := by
      unfold F turnFamily
      rw [Finset.card_product,Nat.cast_mul,pow_two]
      exact_mod_cast Nat.mul_le_mul (collar_mask_size D) (collar_mask_size D)
    simp only [Finset.sum_const,nsmul_eq_mul]
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_right (mul_self_le_mul_self (Nat.cast_nonneg _) hc) he).trans_eq ?_
    unfold E
    field_simp
  rw [turn_mask_exchange]
  refine (Finset.sum_le_sum (fun a ha => Finset.sum_le_sum (hcell a ha))).trans ?_
  simp only [Finset.sum_add_distrib]
  exact add_le_add hmain hcost


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

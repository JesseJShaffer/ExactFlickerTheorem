module

public import HarmonicMaskSplit

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



open Goldbach.Research.PairedContinuation.CenteredDivisorPhaseAndGrowingWheelBridge
open Goldbach.Research.PairedContinuation.SelbergLambdaSquaredAndReversePlacementBridge
open Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge

def rungSpend (D : ℕ) (P : Finset ℕ) (x : ℕ) : ℚ :=
  ∑ Y ∈ P.powerset, (if ∀ p ∈ Y, ¬p ∣ x then (1:ℚ) else 0) * rungPrice D Y

theorem rung_spend_row {P : Finset ℕ} {x J D : ℕ} (hx : 0 < x)
    (hp : P ⊆ rungPrimes D) (hd : 0 < D)
    (hr : (P ∩ x.primeFactors).card ≤ J) {M : ℚ}
    (hM : 0 ≤ M) (hm : (2:ℚ)^J*(M*M) ≤ rungPrice D P) :
    (2:ℚ)^P.card * M ≤ (2:ℚ)^J * rungSpend D P x := by
  let T := P \ x.primeFactors
  have hs : T ⊆ P := Finset.sdiff_subset
  have hh := hm.trans (rung_price_split hp x.primeFactors)
  have ht : M*M ≤ rungPrice D T := by
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℚ)<2^J)
    rw [mul_comm (M*M)]
    have he := (rung_price_binary (Finset.inter_subset_left.trans hp :
      P ∩ x.primeFactors ⊆ rungPrimes D)).trans
      (pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) hr)
    exact hh.trans (mul_le_mul_of_nonneg_left he (rung_price_pos hd T).le)
  have he : (2:ℚ)^T.card * M ≤ rungSpend D P x := by
    refine (rung_price_mean (hs.trans hp) ht).trans ?_
    unfold rungSpend
    have hsub : T.powerset ⊆ P.powerset :=
      fun _ h => Finset.mem_powerset.mpr ((Finset.mem_powerset.mp h).trans hs)
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun Y _ _ =>
      mul_nonneg (by split <;> norm_num) (rung_price_pos hd Y).le))
    refine Finset.sum_le_sum fun Y hy => ?_
    have hclear : ∀ p ∈ Y, ¬p ∣ x := by
      intro p h hv
      obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp (Finset.mem_powerset.mp hy h)
      exact h2 (Nat.mem_primeFactors.mpr ⟨(Finset.mem_filter.mp (hp h1)).2,hv,hx.ne'⟩)
    rw [ite_eq_left hclear,one_mul]
  have hcard : P.card ≤ J+T.card := by
    rw [← Finset.card_sdiff_add_card_inter P x.primeFactors,add_comm]
    exact Nat.add_le_add_right hr _
  refine le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) hcard) hM) ?_
  rw [pow_add,mul_assoc]
  exact mul_le_mul_of_nonneg_left he (by positivity)

theorem rung_spend_clip (L H : ℕ) {D : ℕ} {P : Finset ℕ} (hp : P ⊆ rungPrimes D)
    (hd : 0 < D) :
    (∑ x ∈ Finset.Ioc L (L+H), rungSpend D P x) ≤ (2:ℚ)^P.card*(H+(D:ℚ)^5) := by
  unfold rungSpend
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _Y ∈ P.powerset,((H:ℚ)+(D:ℚ)^5) := by
      refine Finset.sum_le_sum fun Y h => ?_
      rw [← Finset.sum_mul,Finset.sum_boole]
      exact harmonic_mask_price _ _ hd ((Finset.mem_powerset.mp h).trans hp)
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,Finset.card_powerset]; norm_cast

theorem rung_low_rank_clip (L H a J : ℕ) {M : ℚ} (hM : 0 ≤ M)
    (hm : (2:ℚ)^J*(M*M) ≤ 1+(a:ℚ)/2) :
    (∑ x ∈ Finset.Ioc L (L+H), if x.primeFactors.card ≤ J then M else 0) ≤
      (2:ℚ)^J*(H+((↑((2:ℕ)^a)):ℚ)^5) := by
  let D := 2^a
  let P := rungPrimes D
  have hd : 0 < D := by unfold D; positivity
  have hp : P ⊆ rungPrimes D := Finset.Subset.refl _
  have he : (∑ x ∈ Finset.Ioc L (L+H), (2:ℚ)^P.card *
      (if x.primeFactors.card ≤ J then M else 0)) ≤
      ∑ x ∈ Finset.Ioc L (L+H), (2:ℚ)^J * rungSpend D P x := by
    apply Finset.sum_le_sum
    intro x hx
    split
    · rename_i hr
      exact rung_spend_row (Nat.zero_lt_of_lt (Finset.mem_Ioc.mp hx).1) hp hd
        ((Finset.card_le_card Finset.inter_subset_right).trans hr)
        hM (hm.trans (rung_price_octaves _))
    · rw [mul_zero]
      apply mul_nonneg (by positivity)
      exact Finset.sum_nonneg fun Y _ => mul_nonneg (by split <;> norm_num) (rung_price_pos hd Y).le
  rw [← Finset.mul_sum,← Finset.mul_sum] at he
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℚ) < 2^P.card)
  exact he.trans ((mul_le_mul_of_nonneg_left (rung_spend_clip L H hp hd)
    (by positivity : (0:ℚ) ≤ 2^J)).trans_eq (mul_left_comm _ _ _))


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

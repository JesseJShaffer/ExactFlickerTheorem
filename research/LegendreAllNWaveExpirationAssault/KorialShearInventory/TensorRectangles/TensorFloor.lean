import TensorCorners
import TensorProjection
import TensorLoss
import TensorContacts
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Goldbach.Research.LegendreBilateralRead.BilateralDigits

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
variable {N b : ℕ}

def tensorFloor (N b : ℕ) : ℚ :=
  let S := gapPrimes b (gridRoot N)
  let T := gapPrimes (gridRoot N) N
  (tensorBase N b:ℚ) + nativeRectangles (headRows N b) S T /
    (rayNorm S labelWeight * rayNorm T labelWeight)

theorem positive_label_norm {S : Finset ℕ} (hne : S.Nonempty)
    (hs : ∀ i ∈ S, 0 < i) : 0 < rayNorm S labelWeight := by
  refine sum_pos (fun i hi => ?_) hne
  have := hs i hi
  unfold labelWeight
  positivity

theorem rectangle_prime_bounds (h2 : 2 ≤ b) (hb : N < (b+1)^3) {D E : ℚ}
    (hd : 0 ≤ D) (he : 0 ≤ E)
    (rows : ∀ p ∈ gapPrimes b (gridRoot N),
      ∑ q ∈ gapPrimes (gridRoot N) N, jointCount (headRows N b) p q ≤ D)
    (cols : ∀ q ∈ gapPrimes (gridRoot N) N,
      ∑ p ∈ gapPrimes b (gridRoot N), jointCount (headRows N b) p q ≤ E) :
    let P : ℚ := ((headRows N b).filter Nat.Prime).card
    tensorFloor N b ≤ P ∧ P ≤ tensorFloor N b + 2 * D * E := by
  let S := gapPrimes b (gridRoot N)
  let T := gapPrimes (gridRoot N) N
  let g := jointCount (headRows N b)
  have bit (p : ℕ) (hp : p ∈ S) (q : ℕ) (hq : q ∈ T) : g p q ^ 2 = g p q := by
    unfold g
    rw [joint_single_cell h2 hb hp hq]
    split <;> norm_num
  have hs (i : ℕ) (hi : i ∈ S) := (mem_filter.mp hi).2.pos
  have ht (i : ℕ) (hi : i ∈ T) := (mem_filter.mp hi).2.pos
  have hdj (i : ℕ) (hi : i ∈ S) (q : ℕ) (hq : q ∈ T) : i ≠ q :=
    (lt_of_le_of_lt (mem_Ioc.mp (mem_filter.mp hi).1).2 (mem_Ioc.mp (mem_filter.mp hq).1).1).ne
  let C := rayNorm S labelWeight * rayNorm T labelWeight
  let W := wedgeBoard S T labelWeight labelWeight g
  let H := ∑ q ∈ T, ∑ p ∈ S, g p q
  have hm : 0 ≤ 2*D*E := by positivity
  have hl : W/C ≤ H ∧ H ≤ W/C + 2*D*E := by
    rcases S.eq_empty_or_nonempty with h|h
    · simp [W,C,H,h,rayNorm,hm]
    rcases T.eq_empty_or_nonempty with h'|h'
    · simp [W,C,H,h',rayNorm,hm]
    have hc : 0 < C := mul_pos (positive_label_norm h hs) (positive_label_norm h' ht)
    obtain ⟨l,u⟩ : 0 ≤ C*H-W ∧ C*H-W ≤ C*(2*D*E) :=
      wedge_loss_caps S T labelWeight labelWeight g bit rows cols hd he
    refine ⟨(div_le_iff₀ hc).mpr (by linarith only [l]),?_⟩
    rw [←sub_le_iff_le_add,le_div_iff₀ hc]
    linarith only [u]
  dsimp only [tensorFloor]
  rw [tensor_prime_account h2 hb,native_rectangle_identity _ S T hs ht hdj,add_assoc]
  exact ⟨add_le_add_right hl.1 _,add_le_add_right hl.2 _⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

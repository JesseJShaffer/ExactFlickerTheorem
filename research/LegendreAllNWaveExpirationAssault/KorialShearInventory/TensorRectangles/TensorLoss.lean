import TensorProjection
import TensorCorners

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset

def labelLoad (S T : Finset ℕ) (a : ℕ → ℚ) (g : ℕ → ℕ → ℚ) :=
  ∑ q ∈ T, (∑ i ∈ S, a i*g i q)^2

theorem wedge_loss (S T : Finset ℕ) (a b : ℕ → ℚ) (g : ℕ → ℕ → ℚ)
    (bit : ∀ i ∈ S, ∀ q ∈ T, (g i q)^2 = g i q) :
    rayNorm S a * rayNorm T b * (∑ q ∈ T, ∑ i ∈ S, g i q) - wedgeBoard S T a b g =
      rayNorm T b * labelLoad S T a g +
      rayMinor S a (fun i => ∑ q ∈ T, b q*g i q) := by
  have e (q : ℕ) (hq : q ∈ T) : rayNorm S (fun i => g i q) = ∑ i ∈ S, g i q :=
    sum_congr rfl fun i hi => bit i hi q hq
  rw [wedge_swap]
  simp only [ray_minor_identity S a (fun i => g i _),sum_sub_distrib,←mul_sum]
  rw [sum_congr rfl e]
  unfold labelLoad
  ring

theorem label_load_bound (S T : Finset ℕ) (a : ℕ → ℚ) (g : ℕ → ℕ → ℚ) {D E : ℚ}
    (bit : ∀ i ∈ S, ∀ q ∈ T, (g i q)^2 = g i q)
    (rows : ∀ i ∈ S, ∑ q ∈ T, g i q ≤ D)
    (cols : ∀ q ∈ T, ∑ i ∈ S, g i q ≤ E) (he : 0 ≤ E) :
    labelLoad S T a g ≤ rayNorm S a * D * E := by
  calc
    _ ≤ ∑ q ∈ T, (∑ i ∈ S, (a i)^2*g i q)*E := by
      refine sum_le_sum fun q hq => ?_
      have h := sum_mul_sq_le_sq_mul_sq S (fun i => a i*g i q) (fun i => g i q)
      have e (i : ℕ) (hi : i ∈ S) := bit i hi q hq
      have f (i : ℕ) (hi : i ∈ S) : a i*g i q*g i q = a i*g i q := by
        rw [mul_assoc,←sq,e i hi]
      have k (i : ℕ) (hi : i ∈ S) : (a i*g i q)^2 = (a i)^2*g i q := by
        rw [mul_pow,e i hi]
      rw [sum_congr rfl f,sum_congr rfl e] at h
      apply h.trans
      rw [←sum_congr rfl k]
      exact mul_le_mul_of_nonneg_left (cols q hq) (sum_nonneg fun _ _ => sq_nonneg _)
    _ ≤ _ := by
      rw [←sum_mul,sum_comm,rayNorm,sum_mul S _ D]
      exact mul_le_mul_of_nonneg_right (sum_le_sum fun i hi => by
        rw [←mul_sum]; exact mul_le_mul_of_nonneg_left (rows i hi) (sq_nonneg _)) he

theorem wedge_loss_caps (S T : Finset ℕ) (a b : ℕ → ℚ) (g : ℕ → ℕ → ℚ) {D E : ℚ}
    (bit : ∀ i ∈ S, ∀ q ∈ T, (g i q)^2 = g i q)
    (rows : ∀ i ∈ S, ∑ q ∈ T, g i q ≤ D)
    (cols : ∀ q ∈ T, ∑ i ∈ S, g i q ≤ E) (hd : 0 ≤ D) (he : 0 ≤ E) :
    let loss := rayNorm S a * rayNorm T b * (∑ q ∈ T, ∑ i ∈ S, g i q) - wedgeBoard S T a b g
    0 ≤ loss ∧ loss ≤ rayNorm S a * rayNorm T b * (2 * D * E) := by
  dsimp only
  rw [wedge_loss S T a b g bit]
  have ha : 0 ≤ rayNorm S a := sum_nonneg fun _ _ => sq_nonneg _
  have hb : 0 ≤ rayNorm T b := sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨add_nonneg (mul_nonneg hb (sum_nonneg fun _ _ => sq_nonneg _))
    (ray_minor_nonneg ..),?_⟩
  have l := label_load_bound S T a g bit rows cols he
  have r := label_load_bound T S b (fun q i => g i q)
    (fun q hq i hi => bit i hi q hq) cols rows hd
  rw [ray_minor_identity]
  change _ + (rayNorm S a * labelLoad T S b (fun q i => g i q) - _) ≤ _
  exact (add_le_add (mul_le_mul_of_nonneg_left l hb)
    ((sub_le_self _ (sq_nonneg _)).trans (mul_le_mul_of_nonneg_left r ha))).trans (by
      exact le_of_eq (by ring))

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

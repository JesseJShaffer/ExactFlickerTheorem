import TensorProjection
import TensorFloor
import TensorRanks
import TensorScale
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.LegendreReciprocalTurnover.TurnHeadOnly
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
variable {N : ℕ}

/-- The loss is controlled at the scale of two distinct reciprocal cutoffs. -/
theorem tensor_window (hl : 99 ≤ Nat.log 2 N) :
    let k : ℚ := tensorDepth N
    let b := icbrtNat N
    let P : ℚ := ((headRows N b).filter Nat.Prime).card
    tensorFloor N b ≤ P ∧ (P - tensorFloor N b)*(2*k+2)*(k+2) ≤ 300*N := by
  let k := tensorDepth N
  let b := icbrtNat N
  let z := gridRoot N
  let A := headRows N b
  let D := 10*(N:ℚ) / ((2*(k:ℚ)+2)*(b+1))
  let E := 15*(N:ℚ) / (((k:ℚ)+2)*(z+1))
  obtain ⟨hk,h2,hb1,hb2,h1,h2'⟩ := tensor_scales hl
  have hb : N < (b+1)^3 := (icbrtNat_spec N).2
  have hr (p : ℕ) (hp : p ∈ gapPrimes b z) :
      ∑ q ∈ gapPrimes z N, jointCount A p q ≤ D := by
    obtain ⟨hs,pp⟩ := mem_filter.mp hp
    have hc := tensor_column (le_trans hk (Nat.le_mul_of_pos_left _ (by norm_num : 0 < 2)))
      hb1 pp.pos (mem_Ioc.mp hs).1 h1
    apply le_trans (contact_rank_cap (A:=A) (r:=2) fun _ hx =>
      upper_tensor_rank (mem_filter.mp hx).1)
    apply (le_div_iff₀ (by positivity : (0:ℚ) < (2*(k:ℚ)+2)*(b+1))).mpr
    have e := Nat.mul_le_mul_left 2 hc
    change (2:ℕ)*((2*k+2)*(b+1)*_) ≤ _ at e
    exact_mod_cast (show 2*(_ : ℕ)*((2*k+2)*(b+1)) ≤ 10*N by
      rw [mul_assoc,mul_comm _ ((2*k+2)*(b+1))]
      exact e.trans (by ring_nf; exact le_rfl))
  have hc (q : ℕ) (hq : q ∈ gapPrimes z N) :
      ∑ p ∈ gapPrimes b z, jointCount A p q ≤ E := by
    obtain ⟨hs,qp⟩ := mem_filter.mp hq
    have h := tensor_column hk hb2 qp.pos (mem_Ioc.mp hs).1 h2'
    rw [sum_congr rfl (fun p _ => joint_flip A p q)]
    apply le_trans (contact_rank_cap (A:=A) (r:=3) fun _ hx =>
      lower_tensor_rank hb hq hx)
    apply (le_div_iff₀ (by positivity : (0:ℚ) < ((k:ℚ)+2)*(z+1))).mpr
    have e := Nat.mul_le_mul_left 3 h
    change (3:ℕ)*((k+2)*(z+1)*_) ≤ _ at e
    exact_mod_cast (show 3*(_ : ℕ)*((k+2)*(z+1)) ≤ 15*N by
      rw [mul_assoc,mul_comm _ ((k+2)*(z+1))]
      exact e.trans (by ring_nf; exact le_rfl))
  obtain ⟨l,u⟩ := rectangle_prime_bounds h2 hb (by unfold D; positivity : 0 ≤ D)
    (by unfold E; positivity : 0 ≤ E) hr hc
  refine ⟨l,?_⟩
  have he : (N:ℚ) ≤ (b+1:ℚ)*(z+1:ℚ) := by exact_mod_cast (paired_cube_cut hb).le
  apply le_trans (b:=2*D*E*(2*(k:ℚ)+2)*(k+2))
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact sub_le_iff_le_add'.mpr u
  unfold D E
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg N)]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

import WaveTensor
import Goldbach.Research.LegendreTail98LargeLcmAndBlockPure.LcmCollisionGroupingAndLambda2Weights
import Goldbach.Research.LegendreQuadMajorantAndSqfreeDepth.PureRatSelbergCap2SetBridge
import Goldbach.Research.GoldbachO1GreedyDualOffDiag.PureRatSelbergQuadFormMajorant
import RiemannHypothesis.Research.DirectRHMabsFiberSawtooth.FlickerSawtoothCycleIdentity

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open LegendreTail98LargeLcmAndBlockPure LegendreQuadMajorantAndSqfreeDepth GoldbachO1GreedyDualOffDiag
variable {D E : Finset ℕ} {L U P T d e R B p x m : ℕ}
open DirectRHMabsFiberSawtooth

def axisArm (D : Finset ℕ) (x : ℕ) : ℚ :=
   ∑ m ∈ cap2LcmImage D, lambda2Weight D m * divPulseQ m x

theorem arm_square (D : Finset ℕ) (x : ℕ) :
    axisArm D x = (scanWeight D (best D idQ) x)^2 := by
  have he := lambda2_group D (fun m => ((({x} : Finset ℕ).filter (m ∣ ·)).card:ℚ))
  refine Eq.trans ?_ (he.trans (lcm_expansion D (best D idQ) {x} id).symm |>.trans (sum_singleton _ _))
  refine sum_congr rfl fun m _ => ?_
  by_cases hm : m ∣ x
  · have H : ({x} : Finset ℕ).filter (m ∣ ·) = {x} := filter_true_of_mem (by simpa using hm)
    rw [H]; simp [divPulseQ,hm]
  · simp [divPulseQ,hm]

theorem arm_clear (h : QuadSupport D idQ) (hx : ∀ d ∈ D, d ∣ x → d = 1) :
    axisArm D x = 1 := by
  have hh : D.filter (· ∣ x) = {1} := by
    ext d
    simp only [mem_filter,mem_singleton]
    exact ⟨fun a => hx d a.1 a.2,by rintro rfl; exact ⟨h.unit,one_dvd _⟩⟩
  rw [arm_square,scanWeight,hh,sum_singleton,best_unit h,one_pow]

theorem arm_support (h : QuadSupport D idQ) (hr : D ⊆ Icc 1 R)
    (hm : m ∈ cap2LcmImage D) : 0 < m ∧ m ≤ R^2 ∧ Squarefree m := by
  obtain ⟨⟨a,b⟩,hab,hv⟩ := mem_image.mp hm
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  obtain ⟨ha0,ha1⟩ := mem_Icc.mp (hr ha)
  obtain ⟨hb0,hb1⟩ := mem_Icc.mp (hr hb)
  rw [← hv]
  refine ⟨Nat.lcm_pos ha0 hb0,?_,?_⟩
  · exact (Nat.le_of_dvd (Nat.mul_pos ha0 hb0)
      (Nat.lcm_dvd (dvd_mul_right a b) (dvd_mul_left b a))).trans
      (by rw [sq]; exact Nat.mul_le_mul ha1 hb1)
  · have h0 := Nat.lcm_pos ha0 hb0
    apply (Nat.squarefree_prod_primeFactors (a.lcm b)).squarefree_of_dvd
    apply Nat.lcm_dvd
    · exact dvd_trans (dvd_of_eq (Nat.prod_primeFactors_of_squarefree (h.free a ha)).symm)
        (prod_dvd_prod_of_subset a.primeFactors _ (fun k : ℕ => k)
          (Nat.primeFactors_mono (Nat.dvd_lcm_left a b) h0.ne'))
    · exact dvd_trans (dvd_of_eq (Nat.prod_primeFactors_of_squarefree (h.free b hb)).symm)
        (prod_dvd_prod_of_subset b.primeFactors _ (fun k : ℕ => k)
          (Nat.primeFactors_mono (Nat.dvd_lcm_right a b) h0.ne'))

/-- A whole coordinate read in the localized depth-zero basis. -/
theorem arm_strands (h : QuadSupport D idQ) (hr : D ⊆ Icc 1 R) (hx : 0 < x) :
    axisArm D x = 1/totalG D idQ +
      ∑ m ∈ cap2LcmImage D, lambda2Weight D m / m * (waveInteraction m x:ℚ) := by
  rw [axisArm,← lambda2_main_conservation h,← sum_add_distrib]
  refine sum_congr rfl fun m hm => ?_
  obtain ⟨hp,_,hf⟩ := arm_support h hr hm
  have h0 : (m:ℚ) ≠ 0 := (Nat.cast_pos.mpr hp).ne'
  have ht : (waveInteraction m x:ℚ)+1 = if m ∣ x then (m:ℚ) else 0 := by
    exact_mod_cast wave_interaction_exact hx (Nat.prod_primeFactors_of_squarefree hf)
  rw [← mul_one_add,add_comm (1:ℚ) _,ht,divPulseQ]
  split <;> simp [div_mul_cancel₀ _ h0]

theorem arm_width (hs : QuadSupport D idQ) (hr : D ⊆ Icc 1 R) :
    ∑ m ∈ cap2LcmImage D, |lambda2Weight D m| ≤ (R:ℚ)^2 := by
  have ht : D.card ≤ R := by simpa using card_le_card hr
  calc
    _ ≤ ∑ m ∈ cap2LcmImage D, ∑ _p ∈ (D ×ˢ D).filter (fun p => p.1.lcm p.2 = m), (1:ℚ) := by
      refine sum_le_sum fun m _ => ?_
      unfold lambda2Weight
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a ha => ?_)
      obtain ⟨hd,he⟩ := mem_product.mp (mem_filter.mp ha).1
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (best_abs_le_one hs hd)).trans (best_abs_le_one hs he)
    _ = (D.card:ℚ)^2 := by
      rw [lcm_fiber_sum D (fun _ => 1)]
      simp [sq]
    _ ≤ _ := pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr ht) 2

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

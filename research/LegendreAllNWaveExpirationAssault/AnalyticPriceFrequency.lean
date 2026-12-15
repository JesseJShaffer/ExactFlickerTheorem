import AnalyticPricedWave
import AnalyticClippedAxis
import AnalyticRulerPhase
import AnalyticAxisPhase
import CrossingPriceBand
import OwnerPrice
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

open scoped ComplexConjugate

noncomputable def clipTone (N M D : ℕ) (b x : ℝ) : ℂ :=
  ∑ p ∈ Ioc N M, (crossingPrice D p:ℂ) * wavePhase (-(b*(x/(30*p))))

noncomputable def toneCap (N U V : ℕ) : ℝ :=
  ownerPrice U*(8*V*((Nat.log 2 N:ℝ)+2)*N)

theorem tone_cap_nonneg (N U V : ℕ) : 0 ≤ toneCap N U V := by
  unfold toneCap
  positivity

theorem price_frequency {N U D R V M : ℕ} {b x : ℝ}
    (h : axisRoom N U D R V) (hm : M ≤ U)
    (hx : (N:ℝ)^2 ≤ x) (hx' : x ≤ 30*N^2)
    (hb : 1 ≤ b) (hb' : b ≤ (R:ℝ)^4) :
    (R:ℝ)*‖clipTone N M D b x‖ ≤ toneCap N U V := by
  let Z := b*x/30
  have hz : (N:ℝ)^2 ≤ 30*Z := by
    unfold Z
    linarith only [hx,le_mul_of_one_le_left ((sq_nonneg _).trans hx) hb]
  have hz' : Z ≤ (R:ℝ)^4*N^2 := by
    unfold Z
    linarith only [mul_le_mul hb' hx' ((sq_nonneg _).trans hx) (by positivity)]
  have hf := priced_axis_phase h (le_refl N) hm hz hz'
  have he : (Ioc N U).filter (fun p => p ∈ Ioc N M) = Ioc N M :=
    filter_mem_eq_inter .. |>.trans (inter_eq_right.mpr (Ioc_subset_Ioc le_rfl hm))
  simp only [priceRead,mul_ite,mul_zero] at hf
  rw [←sum_filter,he] at hf
  have hph (p : ℕ) : -Z/(p:ℝ) = -(b*(x/(30*p))) := by unfold Z; ring
  simp_rw [hph] at hf
  exact hf

theorem tone_flip (N M D : ℕ) (b x : ℝ) :
    clipTone N M D (-b) x = conj (clipTone N M D b x) := by
  simp [clipTone,map_sum,wave_conj]

theorem price_frequency_diff {N U D R V M : ℕ} {b x y : ℝ}
    (h : axisRoom N U D R V) (hm : M ≤ U)
    (hx : (N:ℝ)^2 ≤ x) (hx' : x ≤ 30*N^2)
    (hy : (N:ℝ)^2 ≤ y) (hy' : y ≤ 30*N^2)
    (hb : b = 0 ∨ 1 ≤ |b|) (hb' : |b| ≤ (R:ℝ)^4) :
    (R:ℝ)*‖clipTone N M D b x - clipTone N M D b y‖ ≤ 2*toneCap N U V := by
  rcases hb with he|hb
  · simp only [he,clipTone,zero_mul,neg_zero,sub_self,norm_zero,mul_zero]
    exact mul_nonneg (by norm_num) (tone_cap_nonneg ..)
  have bound (t : ℝ) (ht : (N:ℝ)^2 ≤ t) (hu : t ≤ 30*N^2) :
      (R:ℝ)*‖clipTone N M D b t‖ ≤ toneCap N U V := by
    have hf := price_frequency h hm ht hu hb hb'
    rcases le_total 0 b with h1|h1
    · rwa [abs_of_nonneg h1] at hf
    rwa [abs_of_nonpos h1,tone_flip,Complex.norm_conj] at hf
  exact (mul_le_mul_of_nonneg_left (norm_sub_le ..) (Nat.cast_nonneg R)).trans
    (by rw [mul_add,two_mul]; exact add_le_add (bound x hx hx') (bound y hy hy'))

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

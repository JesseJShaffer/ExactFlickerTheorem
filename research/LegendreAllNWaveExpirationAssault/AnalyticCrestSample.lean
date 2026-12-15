import AnalyticPriceFrequency
import AnalyticClippedAxis
import AnalyticRulerPhase
import AnalyticGridMass
import CrossingPriceBand
import Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

open Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge

noncomputable def crestSample (m : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ range m, (crest30 (30*j/m):ℝ) * gridWeight m j t

theorem crest_factor_one (b : ℕ) : ‖(crest30 b:ℂ)‖ ≤ 1 := by
  rcases crest_values b with hv|hv <;> simp [hv]

theorem sample_diff_price (m N M D : ℕ) (x y : ℝ) :
    ((∑ p ∈ Ioc N M, (crossingPrice D p:ℝ) *
      (crestSample m (x/(30*p)) - crestSample m (y/(30*p))):ℝ):ℂ) =
    ∑ j ∈ range m, ∑ h ∈ range m, ∑ k ∈ range m,
      (crest30 (30*j/m):ℂ) * wavePhase (j*(((h:ℝ)-k)/m)) *
        (clipTone N M D (h-k:ℝ) x - clipTone N M D (h-k:ℝ) y) := by
  simp only [clipTone,←sum_sub_distrib,mul_sum]
  simp_rw [sum_comm (s:=range m) (t:=Ioc N M)]
  rw [Complex.ofReal_sum]
  refine sum_congr rfl fun p _ => ?_
  simp only [crestSample,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_sum,
    Complex.ofReal_intCast,grid_weight_expansion,mul_sum,←sum_sub_distrib]
  refine sum_congr rfl fun j _ => sum_congr rfl fun h _ => sum_congr rfl fun k _ => ?_
  ring

theorem span_of_grid_marks {m R h k : ℕ} (hm : m ≤ R^4)
    (hh : h ∈ range m) (hk : k ∈ range m) :
    ((h:ℝ)-k = 0 ∨ 1 ≤ |(h:ℝ)-k|) ∧ |(h:ℝ)-k| ≤ (R:ℝ)^4 := by
  have he : (h:ℝ) ≤ (R:ℝ)^4 := by exact_mod_cast (mem_range.mp hh).le.trans hm
  have hf : (k:ℝ) ≤ (R:ℝ)^4 := by exact_mod_cast (mem_range.mp hk).le.trans hm
  constructor
  · rcases lt_trichotomy h k with hs|hs|hs
    · right
      have hs' : (h:ℝ)+1 ≤ k := by exact_mod_cast hs
      exact le_trans (by linarith : (1:ℝ) ≤ -((h:ℝ)-k)) (neg_le_abs _)
    · exact Or.inl (by rw [hs,sub_self])
    right
    have hs' : (k:ℝ)+1 ≤ h := by exact_mod_cast hs
    exact le_trans (by linarith : (1:ℝ) ≤ h-k) (le_abs_self _)
  rw [abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) h,Nat.cast_nonneg (α:=ℝ) k]

theorem three_grid_norm (m : ℕ) (f : ℕ → ℕ → ℕ → ℂ) {R C : ℝ} (hr : 0 ≤ R)
    (hf : ∀ j ∈ range m, ∀ h ∈ range m, ∀ k ∈ range m, R*‖f j h k‖ ≤ C) :
    R*‖∑ j ∈ range m, ∑ h ∈ range m, ∑ k ∈ range m, f j h k‖ ≤ (m:ℝ)^3*C := by
  have bound (g : ℕ → ℂ) {c : ℝ} (hg : ∀ j ∈ range m, R*‖g j‖ ≤ c) :
      R*‖∑ j ∈ range m,g j‖ ≤ m*c := by
    apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hr).trans
    rw [mul_sum]
    simpa only [sum_const,card_range,nsmul_eq_mul] using sum_le_sum hg
  rw [pow_succ',sq,mul_assoc,mul_assoc]
  exact bound _ fun j hj => bound _ fun a ha => bound _ (hf j hj a ha)

theorem crest_sample_saving {N U D R V M m : ℕ} {x y : ℝ}
    (h : axisRoom N U D R V) (hm : M ≤ U) (hg : m ≤ R^4)
    (hx : (N:ℝ)^2 ≤ x) (hx' : x ≤ 30*N^2)
    (hy : (N:ℝ)^2 ≤ y) (hy' : y ≤ 30*N^2) :
    (R:ℝ)*|∑ p ∈ Ioc N M, (crossingPrice D p:ℝ) *
      (crestSample m (x/(30*p)) - crestSample m (y/(30*p)))| ≤
        (m:ℝ)^3*(2*toneCap N U V) := by
  rw [←Real.norm_eq_abs,←Complex.norm_real,sample_diff_price]
  refine three_grid_norm m _ (Nat.cast_nonneg _) fun j _ a ha b hb => ?_
  obtain ⟨hs,hs'⟩ := span_of_grid_marks hg ha hb
  rw [norm_mul,norm_mul,phase_one,mul_one]
  apply le_trans _ (price_frequency_diff h hm hx hx' hy hy' hs hs')
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (norm_nonneg _) (crest_factor_one _)) (Nat.cast_nonneg _)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

import AnalyticGridComb
import AnalyticAxisPhase
import AnalyticAxisGram
import AnalyticRulerPhase
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

noncomputable def gridWeight (m j : ℕ) (t : ℝ) : ℝ :=
  ‖gridComb m ((j:ℝ)/m - t)‖^2

theorem grid_weight_expansion (m j : ℕ) (t : ℝ) :
    (gridWeight m j t:ℂ) = ∑ h ∈ range m, ∑ k ∈ range m,
      wavePhase (j*(((h:ℝ)-k)/m)) * wavePhase (-(((h:ℝ)-k)*t)) := by
  rw [gridWeight,gridComb,gram_expand]
  refine sum_congr rfl fun h _ => sum_congr rfl fun k _ => ?_
  rw [wave_conj,←phase_add,←phase_add]
  congr 1
  ring

theorem grid_weight_sum (m : ℕ) (t : ℝ) :
    ∑ j ∈ range m, gridWeight m j t = (m:ℝ)^2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [grid_weight_expansion]
  rw [sum_comm]
  trans ∑ _h ∈ range m, (m:ℂ)
  · refine sum_congr rfl fun h hh => ?_
    rw [sum_comm]
    trans ∑ k ∈ range m, if h = k then (m:ℂ) else 0
    · refine sum_congr rfl fun k hk => ?_
      rw [←sum_mul,←gridComb,grid_orthogonal (mem_range.mp hh) (mem_range.mp hk)]
      split_ifs with he
      · simp [he,phase_zero]
      rw [zero_mul]
    rw [sum_ite_eq,ite_eq_left hh]
  simp [pow_two]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

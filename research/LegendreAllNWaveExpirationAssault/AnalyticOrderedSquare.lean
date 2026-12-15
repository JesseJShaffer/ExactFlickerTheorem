import AnalyticAxisGram
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

open scoped ComplexConjugate

theorem ordered_square (S : Finset ℕ) (g : ℕ → ℂ) (q : ℕ → ℕ) (r : ℕ) :
    let T := S.filter (fun a => q a ≤ r)
    ((‖∑ a ∈ T, g a‖^2:ℝ):ℂ) =
      (∑ a ∈ T, g a * conj (∑ t ∈ S.filter (fun t => q t ≤ q a), g t)) +
      ∑ a ∈ T, (∑ t ∈ S.filter (fun t => q t < q a), g t) * conj (g a) := by
  intro T
  have he (a : ℕ) (ha : a ∈ T) :
      T.filter (fun t => q t ≤ q a) = S.filter (fun t => q t ≤ q a) := by
    ext t
    simp only [T,mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans (mem_filter.mp ha).2⟩,h.2⟩⟩
  have hl (a : ℕ) (ha : a ∈ T) :
      T.filter (fun t => q t < q a) = S.filter (fun t => q t < q a) := by
    ext t
    simp only [T,mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.le.trans (mem_filter.mp ha).2⟩,h.2⟩⟩
  rw [gram_expand]
  trans (∑ a ∈ T, ∑ t ∈ T.filter (fun t => q t ≤ q a), g a*conj (g t)) +
    ∑ a ∈ T, ∑ t ∈ T.filter (fun t => q a < q t), g a*conj (g t)
  · rw [←sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    simpa only [not_le] using
      (sum_filter_add_sum_filter_not T (fun t => q t ≤ q a) (fun t => g a*conj (g t))).symm
  congr 1
  · exact sum_congr rfl fun a ha => by rw [he a ha,map_sum,mul_sum]
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun a ha => ?_
  rw [←sum_filter,hl a ha,sum_mul,sum_filter]
  simp only [ite_mul,zero_mul]

def weakCut (q : ℕ → ℕ) (S : Finset ℕ) (k : ℕ) := S.filter (fun i => q i ≤ k)
def beforeCut (q : ℕ → ℕ) (S : Finset ℕ) (k : ℕ) := S.filter (fun i => q i < k)

theorem ordered_square_upper (S : Finset ℕ) (g : ℕ → ℂ) (q : ℕ → ℕ) (r : ℕ) :
    ‖∑ a ∈ weakCut q S r, g a‖^2 ≤
      (∑ a ∈ S, ‖g a‖ * ‖∑ t ∈ weakCut q S (q a), g t‖) +
      ∑ a ∈ S, ‖g a‖ * ‖∑ t ∈ beforeCut q S (q a), g t‖ := by
  rw [←abs_of_nonneg (sq_nonneg ‖∑ a ∈ weakCut q S r, g a‖),←Real.norm_eq_abs,←Complex.norm_real]
  unfold weakCut beforeCut
  rw [ordered_square]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · apply (norm_sum_le _ _).trans
    simp only [norm_mul,Complex.norm_conj]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
  apply (norm_sum_le _ _).trans
  simp only [norm_mul,Complex.norm_conj,mul_comm _ ‖g _‖]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

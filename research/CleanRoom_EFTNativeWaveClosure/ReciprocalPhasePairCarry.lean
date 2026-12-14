module

public import ReciprocalShortAxisTail

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

/-- The sum over the first stationary variable is largest at the upper
dyadic length after a phase-pair estimate. -/
theorem reciprocal_phase_pair_length_reserve {k l a phi tau eps : ℚ}
    (hl : 0 ≤ l + 1 / 2) (htau : tau ≤ 1 - phi + eps) :
    (1 / 2 + k) * phi + (1 / 2 + l) * tau - a ≤
      1 / 2 + l - a - (l - k) * phi + (1 / 2 + l) * eps := by
  have h := mul_le_mul_of_nonneg_left htau (show 0 ≤ 1 / 2 + l by linarith only [hl])
  linarith only [h]

/-- A fixed reserve on the attached factor yields a strict reserve on
the first stationary phase, including its dyadic length bound. -/
theorem reciprocal_phase_pair_direct_reserve {k l a b h : ℚ}
    (hkl : k < l) (hh : 0 < h)
    (hb : b ≤ (2 - a - (1 / 2 + l - a) / (l - k)) / 2 - h) :
    1 / 2 + l - a - (l - k) * (2 - a - 2 * b) ≤ -(2 * (l - k) * h) ∧
      -(2 * (l - k) * h) < 0 := by
  have hgap : 0 < l - k := sub_pos.mpr hkl
  have hφ : (1 / 2 + l - a) / (l - k) + 2 * h ≤ 2 - a - 2 * b := by
    linarith only [hb]
  have hscaled := mul_le_mul_of_nonneg_left hφ hgap.le
  have heq : (l - k) * ((1 / 2 + l - a) / (l - k)) = 1 / 2 + l - a := by
    field_simp
  rw [mul_add, heq] at hscaled
  constructor
  · linarith only [hscaled]
  · exact neg_lt_zero.mpr (mul_pos (mul_pos (by norm_num) hgap) hh)

/-- The same reserve stays valid on a complete exponent panel when
the phase-pair line is evaluated at its lower endpoint. -/
theorem reciprocal_phase_pair_panel_floor {k l a₀ a : ℚ}
    (hkl : k < l) (hdiff : l - k ≤ 1) (ha : a₀ ≤ a) :
    (2 - a₀ - (1 / 2 + l - a₀) / (l - k)) / 2 ≤
      (2 - a - (1 / 2 + l - a) / (l - k)) / 2 := by
  have hg : 0 < l - k := sub_pos.mpr hkl
  have h := mul_le_mul_of_nonneg_left hdiff (sub_nonneg.mpr ha)
  have hdiv : a - a₀ ≤ (a - a₀) / (l - k) := by
    apply (le_div_iff₀ hg).2
    linarith only [h]
  simp only [sub_div] at hdiv ⊢
  linarith only [hdiv]

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

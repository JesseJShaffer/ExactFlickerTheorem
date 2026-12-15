import AnalyticRulerPhase
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

noncomputable def gridComb (m : ℕ) (t : ℝ) : ℂ :=
  ∑ i ∈ range m, wavePhase (i*t)

theorem grid_comb_telescopes (m : ℕ) (t : ℝ) :
    gridComb m t * (wavePhase t - 1) = wavePhase (m*t) - 1 := by
  have hr (i : ℕ) : wavePhase (i*t) = wavePhase t ^ i := by
    induction i with
    | zero => simp [phase_zero]
    | succ i ih => rw [Nat.cast_succ,add_mul,one_mul,phase_add,ih,pow_succ]
  simp only [gridComb,hr,geom_sum_mul]

theorem grid_comb_far {B : ℝ} (hb : 0 ≤ B) (m : ℕ) (t : ℝ)
    (hf : 1 ≤ B*|t-round t|) : ‖gridComb m t‖^2 ≤ B^2 := by
  have h := norm_sub_le (wavePhase (m*t)) 1
  rw [phase_one,norm_one,←grid_comb_telescopes,norm_mul] at h
  have h1 := mul_le_mul_of_nonneg_left (phase_floor t) (norm_nonneg (gridComb m t))
  have hs : ‖gridComb m t‖ ≤ B := by
    nlinarith only [mul_le_mul_of_nonneg_left (h1.trans h) hb,
      mul_le_mul_of_nonneg_left hf (norm_nonneg (gridComb m t)),hb]
  exact pow_le_pow_left₀ (norm_nonneg _) hs 2

theorem grid_orthogonal {m h k : ℕ} (hh : h < m) (hk : k < m) :
    gridComb m (((h:ℝ)-k)/m) = if h = k then (m:ℂ) else 0 := by
  split_ifs with he
  · simp [he,gridComb,phase_zero]
  let t : ℝ := ((h:ℝ)-k)/m
  have hm : (0:ℝ) < m := by exact_mod_cast Nat.zero_lt_of_lt hh
  have hl : -1 < t := by
    unfold t
    rw [lt_div_iff₀ hm]
    linarith [show (k:ℝ)<m by exact_mod_cast hk, Nat.cast_nonneg (α:=ℝ) h]
  have hu : t < 1 := by
    unfold t
    rw [div_lt_iff₀ hm]
    linarith [show (h:ℝ)<m by exact_mod_cast hh, Nat.cast_nonneg (α:=ℝ) k]
  have hn : wavePhase t - 1 ≠ 0 := by
    intro hz
    have hp := phase_floor t
    rw [hz,norm_zero] at hp
    have hx : t = round t := sub_eq_zero.mp (abs_eq_zero.mp
      (le_antisymm (by linarith) (abs_nonneg _)))
    have ha : (-1:ℤ) < round t := by exact_mod_cast (hx ▸ hl : -1 < (round t:ℝ))
    have hb : round t < (1:ℤ) := by exact_mod_cast (hx ▸ hu : (round t:ℝ)<1)
    have hz' : round t = 0 := by
      apply le_antisymm (Int.lt_add_one_iff.mp hb)
      exact Int.le_of_sub_one_lt ha
    rw [hz',Int.cast_zero] at hx
    have hh' : (h:ℝ) = k := sub_eq_zero.mp ((div_eq_zero_iff.mp hx).resolve_right hm.ne')
    exact he (by exact_mod_cast hh')
  have ht : (m:ℝ)*t = ((h:ℤ)-k:ℤ) := by
    unfold t
    push_cast
    field_simp
  have heq := grid_comb_telescopes m t
  rw [ht,phase_integer,sub_self] at heq
  exact (mul_eq_zero.mp heq).resolve_right hn

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

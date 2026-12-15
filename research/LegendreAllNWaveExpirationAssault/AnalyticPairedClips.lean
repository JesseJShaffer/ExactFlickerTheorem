import AnalyticAxisPhase
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

open scoped ComplexConjugate

noncomputable def clippedPhasor (Z : ℝ) (c : ℕ → ℂ) (lo hi a b : ℕ) :=
  if a*b ∈ Ioc lo hi then c a * axisPhase Z a b else 0

theorem paired_clip {a t b lo hi : ℕ} (ha : 0 < a) (ht : a < t) :
    a*b ∈ Ioc lo hi ∧ t*b ∈ Ioc lo hi ↔ b ∈ Ioc (lo/a) (hi/t) := by
  simp only [mem_Ioc,Nat.div_lt_iff_lt_mul ha,Nat.le_div_iff_mul_le (ha.trans ht)]
  have he := Nat.mul_le_mul_right b ht.le
  constructor
  · exact fun h => ⟨by linarith [h.1.1],by linarith [h.2.2]⟩
  rintro ⟨hl,hh⟩
  constructor <;> constructor <;> linarith

theorem clip_gram_sum {a t : ℕ} (ha : 0 < a) (ht : a < t) (U V lo hi : ℕ)
    (Z : ℝ) (c : ℕ → ℂ) :
    (∑ b ∈ Ioc U V, clippedPhasor Z c lo hi a b * conj (clippedPhasor Z c lo hi t b)) =
      c a*conj (c t)*∑ b ∈ Ioc (max U (lo/a)) (min V (hi/t)),
        axisPhase Z a b * conj (axisPhase Z t b) := by
  have hs : Ioc (max U (lo/a)) (min V (hi/t)) =
      (Ioc U V).filter fun b => a*b ∈ Ioc lo hi ∧ t*b ∈ Ioc lo hi := by
    ext b
    rw [mem_filter,paired_clip ha ht]
    simp only [mem_Ioc,max_lt_iff,le_min_iff]
    tauto
  rw [hs,sum_filter,mul_sum]
  refine sum_congr rfl fun b _ => ?_
  unfold clippedPhasor
  by_cases h1 : a*b ∈ Ioc lo hi <;> by_cases h2 : t*b ∈ Ioc lo hi <;>
    simp [h1,h2]
  ring

theorem interval_axis_saving {A Y H Z : ℝ} {a t U V : ℕ}
    (hA : 0 < A) (h : 1 ≤ H) (hy : 10^12*H^19 ≤ Y)
    (hl : Y ≤ 2*((U:ℝ)+1)) (hu : (V:ℝ)+1 ≤ H*Y)
    (hz : (A*Y)^2 ≤ 30*Z) (hz' : Z ≤ H*(A*Y)^2)
    (ha : A ≤ a) (ht : (t:ℝ) ≤ 2*A) (hlo : a < t) (hhi : (t:ℝ)-a ≤ H) :
    ‖∑ b ∈ Ioc U V, axisPhase Z a b * conj (axisPhase Z t b)‖ ≤ Y/H := by
  have hp : 0 < H := by linarith
  have hy' := lt_of_lt_of_le (by positivity) hy
  rcases lt_or_ge V U with he|he
  · rw [Ioc_eq_empty (by linarith),sum_empty,norm_zero]
    positivity
  have h0 : Ioc U V = Ico (U+1) (V+1) := by
    ext b
    rw [mem_Ioc,mem_Ico]
    exact ⟨fun hh => ⟨hh.1,Nat.lt_succ_of_le hh.2⟩,fun hh => ⟨hh.1,Nat.le_of_lt_succ hh.2⟩⟩
  rw [h0,sum_Ico_eq_sum_range]
  have hh : (U:ℝ)+1+↑(V+1-(U+1)) ≤ H*Y := by
    rw [Nat.cast_sub (Nat.succ_le_succ he)]
    push_cast
    linarith
  have hh' : (a:ℝ)+1 ≤ t := by exact_mod_cast hlo
  push_cast at hh ⊢
  exact two_axis_saving hA h hy hl hh hz hz' ha ht (by linarith) hhi

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

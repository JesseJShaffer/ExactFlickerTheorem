import AnalyticPairedClips
import AnalyticOrderedSquare
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

noncomputable def clippedAxisSum (S B : Finset ℕ) (Z : ℝ) (c : ℕ → ℂ)
    (q r : ℕ → ℕ) (lo hi : ℕ) :=
  ∑ b ∈ B, ∑ a ∈ weakCut q S (r b), clippedPhasor Z c lo hi a b

theorem restrict_clip_axis {S : Finset ℕ} {N A T lo hi : ℕ}
    (ha : 0 < A) (hl : N ≤ lo) (hu : hi ≤ T)
    (hs : ∀ a ∈ S, A ≤ a ∧ a ≤ 2*A)
    (l u : ℕ) (Z : ℝ) (c : ℕ → ℂ) (q r : ℕ → ℕ) :
    clippedAxisSum S (Ioc l u) Z c q r lo hi =
      clippedAxisSum S (Ioc (max l (N/(2*A))) (min u (T/A))) Z c q r lo hi := by
  have h0 : Ioc (max l (N/(2*A))) (min u (T/A)) ⊆ Ioc l u := by
    intro b hb
    obtain ⟨h1,h2⟩ := mem_Ioc.mp hb
    exact mem_Ioc.mpr ⟨(le_max_left ..).trans_lt h1,h2.trans (min_le_left ..)⟩
  symm
  apply sum_subset h0
  intro b hb h
  refine sum_eq_zero fun a ha' => ?_
  apply ite_eq_right
  intro h'
  obtain ⟨hs',ht⟩ := hs a (mem_filter.mp ha').1
  obtain ⟨hl',hu'⟩ := mem_Ioc.mp h'
  obtain ⟨hb',hb''⟩ := mem_Ioc.mp hb
  apply h
  refine mem_Ioc.mpr ⟨max_lt hb' ((Nat.div_lt_iff_lt_mul (by positivity : 0 < 2*A)).mpr ?_),
    le_min hb'' ((Nat.le_div_iff_mul_le ha).mpr ?_)⟩
  · rw [mul_comm]
    exact (hl.trans_lt hl').trans_le (Nat.mul_le_mul_right _ ht)
  rw [mul_comm]
  exact (Nat.mul_le_mul_right _ hs').trans (hu'.trans hu)

theorem ray_box_width {N A T : ℕ} {V : ℝ}
    (ha : 0 < A) (hu : (T:ℝ)+A ≤ V*N)
    (l u : ℕ) :
    let Y := (N:ℝ)/A
    let L := max l (N/(2*A))
    let M := min u (T/A)
    Y ≤ 2*((L:ℝ)+1) ∧ (M:ℝ)+1 ≤ V*Y ∧ ((Ioc L M).card:ℝ) ≤ V*Y := by
  intro Y L M
  have hh : 0 < (A:ℝ) := by exact_mod_cast ha
  have h1 : Y ≤ 2*((L:ℝ)+1) := by
    apply (div_le_iff₀ hh).mpr
    have h : N < (L+1)*(2*A) := (Nat.div_lt_iff_lt_mul (by positivity)).mp
      (lt_of_le_of_lt (le_max_right ..) (Nat.lt_succ_self L))
    have he : (N:ℝ) < (L+1:ℝ)*(2*A) := by exact_mod_cast h
    linarith only [he]
  have h2 : (M:ℝ)+1 ≤ V*Y := by
    unfold Y
    rw [←mul_div_assoc,le_div_iff₀ hh]
    have he : (M:ℝ)*A ≤ T := by
      exact_mod_cast (Nat.le_div_iff_mul_le ha).mp (min_le_right u (T/A))
    linarith only [he,hu]
  have h3 : (Ioc L M).card ≤ M := by rw [Nat.card_Ioc]; exact Nat.sub_le .. 
  exact ⟨h1,h2,(Nat.cast_le.mpr h3).trans (by linarith)⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

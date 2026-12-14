module

public import Goldbach.Research.FLogCurves.RungContinuity
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.FLogPLogGLogCurves

@[expose] public section

/-- A chord lies strictly between the tangent slopes at its ends.
The inequality uses physical distances, without division by a mesh size. -/
def betweenTangents (A : Ruler) (x y : ℚ) : Prop :=
  slopeQ A y * (y-x) < curve A y - curve A x ∧
  curve A y - curve A x < slopeQ A x * (y-x)

theorem local_chord {A : Ruler} {k : ℕ} {x y : ℚ}
    (hx : onRung A k x) (hy : onRung A k y) (hlt : x < y) :
    betweenTangents A x y := by
  have h := patch_regular A hx.1
  have hne : x - (A.mark k : ℚ) ≠ y - A.mark k := by linarith
  have l := tangent_strict h (rung_local hy) (rung_local hx) hne.symm
  have u := tangent_strict h (rung_local hx) (rung_local hy) hne
  unfold betweenTangents
  rw [(chart_agrees hx).1, (chart_agrees hy).1, (chart_agrees hx).2, (chart_agrees hy).2]
  unfold chart chartSlope
  constructor <;> linarith

theorem chord_slopes {A : Ruler} {x y : ℚ} (h : betweenTangents A x y) (hlt : x < y) :
    slopeQ A y < slopeQ A x :=
  lt_of_mul_lt_mul_right (h.1.trans h.2) (sub_nonneg.mpr hlt.le)

theorem join_chords {A : Ruler} {x y z : ℚ} (hl : x < y) (hr : y < z)
    (h : betweenTangents A x y) (g : betweenTangents A y z) : betweenTangents A x z := by
  have l := mul_lt_mul_of_pos_right (chord_slopes g hr) (sub_pos.mpr hl)
  have u := mul_lt_mul_of_pos_right (chord_slopes h hl) (sub_pos.mpr hr)
  exact ⟨by linarith [h.1,g.1], by linarith [h.2,g.2]⟩

/-- Include every crossed knot. The terminal point may lie exactly at a knot. -/
theorem curve_chord (A : Ruler) {x y : ℚ} (hx : 1 ≤ x) (hlt : x < y) :
    betweenTangents A x y := by
  obtain ⟨hl,hstrict⟩ := rational_bracket A hx
  have hy := (rational_bracket A (hx.trans hlt.le)).1
  have step : ∀ j, rungAt A x ≤ j → ∀ z, x < z → onRung A j z → betweenTangents A x z := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact fun _ hz h => local_chord hl h hz
    | succ j hj ih =>
      intro z hz h
      have hk := hl.1.trans hj
      have hu : x < (A.mark (j+1) : ℚ) := by
        have hmark := (A.lower (A.pos (j+1)) (rungAt A x + 1)).mpr
          ((Nat.succ_le_succ hj).trans (le_of_eq (cut_mark A (hk.trans (Nat.le_succ j))).symm))
        exact hstrict.trans_le (Nat.cast_le.mpr hmark)
      have hb : onRung A j (A.mark (j+1)) :=
        ⟨hk, Nat.cast_le.mpr (by linarith [A.grow hk]), le_rfl⟩
      have hp := ih _ hu hb
      rcases h.2.1.eq_or_lt with he | hg
      · rw [← he]
        exact hp
      · have hs : onRung A (j+1) (A.mark (j+1)) :=
          ⟨h.1, le_rfl, hg.le.trans h.2.2⟩
        exact join_chords hu hg hp (local_chord hs h hg)
  exact step _ (cut_mono A (Nat.floor_mono hlt.le)) y hlt hy

theorem curve_strict_mono (A : Ruler) : StrictMonoOn (curve A) (Set.Ici 1) := by
  intro x hx y hy hlt
  exact sub_pos.mp ((mul_pos (slopeQ_pos A hy) (sub_pos.mpr hlt)).trans (curve_chord A hx hlt).1)

theorem slope_strict_anti (A : Ruler) : StrictAntiOn (slopeQ A) (Set.Ici 1) :=
  fun _ hx _ _ hlt => chord_slopes (curve_chord A hx hlt) hlt

/-- Strict concavity at any three ordered rational addresses. -/
theorem curve_strict_concavity (A : Ruler) {x y z : ℚ} (hx : 1 ≤ x)
    (hl : x < y) (hr : y < z) :
    (curve A z - curve A y) * (y-x) < (curve A y - curve A x) * (z-y) := by
  have u := (curve_chord A (hx.trans hl.le) hr).2
  have l := (curve_chord A hx hl).1
  calc
    _ < slopeQ A y * (z-y) * (y-x) := mul_lt_mul_of_pos_right u (sub_pos.mpr hl)
    _ = slopeQ A y * (y-x) * (z-y) := by ring
    _ < _ := mul_lt_mul_of_pos_right l (sub_pos.mpr hr)

theorem curve_discrete_concavity (A : Ruler) {N : ℕ} (hn : 0 < N) :
    curve A (N+2) + curve A N < 2 * curve A (N+1) := by
  have hx : (1:ℚ) ≤ N := by exact_mod_cast (show 1 ≤ N from hn)
  have h := curve_strict_concavity A hx (show (N:ℚ) < N+1 by linarith)
    (show (N:ℚ)+1 < N+2 by linarith)
  linarith

theorem curve_index_exact (A : Ruler) {x : ℚ} (hx : 1 ≤ x) :
    (rungAt A x : ℚ) ≤ curve A x ∧ curve A x < (rungAt A x : ℚ) + 1 := by
  obtain ⟨⟨hk, hlo, _⟩, hhi⟩ := rational_bracket A hx
  have h := curve_strict_mono A
  have hL := h.monotoneOn (widths_grow A hk).1 hx hlo
  have hU := h hx (hx.trans hhi.le) hhi
  rw [(curve_hits_mark A hk).1] at hL
  rw [(curve_hits_mark A (hk.trans (Nat.le_succ _))).1, Nat.cast_succ] at hU
  exact ⟨hL, hU⟩

theorem curve_floor (A : Ruler) {x : ℚ} (hx : 1 ≤ x) :
    ⌊curve A x⌋₊ = A.cut ⌊x⌋₊ := by
  obtain ⟨hl,hu⟩ := curve_index_exact A hx
  have hp := (Nat.cast_nonneg _).trans hl
  rw [← Nat.cast_succ] at hu
  exact le_antisymm (Nat.le_of_lt_succ ((Nat.floor_lt hp).mpr hu)) (Nat.le_floor hl)

end

end ExactFlickerTheorem.Research.FLogPLogGLogCurves

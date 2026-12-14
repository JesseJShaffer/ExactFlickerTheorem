module

public import Mathlib.Data.Rat.Floor
public import Goldbach.Research.FLogCurves.RationalPatch
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.FLogPLogGLogCurves

@[expose] public section

/-- A closed chart includes both ends, allowing either description of each knot. -/
def onRung (A : Ruler) (k : ℕ) (x : ℚ) : Prop :=
  A.first ≤ k ∧ (A.mark k : ℚ) ≤ x ∧ x ≤ A.mark (k+1)

def rungAt (A : Ruler) (x : ℚ) := A.cut ⌊x⌋₊

def chart (A : Ruler) (k : ℕ) (x : ℚ) : ℚ :=
  k + rise (patch A k) (x - A.mark k)

def chartSlope (A : Ruler) (k : ℕ) (x : ℚ) : ℚ :=
  tangentQ (patch A k) (x - A.mark k)

def curve (A : Ruler) (x : ℚ) : ℚ :=
  if 1 ≤ x then chart A (rungAt A x) x else 0

def slopeQ (A : Ruler) (x : ℚ) : ℚ := chartSlope A (rungAt A x) x

def fLogQ := curve factorialRuler
def pLogQ := curve primorialRuler
def sqFlogQ := curve (squareRuler factorialRuler)
def sqPlogQ := curve (squareRuler primorialRuler)

theorem rational_bracket (A : Ruler) {x : ℚ} (hx : 1 ≤ x) :
    onRung A (rungAt A x) x ∧ x < A.mark (rungAt A x + 1) := by
  have ht : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  have hn : 0 ≤ x := by linarith
  obtain ⟨hl,hu⟩ := cut_bracket A ht
  have hb := (Nat.floor_lt hn).mp hu
  exact ⟨⟨A.start ht, (Nat.le_floor_iff hn).mp hl, hb.le⟩, hb⟩

theorem rung_local {A : Ruler} {x : ℚ} {k : ℕ} (h : onRung A k x) :
    inPatch (patch A k) (x - A.mark k) :=
  ⟨sub_nonneg.mpr h.2.1, by
    change x - _ ≤ widthQ A k
    unfold widthQ
    linarith [h.2.2]⟩

theorem start_value (A : Ruler) {k : ℕ} (hk : A.first ≤ k) :
    chart A k (A.mark k) = k ∧ chartSlope A k (A.mark k) = knotSlope (widthQ A k) := by
  obtain ⟨h0,_,h1,_⟩ := patch_ends (patch_regular A hk)
  unfold chart chartSlope
  rw [sub_self, h0, h1, add_zero]
  exact ⟨rfl, by simp [patch]⟩

theorem end_value (A : Ruler) {k : ℕ} (hk : A.first ≤ k) :
    chart A k (A.mark (k+1)) = (k:ℚ) + 1 ∧
    chartSlope A k (A.mark (k+1)) = knotSlope (widthQ A (k+1)) := by
  obtain ⟨_,h0,_,h1⟩ := patch_ends (patch_regular A hk)
  change (k:ℚ) + rise (patch A k) (patch A k).w = _ ∧ tangentQ (patch A k) (patch A k).w = _
  rw [h0, h1]
  exact ⟨rfl, by simp [patch]⟩

/-- Exact value and slope matching in rational arithmetic. -/
theorem rung_continuity (A : Ruler) {k : ℕ} (hk : A.first ≤ k) :
    chart A k (A.mark (k+1)) = chart A (k+1) (A.mark (k+1)) ∧
    chartSlope A k (A.mark (k+1)) = chartSlope A (k+1) (A.mark (k+1)) := by
  have h := start_value A (hk.trans (Nat.le_succ k))
  rw [(end_value A hk).1, (end_value A hk).2, h.1, h.2, Nat.cast_succ]
  exact ⟨rfl,rfl⟩

theorem chart_agrees {A : Ruler} {k : ℕ} {x : ℚ} (h : onRung A k x) :
    curve A x = chart A k x ∧ slopeQ A x = chartSlope A k x := by
  have hx := (widths_grow A h.1).1.trans h.2.1
  unfold curve slopeQ
  rw [ite_eq_left hx]
  unfold rungAt
  rcases h.2.2.eq_or_lt with he | hu
  · subst x
    rw [Nat.floor_natCast, cut_mark A (h.1.trans (Nat.le_succ k))]
    exact ⟨(rung_continuity A h.1).1.symm, (rung_continuity A h.1).2.symm⟩
  · have ht : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
    have hc := (cut_unique A (k := k) ht).mpr
      ⟨Nat.le_floor h.2.1, (Nat.floor_lt (by linarith : 0 ≤ x)).mpr hu⟩
    rw [hc]
    exact ⟨rfl,rfl⟩

theorem curve_hits_mark (A : Ruler) {k : ℕ} (hk : A.first ≤ k) :
    curve A (A.mark k) = k ∧ slopeQ A (A.mark k) = knotSlope (widthQ A k) := by
  have h : onRung A k (A.mark k) :=
    ⟨hk, le_rfl, Nat.cast_le.mpr (by linarith [A.grow hk])⟩
  rw [(chart_agrees h).1, (chart_agrees h).2]
  exact start_value A hk

theorem slopeQ_pos (A : Ruler) {x : ℚ} (hx : 1 ≤ x) : 0 < slopeQ A x :=
  let hr := (rational_bracket A hx).1
  tangent_positive (patch_regular A hr.1) (rung_local hr)

end

end ExactFlickerTheorem.Research.FLogPLogGLogCurves

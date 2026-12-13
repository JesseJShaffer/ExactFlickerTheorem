module

public import Goldbach.Research.FLogCurves.RulerCuts
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.FLogPLogGLogCurves

@[expose] public section

/-- A physical width and the two endpoint slope differences from the chord. -/
structure RungPatch where
  w : ℚ
  a : ℚ
  b : ℚ

def regular (P : RungPatch) : Prop :=
  0 < P.w ∧ 0 < P.a ∧ 0 < P.b ∧ 0 < 1/P.w - P.b

def inPatch (P : RungPatch) (s : ℚ) : Prop := 0 ≤ s ∧ s ≤ P.w

def mix (P : RungPatch) (s : ℚ) : ℚ := P.a*s + P.b*(P.w-s)

def rise (P : RungPatch) (s : ℚ) : ℚ :=
  s/P.w + P.a*P.b*s*(P.w-s) / mix P s

def tangentQ (P : RungPatch) (s : ℚ) : ℚ :=
  1/P.w + P.a*P.b*(P.b*(P.w-s)^2 - P.a*s^2) / (mix P s)^2

theorem mix_pos {P : RungPatch} (hp : regular P) {s : ℚ} (hs : inPatch P s) :
    0 < mix P s := by
  obtain ⟨hw,ha,hb,_⟩ := hp
  obtain ⟨hl,hu⟩ := hs
  unfold mix
  rcases hl.eq_or_lt with h | h
  · rw [← h]
    simpa using mul_pos hb hw
  · exact add_pos_of_pos_of_nonneg (mul_pos ha h)
      (mul_nonneg hb.le (sub_nonneg.mpr hu))

theorem patch_ends {P : RungPatch} (hp : regular P) :
    rise P 0 = 0 ∧ rise P P.w = 1 ∧
    tangentQ P 0 = 1/P.w + P.a ∧ tangentQ P P.w = 1/P.w - P.b := by
  obtain ⟨hw,ha,hb,_⟩ := hp
  refine ⟨by simp [rise], by simp [rise, hw.ne'], ?_, ?_⟩
  · simp only [tangentQ, mix, sub_zero, mul_zero, zero_add, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    field_simp
  · simp only [tangentQ, mix, sub_self, mul_zero, add_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_sub]
    field_simp
    ring

/-- Exact rational first-order expansion. The positive quadratic remainder
certifies strict curvature and identifies both endpoint tangents. -/
theorem tangent_remainder {P : RungPatch} (hp : regular P) {s t : ℚ}
    (hs : inPatch P s) (ht : inPatch P t) :
    rise P s + tangentQ P s * (t-s) - rise P t =
      (P.a*P.b*P.w*(t-s))^2 / ((mix P s)^2 * mix P t) := by
  have hw := hp.1
  have hd := mix_pos hp hs
  have he := mix_pos hp ht
  unfold rise tangentQ
  field_simp
  unfold mix
  ring

theorem tangent_strict {P : RungPatch} (hp : regular P) {s t : ℚ}
    (hs : inPatch P s) (ht : inPatch P t) (hne : s ≠ t) :
    rise P t < rise P s + tangentQ P s * (t-s) := by
  rw [← sub_pos, tangent_remainder hp hs ht]
  have h := mul_pos (mul_pos hp.2.1 hp.2.2.1) hp.1
  exact div_pos (sq_pos_of_ne_zero (mul_ne_zero h.ne' (sub_ne_zero.mpr (Ne.symm hne))))
    (mul_pos (pow_pos (mix_pos hp hs) _) (mix_pos hp ht))

theorem tangent_positive {P : RungPatch} (hp : regular P) {s : ℚ} (hs : inPatch P s) :
    0 < tangentQ P s := by
  have hw : inPatch P P.w := ⟨hp.1.le, le_rfl⟩
  have hend : 0 < tangentQ P P.w := (patch_ends hp).2.2.2.symm ▸ hp.2.2.2
  rcases hs.2.eq_or_lt with h | h
  · rw [h]
    exact hend
  have h1 := tangent_strict hp hs hw h.ne
  have h2 := tangent_strict hp hw hs h.ne'
  by_contra! hn
  linarith [mul_nonpos_of_nonpos_of_nonneg hn (sub_nonneg.mpr h.le),
    mul_neg_of_pos_of_neg hend (sub_neg.mpr h)]

/-- Each mark uses the slope of a chord half a unit shorter than its outgoing chord. -/
def knotSlope (w : ℚ) := 2 / (2*w-1)

def widthQ (A : Ruler) (k : ℕ) : ℚ := (A.mark (k+1) : ℚ) - A.mark k

def patch (A : Ruler) (k : ℕ) : RungPatch :=
  let w := widthQ A k
  ⟨w, knotSlope w - 1/w, 1/w - knotSlope (widthQ A (k+1))⟩

theorem widths_grow (A : Ruler) {k : ℕ} (hk : A.first ≤ k) :
    1 ≤ (A.mark k : ℚ) ∧ (A.mark k : ℚ) ≤ widthQ A k ∧
    widthQ A k + 1 ≤ widthQ A (k+1) := by
  have h : (1:ℚ) ≤ A.mark k := by exact_mod_cast (show 1 ≤ A.mark k from A.pos k)
  have h1 : 2*(A.mark k : ℚ) ≤ A.mark (k+1) := by exact_mod_cast A.grow hk
  have h2 : 2*(A.mark (k+1) : ℚ) ≤ A.mark (k+1+1) := by
    exact_mod_cast A.grow (hk.trans (Nat.le_succ k))
  unfold widthQ
  exact ⟨h, by linarith, by linarith⟩

theorem patch_regular (A : Ruler) {k : ℕ} (hk : A.first ≤ k) : regular (patch A k) := by
  obtain ⟨hl,hw,hn⟩ := widths_grow A hk
  have h : 0 < widthQ A k := by linarith
  have h₁ : 0 < 2*widthQ A k-1 := by linarith
  have h₂ : 0 < 2*widthQ A (k+1)-1 := by linarith
  unfold regular
  simp only [patch, knotSlope, sub_sub_cancel]
  exact ⟨h, sub_pos.mpr ((div_lt_div_iff₀ h h₁).mpr (by linarith)),
    sub_pos.mpr ((div_lt_div_iff₀ h₂ h).mpr (by linarith)), div_pos (by norm_num) h₂⟩

end

end ExactFlickerTheorem.Research.FLogPLogGLogCurves

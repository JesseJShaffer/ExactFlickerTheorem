module

public import OrderedPrefixMask
public import LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence
  (lifted_quotient_eq lifted_remainder_eq)

/-- Put the longest fitting prefix of the ordered mask on the existing long axis. -/
def fittingMaskPrefix (T : ℕ) : ℕ → List ℕ → List ℕ × List ℕ
  | _, [] => ([], [])
  | P, p :: ps =>
      if P * p ≤ T then
        let rest := fittingMaskPrefix T (P * p) ps
        (p :: rest.1, rest.2)
      else ([], p :: ps)

theorem fitting_mask_prefix_spec {T P : ℕ} (hP : P ≤ T) (labels : List ℕ) :
    let parts := fittingMaskPrefix T P labels
    parts.1 ++ parts.2 = labels ∧ P * parts.1.prod ≤ T ∧
      ∀ p ps, parts.2 = p :: ps → T < (P * parts.1.prod) * p := by
  induction labels generalizing P with
  | nil => simpa [fittingMaskPrefix] using hP
  | cons p ps ih =>
    by_cases h : P * p ≤ T
    · have hs := ih h
      have hprod (xs : List ℕ) : P * (p :: xs).prod = P * p * xs.prod := by
        simp only [List.prod_cons, mul_assoc]
      simpa [fittingMaskPrefix, h, hprod, mul_assoc] using hs
    · refine ⟨by simp [fittingMaskPrefix, h], by simpa [fittingMaskPrefix, h] using hP, ?_⟩
      intro b bs hbs
      simp only [fittingMaskPrefix, ite_eq_right h, List.cons.injEq] at hbs
      simpa [fittingMaskPrefix, h, ← hbs.1] using lt_of_not_ge h

/-- The ceiling is crossed by one source, whose size bounds the unused room. -/
theorem fitting_mask_prefix_crossing {T P B : ℕ} (hP : P ≤ T) (labels : List ℕ)
    (hB : ∀ p ∈ labels, p ≤ B) (hremain : (fittingMaskPrefix T P labels).2 ≠ []) :
    T < (P * (fittingMaskPrefix T P labels).1.prod) * B := by
  obtain ⟨hjoin, _, hnext⟩ := fitting_mask_prefix_spec hP labels
  cases hv : (fittingMaskPrefix T P labels).2 with
  | nil => exact False.elim (hremain hv)
  | cons p ps =>
    have hp : p ∈ labels := by
      rw [← hjoin, hv]
      exact List.mem_append.mpr (Or.inr (List.mem_cons_self ..))
    exact (hnext p ps hv).trans_le (Nat.mul_le_mul_left _ (hB p hp))

/-- A tested next source, or the previous tested larger source, bounds
the same overrun by the actual ordered level. -/
theorem mask_prefix_tested_crossing {T P p G : ℕ}
    (hover : T < P * p) (hguard : P * p * p < G) :
    T ^ 2 < P * G := by
  have hpos : 0 < P := Nat.pos_of_ne_zero fun h => by simp [h] at hover
  calc
    T ^ 2 < (P * p) ^ 2 := Nat.pow_lt_pow_left hover (by norm_num)
    _ = P * (P * p * p) := by ring
    _ < P * G := Nat.mul_lt_mul_of_pos_left hguard hpos

/-- The maximum tested product on a chosen suffix with initial product one. -/
def maskSuffixGuard (guard : Bool) : List ℕ → ℕ
  | [] => 0
  | p :: ps => max (if guard then p ^ 3 else 0) (p * maskSuffixGuard (!guard) ps)

/-- The guarded inclusions for a list of selected labels. -/
def chosenMaskFits (D : ℕ) (guard : Bool) (a : ℕ) : List ℕ → Prop
  | [] => True
  | p :: ps => (guard = true → a * p ^ 3 < D) ∧ chosenMaskFits D (!guard) (a * p) ps

def maskGuardAfter (guard : Bool) : List ℕ → Bool
  | [] => guard
  | _ :: ps => maskGuardAfter (!guard) ps

theorem chosen_mask_fits_iff_suffix_bound {D : ℕ} (hD : 0 < D)
    (guard : Bool) (a : ℕ) (labels : List ℕ) :
    chosenMaskFits D guard a labels ↔ a * maskSuffixGuard guard labels < D := by
  induction labels generalizing guard a with
  | nil => simp [chosenMaskFits, maskSuffixGuard, hD]
  | cons p ps ih =>
    rw [chosenMaskFits, maskSuffixGuard, ih, ← Nat.mul_max_mul_left, max_lt_iff]
    cases guard <;> simp [hD, mul_assoc]

/-- A single integer comparison suffices for every guarded suffix inclusion. -/
theorem chosen_mask_prefix_suffix_bound {D : ℕ} (hD : 0 < D)
    (guard : Bool) (a : ℕ) (front tail : List ℕ) :
    chosenMaskFits D guard a (front ++ tail) ↔
      chosenMaskFits D guard a front ∧
        a * front.prod * maskSuffixGuard (maskGuardAfter guard front) tail < D := by
  induction front generalizing guard a with
  | nil => simp [chosenMaskFits, maskGuardAfter, chosen_mask_fits_iff_suffix_bound hD]
  | cons p ps ih =>
    simp only [List.cons_append, chosenMaskFits, ih, List.prod_cons, maskGuardAfter,
      mul_assoc, and_assoc]

/-- The same selected labels retain their full signed product in the ordered mask. -/
theorem chosen_mask_ordered_term {D a : ℕ} {guard : Bool} {labels : List ℕ}
    (h : chosenMaskFits D guard a labels) :
    (a * labels.prod, (-1 : ℤ) ^ labels.length) ∈ orderedPrefixTerms D guard a labels := by
  induction labels generalizing a guard with
  | nil => simp [orderedPrefixTerms]
  | cons p ps ih =>
    obtain ⟨hp, hps⟩ := h
    have hstop : ¬ (guard = true ∧ D ≤ a * p ^ 3) := fun hs => (not_le_of_gt (hp hs.1)) hs.2
    rw [orderedPrefixTerms, ite_eq_right hstop]
    apply List.mem_append.mpr
    right
    apply List.mem_map.mpr
    refine ⟨_, ih hps, ?_⟩
    simp [mul_assoc, pow_succ]

/-- Both choices of axes give the original lifted quotient and phase. -/
theorem mask_prefix_lifted_read {P A u v : ℕ} (hP : 0 < P) (hA : 0 < A)
    (hu : 0 < u) (hv : 0 < v) (x : ℕ) :
    x / ((P * u) * (A * v)) = (x / (P * A)) / (u * v) ∧
      x % ((P * u) * (A * v)) =
        x % (P * A) + (P * A) * ((x / (P * A)) % (u * v)) := by
  have h : (P * u) * (A * v) = (u * v) * (P * A) := by ac_rfl
  rw [h, lifted_quotient_eq _ _ _ (Nat.mul_pos hP hA) (Nat.mul_pos hu hv),
    lifted_remainder_eq _ _ _ (Nat.mul_pos hP hA) (Nat.mul_pos hu hv)]
  exact ⟨rfl, rfl⟩

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

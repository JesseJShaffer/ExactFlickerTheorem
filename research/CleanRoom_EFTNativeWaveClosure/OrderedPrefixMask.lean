module

public import LeastPrimePairedFrontier

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

/-- Descending source prefixes with their signed products. A guarded
inclusion may stop its whole branch. Every inclusion toggles the guard,
including when the next source is read at a different depth. -/
def orderedPrefixTerms (D : ℕ) : Bool → ℕ → List ℕ → List (ℕ × ℤ)
  | _, a, [] => [(a, 1)]
  | guard, a, p :: ps =>
      orderedPrefixTerms D guard a ps ++
        if guard = true ∧ D ≤ a * p ^ 3 then []
        else (orderedPrefixTerms D (!guard) (a * p) ps).map (fun t => (t.1, -t.2))

def orderedPrefixMask (D : ℕ) (guard : Bool) (a : ℕ) (labels : List ℕ) : ℤ :=
  ((orderedPrefixTerms D guard a labels).map Prod.snd).sum

private theorem negated_prefix_sign_sum (ts : List (ℕ × ℤ)) :
    ((ts.map (fun t => (t.1, -t.2))).map Prod.snd).sum = -(ts.map Prod.snd).sum := by
  induction ts with
  | nil => simp
  | cons t ts ih => simp only [List.map_cons, List.sum_cons, ih, neg_add]

theorem ordered_prefix_mask_step (D : ℕ) (guard : Bool) (a p : ℕ) (ps : List ℕ) :
    orderedPrefixMask D guard a (p :: ps) = orderedPrefixMask D guard a ps -
      if guard = true ∧ D ≤ a * p ^ 3 then 0 else orderedPrefixMask D (!guard) (a * p) ps := by
  by_cases h : guard = true ∧ D ≤ a * p ^ 3
  · simp [orderedPrefixMask, orderedPrefixTerms, h]
  · simp only [orderedPrefixMask, orderedPrefixTerms, ite_eq_right h, List.map_append, List.sum_append,
      negated_prefix_sign_sum, sub_eq_add_neg]

/-- The parity of the first stopped inclusion controls the sign of
the entire truncated mask evaluated on the physical hit list. -/
theorem ordered_prefix_masks_bracket (D a : ℕ) (labels : List ℕ) :
    orderedPrefixMask D false a labels ≤ (if labels = [] then 1 else 0) ∧
    (if labels = [] then 1 else 0) ≤ orderedPrefixMask D true a labels := by
  induction labels generalizing a with
  | nil => simp [orderedPrefixMask, orderedPrefixTerms]
  | cons p ps ih =>
    have hleft := ih a
    have hright := ih (a * p)
    simp only [List.cons_ne_nil, ↓reduceIte, ordered_prefix_mask_step, Bool.false_eq_true,
      false_and, Bool.not_false, Bool.not_true, true_and]
    refine ⟨by linarith [hleft.1, hright.2], ?_⟩
    split
    · have hc : (0 : ℤ) ≤ (if ps = [] then 1 else 0) := by split <;> norm_num
      linarith [hleft.2]
    · linarith [hleft.2, hright.1]

/-- The unguarded inclusion spends room reserved by the preceding
guarded inclusion. Every retained product stays below the local level. -/
theorem ordered_prefix_term_below_level {D a : ℕ} {guard : Bool} {labels : List ℕ}
    (hord : labels.Pairwise (fun p q => q ≤ p)) (hpos : ∀ p ∈ labels, 1 ≤ p)
    (ha : a < D) (hnext : ∀ p ∈ labels, guard = false → a * p < D)
    {t : ℕ × ℤ} (ht : t ∈ orderedPrefixTerms D guard a labels) : t.1 < D := by
  induction labels generalizing a guard t with
  | nil =>
    simp only [orderedPrefixTerms, List.mem_singleton] at ht
    simpa only [ht] using ha
  | cons p ps ih =>
    have hord' := (List.pairwise_cons.mp hord).2
    have hpos' : ∀ q ∈ ps, 1 ≤ q := fun q hq => hpos q (List.mem_cons_of_mem p hq)
    simp only [orderedPrefixTerms, List.mem_append] at ht
    rcases ht with ht | ht
    · exact ih hord' hpos' ha (fun q hq hg => hnext q (List.mem_cons_of_mem p hq) hg) ht
    · by_cases hstop : guard = true ∧ D ≤ a * p ^ 3
      · simp [hstop] at ht
      · rw [ite_eq_right hstop] at ht
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
        have hp1 : 1 ≤ p := hpos p (List.mem_cons_self)
        have hap : a * p < D := by
          cases guard with
          | false => exact hnext p (List.mem_cons_self) rfl
          | true =>
            have hroom : a * p ^ 3 < D := lt_of_not_ge (fun hp => hstop ⟨rfl, hp⟩)
            have hp2 : 1 ≤ p * p := Nat.mul_pos hp1 hp1
            exact (by nlinarith [Nat.mul_le_mul_left (a * p) hp2] : a * p ≤ a * p ^ 3).trans_lt hroom
        have htail : ∀ q ∈ ps, (!guard) = false → a * p * q < D := fun q hq hg => by
          cases guard with
          | false => simp at hg
          | true =>
            have hpq := (List.pairwise_cons.mp hord).1 q hq
            have hroom : a * p ^ 3 < D := lt_of_not_ge (fun hp => hstop ⟨rfl, hp⟩)
            have hp2 : p ≤ p * p := by simpa using Nat.mul_le_mul_left p hp1
            have hmul := Nat.mul_le_mul_left (a * p) (hpq.trans hp2)
            exact (by nlinarith : a * p * q ≤ a * p ^ 3).trans_lt hroom
        exact ih (t := u) hord' hpos' hap htail hu

/-- Center the two masks before transporting the signed mark. The
positive charge is half their gap on the very same physical address. -/
theorem ordered_prefix_signed_mask (D a : ℕ) (labels : List ℕ) (mark : ℚ) :
    let U : ℚ := orderedPrefixMask D true a labels
    let L : ℚ := orderedPrefixMask D false a labels
    mark * (if labels = [] then 1 else 0) ≤
      mark * ((U + L) / 2) + |mark| * ((U - L) / 2) := by
  intro U L
  obtain ⟨hL, hU⟩ := ordered_prefix_masks_bracket D a labels
  have hL' : L ≤ (if labels = [] then 1 else 0 : ℚ) := by
    change (↑(orderedPrefixMask D false a labels) : ℚ) ≤ _
    by_cases h : labels = [] <;> simp only [h, ↓reduceIte] at hL ⊢ <;> exact_mod_cast hL
  have hU' : (if labels = [] then 1 else 0 : ℚ) ≤ U := by
    change _ ≤ (↑(orderedPrefixMask D true a labels) : ℚ)
    by_cases h : labels = [] <;> simp only [h, ↓reduceIte] at hU ⊢ <;> exact_mod_cast hU
  rcases le_or_gt 0 mark with hm | hm
  · rw [abs_of_nonneg hm]
    nlinarith [mul_le_mul_of_nonneg_left hU' hm]
  · rw [abs_of_neg hm]
    nlinarith [mul_le_mul_of_nonpos_left hL' hm.le]

/-- Changing the upper quotient gate into a lower product gate uses
both square endpoints and adds zero boundary rows. -/
theorem square_shell_cofactor_gate {N a e : ℕ}
    (hlo : N * N < a * e) (hhi : a * e < (N + 1) * (N + 1)) :
    e ≤ N ↔ N < a := by
  constructor
  · intro he
    exact lt_of_not_ge fun ha => not_le_of_gt hlo (Nat.mul_le_mul ha he)
  · intro ha
    by_contra! he
    exact not_le_of_gt hhi (Nat.mul_le_mul (Nat.succ_le_of_lt ha) (Nat.succ_le_of_lt he))

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

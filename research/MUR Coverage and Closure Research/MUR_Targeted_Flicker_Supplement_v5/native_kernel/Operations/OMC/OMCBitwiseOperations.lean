module

public import Operations.OMC.QuotientWaveShearCRT

set_option autoImplicit false

namespace ExactFlickerTheorem.Operations.OMC.OMCBitwiseOperations

@[expose] public section

attribute [local instance 10] Classical.propDecidable

/-- Binary composite-obstruction bit `compBit x ∈ {0, 1}` (`1` iff `2 ≤ x ∧ ¬ Nat.Prime x`). -/
noncomputable def compBit (x : ℕ) : ℕ :=
  if LimitsAndBounds.CompositeKnowledgeRules.IsProperComposite x then 1 else 0

noncomputable def primeBit (x : ℕ) : ℕ :=
  if x ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier then 1 else 0

/-- Pointwise repeated-owner excess `max(k - 1, 0)` in `ℕ` (`k - 1` automatically `0` at `k = 0`). -/
def windowSiteExcess (k : ℕ) : ℕ := k - 1

/-- Truncated order-`r` inclusion–exclusion site weight `t_r(k) = ∑_{j=1}^r (-1)^{j+1} * C(k, j)` (`Composite-Modulus CRT` §11). -/
def bonferroniTruncWeight (r k : ℕ) : ℤ :=
  ∑ j ∈ Finset.Icc 1 r, ((-1 : ℤ) ^ (j + 1)) * (Nat.choose k j : ℤ)

theorem primeBit_add_compBit_eq_one {x : ℕ} (hx : 2 ≤ x) :
    primeBit x + compBit x = 1 := by
  unfold primeBit compBit LimitsAndBounds.CompositeKnowledgeRules.IsProperComposite
  by_cases hp : x ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier <;> simp [hp, hx]

theorem bilateral_pointwise_four_cell_identity {x_lo x_hi : ℕ}
    (hlo : 2 ≤ x_lo) (hhi : 2 ≤ x_hi) :
    primeBit x_lo * primeBit x_hi + compBit x_lo + compBit x_hi =
      1 + compBit x_lo * compBit x_hi := by
  have h1 := primeBit_add_compBit_eq_one hlo
  have h2 := primeBit_add_compBit_eq_one hhi
  have hb1 : compBit x_lo = 0 ∨ compBit x_lo = 1 := by
    unfold compBit; split_ifs <;> simp
  have hb2 : compBit x_hi = 0 ∨ compBit x_hi = 1 := by
    unfold compBit; split_ifs <;> simp
  rcases hb1 with c1 | c1 <;> rcases hb2 with c2 | c2 <;>
    (rw [c1] at h1 ⊢; rw [c2] at h2 ⊢; nlinarith)

private theorem bonferroni_telescope_aux (m : ℕ) : ∀ t : ℕ,
    bonferroniTruncWeight (t + 1) (m + 1) =
      1 + ((-1 : ℤ) ^ (t + 2)) * (Nat.choose m (t + 1) : ℤ)
  | 0 => by
    unfold bonferroniTruncWeight
    have hicc : Finset.Icc 1 1 = {1} := rfl
    rw [hicc, Finset.sum_singleton, Nat.choose_one_right, Nat.choose_one_right]
    push_cast; ring
  | t + 1 => by
    have ih := bonferroni_telescope_aux m t
    unfold bonferroniTruncWeight at ih ⊢
    have hsplit : Finset.Icc 1 (t + 2) = insert (t + 2) (Finset.Icc 1 (t + 1)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]
      exact ⟨fun ⟨h1, h2⟩ => (eq_or_lt_of_le h2).elim Or.inl (fun hlt => Or.inr ⟨h1, Nat.le_of_lt_succ hlt⟩),
        fun h => h.elim (fun heq => ⟨by linarith, by linarith⟩) (fun ⟨h1, h2⟩ => ⟨h1, by linarith⟩)⟩
    have hnot : t + 2 ∉ Finset.Icc 1 (t + 1) := fun hm =>
      not_le_of_gt (Nat.lt_succ_self (t + 1)) (Finset.mem_Icc.mp hm).2
    rw [hsplit, Finset.sum_insert hnot, ih]
    have hpas : Nat.choose (m + 1) (t + 2) = Nat.choose m (t + 1) + Nat.choose m (t + 2) :=
      Nat.choose_succ_succ m (t + 1)
    rw [hpas]
    push_cast
    have hpow : (-1 : ℤ) ^ (t + 2 + 1) = -((-1 : ℤ) ^ (t + 2)) := by rw [pow_succ]; ring
    rw [hpow]; ring

theorem window_sitewise_and_bonferroni_binomial_identities
    {r k : ℕ} (hr1 : 1 ≤ r) (hk1 : 1 ≤ k) :
    1 + windowSiteExcess k = k + (if k == 0 then 1 else 0) ∧
    bonferroniTruncWeight r k = 1 + ((-1 : ℤ) ^ (r + 1)) * (Nat.choose (k - 1) r : ℤ) ∧
    bonferroniTruncWeight 4 k ≤ 1 ∧
    1 ≤ bonferroniTruncWeight 5 k ∧
    (k ≤ 2 → bonferroniTruncWeight 2 k = 1 ∧ bonferroniTruncWeight 4 k = 1 ∧ bonferroniTruncWeight 5 k = 1) ∧
    bonferroniTruncWeight 3 7 = 21 := by
  have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk1).symm
  have hr_eq : r = (r - 1) + 1 := (Nat.sub_add_cancel hr1).symm
  have htel_gen : ∀ t : ℕ, 1 ≤ t →
      bonferroniTruncWeight t k = 1 + ((-1 : ℤ) ^ (t + 1)) * (Nat.choose (k - 1) t : ℤ) := by
    intro t ht1
    have ht_eq : t = (t - 1) + 1 := (Nat.sub_add_cancel ht1).symm
    conv_lhs => rw [ht_eq, hk_eq]
    rw [bonferroni_telescope_aux (k - 1) (t - 1)]
    have ht2 : t - 1 + 2 = t + 1 := by linarith [Nat.sub_add_cancel ht1]
    have ht1' : t - 1 + 1 = t := Nat.sub_add_cancel ht1
    rw [ht2, ht1']
  refine ⟨?_, htel_gen r hr1, ?_, ?_, ?_, ?_⟩
  · unfold windowSiteExcess
    have hk0 : (k == 0) = false := beq_false_of_ne (by linarith)
    rw [hk0]; simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    linarith [Nat.sub_add_cancel hk1]
  · rw [htel_gen 4 (by norm_num)]
    have hp : ((-1 : ℤ) ^ 5) = -1 := by norm_num
    rw [hp]
    have hnn : (0 : ℤ) ≤ (Nat.choose (k - 1) 4 : ℤ) := Nat.cast_nonneg _
    linarith
  · rw [htel_gen 5 (by norm_num)]
    have hp : ((-1 : ℤ) ^ 6) = 1 := by norm_num
    rw [hp, one_mul]
    have hnn : (0 : ℤ) ≤ (Nat.choose (k - 1) 5 : ℤ) := Nat.cast_nonneg _
    linarith
  · intro hk2
    have hlt2 : k - 1 < 2 := by linarith [Nat.sub_add_cancel hk1]
    rw [htel_gen 2 (by norm_num), htel_gen 4 (by norm_num), htel_gen 5 (by norm_num),
      Nat.choose_eq_zero_of_lt hlt2,
      Nat.choose_eq_zero_of_lt (by linarith : k - 1 < 4),
      Nat.choose_eq_zero_of_lt (by linarith : k - 1 < 5)]
    simp
  · have h37 := bonferroni_telescope_aux 6 2
    have hc : Nat.choose 6 3 = 20 := rfl
    rw [hc] at h37
    norm_num at h37
    exact h37

end

end ExactFlickerTheorem.Operations.OMC.OMCBitwiseOperations

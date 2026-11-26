module

public import TwinPrimes.TwinWaveFunctions
public import Operations.ReciprocityRules.ReciprocalRules

set_option autoImplicit false

namespace ExactFlickerTheorem.TwinPrimes.TwinReciprocalSegmentReduction

@[expose] public section

attribute [local instance 10] Classical.propDecidable

/-- Reciprocal SqRt Segment Reduction Contract: every non-twin slot `k` in `(p_curr^2, p_next^2)`
    is obstructed by an active prime wave `5 ≤ q ≤ p_curr`. -/
def ReciprocalSegmentReduction
    (A : FlickerWaveform.WaveSegmentDefinition.ConsecutivePrimeSegmentAnchor) : Prop :=
  ∀ k : ℕ, TwinWaveFunctions.InFirstWaveSegment A k →
    ¬ TwinWaveFunctions.IsTwinPrimeSlot k →
    TwinWaveFunctions.ObstructedByActiveWave A.p_curr k

/-- **`T4` Unique Mod-3 Semiprime-Rail Orientation (`(q*p - 2, q*p)` vs. `(q*p, q*p + 2)`, `Twin-Flicker` §9 / `L5`):** -/
inductive SemiprimeRailSide where
  | MinusTwo -- (q*p) % 3 = 1 ⟹ x = q*p - 2
  | PlusTwo  -- (q*p) % 3 = 2 ⟹ x = q*p
  deriving DecidableEq, Repr

def semiprimeRailSideOf (q p : ℕ) : SemiprimeRailSide :=
  if (q * p) % 3 == 1 then .MinusTwo else .PlusTwo

def semiprimeRailLower (q p : ℕ) : ℕ :=
  match semiprimeRailSideOf q p with
  | .MinusTwo => q * p - 2
  | .PlusTwo  => q * p

/-- **`T5` Exact Finite Cofactor-Mask Local Discrepancy `J_ℓ`, Cumulative `E_k`, & Complete Cofactor Product `D(q)` (`Twin-Flicker` §§14, 16–19; `R8 Fix2`):** -/
def t5LocalDiscrepancyInt (ℓ C_before M_ℓ : ℕ) : ℤ :=
  (C_before : ℤ) - ((ℓ - 1 : ℕ) : ℤ) * (M_ℓ : ℤ)

def t5CumulativeDiscrepancyInt (B_k C_k A_k C_0 : ℕ) : ℤ :=
  (B_k : ℤ) * (C_k : ℤ) - (A_k : ℤ) * (C_0 : ℤ)

noncomputable def completeCofactorCapacityQ (q : ℕ) : ℚ :=
  ∏ ℓ ∈ (Finset.Ico 5 q).filter Nat.Prime, (((ℓ - 2 : ℕ) : ℚ) / ((ℓ - 1 : ℕ) : ℚ))

/-- **`TwinFlickerCofactorMask` (`L6` / `C2b`–`C3b` Concrete `Finset ℕ` Cofactor Occupancy `M_ℓ`):**
    Given any surviving prime-cofactor Finset `C_prev` at stage `q` and earlier prime `5 ≤ ℓ < q`,
    counts `M_ℓ = #{p ∈ C_prev | ℓ ∣ semiprimeRailLower q p ∨ ℓ ∣ (semiprimeRailLower q p + 2)}`. -/
def cofactorMaskForbiddenSet (q ℓ : ℕ) (C_prev : Finset ℕ) : Finset ℕ :=
  C_prev.filter (fun p => ℓ ∣ semiprimeRailLower q p ∨ ℓ ∣ (semiprimeRailLower q p + 2))

def cofactorMaskSurvivorSet (q ℓ : ℕ) (C_prev : Finset ℕ) : Finset ℕ :=
  C_prev \ cofactorMaskForbiddenSet q ℓ C_prev

theorem minFac_ge_five_of_wheel {m : ℕ} (hm : 2 ≤ m)
    (h_mod2 : m % 2 = 1) (h_mod3 : m % 3 = 1 ∨ m % 3 = 2) :
    5 ≤ m.minFac := by
  have hp : Nat.Prime m.minFac := Nat.minFac_prime (by linarith)
  have hd : m.minFac ∣ m := Nat.minFac_dvd m
  have hne2 : m.minFac ≠ 2 := fun h2 => by
    have := Nat.mod_eq_zero_of_dvd (h2 ▸ hd); linarith
  have hne3 : m.minFac ≠ 3 := fun h3 => by
    have := Nat.mod_eq_zero_of_dvd (h3 ▸ hd)
    rcases h_mod3 with h1 | h2 <;> linarith
  have hne4 : m.minFac ≠ 4 := fun h4 => by rw [h4] at hp; norm_num at hp
  rcases eq_or_lt_of_le hp.two_le with h2 | hg2
  · exact False.elim (hne2 h2.symm)
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hg2) with h3 | hg3
    · exact False.elim (hne3 h3.symm)
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hg3) with h4 | hg4
      · exact False.elim (hne4 h4.symm)
      · exact Nat.succ_le_of_lt hg4

theorem reciprocal_segment_reduction_proved
    (A : FlickerWaveform.WaveSegmentDefinition.ConsecutivePrimeSegmentAnchor)
    (_hp5 : 5 ≤ A.p_curr) :
    ReciprocalSegmentReduction A := by
  intro k ⟨hk1, hlo, hhi⟩ hnot_twin
  have hcop := TwinWaveFunctions.wheel_6k_pm1_coprime_2_3 hk1
  have hm_lt_p : TwinWaveFunctions.TwinMinus k < TwinWaveFunctions.TwinPlus k := by
    unfold TwinWaveFunctions.TwinMinus TwinWaveFunctions.TwinPlus
    linarith [Nat.sub_add_cancel (show 1 ≤ 6 * k by linarith)]
  have hm_ge2 : 2 ≤ TwinWaveFunctions.TwinMinus k := by
    unfold TwinWaveFunctions.TwinMinus; linarith [Nat.sub_add_cancel (show 1 ≤ 6 * k by linarith)]
  have hp_ge2 : 2 ≤ TwinWaveFunctions.TwinPlus k := by linarith
  have hnot_both : ¬ Nat.Prime (TwinWaveFunctions.TwinMinus k) ∨
      ¬ Nat.Prime (TwinWaveFunctions.TwinPlus k) := by
    by_contra h
    push Not at h
    exact hnot_twin h
  rcases hnot_both with hnm | hnp
  · set q := (TwinWaveFunctions.TwinMinus k).minFac
    have hq_pr : Nat.Prime q := Nat.minFac_prime (by linarith)
    have hq5 : 5 ≤ q := minFac_ge_five_of_wheel hm_ge2 hcop.1 (Or.inr hcop.2.2.1)
    have hm_seg : TwinWaveFunctions.TwinMinus k ∈
        FlickerWaveform.WaveSegmentDefinition.squareHorizonSegment A :=
      Finset.mem_Ico.mpr ⟨le_of_lt hlo, lt_trans hm_lt_p hhi⟩
    have hq_le : q ≤ A.p_curr :=
      FlickerWaveform.WaveSegmentDefinition.composite_in_squareHorizonSegment_minFac_le_p_curr
        A hm_seg hm_ge2 hnm
    exact ⟨q, hq5, hq_le, hq_pr, Or.inl (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd _))⟩
  · set q := (TwinWaveFunctions.TwinPlus k).minFac
    have hq_pr : Nat.Prime q := Nat.minFac_prime (by linarith)
    have hq5 : 5 ≤ q := minFac_ge_five_of_wheel hp_ge2 hcop.2.1 (Or.inl hcop.2.2.2)
    have hp_seg : TwinWaveFunctions.TwinPlus k ∈
        FlickerWaveform.WaveSegmentDefinition.squareHorizonSegment A :=
      Finset.mem_Ico.mpr ⟨le_of_lt (lt_trans hlo hm_lt_p), hhi⟩
    have hq_le : q ≤ A.p_curr :=
      FlickerWaveform.WaveSegmentDefinition.composite_in_squareHorizonSegment_minFac_le_p_curr
        A hp_seg hp_ge2 hnp
    exact ⟨q, hq5, hq_le, hq_pr, Or.inr (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd _))⟩

theorem counter_case_gap_ge_four_expands_segment
    (A : FlickerWaveform.WaveSegmentDefinition.ConsecutivePrimeSegmentAnchor)
    (h_gap_ge_four : 4 ≤ A.p_next - A.p_curr) :
    4 * (A.p_curr + A.p_next) ≤ A.p_next * A.p_next - A.p_curr * A.p_curr := by
  have hle : A.p_curr ≤ A.p_next := le_of_lt A.h_lt
  have hdiff : A.p_next * A.p_next - A.p_curr * A.p_curr =
      (A.p_next - A.p_curr) * (A.p_curr + A.p_next) := by
    have hsub := Nat.sub_add_cancel hle
    have hsq_le : A.p_curr * A.p_curr ≤ A.p_next * A.p_next := Nat.mul_le_mul hle hle
    have hmul : (A.p_next - A.p_curr) * (A.p_curr + A.p_next) + A.p_curr * A.p_curr =
        A.p_next * A.p_next := by nlinarith
    exact Nat.sub_eq_of_eq_add hmul.symm
  rw [hdiff]
  exact Nat.mul_le_mul_right (A.p_curr + A.p_next) h_gap_ge_four

private theorem sq_diff_eq_wave_sum (a : ℕ) : ∀ d : ℕ,
    (a + d + 1) * (a + d + 1) - a * a =
      (a + (a + d + 1)) + 2 * (∑ m ∈ Finset.Ioo a (a + d + 1), m)
  | 0 => by
    have hempty : Finset.Ioo a (a + 0 + 1) = ∅ := by
      ext m; simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]; intro ⟨h1, h2⟩; linarith
    rw [hempty, Finset.sum_empty]
    have hmul : (a + (a + 0 + 1)) + 2 * 0 + a * a = (a + 0 + 1) * (a + 0 + 1) := by ring
    exact Nat.sub_eq_of_eq_add hmul.symm
  | d + 1 => by
    have ih := sq_diff_eq_wave_sum a d
    have hins : Finset.Ioo a (a + (d + 1) + 1) =
        insert (a + d + 1) (Finset.Ioo a (a + d + 1)) := by
      ext m; simp only [Finset.mem_Ioo, Finset.mem_insert]
      constructor
      · rintro ⟨h1, h2⟩
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ h2) with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨h1, hlt⟩
      · rintro (rfl | ⟨h1, h2⟩) <;> constructor <;> linarith
    have hnot : a + d + 1 ∉ Finset.Ioo a (a + d + 1) := by
      simp only [Finset.mem_Ioo]; intro ⟨_, h2⟩; linarith
    rw [hins, Finset.sum_insert hnot]
    have hle1 : a * a ≤ (a + d + 1) * (a + d + 1) := Nat.mul_le_mul (by linarith) (by linarith)
    have hsub1 := Nat.sub_add_cancel hle1
    have hmul :
        (a + (a + (d + 1) + 1)) + 2 * (a + d + 1 + ∑ m ∈ Finset.Ioo a (a + d + 1), m) + a * a =
          (a + (d + 1) + 1) * (a + (d + 1) + 1) := by
      nlinarith [ih, hsub1]
    exact Nat.sub_eq_of_eq_add hmul.symm

private theorem prime_ge5_sq_mod6_eq_one {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
    (p * p) % 6 = 1 := by
  have h2 : p % 2 ≠ 0 := fun h0 => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.dvd_of_mod_eq_zero h0); linarith
  have h3 : p % 3 ≠ 0 := fun h0 => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h0); linarith
  rw [Nat.mul_mod]
  set r := p % 6
  have hr : r < 6 := Nat.mod_lt p (by norm_num)
  have h2r : r % 2 = p % 2 := Nat.mod_mod_of_dvd p ⟨3, rfl⟩
  have h3r : r % 3 = p % 3 := Nat.mod_mod_of_dvd p ⟨2, rfl⟩
  interval_cases r <;> first
    | rfl
    | exact False.elim (h2 h2r.symm)
    | exact False.elim (h3 h3r.symm)

/-- **First-Order Wave-Sum Segment Slot Identity (`Branch • Lean Twin Primes.pdf` pp. 25–28 / `LucasPullbackSquareorialBridge_v1`):** -/
theorem first_order_wave_sum_twin_slot_identity
    (A : FlickerWaveform.WaveSegmentDefinition.ConsecutivePrimeSegmentAnchor) (hp5 : 5 ≤ A.p_curr) :
    A.p_next * A.p_next - A.p_curr * A.p_curr =
      (A.p_curr + A.p_next) + 2 * (∑ m ∈ Finset.Ioo A.p_curr A.p_next, m) ∧
    6 ∣ (A.p_next * A.p_next - A.p_curr * A.p_curr) := by
  obtain ⟨d, hd⟩ : ∃ d, A.p_next = A.p_curr + d + 1 :=
    ⟨A.p_next - A.p_curr - 1, by
      have h1 : A.p_curr + 1 ≤ A.p_next := Nat.succ_le_of_lt A.h_lt
      have h2 : 1 ≤ A.p_next - A.p_curr := by linarith [Nat.sub_add_cancel (le_of_lt A.h_lt)]
      linarith [Nat.sub_add_cancel h2, Nat.sub_add_cancel (le_of_lt A.h_lt)]⟩
  refine ⟨?_, ?_⟩
  · rw [hd]; exact sq_diff_eq_wave_sum A.p_curr d
  · have h1 := prime_ge5_sq_mod6_eq_one A.h_curr_prime hp5
    have h2 := prime_ge5_sq_mod6_eq_one A.h_next_prime (le_trans hp5 (le_of_lt A.h_lt))
    have hd1 := Nat.div_add_mod (A.p_curr * A.p_curr) 6
    have hd2 := Nat.div_add_mod (A.p_next * A.p_next) 6
    rw [h1] at hd1; rw [h2] at hd2
    have hsq_le : A.p_curr * A.p_curr ≤ A.p_next * A.p_next :=
      Nat.mul_le_mul (le_of_lt A.h_lt) (le_of_lt A.h_lt)
    have hq_le : A.p_curr * A.p_curr / 6 ≤ A.p_next * A.p_next / 6 := by linarith
    refine ⟨A.p_next * A.p_next / 6 - A.p_curr * A.p_curr / 6, ?_⟩
    have hsub := Nat.sub_add_cancel hsq_le
    have hq_sub := Nat.sub_add_cancel hq_le
    nlinarith

/-- **`U8` / `T4` (`L5`, `Twin-Flicker` §§8–11): Cube-Root Semiprime-Owner Rail `y = q * p`, Unique Mod-3 Orientation & Opposite-Endpoint Dichotomy:** -/
theorem cube_root_semiprime_rail_and_unique_mod3_orientation
    {q p y z X : ℕ} (hq : Nat.Prime q) (hp : Nat.Prime p) (hq3 : 3 < q) (hqp : q ≤ p) :
    let x := semiprimeRailLower q p
    ((y ≤ X ∧ X < q ^ 3 ∧ q ∣ y ∧ q < y ∧ ∀ ℓ < q, Nat.Prime ℓ → ¬ (ℓ ∣ y)) →
      ∃! p_cof : ℕ, Nat.Prime p_cof ∧ q ≤ p_cof ∧ y = q * p_cof) ∧
    ¬ (3 ∣ x) ∧ ¬ (3 ∣ (x + 2)) ∧
    ((semiprimeRailSideOf q p = .MinusTwo → 3 ∣ (q * p + 2)) ∧
     (semiprimeRailSideOf q p = .PlusTwo → 3 ∣ (q * p - 2))) ∧
    ((2 ≤ z ∧ z ≤ X ∧ X < q ^ 3 ∧ ∀ ℓ < q, Nat.Prime ℓ → ¬ (ℓ ∣ z)) →
      Nat.Prime z ∨ ∃ q₁ q₂ : ℕ, Nat.Prime q₁ ∧ Nat.Prime q₂ ∧ q ≤ q₁ ∧ q₁ ≤ q₂ ∧ z = q₁ * q₂) := by
  dsimp only
  have hqp_ge25 : 25 ≤ q * p := by
    have hq5 : 5 ≤ q := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hq3) with rfl | hgt4
      · exfalso; norm_num at hq
      · exact Nat.succ_le_of_lt hgt4
    nlinarith
  have hqp_mod3 : (q * p) % 3 = 1 ∨ (q * p) % 3 = 2 := by
    have hnd3 : ¬ (3 ∣ q * p) := fun h3 => by
      rcases Nat.prime_three.dvd_mul.mp h3 with h3q | h3p
      · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h3q; linarith
      · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3p; linarith
    have hm3 := Nat.mod_lt (q * p) (by norm_num : 0 < 3)
    rcases eq_or_lt_of_le (Nat.zero_le ((q * p) % 3)) with h0 | hpos
    · exact False.elim (hnd3 (Nat.dvd_of_mod_eq_zero h0.symm))
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hpos) with h1 | hgt1
      · exact Or.inl h1.symm
      · exact Or.inr (le_antisymm (Nat.le_of_lt_succ hm3) (Nat.succ_le_of_lt hgt1))
  refine ⟨?_, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨hyX, hXq3, hqy, hq_lt_y, hrough⟩
    set r := y / q
    have hy_eq : y = q * r := (Nat.mul_div_cancel' hqy).symm
    have hr_gt1 : 1 < r := by nlinarith
    have hr_min_ge : q ≤ r.minFac := by
      by_contra hlt
      exact hrough r.minFac (Nat.lt_of_not_ge hlt) (Nat.minFac_prime (by linarith))
        (dvd_trans (Nat.minFac_dvd r) ⟨q, by rw [mul_comm]; exact hy_eq⟩)
    have hr_ge_q : q ≤ r := le_trans hr_min_ge (Nat.minFac_le (by linarith))
    have hr_pr : Nat.Prime r := by
      by_contra hnr
      have hsq : r.minFac ^ 2 ≤ r := Nat.minFac_sq_le_self (by linarith) hnr
      have hq3_le : q ^ 3 ≤ y := by
        calc q ^ 3 = q * q ^ 2 := by ring
          _ ≤ q * r.minFac ^ 2 := Nat.mul_le_mul_left q (Nat.pow_le_pow_left hr_min_ge 2)
          _ ≤ q * r := Nat.mul_le_mul_left q hsq
          _ = y := hy_eq.symm
      linarith
    refine ⟨r, ⟨hr_pr, hr_ge_q, hy_eq⟩, fun r' ⟨_, _, hy'⟩ => ?_⟩
    exact Nat.mul_left_cancel hq.pos (hy'.symm.trans hy_eq)
  · unfold semiprimeRailLower semiprimeRailSideOf
    rcases hqp_mod3 with h1 | h2
    · rw [h1]; simp only [beq_self_eq_true, ↓reduceIte]
      have hsub : q * p - 2 + 2 = q * p := Nat.sub_add_cancel (by linarith)
      intro hd3
      have hm := congrArg (· % 3) hsub
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd3, h1] at hm; norm_num at hm
    · rw [h2]; simp only [show (2 == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      intro hd3; have := Nat.mod_eq_zero_of_dvd hd3; linarith
  · unfold semiprimeRailLower semiprimeRailSideOf
    rcases hqp_mod3 with h1 | h2
    · rw [h1]; simp only [beq_self_eq_true, ↓reduceIte]
      rw [Nat.sub_add_cancel (by linarith)]
      intro hd3; have := Nat.mod_eq_zero_of_dvd hd3; linarith
    · rw [h2]; simp only [show (2 == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      intro hd3
      have hm := Nat.mod_eq_zero_of_dvd hd3
      rw [Nat.add_mod, h2] at hm; norm_num at hm
  · intro hside
    unfold semiprimeRailSideOf at hside
    rcases hqp_mod3 with h1 | h2
    · rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, h1]
    · rw [h2] at hside; simp at hside
  · intro hside
    unfold semiprimeRailSideOf at hside
    rcases hqp_mod3 with h1 | h2
    · rw [h1] at hside; simp at hside
    · have hsub : q * p - 2 + 2 = q * p := Nat.sub_add_cancel (by linarith)
      have hd := Nat.div_add_mod (q * p) 3
      rw [h2] at hd
      refine ⟨(q * p) / 3, by linarith⟩
  · rintro ⟨hz2, hzX, hXq3, hrough⟩
    by_cases hzp : Nat.Prime z
    · exact Or.inl hzp
    · right
      set q₁ := z.minFac
      have hq1_pr : Nat.Prime q₁ := Nat.minFac_prime (by linarith)
      have hq1_dvd : q₁ ∣ z := Nat.minFac_dvd z
      have hq1_ge : q ≤ q₁ := by
        by_contra hlt
        exact hrough q₁ (Nat.lt_of_not_ge hlt) hq1_pr hq1_dvd
      set q₂ := z / q₁
      have hz_eq : z = q₁ * q₂ := (Nat.mul_div_cancel' hq1_dvd).symm
      have hq1_sq : q₁ * q₁ ≤ z := by simpa [sq] using Nat.minFac_sq_le_self (by linarith) hzp
      have hq1_le_q2 : q₁ ≤ q₂ := by nlinarith
      have hq2_pr : Nat.Prime q₂ := by
        by_contra hnq2
        have hq2_min_ge : q ≤ q₂.minFac := by
          by_contra hlt
          exact hrough q₂.minFac (Nat.lt_of_not_ge hlt) (Nat.minFac_prime (by linarith))
            (dvd_trans (Nat.minFac_dvd q₂) ⟨q₁, by rw [mul_comm]; exact hz_eq⟩)
        have hsq2 : q₂.minFac ^ 2 ≤ q₂ := Nat.minFac_sq_le_self (by linarith) hnq2
        have hq3_le : q ^ 3 ≤ z := by
          calc q ^ 3 = q * q ^ 2 := by ring
            _ ≤ q₁ * q₂.minFac ^ 2 := Nat.mul_le_mul hq1_ge (Nat.pow_le_pow_left hq2_min_ge 2)
            _ ≤ q₁ * q₂ := Nat.mul_le_mul_left q₁ hsq2
            _ = z := hz_eq.symm
        linarith
      exact ⟨q₁, q₂, hq1_pr, hq2_pr, hq1_ge, hq1_le_q2, hz_eq⟩

private theorem unique_mul_mod_prime {ℓ q t : ℕ}
    (hℓ : Nat.Prime ℓ) (hcop : Nat.Coprime q ℓ) (ht1 : 1 ≤ t) (ht_lt : t < ℓ) :
    ∃! r : ℕ, r ∈ Finset.Ico 1 ℓ ∧ (q * r) % ℓ = t := by
  have hinj : ∀ a ∈ Finset.range ℓ, ∀ b ∈ Finset.range ℓ,
      (q * a) % ℓ = (q * b) % ℓ → a = b := by
    intro a ha b hb hmod
    have ha_lt : a < ℓ := Finset.mem_range.mp ha
    have hb_lt : b < ℓ := Finset.mem_range.mp hb
    have hdiff : ∀ x y : ℕ, x ≤ y → y < ℓ → (q * x) % ℓ = (q * y) % ℓ → x = y := by
      intro x y hxy hyℓ hm
      have hsum : q * (y - x) + q * x = q * y := by rw [← mul_add, Nat.sub_add_cancel hxy]
      have hd_prod : ℓ ∣ q * (y - x) := by
        have h1 : (q * x) % ℓ = (q * (y - x) + q * x) % ℓ := by rw [hsum, hm]
        have h2 : ((q * (y - x)) % ℓ + (q * x) % ℓ) % ℓ = (q * x) % ℓ := by
          rw [← Nat.add_mod, ← h1]
        have hlt1 : (q * (y - x)) % ℓ < ℓ := Nat.mod_lt _ hℓ.pos
        have hlt2 : (q * x) % ℓ < ℓ := Nat.mod_lt _ hℓ.pos
        by_cases hs : (q * (y - x)) % ℓ + (q * x) % ℓ < ℓ
        · rw [Nat.mod_eq_of_lt hs] at h2; exact Nat.dvd_of_mod_eq_zero (by linarith)
        · have hge := Nat.le_of_not_gt hs
          have hsub_lt : (q * (y - x)) % ℓ + (q * x) % ℓ - ℓ < ℓ := by
            linarith [Nat.sub_add_cancel hge]
          rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub_lt] at h2
          linarith [Nat.sub_add_cancel hge]
      have hd_yx : ℓ ∣ y - x := hcop.symm.dvd_of_dvd_mul_left hd_prod
      have hyx_lt : y - x < ℓ := lt_of_le_of_lt (Nat.sub_le y x) hyℓ
      have hyx0 : y - x = 0 := by
        rcases eq_or_lt_of_le (Nat.zero_le (y - x)) with h0 | hpos
        · exact h0.symm
        · exfalso; linarith [Nat.le_of_dvd hpos hd_yx]
      linarith [Nat.sub_add_cancel hxy]
    rcases le_total a b with hle | hge
    · exact hdiff a b hle hb_lt hmod
    · exact (hdiff b a hge ha_lt hmod.symm).symm
  have himg : (Finset.range ℓ).image (fun r => (q * r) % ℓ) = Finset.range ℓ := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro y hy; obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_range.mpr (Nat.mod_lt _ hℓ.pos)
    · rw [Finset.card_image_of_injOn (fun a ha b hb h =>
        hinj a (Finset.mem_coe.mp ha) b (Finset.mem_coe.mp hb) h)]
  have ht_mem : t ∈ (Finset.range ℓ).image (fun r => (q * r) % ℓ) := by
    rw [himg]; exact Finset.mem_range.mpr ht_lt
  obtain ⟨r, hr_rng, hr_eq⟩ := Finset.mem_image.mp ht_mem
  have hr_ne0 : r ≠ 0 := fun h0 => by rw [h0, mul_zero, Nat.zero_mod] at hr_eq; linarith
  refine ⟨r, ⟨Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero hr_ne0, Finset.mem_range.mp hr_rng⟩, hr_eq⟩, ?_⟩
  rintro r' ⟨hr'_ico, hr'_eq⟩
  exact hinj r' (Finset.mem_range.mpr (Finset.mem_Ico.mp hr'_ico).2) r hr_rng (hr'_eq.trans hr_eq.symm)

/-- **`U9` (`L6`, `Twin-Flicker` §13, `C4` Inverse Phase): Single Forbidden Nonzero Cofactor Residue `p ≡ ±2q⁻¹ (mod ℓ)` per Earlier Prime `5 ≤ ℓ < q`:** -/
theorem earlier_prime_single_forbidden_cofactor_residue
    {ℓ q : ℕ} (hℓ : Nat.Prime ℓ) (hq : Nat.Prime q) (hℓ5 : 5 ≤ ℓ) (hℓq : ℓ < q) :
    Nat.Coprime q ℓ ∧
    (∃! r_minus : ℕ, r_minus ∈ Finset.Ico 1 ℓ ∧
      ∀ p : ℕ, 1 ≤ p → (ℓ ∣ (q * p - 2) ↔ p % ℓ = r_minus)) ∧
    (∃! r_plus : ℕ, r_plus ∈ Finset.Ico 1 ℓ ∧
      ∀ p : ℕ, (ℓ ∣ (q * p + 2) ↔ p % ℓ = r_plus)) ∧
    ((Finset.Ico 1 ℓ).card - 1 = ℓ - 2) := by
  have hcop : Nat.Coprime q ℓ := (Nat.coprime_primes hq hℓ).mpr (Nat.ne_of_gt hℓq)
  obtain ⟨r_m, ⟨hrm_ico, hrm_eq⟩, hrm_uniq⟩ :=
    unique_mul_mod_prime hℓ hcop (by norm_num : 1 ≤ 2) (by linarith : 2 < ℓ)
  obtain ⟨r_p, ⟨hrp_ico, hrp_eq⟩, hrp_uniq⟩ :=
    unique_mul_mod_prime hℓ hcop (by linarith [Nat.sub_add_cancel (show 2 ≤ ℓ by linarith)] : 1 ≤ ℓ - 2)
      (Nat.sub_lt hℓ.pos (by norm_num))
  have hmod_iff_eq : ∀ (r t p : ℕ), r ∈ Finset.Ico 1 ℓ → (q * r) % ℓ = t → 1 ≤ t → t < ℓ →
      ((q * p) % ℓ = t ↔ p % ℓ = r) := by
    intro r t p hr_ico hr_eq ht1 ht_lt
    constructor
    · intro hqp
      have hp_mod_lt : p % ℓ < ℓ := Nat.mod_lt p hℓ.pos
      have hqp_rem : (q * (p % ℓ)) % ℓ = t := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]; exact hqp
      have hp_ne0 : p % ℓ ≠ 0 := fun h0 => by rw [h0, mul_zero, Nat.zero_mod] at hqp_rem; linarith
      obtain ⟨r0, _, huniq0⟩ := unique_mul_mod_prime hℓ hcop ht1 ht_lt
      have h1 := huniq0 (p % ℓ) ⟨Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero hp_ne0, hp_mod_lt⟩, hqp_rem⟩
      have h2 := huniq0 r ⟨hr_ico, hr_eq⟩
      exact h1.trans h2.symm
    · intro hp_eq
      rw [Nat.mul_mod, hp_eq, Nat.mod_mul_mod]
      exact hr_eq
  refine ⟨hcop, ?_, ?_, ?_⟩
  · refine ⟨r_m, ⟨hrm_ico, fun p hp1 => ?_⟩, ?_⟩
    · have hqp2 : 2 ≤ q * p := by nlinarith
      have hsub : q * p - 2 + 2 = q * p := Nat.sub_add_cancel hqp2
      have hdvd_iff : ℓ ∣ (q * p - 2) ↔ (q * p) % ℓ = 2 := by
        constructor
        · intro hd
          rw [← hsub, Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, zero_add, Nat.mod_mod,
            Nat.mod_eq_of_lt (by linarith : 2 < ℓ)]
        · intro hm
          have hdiv := Nat.div_add_mod (q * p) ℓ
          rw [hm] at hdiv
          refine ⟨(q * p) / ℓ, by linarith⟩
      rw [hdvd_iff]
      exact hmod_iff_eq r_m 2 p hrm_ico hrm_eq (by norm_num) (by linarith)
    · rintro r' ⟨hr'_ico, hr'_spec⟩
      obtain ⟨hr'1, hr'lt⟩ := Finset.mem_Ico.mp hr'_ico
      have h1 := (hr'_spec r' hr'1).mpr (Nat.mod_eq_of_lt hr'lt)
      have hqp2 : 2 ≤ q * r' := by nlinarith
      have hsub : q * r' - 2 + 2 = q * r' := Nat.sub_add_cancel hqp2
      have hm2 : (q * r') % ℓ = 2 := by
        rw [← hsub, Nat.add_mod, Nat.mod_eq_zero_of_dvd h1, zero_add, Nat.mod_mod,
          Nat.mod_eq_of_lt (by linarith : 2 < ℓ)]
      exact hrm_uniq r' ⟨hr'_ico, hm2⟩
  · refine ⟨r_p, ⟨hrp_ico, fun p => ?_⟩, ?_⟩
    · have hdvd_iff : ℓ ∣ (q * p + 2) ↔ (q * p) % ℓ = ℓ - 2 := by
        constructor
        · intro hd
          have hm0 : ((q * p) % ℓ + 2) % ℓ = 0 := by
            rw [← Nat.mod_eq_of_lt (by linarith : 2 < ℓ), ← Nat.add_mod]
            exact Nat.mod_eq_zero_of_dvd hd
          have hlt : (q * p) % ℓ < ℓ := Nat.mod_lt _ hℓ.pos
          by_cases hs : (q * p) % ℓ + 2 < ℓ
          · rw [Nat.mod_eq_of_lt hs] at hm0; exact False.elim (Nat.succ_ne_zero _ hm0)
          · have hge := Nat.le_of_not_gt hs
            have hsub_lt : (q * p) % ℓ + 2 - ℓ < ℓ := by linarith [Nat.sub_add_cancel hge]
            rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub_lt] at hm0
            have heq : (q * p) % ℓ + 2 = ℓ := by linarith [Nat.sub_add_cancel hge]
            exact (Nat.sub_eq_of_eq_add heq.symm).symm
        · intro hm
          rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hm, Nat.mod_eq_of_lt (by linarith : 2 < ℓ),
            Nat.sub_add_cancel (by linarith : 2 ≤ ℓ), Nat.mod_self]
      rw [hdvd_iff]
      exact hmod_iff_eq r_p (ℓ - 2) p hrp_ico hrp_eq
        (by linarith [Nat.sub_add_cancel (show 2 ≤ ℓ by linarith)]) (Nat.sub_lt hℓ.pos (by norm_num))
    · rintro r' ⟨hr'_ico, hr'_spec⟩
      obtain ⟨_, hr'lt⟩ := Finset.mem_Ico.mp hr'_ico
      have h1 := (hr'_spec r').mpr (Nat.mod_eq_of_lt hr'lt)
      have hm0 : ((q * r') % ℓ + 2) % ℓ = 0 := by
        rw [← Nat.mod_eq_of_lt (by linarith : 2 < ℓ), ← Nat.add_mod]
        exact Nat.mod_eq_zero_of_dvd h1
      have hlt : (q * r') % ℓ < ℓ := Nat.mod_lt _ hℓ.pos
      have hm2 : (q * r') % ℓ = ℓ - 2 := by
        by_cases hs : (q * r') % ℓ + 2 < ℓ
        · rw [Nat.mod_eq_of_lt hs] at hm0; exact False.elim (Nat.succ_ne_zero _ hm0)
        · have hge := Nat.le_of_not_gt hs
          have hsub_lt : (q * r') % ℓ + 2 - ℓ < ℓ := by linarith [Nat.sub_add_cancel hge]
          rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub_lt] at hm0
          have heq : (q * r') % ℓ + 2 = ℓ := by linarith [Nat.sub_add_cancel hge]
          exact (Nat.sub_eq_of_eq_add heq.symm).symm
      exact hrp_uniq r' ⟨hr'_ico, hm2⟩
  · rw [Nat.card_Ico, Nat.sub_sub]

/-- **`U10` / `T5` (`L6`, `R8 Fix2` `t5_signed_local` & `t5_cumulative_stage`, `Twin-Flicker` §§16–19): Exact `J_ℓ` / `E_k` Recurrences & `ℚ` Flicker Split:** -/
theorem t5_signed_local_cumulative_and_flicker_decomposition
    {ℓ C_before C_after M_ℓ B_old A_old C_0 S_q q R_q C_q : ℕ}
    (h_mask : C_after + M_ℓ = C_before) (hℓ2 : 2 ≤ ℓ) :
    ((ℓ - 1 : ℕ) : ℤ) * (C_after : ℤ) - ((ℓ - 2 : ℕ) : ℤ) * (C_before : ℤ) =
      t5LocalDiscrepancyInt ℓ C_before M_ℓ ∧
    t5CumulativeDiscrepancyInt ((ℓ - 1) * B_old) C_after ((ℓ - 2) * A_old) C_0 =
      ((ℓ - 2 : ℕ) : ℤ) * t5CumulativeDiscrepancyInt B_old C_before A_old C_0 +
      (B_old : ℤ) * t5LocalDiscrepancyInt ℓ C_before M_ℓ ∧
    2 * (S_q : ℚ) - (q : ℚ) * (R_q : ℚ) =
      (2 * (S_q : ℚ) - (q : ℚ) * (C_q : ℚ) * completeCofactorCapacityQ q) -
      (q : ℚ) * ((R_q : ℚ) - (C_q : ℚ) * completeCofactorCapacityQ q) := by
  have hm_z : (C_after : ℤ) + (M_ℓ : ℤ) = (C_before : ℤ) := by exact_mod_cast h_mask
  have hℓ1_z : ((ℓ - 1 : ℕ) : ℤ) = (ℓ : ℤ) - 1 := Nat.cast_sub (by linarith)
  have hℓ2_z : ((ℓ - 2 : ℕ) : ℤ) = (ℓ : ℤ) - 2 := Nat.cast_sub hℓ2
  refine ⟨?_, ?_, by ring⟩
  · unfold t5LocalDiscrepancyInt
    rw [hℓ1_z, hℓ2_z, ← hm_z]; ring
  · unfold t5CumulativeDiscrepancyInt t5LocalDiscrepancyInt
    push_cast
    rw [hℓ1_z, hℓ2_z, ← hm_z]; ring

/-- **Concrete `Finset ℕ` `TwinFlickerCofactorMask` Partition & Local `J_ℓ` Realization (`Path B` Gate `L6`):** -/
theorem cofactorMask_finset_partition_and_local_J (q ℓ : ℕ) (C_prev : Finset ℕ) (hℓ2 : 2 ≤ ℓ) :
    let M_set := cofactorMaskForbiddenSet q ℓ C_prev
    let C_next := cofactorMaskSurvivorSet q ℓ C_prev
    C_next.card + M_set.card = C_prev.card ∧
    ((ℓ - 1 : ℕ) : ℤ) * (C_next.card : ℤ) - ((ℓ - 2 : ℕ) : ℤ) * (C_prev.card : ℤ) =
      t5LocalDiscrepancyInt ℓ C_prev.card M_set.card := by
  dsimp only
  have hsub : cofactorMaskForbiddenSet q ℓ C_prev ⊆ C_prev := Finset.filter_subset _ C_prev
  have hdisj : Disjoint (cofactorMaskSurvivorSet q ℓ C_prev) (cofactorMaskForbiddenSet q ℓ C_prev) :=
    disjoint_sdiff_self_left
  have hunion : cofactorMaskSurvivorSet q ℓ C_prev ∪ cofactorMaskForbiddenSet q ℓ C_prev = C_prev :=
    Finset.sdiff_union_of_subset hsub
  have hcard : (cofactorMaskSurvivorSet q ℓ C_prev).card +
      (cofactorMaskForbiddenSet q ℓ C_prev).card = C_prev.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  exact ⟨hcard, (t5_signed_local_cumulative_and_flicker_decomposition
    (B_old := 0) (A_old := 0) (C_0 := 0) (S_q := 0) (q := 0) (R_q := 0) (C_q := 0) hcard hℓ2).1⟩

/-- **`U5` (`L7`): Next-Prime Factorial Proper First-Owner & Prime-Successor `Γ` Conservation:** -/
theorem nextPrime_factorial_proper_first_owner_and_successor_gamma
    {N q j u : ℕ} (_hN3 : 3 ≤ N)
    (hq_next : PrimePulseGenerator.FactorialPrimorialGeneratorSource.IsNextPrimeAboveCutoff N q) :
    let A := Nat.factorial N
    (Nat.Coprime (j * A + u) A → q ∣ (j * A + u) → q < j * A + u → (j * A + u).minFac = q) ∧
    (Nat.Prime (N + 1) →
      Nat.factorial (N + 1) / PrimePulseGenerator.FactorialPrimorialGeneratorSource.primorialUpTo (N + 1) =
      Nat.factorial N / PrimePulseGenerator.FactorialPrimorialGeneratorSource.primorialUpTo N) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · intro hcop hqdvd hq_lt
    set n := j * Nat.factorial N + u with hn_def
    have hm_pr : Nat.Prime n.minFac := Nat.minFac_prime (by linarith [hq_next.1.two_le])
    have hm_le_q : n.minFac ≤ q := Nat.minFac_le_of_dvd hq_next.1.two_le hqdvd
    have hgt_N : N < n.minFac := by
      by_contra hle
      have hd_fac : n.minFac ∣ Nat.factorial N := Nat.dvd_factorial hm_pr.pos (Nat.le_of_not_gt hle)
      exact hm_pr.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.minFac_dvd n) hd_fac)
    rcases eq_or_lt_of_le hm_le_q with heq | hlt
    · exact heq
    · exact False.elim (hq_next.2.2 n.minFac hgt_N hlt hm_pr)
  · intro hp_succ
    have hnot : N + 1 ∉ PrimePulseGenerator.FactorialPrimorialGeneratorSource.derivedGeneratorFinset N := fun h => by
      have := (PrimePulseGenerator.FactorialPrimorialGeneratorSource.mem_derivedGeneratorFinset_iff_prime.mp h).1
      linarith
    have hdg : PrimePulseGenerator.FactorialPrimorialGeneratorSource.derivedGeneratorFinset (N + 1) =
        insert (N + 1) (PrimePulseGenerator.FactorialPrimorialGeneratorSource.derivedGeneratorFinset N) := by
      ext x
      simp only [Finset.mem_insert,
        PrimePulseGenerator.FactorialPrimorialGeneratorSource.mem_derivedGeneratorFinset_iff_prime]
      constructor
      · rintro ⟨hxle, hxp⟩
        rcases eq_or_lt_of_le hxle with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨Nat.le_of_lt_succ hlt, hxp⟩
      · rintro (rfl | ⟨hxn, hxp⟩)
        · exact ⟨le_rfl, hp_succ⟩
        · exact ⟨Nat.le_succ_of_le hxn, hxp⟩
    have hprim : PrimePulseGenerator.FactorialPrimorialGeneratorSource.primorialUpTo (N + 1) =
        (N + 1) * PrimePulseGenerator.FactorialPrimorialGeneratorSource.primorialUpTo N := by
      unfold PrimePulseGenerator.FactorialPrimorialGeneratorSource.primorialUpTo
      rw [hdg, Finset.prod_insert hnot]
    rw [Nat.factorial_succ, hprim, Nat.mul_div_mul_left _ _ (Nat.succ_pos N)]

end
end ExactFlickerTheorem.TwinPrimes.TwinReciprocalSegmentReduction

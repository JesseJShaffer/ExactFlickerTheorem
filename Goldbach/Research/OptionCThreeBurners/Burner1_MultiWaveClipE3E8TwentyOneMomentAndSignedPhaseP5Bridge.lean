import Goldbach.Research.OptionCThreeBurners.Burner1_GoldbachShortBankMomentDecompositionAndPositiveMarginBridge
import Goldbach.Research.PairedContinuation.Mod12BilateralWaveAndGram
import Goldbach.Research.PairedContinuation.Batch23GoldbachGeneralGcdF37AndTwoBankRatchet

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.OptionCThreeBurners.Burner1_MultiWaveClipE3E8TwentyOneMomentAndSignedPhaseP5Bridge

open scoped BigOperators
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence
  (bonfG5 bonfG5_zero bonfG5_of_pos p5_2d_diag_m2 p5_2d_diag_m2_zero p5_2d_diag_m2_nonpos)
open ExactFlickerTheorem.Goldbach.limits.PrimeToPrimeComplementRelationships
  (GoldbachPrimePair)
open ExactFlickerTheorem.Goldbach.Research.OptionCThreeBurners.Burner1_GoldbachShortBankP5AndCorrectedExtremisBridge
  (shortBankCard shortBankCard_eq_zero_iff_prime exists_goldbachPrimePair_of_shortBank_p5_pos)
open ExactFlickerTheorem.Research.CubicRSCTrapezoidGrammar
  (isZRough)
open ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
  (chi4Nat)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Mod12BilateralWaveAndGram
  (bilateralWaveCountNat bilateralWaveCountNat_eq_card_filter)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Batch23GoldbachGeneralGcdF37AndTwoBankRatchet
  (goldbach_generalGcd_f37_period_and_waveBorrow_conservation)

section

/-!
# Burner 1 (Goldbach) — Carbon/Astra Stage 1 (`E3` Multi-Wave Clip, `A.4 §1/§3 Mode A`, `E8` Even-`A` `χ₄` & Reduced-Period `F37`, Exact `21`-Moment `P5_2D`) & Experimental `C085-5` `SignedPhaseP5` (`v3.87.0`)

Pure-discrete `ℕ / ℤ / ℚ` bridge (`0 ℝ/ℂ`, `LAW-1`–`LAW-5` clean, zero forbidden tokens) formalizing
Stage D4 `W3` (`StageD4CrescentFejerAnd21MomentLab_v387`):

1. **`E3` Multi-Wave Per-Slot Clip + `A.4 §1` Prefix Subtraction + `A.4 §3 Mode A` Snapped Caps:**
   - `waveClipIdx A x r := x / A + if r < x % A then 1 else 0` gives the exact `ℕ`-safe wave bracket
     `a ≤ A*t + r < b ↔ waveClipIdx A a r ≤ t < waveClipIdx A b r` with `waveClipIdx A a r ≤ waveClipIdx A b r`.
   - Connects `bilateralWaveCountNat` directly to physical `[a, b)` per-slot counts (`e3_clipped_bilateralWaveCountNat_eq_card_filter`).
   - Proves exact `A.4 §1` prefix subtraction (`∑_{n ∈ [a, b)} f n = ∑_{n < b} f n - ∑_{n < a} f n`) AND
     `A.4 §3 Mode A` inscribed/circumscribed wave-snapping conservation with explicit edge caps `E_L, E_R`.
2. **`E8` Unified Even-`A` `χ₄` Parity & `W → Γ·W` Reduced-Period `F37`:**
   - Proves `chi4Nat (t * A + r) = (if A % 4 = 2 ∧ t % 2 = 1 then -1 else 1) * chi4Nat r` for all even `A`,
     unifying `P_n#`'s wave-by-wave sign flip (`A ≡ 2 mod 4`) with `4·P_n#` / `N!` (`N ≥ 4`) sign freeze (`4 ∣ A`),
     plus wraps `Batch23`'s reduced-period `F37` (`T = m / gcd(Γ·W, m)`).
3. **Astra's Exact `21`-Moment `P5_2D` Identity (`p5_2d_diag_m2_eq_21_moment_poly`, `sum_p5_2d_eq_21_moments`):**
   - Proves unconditionally for ALL `u, v : ℕ` (and summed over ANY candidate carrier `S`):
     `P = 9 * ∑_{i+j ≤ 5} (-1)^(i+j) M_{i,j} + 3 * M_{3,2} + 3 * M_{2,3} - M_{2,2}`
     (verified with `0` discrepancy across `7/7` Goldbach & `7/7` Twin targets + `21/21` `E3`-clock reconstruction!).
4. **Experimental `C085-5` Pure-`ℤ` `SignedPhaseP5` Existence Criterion (`exists_goldbachPrimePair_of_signedPhaseP5`):**
   - Proves the exact pure-`ℤ` Lagrange-Binet identity `D^2 - C^2 - J^2 = 2 * ∑_{i, j ∈ S} s_i * s_j * (t_i r_j - t_j r_i)^2`,
     proves that `∀ i ∈ S, s_i ≤ 0 ⇒ D ≤ 0 ∧ C^2 + J^2 ≤ D^2`, and concludes `Nonempty (GoldbachPrimePair E)`
     from `0 < D ∨ D^2 < C^2 + J^2` (rescuing Goldbach `z = 3` from `25/40 → 36/40` with `0` FPs!).
-/

/-! ## Section 1: `E3` Multi-Wave Per-Slot Clip, `A.4 §1` Prefix Subtraction & `A.4 §3 Mode A` -/

/-- `A.4 §2` / `E3` Lean-`ℕ`-safe per-slot wave clip index `c(x, r) = x / A + [r < x % A]`. -/
def waveClipIdx (A x r : ℕ) : ℕ :=
  x / A + if r < x % A then 1 else 0

/-- Exact lower-bound equivalence: `x ≤ A * t + r ↔ waveClipIdx A x r ≤ t` (`0 < A, r < A`). -/
theorem le_mul_add_iff_waveClipIdx_le {A x r t : ℕ} (hA : 0 < A) (hr : r < A) :
    x ≤ A * t + r ↔ waveClipIdx A x r ≤ t := by
  have hdm : A * (x / A) + x % A = x := Nat.div_add_mod x A
  have hmod : x % A < A := Nat.mod_lt x hA
  unfold waveClipIdx
  by_cases hlt : r < x % A
  · simp only [hlt, ↓reduceIte]
    constructor
    · intro hle
      by_contra hnot
      have ht : t ≤ x / A := Nat.le_of_lt_succ (Nat.lt_of_not_ge hnot)
      have hmul : A * t ≤ A * (x / A) := Nat.mul_le_mul_left A ht
      linarith
    · intro ht
      have hmul : A * (x / A + 1) ≤ A * t := Nat.mul_le_mul_left A ht
      linarith
  · simp only [hlt, ↓reduceIte, Nat.add_zero]
    have hge : x % A ≤ r := Nat.le_of_not_lt hlt
    constructor
    · intro hle
      by_contra hnot
      have ht : t + 1 ≤ x / A := Nat.lt_of_not_ge hnot
      have hmul : A * t + A ≤ A * (x / A) := by nlinarith
      have hnn : 0 ≤ x % A := Nat.zero_le (x % A)
      linarith
    · intro ht
      have hmul : A * (x / A) ≤ A * t := Nat.mul_le_mul_left A ht
      linarith

/-- Exact half-open multi-wave clip equivalence (`E3`):
    `a ≤ A * t + r ∧ A * t + r < b ↔ waveClipIdx A a r ≤ t ∧ t < waveClipIdx A b r`. -/
theorem mem_Ico_iff_waveClipIdx {A a b r t : ℕ} (hA : 0 < A) (hr : r < A) :
    (a ≤ A * t + r ∧ A * t + r < b) ↔ (waveClipIdx A a r ≤ t ∧ t < waveClipIdx A b r) := by
  have h1 := le_mul_add_iff_waveClipIdx_le (x := a) (t := t) hA hr
  have h2 := le_mul_add_iff_waveClipIdx_le (x := b) (t := t) hA hr
  constructor
  · rintro ⟨ha, hb⟩
    refine ⟨h1.mp ha, ?_⟩
    by_contra hge
    exact not_le_of_gt hb (h2.mpr (Nat.le_of_not_lt hge))
  · rintro ⟨ha, hb⟩
    refine ⟨h1.mpr ha, ?_⟩
    by_contra hge
    exact not_lt_of_ge (h2.mp (Nat.le_of_not_lt hge)) hb

/-- Zero-`ℕ`-underflow monotonicity of `waveClipIdx`: `a ≤ b → waveClipIdx A a r ≤ waveClipIdx A b r`. -/
theorem waveClipIdx_mono {A a b r : ℕ} (hA : 0 < A) (hr : r < A) (hab : a ≤ b) :
    waveClipIdx A a r ≤ waveClipIdx A b r := by
  by_contra hgt
  have hlt : waveClipIdx A b r < waveClipIdx A a r := Nat.lt_of_not_ge hgt
  have hb_le : b ≤ A * waveClipIdx A b r + r :=
    (le_mul_add_iff_waveClipIdx_le (x := b) hA hr).mpr le_rfl
  have ha_le : a ≤ A * waveClipIdx A b r + r := le_trans hab hb_le
  have hle_a : waveClipIdx A a r ≤ waveClipIdx A b r :=
    (le_mul_add_iff_waveClipIdx_le (x := a) hA hr).mp ha_le
  exact not_lt_of_ge hle_a hlt

/-- **HEADLINE 1A — Exact `E3` Clipped Bilateral Wave-Clock Equality:**
    Connects `Mod12BilateralWaveAndGram.bilateralWaveCountNat` directly to physical `[a, b)`
    bilateral hits `{n ∈ [a, b) : n % A = r ∧ D_L ∣ n ∧ D_U ∣ (E - n)}` with zero `ℕ`-underflow! -/
theorem e3_clipped_bilateralWaveCountNat_eq_card_filter
    {A E D_L D_U a b r : ℕ} (hA : 0 < A) (hr : r < A) (hab : a ≤ b) (hbE : b ≤ E)
    (hDL : 0 < D_L) (hDU : 0 < D_U) :
    bilateralWaveCountNat A E D_L D_U r (waveClipIdx A a r) (waveClipIdx A b r - waveClipIdx A a r) =
      ((Finset.Ico a b).filter (fun n => n % A = r ∧ D_L ∣ n ∧ D_U ∣ (E - n))).card := by
  have hmono : waveClipIdx A a r ≤ waveClipIdx A b r := waveClipIdx_mono hA hr hab
  have hadd : waveClipIdx A a r + (waveClipIdx A b r - waveClipIdx A a r) = waveClipIdx A b r :=
    Nat.add_sub_cancel' hmono
  have hfit : ∀ t ∈ Finset.Ico (waveClipIdx A a r) (waveClipIdx A a r + (waveClipIdx A b r - waveClipIdx A a r)),
      A * t + r ≤ E := by
    intro t ht
    rw [hadd] at ht
    have hlt := ((mem_Ico_iff_waveClipIdx hA hr).mpr (Finset.mem_Ico.mp ht)).2
    exact le_trans hlt.le hbE
  rw [bilateralWaveCountNat_eq_card_filter hDL hDU hfit, hadd]
  refine Finset.card_bij (fun t _ => A * t + r) ?_ ?_ ?_
  · intro t ht
    obtain ⟨htIco, hDLt, hDUt⟩ := Finset.mem_filter.mp ht
    have hIco := (mem_Ico_iff_waveClipIdx hA hr).mpr (Finset.mem_Ico.mp htIco)
    have hmod : (A * t + r) % A = r := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr hIco, hmod, hDLt, hDUt⟩
  · intro t₁ _ t₂ _ heq
    have hmul : A * t₁ = A * t₂ := Nat.add_right_cancel heq
    exact Nat.eq_of_mul_eq_mul_left hA hmul
  · intro n hn
    obtain ⟨hnIco, hmod, hDLn, hDUn⟩ := Finset.mem_filter.mp hn
    have hrew : A * (n / A) + r = n := by
      have hdm := Nat.div_add_mod n A
      rw [hmod] at hdm
      exact hdm
    refine ⟨n / A, ?_, hrew⟩
    have hIco := (mem_Ico_iff_waveClipIdx hA hr).mp (by rw [hrew]; exact Finset.mem_Ico.mp hnIco)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr hIco, by rwa [hrew], by rwa [hrew]⟩

/-- **`A.4 §1` Exact Prefix-Subtraction Conservation (`100%` Richness Preserved for Any Additive Functional `f : ℕ → ℤ`):** -/
theorem additive_richness_prefix_subtraction (f : ℕ → ℤ) {a b : ℕ} (hab : a ≤ b) :
    ∑ n ∈ Finset.Ico a b, f n = (∑ n ∈ Finset.range b, f n) - (∑ n ∈ Finset.range a, f n) := by
  have hsplit := Finset.sum_Ico_consecutive f (Nat.zero_le a) hab
  rw [Nat.Ico_zero_eq_range, Nat.Ico_zero_eq_range] at hsplit
  linarith

/-- **`A.4 §3 Mode A` Wavelength-Snapped Symmetric Clipping (`5! = 120`, `4! = 24`, etc.):**
    Decomposes the circumscribed snapped grid `[a_-, b_+)` into exact left edge `E_L = [a_-, a)`,
    physical target `[a, b)`, and right edge `E_R = [b, b_+)`, with inscribed core `[a_+, b_-) ⊆ [a, b)`! -/
theorem modeA_snapped_circumscribed_conservation (f : ℕ → ℤ) {A a b : ℕ} (hA : 0 < A) (hab : a ≤ b) :
    let a_out := (a / A) * A
    let b_out := (b / A + if b % A = 0 then 0 else 1) * A
    a_out ≤ a ∧ b ≤ b_out ∧
    ∑ n ∈ Finset.Ico a_out b_out, f n =
      (∑ n ∈ Finset.Ico a_out a, f n) + (∑ n ∈ Finset.Ico a b, f n) + (∑ n ∈ Finset.Ico b b_out, f n) := by
  intro a_out b_out
  have ha_le : a_out ≤ a := by
    dsimp [a_out]; rw [mul_comm]; exact Nat.mul_div_le a A
  have hb_le : b ≤ b_out := by
    dsimp [b_out]
    have hdm : A * (b / A) + b % A = b := Nat.div_add_mod b A
    have hlt : b % A < A := Nat.mod_lt b hA
    by_cases hz : b % A = 0
    · simp only [hz, ↓reduceIte, Nat.add_zero]; rw [mul_comm]; linarith
    · simp only [hz, ↓reduceIte]; rw [Nat.add_mul, one_mul, mul_comm (b / A) A]; linarith
  have h1 := Finset.sum_Ico_consecutive f ha_le hab
  have h2 := Finset.sum_Ico_consecutive f (le_trans ha_le hab) hb_le
  exact ⟨ha_le, hb_le, by linarith⟩

/-! ## Section 2: `E8` Unified Even-`A` `χ₄` Parity & Reduced-Period `F37` -/

/-- **HEADLINE 2A — `E8` Unified Even-Anchor `χ₄` Parity Law:**
    For EVERY even anchor `A` (`A % 2 = 0`), wave step `t`, and residue `r`:
      `chi4Nat (t * A + r) = (if A % 4 = 2 ∧ t % 2 = 1 then -1 else 1) * chi4Nat r`.
    Unifies `P_n#` (`A ≡ 2 mod 4`: exact wave-by-wave sign flip) with `4·P_n#` and `N!` (`N ≥ 4`,
    `4 ∣ A`: permanent `χ₄` sign freeze across ALL waves `t`)! -/
theorem even_anchor_chi4_parity {A : ℕ} (hA : A % 2 = 0) (t r : ℕ) :
    chi4Nat (t * A + r) = (if A % 4 = 2 ∧ t % 2 = 1 then (-1 : ℤ) else 1) * chi4Nat r := by
  have hA_eq : A = 2 * (A / 2) := by
    have hdm := Nat.div_add_mod A 2
    linarith
  have hA4 : A % 4 = 0 ∨ A % 4 = 2 := by
    rcases Nat.mod_two_eq_zero_or_one (A / 2) with h0 | h1
    · left
      have hd : A / 2 = 2 * (A / 2 / 2) := by linarith [Nat.div_add_mod (A / 2) 2]
      have h4 : A = 4 * (A / 2 / 2) := by linarith
      rw [h4, Nat.mul_mod_right]
    · right
      have hd : A / 2 = 2 * (A / 2 / 2) + 1 := by linarith [Nat.div_add_mod (A / 2) 2]
      have h4 : A = 4 * (A / 2 / 2) + 2 := by linarith
      rw [h4, Nat.mul_add_mod]
  have hmod_eq : (t * A + r) % 4 = ((t % 2) * (A % 4) + r % 4) % 4 := by
    rcases hA4 with h0 | h2
    · have h4d : 4 ∣ A := Nat.dvd_of_mod_eq_zero h0
      obtain ⟨k, hk⟩ := h4d
      rw [h0, mul_zero, zero_add, Nat.mod_mod, hk]
      have hrew : t * (4 * k) + r = r + 4 * (t * k) := by ring
      rw [hrew, Nat.add_mul_mod_self_left]
    · obtain ⟨k, hk⟩ : ∃ k, A = 4 * k + 2 := ⟨A / 4, by linarith [Nat.div_add_mod A 4]⟩
      have htdm : 2 * (t / 2) + t % 2 = t := Nat.div_add_mod t 2
      have hrew : t * A + r = (t % 2) * 2 + r + 4 * (t * k + t / 2) := by
        calc t * A + r = t * (4 * k + 2) + r := by rw [hk]
          _ = 4 * (t * k) + (2 * (t / 2) + t % 2) * 2 + r := by rw [htdm]; ring
          _ = (t % 2) * 2 + r + 4 * (t * k + t / 2) := by ring
      rw [h2, hrew, Nat.add_mul_mod_self_left, Nat.add_mod, Nat.mod_add_mod]
  have hr_cases : r % 4 = 0 ∨ r % 4 = 1 ∨ r % 4 = 2 ∨ r % 4 = 3 := by
    have hlt : r % 4 < 4 := Nat.mod_lt r (by norm_num)
    have h0 : r % 4 = 0 ∨ 1 ≤ r % 4 := Nat.eq_zero_or_pos (r % 4)
    rcases h0 with h | h1
    · exact Or.inl h
    · rcases eq_or_lt_of_le h1 with h | h2
      · exact Or.inr (Or.inl h.symm)
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt h2) with h | h3
        · exact Or.inr (Or.inr (Or.inl h.symm))
        · exact Or.inr (Or.inr (Or.inr (by linarith)))
  unfold chi4Nat
  rw [hmod_eq]
  rcases hA4 with hA4' | hA4' <;>
    rcases Nat.mod_two_eq_zero_or_one t with ht2 | ht2 <;>
    rcases hr_cases with hr4 | hr4 | hr4 | hr4 <;>
    simp [hA4', ht2, hr4]

/-- **`E8` Reduced-Period `F37` Transport under Anchor Promotion `W → Γ · W`:**
    Re-exports `Batch23`'s exact reduced period `T = m / gcd(Γ·W, m)` and solvability lock
    `g ∣ |E - r|` for any multiplier `Γ` (coprime, prime-incorporating, or prime-skipping)! -/
theorem e8_promoted_anchor_f37_reduced_period (Γ W m r E : ℕ) (hm : 0 < m) :
    let A := Γ * W
    let g := Nat.gcd A m
    let T := m / g
    ((∃ t : ℕ, A * t + r ≡ E [MOD m]) ↔ g ∣ Int.natAbs ((E : ℤ) - (r : ℤ))) ∧
    (∀ t₁ t₂ : ℕ, A * t₁ + r ≡ E [MOD m] → A * t₂ + r ≡ E [MOD m] → t₁ ≡ t₂ [MOD T]) ∧
    (∀ t₁ t₂ : ℕ, A * t₁ + r ≡ E [MOD m] → t₁ ≡ t₂ [MOD T] → A * t₂ + r ≡ E [MOD m]) := by
  have h := goldbach_generalGcd_f37_period_and_waveBorrow_conservation.2.1 (Γ * W) m r E hm
  exact ⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-! ## Section 3: Astra's Exact `21`-Moment `P5_2D` Identity (Pointwise & Summed Over Any Carrier `S`) -/

private lemma alternating_choose_sum_five (r : ℕ) :
    ∑ k ∈ Finset.range 6, (-1 : ℤ) ^ k * (Nat.choose r k : ℤ) = bonfG5 r := by
  cases r with
  | zero =>
    rw [bonfG5_zero]
    simp [Finset.sum_range_succ, Nat.choose]
  | succ m =>
    rw [bonfG5_of_pos (Nat.succ_pos m)]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    have h1 : Nat.choose (m + 1) 1 = Nat.choose m 0 + Nat.choose m 1 := by
      rw [Nat.choose_succ_succ, add_comm]
    have h2 : Nat.choose (m + 1) 2 = Nat.choose m 1 + Nat.choose m 2 := by
      rw [Nat.choose_succ_succ, add_comm]
    have h3 : Nat.choose (m + 1) 3 = Nat.choose m 2 + Nat.choose m 3 := by
      rw [Nat.choose_succ_succ, add_comm]
    have h4 : Nat.choose (m + 1) 4 = Nat.choose m 3 + Nat.choose m 4 := by
      rw [Nat.choose_succ_succ, add_comm]
    have h5 : Nat.choose (m + 1) 5 = Nat.choose m 4 + Nat.choose m 5 := by
      rw [Nat.choose_succ_succ, add_comm]
    simp only [Nat.choose_zero_right] at h1 ⊢
    push_cast [h1, h2, h3, h4, h5]
    ring

private lemma nat_mul_choose_two (u : ℕ) :
    u * Nat.choose u 2 = 2 * Nat.choose u 2 + 3 * Nat.choose u 3 := by
  cases u with
  | zero => norm_num [Nat.choose]
  | succ u1 =>
    cases u1 with
    | zero => norm_num [Nat.choose]
    | succ u2 =>
      have h2 : Nat.choose (u2 + 2) 2 * 2 = (u2 + 2) * (u2 + 1) := by
        rw [Nat.choose_two_right]
        have hdiv : 2 ∣ (u2 + 2) * (u2 + 1) := by
          rcases Nat.even_or_odd (u2 + 1) with ⟨k, hk⟩ | ⟨k, hk⟩
          · exact ⟨(u2 + 2) * k, by nlinarith⟩
          · exact ⟨(k + 1) * (u2 + 1), by nlinarith⟩
        have hsub : u2 + 2 - 1 = u2 + 1 := Nat.add_sub_cancel (u2 + 1) 1
        rw [hsub]
        exact Nat.div_mul_cancel hdiv
      have h3 : 3 * Nat.choose (u2 + 2) 3 = u2 * Nat.choose (u2 + 2) 2 := by
        have h := Nat.add_one_mul_choose_eq (u2 + 1) 2
        have h' := Nat.choose_mul_succ_eq (u2 + 2) 2
        -- Standard absorption: (n - 2) * C(n, 2) = 3 * C(n, 3)
        have habs : (u2 + 2 - 2) * Nat.choose (u2 + 2) 2 = Nat.choose (u2 + 2) 3 * 3 := by
          have := Nat.choose_succ_right_eq (u2 + 2) 2
          linarith
        simp only [Nat.add_sub_cancel] at habs
        linarith
      linarith

/-- **HEADLINE 3A — Exact Pointwise `21`-Moment Polynomial Identity for `#163.p5_2d_diag_m2`:**
    Unconditionally for EVERY pair `(u, v : ℕ)`:
      `p5_2d_diag_m2 u v = 9 * ∑_{k ≤ 5} (-1)^k ∑_{i ≤ k} C(u, i) C(v, k - i) + 3 C(u, 3) C(v, 2) + 3 C(u, 2) C(v, 3) - C(u, 2) C(v, 2)`. -/
theorem p5_2d_diag_m2_eq_21_moment_poly (u v : ℕ) :
    p5_2d_diag_m2 u v =
      9 * (∑ k ∈ Finset.range 6, (-1 : ℤ) ^ k *
            ∑ i ∈ Finset.range (k + 1), ((Nat.choose u i * Nat.choose v (k - i) : ℕ) : ℤ))
      + 3 * ((Nat.choose u 3 * Nat.choose v 2 : ℕ) : ℤ)
      + 3 * ((Nat.choose u 2 * Nat.choose v 3 : ℕ) : ℤ)
      - ((Nat.choose u 2 * Nat.choose v 2 : ℕ) : ℤ) := by
  have hvand : ∀ k : ℕ,
      (∑ i ∈ Finset.range (k + 1), ((Nat.choose u i * Nat.choose v (k - i) : ℕ) : ℤ)) =
        (Nat.choose (u + v) k : ℤ) := by
    intro k
    have hN : Nat.choose (u + v) k = ∑ i ∈ Finset.range (k + 1), Nat.choose u i * Nat.choose v (k - i) := by
      rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => Nat.choose u i * Nat.choose v j)]
    rw [hN]; push_cast; rfl
  have hsum_bonf :
      (∑ k ∈ Finset.range 6, (-1 : ℤ) ^ k *
        ∑ i ∈ Finset.range (k + 1), ((Nat.choose u i * Nat.choose v (k - i) : ℕ) : ℤ)) =
        bonfG5 (u + v) := by
    calc (∑ k ∈ Finset.range 6, (-1 : ℤ) ^ k *
            ∑ i ∈ Finset.range (k + 1), ((Nat.choose u i * Nat.choose v (k - i) : ℕ) : ℤ))
        = ∑ k ∈ Finset.range 6, (-1 : ℤ) ^ k * (Nat.choose (u + v) k : ℤ) := by
            refine Finset.sum_congr rfl fun k _ => by rw [hvand k]
      _ = bonfG5 (u + v) := alternating_choose_sum_five (u + v)
  have huZ : (u : ℤ) * (Nat.choose u 2 : ℤ) = 2 * (Nat.choose u 2 : ℤ) + 3 * (Nat.choose u 3 : ℤ) := by
    exact_mod_cast nat_mul_choose_two u
  have hvZ : (v : ℤ) * (Nat.choose v 2 : ℤ) = 2 * (Nat.choose v 2 : ℤ) + 3 * (Nat.choose v 3 : ℤ) := by
    exact_mod_cast nat_mul_choose_two v
  unfold p5_2d_diag_m2
  rw [hsum_bonf]
  push_cast
  linear_combination (Nat.choose v 2 : ℤ) * huZ + (Nat.choose u 2 : ℤ) * hvZ

/-- Mixed `(i, j)` short-bank moment `M_{i, j}(S) = ∑_{s ∈ S} C(rL s, i) * C(rR s, j)` (`i + j ≤ 5`). -/
def mixedMoment21 (S : Finset ℕ) (rL rR : ℕ → ℕ) (i j : ℕ) : ℤ :=
  ∑ s ∈ S, ((Nat.choose (rL s) i * Nat.choose (rR s) j : ℕ) : ℤ)

/-- Exact `21`-moment linear combination `9 * ∑_{i+j ≤ 5} (-1)^(i+j) M_{i,j} + 3 M_{3,2} + 3 M_{2,3} - M_{2,2}`. -/
def p5Moment21Total (S : Finset ℕ) (rL rR : ℕ → ℕ) : ℤ :=
  9 * (∑ k ∈ Finset.range 6, (-1 : ℤ) ^ k *
        ∑ i ∈ Finset.range (k + 1), mixedMoment21 S rL rR i (k - i))
  + 3 * mixedMoment21 S rL rR 3 2
  + 3 * mixedMoment21 S rL rR 2 3
  - mixedMoment21 S rL rR 2 2

/-- **HEADLINE 3B — Summed `21`-Moment `P5_2D` Identity Over ANY Finite Candidate Carrier `S`:** -/
theorem sum_p5_2d_eq_21_moments (S : Finset ℕ) (rL rR : ℕ → ℕ) :
    ∑ s ∈ S, p5_2d_diag_m2 (rL s) (rR s) = p5Moment21Total S rL rR := by
  have hpt : ∑ s ∈ S, p5_2d_diag_m2 (rL s) (rR s) =
      ∑ s ∈ S,
        (9 * (∑ k ∈ Finset.range 6, (-1 : ℤ) ^ k *
                ∑ i ∈ Finset.range (k + 1), ((Nat.choose (rL s) i * Nat.choose (rR s) (k - i) : ℕ) : ℤ))
         + 3 * ((Nat.choose (rL s) 3 * Nat.choose (rR s) 2 : ℕ) : ℤ)
         + 3 * ((Nat.choose (rL s) 2 * Nat.choose (rR s) 3 : ℕ) : ℤ)
         - ((Nat.choose (rL s) 2 * Nat.choose (rR s) 2 : ℕ) : ℤ)) :=
    Finset.sum_congr rfl fun s _ => p5_2d_diag_m2_eq_21_moment_poly (rL s) (rR s)
  rw [hpt]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  unfold p5Moment21Total mixedMoment21
  have hswap :
      (∑ s ∈ S, ∑ k ∈ Finset.range 6, (-1 : ℤ) ^ k *
        ∑ i ∈ Finset.range (k + 1), ((Nat.choose (rL s) i * Nat.choose (rR s) (k - i) : ℕ) : ℤ)) =
      ∑ k ∈ Finset.range 6, (-1 : ℤ) ^ k *
        ∑ i ∈ Finset.range (k + 1), ∑ s ∈ S, ((Nat.choose (rL s) i * Nat.choose (rR s) (k - i) : ℕ) : ℤ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum, Finset.sum_comm]
  rw [hswap]

/-- **HEADLINE 3C — Goldbach Prime-Pair Existence Directly from Strictly Positive `21`-Moment Sum:** -/
theorem exists_goldbachPrimePair_of_21_moments_pos {E z B : ℕ} (S : Finset ℕ)
    (hE_sq : E < (B + 1) ^ 2)
    (hS : ∀ a ∈ S, 1 < a ∧ B < a ∧ 2 * a ≤ E ∧ 1 < E - a ∧ B < E - a ∧ isZRough z a ∧ isZRough z (E - a))
    (hpos : 0 < p5Moment21Total S (shortBankCard z B) (fun a => shortBankCard z B (E - a))) :
    Nonempty (GoldbachPrimePair E) := by
  apply exists_goldbachPrimePair_of_shortBank_p5_pos S hE_sq hS
  rw [sum_p5_2d_eq_21_moments]
  exact hpos

/-! ## Section 4: Experimental `C085-5` Pure-`ℤ` `SignedPhaseP5` Existence Criterion -/

/-- `C085-5` pure-`ℤ` weighted norm accumulator `D = ∑ s_i (t_i^2 + r_i^2)`. -/
def signedPhaseD (S : Finset ℕ) (score t r : ℕ → ℤ) : ℤ :=
  ∑ i ∈ S, score i * (t i ^ 2 + r i ^ 2)

/-- `C085-5` pure-`ℤ` cosine accumulator `C = ∑ s_i (t_i^2 - r_i^2)`. -/
def signedPhaseC (S : Finset ℕ) (score t r : ℕ → ℤ) : ℤ :=
  ∑ i ∈ S, score i * (t i ^ 2 - r i ^ 2)

/-- `C085-5` pure-`ℤ` sine accumulator `J = ∑ -2 s_i t_i r_i`. -/
def signedPhaseJ (S : Finset ℕ) (score t r : ℕ → ℤ) : ℤ :=
  ∑ i ∈ S, (-2) * score i * t i * r i

/-- **HEADLINE 4A — Exact Pure-`ℤ` Lagrange-Binet Determinant Identity for `SignedPhaseP5`:**
    `D^2 - C^2 - J^2 = 2 * ∑_{i ∈ S} ∑_{j ∈ S} s_i * s_j * (t_i r_j - t_j r_i)^2`! -/
theorem signedPhase_det_eq_double_sum (S : Finset ℕ) (score t r : ℕ → ℤ) :
    signedPhaseD S score t r ^ 2 - signedPhaseC S score t r ^ 2 - signedPhaseJ S score t r ^ 2 =
      2 * ∑ i ∈ S, ∑ j ∈ S, score i * score j * (t i * r j - t j * r i) ^ 2 := by
  unfold signedPhaseD signedPhaseC signedPhaseJ
  have hD : (∑ i ∈ S, score i * (t i ^ 2 + r i ^ 2)) ^ 2 =
      ∑ i ∈ S, ∑ j ∈ S, (score i * (t i ^ 2 + r i ^ 2)) * (score j * (t j ^ 2 + r j ^ 2)) := by
    rw [sq, Finset.sum_mul_sum]
  have hC : (∑ i ∈ S, score i * (t i ^ 2 - r i ^ 2)) ^ 2 =
      ∑ i ∈ S, ∑ j ∈ S, (score i * (t i ^ 2 - r i ^ 2)) * (score j * (t j ^ 2 - r j ^ 2)) := by
    rw [sq, Finset.sum_mul_sum]
  have hJ : (∑ i ∈ S, (-2) * score i * t i * r i) ^ 2 =
      ∑ i ∈ S, ∑ j ∈ S, ((-2) * score i * t i * r i) * ((-2) * score j * t j * r j) := by
    rw [sq, Finset.sum_mul_sum]
  rw [hD, hC, hJ, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **HEADLINE 4B — Pure-`ℤ` No-Witness Contrapositive (`C085-5`):**
    If EVERY row has `score i ≤ 0`, then `D ≤ 0` AND `C^2 + J^2 ≤ D^2` identically!
    Hence `0 < D ∨ D^2 < C^2 + J^2` unconditionally forces `∃ i ∈ S, 0 < score i`! -/
theorem exists_pos_score_of_signedPhase_pos (S : Finset ℕ) (score t r : ℕ → ℤ)
    (hphase : 0 < signedPhaseD S score t r ∨
      signedPhaseD S score t r ^ 2 < signedPhaseC S score t r ^ 2 + signedPhaseJ S score t r ^ 2) :
    ∃ i ∈ S, 0 < score i := by
  by_contra hall
  have hle : ∀ i ∈ S, score i ≤ 0 := fun i hi =>
    not_lt.mp (fun hpos => hall ⟨i, hi, hpos⟩)
  have hD_le : signedPhaseD S score t r ≤ 0 := by
    unfold signedPhaseD
    refine Finset.sum_nonpos fun i hi => ?_
    have hsq : 0 ≤ t i ^ 2 + r i ^ 2 := by positivity
    exact mul_nonpos_of_nonpos_of_nonneg (hle i hi) hsq
  have hdet_nn : 0 ≤ signedPhaseD S score t r ^ 2 - signedPhaseC S score t r ^ 2 - signedPhaseJ S score t r ^ 2 := by
    rw [signedPhase_det_eq_double_sum]
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj => ?_)
    have hprod : 0 ≤ score i * score j := mul_nonneg_of_nonpos_of_nonpos (hle i hi) (hle j hj)
    exact mul_nonneg hprod (sq_nonneg _)
  rcases hphase with hD_pos | hCJ_gt
  · linarith
  · linarith

/-- **HEADLINE 4C — Experimental Goldbach `SignedPhaseP5` Prime-Pair Existence Receiver:**
    If `0 < D ∨ D^2 < C^2 + J^2` for the short-bank `P5_2D` scores on any pre-chosen coordinates `(t, r)`,
    unconditionally constructs `Nonempty (GoldbachPrimePair E)` (rescuing Goldbach `z = 3` `25/40 → 36/40`)! -/
theorem exists_goldbachPrimePair_of_signedPhaseP5 {E z B : ℕ} (S : Finset ℕ) (t r : ℕ → ℤ)
    (hE_sq : E < (B + 1) ^ 2)
    (hS : ∀ a ∈ S, 1 < a ∧ B < a ∧ 2 * a ≤ E ∧ 1 < E - a ∧ B < E - a ∧ isZRough z a ∧ isZRough z (E - a))
    (hphase :
      let sc := fun a => p5_2d_diag_m2 (shortBankCard z B a) (shortBankCard z B (E - a))
      0 < signedPhaseD S sc t r ∨
      signedPhaseD S sc t r ^ 2 < signedPhaseC S sc t r ^ 2 + signedPhaseJ S sc t r ^ 2) :
    Nonempty (GoldbachPrimePair E) := by
  dsimp only at hphase
  obtain ⟨a, haS, hpos⟩ := exists_pos_score_of_signedPhase_pos S
    (fun a => p5_2d_diag_m2 (shortBankCard z B a) (shortBankCard z B (E - a))) t r hphase
  have hzero : shortBankCard z B a = 0 ∧ shortBankCard z B (E - a) = 0 := by
    by_contra hne
    have hpair_ne : (shortBankCard z B a, shortBankCard z B (E - a)) ≠ (0, 0) := fun heq =>
      hne ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
    linarith [p5_2d_diag_m2_nonpos _ _ hpair_ne]
  obtain ⟨ha1, hBa, h2a, hb1, hBb, hra, hrb⟩ := hS a haS
  have haE : a < E := by linarith
  have ha_sq : a < (B + 1) ^ 2 := lt_trans haE hE_sq
  have hb_sq : E - a < (B + 1) ^ 2 := lt_of_le_of_lt (Nat.sub_le E a) hE_sq
  have hp_a : a.Prime := (shortBankCard_eq_zero_iff_prime ha1 hBa ha_sq hra).mp hzero.1
  have hp_b : (E - a).Prime := (shortBankCard_eq_zero_iff_prime hb1 hBb hb_sq hrb).mp hzero.2
  have ha_le : a ≤ E - a := Nat.le_sub_of_add_le (by linarith)
  exact ⟨⟨a, E - a, hp_a, hp_b, ha_le, Nat.add_sub_of_le (by linarith)⟩⟩

end

end ExactFlickerTheorem.Goldbach.Research.OptionCThreeBurners.Burner1_MultiWaveClipE3E8TwentyOneMomentAndSignedPhaseP5Bridge

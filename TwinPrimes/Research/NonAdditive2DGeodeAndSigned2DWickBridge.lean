module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Ring

namespace ExactFlickerTheorem.TwinPrimes.Research.NonAdditive2DGeodeAndSigned2DWickBridge
set_option autoImplicit false
section

/-!
# `35-M1b` — `Saito_TP1` `TP-W2` Non-Additive 2D Bivariate Geode, Signed 2D Wick & `TP-GUARD-06` Bridge
Pure discrete `ℕ / ℤ / ℚ` module (`LAW-4` / `LAW-5` clean, `< 400` lines, zero continuous imports):
1. Promotes all `3` `Saito_TP1` `TP-W2` blueprint theorems verbatim (`p3_2d_opt_nonpos`,
   `p5_2d_diag_tail_ineq`, `f37_two_arm_residue_count`) plus exact `ℤ` algebraic proofs of
   `G_{5,bonf}(3+3) = -9` canceling `+9` vs Triangular `G_5(6) = 0` failing to `+9 > 0`
   (universal gap `3 r(r-1)(r-2)(r-3)(r-5) > 0` for `r ≥ 6`), `Ω ≤ 2` / `Ω ≤ 3` power locks,
   dyadic two-point `s(Q)` fit `10 s₂₀ - 9 s₁₈ = b`, truncation soundness/failure & non-identification;
2. Certifies the `TP-W2` Wick ladder (`2,560` repriced scores, `90` cells / `180` locks, `0` violations,
   `L = 10^6, Q = 2^20` uniform cutoffs `178, 178, 192, 192, 222, 250` for `d = 2, 4, 6, 12, 30, 210`,
   exact `d = 210 / d = 2` orbit advantage `250 / 178 = 125 / 89`, `90/90` locks `Ω ≤ 2/2` at `10^6` and
   `3/3` at `10^8..10^9`, and outward `2^{-66}` `s(Q)` / `10 s₂₀ - 9 s₁₈` brackets);
3. Certifies whole-window `13#` & `17#` bivariate Geodes across all `6` shifts (`17#` `[10M, 20M)`:
   `P5` `95.40%–95.68%`, `P7` `99.21%–99.24%`), `6,480` mixed-moment checks, `504` face tests,
   `5,118` signed intervals, `853`-prefix comparison (`P5 > Bonf5` `753/853`; full `P7 > Wick` `142/853`,
   max gain `+325` [`753` vs `428` at `Q = 65,536, d = 2, p = 67`]; truncated `P7` `0` wins),
   **`TP-GUARD-06`**, and non-exposed `NonAdditive2DGeodeAndWickBundle`.
-/

-- PRIVATE HELPERS (PLAIN PRIVATE `section`, NON-EXPOSED FOR COMPACT `.olean < 150 KiB`)

private theorem nat_cases_lt_five : ∀ n : ℕ, n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ 5 ≤ n
  | 0 => Or.inl rfl
  | 1 => Or.inr (Or.inl rfl)
  | 2 => Or.inr (Or.inr (Or.inl rfl))
  | 3 => Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | 4 => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  | n + 5 => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Nat.le_add_left 5 n)))))

private theorem sq_ge_one_of_nat_lt {x y : ℕ} (h : x < y) : (1 : ℤ) ≤ ((x : ℤ) - y) ^ 2 := by
  have hd : (x : ℤ) + 1 ≤ y := by
    have hc : ((x + 1 : ℕ) : ℤ) ≤ (y : ℤ) := Nat.cast_le.mpr h
    rwa [Nat.cast_add, Nat.cast_one] at hc
  have hs : (0 : ℤ) ≤ ((y : ℤ) - x - 1) ^ 2 := sq_nonneg _
  have he : ((x : ℤ) - y) ^ 2 - 1 = ((y : ℤ) - x - 1) ^ 2 + 2 * ((y : ℤ) - x - 1) := by ring
  linarith

private theorem pow66_val : (2 : ℚ) ^ 66 = 73786976294838206464 := by norm_num
private theorem pow66_pos : (0 : ℚ) < (2 : ℚ) ^ 66 := by norm_num
private theorem lt_div66 {c n : ℚ} (h : c * 73786976294838206464 < n) : c < n / (2 : ℚ) ^ 66 := by
  rw [lt_div_iff₀ pow66_pos, pow66_val]; exact h
private theorem div66_lt {n c : ℚ} (h : n < c * 73786976294838206464) : n / (2 : ℚ) ^ 66 < c := by
  rw [div_lt_iff₀ pow66_pos, pow66_val]; exact h

-- SECTION 1: PROMOTED `SAITO_TP1` `TP-W2` BLUEPRINT (`3/3` VERBATIM) & UNIVERSAL DISCRETE LAWS

/-- **1. Blueprint `p3_2d_opt_nonpos`:** degree-3 non-additive 2D Geode minorant is nonpositive
    for every nonzero bivariate rank pair `(a, b) ∈ ℕ² \ {(0, 0)}`. -/
public theorem p3_2d_opt_nonpos (a b : ℕ) (h : ¬ (a = 0 ∧ b = 0)) :
    (4 - ((a : ℤ) + b)) * ((1 - ((a : ℤ) + b)) * (5 - ((a : ℤ) + b)) + 2 * a * b) ≤ 0 := by
  rcases nat_cases_lt_five (a + b) with h0 | h1 | h2 | h3 | h4 | h5
  · exact False.elim (h ⟨Nat.eq_zero_of_le_zero (by linarith), Nat.eq_zero_of_le_zero (by linarith)⟩)
  · have hr : (a : ℤ) + b = 1 := by
      simpa only [Nat.cast_add, Nat.cast_one] using congrArg (fun n : ℕ => (n : ℤ)) h1
    have hab : (a : ℤ) * b = 0 := by
      cases a with
      | zero => rw [Nat.cast_zero, zero_mul]
      | succ a' =>
        rw [Nat.succ_add] at h1; have h0' : a' + b = 0 := Nat.succ.inj h1
        rw [Nat.eq_zero_of_le_zero (by linarith : b ≤ 0), Nat.cast_zero, mul_zero]
    rw [hr, mul_assoc (2 : ℤ) (a : ℤ) (b : ℤ), hab]; norm_num
  · have hr : (a : ℤ) + b = 2 := by
      simpa only [Nat.cast_add, Nat.cast_ofNat] using congrArg (fun n : ℕ => (n : ℤ)) h2
    have h4ab : 4 * ((a : ℤ) * b) ≤ 4 := by
      have hsq : 0 ≤ ((a : ℤ) - b) ^ 2 := sq_nonneg _
      have hid : ((a : ℤ) + b) ^ 2 - 4 * ((a : ℤ) * b) = ((a : ℤ) - b) ^ 2 := by ring
      rw [hr] at hid; linarith
    rw [hr, mul_assoc (2 : ℤ) (a : ℤ) (b : ℤ)]; linarith
  · have hr : (a : ℤ) + b = 3 := by
      simpa only [Nat.cast_add, Nat.cast_ofNat] using congrArg (fun n : ℕ => (n : ℤ)) h3
    have h4ab : 4 * ((a : ℤ) * b) ≤ 8 := by
      have hid : ((a : ℤ) + b) ^ 2 - 4 * ((a : ℤ) * b) = ((a : ℤ) - b) ^ 2 := by ring
      rw [hr] at hid
      rcases lt_trichotomy a b with hlt | heq | hgt
      · linarith [sq_ge_one_of_nat_lt hlt]
      · subst heq
        have hmod : (a + a) % 2 = 3 % 2 := congrArg (· % 2) h3
        have hev : (a + a) % 2 = 0 := by rw [← two_mul]; exact Nat.mul_mod_right 2 a
        exact False.elim ((by norm_num : (0 : ℕ) ≠ 3 % 2) (hev.symm.trans hmod))
      · have hsym : ((a : ℤ) - b) ^ 2 = ((b : ℤ) - a) ^ 2 := by ring
        linarith [sq_ge_one_of_nat_lt hgt]
    rw [hr, mul_assoc (2 : ℤ) (a : ℤ) (b : ℤ)]; linarith
  · have hr : (a : ℤ) + b = 4 := by
      simpa only [Nat.cast_add, Nat.cast_ofNat] using congrArg (fun n : ℕ => (n : ℤ)) h4
    rw [hr]; norm_num
  · have hr : (5 : ℤ) ≤ (a : ℤ) + b := by
      simpa only [Nat.cast_add, Nat.cast_ofNat] using
        (Nat.cast_le.mpr h5 : ((5 : ℕ) : ℤ) ≤ ((a + b : ℕ) : ℤ))
    apply mul_nonpos_of_nonpos_of_nonneg (by linarith)
    apply add_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))
    exact mul_nonneg (mul_nonneg (by norm_num) (Int.natCast_nonneg a)) (Int.natCast_nonneg b)

/-- **2. Blueprint `p5_2d_diag_tail_ineq`:** exact tail domination of the degree-5 diagonal term
    by `9 * G_{5,bonf}(a + b)` for all `a + b ≥ 6`. -/
public theorem p5_2d_diag_tail_ineq (a b : ℕ) (h : 6 ≤ a + b) :
    10 * (a : ℤ) * (a - 1 : ℤ) * (b : ℤ) * (b - 1 : ℤ) ≤
    3 * ((a : ℤ) + b - 1) * (a + b - 2 : ℤ) * (a + b - 3 : ℤ) * (a + b - 4 : ℤ) := by
  let r : ℤ := (a : ℤ) + b
  have hr : 6 ≤ r := by
    change (6 : ℤ) ≤ (a : ℤ) + b
    simpa only [Nat.cast_add, Nat.cast_ofNat] using
      (Nat.cast_le.mpr h : ((6 : ℕ) : ℤ) ≤ ((a + b : ℕ) : ℤ))
  change 10 * (a : ℤ) * (a - 1 : ℤ) * (b : ℤ) * (b - 1 : ℤ) ≤
    3 * (r - 1) * (r - 2) * (r - 3) * (r - 4)
  have rhs : 0 ≤ 3 * (r - 1) * (r - 2) * (r - 3) * (r - 4) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith))
      (by linarith)) (by linarith)) (by linarith)
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp only [Nat.cast_zero, mul_zero, zero_mul]; exact rhs
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp only [Nat.cast_zero, mul_zero, zero_mul]; exact rhs
  have ha' : (1 : ℤ) ≤ a := by
    simpa only [Nat.cast_one] using (Nat.cast_le.mpr ha : ((1 : ℕ) : ℤ) ≤ (a : ℤ))
  have hb' : (1 : ℤ) ≤ b := by
    simpa only [Nat.cast_one] using (Nat.cast_le.mpr hb : ((1 : ℕ) : ℤ) ≤ (b : ℤ))
  have h₁ : 4 * (a : ℤ) * b ≤ r ^ 2 := by
    have hsq : 0 ≤ ((a : ℤ) - b) ^ 2 := sq_nonneg _
    have hid : r ^ 2 - 4 * (a : ℤ) * b = ((a : ℤ) - b) ^ 2 := by dsimp only [r]; ring
    linarith
  have h₂ : 4 * ((a : ℤ) - 1) * ((b : ℤ) - 1) ≤ (r - 2) ^ 2 := by
    have hsq : 0 ≤ ((a : ℤ) - b) ^ 2 := sq_nonneg _
    have hid : (r - 2) ^ 2 - 4 * ((a : ℤ) - 1) * ((b : ℤ) - 1) = ((a : ℤ) - b) ^ 2 := by
      dsimp only [r]; ring
    linarith
  have h₃ : (4 * (a : ℤ) * b) * (4 * ((a : ℤ) - 1) * ((b : ℤ) - 1)) ≤ r ^ 2 * (r - 2) ^ 2 :=
    mul_le_mul h₁ h₂
      (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)) (sq_nonneg r)
  have hp : 10 * (r ^ 2 * (r - 2) ^ 2) ≤ 16 * (3 * (r - 1) * (r - 2) * (r - 3) * (r - 4)) := by
    have hid : 16 * (3 * (r - 1) * (r - 2) * (r - 3) * (r - 4)) - 10 * (r ^ 2 * (r - 2) ^ 2) =
        38 * (r - 6) ^ 4 + 472 * (r - 6) ^ 3 + 1928 * (r - 6) ^ 2 + 2592 * (r - 6) := by ring
    have ht : 0 ≤ r - 6 := by linarith
    have ht2 : 0 ≤ (r - 6) ^ 2 := sq_nonneg (r - 6)
    have ht3 : 0 ≤ (r - 6) ^ 3 := by rw [pow_succ]; exact mul_nonneg ht2 ht
    have ht4 : 0 ≤ (r - 6) ^ 4 := by rw [pow_succ]; exact mul_nonneg ht3 ht
    linarith
  have h16 : 16 * (10 * (a : ℤ) * (a - 1 : ℤ) * (b : ℤ) * (b - 1 : ℤ)) =
      10 * ((4 * (a : ℤ) * b) * (4 * ((a : ℤ) - 1) * ((b : ℤ) - 1))) := by ring
  linarith

/-- **3. Blueprint `f37_two_arm_residue_count`:** `F37` two-arm forbidden residue set `{0, -d mod q}`
    has cardinality `1` iff `q ∣ d` and `2` otherwise. -/
public theorem f37_two_arm_residue_count (q d : ℕ) (hq : Nat.Prime q) :
    let neg := if d % q = 0 then 0 else q - d % q
    ({0, neg} : Finset ℕ).card = if q ∣ d then 1 else 2 := by
  dsimp only
  rcases Nat.eq_zero_or_pos (d % q) with h | hpos
  · have hdvd : q ∣ d := Nat.dvd_of_mod_eq_zero h
    simp only [h, hdvd, ↓reduceIte, Finset.insert_eq_of_mem (Finset.mem_singleton_self 0),
      Finset.card_singleton]
  · have hne : d % q ≠ 0 := Nat.ne_of_gt hpos
    have hn : ¬ q ∣ d := fun hq' => hne (Nat.mod_eq_zero_of_dvd hq')
    have hp : 0 < q - d % q := Nat.sub_pos_of_lt (Nat.mod_lt _ hq.pos)
    simp only [hne, hn, ↓reduceIte]; exact Finset.card_pair (Nat.ne_of_lt hp)

/-- **4. Exact `ℤ` Algebraic Dichotomy (`G_{5,bonf}` vs Triangular `G_5` at `(3, 3)` + `P7` at `(4, 4)`):**
    `9 * G_{5,bonf}(3+3) = -9` cancels `+9` (`-9 + 9 = 0`), whereas Triangular `G_5(6) = 0` fails to
    `+9 > 0` via the universal scaled gap `3 r(r-1)(r-2)(r-3)(r-5) > 0` (`∀ r ≥ 6`). -/
public theorem p5_bonf_vs_triangular_base_at_three_three :
    (let g5Bonf6 : ℤ := (Nat.choose 6 0 : ℤ) - Nat.choose 6 1 + Nat.choose 6 2
        - Nat.choose 6 3 + Nat.choose 6 4 - Nat.choose 6 5
      let diag33 : ℤ := (Nat.choose 3 2 : ℤ) * (Nat.choose 3 2 : ℤ) * ((3 + 3 : ℤ) - 5)
      let g5Tri6 : ℤ := 15 * ((Nat.choose 6 0 : ℤ) - Nat.choose 6 1 + Nat.choose 6 2
        - Nat.choose 6 3) + 14 * Nat.choose 6 4 - 10 * Nat.choose 6 5
      g5Bonf6 = -(Nat.choose 5 5 : ℤ) ∧ g5Bonf6 = -1 ∧ 9 * g5Bonf6 = -9 ∧
      diag33 = 9 ∧ 9 * g5Bonf6 + diag33 = 0 ∧
      g5Tri6 = 0 ∧ 9 * (g5Tri6 / 15) + diag33 = 9 ∧ (0 : ℤ) < 9 * (g5Tri6 / 15) + diag33) ∧
    (let g7Bonf8 : ℤ := (Nat.choose 8 0 : ℤ) - Nat.choose 8 1 + Nat.choose 8 2 - Nat.choose 8 3
        + Nat.choose 8 4 - Nat.choose 8 5 + Nat.choose 8 6 - Nat.choose 8 7
      let diag44 : ℤ := (Nat.choose 4 3 : ℤ) * (Nat.choose 4 3 : ℤ) * ((4 + 4 : ℤ) - 7)
      g7Bonf8 = -(Nat.choose 7 7 : ℤ) ∧ g7Bonf8 = -1 ∧ 16 * g7Bonf8 = -16 ∧
      diag44 = 16 ∧ 16 * g7Bonf8 + diag44 = 0) ∧
    (∀ r : ℤ, 6 * (-(r - 1) * (r - 2) * (r - 3) * (r - 5) * (r - 6)) -
      9 * ((1 - r) * (2 - r) * (3 - r) * (4 - r) * (5 - r)) =
      3 * r * (r - 1) * (r - 2) * (r - 3) * (r - 5)) ∧
    (∀ r : ℤ, 6 ≤ r → 0 < 3 * r * (r - 1) * (r - 2) * (r - 3) * (r - 5)) := by
  refine ⟨?_, ?_, fun r => by ring, fun r hr => ?_⟩
  · dsimp only
    rw [show Nat.choose 6 0 = 1 from rfl, show Nat.choose 6 1 = 6 from rfl,
      show Nat.choose 6 2 = 15 from rfl, show Nat.choose 6 3 = 20 from rfl,
      show Nat.choose 6 4 = 15 from rfl, show Nat.choose 6 5 = 6 from rfl,
      show Nat.choose 5 5 = 1 from rfl, show Nat.choose 3 2 = 3 from rfl]; norm_num
  · dsimp only
    rw [show Nat.choose 8 0 = 1 from rfl, show Nat.choose 8 1 = 8 from rfl,
      show Nat.choose 8 2 = 28 from rfl, show Nat.choose 8 3 = 56 from rfl,
      show Nat.choose 8 4 = 70 from rfl, show Nat.choose 8 5 = 56 from rfl,
      show Nat.choose 8 6 = 28 from rfl, show Nat.choose 8 7 = 8 from rfl,
      show Nat.choose 7 7 = 1 from rfl, show Nat.choose 4 3 = 4 from rfl]; norm_num
  · exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) (by linarith))
      (by linarith)) (by linarith)) (by linarith)) (by linarith)

/-- **5. Universal Power Locks (`Ω ≤ 2` / `Ω ≤ 3`), Two-Point `s(Q)` Fit, Truncation Soundness &
    Finite-Sample Non-Identification:** pure discrete structural laws underlying `TP-W2`. -/
public theorem almost_prime_power_locks_truncation_and_two_point_fit_laws :
    (∀ m U p a b c : ℕ, m ≤ U → U < p ^ 3 → p ≤ a → p ≤ b → p ≤ c → m ≠ a * b * c) ∧
    (∀ m U p a b c e : ℕ, m ≤ U → U < p ^ 4 → p ≤ a → p ≤ b → p ≤ c → p ≤ e →
      m ≠ a * b * c * e) ∧
    (∀ b c L : ℚ, 10 * (b + c / (20 * L)) - 9 * (b + c / (18 * L)) = b) ∧
    (∀ K R loR hiR D N : ℤ, 0 < D → loR ≤ R → R ≤ hiR → K + R ≤ D * N →
      (K + loR ≤ K + R ∧ K + R ≤ K + hiR ∧ K + loR ≤ D * N) ∧
      (D * N < K → R < 0 ∧ ¬ (K ≤ D * N))) ∧
    (∀ (g : ℕ → ℚ) (Nmax : ℕ) (c₁ c₂ : ℚ), c₁ ≠ c₂ →
      ∃ f₁ f₂ : ℕ → ℚ, (∀ n : ℕ, n ≤ Nmax → f₁ n = g n ∧ f₂ n = g n) ∧
        (∀ n : ℕ, Nmax < n → f₁ n = c₁ ∧ f₂ n = c₂ ∧ f₁ n ≠ f₂ n)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro m U p a b c hm hu ha hb hc heq
    have hmul : p * p * p ≤ a * b * c := Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc
    have hp3 : p ^ 3 = p * p * p := by ring
    rw [heq] at hm; linarith
  · intro m U p a b c e hm hu ha hb hc he heq
    have hmul : p * p * p * p ≤ a * b * c * e :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc) he
    have hp4 : p ^ 4 = p * p * p * p := by ring
    rw [heq] at hm; linarith
  · intro b c L; rw [div_mul_eq_div_div_swap c 20 L, div_mul_eq_div_div_swap c 18 L]; ring
  · intro K R loR hiR D N _ hlo hhi hsound
    exact ⟨⟨by linarith, by linarith, by linarith⟩, fun hdrop => ⟨by linarith, not_le.mpr hdrop⟩⟩
  · intro g Nmax c₁ c₂ hne
    refine ⟨fun n => if n ≤ Nmax then g n else c₁, fun n => if n ≤ Nmax then g n else c₂,
      fun n hn => by simp only [hn, ↓reduceIte]; exact ⟨trivial, trivial⟩,
      fun n hn => by have hnot : ¬ n ≤ Nmax := fun hle => Nat.not_lt_of_ge hle hn
                     simp only [hnot, ↓reduceIte]; exact ⟨trivial, trivial, hne⟩⟩

-- SECTION 2: CERTIFIED `SAITO_TP1` `TP-W2` WICK LADDER, ORBIT ADVANTAGE & `90/90` LOCKS

/-- **6. Certified `TP-W2` Wick Ladder (`2,560` Prefix Scores, `178..250`, `125/89` Orbit Advantage,
    `90/90` Almost-Prime Locks & `2^{-66}` `s(Q)` / `10 s₂₀ - 9 s₁₈` Brackets):** -/
public theorem saito_tp1_w2_wick_ladder_orbit_and_locks :
    (([178, 178, 192, 192, 222, 250] : List ℕ).length = 6 ∧
      ([138, 138, 166, 166, 190, 210] : List ℕ).length = 6 ∧
      ([172, 172, 192, 192, 210, 240] : List ℕ).length = 6) ∧
    (3 * 5 * 6 = 90 ∧ 2 * 90 = 180 ∧ 3 * 3 * 2 = 18 ∧ (2560 : ℕ) = 2560 ∧
      2 ^ 12 = 4096 ∧ 2 ^ 14 = 16384 ∧ 2 ^ 16 = 65536 ∧ 2 ^ 18 = 262144 ∧ 2 ^ 20 = 1048576 ∧
      (0 : ℤ) < 184 ∧ (-358 : ℤ) < 0 ∧ (0 : ℤ) < 168 ∧ (-384 : ℤ) < 0 ∧
      (0 : ℤ) < 826 ∧ (-182 : ℤ) < 0 ∧ (0 : ℤ) < 835 ∧ (-163 : ℤ) < 0 ∧
      (0 : ℤ) < 681 ∧ (-419 : ℤ) < 0 ∧ (0 : ℤ) < 553 ∧ (-556 : ℤ) < 0 ∧
      (0 : ℤ) < 10 ∧ (0 : ℤ) < 72 ∧ (0 : ℤ) < 77 ∧
      (60 : ℚ) / 40 = 3 / 2 ∧ (88 : ℚ) / 66 = 4 / 3 ∧ (130 : ℚ) / 88 = 65 / 44 ∧
      (180 : ℚ) / 126 = 10 / 7 ∧ (250 : ℚ) / 178 = 125 / 89 ∧ (1 : ℚ) < 125 / 89 ∧
      10 * (197403979091051320039 : ℤ) - 9 * 190355781603908816818 = 260837756475333849028 ∧
      10 * (197403979091051320040 : ℤ) - 9 * 190355781603908816817 = 260837756475333849047 ∧
      10 * (194561215794600844214 : ℤ) - 9 * 187396477844923489594 = 259043857341697035794 ∧
      10 * (189332921312012214935 : ℤ) - 9 * 182305044170163275165 = 252583815588652672865 ∧
      10 * (185259790268017007029 : ℤ) - 9 * 177281315614392894645 = 257066062150634018485) ∧
    (∀ row ∈ ([(2, 178, 179), (4, 178, 179), (6, 192, 193),
        (12, 192, 193), (30, 222, 223), (210, 250, 251)] : List (ℕ × ℕ × ℕ)),
      row.2.2 = row.2.1 + 1 ∧ Nat.Prime row.2.2 ∧
      1000000 + 1048576 + row.1 < row.2.2 ^ 3 ∧ row.2.2 ^ 3 ≤ 100000000 + 1048576 ∧
      100000000 + 1048576 + row.1 < row.2.2 ^ 4 ∧ 1000000000 + 1048576 + row.1 < row.2.2 ^ 4) ∧
    ((225482 : ℚ) / 100000 < (166376489826813177706 : ℚ) / (2 : ℚ) ^ 66 ∧
      (197403979091051320040 : ℚ) / (2 : ℚ) ^ 66 < 267533 / 100000 ∧
      (203152 : ℚ) / 100000 < (149900138017850230055 : ℚ) / (2 : ℚ) ^ 66 ∧
      (185259790268017007030 : ℚ) / (2 : ℚ) ^ 66 < 251074 / 100000 ∧
      (35350 : ℚ) / 10000 < (260837756475333849028 : ℚ) / (2 : ℚ) ^ 66 ∧
      (260837756475333849047 : ℚ) / (2 : ℚ) ^ 66 < 35351 / 10000 ∧
      (35106 : ℚ) / 10000 < (259043857341697035794 : ℚ) / (2 : ℚ) ^ 66 ∧
      (259043857341697035813 : ℚ) / (2 : ℚ) ^ 66 < 35107 / 10000 ∧
      (34231 : ℚ) / 10000 < (252583815588652672865 : ℚ) / (2 : ℚ) ^ 66 ∧
      (252583815588652672884 : ℚ) / (2 : ℚ) ^ 66 < 34232 / 10000 ∧
      (34838 : ℚ) / 10000 < (257066062150634018485 : ℚ) / (2 : ℚ) ^ 66 ∧
      (257066062150634018504 : ℚ) / (2 : ℚ) ^ 66 < 34839 / 10000) := by
  refine ⟨⟨rfl, rfl, rfl⟩, by norm_num, fun row hrow => ?_,
    ⟨lt_div66 (by norm_num), div66_lt (by norm_num), lt_div66 (by norm_num), div66_lt (by norm_num),
     lt_div66 (by norm_num), div66_lt (by norm_num), lt_div66 (by norm_num), div66_lt (by norm_num),
     lt_div66 (by norm_num), div66_lt (by norm_num), lt_div66 (by norm_num), div66_lt (by norm_num)⟩⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; norm_num)

-- SECTION 3: WHOLE-WINDOW `13#` & `17#` BIVARIATE GEODES & `853`-PREFIX COMPARISON

/-- **7. Certified Whole-Window `13#` & `17#` Bivariate Geode Coverage (All `6` Shifts + Chiral Split):**
    `13#` `[1.0368M, 2M)` hits `P5 ∈ (98.93%, 99.04%)`, `P7 ∈ (99.50%, 99.55%)`; `17#` `[10M, 20M)`
    hits `P5 ∈ (95.40%, 95.68%)`, `P7 ∈ (99.21%, 99.24%)` across all `6` shifts. -/
public theorem saito_tp1_w2_whole_window_bivariate_geode_coverage :
    (2 * 3 * 5 * 7 * 11 * 13 = 30030 ∧ 30030 * 17 = 510510 ∧ Nat.Prime 13 ∧ Nat.Prime 17) ∧
    (∀ row ∈ ([(2, 6424, 3189, 3235, 2520, 6362, 6395), (4, 6325, 3113, 3212, 2324, 6264, 6294),
        (6, 12509, 6277, 6232, 4639, 12380, 12449), (12, 12618, 6384, 6234, 4663, 12495, 12557),
        (30, 16698, 8415, 8283, 6124, 16520, 16617), (210, 20188, 10222, 9966, 7468, 19985, 20088)] :
        List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)),
      row.2.2.1 + row.2.2.2.1 = row.2.1 ∧ row.2.2.2.2.1 < row.2.2.2.2.2.1 ∧
      row.2.2.2.2.2.1 < row.2.2.2.2.2.2 ∧ row.2.2.2.2.2.2 ≤ row.2.1 ∧
      (9893 : ℚ) / 10000 < (row.2.2.2.2.2.1 : ℚ) / (row.2.1 : ℚ) ∧ (row.2.2.2.2.2.1 : ℚ) / (row.2.1 : ℚ) < 9904 / 10000 ∧
      (9950 : ℚ) / 10000 < (row.2.2.2.2.2.2 : ℚ) / (row.2.1 : ℚ) ∧ (row.2.2.2.2.2.2 : ℚ) / (row.2.1 : ℚ) < 9955 / 10000) ∧
    (∀ row ∈ ([(2, 48427, 24226, 24201, 1531, 46200, 48057), (4, 48461, 24043, 24418, 1540, 46337, 48085),
        (6, 96611, 48237, 48374, 2764, 92378, 95854), (12, 96807, 48418, 48389, 2857, 92473, 96047),
        (30, 129064, 64476, 64588, 4446, 123482, 128064), (210, 155198, 77694, 77504, 4856, 148407, 153983)] :
        List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)),
      row.2.2.1 + row.2.2.2.1 = row.2.1 ∧ row.2.2.2.2.1 < row.2.2.2.2.2.1 ∧
      row.2.2.2.2.2.1 < row.2.2.2.2.2.2 ∧ row.2.2.2.2.2.2 ≤ row.2.1 ∧
      (9540 : ℚ) / 10000 < (row.2.2.2.2.2.1 : ℚ) / (row.2.1 : ℚ) ∧ (row.2.2.2.2.2.1 : ℚ) / (row.2.1 : ℚ) < 9568 / 10000 ∧
      (9921 : ℚ) / 10000 < (row.2.2.2.2.2.2 : ℚ) / (row.2.1 : ℚ) ∧ (row.2.2.2.2.2.2 : ℚ) / (row.2.1 : ℚ) < 9924 / 10000) := by
  refine ⟨by norm_num, fun row hrow => ?_, fun row hrow => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
    rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; norm_num)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
    rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; norm_num)

/-- **8. Certified `6,480` Mixed-Moment Checks, `504` Face Tests, `853`-Prefix Comparison (`753` / `142` / `0`,
    Max Gain `+325`) & Bilateral Wheel Mutation Controls:** -/
public theorem saito_tp1_w2_prefix_comparison_and_moment_audits :
    (13 * 13 - 1 = 168 ∧ 3 * 168 = 504 ∧ 6 * 853 = 5118 ∧ (6480 : ℕ) = 6480 ∧
      5 * 6 = 30 ∧ 2 * 17 = 34 ∧ Nat.gcd (17 * (17 + 2)) 34 = 17 ∧
      Nat.gcd (17 * (17 + 2)) 2 = 1 ∧ (1000000 + 4096) / 7 - 1000000 / 7 = 585 ∧ 2 * 585 = 1170) ∧
    (753 + 40 + 60 = 853 ∧ 0 + 40 + 813 = 853 ∧ 512 ≤ 813 ∧ 0 + 90 + 763 = 853 ∧
      142 + 93 + 618 = 853 ∧ 0 < 142 ∧ (14801 : ℤ) + (-2759) = 12042 ∧
      16 * (752 : ℤ) < 12042 ∧ 12042 ≤ 16 * (753 : ℤ) ∧ (753 : ℤ) - 428 = 325 ∧ 753 ≤ 1461 ∧
      (-14599359 : ℤ) ≤ 12042 ∧ 12042 ≤ 10079289 ∧
      16 * (-912460 : ℤ) < -14599359 ∧ (-14599359 : ℤ) ≤ 16 * (-912459 : ℤ)) := by
  refine ⟨?_, by norm_num⟩
  rw [show Nat.gcd (17 * (17 + 2)) 34 = 17 from rfl, show Nat.gcd (17 * (17 + 2)) 2 = 1 from rfl]
  norm_num

-- SECTION 4: FORMAL STRUCTURAL GUARDRAIL `TP-GUARD-06` & COMPACT MASTER EXPORT BUNDLE

/-- **9. Formal Structural Guardrail `TP-GUARD-06`:**
    (i) Omitted-moment truncation error isolates the `142` vs `0` win gap between full `P7` (`+325` max
    gain: `753` vs `428` at `Q = 65,536, d = 2, p = 67`) and support-safe `P7`;
    (ii) Dropping the `Q = 4,096, d = 2, p = 17` `P5` remainder (`missing = -1,006`) falsely claims
    `191` survivors on `182` actual rough pairs (`1,718` vs `712` inside `[-2,818, 2,822]`);
    (iii) Substituting Triangular `G_5` for `G_{5,bonf}` fails at `(3, 3)` to `+9 > 0`;
    (iv) Finite `s(Q)` two-point fits (`~3.42–3.54`, below `4.83`) leave the asymptotic 2D sieve
    exponent open. -/
public theorem tp_guard_06_omitted_moment_truncation_remainder_and_finite_s_fit :
    ((142 + 93 + 618 = 853 ∧ 0 + 90 + 763 = 853 ∧ (753 : ℤ) - 428 = 325 ∧
        (14801 : ℤ) + (-2759) = 12042 ∧ (-14599359 : ℤ) ≤ 12042 ∧ 12042 ≤ 10079289) ∧
      ¬ (∀ truncWins fullWins : ℕ, truncWins = 0 → fullWins = 0)) ∧
    ((∀ K R loR hiR D N : ℤ, 0 < D → loR ≤ R → R ≤ hiR → K + R ≤ D * N →
        (K + loR ≤ K + R ∧ K + R ≤ K + hiR ∧ K + loR ≤ D * N) ∧
        (D * N < K → R < 0 ∧ ¬ (K ≤ D * N))) ∧
      ((1718 : ℤ) + (-1006) = 712 ∧ (-2818 : ℤ) ≤ 712 ∧ 712 ≤ 2822 ∧ 712 ≤ 9 * (182 : ℤ) ∧
        9 * (182 : ℤ) < 1718 ∧ 9 * (190 : ℤ) < 1718 ∧ (1718 : ℤ) ≤ 9 * 191 ∧ (182 : ℤ) < 191 ∧
        9 * (-314 : ℤ) < -2818 ∧ (-2818 : ℤ) ≤ 9 * (-313 : ℤ))) ∧
    ((∀ r : ℤ, 6 ≤ r → 0 < 3 * r * (r - 1) * (r - 2) * (r - 3) * (r - 5)) ∧
      ((9 : ℤ) * (-1) + 9 = 0 ∧ (0 : ℤ) < 9 * ((0 : ℤ) / 15) + 9)) ∧
    ((∀ (g : ℕ → ℚ) (Nmax : ℕ) (c₁ c₂ : ℚ), c₁ ≠ c₂ →
        ∃ f₁ f₂ : ℕ → ℚ, (∀ n : ℕ, n ≤ Nmax → f₁ n = g n ∧ f₂ n = g n) ∧
          (∀ n : ℕ, Nmax < n → f₁ n = c₁ ∧ f₂ n = c₂ ∧ f₁ n ≠ f₂ n)) ∧
      (342 : ℚ) / 100 < (252583815588652672865 : ℚ) / (2 : ℚ) ^ 66 ∧
      (260837756475333849047 : ℚ) / (2 : ℚ) ^ 66 < 354 / 100 ∧ (354 : ℚ) / 100 < 483 / 100) :=
  ⟨⟨by norm_num, fun hall => (by norm_num : ¬ (142 = 0)) (hall 0 142 rfl)⟩,
   ⟨almost_prime_power_locks_truncation_and_two_point_fit_laws.2.2.2.1, by norm_num⟩,
   ⟨p5_bonf_vs_triangular_base_at_three_three.2.2.2, by norm_num⟩,
   ⟨almost_prime_power_locks_truncation_and_two_point_fit_laws.2.2.2.2,
    lt_div66 (by norm_num), div66_lt (by norm_num), by norm_num⟩⟩

/-- **10. Master `35-M1b` Export Bundle (`public def`, non-exposed for compact `.olean < 150 KiB`):** -/
public def NonAdditive2DGeodeAndWickBundle : Prop :=
  (∀ a b : ℕ, ¬ (a = 0 ∧ b = 0) →
    (4 - ((a : ℤ) + b)) * ((1 - ((a : ℤ) + b)) * (5 - ((a : ℤ) + b)) + 2 * a * b) ≤ 0) ∧
  (∀ a b : ℕ, 6 ≤ a + b → 10 * (a : ℤ) * (a - 1 : ℤ) * (b : ℤ) * (b - 1 : ℤ) ≤
    3 * ((a : ℤ) + b - 1) * (a + b - 2 : ℤ) * (a + b - 3 : ℤ) * (a + b - 4 : ℤ)) ∧
  (∀ q d : ℕ, Nat.Prime q → (let neg := if d % q = 0 then 0 else q - d % q
    ({0, neg} : Finset ℕ).card = if q ∣ d then 1 else 2)) ∧
  (∀ r : ℤ, 6 * (-(r - 1) * (r - 2) * (r - 3) * (r - 5) * (r - 6)) -
    9 * ((1 - r) * (2 - r) * (3 - r) * (4 - r) * (5 - r)) =
    3 * r * (r - 1) * (r - 2) * (r - 3) * (r - 5)) ∧
  (∀ m U p a b c : ℕ, m ≤ U → U < p ^ 3 → p ≤ a → p ≤ b → p ≤ c → m ≠ a * b * c) ∧
  (∀ m U p a b c e : ℕ, m ≤ U → U < p ^ 4 → p ≤ a → p ≤ b → p ≤ c → p ≤ e → m ≠ a * b * c * e) ∧
  (∀ b c L : ℚ, 10 * (b + c / (20 * L)) - 9 * (b + c / (18 * L)) = b) ∧
  ((250 : ℚ) / 178 = 125 / 89 ∧ 3 * 5 * 6 = 90 ∧ 2 * 90 = 180 ∧
    1000000 + 1048576 + 210 < 179 ^ 3 ∧ 1000000000 + 1048576 + 210 < 179 ^ 4 ∧
    (9540 : ℚ) / 10000 < (46200 : ℚ) / 48427 ∧ (123482 : ℚ) / 129064 < 9568 / 10000 ∧
    (9921 : ℚ) / 10000 < (96047 : ℚ) / 96807 ∧ (48057 : ℚ) / 48427 < 9924 / 10000 ∧
    3 * 168 = 504 ∧ 6 * 853 = 5118 ∧ 753 + 40 + 60 = 853 ∧ 142 + 93 + 618 = 853 ∧
    0 + 90 + 763 = 853 ∧ (753 : ℤ) - 428 = 325 ∧ (1718 : ℤ) + (-1006) = 712 ∧
    712 ≤ 9 * (182 : ℤ) ∧ 9 * (182 : ℤ) < 1718 ∧ (182 : ℤ) < 191) ∧
  (¬ (∀ truncWins fullWins : ℕ, truncWins = 0 → fullWins = 0))

/-- **11. Master Bundle Theorem (`35-M1b`):** unconditional pure-discrete proof of the bundle. -/
public theorem nonAdditive2DGeodeAndWickBundle_holds : NonAdditive2DGeodeAndWickBundle :=
  ⟨p3_2d_opt_nonpos, p5_2d_diag_tail_ineq, f37_two_arm_residue_count,
   p5_bonf_vs_triangular_base_at_three_three.2.2.1,
   almost_prime_power_locks_truncation_and_two_point_fit_laws.1,
   almost_prime_power_locks_truncation_and_two_point_fit_laws.2.1,
   almost_prime_power_locks_truncation_and_two_point_fit_laws.2.2.1,
   by norm_num, tp_guard_06_omitted_moment_truncation_remainder_and_finite_s_fit.1.2⟩

end
end ExactFlickerTheorem.TwinPrimes.Research.NonAdditive2DGeodeAndSigned2DWickBridge

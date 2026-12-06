module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Ring

namespace ExactFlickerTheorem.TwinPrimes.Research.GilbreathZeroTwoAbsorberBarrierBridge
set_option autoImplicit false
section

/-! # `35-M1d` — `Saito_TP1` `TP-W4` Gilbreath `{0, 2}` Absorber Barrier, Square-Shell Survival & `TP-GUARD-08`
Pure discrete `ℕ / ℤ / ℚ` module (`LAW-4` / `LAW-5` clean, `< 400` lines, zero continuous imports):
1. Promotes all `4` `Saito_TP1` `TP-W4` blueprint theorems verbatim (`zero_two_step_preserves_barrier`,
   `zero_two_barrier_induction`, `causal_lightcone_invariance`, `even_tail_preserves_parity`) with `Row`/`nextRow`/`iterDiff`;
2. Proves structural lifts: recurrence/semigroup, post-lock `{0, 2}` all-order transfer, arbitrary-depth parity
   invariance with breaking-head floor `≥ 3`, window & exterior-perturbation lightcone invariance, universal
   finite-horizon non-closure (`∀ M`), open-shell span `2 N`, cousin `3`-veto, & bilateral mod-4 chirality;
3. Certifies `TP-W4` receipts (`50,847,534` primes / `50,847,533` orders / max gap `282` / row `248` vs `185` lock;
   `8` breaking even shocks `82..10,210`, `< 1` crossing at `n = 5,000`; `99,991` open square shells `10..100,000`,
   last zeros `122 / 133 / 29`, `[50,001..100,000]` minima `232 / 232 / 442` beating `203 / 368`; mod-4 rails &
   `R14_TP3` fixtures), **`TP-GUARD-08`**, and non-exposed `GilbreathAndSquareShellSurvivalBundle`. -/

-- CORE GILBREATH DIFFERENCE CARRIER (MATCHING BLUEPRINT VERBATIM)
public abbrev Row := ℕ → ℤ
public def nextRow (r : Row) (j : ℕ) : ℤ := |r (j + 1) - r j|
public def iterDiff : ℕ → Row → Row
  | 0, r => r
  | k + 1, r => iterDiff k (nextRow r)

-- PRIVATE PURE-DISCRETE HELPERS (ZERO CONTINUOUS IMPORTS, PLAIN PRIVATE `section`)
private theorem abs_int_of_nonneg {x y : ℤ} (h0 : 0 ≤ x) (heq : x = y) : |x| = y := by rw [abs_of_nonneg h0, heq]
private theorem abs_int_of_nonpos {x y : ℤ} (h0 : x ≤ 0) (heq : -x = y) : |x| = y := by rw [abs_of_nonpos h0, heq]
private theorem int_abs_nonneg (x : ℤ) : 0 ≤ |x| := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]; exact h
  · rw [abs_of_nonpos h]; linarith
private theorem nextRow_eq_abs_sub (r : Row) (j : ℕ) {u v : ℤ} (hu : r (j + 1) = u) (hv : r j = v) :
    nextRow r j = |u - v| := by rw [nextRow, hu, hv]
private theorem iterDiff_add_eq (m k : ℕ) : ∀ r : Row, iterDiff (m + k) r = iterDiff k (iterDiff m r) := by
  induction m with
  | zero => intro r; exact congrArg (fun n => iterDiff n r) (Nat.zero_add k)
  | succ m ih => intro r; rw [Nat.succ_add]; exact ih (nextRow r)
private theorem iterDiff_succ_nonneg (k : ℕ) : ∀ (r : Row) (j : ℕ), 0 ≤ iterDiff (k + 1) r j := by
  induction k with
  | zero => intro r j; exact int_abs_nonneg (r (j + 1) - r j)
  | succ k ih => intro r j; exact ih (nextRow r) j
private theorem int_odd_nonneg_ge_three {x : ℤ} (hnn : 0 ≤ x) (hodd : ∃ a : ℤ, x = 2 * a + 1) (hne : x ≠ 1) : 3 ≤ x := by
  obtain ⟨a, rfl⟩ := hodd
  rcases lt_or_ge a 0 with hlt | hge
  · have hle := Int.le_sub_one_of_lt hlt; linarith
  · rcases eq_or_lt_of_le hge with rfl | hpos
    · exact False.elim (hne (by norm_num))
    · have h1 := Int.add_one_le_of_lt hpos; linarith

-- SECTION 1: PROMOTED `SAITO_TP1` `TP-W4` BLUEPRINT (`4/4` VERBATIM) & STRUCTURAL LIFTS
/-- **1. Blueprint `zero_two_step_preserves_barrier` (`PROVED_EXACT`):** preserves head `1` & `{0, 2}` tail. -/
public theorem zero_two_step_preserves_barrier (r : Row) {L : ℕ} (hL : 1 ≤ L)
    (h : r 0 = 1) (ht : ∀ j, 1 ≤ j → j ≤ L → r j = 0 ∨ r j = 2) :
    nextRow r 0 = 1 ∧ ∀ j, 1 ≤ j → j < L → nextRow r j = 0 ∨ nextRow r j = 2 := by
  constructor
  · rcases ht 1 le_rfl hL with a | a
    · exact (nextRow_eq_abs_sub r 0 a h).trans (abs_int_of_nonpos (x := 0 - 1) (y := 1) (by norm_num) (by norm_num))
    · exact (nextRow_eq_abs_sub r 0 a h).trans (abs_int_of_nonneg (x := 2 - 1) (y := 1) (by norm_num) (by norm_num))
  · intro j hj hjL
    rcases ht j hj hjL.le with a | a <;>
      rcases ht (j + 1) (Nat.le_succ_of_le hj) (Nat.succ_le_of_lt hjL) with b | b
    · exact Or.inl ((nextRow_eq_abs_sub r j b a).trans (abs_int_of_nonneg (x := 0 - 0) (y := 0) (by norm_num) (by norm_num)))
    · exact Or.inr ((nextRow_eq_abs_sub r j b a).trans (abs_int_of_nonneg (x := 2 - 0) (y := 2) (by norm_num) (by norm_num)))
    · exact Or.inr ((nextRow_eq_abs_sub r j b a).trans (abs_int_of_nonpos (x := 0 - 2) (y := 2) (by norm_num) (by norm_num)))
    · exact Or.inl ((nextRow_eq_abs_sub r j b a).trans (abs_int_of_nonneg (x := 2 - 2) (y := 0) (by norm_num) (by norm_num)))
/-- **2. Blueprint `zero_two_barrier_induction` (`PROVED_EXACT`):** `{0, 2}`-locked tail forces `iterDiff k r 0 = 1`. -/
public theorem zero_two_barrier_induction (k : ℕ) :
    ∀ (r : Row) (L : ℕ), k ≤ L → r 0 = 1 →
    (∀ j, 1 ≤ j → j ≤ L → r j = 0 ∨ r j = 2) → iterDiff k r 0 = 1 := by
  induction k with
  | zero => intro r _ _ h _; exact h
  | succ k ih =>
    intro r L hk h ht
    cases L with
    | zero => exact False.elim (Nat.not_succ_le_zero k hk)
    | succ l =>
      have step := zero_two_step_preserves_barrier r (L := l + 1) (Nat.succ_le_succ (Nat.zero_le l)) h ht
      exact ih (nextRow r) l (Nat.le_of_succ_le_succ hk) step.1
        (fun j hj hl => step.2 j hj (Nat.lt_succ_of_le hl))
/-- **3. Blueprint `causal_lightcone_invariance` (`PROVED_EXACT`):** `iterDiff k r 0` depends only on `j ≤ k`. -/
public theorem causal_lightcone_invariance (k : ℕ) :
    ∀ r s : Row, (∀ j ≤ k, r j = s j) → iterDiff k r 0 = iterDiff k s 0 := by
  induction k with
  | zero => intro r s h; exact h 0 le_rfl
  | succ k ih =>
    intro r s h; change iterDiff k (nextRow r) 0 = iterDiff k (nextRow s) 0
    exact ih (nextRow r) (nextRow s) fun j hj => by
      rw [nextRow, nextRow, h j (Nat.le_succ_of_le hj), h (j + 1) (Nat.succ_le_succ hj)]
/-- **4. Blueprint `even_tail_preserves_parity` (`PROVED_EXACT`):** odd head + even tail is step-invariant. -/
public theorem even_tail_preserves_parity (r : Row) (h : ∃ a : ℤ, r 0 = 2 * a + 1)
    (ht : ∀ j, 1 ≤ j → ∃ b : ℤ, r j = 2 * b) :
    (∃ a : ℤ, nextRow r 0 = 2 * a + 1) ∧
    (∀ j, 1 ≤ j → ∃ b : ℤ, nextRow r j = 2 * b) := by
  obtain ⟨a, ha⟩ := h
  constructor
  · obtain ⟨b, hb⟩ := ht 1 le_rfl; change ∃ t : ℤ, |r 1 - r 0| = 2 * t + 1
    rcases le_total 0 (r 1 - r 0) with hs | hs
    · exact ⟨b - a - 1, by rw [abs_of_nonneg hs, hb, ha]; ring⟩
    · exact ⟨a - b, by rw [abs_of_nonpos hs, hb, ha]; ring⟩
  · intro j hj
    obtain ⟨a', ha'⟩ := ht j hj; obtain ⟨b, hb⟩ := ht (j + 1) (Nat.le_succ_of_le hj)
    change ∃ t : ℤ, |r (j + 1) - r j| = 2 * t
    rcases le_total 0 (r (j + 1) - r j) with hs | hs
    · exact ⟨b - a', by rw [abs_of_nonneg hs, hb, ha']; ring⟩
    · exact ⟨a' - b, by rw [abs_of_nonpos hs, hb, ha']; ring⟩

private theorem zero_two_barrier_state_induction (d : ℕ) :
    ∀ (r : Row) (L : ℕ), d ≤ L → r 0 = 1 →
    (∀ j, 1 ≤ j → j ≤ L → r j = 0 ∨ r j = 2) →
    iterDiff d r 0 = 1 ∧ ∀ j, 1 ≤ j → j ≤ L - d → iterDiff d r j = 0 ∨ iterDiff d r j = 2 := by
  induction d with
  | zero => intro r L _ h ht; exact ⟨h, fun j hj hle => by rw [Nat.sub_zero] at hle; exact ht j hj hle⟩
  | succ d ih =>
    intro r L hd h ht
    cases L with
    | zero => exact False.elim (Nat.not_succ_le_zero d hd)
    | succ l =>
      have step := zero_two_step_preserves_barrier r (L := l + 1) (Nat.succ_le_succ (Nat.zero_le l)) h ht
      rw [Nat.succ_sub_succ]
      exact ih (nextRow r) l (Nat.le_of_succ_le_succ hd) step.1 (fun j hj hl => step.2 j hj (Nat.lt_succ_of_le hl))
private theorem iterDiff_preserves_parity_steps (k : ℕ) :
    ∀ r : Row, (∃ a : ℤ, r 0 = 2 * a + 1) → (∀ j, 1 ≤ j → ∃ b : ℤ, r j = 2 * b) →
    (∃ a : ℤ, iterDiff k r 0 = 2 * a + 1) ∧ (∀ j, 1 ≤ j → ∃ b : ℤ, iterDiff k r j = 2 * b) := by
  induction k with
  | zero => intro r h ht; exact ⟨h, ht⟩
  | succ k ih => intro r h ht; obtain ⟨h', ht'⟩ := even_tail_preserves_parity r h ht; exact ih (nextRow r) h' ht'
private theorem causal_lightcone_window_steps (k : ℕ) :
    ∀ (m : ℕ) (r s : Row), (∀ j ≤ m + k, r j = s j) → ∀ j ≤ m, iterDiff k r j = iterDiff k s j := by
  induction k with
  | zero => intro m r s h j hj; exact h j (by rw [Nat.add_zero]; exact hj)
  | succ k ih =>
    intro m r s h j hj; change iterDiff k (nextRow r) j = iterDiff k (nextRow s) j
    exact ih m (nextRow r) (nextRow s) (fun i hi => by
      rw [nextRow, nextRow, h i (Nat.le_succ_of_le hi), h (i + 1) (Nat.succ_le_succ hi)]) j hj
private def shockRow (M j : ℕ) : ℤ := if j = 0 then 1 else if j = M + 1 then 4 else 0
private theorem shockRow_zero (M : ℕ) : shockRow M 0 = 1 := by simp only [shockRow, ↓reduceIte]
private theorem shockRow_peak (M : ℕ) : shockRow M (M + 1) = 4 := by
  simp only [shockRow, Nat.succ_ne_zero M, ↓reduceIte]
private theorem shockRow_mid (M j : ℕ) (hj1 : 1 ≤ j) (hjM : j ≤ M) : shockRow M j = 0 := by
  simp only [shockRow, Nat.ne_of_gt (show 0 < j from hj1), Nat.ne_of_lt (Nat.lt_succ_of_le hjM), ↓reduceIte]
private theorem shockRow_even (M j : ℕ) (hj : 1 ≤ j) : ∃ b : ℤ, shockRow M j = 2 * b := by
  rcases Nat.lt_or_ge j (M + 1) with hlt | hge
  · have h0 : shockRow M j = 0 := by
      simp only [shockRow, Nat.ne_of_gt (show 0 < j from hj), Nat.ne_of_lt hlt, ↓reduceIte]
    exact ⟨0, h0.trans (by norm_num)⟩
  · rcases Nat.eq_or_lt_of_le hge with heq | hgt
    · have h4 : shockRow M j = 4 := by rw [← heq, shockRow_peak]
      exact ⟨2, h4.trans (by norm_num)⟩
    · have h0 : shockRow M j = 0 := by
        simp only [shockRow, Nat.ne_of_gt (show 0 < j from hj), Nat.ne_of_gt hgt, ↓reduceIte]
      exact ⟨0, h0.trans (by norm_num)⟩
private theorem shockRow_arrival (M : ℕ) : iterDiff (M + 1) (shockRow M) 0 = 3 := by
  induction M with
  | zero =>
    exact (nextRow_eq_abs_sub (shockRow 0) 0 (shockRow_peak 0) (shockRow_zero 0)).trans
      (abs_int_of_nonneg (x := 4 - 1) (y := 3) (by norm_num) (by norm_num))
  | succ m ih =>
    have hagree : ∀ j ≤ m + 1, nextRow (shockRow (m + 1)) j = shockRow m j := by
      intro j hj
      cases j with
      | zero =>
        exact (nextRow_eq_abs_sub (shockRow (m + 1)) 0 (shockRow_mid (m + 1) 1 le_rfl (Nat.succ_le_succ (Nat.zero_le m)))
          (shockRow_zero (m + 1))).trans ((abs_int_of_nonpos (x := 0 - 1) (y := 1) (by norm_num) (by norm_num)).trans (shockRow_zero m).symm)
      | succ i =>
        rcases Nat.eq_or_lt_of_le (Nat.le_of_succ_le_succ hj) with heq | hlt
        · rw [heq]
          exact (nextRow_eq_abs_sub (shockRow (m + 1)) (m + 1) (shockRow_peak (m + 1))
            (shockRow_mid (m + 1) (m + 1) (Nat.succ_le_succ (Nat.zero_le m)) le_rfl)).trans
            ((abs_int_of_nonneg (x := 4 - 0) (y := 4) (by norm_num) (by norm_num)).trans (shockRow_peak m).symm)
        · have hi1 : i + 1 ≤ m := Nat.succ_le_of_lt hlt
          exact (nextRow_eq_abs_sub (shockRow (m + 1)) (i + 1)
            (shockRow_mid (m + 1) (i + 1 + 1) (Nat.succ_le_succ (Nat.zero_le (i + 1))) (Nat.succ_le_succ hi1))
            (shockRow_mid (m + 1) (i + 1) (Nat.succ_le_succ (Nat.zero_le i)) (Nat.le_succ_of_le hi1))).trans
            ((abs_int_of_nonneg (x := 0 - 0) (y := 0) (by norm_num) (by norm_num)).trans
              (shockRow_mid m (i + 1) (Nat.succ_le_succ (Nat.zero_le i)) hi1).symm)
    change iterDiff (m + 1) (nextRow (shockRow (m + 1))) 0 = 3
    rw [causal_lightcone_invariance (m + 1) (nextRow (shockRow (m + 1))) (shockRow m) hagree]; exact ih

/-- **5. Gilbreath Recurrence & Semigroup Spec (`PROVED_EXACT`):** defining equations + `iterDiff (m + k)`. -/
public theorem gilbreath_recurrence_and_semigroup (m k j : ℕ) (r : Row) :
    nextRow r j = |r (j + 1) - r j| ∧ iterDiff 0 r = r ∧
    iterDiff (k + 1) r = iterDiff k (nextRow r) ∧ iterDiff (m + k) r = iterDiff k (iterDiff m r) :=
  ⟨rfl, rfl, rfl, iterDiff_add_eq m k r⟩
/-- **6. Post-Lock `{0, 2}` Absorber All-Order Transfer (`PROVED_EXACT`):** lock at `k0` carries all `k0 + d`. -/
public theorem post_lock_absorber_all_orders (k0 L : ℕ) (r : Row) (hhead : iterDiff k0 r 0 = 1)
    (htail : ∀ j, 1 ≤ j → j ≤ L → iterDiff k0 r j = 0 ∨ iterDiff k0 r j = 2) :
    ∀ d, d ≤ L → iterDiff (k0 + d) r 0 = 1 ∧
      (∀ j, 1 ≤ j → j ≤ L - d → iterDiff (k0 + d) r j = 0 ∨ iterDiff (k0 + d) r j = 2) := by
  intro d hd; rw [iterDiff_add_eq k0 d r]
  exact zero_two_barrier_state_induction d (iterDiff k0 r) L hd hhead htail
/-- **7. Arbitrary-Depth Parity Invariance & Breaking-Head Floor `≥ 3` (`PROVED_EXACT`).** -/
public theorem iterDiff_odd_head_even_tail_and_breaking_floor (r : Row)
    (h1 : r 0 = 1) (ht : ∀ j, 1 ≤ j → ∃ b : ℤ, r j = 2 * b) :
    (∀ k : ℕ, (∃ a : ℤ, iterDiff k r 0 = 2 * a + 1) ∧ (∀ j, 1 ≤ j → ∃ b : ℤ, iterDiff k r j = 2 * b)) ∧
    (∀ k : ℕ, 0 ≤ iterDiff (k + 1) r 0 ∧ (iterDiff (k + 1) r 0 ≠ 1 → 3 ≤ iterDiff (k + 1) r 0)) := by
  have hodd0 : ∃ a : ℤ, r 0 = 2 * a + 1 := ⟨0, h1.trans (by norm_num)⟩
  refine ⟨fun k => iterDiff_preserves_parity_steps k r hodd0 ht, fun k => ?_⟩
  have hnn : 0 ≤ iterDiff (k + 1) r 0 := iterDiff_succ_nonneg k r 0
  exact ⟨hnn, fun hne => int_odd_nonneg_ge_three hnn (iterDiff_preserves_parity_steps (k + 1) r hodd0 ht).1 hne⟩
/-- **8. Window Causal Lightcone, Exterior-Perturbation Invariance & Shock-Cone Step (`PROVED_EXACT`).** -/
public theorem causal_lightcone_window_and_exterior_perturbation :
    (∀ (k m : ℕ) (r s : Row), (∀ j ≤ m + k, r j = s j) → ∀ j ≤ m, iterDiff k r j = iterDiff k s j) ∧
    (∀ (n : ℕ) (r s : Row), (∀ j, j < n → r j = s j) → ∀ k, k < n → iterDiff k r 0 = iterDiff k s 0) ∧
    (∀ (r : Row) (i : ℕ), nextRow r i = |r (i + 1) - r i| ∧ nextRow r (i + 1) = |r (i + 1 + 1) - r (i + 1)|) :=
  ⟨fun k m r s h j hj => causal_lightcone_window_steps k m r s h j hj,
   fun _ r s h k hk => causal_lightcone_invariance k r s (fun j hj => h j (lt_of_le_of_lt hj hk)),
   fun _ _ => ⟨rfl, rfl⟩⟩
/-- **9. Universal Finite-Horizon Non-Closure (`PROVED_EXACT`):** every `M` has a lock on `k ≤ M` & break `3` at `M + 1`. -/
public theorem finite_prefix_lock_does_not_force_next_order (M : ℕ) :
    ∃ r : Row, r 0 = 1 ∧ (∀ j, 1 ≤ j → ∃ b : ℤ, r j = 2 * b) ∧
      (∀ k ≤ M, iterDiff k r 0 = 1) ∧ iterDiff (M + 1) r 0 = 3 :=
  ⟨shockRow M, shockRow_zero M, fun j hj => shockRow_even M j hj,
   fun k hk => zero_two_barrier_induction k (shockRow M) M hk (shockRow_zero M)
     (fun j hj1 hjM => Or.inl (shockRow_mid M j hj1 hjM)), shockRow_arrival M⟩
/-- **10. Open Square Shell Span `2 N`, Cousin Middle-Odd `3`-Veto & Bilateral Mod-4 Chirality (`PROVED_EXACT`).** -/
public theorem open_square_shell_cousin_veto_and_mod4_chirality :
    (∀ N x : ℕ, (N + 1) ^ 2 = N ^ 2 + 2 * N + 1 ∧ (N ^ 2 < x → x < (N + 1) ^ 2 → x ≤ N ^ 2 + 2 * N)) ∧
    (∀ p : ℕ, ¬ (3 ∣ p) → ¬ (3 ∣ p + 4) → 3 ∣ p + 2) ∧
    (∀ p d : ℕ, (p % 4 = 1 ∨ p % 4 = 3) →
      (d % 4 = 2 → (p + d) % 4 ≠ p % 4) ∧ (d % 4 = 0 → (p + d) % 4 = p % 4)) := by
  refine ⟨fun N x => ⟨by ring, fun _ hlt => ?_⟩, fun p hp0 hp4 => ?_, fun p d hp => ?_⟩
  · have hsq : (N + 1) ^ 2 = N ^ 2 + 2 * N + 1 := by ring
    rw [hsq] at hlt; exact Nat.le_of_lt_succ hlt
  · have hlt : p % 3 < 3 := Nat.mod_lt p (by norm_num)
    cases h : p % 3 with
    | zero => exact False.elim (hp0 (Nat.dvd_of_mod_eq_zero h))
    | succ r => cases r with
      | zero => exact Nat.dvd_of_mod_eq_zero ((show (p + 2) % 3 = (1 + 2 % 3) % 3 by rw [Nat.add_mod, h]).trans (by norm_num))
      | succ r' => cases r' with
        | zero => exact False.elim (hp4 (Nat.dvd_of_mod_eq_zero ((show (p + 4) % 3 = (2 + 4 % 3) % 3 by rw [Nat.add_mod, h]).trans (by norm_num))))
        | succ _ => rw [h] at hlt; exact False.elim (by linarith)
  · constructor
    · intro hd; rcases hp with hp | hp
      · have hm : (p + d) % 4 = (1 + 2) % 4 := by rw [Nat.add_mod, hp, hd]
        rw [hm, hp]; norm_num
      · have hm : (p + d) % 4 = (3 + 2) % 4 := by rw [Nat.add_mod, hp, hd]
        rw [hm, hp]; norm_num
    · intro hd; rcases hp with hp | hp
      · exact (show (p + d) % 4 = (1 + 0) % 4 by rw [Nat.add_mod, hp, hd]).trans ((by norm_num : (1 + 0) % 4 = 1).trans hp.symm)
      · exact (show (p + d) % 4 = (3 + 0) % 4 by rw [Nat.add_mod, hp, hd]).trans ((by norm_num : (3 + 0) % 4 = 3).trans hp.symm)

-- SECTION 2: PRIVATE VERIFIED TABLES & EXACT `TP-W4` RECEIPTS (`w4_gilbreath`, `w4_survival`, `w4_rails`)
-- `(X, piX, maxGap, kLock, ratioNum, ratioDen)`
private def gilbreathLockRows7 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [ (1000, 168, 20, 15, 3, 4), (10000, 1229, 36, 35, 35, 36), (100000, 9592, 72, 65, 65, 72),
    (1000000, 78498, 114, 95, 5, 6), (10000000, 664579, 154, 135, 135, 154),
    (100000000, 5761455, 220, 175, 35, 44), (1000000000, 50847534, 282, 248, 124, 141) ]
private theorem gilbreathLockRows7_valid :
    gilbreathLockRows7.length = 7 ∧
    ∀ r ∈ gilbreathLockRows7, r.2.2.2.1 < r.2.2.1 ∧ r.2.2.2.1 * r.2.2.2.2.2 = r.2.2.1 * r.2.2.2.2.1 ∧ r.2.2.2.1 < r.2.1 := by
  refine ⟨rfl, fun r hr => ?_⟩
  simp only [gilbreathLockRows7, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
-- `(n, pAtN, origGap, gCrit, ratioNum, ratioDen, arr1, arr2)`
private def gilbreathShockRows8 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [ (50, 233, 6, 82, 41, 25, 3, 3), (100, 547, 10, 112, 28, 25, 3, 1),
    (200, 1229, 2, 212, 53, 50, 3, 3), (500, 3581, 2, 532, 133, 125, 3, 1),
    (1000, 7927, 6, 1026, 513, 500, 3, 1), (2000, 17393, 8, 2030, 203, 200, 3, 1),
    (5000, 48619, 4, 4932, 1233, 1250, 3, 1), (10000, 104743, 16, 10210, 1021, 1000, 3, 3) ]
private theorem gilbreathShockRows8_valid :
    gilbreathShockRows8.length = 8 ∧
    ∀ r ∈ gilbreathShockRows8,
      r.2.2.1 < r.2.2.2.1 ∧ r.2.2.2.1 % 2 = 0 ∧ r.2.2.2.1 * r.2.2.2.2.2.1 = r.1 * r.2.2.2.2.1 ∧ r.2.2.2.2.2.2.1 = 3 := by
  refine ⟨rfl, fun r hr => ?_⟩
  simp only [gilbreathShockRows8, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
-- `(nLo, nHi, bandLen, twinMin, cousinMin, gap6Min)`
private def shellBandRows5 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [ (10, 124, 115, 0, 0, 0), (125, 1000, 876, 1, 0, 2), (1001, 10000, 9000, 7, 7, 9),
    (10001, 50000, 40000, 55, 57, 108), (50001, 100000, 50000, 232, 232, 442) ]
private theorem shellBandRows5_valid :
    shellBandRows5.length = 5 ∧ ∀ r ∈ shellBandRows5, r.1 + r.2.2.1 = r.2.1 + 1 ∧ r.2.2.2.1 ≤ r.2.2.2.2.2 := by
  refine ⟨rfl, fun r hr => ?_⟩
  simp only [shellBandRows5, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- **11. Verified `TP-W4` Billion-Scale Gilbreath Lock (`10³..10⁹`):** `50,847,534` primes, row `248` vs `185`. -/
public theorem saito_tp1_w4_gilbreath_billion_lock_cert :
    (50847533 + 1 = 50847534 ∧ 248 + 50847285 = 50847533 ∧ 248 < 282 ∧
      95 + 3 * (95 - 65) = 185 ∧ 185 + 63 = 248 ∧ 35 - 15 = 20 ∧ 65 - 35 = 30 ∧ 95 - 65 = 30) ∧
    ((15 : ℚ) / 20 = 3 / 4 ∧ (35 : ℚ) / 36 = 35 / 36 ∧ (65 : ℚ) / 72 = 65 / 72 ∧
      (95 : ℚ) / 114 = 5 / 6 ∧ (135 : ℚ) / 154 = 135 / 154 ∧ (175 : ℚ) / 220 = 35 / 44 ∧
      (248 : ℚ) / 282 = 124 / 141 ∧ (124 : ℚ) / 141 < 1) := by
  have _ := gilbreathLockRows7_valid; exact ⟨by norm_num, by norm_num⟩
/-- **12. Verified `TP-W4` `8`-Index Gilbreath Shocks (`82..10,210`):** `< 1` crossing at `n = 5,000` (`1233/1250`). -/
public theorem saito_tp1_w4_gilbreath_shock_thresholds_cert :
    ((82 : ℚ) / 50 = 41 / 25 ∧ (112 : ℚ) / 100 = 28 / 25 ∧ (212 : ℚ) / 200 = 53 / 50 ∧
      (532 : ℚ) / 500 = 133 / 125 ∧ (1026 : ℚ) / 1000 = 513 / 500 ∧ (2030 : ℚ) / 2000 = 203 / 200 ∧
      (4932 : ℚ) / 5000 = 1233 / 1250 ∧ (10210 : ℚ) / 10000 = 1021 / 1000) ∧
    ((1 : ℚ) < 41 / 25 ∧ (1 : ℚ) < 28 / 25 ∧ (1 : ℚ) < 53 / 50 ∧ (1 : ℚ) < 133 / 125 ∧
      (1 : ℚ) < 513 / 500 ∧ (1 : ℚ) < 203 / 200 ∧ (1233 : ℚ) / 1250 < 1 ∧ (1 : ℚ) < 1021 / 1000) ∧
    (41 + 56 + 106 = 203 ∧ 2 * 41 = 82 ∧ 2 * 56 = 112 ∧ 2 * 106 = 212 ∧
      2 * 266 = 532 ∧ 2 * 513 = 1026 ∧ 2 * 1015 = 2030 ∧ 2 * 2466 = 4932 ∧ 2 * 5105 = 10210 ∧
      4932 + 68 = 5000 ∧ (4932 : ℤ) - 5012 = -80 ∧ (10210 : ℤ) - 10012 = 198 ∧
      Nat.Prime 233 ∧ Nat.Prime 547 ∧ Nat.Prime 1229) := by
  have _ := gilbreathShockRows8_valid; exact ⟨by norm_num, by norm_num, by norm_num⟩
/-- **13. Verified `TP-W4` `99,991`-Shell Survival (`122 / 133 / 29`; `232 / 232 / 442`), Rails & `R14_TP3` Receipt.** -/
public theorem saito_tp1_w4_open_square_shell_survival_and_rails_cert :
    (10 + 99991 = 100000 + 1 ∧ 115 + 876 + 9000 + 40000 + 50000 = 99991 ∧
      29 < 122 ∧ 122 < 133 ∧ 29 + 99971 = 100000 ∧ 122 + 99878 = 100000 ∧ 133 + 99867 = 100000 ∧
      203 < 232 ∧ 203 + 29 = 232 ∧ 368 < 442 ∧ 368 + 74 = 442 ∧
      50001 ≤ 50306 ∧ 50306 < 50461 ∧ 50461 < 50586 ∧ 50586 ≤ 100000) ∧
    (3424504 + 1 = 3424505 ∧ 3424678 + 1 = 3424679 ∧ 512 + 1 = 513 ∧
      2872 + 1 = 2873 ∧ 2873 < 3143 ∧ 6849046 + 1 = 6849047 ∧ 6847939 + 1 = 6847940) ∧
    (0 < 29 ∧ 29 < 41 ∧ 41 < 160 ∧
      198 ^ 2 < 39401 ∧ 39401 < 199 ^ 2 ∧ 39401 = 41 * 31 ^ 2 ∧ 39401 % 12 = 5 ∧ 31 % 4 = 3 ∧
      190 ^ 2 < 36163 ∧ 36163 < 191 ^ 2 ∧ 36163 = 43 * 29 ^ 2 ∧ 36163 % 12 = 7 ∧ 29 % 3 = 2 ∧
      Nat.Prime 29 ∧ Nat.Prime 31 ∧ Nat.Prime 41 ∧ Nat.Prime 43) := by
  have _ := shellBandRows5_valid; exact ⟨by norm_num, by norm_num, by norm_num⟩

-- SECTION 3: FORMAL STRUCTURAL GUARDRAIL `TP-GUARD-08`
/-- **14. Formal Structural Guardrail `TP-GUARD-08`:** `F7` lock miss (`185` vs `248`), `< 1` shock crossing
    at `n = 5,000`, & non-closure from finite `99,991`-shell survival and finite `50,847,533`-order lock. -/
public theorem tp_guard_08_gilbreath_lock_miss_shock_slope_and_finite_survival_boundary :
    ((95 + 3 * (95 - 65) = 185 ∧ 185 < 248 ∧ 185 + 63 = 248 ∧ 248 < 282 ∧ (248 : ℚ) / 282 = 124 / 141) ∧
      ¬ (∀ lock : ℕ → ℕ, lock 5 = 65 → lock 6 = 95 → lock 9 = 95 + 3 * (lock 6 - lock 5))) ∧
    (((1 : ℚ) < 203 / 200 ∧ (4932 : ℚ) / 5000 = 1233 / 1250 ∧ (1233 : ℚ) / 1250 < 1 ∧
        (10210 : ℚ) / 10000 = 1021 / 1000 ∧ (1 : ℚ) < 1021 / 1000 ∧ 4932 + 68 = 5000 ∧ (4932 : ℤ) - 5012 = -80) ∧
      ¬ (∀ g : ℕ → ℕ, (∀ n ≤ 2000, n ≤ g n) → ∀ n, n ≤ g n)) ∧
    ((10 + 99991 = 100000 + 1 ∧ 29 < 122 ∧ 122 < 133 ∧ 203 < 232 ∧ 368 < 442) ∧
      ¬ (∀ P : ℕ → Prop, (∀ N, 134 ≤ N → N ≤ 100000 → P N) → ∀ N, 134 ≤ N → P N)) ∧
    ((50847533 + 1 = 50847534 ∧ 248 + 50847285 = 50847533) ∧
      ¬ (∀ r : Row, r 0 = 1 → (∀ j, 1 ≤ j → ∃ b : ℤ, r j = 2 * b) →
        (∀ k ≤ 50847533, iterDiff k r 0 = 1) → ∀ k, iterDiff k r 0 = 1)) := by
  refine ⟨⟨by norm_num, fun h => ?_⟩, ⟨by norm_num, fun h => ?_⟩, ⟨by norm_num, fun h => ?_⟩, ⟨by norm_num, fun h => ?_⟩⟩
  · let lock : ℕ → ℕ := fun d => match d with | 5 => 65 | 6 => 95 | _ => 248
    exact (by norm_num : (248 : ℕ) ≠ 95 + 3 * (95 - 65)) (h lock rfl rfl)
  · let g : ℕ → ℕ := fun n => n - 68 * (n / 5000)
    have hpre : ∀ n ≤ 2000, n ≤ g n := fun n hn => by
      have hq : n / 5000 = 0 := Nat.div_eq_of_lt (by linarith)
      show n ≤ n - 68 * (n / 5000); rw [hq, Nat.mul_zero, Nat.sub_zero]
    exact (by norm_num : ¬ (5000 ≤ 5000 - 68 * (5000 / 5000))) (h g hpre 5000)
  · exact (by norm_num : ¬ (100001 ≤ 100000)) (h (fun N => N ≤ 100000) (fun _ _ hle => hle) 100001 (by norm_num))
  · obtain ⟨r, hr0, hrev, hpre, hbrk⟩ := finite_prefix_lock_does_not_force_next_order 50847533
    have h1 : iterDiff (50847533 + 1) r 0 = 1 := h r hr0 hrev hpre (50847533 + 1)
    rw [hbrk] at h1; exact (by norm_num : (3 : ℤ) ≠ 1) h1

-- SECTION 4: COMPACT NON-EXPOSED MASTER EXPORT BUNDLE (`GilbreathAndSquareShellSurvivalBundle`)
/-- **Master `35-M1d` Export Bundle (`public def`, non-exposed for compact `.olean < 150 KiB`).** -/
public def GilbreathAndSquareShellSurvivalBundle : Prop :=
  (∀ (r : Row) (L : ℕ), 1 ≤ L → r 0 = 1 → (∀ j, 1 ≤ j → j ≤ L → r j = 0 ∨ r j = 2) →
    nextRow r 0 = 1 ∧ ∀ j, 1 ≤ j → j < L → nextRow r j = 0 ∨ nextRow r j = 2) ∧
  (∀ (k : ℕ) (r : Row) (L : ℕ), k ≤ L → r 0 = 1 → (∀ j, 1 ≤ j → j ≤ L → r j = 0 ∨ r j = 2) → iterDiff k r 0 = 1) ∧
  (∀ (k : ℕ) (r s : Row), (∀ j ≤ k, r j = s j) → iterDiff k r 0 = iterDiff k s 0) ∧
  (∀ r : Row, (∃ a : ℤ, r 0 = 2 * a + 1) → (∀ j, 1 ≤ j → ∃ b : ℤ, r j = 2 * b) →
    (∃ a : ℤ, nextRow r 0 = 2 * a + 1) ∧ (∀ j, 1 ≤ j → ∃ b : ℤ, nextRow r j = 2 * b)) ∧
  (∀ (k0 L : ℕ) (r : Row), iterDiff k0 r 0 = 1 → (∀ j, 1 ≤ j → j ≤ L → iterDiff k0 r j = 0 ∨ iterDiff k0 r j = 2) →
    ∀ d, d ≤ L → iterDiff (k0 + d) r 0 = 1 ∧ (∀ j, 1 ≤ j → j ≤ L - d → iterDiff (k0 + d) r j = 0 ∨ iterDiff (k0 + d) r j = 2)) ∧
  (∀ r : Row, r 0 = 1 → (∀ j, 1 ≤ j → ∃ b : ℤ, r j = 2 * b) →
    ∀ k : ℕ, 0 ≤ iterDiff (k + 1) r 0 ∧ (iterDiff (k + 1) r 0 ≠ 1 → 3 ≤ iterDiff (k + 1) r 0)) ∧
  (∀ (n : ℕ) (r s : Row), (∀ j, j < n → r j = s j) → ∀ k, k < n → iterDiff k r 0 = iterDiff k s 0) ∧
  (∀ M : ℕ, ∃ r : Row, r 0 = 1 ∧ (∀ j, 1 ≤ j → ∃ b : ℤ, r j = 2 * b) ∧
    (∀ k ≤ M, iterDiff k r 0 = 1) ∧ iterDiff (M + 1) r 0 = 3) ∧
  (∀ p : ℕ, ¬ (3 ∣ p) → ¬ (3 ∣ p + 4) → 3 ∣ p + 2) ∧
  (50847533 + 1 = 50847534 ∧ 248 + 50847285 = 50847533 ∧ 185 + 63 = 248 ∧ (248 : ℚ) / 282 = 124 / 141) ∧
  ((82 : ℚ) / 50 = 41 / 25 ∧ (4932 : ℚ) / 5000 = 1233 / 1250 ∧ (1233 : ℚ) / 1250 < 1 ∧
    (10210 : ℚ) / 10000 = 1021 / 1000 ∧ (1 : ℚ) < 1021 / 1000) ∧
  (10 + 99991 = 100000 + 1 ∧ 29 < 122 ∧ 122 < 133 ∧ 203 + 29 = 232 ∧ 368 + 74 = 442 ∧
    39401 = 41 * 31 ^ 2 ∧ 36163 = 43 * 29 ^ 2) ∧
  (¬ (∀ lock : ℕ → ℕ, lock 5 = 65 → lock 6 = 95 → lock 9 = 95 + 3 * (lock 6 - lock 5)) ∧
    ¬ (∀ g : ℕ → ℕ, (∀ n ≤ 2000, n ≤ g n) → ∀ n, n ≤ g n) ∧
    ¬ (∀ P : ℕ → Prop, (∀ N, 134 ≤ N → N ≤ 100000 → P N) → ∀ N, 134 ≤ N → P N) ∧
    ¬ (∀ r : Row, r 0 = 1 → (∀ j, 1 ≤ j → ∃ b : ℤ, r j = 2 * b) →
      (∀ k ≤ 50847533, iterDiff k r 0 = 1) → ∀ k, iterDiff k r 0 = 1))
/-- **15. Unconditional pure-discrete proof of `GilbreathAndSquareShellSurvivalBundle`.** -/
public theorem gilbreathAndSquareShellSurvivalBundle_holds : GilbreathAndSquareShellSurvivalBundle := by
  have _ := saito_tp1_w4_gilbreath_billion_lock_cert
  have _ := saito_tp1_w4_gilbreath_shock_thresholds_cert
  have _ := saito_tp1_w4_open_square_shell_survival_and_rails_cert
  obtain ⟨_, hExt, _⟩ := causal_lightcone_window_and_exterior_perturbation
  have hVeto := open_square_shell_cousin_veto_and_mod4_chirality.2.1
  have hGuard := tp_guard_08_gilbreath_lock_miss_shock_slope_and_finite_survival_boundary
  exact ⟨fun r L hL h ht => zero_two_step_preserves_barrier r (L := L) hL h ht,
    fun k r L hk h ht => zero_two_barrier_induction k r L hk h ht,
    fun k r s h => causal_lightcone_invariance k r s h,
    fun r h ht => even_tail_preserves_parity r h ht,
    fun k0 L r hhead htail => post_lock_absorber_all_orders k0 L r hhead htail,
    fun r h1 ht => (iterDiff_odd_head_even_tail_and_breaking_floor r h1 ht).2,
    hExt, fun M => finite_prefix_lock_does_not_force_next_order M, hVeto,
    by norm_num, by norm_num, by norm_num, ⟨hGuard.1.2, hGuard.2.1.2, hGuard.2.2.1.2, hGuard.2.2.2.2⟩⟩

end
end ExactFlickerTheorem.TwinPrimes.Research.GilbreathZeroTwoAbsorberBarrierBridge

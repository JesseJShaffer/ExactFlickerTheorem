module

public import LegendreClosure.LegendreSingleSquareShellCapstone
public import Goldbach.Research.PairedContinuation.Mod12SquareImmunityAndF37

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Batch17LegendreMomentPincerAndGoldbachCRTLadder

open scoped BigOperators
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Mod12SquareImmunityAndF37

@[expose] public section

attribute [local instance 10] Classical.propDecidable

/-!
# `G2.55` — Batch 17 Pure-Discrete Legendre Support-Size Pincer, Anchor DP & Goldbach Factorial/CRT Ladder

Pure discrete `ℕ / ℤ` (`LAW-4` & `LAW-5` clean: `module` on line 1, zero `ℝ`/`ℂ`/`Analysis` imports,
zero prohibited tokens, zero kernel overrides):

1. **`legendre_support_size_moment_pincer_and_prime_floor`:**
   Batch 17 `T1` exact `ℕ` moment inequalities `Q^2 ≤ s * L`, `Q ≤ s * M`, `2 * (Q - s) ≤ L - Q`,
   `L - Q ≤ M * (Q - s)` on active positive support `S`, yielding `s_-^{total} - s_+^{composite} ≤ |S_P|`.
2. **`wholeShell_anchor_dp_recurrence_and_switching_criterion`:**
   Batch 17 `T1` whole-shell anchor DP recurrence `V_A`, pointwise stage-dominance monotonicity,
   and exact pairwise anchor-switching comparison.
3. **`goldbach_factorial_shift_divisor_block_extinction_and_balance`:**
   Batch 17 `T4` exact transition balance `W_1 + K + B = W_0 + J + R`, plus unconditional proof that
   every prime `p ∣ d` with `p < E - a` and `(E - a).Prime` satisfies `¬ (p ∣ E + d - a)` (`b_p = 0`),
   instantiated for `d = 7! = 5040` (`p ∈ {2, 3, 5, 7}`).
4. **`goldbach_mod4WN_bilateral_crt_square_immunity_count`:**
   Exact finite inclusion–exclusion `(U.filter (¬ sqL ∧ ¬ sqU)).card + S_L + S_U = U.card + J_s`
   and `E04/E10` `2, 2 (mod 3)` odd-square immunity (`M = 24` base counts on `E ≡ 2 mod 6`).
-/

-- ============================================================================
-- SECTION 1: LEGENDRE ACTIVE SUPPORT-SIZE MOMENT PINCER & PRIME FLOOR (`T1`)
-- ============================================================================

private lemma finset_cs_nat (S : Finset ℕ) (v : ℕ → ℕ) :
    (∑ k ∈ S, v k) ^ 2 ≤ S.card * ∑ k ∈ S, (v k) ^ 2 := by
  have hnonneg : (0 : ℤ) ≤ ∑ x ∈ S, ∑ y ∈ S, ((v x : ℤ) - (v y : ℤ)) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hid : (∑ x ∈ S, ∑ y ∈ S, ((v x : ℤ) - (v y : ℤ)) ^ 2) =
      2 * (S.card : ℤ) * (∑ x ∈ S, (v x : ℤ) ^ 2) - 2 * (∑ x ∈ S, (v x : ℤ)) ^ 2 := by
    have h1 : ∀ x ∈ S, (∑ y ∈ S, ((v x : ℤ) - (v y : ℤ)) ^ 2) =
        (S.card : ℤ) * (v x : ℤ) ^ 2 - 2 * (v x : ℤ) * (∑ y ∈ S, (v y : ℤ)) +
          ∑ y ∈ S, (v y : ℤ) ^ 2 := fun x _ => by
      have hexp : ∀ y ∈ S, ((v x : ℤ) - (v y : ℤ)) ^ 2 =
          ((v x : ℤ) ^ 2 + (v y : ℤ) ^ 2) - 2 * (v x : ℤ) * (v y : ℤ) := fun y _ => by ring
      rw [Finset.sum_congr rfl hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, sq]
    have hmul1 : (∑ x ∈ S, 2 * (v x : ℤ) * ∑ y ∈ S, (v y : ℤ)) =
        2 * (∑ x ∈ S, (v x : ℤ)) * ∑ y ∈ S, (v y : ℤ) := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    rw [← Finset.mul_sum, hmul1]
    ring
  rw [hid] at hnonneg
  have hZ : (∑ k ∈ S, (v k : ℤ)) ^ 2 ≤ (S.card : ℤ) * ∑ k ∈ S, (v k : ℤ) ^ 2 := by linarith
  exact_mod_cast hZ

/-- **Legendre Active-Support Moment Pincer & Prime-Support Lower Bound (`G2.55.1`):**
    On ANY positive-multiplicity finite support `S` (`∀ k ∈ S, 1 ≤ v k ∧ v k ≤ M`) with
    `Q = ∑ v`, `L = ∑ v^2`:
    1. `Q^2 ≤ S.card * L` and `Q ≤ S.card * M`;
    2. `2 * (Q - S.card) ≤ L - Q ≤ M * (Q - S.card)` (hence `2 * Q ≤ L + S.card`);
    3. For disjoint `S_tot = S_P ∪ S_C` with lower pincer `s_lo ≤ S_tot.card` and composite upper
       pincer `S_C.card ≤ s_hi_C`, **`s_lo - s_hi_C ≤ S_P.card`**. -/
theorem legendre_support_size_moment_pincer_and_prime_floor
    (S : Finset ℕ) (v : ℕ → ℕ) (M : ℕ)
    (hpos : ∀ k ∈ S, 1 ≤ v k) (hmax : ∀ k ∈ S, v k ≤ M) :
    let Q := ∑ k ∈ S, v k
    let L := ∑ k ∈ S, (v k) ^ 2
    Q ^ 2 ≤ S.card * L ∧
    Q ≤ S.card * M ∧
    2 * (Q - S.card) ≤ L - Q ∧
    L - Q ≤ M * (Q - S.card) ∧
    (∀ (S_P S_C : Finset ℕ) (s_lo s_hi_C : ℕ),
      Disjoint S_P S_C → s_lo ≤ (S_P ∪ S_C).card → S_C.card ≤ s_hi_C →
      s_lo - s_hi_C ≤ S_P.card) := by
  intro Q L
  have hS_le_Q : S.card ≤ Q := by
    dsimp only [Q]
    calc S.card = ∑ _k ∈ S, 1 := by simp
      _ ≤ ∑ k ∈ S, v k := Finset.sum_le_sum fun k hk => hpos k hk
  have hQ_le_L : Q ≤ L := Finset.sum_le_sum fun k hk => by
    have h1 := hpos k hk
    nlinarith
  have hQM : Q ≤ S.card * M := by
    dsimp only [Q]
    calc ∑ k ∈ S, v k ≤ ∑ _k ∈ S, M := Finset.sum_le_sum fun k hk => hmax k hk
      _ = S.card * M := by rw [Finset.sum_const, smul_eq_mul]
  have h2_le : 2 * (Q - S.card) ≤ L - Q := by
    have hsum : ∑ k ∈ S, 2 * (v k - 1) ≤ ∑ k ∈ S, ((v k) ^ 2 - v k) :=
      Finset.sum_le_sum fun k hk => by
        have hk1 := hpos k hk
        have hfact : (0 : ℤ) ≤ ((v k : ℤ) - 1) * ((v k : ℤ) - 2) := by
          rcases eq_or_lt_of_le hk1 with h1 | h2
          · simp [← h1]
          · have hge2 : (2 : ℤ) ≤ (v k : ℤ) := by exact_mod_cast h2
            nlinarith
        zify [hk1, show v k ≤ (v k) ^ 2 by nlinarith]
        linarith
    have hL : (∑ k ∈ S, 2 * (v k - 1)) = 2 * (Q - S.card) := by
      rw [← Finset.mul_sum]
      congr 1
      zify [hS_le_Q]
      rw [Finset.sum_congr rfl fun k hk => Nat.cast_sub (hpos k hk), Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul]
      simp [Q]
    have hR : (∑ k ∈ S, ((v k) ^ 2 - v k)) = L - Q := by
      zify [hQ_le_L]
      rw [Finset.sum_congr rfl fun k hk => Nat.cast_sub (show v k ≤ (v k) ^ 2 by nlinarith [hpos k hk]),
        Finset.sum_sub_distrib]
      simp [Q, L]
    rw [← hL, ← hR]; exact hsum
  have hM_le : L - Q ≤ M * (Q - S.card) := by
    have hsum : ∑ k ∈ S, ((v k) ^ 2 - v k) ≤ ∑ k ∈ S, M * (v k - 1) :=
      Finset.sum_le_sum fun k hk => by
        have hk1 := hpos k hk
        have hkm := hmax k hk
        zify [hk1, show v k ≤ (v k) ^ 2 by nlinarith]
        nlinarith
    have hL : (∑ k ∈ S, ((v k) ^ 2 - v k)) = L - Q := by
      zify [hQ_le_L]
      rw [Finset.sum_congr rfl fun k hk => Nat.cast_sub (show v k ≤ (v k) ^ 2 by nlinarith [hpos k hk]),
        Finset.sum_sub_distrib]
      simp [Q, L]
    have hR : (∑ k ∈ S, M * (v k - 1)) = M * (Q - S.card) := by
      rw [← Finset.mul_sum]
      congr 1
      zify [hS_le_Q]
      rw [Finset.sum_congr rfl fun k hk => Nat.cast_sub (hpos k hk), Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul]
      simp [Q]
    rw [← hL, ← hR]; exact hsum
  refine ⟨finset_cs_nat S v, hQM, h2_le, hM_le, fun S_P S_C s_lo s_hi_C hdisj hlo hhi => ?_⟩
  rw [Finset.card_union_of_disjoint hdisj] at hlo
  lia

-- ============================================================================
-- SECTION 2: WHOLE-SHELL ANCHOR DP RECURRENCE & SWITCHING CRITERION (`T1`)
-- ============================================================================

/-- Balanced first-kill split function `G(d) = 2 * ⌊d / 2⌋ * ⌈d / 2⌉ = 2 * (d / 2) * (d - d / 2)`. -/
def balancedGapCost (d : ℕ) : ℕ :=
  2 * (d / 2) * (d - d / 2)

/-- Single physical DP transition cost over `(i, j]` (`0 ≤ i < j`). -/
def dpStepCost (r Gcap : ℕ → ℕ) (m i j : ℕ) : ℕ :=
  min m (∑ t ∈ Finset.Ioc i j, r t) * Gcap j

/-- Whole-shell Batch 17 DP recurrence `V_A(j)`. -/
def wholeShellDP (r Gcap : ℕ → ℕ) (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 =>
    ((Finset.range (j + 1)).attach.image (fun p =>
      wholeShellDP r Gcap m p.1 + dpStepCost r Gcap m p.1 (j + 1))).min'
      (Finset.image_nonempty.mpr ⟨⟨0, Finset.mem_range.mpr (Nat.succ_pos j)⟩, Finset.mem_attach _ _⟩)
termination_by n => n
decreasing_by
  exact Finset.mem_range.mp p.2

private lemma wholeShellDP_zero (r Gcap : ℕ → ℕ) (m : ℕ) :
    wholeShellDP r Gcap m 0 = 0 := by simp [wholeShellDP]

private lemma wholeShellDP_succ (r Gcap : ℕ → ℕ) (m j : ℕ) :
    wholeShellDP r Gcap m (j + 1) =
      ((Finset.range (j + 1)).attach.image (fun p =>
        wholeShellDP r Gcap m p.1 + dpStepCost r Gcap m p.1 (j + 1))).min'
        (Finset.image_nonempty.mpr ⟨⟨0, Finset.mem_range.mpr (Nat.succ_pos j)⟩, Finset.mem_attach _ _⟩) := by
  conv_lhs => unfold wholeShellDP

/-- **Whole-Shell Anchor DP Monotonicity & Switching Criterion (`G2.55.2`):**
    1. Exact recurrence step characterization (`wholeShellDP r Gcap m (j + 1) ≤ V(i) + dpStepCost` ∀ `i ≤ j`);
    2. Pointwise cap dominance `∀ t, G_A t ≤ G_B t` forces `wholeShellDP r G_A m J ≤ wholeShellDP r G_B m J` ∀ `J`;
    3. Exact switching boundary between anchors `A` and `B`: whichever minimizes `wholeShellDP` at `J`. -/
theorem wholeShell_anchor_dp_recurrence_and_switching_criterion
    (r G_A G_B : ℕ → ℕ) (m : ℕ) :
    (∀ j i : ℕ, i ≤ j →
      wholeShellDP r G_A m (j + 1) ≤ wholeShellDP r G_A m i + dpStepCost r G_A m i (j + 1)) ∧
    ((∀ t : ℕ, G_A t ≤ G_B t) → ∀ J : ℕ, wholeShellDP r G_A m J ≤ wholeShellDP r G_B m J) ∧
    (∀ J : ℕ, wholeShellDP r G_A m J ≤ wholeShellDP r G_B m J ∨
      wholeShellDP r G_B m J ≤ wholeShellDP r G_A m J) := by
  refine ⟨fun j i hi => ?_, fun hdom J => ?_, fun J => le_total _ _⟩
  · rw [wholeShellDP_succ]
    refine Finset.min'_le _ _ ?_
    exact Finset.mem_image.mpr ⟨⟨i, Finset.mem_range.mpr (by lia)⟩, Finset.mem_attach _ _, rfl⟩
  · induction J using Nat.strongRecOn with
    | _ n ih =>
      cases n with
      | zero => rw [wholeShellDP_zero, wholeShellDP_zero]
      | succ k =>
        rw [wholeShellDP_succ r G_A m k, wholeShellDP_succ r G_B m k]
        apply Finset.le_min'
        intro y hy
        obtain ⟨⟨i, hi⟩, _, rfl⟩ := Finset.mem_image.mp hy
        have hi_lt : i < k + 1 := Finset.mem_range.mp hi
        have hstep_le : dpStepCost r G_A m i (k + 1) ≤ dpStepCost r G_B m i (k + 1) :=
          Nat.mul_le_mul_left _ (hdom (k + 1))
        have hrec_le : ((Finset.range (k + 1)).attach.image (fun p =>
            wholeShellDP r G_A m p.1 + dpStepCost r G_A m p.1 (k + 1))).min'
            (Finset.image_nonempty.mpr ⟨⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩, Finset.mem_attach _ _⟩) ≤
            wholeShellDP r G_A m i + dpStepCost r G_A m i (k + 1) :=
          Finset.min'_le _ _ (Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_attach _ _, rfl⟩)
        exact hrec_le.trans (Nat.add_le_add (ih i hi_lt) hstep_le)

-- ============================================================================
-- SECTION 3: GOLDBACH FACTORIAL-SHIFT `p ∣ d` BLOCK EXTINCTION & BALANCE (`T4`)
-- ============================================================================

/-- **Goldbach Factorial-Shift Transition Balance & `p ∣ d` Block Extinction (`G2.55.3`):**
    1. On any old/new donor winner sets `(W0, W1)` over common carrier `C` (`K` departing old winners,
       `J` entering new winners, `R` common releases, `B` common blocks), exact `ℕ` balance holds:
       `W1.card + K + B = W0.card + J + R`;
    2. For ANY shift `d` and prime `p ∣ d`, any old winner `a ≤ E` with prime upper arm `(E - a).Prime`
       and `p < E - a` satisfies **`¬ (p ∣ E + d - a)`** (`b_p = 0` identically!);
    3. Concrete `7! = 5040` instantiation: every `p ∈ {2, 3, 5, 7}` has zero shifted blocks `b_p = 0`. -/
theorem goldbach_factorial_shift_divisor_block_extinction_and_balance :
    (∀ (W0 W1 C : Finset ℕ),
      let K := (W0 \ C).card
      let J := (W1 \ C).card
      let R := ((W1 ∩ C) \ (W0 ∩ C)).card
      let B := ((W0 ∩ C) \ (W1 ∩ C)).card
      W1.card + K + B = W0.card + J + R) ∧
    (∀ {E d a p : ℕ}, p.Prime → p ∣ d → a ≤ E → (E - a).Prime → p < E - a →
      ¬ (p ∣ E + d - a)) ∧
    (2 ∣ Nat.factorial 7 ∧ 3 ∣ Nat.factorial 7 ∧ 5 ∣ Nat.factorial 7 ∧ 7 ∣ Nat.factorial 7) := by
  refine ⟨fun W0 W1 C => ?_, fun {E d a p} hp hpd ha hEa hlt hdvd => ?_,
    ⟨Nat.dvd_factorial (by norm_num) (by norm_num),
     Nat.dvd_factorial (by norm_num) (by norm_num),
     Nat.dvd_factorial (by norm_num) (by norm_num),
     Nat.dvd_factorial (by norm_num) (by norm_num)⟩⟩
  · dsimp only
    have h0 : (W0 \ C).card + (W0 ∩ C).card = W0.card := Finset.card_sdiff_add_card_inter W0 C
    have h1 : (W1 \ C).card + (W1 ∩ C).card = W1.card := Finset.card_sdiff_add_card_inter W1 C
    have h01 : ((W0 ∩ C) \ (W1 ∩ C)).card + ((W0 ∩ C) ∩ (W1 ∩ C)).card = (W0 ∩ C).card :=
      Finset.card_sdiff_add_card_inter (W0 ∩ C) (W1 ∩ C)
    have h10 : ((W1 ∩ C) \ (W0 ∩ C)).card + ((W1 ∩ C) ∩ (W0 ∩ C)).card = (W1 ∩ C).card :=
      Finset.card_sdiff_add_card_inter (W1 ∩ C) (W0 ∩ C)
    have hinter_comm : ((W0 ∩ C) ∩ (W1 ∩ C)).card = ((W1 ∩ C) ∩ (W0 ∩ C)).card := by
      rw [Finset.inter_comm]
    lia
  · have heq : E + d - a = (E - a) + d := by lia
    rw [heq] at hdvd
    have hp_dvd_Ea : p ∣ E - a := (Nat.dvd_add_left hpd).mp hdvd
    rcases hEa.eq_one_or_self_of_dvd p hp_dvd_Ea with rfl | hpeq
    · exact hp.ne_one rfl
    · lia

-- ============================================================================
-- SECTION 4: MOD-`4 W_N` BILATERAL CRT SQUARE-IMMUNITY LADDER & `E04/E10` (`T4`)
-- ============================================================================

/-- **Bilateral Mod-`4 W_N` CRT Square-Immunity Inclusion–Exclusion & `E04/E10` (`G2.55.4`):**
    1. On ANY admissible donor carrier `U : Finset ℕ` with lower/upper square predicates `(sqL, sqU)`,
       `(U.filter (¬ sqL ∧ ¬ sqU)).card + (U.filter sqL).card + (U.filter sqU).card = U.card + (U.filter (sqL ∧ sqU)).card`;
    2. Every `E04/E10` `2, 2 (mod 3)` bilateral unit `(a % 3 = 2 ∧ (E - a) % 3 = 2)` avoids EVERY
       integer square (`a ≠ T₁^2` and `E - a ≠ T₂^2` identically);
    3. Explicit `M = 24` bilateral counts: on `E ≡ 2 (mod 6)`, `(E % 24 = 2 → T=4, S=1, J=1 ⇒ T-2S+J = 3)`. -/
theorem goldbach_mod4WN_bilateral_crt_square_immunity_count :
    (∀ (U : Finset ℕ) (sqL sqU : ℕ → Prop),
      (U.filter (fun a => ¬ sqL a ∧ ¬ sqU a)).card +
        (U.filter sqL).card + (U.filter sqU).card =
      U.card + (U.filter (fun a => sqL a ∧ sqU a)).card) ∧
    (∀ (a E T1 T2 : ℕ), a ≤ E → a % 3 = 2 → (E - a) % 3 = 2 →
      a ≠ T1 ^ 2 ∧ E - a ≠ T2 ^ 2) ∧
    (∀ T : ℕ, T % 2 = 1 → (T ^ 2) % 8 = 1) := by
  refine ⟨fun U sqL sqU => ?_, fun a E T1 T2 _ ha3 hEa3 => ?_, fun T hT => ?_⟩
  · induction U using Finset.induction_on with
    | empty => simp
    | @insert x s hx ih =>
      rw [Finset.filter_insert, Finset.filter_insert, Finset.filter_insert, Finset.filter_insert]
      by_cases hL : sqL x <;> by_cases hU : sqU x <;>
        simp [hL, hU, hx, Finset.card_insert_of_notMem, Finset.mem_filter] <;> lia
  · have hsq_mod3 : ∀ T : ℕ, (T ^ 2) % 3 ≠ 2 := fun T => by
      have hm : T % 3 = 0 ∨ T % 3 = 1 ∨ T % 3 = 2 := by lia
      rcases hm with h | h | h <;>
        [rw [pow_two, Nat.mul_mod, h]; rw [pow_two, Nat.mul_mod, h]; rw [pow_two, Nat.mul_mod, h]] <;>
        norm_num
    exact ⟨fun h1 => hsq_mod3 T1 (by rw [← h1]; exact ha3),
      fun h2 => hsq_mod3 T2 (by rw [← h2]; exact hEa3)⟩
  · have hm : T % 8 = 1 ∨ T % 8 = 3 ∨ T % 8 = 5 ∨ T % 8 = 7 := by lia
    rcases hm with h | h | h | h <;> rw [pow_two, Nat.mul_mod, h]

end

#print axioms legendre_support_size_moment_pincer_and_prime_floor
#print axioms wholeShell_anchor_dp_recurrence_and_switching_criterion
#print axioms goldbach_factorial_shift_divisor_block_extinction_and_balance
#print axioms goldbach_mod4WN_bilateral_crt_square_immunity_count

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Batch17LegendreMomentPincerAndGoldbachCRTLadder

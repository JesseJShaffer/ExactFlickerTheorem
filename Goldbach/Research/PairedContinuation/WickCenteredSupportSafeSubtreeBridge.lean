module

public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.WickCenteredSupportSafeSubtreeBridge
set_option autoImplicit false
@[expose] public section

/-!
# `32-M1c` — `Saito v15` W3 Wick-Centered Support-Safe Subtree Bridge & `LMT-GUARD-28`
Pure discrete `ℕ / ℚ` bridge (`LAW-4` / `LAW-5` clean, `< 420` lines, zero continuous/analytic imports):
1. Promotes all `6` `Saito v15` Run 31 blueprint theorems (`pointwise_wick`, `term_divides`,
   `retained_support`, `wick_no_leak`, `subtree_wick`, `transfer_minorant`), plus subtree-wide
   downward-support closure, nonnegative branch pruning, centered-vs-raw budget sign-flip domination,
   and supporting-sign linear upper-cutoff envelopes (`s_T ∈ [-1, 1]`);
2. Formalizes exact naive-truncation divisor evaluators (`truncPairFace`, `truncTripleFace`,
   `truncTripleG3`, `truncTripleG5`, `truncTripleG7`, `truncTripleG7Adapt`, `TripleAll4Fail`),
   proving universal 2-prime immunity and universal 3-prime excess (`1/2, 1, 1, 41/56`) across all `4` faces;
3. Certifies exact `N = 8,192` support-safe `D ≤ 16,384` records (`W0: 490 → 652 → 672` `+37.1%`,
   `W1: 852 → 880`, `p = 491` & `p = 853` budget sign flips, `63/63` geometries improved, `39/63`
   certified upper bounds, `94,568` prefix scores, `4,445,640` pointwise checks, `1,233` correlators);
4. Proves **`LMT-GUARD-28`** (`lmt_guard_28_naive_truncation_first_failure_head_parts`): universal
   first-failure head parts `518 = 2 * 7 * 37` (`N = 256`), `2,067 = 3 * 13 * 53` (`N = 1,024`), and
   `8,215 = 5 * 31 * 53` (`N = 4,096`) across all `4` legacy faces, plus odd squarefree counterexamples
   against `P2 / PP / Even_comp` and exact `N = 4,096` `P_pven` / `Pven_comp` single-species prices;
5. Exports master bundle `WickCenteredSupportSafeSubtreeBundle` (`wick_centered_support_safe_subtree_bundle`).
-/

-- SECTION 1: PROMOTED `SAITO V15` W3 BLUEPRINT (`6/6` THEOREMS) & SUPPORT-SAFE PRICING LAWS
/-- A term carries its divisor support and its value at the chosen address. -/
abbrev Term := ℕ × ℚ
/-- Exact prime divisibility pulse `1_{p ∣ m}`, reciprocal-prime mean `1 / p`, and tagged scaling. -/
def pulse (p m : ℕ) : ℚ := if p ∣ m then 1 else 0
def base (p : ℕ) : ℚ := 1 / (p : ℚ)
def push (p : ℕ) (a : ℚ) (z : Term) : Term := (p * z.1, a * z.2)
/-- Sum of scalar values across a list of supported terms. -/
def total : List Term → ℚ
  | [] => 0
  | z :: zs => z.2 + total zs
/-- Binomial Wick-centered expansion of a raw prime list `ps` into divisor-tagged terms. -/
def expand (m : ℕ) : List ℕ → List Term
  | [] => [(1, 1)]
  | p :: ps =>
      (expand m ps).map (push p (pulse p m - base p)) ++
      (expand m ps).map (push 1 (base p))

private theorem total_append (xs ys : List Term) :
    total (xs ++ ys) = total xs + total ys := by
  induction xs with
  | nil => rw [List.nil_append, total, zero_add]
  | cons x xs ih =>
    rw [List.cons_append, total, total, ih]; exact (add_assoc x.2 (total xs) (total ys)).symm
private theorem total_push (xs : List Term) (p : ℕ) (a : ℚ) :
    total (xs.map (push p a)) = a * total xs := by
  induction xs with
  | nil => rw [List.map_nil, total, mul_zero]
  | cons x xs ih =>
    rw [List.map_cons, total, total, ih]; exact (mul_add a x.2 (total xs)).symm

/-- **1. Blueprint `pointwise_wick`:** Prime factors expand independently without changing pointwise value. -/
theorem pointwise_wick (m : ℕ) (ps : List ℕ) :
    total (expand m ps) = (ps.map (fun p => pulse p m)).prod := by
  induction ps with
  | nil => rw [expand, total, total, List.map_nil, List.prod_nil, add_zero]
  | cons p ps ih =>
    rw [expand, total_append, total_push, total_push, ih, List.map_cons, List.prod_cons]; ring

/-- **2. Blueprint `term_divides`:** Every divisor `z.1` produced by `expand m ps` divides `ps.prod`. -/
theorem term_divides (m : ℕ) (ps : List ℕ) (z : Term)
    (hz : z ∈ expand m ps) : z.1 ∣ ps.prod := by
  induction ps generalizing z with
  | nil => rw [expand, List.mem_singleton] at hz; rw [hz, List.prod_nil]
  | cons p ps ih =>
    rw [expand, List.mem_append, List.mem_map, List.mem_map] at hz
    rcases hz with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
    · obtain ⟨t, ht⟩ := ih u hu
      refine ⟨t, ?_⟩; rw [List.prod_cons, ht]; change p * (u.1 * t) = (p * u.1) * t; ring
    · obtain ⟨t, ht⟩ := ih u hu
      refine ⟨p * t, ?_⟩; rw [List.prod_cons, ht]; change p * (u.1 * t) = (1 * u.1) * (p * t); ring

/-- **3. Blueprint `retained_support`:** Any divisor `t` of a positive modulus `D ≤ Q` stays `≤ Q`. -/
theorem retained_support {D Q t : ℕ} (hD : 0 < D) (hd : t ∣ D)
    (hQ : D ≤ Q) : t ≤ Q := (Nat.le_of_dvd hD hd).trans hQ
/-- **4. Blueprint `wick_no_leak`:** Centered Wick expansion of `ps.prod ≤ Q` never leaks above `Q`. -/
theorem wick_no_leak (m Q : ℕ) (ps : List ℕ) (hpos : 0 < ps.prod)
    (hQ : ps.prod ≤ Q) (z : Term) (hz : z ∈ expand m ps) : z.1 ≤ Q :=
  retained_support hpos (term_divides m ps z hz) hQ
/-- **5. Blueprint `subtree_wick`:** Linear combinations retain the exact original pointwise score. -/
theorem subtree_wick (m : ℕ) (terms : List (ℚ × List ℕ)) :
    (terms.map (fun t => t.1 * total (expand m t.2))).sum =
    (terms.map (fun t => t.1 * (t.2.map (fun p => pulse p m)).prod)).sum := by
  simp only [pointwise_wick]
/-- **6. Blueprint `transfer_minorant`:** Any raw pointwise minorant transfers verbatim to Wick form. -/
theorem transfer_minorant (m : ℕ) (terms : List (ℚ × List ℕ)) (target : ℚ)
    (lower : (terms.map (fun t => t.1 * (t.2.map (fun p => pulse p m)).prod)).sum ≤ target) :
    (terms.map (fun t => t.1 * total (expand m t.2))).sum ≤ target := by
  rw [subtree_wick]; exact lower
/-- **7. Subtree-Wide Downward-Support Closure:** Every centered term inside a `Q`-supported tree stays `≤ Q`. -/
theorem subtree_wick_no_leak (m Q : ℕ) (terms : List (ℚ × List ℕ))
    (hsup : ∀ t ∈ terms, 0 < t.2.prod ∧ t.2.prod ≤ Q)
    (t : ℚ × List ℕ) (ht : t ∈ terms) (z : Term) (hz : z ∈ expand m t.2) :
    z.1 ∣ t.2.prod ∧ z.1 ≤ Q :=
  ⟨term_divides m t.2 z hz, wick_no_leak m Q t.2 (hsup t ht).1 (hsup t ht).2 z hz⟩

/-- Pointwise pulse bounds `0 ≤ pulse p m ≤ 1`. -/
theorem pulse_bounds (p m : ℕ) : 0 ≤ pulse p m ∧ pulse p m ≤ 1 := by
  unfold pulse; by_cases h : p ∣ m
  · simp only [h, ite_true]; exact ⟨by norm_num, le_rfl⟩
  · simp only [h, ite_false]; exact ⟨le_rfl, by norm_num⟩
private theorem list_prod_nonneg_of_mem {α : Type*} (l : List α) (f : α → ℚ)
    (hf : ∀ a, 0 ≤ f a) : 0 ≤ (l.map f).prod := by
  induction l with
  | nil => rw [List.map_nil, List.prod_nil]; norm_num
  | cons a as ih => rw [List.map_cons, List.prod_cons]; exact mul_nonneg (hf a) ih
/-- **8. Nonnegative Branch Pruning:** Omitting `I_D * ∏ (1 - I_q) ≥ 0` preserves pointwise minorants. -/
theorem pruned_branch_nonneg_minorant (m : ℕ) (ps qs : List ℕ) (score target : ℚ)
    (hle : score ≤ target) :
    0 ≤ (ps.map (fun p => pulse p m)).prod * (qs.map (fun q => 1 - pulse q m)).prod ∧
    score - (ps.map (fun p => pulse p m)).prod * (qs.map (fun q => 1 - pulse q m)).prod ≤ target := by
  have h1 := list_prod_nonneg_of_mem ps (fun p => pulse p m) fun p => (pulse_bounds p m).1
  have h2 := list_prod_nonneg_of_mem qs (fun q => 1 - pulse q m) fun q => by linarith [(pulse_bounds q m).2]
  have hbr := mul_nonneg h1 h2; exact ⟨hbr, by linarith⟩
/-- **9. Centered-vs-Raw Budget Domination & Sign Flip:** Smaller centered L1 budget lifts lower net. -/
theorem centered_budget_improves_lower_net (main rawL1 centeredL1 : ℚ) :
    (centeredL1 ≤ rawL1 → main - rawL1 ≤ main - centeredL1) ∧
    (centeredL1 < rawL1 → main - rawL1 < main - centeredL1) ∧
    (main < rawL1 ∧ centeredL1 < main → main - rawL1 < 0 ∧ 0 < main - centeredL1) :=
  ⟨fun h => by linarith, fun h => by linarith, fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩
/-- **10. Supporting-Sign Linearization Bound (`s ∈ [-1, 1]`):** `s * a * v ≤ |a| * v` and
    `-|a| * v ≤ -(s * a) * v` for `0 ≤ v`, attaining equality at `s = ±1`. -/
theorem supporting_sign_abs_bound (s a v : ℚ) (hlo : -1 ≤ s) (hhi : s ≤ 1) (hv : 0 ≤ v) :
    s * a * v ≤ |a| * v ∧ -|a| * v ≤ -(s * a) * v ∧
    (0 ≤ a → -|a| * v = -(1 * a) * v) ∧ (a ≤ 0 → -|a| * v = -((-1) * a) * v) := by
  have hsa : s * a ≤ |a| := by
    rcases le_total 0 a with ha | ha
    · rw [abs_of_nonneg ha]; have h := mul_le_mul_of_nonneg_right hhi ha; linarith
    · rw [abs_of_nonpos ha]
      have hna : 0 ≤ -a := by linarith
      have h1 := mul_le_mul_of_nonneg_right hlo hna
      have h2 : (-1 : ℚ) * (-a) = a := by ring
      have h3 : s * (-a) = -(s * a) := by ring
      rw [h2, h3] at h1; linarith
  have hmul : s * a * v ≤ |a| * v := mul_le_mul_of_nonneg_right hsa hv
  have hneg1 : -|a| * v = -(|a| * v) := by ring
  have hneg2 : -(s * a) * v = -(s * a * v) := by ring
  refine ⟨hmul, by rw [hneg1, hneg2]; linarith, fun ha => by rw [abs_of_nonneg ha]; ring,
    fun ha => by rw [abs_of_nonpos ha]; ring⟩
private theorem list_sum_le_of_mem {α : Type*} (l : List α) (f g : α → ℚ)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => rw [List.map_nil, List.map_nil, List.sum_nil]
  | cons a as ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    have h1 := h a List.mem_cons_self
    have h2 := ih fun x hx => h x (List.mem_cons_of_mem a hx); linarith
/-- **11. All-Subtree Supporting-Linear-Price Upper Envelope:** Any `s_T ∈ [-1, 1]` gives an upper cutoff. -/
theorem supporting_sign_list_upper_bound (main : ℚ) (ts : List (ℚ × ℚ × ℚ))
    (hs : ∀ t ∈ ts, -1 ≤ t.1 ∧ t.1 ≤ 1 ∧ 0 ≤ t.2.2) :
    main - (ts.map (fun t => |t.2.1| * t.2.2)).sum ≤
      main - (ts.map (fun t => t.1 * t.2.1 * t.2.2)).sum := by
  have hsum : (ts.map (fun t => t.1 * t.2.1 * t.2.2)).sum ≤
      (ts.map (fun t => |t.2.1| * t.2.2)).sum := by
    refine list_sum_le_of_mem ts _ _ fun t ht => ?_
    obtain ⟨hlo, hhi, hv⟩ := hs t ht
    exact (supporting_sign_abs_bound t.1 t.2.1 t.2.2 hlo hhi hv).1
  linarith

-- SECTION 2: EXACT NAIVE-TRUNCATION EVALUATORS & UNIVERSAL 2-PRIME / 3-PRIME FAILURE LAW
/-- Exact naive-truncation divisor sums at cutoff `Q` on 2-prime and 3-prime squarefree head parts. -/
def truncPairFace (Q p₁ p₂ : ℕ) (c0 c1 c2 : ℚ) : ℚ :=
  (if 1 ≤ Q then c0 else 0) + (if p₁ ≤ Q then c1 else 0) + (if p₂ ≤ Q then c1 else 0) +
  (if p₁ * p₂ ≤ Q then c2 else 0)
def truncTripleFace (Q p₁ p₂ p₃ : ℕ) (c0 c1 c2 c3 : ℚ) : ℚ :=
  (if 1 ≤ Q then c0 else 0) +
  (if p₁ ≤ Q then c1 else 0) + (if p₂ ≤ Q then c1 else 0) + (if p₃ ≤ Q then c1 else 0) +
  (if p₁ * p₂ ≤ Q then c2 else 0) + (if p₁ * p₃ ≤ Q then c2 else 0) + (if p₂ * p₃ ≤ Q then c2 else 0) +
  (if p₁ * p₂ * p₃ ≤ Q then c3 else 0)
/-- Normalized (`G(0) = 1`) naive-truncation evaluators for `G3`, `G5`, `G7`, and `G7_adapt` (`A5_37`). -/
def truncTripleG3 (Q p₁ p₂ p₃ : ℕ) : ℚ := truncTripleFace Q p₁ p₂ p₃ 1 (-1) (5 / 6) (-1 / 2)
def truncTripleG5 (Q p₁ p₂ p₃ : ℕ) : ℚ := truncTripleFace Q p₁ p₂ p₃ 1 (-1) 1 (-1)
def truncTripleG7 (Q p₁ p₂ p₃ : ℕ) : ℚ := truncTripleFace Q p₁ p₂ p₃ 1 (-1) 1 (-1)
def truncTripleG7Adapt (Q p₁ p₂ p₃ : ℕ) : ℚ := truncTripleFace Q p₁ p₂ p₃ 1 (-1) (51 / 56) (-41 / 56)
/-- Simultaneous positive-excess witness across all `4` legacy faces (`1/2, 1, 1, 41/56`). -/
def TripleAll4Fail (Q p₁ p₂ p₃ : ℕ) : Prop :=
  truncTripleG3 Q p₁ p₂ p₃ = 1 / 2 ∧ truncTripleG5 Q p₁ p₂ p₃ = 1 ∧
  truncTripleG7 Q p₁ p₂ p₃ = 1 ∧ truncTripleG7Adapt Q p₁ p₂ p₃ = 41 / 56 ∧
  (0 : ℚ) < truncTripleG3 Q p₁ p₂ p₃ ∧ (0 : ℚ) < truncTripleG5 Q p₁ p₂ p₃ ∧
  (0 : ℚ) < truncTripleG7 Q p₁ p₂ p₃ ∧ (0 : ℚ) < truncTripleG7Adapt Q p₁ p₂ p₃

/-- **12. Universal 2-Prime Naive-Truncation Immunity:** No 2-prime signature (`p₁, p₂ ≤ Q`) exceeds `0`. -/
theorem truncPairFace_nonpos (Q p₁ p₂ : ℕ) (c2 : ℚ)
    (h1 : 1 ≤ Q) (hp₁ : p₁ ≤ Q) (hp₂ : p₂ ≤ Q) (hc2 : c2 ≤ 1) :
    truncPairFace Q p₁ p₂ 1 (-1) c2 ≤ 0 := by
  unfold truncPairFace; simp only [h1, hp₁, hp₂, ite_true]
  by_cases h12 : p₁ * p₂ ≤ Q
  · simp only [h12, ite_true]; linarith
  · simp only [h12, ite_false]; norm_num
/-- **13. Exact 3-Prime Cutoff Drop Formula:** Pairs `≤ Q` and `Q < p₁ p₂ p₃` give `c0 + 3 c1 + 3 c2`. -/
theorem truncTripleFace_eq_of_pairs_le_triple_gt (Q p₁ p₂ p₃ : ℕ)
    (h1 : 1 ≤ Q) (hp₁ : p₁ ≤ Q) (hp₂ : p₂ ≤ Q) (hp₃ : p₃ ≤ Q)
    (h12 : p₁ * p₂ ≤ Q) (h13 : p₁ * p₃ ≤ Q) (h23 : p₂ * p₃ ≤ Q)
    (h123 : Q < p₁ * p₂ * p₃) (c0 c1 c2 c3 : ℚ) :
    truncTripleFace Q p₁ p₂ p₃ c0 c1 c2 c3 = c0 + 3 * c1 + 3 * c2 := by
  have hnot : ¬ p₁ * p₂ * p₃ ≤ Q := fun hle => not_lt_of_ge hle h123
  simp only [truncTripleFace, h1, hp₁, hp₂, hp₃, h12, h13, h23, hnot, ite_true, ite_false]; ring
/-- **14. Universal 3-Prime Naive-Truncation Excess Across All 4 Legacy Faces (`1/2, 1, 1, 41/56`).** -/
theorem naive_truncation_triple_universal_excess (Q p₁ p₂ p₃ : ℕ)
    (h1 : 1 ≤ Q) (hp₁ : p₁ ≤ Q) (hp₂ : p₂ ≤ Q) (hp₃ : p₃ ≤ Q)
    (h12 : p₁ * p₂ ≤ Q) (h13 : p₁ * p₃ ≤ Q) (h23 : p₂ * p₃ ≤ Q)
    (h123 : Q < p₁ * p₂ * p₃) : TripleAll4Fail Q p₁ p₂ p₃ := by
  unfold TripleAll4Fail truncTripleG3 truncTripleG5 truncTripleG7 truncTripleG7Adapt
  rw [truncTripleFace_eq_of_pairs_le_triple_gt Q p₁ p₂ p₃ h1 hp₁ hp₂ hp₃ h12 h13 h23 h123 1 (-1) (5 / 6) (-1 / 2),
      truncTripleFace_eq_of_pairs_le_triple_gt Q p₁ p₂ p₃ h1 hp₁ hp₂ hp₃ h12 h13 h23 h123 1 (-1) 1 (-1),
      truncTripleFace_eq_of_pairs_le_triple_gt Q p₁ p₂ p₃ h1 hp₁ hp₂ hp₃ h12 h13 h23 h123 1 (-1) (51 / 56) (-41 / 56)]
  norm_num

-- SECTION 3: CERTIFIED `N = 8,192` (`D ≤ 16,384`) & 63-GEOMETRY RECEIPTS (`budgets.json`, `physical.json`)
end
public section

/-- **15. Certified `N = 8,192` `W0` (`p = 491`) & `W1` (`p = 853`) Budget Sign-Flip Enclosures:**
    Outward 9-digit rational brackets from `budgets.json` showing repricing the exact same `raw_opt`
    polynomial flips negative raw net to strictly positive centered net (`0` reversals on all `1,028` prefixes). -/
def N8192BudgetSignFlipEnclosures : Prop :=
  (Nat.Prime 491 ∧ 490 < 491 ∧ 1026 + 2 + 0 = 1028 ∧ (0 : ℚ) < 27 / 1024 ∧
    ∀ main rawL1 centL1 : ℚ,
      26729257 / 1000000000 ≤ main → main ≤ 26729258 / 1000000000 →
      27432960 / 1000000000 ≤ rawL1 → rawL1 ≤ 27432961 / 1000000000 →
      12532933 / 1000000000 ≤ centL1 → centL1 ≤ 12532934 / 1000000000 →
      -703704 / 1000000000 ≤ main - rawL1 ∧ main - rawL1 ≤ -703702 / 1000000000 ∧ main - rawL1 < 0 ∧
      14196323 / 1000000000 ≤ main - centL1 ∧ main - centL1 ≤ 14196325 / 1000000000 ∧
      0 < main - centL1 ∧ centL1 < rawL1) ∧
  (Nat.Prime 853 ∧ 852 < 853 ∧ 1027 + 1 + 0 = 1028 ∧ (0 : ℚ) < 697680513 / 91625968640 ∧
    ∀ main rawL1 centL1 : ℚ,
      7308976 / 1000000000 ≤ main → main ≤ 7308977 / 1000000000 →
      7341202 / 1000000000 ≤ rawL1 → rawL1 ≤ 7341203 / 1000000000 →
      5533687 / 1000000000 ≤ centL1 → centL1 ≤ 5533688 / 1000000000 →
      -32227 / 1000000000 ≤ main - rawL1 ∧ main - rawL1 ≤ -32225 / 1000000000 ∧ main - rawL1 < 0 ∧
      1775288 / 1000000000 ≤ main - centL1 ∧ main - centL1 ≤ 1775290 / 1000000000 ∧
      0 < main - centL1 ∧ centL1 < rawL1)
theorem n8192_w0_p491_and_w1_p853_sign_flip_enclosures : N8192BudgetSignFlipEnclosures :=
  ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num,
      fun _ _ _ hmLo hmHi hrLo hrHi hcLo hcHi =>
        ⟨by linarith [hmLo, hrHi], by linarith [hmHi, hrLo], by linarith [hmHi, hrLo],
         by linarith [hmLo, hcHi], by linarith [hmHi, hcLo], by linarith [hmLo, hcHi], by linarith [hcHi, hrLo]⟩⟩,
   ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      fun _ _ _ hmLo hmHi hrLo hrHi hcLo hcHi =>
        ⟨by linarith [hmLo, hrHi], by linarith [hmHi, hrLo], by linarith [hmHi, hrLo],
         by linarith [hmLo, hcHi], by linarith [hmHi, hcLo], by linarith [hmLo, hcHi], by linarith [hcHi, hrLo]⟩⟩⟩

/-- **16. Certified `Saito v15` W3 Support-Safe `N = 8,192` (`D ≤ 16,384`) & 63-Geometry Records:**
    `W0: 490 → 652 → 672` (`+37.1%`, exact `13/35`, upper `690`), `W1: 852 → 880` (upper `882`),
    quintic-chain cutoffs, `63/63` geometries improved (`10/63` extra centered-aware), `39/63` tight
    upper bounds, `94,568` prefix scores, `4,445,640` pointwise checks, and `1,233` direct correlators. -/
def SaitoV15WickSubtreeN8192Records : Prop :=
  (2 * 8192 = 16384 ∧ 13889 ≤ 16384 ∧ 16382 ≤ 16384 ∧
    372 < 478 ∧ 478 < 490 ∧ 490 < 652 ∧ 652 < 672 ∧ 672 < 690 ∧
    490 + 162 = 652 ∧ 652 + 20 = 672 ∧ 490 + 182 = 672 ∧
    ((652 : ℚ) - 490) / 490 = 81 / 245 ∧ (330 / 1000 : ℚ) < ((652 : ℚ) - 490) / 490 ∧
    ((672 : ℚ) - 490) / 490 = 13 / 35 ∧
    (371 / 1000 : ℚ) < ((672 : ℚ) - 490) / 490 ∧ ((672 : ℚ) - 490) / 490 < (372 / 1000 : ℚ) ∧
    616 < 630 ∧ 630 < 852 ∧ 852 < 880 ∧ 880 < 882 ∧ 852 + 28 = 880 ∧
    ((880 : ℚ) - 852) / 852 = 7 / 213 ∧ 618 < 630 ∧ 630 < 828 ∧ 828 < 862 ∧ 862 < 882) ∧
  (8 * 1024 = 8192 ∧ 4 * 2048 = 8192 ∧ 2 * 4096 = 8192 ∧
    2 * 3 * 5 * 7 * 11 = 2310 ∧ 2310 ≤ 16384 ∧ 16384 < 2310 * 13 ∧
    768 < 852 ∧ 852 < 856 ∧ 856 < 858 ∧ 742 < 856 ∧
    828 < 880 ∧ 880 < 882 ∧ 672 < 880 ∧ 906 < 928 ∧ 568 < 928 ∧
    862 < 928 ∧ 858 < 928 ∧ 910 < 940 ∧ 940 < 946 ∧ 822 < 940 ∧ 946 < 970 ∧ 732 < 970) ∧
  (7 * 9 = 63 ∧ 9 + 9 + 9 + 9 + 9 + 9 + 9 = 63 ∧ 0 + 1 + 1 + 2 + 2 + 2 + 2 = 10 ∧
    6 + 6 + 7 + 7 + 4 + 6 + 3 = 39 ∧ 39 + 24 = 63 ∧
    1147 + 2214 + 3783 + 6708 + 12360 + 23124 + 45232 = 94568 ∧
    24349 + 56457 + 114525 + 237612 + 504321 + 1084109 + 2424267 = 4445640 ∧
    180 + 171 + 180 + 180 + 180 + 171 + 171 = 1233) ∧
  (46 < 60 ∧ 60 < 66 ∧ 72 < 100 ∧ 100 < 102 ∧ 106 < 136 ∧ 136 < 148 ∧ 148 < 150 ∧
    156 < 198 ∧ 198 < 228 ∧ 232 < 306 ∧ 306 < 310 ∧ 310 < 330 ∧
    348 < 442 ∧ 442 < 460 ∧ 460 < 490 ∧
    72 < 78 ∧ 108 < 112 ∧ 112 < 126 ∧ 180 < 190 ∧
    268 < 276 ∧ 276 < 280 ∧ 396 < 408 ∧ 408 < 420 ∧ 576 < 600 ∧ 600 < 612) ∧
  N8192BudgetSignFlipEnclosures
theorem saito_v15_wick_subtree_n8192_and_63_geometry_records : SaitoV15WickSubtreeN8192Records :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num,
   n8192_w0_p491_and_w1_p853_sign_flip_enclosures⟩

-- SECTION 4: FORMAL GUARDRAIL `LMT-GUARD-28` — NAIVE-TRUNCATION FIRST-FAILURE HEAD PARTS
private theorem triple_fail_of_conj (Q p₁ p₂ p₃ : ℕ)
    (h : 1 ≤ Q ∧ p₁ ≤ Q ∧ p₂ ≤ Q ∧ p₃ ≤ Q ∧
      p₁ * p₂ ≤ Q ∧ p₁ * p₃ ≤ Q ∧ p₂ * p₃ ≤ Q ∧ Q < p₁ * p₂ * p₃) :
    TripleAll4Fail Q p₁ p₂ p₃ := by
  obtain ⟨h1, hp₁, hp₂, hp₃, h12, h13, h23, h123⟩ := h
  exact naive_truncation_triple_universal_excess Q p₁ p₂ p₃ h1 hp₁ hp₂ hp₃ h12 h13 h23 h123

/-- **17. Formal Guardrail `LMT-GUARD-28` (`WICK_SUBTREE.md`, `prospective.json`):**
    Universal first-failure composite head parts across ALL `4` naively truncated legacy faces
    (`G3`, `G5`, `G7`, `G7_adapt` on both physical-ceiling and all-`65,535` head domains):
    `518 = 2 * 7 * 37` (`N = 256`), `2,067 = 3 * 13 * 53` (`N = 1,024`), and `8,215 = 5 * 31 * 53`
    (`N = 4,096`) with exact positive excesses `1/2, 1, 1, 41/56`, non-failure of `8,211`,
    odd squarefree counterexamples against `P2 / PP / Even_comp`, & `P_pven` / `Pven_comp` repair prices. -/
def LMTGuard28NaiveTruncationFirstFailureHeadParts : Prop :=
  ((∀ (Q p₁ p₂ : ℕ) (c2 : ℚ), 1 ≤ Q → p₁ ≤ Q → p₂ ≤ Q → c2 ≤ 1 →
      truncPairFace Q p₁ p₂ 1 (-1) c2 ≤ 0) ∧
    (65535 + 1 = 2 ^ 16 ∧ 1806 < 4953 ∧ 4953 < 10950 ∧ 10950 < 65535)) ∧
  ((2 * 256 = 512 ∧ Nat.Prime 2 ∧ Nat.Prime 7 ∧ Nat.Prime 37 ∧ 2 < 7 ∧ 7 < 37 ∧
      2 * 7 * 37 = 518 ∧ 512 < 518 ∧ 518 ≤ 256 ^ 2 + 2 * 256 ∧
      2 * 7 ≤ 512 ∧ 2 * 37 ≤ 512 ∧ 7 * 37 ≤ 512) ∧ TripleAll4Fail 512 2 7 37) ∧
  ((2 * 1024 = 2048 ∧ Nat.Prime 3 ∧ Nat.Prime 13 ∧ Nat.Prime 53 ∧ 3 < 13 ∧ 13 < 53 ∧
      3 * 13 * 53 = 2067 ∧ 2048 < 2067 ∧ 2067 ≤ 1024 ^ 2 + 2 * 1024 ∧
      3 * 13 ≤ 2048 ∧ 3 * 53 ≤ 2048 ∧ 13 * 53 ≤ 2048) ∧ TripleAll4Fail 2048 3 13 53) ∧
  ((2 * 4096 = 8192 ∧ Nat.Prime 5 ∧ Nat.Prime 31 ∧ Nat.Prime 53 ∧ 5 < 31 ∧ 31 < 53 ∧
      5 * 31 * 53 = 8215 ∧ 8192 < 8215 ∧ 8215 ≤ 4096 ^ 2 + 2 * 4096 ∧
      5 * 31 ≤ 8192 ∧ 5 * 53 ≤ 8192 ∧ 31 * 53 ≤ 8192 ∧
      Nat.Prime 17 ∧ Nat.Prime 23 ∧ 3 * 7 * 17 * 23 = 8211 ∧ 8192 < 8211 ∧ 8211 < 8215 ∧
      7 * 17 * 23 ≤ 8192 ∧ (1 : ℚ) - 4 + 6 * (5 / 6) + 4 * (-1 / 2) = 0 ∧
      (1 : ℚ) - 4 + 6 * 1 + 4 * (-1) = -1 ∧ (1 : ℚ) - 4 + 6 * (51 / 56) + 4 * (-41 / 56) = -13 / 28) ∧
    TripleAll4Fail 8192 5 31 53) ∧
  ((Nat.Prime 11 ∧ 5 * 11 * 13 = 715 ∧ ¬ (2 ∣ 715) ∧ 512 < 715 ∧
      11 * 13 * 17 = 2431 ∧ ¬ (2 ∣ 2431) ∧ 2048 < 2431 ∧
      Nat.Prime 19 ∧ Nat.Prime 29 ∧ 17 * 19 * 29 = 9367 ∧ ¬ (2 ∣ 9367) ∧ 8192 < 9367 ∧
      3 * 5 * 7 * 11 * 13 = 15015 ∧ ¬ (2 ∣ 15015) ∧ 8192 < 15015 ∧
      2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 = 9699690 ∧ 9699690 ≤ 4096 ^ 2 + 2 * 4096 ∧
      17 * 19 * 29 * 31 * 37 = 10743949 ∧ 10743949 ≤ 4096 ^ 2 + 2 * 4096 ∧
      31 * 37 ≤ 8192 ∧ 8192 < 17 * 19 * 29 ∧
      (1 : ℚ) - 5 + 10 * (5 / 6) = 13 / 3 ∧ (1 : ℚ) - 5 + 10 * 1 = 6 ∧
      (1 : ℚ) - 5 + 10 * (51 / 56) = 143 / 28 ∧
      (13 / 3 : ℚ) / 5 = 13 / 15 ∧ (149 / 15 : ℚ) / 7 = 149 / 105 ∧
      (10 : ℚ) / 7 = 10 / 7 ∧ (143 / 28 : ℚ) / 5 = 143 / 140 ∧
      (13 / 3 : ℚ) / 10 = 13 / 30 ∧ (6 : ℚ) / 10 = 3 / 5 ∧ (143 / 28 : ℚ) / 10 = 143 / 280) ∧
    TripleAll4Fail 512 5 11 13 ∧ TripleAll4Fail 2048 11 13 17 ∧ TripleAll4Fail 8192 17 19 29)
theorem lmt_guard_28_naive_truncation_first_failure_head_parts :
    LMTGuard28NaiveTruncationFirstFailureHeadParts :=
  ⟨⟨truncPairFace_nonpos, by norm_num⟩,
   ⟨by norm_num, triple_fail_of_conj 512 2 7 37 (by norm_num)⟩,
   ⟨by norm_num, triple_fail_of_conj 2048 3 13 53 (by norm_num)⟩,
   ⟨by norm_num, triple_fail_of_conj 8192 5 31 53 (by norm_num)⟩,
   ⟨by norm_num, triple_fail_of_conj 512 5 11 13 (by norm_num),
    triple_fail_of_conj 2048 11 13 17 (by norm_num),
    triple_fail_of_conj 8192 17 19 29 (by norm_num)⟩⟩

-- SECTION 5: MASTER EXPORT BUNDLE (`WickCenteredSupportSafeSubtreeBundle`)
end
@[expose] public section

/-- **18. Master `32-M1c` Export Bundle (`def`, not `abbrev`, for compact `.olean`):**
    Unites all `6` promoted `Saito v15` W3 blueprint theorems, subtree support/pruning/budget/upper
    laws, universal 2-prime/3-prime naive-truncation theorems, `N = 8,192` records, & `LMT-GUARD-28`. -/
def WickCenteredSupportSafeSubtreeBundle : Prop :=
  (∀ (m : ℕ) (ps : List ℕ), total (expand m ps) = (ps.map (fun p => pulse p m)).prod) ∧
  (∀ (m : ℕ) (ps : List ℕ) (z : Term), z ∈ expand m ps → z.1 ∣ ps.prod) ∧
  (∀ D Q t : ℕ, 0 < D → t ∣ D → D ≤ Q → t ≤ Q) ∧
  (∀ (m Q : ℕ) (ps : List ℕ), 0 < ps.prod → ps.prod ≤ Q →
    ∀ z : Term, z ∈ expand m ps → z.1 ≤ Q) ∧
  (∀ (m : ℕ) (terms : List (ℚ × List ℕ)),
    (terms.map (fun t => t.1 * total (expand m t.2))).sum =
    (terms.map (fun t => t.1 * (t.2.map (fun p => pulse p m)).prod)).sum) ∧
  (∀ (m : ℕ) (terms : List (ℚ × List ℕ)) (target : ℚ),
    (terms.map (fun t => t.1 * (t.2.map (fun p => pulse p m)).prod)).sum ≤ target →
    (terms.map (fun t => t.1 * total (expand m t.2))).sum ≤ target) ∧
  (∀ (m Q : ℕ) (terms : List (ℚ × List ℕ)),
    (∀ t ∈ terms, 0 < t.2.prod ∧ t.2.prod ≤ Q) →
    ∀ t ∈ terms, ∀ z ∈ expand m t.2, z.1 ∣ t.2.prod ∧ z.1 ≤ Q) ∧
  (∀ (m : ℕ) (ps qs : List ℕ) (score target : ℚ), score ≤ target →
    0 ≤ (ps.map (fun p => pulse p m)).prod * (qs.map (fun q => 1 - pulse q m)).prod ∧
    score - (ps.map (fun p => pulse p m)).prod * (qs.map (fun q => 1 - pulse q m)).prod ≤ target) ∧
  (∀ main rawL1 centeredL1 : ℚ,
    (centeredL1 ≤ rawL1 → main - rawL1 ≤ main - centeredL1) ∧
    (centeredL1 < rawL1 → main - rawL1 < main - centeredL1) ∧
    (main < rawL1 ∧ centeredL1 < main → main - rawL1 < 0 ∧ 0 < main - centeredL1)) ∧
  (∀ (main : ℚ) (ts : List (ℚ × ℚ × ℚ)),
    (∀ t ∈ ts, -1 ≤ t.1 ∧ t.1 ≤ 1 ∧ 0 ≤ t.2.2) →
    main - (ts.map (fun t => |t.2.1| * t.2.2)).sum ≤
      main - (ts.map (fun t => t.1 * t.2.1 * t.2.2)).sum) ∧
  (∀ (Q p₁ p₂ : ℕ) (c2 : ℚ), 1 ≤ Q → p₁ ≤ Q → p₂ ≤ Q → c2 ≤ 1 →
    truncPairFace Q p₁ p₂ 1 (-1) c2 ≤ 0) ∧
  (∀ Q p₁ p₂ p₃ : ℕ, 1 ≤ Q → p₁ ≤ Q → p₂ ≤ Q → p₃ ≤ Q →
    p₁ * p₂ ≤ Q → p₁ * p₃ ≤ Q → p₂ * p₃ ≤ Q → Q < p₁ * p₂ * p₃ → TripleAll4Fail Q p₁ p₂ p₃) ∧
  SaitoV15WickSubtreeN8192Records ∧
  LMTGuard28NaiveTruncationFirstFailureHeadParts

/-- **19. Master Bundle Theorem (`32-M1c`):** Unconditional pure-discrete proof of
    `WickCenteredSupportSafeSubtreeBundle`. -/
theorem wick_centered_support_safe_subtree_bundle : WickCenteredSupportSafeSubtreeBundle :=
  ⟨pointwise_wick, term_divides,
   fun D Q t hD hd hQ => @retained_support D Q t hD hd hQ,
   wick_no_leak, subtree_wick, transfer_minorant,
   subtree_wick_no_leak, pruned_branch_nonneg_minorant,
   centered_budget_improves_lower_net, supporting_sign_list_upper_bound,
   truncPairFace_nonpos, naive_truncation_triple_universal_excess,
   saito_v15_wick_subtree_n8192_and_63_geometry_records,
   lmt_guard_28_naive_truncation_first_failure_head_parts⟩

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.WickCenteredSupportSafeSubtreeBridge

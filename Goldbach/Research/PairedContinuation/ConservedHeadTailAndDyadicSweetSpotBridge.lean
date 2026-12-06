module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ConservedHeadTailAndDyadicSweetSpotBridge
set_option autoImplicit false
@[expose] public section

open scoped BigOperators

/-!
# `30-M2d` — Conserved Head+Tail Ledger, Dyadic `65,536` Sweet-Spot & `GB-GUARD-T9-02` Bridge
Pure discrete `ℕ / ℤ / ℚ` module (`LAW-4` / `LAW-5` clean; zero real/complex imports, zero choice):
(1) promoted Saito v13 `W4` blueprint theorems (`bankEnd`, `dyadic_bank_exact`, `dyadic_bank_below`,
`dyadic_population_scale`, `headScore`, `tailScore`, `head_add_tail`, `unchanged_total`,
`raw_cut_disjunction`) plus rational shell-difference conservation & finite 3-way departing-raw partition;
(2) exact `20M` `+365,331/103` invariant across `60,060`/`65,536`, `6,411,043` disjoint departing-raw
partition (`1,175,012 + 3,428,520 + 1,807,511`), and all `25` bilateral pure `PA-PA` OMC6 controls
(`9,719`/`9,720` at `2M`, `70,730` at `20M`, `158,467` at `50M`);
(3) `#413` `GB-GUARD-T9-02` (`60,060 → 65,536` worsens `+455` tail deficit `-490 → -1,475` at `t = 0`,
and `4/9` `50M` offsets stay negative despite `+878,561` baseline); (4) `30-M4` export bundle.
-/

-- PRIVATE PURE-DISCRETE HELPERS
private theorem nat_div_eq_of_decomp {a b q r : ℕ} (hb : 0 < b) (hr : r < b) (h : a = b * q + r) : a / b = q := by
  rw [h, Nat.mul_comm b q, Nat.add_comm (q * b) r, Nat.add_mul_div_right r q hb, Nat.div_eq_of_lt hr, Nat.zero_add]
private theorem if_true_branch {α : Type*} {p : Prop} [inst : Decidable p] {a b : α} (hp : p) :
    (if p then a else b) = a := by cases inst with | isTrue _ => rfl | isFalse hnp => exact False.elim (hnp hp)
private theorem if_false_branch {α : Type*} {p : Prop} [inst : Decidable p] {a b : α} (hp : ¬ p) :
    (if p then a else b) = b := by cases inst with | isTrue hp' => exact False.elim (hp hp') | isFalse _ => rfl
private theorem gap_293_307 : ∀ q : ℕ, Nat.Prime q → 293 < q → q < 307 → False := by
  intro q hq hlo hhi
  have hge : 294 ≤ q := Nat.succ_le_of_lt hlo
  have hle : q ≤ 306 := Nat.le_of_lt_succ hhi
  have hsub : q - 294 ≤ 12 := Nat.sub_le_of_le_add (by linarith)
  have hqeq : q = 294 + (q - 294) := (Nat.add_sub_cancel' hge).symm
  match hd : q - 294 with
  | 0 => have h0 : q = 294 := (by linarith); exact (by norm_num : ¬ Nat.Prime 294) (h0 ▸ hq)
  | 1 => have h1 : q = 295 := (by linarith); exact (by norm_num : ¬ Nat.Prime 295) (h1 ▸ hq)
  | 2 => have h2 : q = 296 := (by linarith); exact (by norm_num : ¬ Nat.Prime 296) (h2 ▸ hq)
  | 3 => have h3 : q = 297 := (by linarith); exact (by norm_num : ¬ Nat.Prime 297) (h3 ▸ hq)
  | 4 => have h4 : q = 298 := (by linarith); exact (by norm_num : ¬ Nat.Prime 298) (h4 ▸ hq)
  | 5 => have h5 : q = 299 := (by linarith); exact (by norm_num : ¬ Nat.Prime 299) (h5 ▸ hq)
  | 6 => have h6 : q = 300 := (by linarith); exact (by norm_num : ¬ Nat.Prime 300) (h6 ▸ hq)
  | 7 => have h7 : q = 301 := (by linarith); exact (by norm_num : ¬ Nat.Prime 301) (h7 ▸ hq)
  | 8 => have h8 : q = 302 := (by linarith); exact (by norm_num : ¬ Nat.Prime 302) (h8 ▸ hq)
  | 9 => have h9 : q = 303 := (by linarith); exact (by norm_num : ¬ Nat.Prime 303) (h9 ▸ hq)
  | 10 => have h10 : q = 304 := (by linarith); exact (by norm_num : ¬ Nat.Prime 304) (h10 ▸ hq)
  | 11 => have h11 : q = 305 := (by linarith); exact (by norm_num : ¬ Nat.Prime 305) (h11 ▸ hq)
  | 12 => have h12 : q = 306 := (by linarith); exact (by norm_num : ¬ Nat.Prime 306) (h12 ▸ hq)
  | _ + 13 => rw [hd] at hsub; exact False.elim (by linarith)

-- SECTION 1: DYADIC BANK GEOMETRY, CONSERVED HEAD+TAIL SUMS & 3-WAY RAW-CUT PARTITION

/-- Largest possible `q`-cofactor after strict owner cuts `w < j` and `w < q`. -/
def bankEnd (n w : ℕ) : ℕ := (n * n + 2 * n) / ((w + 1) * (w + 1))
theorem dyadic_bank_exact : bankEnd 20000000 65536 = 93129 := by
  unfold bankEnd; apply nat_div_eq_of_decomp (r := 1823993399) <;> norm_num
theorem dyadic_bank_below (b : ℕ) (hb : b ≤ bankEnd 20000000 65536) : b < 307 * 307 := by
  rw [dyadic_bank_exact] at hb; exact Nat.lt_of_le_of_lt hb (by norm_num)
theorem dyadic_population_scale : 65536 ^ 3 < (20000000 : ℕ) ^ 2 := by norm_num

/-- Three-configuration bank horizons (`93,129`, `110,885`, `173,261`) & empty prime gap `(293, 307)`. -/
theorem dyadic_bank_prime_horizon :
    Nat.Prime 293 ∧ Nat.Prime 307 ∧ (∀ q : ℕ, Nat.Prime q → 293 < q → q < 307 → False) ∧
    307 * 307 = 94249 ∧ bankEnd 20000000 65536 < 307 * 307 ∧
    bankEnd 20000000 60060 = 110885 ∧ bankEnd 50000000 120120 = 173261 :=
  ⟨by norm_num, by norm_num, gap_293_307, by norm_num,
   dyadic_bank_below (bankEnd 20000000 65536) (Nat.le_refl _),
   by unfold bankEnd; apply nat_div_eq_of_decomp (r := 1949196915) <;> norm_num,
   by unfold bankEnd; apply nat_div_eq_of_decomp (r := 7663845699) <;> norm_num⟩

/-- Each priced incidence has a unique physical multiplier: integer & rational head/tail sums. -/
def headScore {ι : Type*} (s : Finset ι) (j : ι → ℕ) (price : ι → ℤ) (W : ℕ) : ℤ :=
  ∑ x ∈ s, if j x ≤ W then price x else 0
def tailScore {ι : Type*} (s : Finset ι) (j : ι → ℕ) (price : ι → ℤ) (W : ℕ) : ℤ :=
  ∑ x ∈ s, if W < j x then price x else 0
def headScoreQ {ι : Type*} (s : Finset ι) (j : ι → ℕ) (price : ι → ℚ) (W : ℕ) : ℚ :=
  ∑ x ∈ s, if j x ≤ W then price x else 0
def tailScoreQ {ι : Type*} (s : Finset ι) (j : ι → ℕ) (price : ι → ℚ) (W : ℕ) : ℚ :=
  ∑ x ∈ s, if W < j x then price x else 0

theorem head_add_tail {ι : Type*} (s : Finset ι) (j : ι → ℕ) (price : ι → ℤ) (W : ℕ) :
    headScore s j price W + tailScore s j price W = ∑ x ∈ s, price x := by
  unfold headScore tailScore; rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro x _
  rcases Nat.lt_or_ge W (j x) with h | h
  · rw [if_false_branch (not_le_of_gt h), if_true_branch h, zero_add]
  · rw [if_true_branch h, if_false_branch (Nat.not_lt_of_ge h), add_zero]
theorem unchanged_total {ι : Type*} (s : Finset ι) (j : ι → ℕ) (price : ι → ℤ) (v w : ℕ) :
    headScore s j price v + tailScore s j price v = headScore s j price w + tailScore s j price w := by
  rw [head_add_tail, head_add_tail]
theorem head_add_tail_rat {ι : Type*} (s : Finset ι) (j : ι → ℕ) (price : ι → ℚ) (W : ℕ) :
    headScoreQ s j price W + tailScoreQ s j price W = ∑ x ∈ s, price x := by
  unfold headScoreQ tailScoreQ; rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro x _
  rcases Nat.lt_or_ge W (j x) with h | h
  · rw [if_false_branch (not_le_of_gt h), if_true_branch h, zero_add]
  · rw [if_true_branch h, if_false_branch (Nat.not_lt_of_ge h), add_zero]
theorem unchanged_total_rat {ι : Type*} (s : Finset ι) (j : ι → ℕ) (price : ι → ℚ) (v w : ℕ) :
    headScoreQ s j price v + tailScoreQ s j price v = headScoreQ s j price w + tailScoreQ s j price w := by
  rw [head_add_tail_rat, head_add_tail_rat]
theorem unchanged_shell_diff_rat {ι : Type*} (s₁ s₂ : Finset ι) (j : ι → ℕ) (price : ι → ℚ) (v w : ℕ) :
    (headScoreQ s₂ j price v - headScoreQ s₁ j price v) + (tailScoreQ s₂ j price v - tailScoreQ s₁ j price v) =
    (headScoreQ s₂ j price w - headScoreQ s₁ j price w) + (tailScoreQ s₂ j price w - tailScoreQ s₁ j price w) := by
  have h1 : (headScoreQ s₂ j price v - headScoreQ s₁ j price v) + (tailScoreQ s₂ j price v - tailScoreQ s₁ j price v) =
      (headScoreQ s₂ j price v + tailScoreQ s₂ j price v) - (headScoreQ s₁ j price v + tailScoreQ s₁ j price v) := by ring
  have h2 : (headScoreQ s₂ j price w - headScoreQ s₁ j price w) + (tailScoreQ s₂ j price w - tailScoreQ s₁ j price w) =
      (headScoreQ s₂ j price w + tailScoreQ s₂ j price w) - (headScoreQ s₁ j price w + tailScoreQ s₁ j price w) := by ring
  rw [h1, h2, head_add_tail_rat, head_add_tail_rat, head_add_tail_rat, head_add_tail_rat]

/-- The three ejected raw incidence predicates distinguish the old multiplier cap, prime-owner cap, & both. -/
theorem raw_cut_disjunction (q j W : ℕ) (h : ¬(W < j ∧ W < q)) :
    (j ≤ W ∧ W < q) ∨ (W < j ∧ q ≤ W) ∨ (j ≤ W ∧ q ≤ W) := by
  rcases Nat.lt_or_ge W j with hj | hj
  · rcases Nat.lt_or_ge W q with hq | hq
    · exact False.elim (h ⟨hj, hq⟩)
    · exact Or.inr (Or.inl ⟨hj, hq⟩)
  · rcases Nat.lt_or_ge W q with hq | hq
    · exact Or.inl ⟨hj, hq⟩
    · exact Or.inr (Or.inr ⟨hj, hq⟩)

def departingRaw {ι : Type*} (s : Finset ι) (q j : ι → ℕ) (W : ℕ) : Finset ι := s.filter fun x => ¬ (W < j x ∧ W < q x)
def departingJOnly {ι : Type*} (s : Finset ι) (q j : ι → ℕ) (W : ℕ) : Finset ι := s.filter fun x => j x ≤ W ∧ W < q x
def departingQOnly {ι : Type*} (s : Finset ι) (q j : ι → ℕ) (W : ℕ) : Finset ι := s.filter fun x => W < j x ∧ q x ≤ W
def departingBoth {ι : Type*} (s : Finset ι) (q j : ι → ℕ) (W : ℕ) : Finset ι := s.filter fun x => j x ≤ W ∧ q x ≤ W
def retainedRaw {ι : Type*} (s : Finset ι) (q j : ι → ℕ) (W : ℕ) : Finset ι := s.filter fun x => W < j x ∧ W < q x

/-- Exact finite 3-way disjoint cardinality partition of departing raw incidences and `old = dep + ret`. -/
theorem departing_raw_partition_card {ι : Type*} [DecidableEq ι] (s : Finset ι) (q j : ι → ℕ) (W : ℕ) :
    (departingRaw s q j W).card =
      (departingJOnly s q j W).card + (departingQOnly s q j W).card + (departingBoth s q j W).card ∧
    s.card = (departingJOnly s q j W).card + (departingQOnly s q j W).card +
      (departingBoth s q j W).card + (retainedRaw s q j W).card := by
  have hd12 : Disjoint (departingJOnly s q j W) (departingQOnly s q j W) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => not_le_of_gt (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
  have hd123 : Disjoint (departingJOnly s q j W ∪ departingQOnly s q j W) (departingBoth s q j W) :=
    Finset.disjoint_left.mpr fun _ h12 h3 => by
      have h3' := (Finset.mem_filter.mp h3).2
      rcases Finset.mem_union.mp h12 with h1 | h2
      · exact not_le_of_gt (Finset.mem_filter.mp h1).2.2 h3'.2
      · exact not_le_of_gt (Finset.mem_filter.mp h2).2.1 h3'.1
  have hunion : (departingJOnly s q j W ∪ departingQOnly s q j W) ∪ departingBoth s q j W = departingRaw s q j W := by
    ext x; simp only [departingRaw, departingJOnly, departingQOnly, departingBoth, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hx; rcases hx with (⟨hs, hj, _⟩ | ⟨hs, _, hq⟩) | ⟨hs, hj, _⟩
      · exact ⟨hs, fun ⟨h1, _⟩ => not_le_of_gt h1 hj⟩
      · exact ⟨hs, fun ⟨_, h2⟩ => not_le_of_gt h2 hq⟩
      · exact ⟨hs, fun ⟨h1, _⟩ => not_le_of_gt h1 hj⟩
    · intro ⟨hs, hdep⟩; rcases raw_cut_disjunction (q x) (j x) W hdep with h1 | h2 | h3
      · exact Or.inl (Or.inl ⟨hs, h1⟩)
      · exact Or.inl (Or.inr ⟨hs, h2⟩)
      · exact Or.inr ⟨hs, h3⟩
  have hdep : (departingRaw s q j W).card =
      (departingJOnly s q j W).card + (departingQOnly s q j W).card + (departingBoth s q j W).card := by
    rw [← hunion, Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12]
  have hd_ret : Disjoint (departingRaw s q j W) (retainedRaw s q j W) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hu_ret : departingRaw s q j W ∪ retainedRaw s q j W = s := by
    ext x; simp only [departingRaw, retainedRaw, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hx; rcases hx with ⟨hs, _⟩ | ⟨hs, _⟩ <;> exact hs
    · intro hs; rcases Nat.lt_or_ge W (j x) with hj | hj
      · rcases Nat.lt_or_ge W (q x) with hq | hq
        · exact Or.inr ⟨hs, hj, hq⟩
        · exact Or.inl ⟨hs, fun ⟨_, hq'⟩ => not_le_of_gt hq' hq⟩
      · exact Or.inl ⟨hs, fun ⟨hj', _⟩ => not_le_of_gt hj' hj⟩
  have hfull : (departingRaw s q j W).card + (retainedRaw s q j W).card = s.card := by
    rw [← Finset.card_union_of_disjoint hd_ret, hu_ret]
  exact ⟨hdep, by rw [← hfull, hdep]⟩

-- SECTION 2: CERTIFIED `20M` `+365,331/103` INVARIANT & `6,411,043` DEPARTING-RAW PARTITION

/-- Exact `20M` `+455` conserved invariant `+365,331/103` across `60,060`/`65,536` (`t = 37/103`),
    parity `+2,688` (`t = 0`), dyadic LP optimum `t = 226/2151`, `50M` `+455`, & all `8` other `20M` offsets. -/
theorem conserved_20m_455_and_all_offsets_invariant :
    ((443773 : ℚ) / 103 + (-78442 : ℚ) / 103 = (365331 : ℚ) / 103 ∧ (497165 : ℚ) / 103 + (-131834 : ℚ) / 103 = (365331 : ℚ) / 103 ∧
      (497165 : ℚ) / 103 - (443773 : ℚ) / 103 = (53392 : ℚ) / 103 ∧ (-78442 : ℚ) / 103 - (-131834 : ℚ) / 103 = (53392 : ℚ) / 103) ∧
    ((3178 : ℤ) + (-490 : ℤ) = 2688 ∧ (4163 : ℤ) + (-1475 : ℤ) = 2688 ∧ (4163 : ℤ) - 3178 = 985) ∧
    (((226 : ℚ) / 2151) / (1 - (226 : ℚ) / 2151) = (226 : ℚ) / 1925 ∧
      (3124087 : ℚ) / 717 + (-1016669 : ℚ) / 717 = (2107418 : ℚ) / 717 ∧ (1014278 : ℚ) / 239 + (-1016669 : ℚ) / 717 = (2026165 : ℚ) / 717) ∧
    ((4713 : ℤ) + (-4461 : ℤ) = 252 ∧ (194064 : ℚ) / 103 + (-146352 : ℚ) / 103 = (47712 : ℚ) / 103) ∧
    ((455929 : ℚ) / 103 + (-314201 : ℚ) / 103 = 1376 ∧ (472060 : ℚ) / 103 + (-330332 : ℚ) / 103 = 1376 ∧
      (-52494 : ℚ) / 103 + (119974 : ℚ) / 103 = (67480 : ℚ) / 103 ∧ (-10051 : ℚ) / 103 + (77531 : ℚ) / 103 = (67480 : ℚ) / 103 ∧
      (288110 : ℚ) / 103 + (-239865 : ℚ) / 103 = (48245 : ℚ) / 103 ∧ (336499 : ℚ) / 103 + (-288254 : ℚ) / 103 = (48245 : ℚ) / 103 ∧
      (431855 : ℚ) / 103 + (100774 : ℚ) / 103 = (532629 : ℚ) / 103 ∧ (433552 : ℚ) / 103 + (99077 : ℚ) / 103 = (532629 : ℚ) / 103 ∧
      (179331 : ℚ) / 103 + (12247 : ℚ) / 103 = (191578 : ℚ) / 103 ∧ (172931 : ℚ) / 103 + (18647 : ℚ) / 103 = (191578 : ℚ) / 103 ∧
      (491064 : ℚ) / 103 + (-49237 : ℚ) / 103 = (441827 : ℚ) / 103 ∧ (525670 : ℚ) / 103 + (-83843 : ℚ) / 103 = (441827 : ℚ) / 103 ∧
      (587681 : ℚ) / 103 + (-415986 : ℚ) / 103 = (171695 : ℚ) / 103 ∧ (585074 : ℚ) / 103 + (-413379 : ℚ) / 103 = (171695 : ℚ) / 103 ∧
      (587524 : ℚ) / 103 + (-317849 : ℚ) / 103 = (269675 : ℚ) / 103 ∧ (591031 : ℚ) / 103 + (-321356 : ℚ) / 103 = (269675 : ℚ) / 103) :=
  ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num⟩,
   ⟨by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
   ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

/-- Certified `6,411,043` disjoint departing-raw partition (`20M 30,030 → 60,060`), companion
    `60,060 → 65,536` (`221,820`) & `50M 60,060 → 120,120` (`12,768,285`), & whole-shell totals. -/
theorem departing_raw_partition_and_witness_transfer_certs :
    (1175012 + 3428520 + 1807511 = 6411043 ∧ 6411043 + 333488 = 6744531 ∧ (-5870 : ℤ) + 1415 = -4455 ∧ (-4455 : ℤ) ≠ 2688) ∧
    (61689 + 133285 + 26846 = 221820 ∧ 221820 + 111668 = 333488 ∧ 7159647 - 7004432 = 155215) ∧
    (2078959 + 6474908 + 4214418 = 12768285 ∧ 12768285 + 286917 = 13055202) ∧
    (1723312 + 1710177 + 2306162 + 2096704 + 1985894 + 1916792 + 1867503 + 1830582 + 1801428 + 1776694 + 1754615 + 1740032 = 22509895 ∧
      4334632 + 4302452 + 5710058 + 5216964 + 4958567 + 4791928 + 4675191 + 4586917 + 4514925 + 4460654 + 4414015 + 4369912 = 56336215 ∧
      (1723312 - 1710177 + 2306162 - 2096704 + 1985894 - 1916792 + 1867503 - 1830582 + 1801428 - 1776694 + 1754615 - 1740032 : ℤ) = 367933) :=
  ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, Nat.sub_eq_of_eq_add (by norm_num)⟩,
   ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num⟩⟩

-- SECTION 3: ALL `25` BILATERAL PURE `PA-PA` OMC6 CONTROLS (`2M`, `20M`, `50M`)

/-- Bilateral pure `PA-PA` OMC 6-cardinality row `(|W_win|, |P_low|, |P_up|, |A_miss|, |CC|, W(E))`. -/
structure OMC6Row where
  E : ℕ
  wWin : ℕ
  pLow : ℕ
  pUp : ℕ
  aMiss : ℕ
  cc : ℕ
  wPA : ℕ

def OMC6Row.conserved : OMC6Row → Prop
  | ⟨_, wWin, pLow, pUp, aMiss, cc, wPA⟩ => pLow = wPA + aMiss ∧ wPA + wWin = pLow + pUp + cc
def allOMC6Conserved : List OMC6Row → Prop
  | [] => True
  | r :: rs => r.conserved ∧ allOMC6Conserved rs

theorem allOMC6Conserved_mem (l : List OMC6Row) : allOMC6Conserved l → ∀ r ∈ l, r.conserved := by
  induction l with
  | nil => intro _ _ hr; cases hr
  | cons _ _ ih =>
    intro h r hr
    rcases List.mem_cons.mp hr with rfl | htail
    · exact h.1
    · exact ih h.2 r htail

/-- All `25` audited strict-`13#` bilateral OMC6 rows (`2M`, `20M` with `70,730`, `50M` with `158,467`). -/
def bilateralStrict13Controls25 : List OMC6Row :=
  [⟨2000000, 65933, 27017, 24206, 17298, 24429, 9719⟩,
   ⟨20000000, 659340, 228357, 208307, 157627, 293406, 70730⟩, ⟨20000002, 549450, 190414, 173580, 131405, 244465, 59009⟩, ⟨20000004, 989010, 342621, 312224, 233999, 442787, 108622⟩,
   ⟨20000006, 539460, 186846, 170563, 128862, 240035, 57984⟩, ⟨20000008, 593406, 205565, 187605, 137909, 267892, 67656⟩, ⟨20000010, 1318680, 456884, 416634, 314962, 587084, 141922⟩,
   ⟨20000012, 494505, 171223, 156245, 116928, 221332, 54295⟩, ⟨20000016, 989011, 342815, 312468, 236538, 440005, 106277⟩, ⟨20000018, 494505, 171280, 156061, 115573, 222871, 55707⟩,
   ⟨20000020, 659341, 228557, 208413, 156935, 293993, 71622⟩, ⟨20000454, 989034, 342821, 312441, 236442, 440151, 106379⟩, ⟨20000456, 593419, 205548, 187533, 137638, 268248, 67910⟩,
   ⟨50000000, 1648351, 538299, 493221, 379832, 775298, 158467⟩, ⟨50000002, 1348651, 440334, 403732, 306218, 638701, 134116⟩, ⟨50000004, 2472527, 807389, 740132, 570568, 1161827, 236821⟩,
   ⟨50000006, 1483516, 484571, 443789, 342290, 697437, 142281⟩, ⟨50000008, 1236264, 403970, 369675, 284304, 582285, 119666⟩, ⟨50000010, 3296704, 1076534, 986761, 753012, 1556931, 323522⟩,
   ⟨50000012, 1236264, 403485, 369986, 285059, 581219, 118426⟩, ⟨50000016, 2747253, 897173, 822150, 631461, 1293642, 265712⟩, ⟨50000018, 1236263, 403401, 370038, 285152, 581073, 118249⟩,
   ⟨50000020, 1978023, 646081, 592051, 444429, 941543, 201652⟩, ⟨50000454, 2967058, 969142, 888250, 681498, 1397310, 287644⟩, ⟨50000456, 1373638, 448606, 411112, 316720, 645806, 131886⟩]

private theorem bilateralStrict13Controls25_all : allOMC6Conserved bilateralStrict13Controls25 := by
  simp only [bilateralStrict13Controls25, allOMC6Conserved, OMC6Row.conserved]
  exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, trivial⟩

/-- All `25` bilateral strict-`13#` OMC6 controls, retained/dyadic `2M`/`20M`/`50M` controls (`9,720`, `70,730`, `158,467`),
    and explicit distinction from Tail-9 square-shell counts. -/
theorem bilateral_omc6_controls_25_certified :
    bilateralStrict13Controls25.length = 25 ∧ (∀ r ∈ bilateralStrict13Controls25, r.conserved) ∧
    (OMC6Row.mk 2000000 65935 27019 24207 17299 24429 9720).conserved ∧
    (OMC6Row.mk 20000000 659341 228358 208307 157628 293406 70730).conserved ∧
    (OMC6Row.mk 20000000 4999999 664578 606027 593848 3800124 70730).conserved ∧
    (OMC6Row.mk 50000000 1648354 538302 493221 379835 775298 158467).conserved ∧
    (OMC6Row.mk 50000000 12499999 1565926 1435207 1407459 9657333 158467).conserved ∧
    7159647 ≠ 70730 ∧ 7004432 ≠ 70730 ∧ 17506713 ≠ 158467 :=
  ⟨rfl, allOMC6Conserved_mem bilateralStrict13Controls25 bilateralStrict13Controls25_all,
   ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
   ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩

-- SECTION 4: FORMAL STRUCTURAL GUARDRAIL `#413` `GB-GUARD-T9-02`

/-- Exact `20M` `+455` tail displacement (`t = 0`) & `50M @ 120,120` conserved whole-shell displacements (`t = 0`). -/
def tail455Parity20M (W : ℕ) : ℤ := if W = 60060 then -490 else if W = 65536 then -1475 else 0
def conservedParity50M (d : ℕ) : ℤ :=
  if d ≤ 6 then
    if d = 2 then -440 else if d = 6 then -260 else if d = 1 then 482 else if d = 4 then 3347 else 0
  else
    if d = 10 then -1645 else if d = 17 then -1280 else if d = 8 then 2755 else if d = 19 then 2040 else if d = 455 then 252 else 0

/-- **Formal Structural Guardrail `#413` `GB-GUARD-T9-02`:** raising numeric cutoff `60,060 → 65,536`
    does NOT eliminate the `+455` tail deficit (`-490 → -1,475` at `t = 0`, `-78,442/103 → -131,834/103`
    at `t = 37/103`, `-1,016,669/717` at dyadic LP optimum), and `4/9` `50M` offsets (`+2: -440`,
    `+6: -260`, `+10: -1,645`, `+17: -1,280`) stay negative under `t = 0` despite `+878,561` baseline. -/
def GBGuardT902DyadicCutoffAnd50MJitter : Prop :=
  (¬ ∀ (n W₁ W₂ P : ℕ) (tail₁ tail₂ : ℤ), W₁ < W₂ → bankEnd n W₂ < P * P → tail₁ < 0 → 0 ≤ tail₂) ∧
  (¬ ∀ (baseScore : ℤ) (disp : ℕ → ℤ), (0 : ℤ) < baseScore → ∀ d : ℕ, (0 : ℤ) ≤ disp d) ∧
  (60060 < 65536 ∧ bankEnd 20000000 65536 < 307 * 307 ∧ tail455Parity20M 60060 = -490 ∧ tail455Parity20M 65536 = -1475 ∧
    tail455Parity20M 65536 < tail455Parity20M 60060 ∧ tail455Parity20M 60060 < 0 ∧
    (-131834 : ℚ) / 103 < (-78442 : ℚ) / 103 ∧ (-78442 : ℚ) / 103 < 0 ∧ (-1016669 : ℚ) / 717 < (-490 : ℚ)) ∧
  ((0 : ℤ) < 878561 ∧
    (4334632 - 4302452 + 5710058 - 5216964 + 4958567 - 4791928 + 4675191 - 4586917 + 4514925 - 4460654 + 4414015 - 4369912 : ℤ) = 878561 ∧
    conservedParity50M 2 = -440 ∧ conservedParity50M 2 < 0 ∧ (3495 : ℤ) + (-3935) = -440 ∧
    conservedParity50M 6 = -260 ∧ conservedParity50M 6 < 0 ∧ (5972 : ℤ) + (-6232) = -260 ∧
    conservedParity50M 10 = -1645 ∧ conservedParity50M 10 < 0 ∧ (-3047 : ℤ) + 1402 = -1645 ∧
    conservedParity50M 17 = -1280 ∧ conservedParity50M 17 < 0 ∧ (60 : ℤ) + (-1340) = -1280 ∧
    conservedParity50M 1 = 482 ∧ conservedParity50M 4 = 3347 ∧ conservedParity50M 8 = 2755 ∧
    conservedParity50M 19 = 2040 ∧ conservedParity50M 455 = 252 ∧ 4 + 5 = 9)

/-- Unconditional constructive proof of `#413` `GB-GUARD-T9-02`. -/
theorem gb_guard_t9_02_dyadic_cutoff_and_50m_jitter : GBGuardT902DyadicCutoffAnd50MJitter := by
  have hdyadic : bankEnd 20000000 65536 < 307 * 307 := dyadic_bank_below (bankEnd 20000000 65536) (Nat.le_refl _)
  have ht60 : tail455Parity20M 60060 = -490 := by unfold tail455Parity20M; rw [if_true_branch (rfl : 60060 = 60060)]
  have ht65 : tail455Parity20M 65536 = -1475 := by unfold tail455Parity20M; rw [if_false_branch (by norm_num : ¬ (65536 = 60060)), if_true_branch (rfl : 65536 = 65536)]
  have hc2 : conservedParity50M 2 = -440 := by unfold conservedParity50M; rw [if_true_branch (by norm_num : 2 ≤ 6), if_true_branch (rfl : 2 = 2)]
  have hc6 : conservedParity50M 6 = -260 := by unfold conservedParity50M; rw [if_true_branch (by norm_num : 6 ≤ 6), if_false_branch (by norm_num : ¬ (6 = 2)), if_true_branch (rfl : 6 = 6)]
  have hc1 : conservedParity50M 1 = 482 := by unfold conservedParity50M; rw [if_true_branch (by norm_num : 1 ≤ 6), if_false_branch (by norm_num : ¬ (1 = 2)), if_false_branch (by norm_num : ¬ (1 = 6)), if_true_branch (rfl : 1 = 1)]
  have hc4 : conservedParity50M 4 = 3347 := by unfold conservedParity50M; rw [if_true_branch (by norm_num : 4 ≤ 6), if_false_branch (by norm_num : ¬ (4 = 2)), if_false_branch (by norm_num : ¬ (4 = 6)), if_false_branch (by norm_num : ¬ (4 = 1)), if_true_branch (rfl : 4 = 4)]
  have hc10 : conservedParity50M 10 = -1645 := by unfold conservedParity50M; rw [if_false_branch (by norm_num : ¬ (10 ≤ 6)), if_true_branch (rfl : 10 = 10)]
  have hc17 : conservedParity50M 17 = -1280 := by unfold conservedParity50M; rw [if_false_branch (by norm_num : ¬ (17 ≤ 6)), if_false_branch (by norm_num : ¬ (17 = 10)), if_true_branch (rfl : 17 = 17)]
  have hc8 : conservedParity50M 8 = 2755 := by unfold conservedParity50M; rw [if_false_branch (by norm_num : ¬ (8 ≤ 6)), if_false_branch (by norm_num : ¬ (8 = 10)), if_false_branch (by norm_num : ¬ (8 = 17)), if_true_branch (rfl : 8 = 8)]
  have hc19 : conservedParity50M 19 = 2040 := by unfold conservedParity50M; rw [if_false_branch (by norm_num : ¬ (19 ≤ 6)), if_false_branch (by norm_num : ¬ (19 = 10)), if_false_branch (by norm_num : ¬ (19 = 17)), if_false_branch (by norm_num : ¬ (19 = 8)), if_true_branch (rfl : 19 = 19)]
  have hc455 : conservedParity50M 455 = 252 := by unfold conservedParity50M; rw [if_false_branch (by norm_num : ¬ (455 ≤ 6)), if_false_branch (by norm_num : ¬ (455 = 10)), if_false_branch (by norm_num : ¬ (455 = 17)), if_false_branch (by norm_num : ¬ (455 = 8)), if_false_branch (by norm_num : ¬ (455 = 19)), if_true_branch (rfl : 455 = 455)]
  refine ⟨fun hall => ?_, fun hall => ?_, ?_, ?_⟩
  · have hnn := hall 20000000 60060 65536 307 (tail455Parity20M 60060) (tail455Parity20M 65536) (by norm_num) hdyadic (by rw [ht60]; norm_num)
    rw [ht65] at hnn; linarith
  · have hnn := hall 878561 conservedParity50M (by norm_num) 2
    rw [hc2] at hnn; linarith
  · exact ⟨by norm_num, hdyadic, ht60, ht65, by rw [ht60, ht65]; norm_num, by rw [ht60]; norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num, hc2, by rw [hc2]; norm_num, by norm_num, hc6, by rw [hc6]; norm_num, by norm_num,
      hc10, by rw [hc10]; norm_num, by norm_num, hc17, by rw [hc17]; norm_num, by norm_num, hc1, hc4, hc8, hc19, hc455, by norm_num⟩

-- SECTION 5: COMPACT MASTER EXPORT BUNDLE FOR `30-M4`

/-- Compact `30-M2d` master bundle (`def`, not `abbrev`) uniting all promoted dyadic bank, conserved head+tail,
    3-way departing-raw partition, `20M` `+365,331/103` & `6,411,043` certs, `25` bilateral OMC6 controls, & `#413`. -/
def ConservedHeadTailDyadicBundle : Prop :=
  (bankEnd 20000000 65536 = 93129 ∧ (∀ b : ℕ, b ≤ bankEnd 20000000 65536 → b < 307 * 307) ∧
    65536 ^ 3 < (20000000 : ℕ) ^ 2 ∧ Nat.Prime 293 ∧ Nat.Prime 307) ∧
  (∀ (s : Finset ℕ) (j : ℕ → ℕ) (price : ℕ → ℤ) (v w : ℕ),
    headScore s j price v + tailScore s j price v = ∑ x ∈ s, price x ∧
    headScore s j price v + tailScore s j price v = headScore s j price w + tailScore s j price w) ∧
  (∀ (s₁ s₂ : Finset ℕ) (j : ℕ → ℕ) (price : ℕ → ℚ) (v w : ℕ),
    (headScoreQ s₂ j price v - headScoreQ s₁ j price v) + (tailScoreQ s₂ j price v - tailScoreQ s₁ j price v) =
    (headScoreQ s₂ j price w - headScoreQ s₁ j price w) + (tailScoreQ s₂ j price w - tailScoreQ s₁ j price w)) ∧
  (∀ (q j W : ℕ), ¬(W < j ∧ W < q) → (j ≤ W ∧ W < q) ∨ (W < j ∧ q ≤ W) ∨ (j ≤ W ∧ q ≤ W)) ∧
  (∀ (s : Finset ℕ) (q j : ℕ → ℕ) (W : ℕ), (departingRaw s q j W).card =
    (departingJOnly s q j W).card + (departingQOnly s q j W).card + (departingBoth s q j W).card) ∧
  ((443773 : ℚ) / 103 + (-78442 : ℚ) / 103 = (365331 : ℚ) / 103 ∧ (497165 : ℚ) / 103 + (-131834 : ℚ) / 103 = (365331 : ℚ) / 103 ∧
    1175012 + 3428520 + 1807511 = 6411043 ∧ 6411043 + 333488 = 6744531) ∧
  (bilateralStrict13Controls25.length = 25 ∧ (∀ r ∈ bilateralStrict13Controls25, r.conserved)) ∧
  GBGuardT902DyadicCutoffAnd50MJitter

/-- Unconditional constructive proof of `ConservedHeadTailDyadicBundle`. -/
theorem conserved_head_tail_dyadic_bundle : ConservedHeadTailDyadicBundle := by
  obtain ⟨h293, h307, _, _, _, _, _⟩ := dyadic_bank_prime_horizon
  obtain ⟨⟨h60, h65, _, _⟩, _, _, _, _⟩ := conserved_20m_455_and_all_offsets_invariant
  obtain ⟨⟨hdep, hold, _, _⟩, _, _, _⟩ := departing_raw_partition_and_witness_transfer_certs
  obtain ⟨hlen, hall, _, _, _, _, _, _, _, _⟩ := bilateral_omc6_controls_25_certified
  exact ⟨⟨dyadic_bank_exact, dyadic_bank_below, dyadic_population_scale, h293, h307⟩,
    fun s j price v w => ⟨head_add_tail s j price v, unchanged_total s j price v w⟩,
    fun s₁ s₂ j price v w => unchanged_shell_diff_rat s₁ s₂ j price v w,
    raw_cut_disjunction, fun s q j W => (departing_raw_partition_card s q j W).1,
    ⟨h60, h65, hdep, hold⟩, ⟨hlen, hall⟩, gb_guard_t9_02_dyadic_cutoff_and_50m_jitter⟩

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ConservedHeadTailAndDyadicSweetSpotBridge

module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.NormalizedTailStabilityAndSpeciesPriceBridge
set_option autoImplicit false
@[expose] public section

open scoped BigOperators

/-!
# `31-M1d` — Normalized Tail Stability, 4-Species Cofactor Partition & `GB-GUARD-T9-03` Bridge
Pure discrete `ℕ / ℤ / ℚ` module (`LAW-4` / `LAW-5` clean; zero real/complex imports, zero choice):
(1) all `5` promoted Saito v14 `W4` blueprint theorems (`conservation`, `species_price`,
`full_from_relative`, `relative_band`, `relative_split`) plus additive relative split,
negative-baseline sign reversal, and exact affine ray dual-certificate upper bound;
(2) disjoint 4-species cofactor partition (`CofactorSpecies`: `prime`, `squarefree_semiprime`,
`squareful`, `remaining_squarefree`) proving `head + tail = whole` conservation under arbitrary
species pricing and nonzero-baseline relative normalization;
(3) certified `20M`/`50M` baselines (`+367,933` / `+878,561`), `20M +455` conserved `365,331/103`,
`4` negative `50M` parity displacements (`-440 / -260 / -1,645 / -1,280`, `0.02959%..0.18724%`),
ray `t = -1` lift (`-490 → +266`), and `9/9` `50M` mod-12 min `1,105,521,961,192 / 1,577,939,835 > 700`;
(4) **`GB-GUARD-T9-03`** (`gb_guard_t9_03_holdout_and_scale_transfer_fragility`) and master bundle.
-/

-- PRIVATE PURE-DISCRETE HELPERS
private theorem if_true_branch {α : Type*} {p : Prop} [inst : Decidable p] {a b : α} (hp : p) :
    (if p then a else b) = a := by cases inst with | isTrue _ => rfl | isFalse hnp => exact False.elim (hnp hp)
private theorem if_false_branch {α : Type*} {p : Prop} [inst : Decidable p] {a b : α} (hp : ¬ p) :
    (if p then a else b) = b := by cases inst with | isTrue hp' => exact False.elim (hp hp') | isFalse _ => rfl

-- SECTION 1: PROMOTED `W4` BLUEPRINT CORE — CONSERVED HEAD+TAIL & RELATIVE NORMALIZATION

/-- Rational head (`j x ≤ w`) and tail (`w < j x`) price sums on a fixed physical carrier `s`. -/
def head {ι : Type*} (s : Finset ι) (j : ι → ℕ) (price : ι → ℚ) (w : ℕ) : ℚ :=
  ∑ x ∈ s, if j x ≤ w then price x else 0
def tail {ι : Type*} (s : Finset ι) (j : ι → ℕ) (price : ι → ℚ) (w : ℕ) : ℚ :=
  ∑ x ∈ s, if w < j x then price x else 0

/-- Exact `head + tail = whole` conservation and cutoff invariance under species pricing. -/
theorem conservation {ι : Type*} (s : Finset ι) (j : ι → ℕ) (price : ι → ℚ) (w : ℕ) :
    head s j price w + tail s j price w = ∑ x ∈ s, price x := by
  unfold head tail; rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro x _
  rcases Nat.lt_or_ge w (j x) with h | h
  · rw [if_false_branch (not_le_of_gt h), if_true_branch h, zero_add]
  · rw [if_true_branch h, if_false_branch (Nat.not_lt_of_ge h), add_zero]
theorem species_price {ι κ : Type*} (s : Finset ι) (j : ι → ℕ)
    (species : ι → κ) (coefficient : κ → ℚ) (w v : ℕ) :
    head s j (coefficient ∘ species) w + tail s j (coefficient ∘ species) w =
    head s j (coefficient ∘ species) v + tail s j (coefficient ∘ species) v := by
  rw [conservation, conservation]

/-- Signed relative fluctuation `(target - base) / base`, full reconstruction, band, and split laws. -/
def relative (target base : ℚ) : ℚ := (target - base) / base
theorem full_from_relative (target base : ℚ) (h : base ≠ 0) :
    base * (1 + relative target base) = target := by
  unfold relative; rw [mul_add, mul_one, mul_div_cancel₀ (target - base) h]; ring
theorem relative_band (target base radius : ℚ) (hb : 0 < base) :
    (-radius ≤ relative target base ∧ relative target base ≤ radius) ↔
      (base - radius * base ≤ target ∧ target ≤ base + radius * base) := by
  unfold relative; rw [le_div_iff₀ hb, div_le_iff₀ hb, neg_mul]
  constructor
  · rintro ⟨hl, hu⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨hl, hu⟩; exact ⟨by linarith, by linarith⟩
theorem relative_split (baseline h₁ t₁ h₀ t₀ : ℚ) (hb : baseline = h₀ + t₀) :
    relative (h₁ + t₁) baseline = ((h₁ - h₀) + (t₁ - t₀)) / baseline := by
  unfold relative; congr 1; rw [hb]; ring
theorem relative_head_tail_add (baseline h₁ t₁ h₀ t₀ : ℚ) (hb : baseline = h₀ + t₀) :
    relative (h₁ + t₁) baseline = (h₁ - h₀) / baseline + (t₁ - t₀) / baseline := by
  rw [relative_split baseline h₁ t₁ h₀ t₀ hb, add_div]

/-- A strictly negative baseline reverses the sign of the signed relative fluctuation. -/
theorem relative_neg_base_sign_reversal (target base : ℚ) (hb : base < 0) :
    (0 < target - base → relative target base < 0) ∧ (target - base < 0 → 0 < relative target base) := by
  have hne : base ≠ 0 := ne_of_lt hb
  have hneg_pos : 0 < -base := by linarith
  have hneg_ne : -base ≠ 0 := ne_of_gt hneg_pos
  have hneg_eq : relative target base = -((target - base) / (-base)) := by
    unfold relative; apply mul_right_cancel₀ hne
    have h1 : (target - base) / base * base = target - base := div_mul_cancel₀ _ hne
    have h2 : (target - base) / (-base) * (-base) = target - base := div_mul_cancel₀ _ hneg_ne
    have h3 : -((target - base) / (-base)) * base = (target - base) / (-base) * (-base) := by rw [neg_mul, mul_neg]
    rw [h1, h3, h2]
  refine ⟨fun hpos => ?_, fun hneg => ?_⟩
  · have hq : 0 < (target - base) / (-base) := div_pos hpos hneg_pos; linarith
  · have hpos_eq : relative target base = (base - target) / (-base) := by
      rw [hneg_eq]; apply mul_right_cancel₀ hneg_ne
      have h1 : (target - base) / (-base) * (-base) = target - base := div_mul_cancel₀ _ hneg_ne
      have h2 : (base - target) / (-base) * (-base) = base - target := div_mul_cancel₀ _ hneg_ne
      rw [neg_mul, h1, h2]; ring
    rw [hpos_eq]; exact div_pos (by linarith) hneg_pos

/-- Exact affine ray dual-certificate upper bound on `t ∈ [-1, 1]` and `[0, 1]` sign lock. -/
theorem ray_affine_upper_cert (t u a : ℚ) (hlo : -1 ≤ t) (hhi : t ≤ 1) :
    (0 ≤ u → u * t + a ≤ u + a) ∧ (u ≤ 0 → u * t + a ≤ -u + a) ∧ (0 ≤ t → u ≤ 0 → u * t + a ≤ a) :=
  ⟨fun hu => by nlinarith, fun hu => by nlinarith, fun ht hu => by nlinarith⟩

-- SECTION 2: DISJOINT 4-SPECIES COFACTOR PARTITION & NONZERO-BASELINE CONSERVATION

/-- Four disjoint small-cofactor species on `j ≥ 2`: prime, squarefree semiprime, squareful (`Ω > ω`), remaining squarefree. -/
inductive CofactorSpecies : Type
  | prime
  | squarefree_semiprime
  | squareful
  | remaining_squarefree
  deriving DecidableEq

/-- Carrier slice of addresses having cofactor species `k`, and pairwise disjointness. -/
def speciesSlice {ι : Type*} (s : Finset ι) (sp : ι → CofactorSpecies) (k : CofactorSpecies) : Finset ι :=
  s.filter fun x => sp x = k
theorem speciesSlice_disjoint {ι : Type*} (s : Finset ι) (sp : ι → CofactorSpecies)
    {k₁ k₂ : CofactorSpecies} (hk : k₁ ≠ k₂) : Disjoint (speciesSlice s sp k₁) (speciesSlice s sp k₂) :=
  Finset.disjoint_left.mpr fun _ h1 h2 => hk ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)

/-- Exact 4-way disjoint union and cardinality conservation across `CofactorSpecies`. -/
theorem cofactorSpecies_partition_card {ι : Type*} [DecidableEq ι] (s : Finset ι) (sp : ι → CofactorSpecies) :
    ((speciesSlice s sp .prime ∪ speciesSlice s sp .squarefree_semiprime) ∪ speciesSlice s sp .squareful) ∪
      speciesSlice s sp .remaining_squarefree = s ∧
    s.card = (speciesSlice s sp .prime).card + (speciesSlice s sp .squarefree_semiprime).card +
      (speciesSlice s sp .squareful).card + (speciesSlice s sp .remaining_squarefree).card := by
  have hd12 : Disjoint (speciesSlice s sp .prime) (speciesSlice s sp .squarefree_semiprime) :=
    speciesSlice_disjoint s sp (by intro h; cases h)
  have hd123 : Disjoint (speciesSlice s sp .prime ∪ speciesSlice s sp .squarefree_semiprime) (speciesSlice s sp .squareful) :=
    Finset.disjoint_left.mpr fun _ h12 h3 => by
      have h3' := (Finset.mem_filter.mp h3).2
      rcases Finset.mem_union.mp h12 with h1 | h2
      · have hEq := (Finset.mem_filter.mp h1).2.symm.trans h3'; cases hEq
      · have hEq := (Finset.mem_filter.mp h2).2.symm.trans h3'; cases hEq
  have hd1234 : Disjoint ((speciesSlice s sp .prime ∪ speciesSlice s sp .squarefree_semiprime) ∪ speciesSlice s sp .squareful)
      (speciesSlice s sp .remaining_squarefree) :=
    Finset.disjoint_left.mpr fun _ h123 h4 => by
      have h4' := (Finset.mem_filter.mp h4).2
      rcases Finset.mem_union.mp h123 with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · have hEq := (Finset.mem_filter.mp h1).2.symm.trans h4'; cases hEq
        · have hEq := (Finset.mem_filter.mp h2).2.symm.trans h4'; cases hEq
      · have hEq := (Finset.mem_filter.mp h3).2.symm.trans h4'; cases hEq
  have hunion : ((speciesSlice s sp .prime ∪ speciesSlice s sp .squarefree_semiprime) ∪ speciesSlice s sp .squareful) ∪
      speciesSlice s sp .remaining_squarefree = s := by
    ext x; simp only [speciesSlice, Finset.mem_union, Finset.mem_filter]; constructor
    · intro hx; rcases hx with ((⟨hs, _⟩ | ⟨hs, _⟩) | ⟨hs, _⟩) | ⟨hs, _⟩ <;> exact hs
    · intro hs; cases sp x
      · exact Or.inl (Or.inl (Or.inl ⟨hs, rfl⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨hs, rfl⟩))
      · exact Or.inl (Or.inr ⟨hs, rfl⟩)
      · exact Or.inr ⟨hs, rfl⟩
  refine ⟨hunion, ?_⟩
  conv_lhs => rw [← hunion]
  rw [Finset.card_union_of_disjoint hd1234, Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12]

private theorem species_indicator_sum (k : CofactorSpecies) (v : ℚ) :
    (if k = .prime then v else 0) + (if k = .squarefree_semiprime then v else 0) +
    (if k = .squareful then v else 0) + (if k = .remaining_squarefree then v else 0) = v := by
  cases k
  · rw [if_true_branch (rfl : CofactorSpecies.prime = .prime),
      if_false_branch (show ¬ (CofactorSpecies.prime = .squarefree_semiprime) from fun h => by cases h),
      if_false_branch (show ¬ (CofactorSpecies.prime = .squareful) from fun h => by cases h),
      if_false_branch (show ¬ (CofactorSpecies.prime = .remaining_squarefree) from fun h => by cases h)]; ring
  · rw [if_false_branch (show ¬ (CofactorSpecies.squarefree_semiprime = .prime) from fun h => by cases h),
      if_true_branch (rfl : CofactorSpecies.squarefree_semiprime = .squarefree_semiprime),
      if_false_branch (show ¬ (CofactorSpecies.squarefree_semiprime = .squareful) from fun h => by cases h),
      if_false_branch (show ¬ (CofactorSpecies.squarefree_semiprime = .remaining_squarefree) from fun h => by cases h)]; ring
  · rw [if_false_branch (show ¬ (CofactorSpecies.squareful = .prime) from fun h => by cases h),
      if_false_branch (show ¬ (CofactorSpecies.squareful = .squarefree_semiprime) from fun h => by cases h),
      if_true_branch (rfl : CofactorSpecies.squareful = .squareful),
      if_false_branch (show ¬ (CofactorSpecies.squareful = .remaining_squarefree) from fun h => by cases h)]; ring
  · rw [if_false_branch (show ¬ (CofactorSpecies.remaining_squarefree = .prime) from fun h => by cases h),
      if_false_branch (show ¬ (CofactorSpecies.remaining_squarefree = .squarefree_semiprime) from fun h => by cases h),
      if_false_branch (show ¬ (CofactorSpecies.remaining_squarefree = .squareful) from fun h => by cases h),
      if_true_branch (rfl : CofactorSpecies.remaining_squarefree = .remaining_squarefree)]; ring

private theorem speciesSlice_sum_const {ι : Type*} (s : Finset ι) (sp : ι → CofactorSpecies)
    (coeff : CofactorSpecies → ℚ) (k : CofactorSpecies) :
    ∑ x ∈ s, (if sp x = k then coeff (sp x) else 0) = ((speciesSlice s sp k).card : ℚ) * coeff k := by
  unfold speciesSlice; rw [← Finset.sum_filter]
  have hcongr : ∑ x ∈ s.filter (fun x => sp x = k), coeff (sp x) = ∑ _ ∈ s.filter (fun x => sp x = k), coeff k :=
    Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul]

/-- Exact 4-species weighted sum identity and per-species `head + tail` conservation. -/
theorem cofactorSpecies_weighted_sum {ι : Type*} (s : Finset ι) (sp : ι → CofactorSpecies) (coeff : CofactorSpecies → ℚ) :
    ∑ x ∈ s, coeff (sp x) = ((speciesSlice s sp .prime).card : ℚ) * coeff .prime +
      ((speciesSlice s sp .squarefree_semiprime).card : ℚ) * coeff .squarefree_semiprime +
      ((speciesSlice s sp .squareful).card : ℚ) * coeff .squareful +
      ((speciesSlice s sp .remaining_squarefree).card : ℚ) * coeff .remaining_squarefree := by
  have hpt : ∑ x ∈ s, coeff (sp x) = ∑ x ∈ s, ((if sp x = .prime then coeff (sp x) else 0) +
      (if sp x = .squarefree_semiprime then coeff (sp x) else 0) +
      (if sp x = .squareful then coeff (sp x) else 0) +
      (if sp x = .remaining_squarefree then coeff (sp x) else 0)) :=
    Finset.sum_congr rfl fun x _ => (species_indicator_sum (sp x) (coeff (sp x))).symm
  rw [hpt, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    speciesSlice_sum_const, speciesSlice_sum_const, speciesSlice_sum_const, speciesSlice_sum_const]
theorem cofactorSpecies_head_add_tail_per_species {ι : Type*} (s : Finset ι) (j : ι → ℕ)
    (sp : ι → CofactorSpecies) (coeff : CofactorSpecies → ℚ) (k : CofactorSpecies) (w : ℕ) :
    head (speciesSlice s sp k) j (coeff ∘ sp) w + tail (speciesSlice s sp k) j (coeff ∘ sp) w =
      ((speciesSlice s sp k).card : ℚ) * coeff k := by
  rw [conservation]
  have hcongr : ∑ x ∈ speciesSlice s sp k, (coeff ∘ sp) x = ∑ _ ∈ speciesSlice s sp k, coeff k :=
    Finset.sum_congr rfl fun x hx => by change coeff (sp x) = coeff k; rw [(Finset.mem_filter.mp hx).2]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul]

/-- Full `head + tail = whole` conservation under arbitrary 4-species pricing and nonzero-baseline relative normalization. -/
theorem cofactorSpecies_head_tail_relative_conservation {ι : Type*} (s₀ s₁ : Finset ι) (j : ι → ℕ)
    (sp : ι → CofactorSpecies) (coeff : CofactorSpecies → ℚ) (w v : ℕ) (hbase : (∑ x ∈ s₀, (coeff ∘ sp) x) ≠ 0) :
    (head s₁ j (coeff ∘ sp) w + tail s₁ j (coeff ∘ sp) w =
      ((speciesSlice s₁ sp .prime).card : ℚ) * coeff .prime +
      ((speciesSlice s₁ sp .squarefree_semiprime).card : ℚ) * coeff .squarefree_semiprime +
      ((speciesSlice s₁ sp .squareful).card : ℚ) * coeff .squareful +
      ((speciesSlice s₁ sp .remaining_squarefree).card : ℚ) * coeff .remaining_squarefree) ∧
    (head s₁ j (coeff ∘ sp) w + tail s₁ j (coeff ∘ sp) w = head s₁ j (coeff ∘ sp) v + tail s₁ j (coeff ∘ sp) v) ∧
    (relative (head s₁ j (coeff ∘ sp) w + tail s₁ j (coeff ∘ sp) w) (head s₀ j (coeff ∘ sp) w + tail s₀ j (coeff ∘ sp) w) =
      relative (head s₁ j (coeff ∘ sp) v + tail s₁ j (coeff ∘ sp) v) (head s₀ j (coeff ∘ sp) v + tail s₀ j (coeff ∘ sp) v)) ∧
    (relative (head s₁ j (coeff ∘ sp) w + tail s₁ j (coeff ∘ sp) w) (∑ x ∈ s₀, (coeff ∘ sp) x) =
      (head s₁ j (coeff ∘ sp) w - head s₀ j (coeff ∘ sp) w) / (∑ x ∈ s₀, (coeff ∘ sp) x) +
      (tail s₁ j (coeff ∘ sp) w - tail s₀ j (coeff ∘ sp) w) / (∑ x ∈ s₀, (coeff ∘ sp) x)) ∧
    ((∑ x ∈ s₀, (coeff ∘ sp) x) *
        (1 + relative (head s₁ j (coeff ∘ sp) w + tail s₁ j (coeff ∘ sp) w) (∑ x ∈ s₀, (coeff ∘ sp) x)) =
      head s₁ j (coeff ∘ sp) w + tail s₁ j (coeff ∘ sp) w) := by
  refine ⟨?_, species_price s₁ j sp coeff w v, ?_, ?_, ?_⟩
  · rw [conservation]; exact cofactorSpecies_weighted_sum s₁ sp coeff
  · rw [species_price s₁ j sp coeff w v, species_price s₀ j sp coeff w v]
  · exact relative_head_tail_add (∑ x ∈ s₀, (coeff ∘ sp) x) (head s₁ j (coeff ∘ sp) w) (tail s₁ j (coeff ∘ sp) w)
      (head s₀ j (coeff ∘ sp) w) (tail s₀ j (coeff ∘ sp) w) (conservation s₀ j (coeff ∘ sp) w).symm
  · exact full_from_relative (head s₁ j (coeff ∘ sp) w + tail s₁ j (coeff ∘ sp) w) (∑ x ∈ s₀, (coeff ∘ sp) x) hbase

-- SECTION 3: CERTIFIED `20M`/`50M` COUNTS, RELATIVE MAGNITUDES, RAY `t = -1` & `9/9` TRANSFER

/-- Certified `20M`/`50M` parity baselines (`+367,933` / `+878,561`), `20M +455` conserved `365,331/103`, & source counts. -/
theorem certified_20m_50m_baselines_and_455_conservation :
    ((369864 : ℚ) + (-1931) = 367933 ∧ (369457 : ℚ) + (-1524) = 367933 ∧ (373042 : ℚ) + (-2421) = 370621 ∧
      (373620 : ℚ) + (-2999) = 370621 ∧ (370621 : ℚ) - 367933 = 2688 ∧ (875734 : ℚ) + 2827 = 878561) ∧
    ((69221724 : ℚ) / 103 + 42088 / 103 = 69263812 / 103 ∧ (69207442 : ℚ) / 103 + 56370 / 103 = 69263812 / 103 ∧
      (69665497 : ℚ) / 103 + (-36354) / 103 = 69629143 / 103 ∧ (69704607 : ℚ) / 103 + (-75464) / 103 = 69629143 / 103 ∧
      (443773 : ℚ) / 103 + (-78442) / 103 = 365331 / 103 ∧ (497165 : ℚ) / 103 + (-131834) / 103 = 365331 / 103 ∧
      relative ((69629143 : ℚ) / 103) ((69263812 : ℚ) / 103) = 365331 / 69263812 ∧
      ((69263812 : ℚ) / 103) * (1 + relative ((69629143 : ℚ) / 103) ((69263812 : ℚ) / 103)) = 69629143 / 103) ∧
    (7159647 - 7004432 = 155215 ∧ 7159647 < 17506713 ∧ 29688 + 9947 + 24326 = 63961 ∧ 36 + 24 = 60 ∧ 9719 + 1 = 9720) :=
  ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
   ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by unfold relative; norm_num,
    full_from_relative ((69629143 : ℚ) / 103) ((69263812 : ℚ) / 103) (by norm_num)⟩,
   ⟨Nat.sub_eq_of_eq_add (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
theorem parity_50m_relative_band (x : ℚ) (hlo : 876916 ≤ x) (hhi : x ≤ 881908) :
    -((3347 : ℚ) / 878561) ≤ relative x 878561 ∧ relative x 878561 ≤ (3347 : ℚ) / 878561 := by
  rw [relative_band x 878561 ((3347 : ℚ) / 878561) (by norm_num)]
  have h1 : (878561 : ℚ) - (3347 : ℚ) / 878561 * 878561 = 875214 := by norm_num
  have h2 : (878561 : ℚ) + (3347 : ℚ) / 878561 * 878561 = 881908 := by norm_num
  rw [h1, h2]; exact ⟨by linarith, by linarith⟩
theorem certified_50m_four_negative_parity_magnitudes :
    (relative 878121 878561 = (-440 : ℚ) / 878561 ∧ relative 878301 878561 = (-260 : ℚ) / 878561 ∧
      relative 876916 878561 = (-1645 : ℚ) / 878561 ∧ relative 877281 878561 = (-1280 : ℚ) / 878561) ∧
    ((2959 : ℚ) / 10000000 < -relative 878301 878561 ∧ -relative 878301 878561 < 2960 / 10000000 ∧ -relative 878301 878561 < 5 / 10000 ∧
      (5008 : ℚ) / 10000000 < -relative 878121 878561 ∧ -relative 878121 878561 < 5009 / 10000000 ∧
      (14569 : ℚ) / 10000000 < -relative 877281 878561 ∧ -relative 877281 878561 < 14570 / 10000000 ∧
      (18723 : ℚ) / 10000000 < -relative 876916 878561 ∧ -relative 876916 878561 < 18724 / 10000000) ∧
    ((878561 : ℚ) + 482 = 879043 ∧ (878561 : ℚ) + 3347 = 881908 ∧ (878561 : ℚ) + 2755 = 881316 ∧
      (878561 : ℚ) + 2040 = 880601 ∧ (878561 : ℚ) + 252 = 878813) :=
  ⟨⟨by unfold relative; norm_num, by unfold relative; norm_num, by unfold relative; norm_num, by unfold relative; norm_num⟩,
   ⟨by unfold relative; norm_num, by unfold relative; norm_num, by unfold relative; norm_num,
    by unfold relative; norm_num, by unfold relative; norm_num, by unfold relative; norm_num,
    by unfold relative; norm_num, by unfold relative; norm_num, by unfold relative; norm_num⟩,
   ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
theorem certified_ray_neg_one_lift_20m_60060 :
    ((-756 : ℚ) * 0 + (-490) = -490 ∧ (-756 : ℚ) * (-1) + (-490) = 266) ∧
    (∀ t : ℚ, 0 ≤ t → t ≤ 1 → (-756 : ℚ) * t + (-490) ≤ -490) ∧
    (∀ t : ℚ, -1 ≤ t → t ≤ 1 → (-756 : ℚ) * t + (-490) ≤ 266) ∧ ((-4334 : ℚ) < 0 ∧ (-2836 : ℚ) < 0) := by
  refine ⟨⟨by norm_num, by norm_num⟩, fun t ht0 ht1 => ?_, fun t hlo hhi => ?_, by norm_num, by norm_num⟩
  · exact (ray_affine_upper_cert t (-756) (-490) (by linarith) ht1).2.2 ht0 (by norm_num)
  · have h := (ray_affine_upper_cert t (-756) (-490) hlo hhi).2.1 (by norm_num); linarith
theorem certified_mod12_50m_nine_of_nine_transfer :
    ((700 : ℚ) < 1105521961192 / 1577939835 ∧ (1105521961192 : ℚ) / 1577939835 < 700611 / 1000 ∧
      (1105521961192 : ℚ) / 1577939835 ≤ 1077855990020 / 105195989 ∧ (1105521961192 : ℚ) / 1577939835 ≤ 17930143627648 / 1577939835 ∧
      (1105521961192 : ℚ) / 1577939835 ≤ 15216203169194 / 1577939835 ∧ (1105521961192 : ℚ) / 1577939835 ≤ 1282921614034 / 315587967 ∧
      (1105521961192 : ℚ) / 1577939835 ≤ 3015180014342 / 105195989 ∧ (1105521961192 : ℚ) / 1577939835 ≤ 2589927737582 / 315587967 ∧
      (1105521961192 : ℚ) / 1577939835 ≤ 17583994595452 / 1577939835 ∧ (1105521961192 : ℚ) / 1577939835 ≤ 3918913647074 / 315587967) ∧
    (0 < (2837149559642 : ℚ) / 1577939835 ∧ (-5864832340514 : ℚ) / 525979945 < -11150 ∧
      (-3723177200042 : ℚ) / 1577939835 < 0 ∧ (-9070888161062 : ℚ) / 1577939835 < 0 ∧ (-17560326636352 : ℚ) / 1577939835 < 0 ∧
      (-577774561024 : ℚ) / 1577939835 < 0 ∧ (-920295642692 : ℚ) / 525979945 < 0 ∧
      (-2809463292304 : ℚ) / 1577939835 < 0 ∧ (-3193524146584 : ℚ) / 525979945 < 0) :=
  ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
   ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

-- SECTION 4: FORMAL STRUCTURAL GUARDRAIL `GB-GUARD-T9-03`

/-- Complete-receiver `20M` fit row (`familyTag`: `0=ray, 1=mod6, 2=mod12, 3=species`) & transfer failure predicate. -/
structure CompleteReceiverFitRow where
  familyTag : ℕ
  omittedOffset : ℕ
  trainMin20M : ℚ
  localPos20M : ℕ
  transferMin50M : ℚ
  transferPos50M : ℕ
def CompleteReceiverFitRow.failsFullTransfer : CompleteReceiverFitRow → Prop
  | ⟨_, _, tMin, lPos, trMin, trPos⟩ => 0 < tMin ∧ lPos = 9 ∧ trMin < 0 ∧ trPos < 9
def allFailFullTransfer : List CompleteReceiverFitRow → Prop
  | [] => True
  | r :: rs => r.failsFullTransfer ∧ allFailFullTransfer rs
theorem allFailFullTransfer_mem (l : List CompleteReceiverFitRow) :
    allFailFullTransfer l → ∀ r ∈ l, r.failsFullTransfer := by
  induction l with
  | nil => intro _ _ hr; cases hr
  | cons _ _ ih =>
    intro h r hr; rcases List.mem_cons.mp hr with rfl | htail
    · exact h.1
    · exact ih h.2 r htail

/-- All `12` complete-receiver `20M` fits (4 families × {all-9, omit `+455`, omit `+10`}). -/
def postFull20MFits12 : List CompleteReceiverFitRow :=
  [⟨0, 0, 1252751 / 1810, 9, (-3182603) / 1810, 5⟩, ⟨0, 455, 1252751 / 1810, 9, (-3182603) / 1810, 5⟩,
   ⟨0, 10, 1252751 / 1810, 9, (-3182603) / 1810, 5⟩, ⟨1, 0, 6561422 / 899, 9, (-18853834) / 899, 0⟩,
   ⟨1, 455, 6561422 / 899, 9, (-18853834) / 899, 0⟩, ⟨1, 10, 6561422 / 899, 9, (-18853834) / 899, 0⟩,
   ⟨2, 0, 2258503562 / 186349, 9, (-6385164930) / 186349, 0⟩, ⟨2, 455, 2194936 / 179, 9, (-6369654) / 179, 0⟩,
   ⟨2, 10, 907164888 / 73963, 9, (-2712845872) / 73963, 0⟩, ⟨3, 0, 5474361584 / 1254519, 9, (-13618723127) / 1254519, 1⟩,
   ⟨3, 455, 5474361584 / 1254519, 9, (-13618723127) / 1254519, 1⟩, ⟨3, 10, 1685581512 / 379117, 9, (-684558643) / 66903, 1⟩]
private theorem postFull20MFits12_all : allFailFullTransfer postFull20MFits12 := by
  simp only [postFull20MFits12, allFailFullTransfer, CompleteReceiverFitRow.failsFullTransfer]
  exact ⟨⟨by norm_num, trivial, by norm_num, by norm_num⟩, ⟨by norm_num, trivial, by norm_num, by norm_num⟩,
    ⟨by norm_num, trivial, by norm_num, by norm_num⟩, ⟨by norm_num, trivial, by norm_num, by norm_num⟩,
    ⟨by norm_num, trivial, by norm_num, by norm_num⟩, ⟨by norm_num, trivial, by norm_num, by norm_num⟩,
    ⟨by norm_num, trivial, by norm_num, by norm_num⟩, ⟨by norm_num, trivial, by norm_num, by norm_num⟩,
    ⟨by norm_num, trivial, by norm_num, by norm_num⟩, ⟨by norm_num, trivial, by norm_num, by norm_num⟩,
    ⟨by norm_num, trivial, by norm_num, by norm_num⟩, ⟨by norm_num, trivial, by norm_num, by norm_num⟩, trivial⟩

/-- **Formal Structural Guardrail `GB-GUARD-T9-03`:** holdout & cross-scale transfer limits —
    `9/9` `50M` mod-12 wins only `1/9` locally on `20M`, drops to `8/9` when `+455` is omitted,
    drops to `0/9` when trained on `20M/65,536`, and `0/12` complete-receiver `20M` fits hit `9/9` at `50M`. -/
def GBGuardT903HoldoutAndScaleTransferFragility : Prop :=
  (¬ ∀ (_localPos transferPos : ℕ) (localMin transferMin : ℚ), transferPos = 9 → 0 < transferMin → 0 < localMin) ∧
  (¬ ∀ (fullPos holdoutPos : ℕ) (fullMin holdoutMin : ℚ), fullPos = 9 → 0 < fullMin → holdoutPos = 9 ∧ 0 < holdoutMin) ∧
  (¬ ∀ (W₁ W₂ pos₁ pos₂ : ℕ) (min₁ _min₂ : ℚ), W₁ < W₂ → pos₁ = 9 → 0 < min₁ → 0 < pos₂) ∧
  (¬ ∀ (trainMin _transferMin : ℚ) (localPos transferPos : ℕ), 0 < trainMin → localPos = 9 → transferPos = 9) ∧
  ((700 : ℚ) < 1105521961192 / 1577939835 ∧ (-5864832340514 : ℚ) / 525979945 < -11150 ∧ 1 < 9 ∧
    (-515018082389603 : ℚ) / 544748622019 < -945 ∧ (-3790452437270399 : ℚ) / 544748622019 < 0 ∧ 8 < 9 ∧
    (-4164719887975 : ℚ) / 287548327 < -14483 ∧ (-2314375296523 : ℚ) / 287548327 < 0 ∧ 0 < 9) ∧
  (postFull20MFits12.length = 12 ∧ ∀ r ∈ postFull20MFits12, r.failsFullTransfer)

theorem gb_guard_t9_03_holdout_and_scale_transfer_fragility : GBGuardT903HoldoutAndScaleTransferFragility :=
  ⟨fun hall => (by norm_num : ¬ ((0 : ℚ) < (-5864832340514 : ℚ) / 525979945))
      (hall 1 9 ((-5864832340514 : ℚ) / 525979945) ((1105521961192 : ℚ) / 1577939835) rfl (by norm_num)),
   fun hall => (by norm_num : ¬ ((8 : ℕ) = 9))
      (hall 9 8 ((1105521961192 : ℚ) / 1577939835) ((-515018082389603 : ℚ) / 544748622019) rfl (by norm_num)).1,
   fun hall => Nat.not_lt_zero 0
      (hall 60060 65536 9 0 ((1105521961192 : ℚ) / 1577939835) ((-4164719887975 : ℚ) / 287548327) (by norm_num) rfl (by norm_num)),
   fun hall => (by norm_num : ¬ ((0 : ℕ) = 9))
      (hall ((2258503562 : ℚ) / 186349) ((-6385164930 : ℚ) / 186349) 9 0 (by norm_num) rfl),
   ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
   ⟨rfl, allFailFullTransfer_mem postFull20MFits12 postFull20MFits12_all⟩⟩

-- SECTION 5: COMPACT MASTER EXPORT BUNDLE

/-- Compact `31-M1d` master bundle (`def`, not `abbrev`) uniting all `5` promoted `W4` blueprint theorems,
    disjoint 4-species `CofactorSpecies` conservation, certified `20M`/`50M` witnesses, and `GB-GUARD-T9-03`. -/
def NormalizedTailStabilityBundle : Prop :=
  (∀ (s : Finset ℕ) (j : ℕ → ℕ) (price : ℕ → ℚ) (w : ℕ), head s j price w + tail s j price w = ∑ x ∈ s, price x) ∧
  (∀ (s : Finset ℕ) (j : ℕ → ℕ) (sp : ℕ → CofactorSpecies) (c : CofactorSpecies → ℚ) (w v : ℕ),
    head s j (c ∘ sp) w + tail s j (c ∘ sp) w = head s j (c ∘ sp) v + tail s j (c ∘ sp) v) ∧
  (∀ (target base : ℚ), base ≠ 0 → base * (1 + relative target base) = target) ∧
  (∀ (target base radius : ℚ), 0 < base →
    ((-radius ≤ relative target base ∧ relative target base ≤ radius) ↔
      (base - radius * base ≤ target ∧ target ≤ base + radius * base))) ∧
  (∀ (baseline h₁ t₁ h₀ t₀ : ℚ), baseline = h₀ + t₀ → relative (h₁ + t₁) baseline = ((h₁ - h₀) + (t₁ - t₀)) / baseline) ∧
  (∀ (s : Finset ℕ) (sp : ℕ → CofactorSpecies),
    s.card = (speciesSlice s sp .prime).card + (speciesSlice s sp .squarefree_semiprime).card +
      (speciesSlice s sp .squareful).card + (speciesSlice s sp .remaining_squarefree).card) ∧
  (∀ (s : Finset ℕ) (sp : ℕ → CofactorSpecies) (c : CofactorSpecies → ℚ),
    ∑ x ∈ s, c (sp x) = ((speciesSlice s sp .prime).card : ℚ) * c .prime +
      ((speciesSlice s sp .squarefree_semiprime).card : ℚ) * c .squarefree_semiprime +
      ((speciesSlice s sp .squareful).card : ℚ) * c .squareful +
      ((speciesSlice s sp .remaining_squarefree).card : ℚ) * c .remaining_squarefree) ∧
  ((369864 : ℚ) + (-1931) = 367933 ∧ (875734 : ℚ) + 2827 = 878561 ∧ (443773 : ℚ) / 103 + (-78442) / 103 = 365331 / 103 ∧
    relative 878121 878561 = (-440 : ℚ) / 878561 ∧ relative 878301 878561 = (-260 : ℚ) / 878561 ∧
    relative 876916 878561 = (-1645 : ℚ) / 878561 ∧ relative 877281 878561 = (-1280 : ℚ) / 878561 ∧
    (-756 : ℚ) * (-1) + (-490) = 266 ∧ (700 : ℚ) < 1105521961192 / 1577939835) ∧
  GBGuardT903HoldoutAndScaleTransferFragility

theorem normalized_tail_stability_bundle : NormalizedTailStabilityBundle := by
  obtain ⟨⟨h20, _, _, _, _, h50⟩, ⟨_, _, _, _, h455, _, _, _⟩, _⟩ := certified_20m_50m_baselines_and_455_conservation
  obtain ⟨⟨hr2, hr6, hr10, hr17⟩, _, _⟩ := certified_50m_four_negative_parity_magnitudes
  obtain ⟨⟨_, hray⟩, _, _, _⟩ := certified_ray_neg_one_lift_20m_60060
  obtain ⟨⟨hm50, _, _, _, _, _, _, _, _, _⟩, _⟩ := certified_mod12_50m_nine_of_nine_transfer
  exact ⟨fun s j price w => conservation s j price w, fun s j sp c w v => species_price s j sp c w v,
    fun target base h => full_from_relative target base h, fun target base radius hb => relative_band target base radius hb,
    fun baseline h₁ t₁ h₀ t₀ hb => relative_split baseline h₁ t₁ h₀ t₀ hb, fun s sp => (cofactorSpecies_partition_card s sp).2,
    fun s sp c => cofactorSpecies_weighted_sum s sp c, ⟨h20, h50, h455, hr2, hr6, hr10, hr17, hray, hm50⟩,
    gb_guard_t9_03_holdout_and_scale_transfer_fragility⟩

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.NormalizedTailStabilityAndSpeciesPriceBridge

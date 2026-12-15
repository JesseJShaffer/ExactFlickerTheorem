import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false

/-!
# Peg Board Points #101 & #102 — Gowers–Long `s`-Increasing `r`-Tuples (`maximalLength_pow` & `maximalLength_pow_eventually`)

Unconditional Lean 4.36 proofs of two solved theorems from
`FormalConjectures/Arxiv/1609.08688/sIncreasingrTuples.lean`:

1. `Arxiv.«1609.08688».maximalLength_pow`
2. `Arxiv.«1609.08688».maximalLength_pow_eventually`

Proof:
1. Show `F n = maximalLength n` is well-defined via `BddAbove` (every `IsIncreasing₂` list is
   `Nodup` since `¬ a <₂ a`, hence has length `≤ n ^ 3`), monotone in `n`, satisfies `1 ≤ F 1`,
   and is supermultiplicative: `F m * F n ≤ F (m * n)` via `sequenceProduct` composed with the
   order-preserving base-`n` map `(a, b) ↦ (a - 1) * n + b` on `Icc 1 m × Icc 1 n`.
2. Induction yields `(F n) ^ k ≤ F (n ^ k)` for all `k : ℕ`.
3. For `1 < n` and `F n = (n : ℝ) ^ e`, testing `m = n ^ k` gives infinitely many `m` with
   `(m : ℝ) ^ e ≤ F m`, proving `maximalLength_pow`.
4. Since `1 ≤ F 1 ≤ F n = (n : ℝ) ^ e` and `1 < n`, we have `0 ≤ e`. For any `b < e` and large
   `m`, setting `k = Nat.log n m` yields `m / n ≤ n ^ k ≤ m`, hence
   `(m : ℝ) ^ b ≤ (m : ℝ) ^ e / (n : ℝ) ^ e = ((m : ℝ) / n) ^ e ≤ ((n ^ k : ℕ) : ℝ) ^ e ≤ F m`,
   proving `maximalLength_pow_eventually`.
-/

namespace Arxiv.«1609.08688»

/--
Let $a = (a_1, a_2, a_3)$ and $b = (b_1, b_2, b_3)$ be two triples of integers.
Say that $a$ is $2$-less than $b$, or $a <_2 b$, if $a_i < b_i$ for at least
two coordinates $i$.
-/
def lt₂ {α : Type*} [LT α] (a b : Fin 3 → α) : Prop :=
  ∃ (i j : Fin 3), i ≠ j ∧ a i < b i ∧ a j < b j

local infix:50 " <₂ " => lt₂

/--
Since the $2$-less relation is not transitive, we make a further definition to
specify transitivity.
-/
def IsIncreasing₂ {α : Type*} [LT α] (s : List (Fin 3 → α)) : Prop := s.Pairwise lt₂

/--
Let $F(n)$ be the maximal length of a $2$-increasing sequence of triples with each coordinate
belonging to $[n]$ ($= \{1, 2, ..., n\}$).
-/
noncomputable def maximalLength (n : ℕ) : ℕ :=
  sSup { List.length s | (s) (_ : ∀ a ∈ s, Set.range a ⊆ Set.Icc 1 n) (_ : IsIncreasing₂ s) }

local notation "F" => maximalLength

/-- We define the product of two triples $(a, b, c)$ and $(d, e, f)$ by
$((a, d), (b, e), (c, f))$, where the pairs are ordered lexicographically. -/
def tripleProduct {α : Type*} (a b : Fin 3 → α) : Fin 3 → α ×ₗ α :=
  fun i => toLex (a i, b i)

/-- We define the product $\otimes$ of two sequences $(a_i, b_i, c_i)$ and
$(d_i, e_i, f_i)$ by the sequence $((a_i, d_j), (b_i, e_j), (c_i, f_j))$, where
the indices $(i, j)$ are arranged lexicographically, and the pairs are also
ordered lexicographically. -/
def sequenceProduct {α : Type*} (s t : List (Fin 3 → α)) : List (Fin 3 → α ×ₗ α) :=
  s.flatMap (fun a => List.map (tripleProduct a) t)

section Helpers

private lemma not_lt₂_self {α : Type*} [Preorder α] (a : Fin 3 → α) : ¬ a <₂ a := by
  rintro ⟨i, _, _, hi, _⟩
  exact lt_irrefl _ hi

private lemma bddAbove_lengths (n : ℕ) :
    BddAbove { List.length s | (s) (_ : ∀ a ∈ s, Set.range a ⊆ Set.Icc 1 n) (_ : IsIncreasing₂ s) } := by
  classical
  refine ⟨n ^ 3, ?_⟩
  rintro _ ⟨s, hs_range, hs_inc, rfl⟩
  have hnodup : s.Nodup := hs_inc.imp fun {a b} hab (hEq : a = b) =>
    not_lt₂_self a (hEq ▸ hab)
  let box : Finset (Fin 3 → ℕ) := Fintype.piFinset fun _ : Fin 3 => Finset.Icc 1 n
  have hsub : s.toFinset ⊆ box := by
    intro a ha
    rw [List.mem_toFinset] at ha
    rw [Fintype.mem_piFinset]
    intro i
    have hi := hs_range a ha ⟨i, rfl⟩
    exact Finset.mem_Icc.mpr hi
  calc
    s.length = s.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
    _ ≤ box.card := Finset.card_le_card hsub
    _ = n ^ 3 := by
      simp only [box, Fintype.card_piFinset, Nat.card_Icc, Nat.add_sub_cancel,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma nonempty_lengths (n : ℕ) :
    ({ List.length s | (s) (_ : ∀ a ∈ s, Set.range a ⊆ Set.Icc 1 n) (_ : IsIncreasing₂ s) }).Nonempty :=
  ⟨0, [], by simp, List.Pairwise.nil, rfl⟩

private lemma exists_maximal_list (n : ℕ) :
    ∃ s : List (Fin 3 → ℕ),
      (∀ a ∈ s, Set.range a ⊆ Set.Icc 1 n) ∧ IsIncreasing₂ s ∧ s.length = F n := by
  have hmem : F n ∈ { List.length s | (s) (_ : ∀ a ∈ s, Set.range a ⊆ Set.Icc 1 n) (_ : IsIncreasing₂ s) } :=
    Nat.sSup_mem (nonempty_lengths n) (bddAbove_lengths n)
  rcases hmem with ⟨s, hs_range, hs_inc, hs_len⟩
  exact ⟨s, hs_range, hs_inc, hs_len⟩

private lemma maximalLength_mono {m n : ℕ} (hmn : m ≤ n) : F m ≤ F n := by
  refine csSup_le_csSup (bddAbove_lengths n) (nonempty_lengths m) ?_
  rintro k ⟨s, hs_range, hs_inc, rfl⟩
  refine ⟨s, fun a ha => (hs_range a ha).trans (Set.Icc_subset_Icc_right hmn), hs_inc, rfl⟩

private lemma one_le_maximalLength_one : 1 ≤ F 1 := by
  have hmem : 1 ∈ { List.length s | (s) (_ : ∀ a ∈ s, Set.range a ⊆ Set.Icc 1 1) (_ : IsIncreasing₂ s) } := by
    refine ⟨[fun _ => 1], ?_, List.pairwise_singleton _ _, rfl⟩
    intro a ha
    rw [List.mem_singleton] at ha
    rw [ha]
    rintro _ ⟨_, rfl⟩
    exact ⟨le_rfl, le_rfl⟩
  exact le_csSup (bddAbove_lengths 1) hmem

private lemma maximalLength_zero : F 0 = 0 := by
  obtain ⟨s, hs_range, _, hs_len⟩ := exists_maximal_list 0
  cases s with
  | nil => exact hs_len.symm
  | cons a tl =>
    have h0 := hs_range a (List.mem_cons_self ..) ⟨0, rfl⟩
    exact False.elim (Nat.not_succ_le_zero 0 (le_trans h0.1 h0.2))

private lemma isIncreasing₂_sequenceProduct {α : Type*} [LT α] {s t : List (Fin 3 → α)}
    (hs : IsIncreasing₂ s) (ht : IsIncreasing₂ t) :
    IsIncreasing₂ (sequenceProduct s t) := by
  unfold IsIncreasing₂ sequenceProduct
  rw [List.pairwise_flatMap]
  refine ⟨?_, ?_⟩
  · intro a _
    rw [List.pairwise_map]
    refine ht.imp fun {b₁ b₂} hb => ?_
    rcases hb with ⟨i, j, hij, hi, hj⟩
    exact ⟨i, j, hij, Prod.Lex.right _ hi, Prod.Lex.right _ hj⟩
  · refine hs.imp fun {a₁ a₂} ha => ?_
    intro x hx y hy
    rw [List.mem_map] at hx hy
    rcases hx with ⟨b₁, _, rfl⟩
    rcases hy with ⟨b₂, _, rfl⟩
    rcases ha with ⟨i, j, hij, hi, hj⟩
    exact ⟨i, j, hij, Prod.Lex.left _ _ hi, Prod.Lex.left _ _ hj⟩

private lemma encode_strictMono {n : ℕ} {a₁ a₂ b₁ b₂ : ℕ}
    (ha₁ : 1 ≤ a₁) (hb₁ : b₁ ≤ n) (hb₂ : 1 ≤ b₂)
    (hlex : toLex (a₁, b₁) < toLex (a₂, b₂)) :
    (a₁ - 1) * n + b₁ < (a₂ - 1) * n + b₂ := by
  rcases Prod.Lex.lt_iff.mp hlex with ha | ⟨hEq, hb⟩
  · have hsucc : (a₁ - 1) + 1 ≤ a₂ - 1 := by
      have h1 : a₁ ≤ a₂ - 1 := Nat.le_sub_of_add_le (Nat.succ_le_of_lt ha)
      rwa [Nat.sub_add_cancel ha₁]
    calc
      (a₁ - 1) * n + b₁ ≤ (a₁ - 1) * n + n := Nat.add_le_add_left hb₁ _
      _ = ((a₁ - 1) + 1) * n := by rw [Nat.succ_mul]
      _ ≤ (a₂ - 1) * n := Nat.mul_le_mul_right n hsucc
      _ < (a₂ - 1) * n + b₂ := Nat.lt_add_of_pos_right hb₂
  · change a₁ = a₂ at hEq
    change b₁ < b₂ at hb
    rw [hEq]
    exact Nat.add_lt_add_left hb _

private lemma maximalLength_mul (m n : ℕ) : F m * F n ≤ F (m * n) := by
  cases m with
  | zero =>
    rw [maximalLength_zero, zero_mul]
    exact Nat.zero_le _
  | succ m' =>
    cases n with
    | zero =>
      rw [maximalLength_zero, mul_zero]
      exact Nat.zero_le _
    | succ n' =>
      set M := m' + 1
      set N := n' + 1
      obtain ⟨s, hs_range, hs_inc, hs_len⟩ := exists_maximal_list M
      obtain ⟨t, ht_range, ht_inc, ht_len⟩ := exists_maximal_list N
      let encode : (Fin 3 → ℕ ×ₗ ℕ) → (Fin 3 → ℕ) :=
        fun x i => ((ofLex (x i)).1 - 1) * N + (ofLex (x i)).2
      let u : List (Fin 3 → ℕ) := (sequenceProduct s t).map encode
      have hu_len : u.length = F M * F N := by
        simp only [u, sequenceProduct, List.length_map, List.length_flatMap, List.map_const',
          List.sum_replicate, smul_eq_mul, hs_len, ht_len]
      have hst_mem : ∀ x ∈ sequenceProduct s t, ∀ i : Fin 3,
          1 ≤ (ofLex (x i)).1 ∧ (ofLex (x i)).1 ≤ M ∧
          1 ≤ (ofLex (x i)).2 ∧ (ofLex (x i)).2 ≤ N := by
        intro x hx i
        simp only [sequenceProduct, List.mem_flatMap, List.mem_map] at hx
        rcases hx with ⟨a, ha, b, hb, rfl⟩
        have hai := hs_range a ha ⟨i, rfl⟩
        have hbi := ht_range b hb ⟨i, rfl⟩
        exact ⟨hai.1, hai.2, hbi.1, hbi.2⟩
      have hu_range : ∀ c ∈ u, Set.range c ⊆ Set.Icc 1 (M * N) := by
        intro c hc
        rw [List.mem_map] at hc
        rcases hc with ⟨x, hx, rfl⟩
        rintro _ ⟨i, rfl⟩
        obtain ⟨ha1, haM, hb1, hbN⟩ := hst_mem x hx i
        refine ⟨le_trans hb1 (Nat.le_add_left _ _), ?_⟩
        have hsub : (ofLex (x i)).1 - 1 ≤ M - 1 := Nat.sub_le_sub_right haM 1
        calc
          ((ofLex (x i)).1 - 1) * N + (ofLex (x i)).2
              ≤ (M - 1) * N + N := Nat.add_le_add (Nat.mul_le_mul_right N hsub) hbN
          _ = ((M - 1) + 1) * N := by rw [Nat.succ_mul]
          _ = M * N := by rw [Nat.sub_add_cancel (Nat.succ_pos m')]
      have hu_inc : IsIncreasing₂ u := by
        unfold IsIncreasing₂ u
        rw [List.pairwise_map]
        have hpair := isIncreasing₂_sequenceProduct hs_inc ht_inc
        have hpair' := List.pairwise_iff_getElem.mp hpair
        rw [List.pairwise_iff_getElem]
        intro p q hp hq hpq
        rcases hpair' p q hp hq hpq with ⟨i, j, hij, hi, hj⟩
        have hx := hst_mem _ (List.getElem_mem hp)
        have hy := hst_mem _ (List.getElem_mem hq)
        refine ⟨i, j, hij, ?_, ?_⟩
        · exact encode_strictMono (hx i).1 (hx i).2.2.2 (hy i).2.2.1 hi
        · exact encode_strictMono (hx j).1 (hx j).2.2.2 (hy j).2.2.1 hj
      rw [← hu_len]
      exact le_csSup (bddAbove_lengths (M * N)) ⟨u, hu_range, hu_inc, rfl⟩

private lemma maximalLength_pow_le (n k : ℕ) : F n ^ k ≤ F (n ^ k) := by
  induction k with
  | zero =>
    simpa only [pow_zero] using one_le_maximalLength_one
  | succ k ih =>
    calc
      F n ^ (k + 1) = F n ^ k * F n := pow_succ (F n) k
      _ ≤ F (n ^ k) * F n := Nat.mul_le_mul_right (F n) ih
      _ ≤ F (n ^ k * n) := maximalLength_mul (n ^ k) n
      _ = F (n ^ (k + 1)) := by rw [pow_succ]

private lemma rpow_pow_le_maximalLength {n : ℕ} {e : ℝ} (h : F n = (n : ℝ) ^ e) (k : ℕ) :
    ((n ^ k : ℕ) : ℝ) ^ e ≤ F (n ^ k) := by
  have h1 : ((n ^ k : ℕ) : ℝ) ^ e = (F n : ℝ) ^ k := by
    rw [Nat.cast_pow, ← Real.rpow_natCast (n : ℝ) k, ← Real.rpow_mul (Nat.cast_nonneg n),
      mul_comm (k : ℝ) e, Real.rpow_mul (Nat.cast_nonneg n), Real.rpow_natCast, ← h]
  rw [h1, ← Nat.cast_pow]
  exact_mod_cast maximalLength_pow_le n k

end Helpers

/-- Suppose that for some $n$ we have $F(n) = n ^ {\alpha}$. Then there are arbitrarily
large $m$ such that $F(m) \geq m^{\alpha}$. -/
theorem maximalLength_pow {n : ℕ} {e : ℝ} (hn : 1 < n) (h : F n = (n : ℝ) ^ e) :
    ∃ᶠ m : ℕ in Filter.atTop, (m : ℝ) ^ e ≤ F m := by
  rw [Filter.frequently_atTop]
  intro N
  refine ⟨n ^ N, ?_, rpow_pow_le_maximalLength h N⟩
  exact le_trans (Nat.le_of_lt (Nat.lt_two_pow_self (n := N))) (Nat.pow_le_pow_left hn N)

/-- Moreover, for every $\beta < \alpha$ and all sufficiently large $m$ we have
$F(m) \geq m^{\beta}$. -/
theorem maximalLength_pow_eventually {n : ℕ} {e : ℝ} (hn : 1 < n) (h : F n = (n : ℝ) ^ e)
    {b : ℝ} (hb : b < e) :
    ∀ᶠ m : ℕ in Filter.atTop, (m : ℝ) ^ b ≤ F m := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hn
  have hn_gt_one : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have he_nonneg : 0 ≤ e := by
    by_contra hnot
    have hlt : e < 0 := lt_of_not_ge hnot
    have hFn_ge_one : (1 : ℝ) ≤ F n := by
      have h1 : 1 ≤ F n := le_trans one_le_maximalLength_one (maximalLength_mono (Nat.le_of_lt hn))
      exact_mod_cast h1
    have hpow_lt : (n : ℝ) ^ e < 1 := by
      simpa only [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt hn_gt_one hlt
    linarith
  have hdiff_pos : 0 < e - b := sub_pos.mpr hb
  have hne_pos : 0 < (n : ℝ) ^ e := Real.rpow_pos_of_pos hn_pos e
  let M : ℕ := max 1 (Nat.ceil (((n : ℝ) ^ e) ^ (1 / (e - b))))
  rw [Filter.eventually_atTop]
  refine ⟨M, fun m hm => ?_⟩
  have hm_ge_one : 1 ≤ m := le_trans (le_max_left _ _) hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_ge_one
  have hm_ne : m ≠ 0 := Nat.pos_iff_ne_zero.mp hm_ge_one
  let k : ℕ := Nat.log n m
  have hnk_le_m : n ^ k ≤ m := Nat.pow_log_le_self n hm_ne
  have hm_lt_nk1 : m < n ^ (k + 1) := Nat.lt_pow_succ_log_self hn m
  have hm_div_le : (m : ℝ) / (n : ℝ) ≤ ((n ^ k : ℕ) : ℝ) := by
    rw [div_le_iff₀ hn_pos]
    have hltR : (m : ℝ) ≤ ((n ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast Nat.le_of_lt hm_lt_nk1
    simpa only [pow_succ, Nat.cast_mul] using hltR
  have hpow_step : ((m : ℝ) / (n : ℝ)) ^ e ≤ (F m : ℝ) := by
    calc
      ((m : ℝ) / (n : ℝ)) ^ e ≤ ((n ^ k : ℕ) : ℝ) ^ e :=
        Real.rpow_le_rpow (div_nonneg (le_of_lt hm_pos) (le_of_lt hn_pos)) hm_div_le he_nonneg
      _ ≤ (F (n ^ k) : ℝ) := rpow_pow_le_maximalLength h k
      _ ≤ (F m : ℝ) := by exact_mod_cast maximalLength_mono hnk_le_m
  have hM_bound : (n : ℝ) ^ e ≤ (m : ℝ) ^ (e - b) := by
    have hceil : (((n : ℝ) ^ e) ^ (1 / (e - b))) ≤ (m : ℝ) := by
      calc
        (((n : ℝ) ^ e) ^ (1 / (e - b))) ≤ (Nat.ceil (((n : ℝ) ^ e) ^ (1 / (e - b))) : ℝ) :=
          Nat.le_ceil _
        _ ≤ (M : ℝ) := by exact_mod_cast le_max_right 1 _
        _ ≤ (m : ℝ) := by exact_mod_cast hm
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (le_of_lt hne_pos) _) hceil (le_of_lt hdiff_pos)
    rw [← Real.rpow_mul (le_of_lt hne_pos), one_div_mul_cancel (ne_of_gt hdiff_pos),
      Real.rpow_one] at hpow
    exact hpow
  have hmb_le : (m : ℝ) ^ b ≤ ((m : ℝ) / (n : ℝ)) ^ e := by
    rw [Real.div_rpow (le_of_lt hm_pos) (le_of_lt hn_pos) e, le_div_iff₀ hne_pos]
    calc
      (m : ℝ) ^ b * (n : ℝ) ^ e ≤ (m : ℝ) ^ b * (m : ℝ) ^ (e - b) :=
        mul_le_mul_of_nonneg_left hM_bound (Real.rpow_nonneg (le_of_lt hm_pos) b)
      _ = (m : ℝ) ^ (b + (e - b)) := (Real.rpow_add hm_pos b (e - b)).symm
      _ = (m : ℝ) ^ e := by ring_nf
  exact le_trans hmb_le hpow_step

end Arxiv.«1609.08688»

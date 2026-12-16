import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases

/-!
# Peg Board #129 — Claude's Cycles: Impossibility for `m = 2` (Aubert–Schneider 1982 / Knuth 2026)

*Upstream target:* `FormalConjectures/Paper/ClaudesCycles.lean`
(`cube_hamiltonian_arc_decomposition_impossible_m2`, unclaimed `research solved`).

## Main Result

We give a completely conceptual, non-computational, pure-discrete proof of
`cube_hamiltonian_arc_decomposition_impossible_m2 : ¬ HasHamiltonianArcDecomposition 2`:
the directed 3-cube digraph on `(ZMod 2)^3` admits no decomposition of its 24 arcs into
three edge-disjoint directed Hamiltonian cycles.

## Proof Architecture

1. **Exact Parity-Constant Classification (`ham_cycle_constant_on_parity`):**
   Every directed Hamiltonian 8-cycle `σ` of `(ZMod 2)^3` bumps the exact same coordinate
   `a : Fin 3` at all four vertices of one parity class `par : ZMod 2`.
2. **Opposite-Parity Coordinate Law (`ham_cycle_other_parity_eq_iff`):**
   On the opposite parity class `par + 1`, two vertices `v, w` share the same outgoing
   bump direction under `σ` if and only if they agree in coordinate `a` (`v a = w a`).
3. **Derangement Contradiction (`cube_hamiltonian_arc_decomposition_impossible_m2`):**
   Given three edge-disjoint Hamiltonian cycles `σ 0, σ 1, σ 2`, pigeonhole on `ZMod 2`
   forces two cycles to share the same constant parity `par`; arc-partition forces the
   third cycle to be constant on `par` as well, with the three constant directions being
   a bijection of `Fin 3`. On the opposite parity `par + 1`, the three outgoing directions
   form a derangement of `Fin 3`, which forces `dir (σ c₀) v = dir (σ c₀) w ↔ dir (σ c₁) v = dir (σ c₁) w`.
   Evaluating at two vertices of parity `par + 1` that agree in coordinate `0` and differ in
   coordinate `1` yields an immediate contradiction.

## Companion Status
- `m = 1` (`not_hasHamiltonianArcDecomposition_one`) and `m = 2` (`cube_hamiltonian_arc_decomposition_impossible_m2`)
  are **proved unconditionally** here.
- Odd `m ≥ 3` (Knuth / Claude) and even `m ≥ 4` (Ho Boon Suan / Aquino-Michaels) are
  separate upstream statements outside this `m = 2` impossibility module.
-/

namespace PegBoard129_ClaudesCyclesM2Impossibility

/-! ### Exact Upstream Definitions (`FormalConjectures/Paper/ClaudesCycles.lean`) -/

/-- The vertex type: vectors in `(ZMod m)^3`. -/
abbrev Vertex (m : ℕ) := Fin 3 → ZMod m

/-- Bump coordinate `b` of vertex `v`: add 1 to the `b`-th component. -/
def bumpAt {m : ℕ} [NeZero m] (b : Fin 3) (v : Vertex m) : Vertex m :=
  Function.update v b (v b + 1)

/-- Adjacency in the cube digraph: `u` is adjacent to `v` if `v` is obtained from `u` by
bumping one coordinate. -/
def cubeAdj {m : ℕ} [NeZero m] (u v : Vertex m) : Prop :=
  ∃ b : Fin 3, bumpAt b u = v

/-- A permutation `σ` on vertices is a directed Hamiltonian cycle of a digraph with adjacency
`adj` if every arc `(v, σ v)` is an edge, `σ` is a single cycle, and `σ` moves every vertex. -/
def IsDirectedHamiltonianCycle {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) (σ : Equiv.Perm V) : Prop :=
  (∀ v, adj v (σ v)) ∧ σ.IsCycle ∧ σ.support = Finset.univ

/-- The arcs of the cube digraph on `(ZMod m)^3` can be decomposed into three directed
Hamiltonian cycles. -/
def HasHamiltonianArcDecomposition (m : ℕ) [NeZero m] : Prop :=
  ∃ σ : Fin 3 → Equiv.Perm (Vertex m),
    (∀ c, IsDirectedHamiltonianCycle (cubeAdj (m := m)) (σ c)) ∧
    (∀ v : Vertex m, ∀ b : Fin 3, ∃! c : Fin 3, σ c v = bumpAt b v)

theorem bumpAt_apply_self {m : ℕ} [NeZero m] (b : Fin 3) (v : Vertex m) :
    bumpAt b v b = v b + 1 := by
  simp [bumpAt]

theorem bumpAt_apply_of_ne {m : ℕ} [NeZero m] {b b' : Fin 3} (h : b ≠ b') (v : Vertex m) :
    bumpAt b v b' = v b' := by
  simp [bumpAt, Function.update_of_ne (Ne.symm h)]

theorem bumpAt_injective {m : ℕ} [NeZero m] (hm : 1 < m) (v : Vertex m) :
    Function.Injective fun b => bumpAt b v := by
  have : Fact (1 < m) := ⟨hm⟩
  intro b b' h
  by_contra hne
  have hb : bumpAt b v b = bumpAt b' v b := congrFun h b
  rw [bumpAt_apply_self, bumpAt_apply_of_ne (Ne.symm hne)] at hb
  simp at hb

theorem not_hasHamiltonianArcDecomposition_one : ¬ HasHamiltonianArcDecomposition 1 := by
  rintro ⟨σ, hcyc, -⟩
  exact (hcyc 0).2.1.ne_one (Subsingleton.elim _ _)

/-! ### Cube Algebra on `(ZMod 2)^3` -/

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> rfl

private lemma zmod2_add_one_add_one (x : ZMod 2) : x + 1 + 1 = x := by
  fin_cases x <;> rfl

private lemma zmod2_ne_add_one (x : ZMod 2) : x + 1 ≠ x := by
  fin_cases x <;> intro h <;> cases h

private lemma zmod2_eq_or_eq_add_one (x y : ZMod 2) : y = x ∨ y = x + 1 := by
  fin_cases x <;> fin_cases y <;> first | left; rfl | right; rfl

private lemma bumpAt_self_m2 (b : Fin 3) (v : Vertex 2) :
    bumpAt b (bumpAt b v) = v := by
  funext i
  by_cases hi : i = b
  · subst hi; simp [bumpAt_apply_self, zmod2_add_one_add_one]
  · simp [bumpAt_apply_of_ne (Ne.symm hi)]

private lemma bumpAt_comm_m2 (a b : Fin 3) (v : Vertex 2) :
    bumpAt a (bumpAt b v) = bumpAt b (bumpAt a v) := by
  funext i
  by_cases ha : i = a
  · subst ha
    by_cases hb : i = b
    · subst hb; rfl
    · simp [bumpAt_apply_self, bumpAt_apply_of_ne (Ne.symm hb)]
  · by_cases hb : i = b
    · subst hb; simp [bumpAt_apply_self, bumpAt_apply_of_ne (Ne.symm ha)]
    · simp [bumpAt_apply_of_ne (Ne.symm ha), bumpAt_apply_of_ne (Ne.symm hb)]

private lemma bumpAt_ne_self_m2 (b : Fin 3) (v : Vertex 2) :
    bumpAt b v ≠ v := by
  intro h
  have h1 := congrFun h b
  rw [bumpAt_apply_self] at h1
  exact zmod2_ne_add_one (v b) h1

/-- Parity of a vertex in `(ZMod 2)^3`. -/
def parity (v : Vertex 2) : ZMod 2 := v 0 + v 1 + v 2

theorem parity_bumpAt (b : Fin 3) (v : Vertex 2) :
    parity (bumpAt b v) = parity v + 1 := by
  fin_cases b
  · change parity (bumpAt 0 v) = parity v + 1
    simp only [parity, bumpAt_apply_self, bumpAt_apply_of_ne (show (0 : Fin 3) ≠ 1 by norm_num),
      bumpAt_apply_of_ne (show (0 : Fin 3) ≠ 2 by norm_num)]
    ring
  · change parity (bumpAt 1 v) = parity v + 1
    simp only [parity, bumpAt_apply_self, bumpAt_apply_of_ne (show (1 : Fin 3) ≠ 0 by norm_num),
      bumpAt_apply_of_ne (show (1 : Fin 3) ≠ 2 by norm_num)]
    ring
  · change parity (bumpAt 2 v) = parity v + 1
    simp only [parity, bumpAt_apply_self, bumpAt_apply_of_ne (show (2 : Fin 3) ≠ 0 by norm_num),
      bumpAt_apply_of_ne (show (2 : Fin 3) ≠ 1 by norm_num)]
    ring

/-- Computable extraction of the bumped coordinate for an arc `(v, σ v)` in `(ZMod 2)^3`. -/
def dirOf (σ : Equiv.Perm (Vertex 2)) (v : Vertex 2) : Fin 3 :=
  if σ v 0 ≠ v 0 then 0 else if σ v 1 ≠ v 1 then 1 else 2

theorem dirOf_eq_of_bumpAt {σ : Equiv.Perm (Vertex 2)} {v : Vertex 2} {b : Fin 3}
    (h : σ v = bumpAt b v) : dirOf σ v = b := by
  have hb : ∀ i, σ v i = bumpAt b v i := congrFun h
  fin_cases b
  · change dirOf σ v = 0
    have h0 : σ v 0 = v 0 + 1 := by simpa [bumpAt_apply_self] using hb 0
    simp only [dirOf, h0, zmod2_ne_add_one, ne_eq, not_false_eq_true, ↓reduceIte]
  · change dirOf σ v = 1
    have h0 : σ v 0 = v 0 := by
      simpa [bumpAt_apply_of_ne (show (1 : Fin 3) ≠ 0 by norm_num)] using hb 0
    have h1 : σ v 1 = v 1 + 1 := by simpa [bumpAt_apply_self] using hb 1
    simp only [dirOf, h0, h1, zmod2_ne_add_one, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte]
  · change dirOf σ v = 2
    have h0 : σ v 0 = v 0 := by
      simpa [bumpAt_apply_of_ne (show (2 : Fin 3) ≠ 0 by norm_num)] using hb 0
    have h1 : σ v 1 = v 1 := by
      simpa [bumpAt_apply_of_ne (show (2 : Fin 3) ≠ 1 by norm_num)] using hb 1
    simp only [dirOf, h0, h1, ne_eq, not_true_eq_false, ↓reduceIte]

theorem bumpAt_dirOf {σ : Equiv.Perm (Vertex 2)} (hadj : ∀ v, cubeAdj (m := 2) v (σ v))
    (v : Vertex 2) : bumpAt (dirOf σ v) v = σ v := by
  rcases hadj v with ⟨b, hb⟩
  rw [dirOf_eq_of_bumpAt hb.symm]
  exact hb

/-- The unique third element of `Fin 3` distinct from `a` and `b`. -/
def third (a b : Fin 3) : Fin 3 :=
  if a ≠ 0 ∧ b ≠ 0 then 0 else if a ≠ 1 ∧ b ≠ 1 then 1 else 2

private lemma third_ne_left {a b : Fin 3} (hab : a ≠ b) : third a b ≠ a := by
  fin_cases a <;> fin_cases b <;> simp_all [third]

private lemma third_ne_right {a b : Fin 3} (hab : a ≠ b) : third a b ≠ b := by
  fin_cases a <;> fin_cases b <;> simp_all [third]

private lemma fin3_trichotomy {a b : Fin 3} (hab : a ≠ b) (x : Fin 3) :
    x = a ∨ x = b ∨ x = third a b := by
  fin_cases a <;> fin_cases b <;> fin_cases x <;> simp_all [third]

private lemma card_vertex2 : Fintype.card (Vertex 2) = 8 := by
  simp [Vertex, ZMod.card]

private lemma ham_orderOf {σ : Equiv.Perm (Vertex 2)}
    (h : IsDirectedHamiltonianCycle (cubeAdj (m := 2)) σ) :
    orderOf σ = 8 := by
  rw [h.2.1.orderOf, h.2.2, Finset.card_univ, card_vertex2]

private lemma ham_pow_eight {σ : Equiv.Perm (Vertex 2)}
    (h : IsDirectedHamiltonianCycle (cubeAdj (m := 2)) σ) (v : Vertex 2) :
    (σ ^ 8) v = v := by
  have h8 : σ ^ 8 = 1 := by
    rw [← ham_orderOf h]
    exact pow_orderOf_eq_one σ
  rw [h8]; rfl

private lemma ham_pow_ne_self {σ : Equiv.Perm (Vertex 2)}
    (h : IsDirectedHamiltonianCycle (cubeAdj (m := 2)) σ) (v : Vertex 2)
    {k : ℕ} (hk0 : 0 < k) (hk8 : k < 8) :
    (σ ^ k) v ≠ v := by
  intro hfix
  have hpow1 : σ ^ k = 1 := by
    ext w
    have hv : σ v ≠ v := Equiv.Perm.mem_support.mp (by rw [h.2.2]; exact Finset.mem_univ v)
    have hw : σ w ≠ w := Equiv.Perm.mem_support.mp (by rw [h.2.2]; exact Finset.mem_univ w)
    rcases h.2.1.sameCycle hv hw with ⟨j, rfl⟩
    have hcomm : (σ ^ k) ((σ ^ j) v) = (σ ^ j) ((σ ^ k) v) := by
      have hc : (σ ^ k) * (σ ^ j) = (σ ^ j) * (σ ^ k) := by
        rw [← zpow_natCast, ← zpow_add, add_comm, zpow_add]
      exact congrArg (fun τ : Equiv.Perm (Vertex 2) => τ v) hc
    rw [hcomm, hfix]; rfl
  have hdvd : 8 ∣ k := by
    rw [← ham_orderOf h]
    exact orderOf_dvd_of_pow_eq_one hpow1
  have hle : 8 ≤ k := Nat.le_of_dvd hk0 hdvd
  linarith

private lemma ham_pow_inj_lt8 {σ : Equiv.Perm (Vertex 2)}
    (h : IsDirectedHamiltonianCycle (cubeAdj (m := 2)) σ) (v : Vertex 2)
    {i j : ℕ} (hij : i < j) (hj : j < 8) :
    (σ ^ i) v ≠ (σ ^ j) v := by
  intro heq
  have hfix : (σ ^ (j - i)) v = v := by
    have h1 : (σ ^ i) ((σ ^ (j - i)) v) = (σ ^ i) v := by
      have hmul : (σ ^ i) * (σ ^ (j - i)) = σ ^ j := by
        rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hij)]
      change ((σ ^ i) * (σ ^ (j - i))) v = (σ ^ i) v
      rw [hmul, ← heq]
    exact (σ ^ i).injective h1
  have hsub_lt : j - i < 8 := lt_of_le_of_lt (Nat.sub_le j i) hj
  exact ham_pow_ne_self h v (Nat.sub_pos_of_lt hij) hsub_lt hfix

private lemma ham_pow_surj_lt8 {σ : Equiv.Perm (Vertex 2)}
    (h : IsDirectedHamiltonianCycle (cubeAdj (m := 2)) σ) (v₀ w : Vertex 2) :
    ∃ k : ℕ, k < 8 ∧ (σ ^ k) v₀ = w := by
  have hv : σ v₀ ≠ v₀ := Equiv.Perm.mem_support.mp (by rw [h.2.2]; exact Finset.mem_univ v₀)
  have hw : σ w ≠ w := Equiv.Perm.mem_support.mp (by rw [h.2.2]; exact Finset.mem_univ w)
  rcases h.2.1.sameCycle hv hw with ⟨j, rfl⟩
  have hord : orderOf σ = 8 := ham_orderOf h
  have hmod_lt : (j % (8 : ℤ)).toNat < 8 := by
    have h1 : 0 ≤ j % (8 : ℤ) := Int.emod_nonneg j (by norm_num)
    have h2 : j % (8 : ℤ) < 8 := Int.emod_lt_of_pos j (by norm_num)
    linarith [Int.toNat_of_nonneg h1]
  refine ⟨(j % (8 : ℤ)).toNat, hmod_lt, ?_⟩
  have hnonneg : 0 ≤ j % (8 : ℤ) := Int.emod_nonneg j (by norm_num)
  have hcast : ((j % (8 : ℤ)).toNat : ℤ) = j % (8 : ℤ) := Int.toNat_of_nonneg hnonneg
  have hdiv : j = 8 * (j / 8) + j % 8 := (Int.mul_ediv_add_emod j 8).symm
  have hpow : σ ^ j = σ ^ ((j % (8 : ℤ)).toNat) := by
    have h8 : σ ^ (8 : ℤ) = 1 := by
      rw [show (8 : ℤ) = ((8 : ℕ) : ℤ) by rfl, zpow_natCast, ← hord, pow_orderOf_eq_one]
    calc σ ^ j = σ ^ (8 * (j / 8) + j % 8) := congrArg (σ ^ ·) hdiv
      _ = (σ ^ (8 : ℤ)) ^ (j / 8) * σ ^ (j % 8) := by rw [zpow_add, zpow_mul]
      _ = 1 ^ (j / 8) * σ ^ ((j % (8 : ℤ)).toNat : ℤ) := by rw [h8, hcast]
      _ = σ ^ ((j % (8 : ℤ)).toNat) := by rw [one_zpow, one_mul, zpow_natCast]
  rw [hpow]

private lemma ham_apply_pow {σ : Equiv.Perm (Vertex 2)} (v : Vertex 2) (k : ℕ) :
    σ ((σ ^ k) v) = (σ ^ (k + 1)) v := by
  rw [pow_succ']; rfl

private lemma ham_step_ne {σ : Equiv.Perm (Vertex 2)}
    (h : IsDirectedHamiltonianCycle (cubeAdj (m := 2)) σ) (v : Vertex 2) :
    dirOf σ (σ v) ≠ dirOf σ v := by
  intro heq
  have h1 : (σ ^ 2) v = v := by
    rw [pow_two]; change σ (σ v) = v
    rw [← bumpAt_dirOf h.1 (σ v), heq, ← bumpAt_dirOf h.1 v, bumpAt_self_m2]
  exact ham_pow_ne_self h v (by norm_num) (by norm_num) h1

private lemma bumpAt_three_ne_self {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c)
    (v : Vertex 2) :
    bumpAt c (bumpAt b (bumpAt a v)) ≠ v := by
  intro h
  have ha := congrFun h a
  rw [bumpAt_apply_of_ne (Ne.symm hac), bumpAt_apply_of_ne (Ne.symm hab), bumpAt_apply_self] at ha
  exact zmod2_ne_add_one (v a) ha

private lemma bumpAt_four_eq_of_distinct {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (d : Fin 3) (v : Vertex 2) :
    bumpAt d (bumpAt c (bumpAt b (bumpAt a v))) ≠ v := by
  intro h
  rcases fin3_trichotomy hab d with rfl | rfl | hd
  · have hb := congrFun h b
    rw [bumpAt_apply_of_ne hab, bumpAt_apply_of_ne (Ne.symm hbc), bumpAt_apply_self,
      bumpAt_apply_of_ne hab] at hb
    exact zmod2_ne_add_one (v b) hb
  · have ha := congrFun h a
    rw [bumpAt_apply_of_ne (Ne.symm hab), bumpAt_apply_of_ne (Ne.symm hac),
      bumpAt_apply_of_ne (Ne.symm hab), bumpAt_apply_self] at ha
    exact zmod2_ne_add_one (v a) ha
  · have hc_eq : c = third a b := by
      rcases fin3_trichotomy hab c with h1 | h2 | h3
      · exact (hac h1.symm).elim
      · exact (hbc h2.symm).elim
      · exact h3
    rw [hd, ← hc_eq] at h
    have ha := congrFun h a
    rw [bumpAt_apply_of_ne (Ne.symm hac), bumpAt_apply_of_ne (Ne.symm hac),
      bumpAt_apply_of_ne (Ne.symm hab), bumpAt_apply_self] at ha
    exact zmod2_ne_add_one (v a) ha

/-- Key orbit lemma: if a Hamiltonian 8-cycle starts with `d_0 = d_2 = a`, then it takes
direction `a` at all four even iterates `v_0, v_2, v_4, v_6`. -/
private lemma ham_repeat_even_of_d0_eq_d2 {σ : Equiv.Perm (Vertex 2)}
    (h : IsDirectedHamiltonianCycle (cubeAdj (m := 2)) σ) (v₀ : Vertex 2)
    (h02 : dirOf σ ((σ ^ 2) v₀) = dirOf σ v₀) :
    dirOf σ ((σ ^ 4) v₀) = dirOf σ v₀ ∧ dirOf σ ((σ ^ 6) v₀) = dirOf σ v₀ := by
  set a := dirOf σ v₀
  set b := dirOf σ ((σ ^ 1) v₀)
  set c := third a b
  have hab : a ≠ b := (ham_step_ne h v₀).symm
  have hac : a ≠ c := (third_ne_left hab).symm
  have hbc : b ≠ c := (third_ne_right hab).symm
  have hv1 : (σ ^ 1) v₀ = bumpAt a v₀ := by
    rw [pow_one, ← bumpAt_dirOf h.1 v₀]
  have hv2 : (σ ^ 2) v₀ = bumpAt b (bumpAt a v₀) := by
    change (σ ^ (1 + 1)) v₀ = _
    rw [← ham_apply_pow, ← bumpAt_dirOf h.1]
    change bumpAt b ((σ ^ 1) v₀) = _
    rw [hv1]
  have hv3 : (σ ^ 3) v₀ = bumpAt b v₀ := by
    change (σ ^ (2 + 1)) v₀ = _
    rw [← ham_apply_pow, ← bumpAt_dirOf h.1, h02, hv2, bumpAt_comm_m2 a b, bumpAt_self_m2]
  have hd3_ne_a : dirOf σ ((σ ^ 3) v₀) ≠ a := by
    rw [← h02]; exact ham_step_ne h ((σ ^ 2) v₀)
  have hd3_ne_b : dirOf σ ((σ ^ 3) v₀) ≠ b := by
    intro hb3
    have h4 : (σ ^ 4) v₀ = v₀ := by
      change (σ ^ (3 + 1)) v₀ = _
      rw [← ham_apply_pow, ← bumpAt_dirOf h.1, hb3, hv3, bumpAt_self_m2]
    exact ham_pow_ne_self h v₀ (by norm_num) (by norm_num) h4
  have hd3 : dirOf σ ((σ ^ 3) v₀) = c := by
    rcases fin3_trichotomy hab (dirOf σ ((σ ^ 3) v₀)) with h1 | h2 | h3
    · exact (hd3_ne_a h1).elim
    · exact (hd3_ne_b h2).elim
    · exact h3
  have hv4 : (σ ^ 4) v₀ = bumpAt c (bumpAt b v₀) := by
    change (σ ^ (3 + 1)) v₀ = _
    rw [← ham_apply_pow, ← bumpAt_dirOf h.1, hd3, hv3]
  have hd4_ne_c : dirOf σ ((σ ^ 4) v₀) ≠ c := by
    intro hc4; exact ham_step_ne h ((σ ^ 3) v₀) (hc4.trans hd3.symm)
  have hd4_ne_b : dirOf σ ((σ ^ 4) v₀) ≠ b := by
    intro hb4
    have hv5 : (σ ^ 5) v₀ = bumpAt c v₀ := by
      change (σ ^ (4 + 1)) v₀ = _
      rw [← ham_apply_pow, ← bumpAt_dirOf h.1, hb4, hv4, bumpAt_comm_m2 b c, bumpAt_self_m2]
    have hd5_ne_b : dirOf σ ((σ ^ 5) v₀) ≠ b := by
      intro hb5; exact ham_step_ne h ((σ ^ 4) v₀) (hb5.trans hb4.symm)
    have hd5_ne_c : dirOf σ ((σ ^ 5) v₀) ≠ c := by
      intro hc5
      have h6 : (σ ^ 6) v₀ = v₀ := by
        change (σ ^ (5 + 1)) v₀ = _
        rw [← ham_apply_pow, ← bumpAt_dirOf h.1, hc5, hv5, bumpAt_self_m2]
      exact ham_pow_ne_self h v₀ (by norm_num) (by norm_num) h6
    have hd5 : dirOf σ ((σ ^ 5) v₀) = a := by
      rcases fin3_trichotomy hab (dirOf σ ((σ ^ 5) v₀)) with h1 | h2 | h3
      · exact h1
      · exact (hd5_ne_b h2).elim
      · exact (hd5_ne_c h3).elim
    have hv6 : (σ ^ 6) v₀ = bumpAt a (bumpAt c v₀) := by
      change (σ ^ (5 + 1)) v₀ = _
      rw [← ham_apply_pow, ← bumpAt_dirOf h.1, hd5, hv5]
    have hd6_ne_a : dirOf σ ((σ ^ 6) v₀) ≠ a := by
      intro ha6; exact ham_step_ne h ((σ ^ 5) v₀) (ha6.trans hd5.symm)
    have hd6_ne_c : dirOf σ ((σ ^ 6) v₀) ≠ c := by
      intro hc6
      have h7 : (σ ^ 7) v₀ = (σ ^ 1) v₀ := by
        change (σ ^ (6 + 1)) v₀ = _
        rw [← ham_apply_pow, ← bumpAt_dirOf h.1, hc6, hv6, bumpAt_comm_m2 c a, bumpAt_self_m2, hv1]
      exact ham_pow_inj_lt8 h v₀ (by norm_num) (by norm_num) h7.symm
    have hd6 : dirOf σ ((σ ^ 6) v₀) = b := by
      rcases fin3_trichotomy hab (dirOf σ ((σ ^ 6) v₀)) with h1 | h2 | h3
      · exact (hd6_ne_a h1).elim
      · exact h2
      · exact (hd6_ne_c h3).elim
    have hv7 : (σ ^ 7) v₀ = bumpAt b (bumpAt a (bumpAt c v₀)) := by
      change (σ ^ (6 + 1)) v₀ = _
      rw [← ham_apply_pow, ← bumpAt_dirOf h.1, hd6, hv6]
    have hv8 : (σ ^ 8) v₀ = bumpAt (dirOf σ ((σ ^ 7) v₀)) (bumpAt b (bumpAt a (bumpAt c v₀))) := by
      change (σ ^ (7 + 1)) v₀ = _
      rw [← ham_apply_pow, ← bumpAt_dirOf h.1, hv7]
    rw [ham_pow_eight h v₀] at hv8
    have hcomm : bumpAt b (bumpAt a (bumpAt c v₀)) = bumpAt c (bumpAt b (bumpAt a v₀)) := by
      rw [bumpAt_comm_m2 a c, bumpAt_comm_m2 b c]
    rw [hcomm] at hv8
    exact bumpAt_four_eq_of_distinct hab hac hbc (dirOf σ ((σ ^ 7) v₀)) v₀ hv8.symm
  have hd4 : dirOf σ ((σ ^ 4) v₀) = a := by
    rcases fin3_trichotomy hab (dirOf σ ((σ ^ 4) v₀)) with h1 | h2 | h3
    · exact h1
    · exact (hd4_ne_b h2).elim
    · exact (hd4_ne_c h3).elim
  have hv5 : (σ ^ 5) v₀ = bumpAt a (bumpAt c (bumpAt b v₀)) := by
    change (σ ^ (4 + 1)) v₀ = _
    rw [← ham_apply_pow, ← bumpAt_dirOf h.1, hd4, hv4]
  have hd5_ne_a : dirOf σ ((σ ^ 5) v₀) ≠ a := by
    intro ha5; exact ham_step_ne h ((σ ^ 4) v₀) (ha5.trans hd4.symm)
  have hd5_ne_c : dirOf σ ((σ ^ 5) v₀) ≠ c := by
    intro hc5
    have h6 : (σ ^ 6) v₀ = (σ ^ 2) v₀ := by
      change (σ ^ (5 + 1)) v₀ = _
      rw [← ham_apply_pow, ← bumpAt_dirOf h.1, hc5, hv5,
        bumpAt_comm_m2 c a, bumpAt_self_m2, hv2, bumpAt_comm_m2 a b]
    exact ham_pow_inj_lt8 h v₀ (by norm_num) (by norm_num) h6.symm
  have hd5 : dirOf σ ((σ ^ 5) v₀) = b := by
    rcases fin3_trichotomy hab (dirOf σ ((σ ^ 5) v₀)) with h1 | h2 | h3
    · exact (hd5_ne_a h1).elim
    · exact h2
    · exact (hd5_ne_c h3).elim
  have hv6 : (σ ^ 6) v₀ = bumpAt a (bumpAt c v₀) := by
    change (σ ^ (5 + 1)) v₀ = _
    rw [← ham_apply_pow, ← bumpAt_dirOf h.1, hd5, hv5,
      bumpAt_comm_m2 b a, bumpAt_comm_m2 b c, bumpAt_self_m2]
  have hd6_ne_b : dirOf σ ((σ ^ 6) v₀) ≠ b := by
    intro hb6; exact ham_step_ne h ((σ ^ 5) v₀) (hb6.trans hd5.symm)
  have hd6_ne_c : dirOf σ ((σ ^ 6) v₀) ≠ c := by
    intro hc6
    have h7 : (σ ^ 7) v₀ = (σ ^ 1) v₀ := by
      change (σ ^ (6 + 1)) v₀ = _
      rw [← ham_apply_pow, ← bumpAt_dirOf h.1, hc6, hv6,
        bumpAt_comm_m2 c a, bumpAt_self_m2, hv1]
    exact ham_pow_inj_lt8 h v₀ (by norm_num) (by norm_num) h7.symm
  have hd6 : dirOf σ ((σ ^ 6) v₀) = a := by
    rcases fin3_trichotomy hab (dirOf σ ((σ ^ 6) v₀)) with h1 | h2 | h3
    · exact h1
    · exact (hd6_ne_b h2).elim
    · exact (hd6_ne_c h3).elim
  exact ⟨hd4, hd6⟩

private lemma parity_pow {σ : Equiv.Perm (Vertex 2)}
    (h : IsDirectedHamiltonianCycle (cubeAdj (m := 2)) σ) (v₀ : Vertex 2) (k : ℕ) :
    parity ((σ ^ k) v₀) = parity v₀ + (k : ZMod 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← ham_apply_pow, ← bumpAt_dirOf h.1, parity_bumpAt, ih, Nat.cast_succ]
    ring

/-- **Theorem 1 (Parity-Constant Classification):** Every directed Hamiltonian cycle of
`(ZMod 2)^3` uses a single constant bump direction `a` on all four vertices of one parity class. -/
theorem ham_cycle_constant_on_parity {σ : Equiv.Perm (Vertex 2)}
    (h : IsDirectedHamiltonianCycle (cubeAdj (m := 2)) σ) :
    ∃ (par : ZMod 2) (a : Fin 3), ∀ v : Vertex 2, parity v = par → dirOf σ v = a := by
  have hconst_of_d0_eq_d2 : ∀ v₀ : Vertex 2, dirOf σ ((σ ^ 2) v₀) = dirOf σ v₀ →
      ∃ (par : ZMod 2) (a : Fin 3), ∀ v : Vertex 2, parity v = par → dirOf σ v = a := by
    intro v₀ h02
    obtain ⟨h4, h6⟩ := ham_repeat_even_of_d0_eq_d2 h v₀ h02
    refine ⟨parity v₀, dirOf σ v₀, fun v hv => ?_⟩
    obtain ⟨k, hk8, rfl⟩ := ham_pow_surj_lt8 h v₀ v
    have hpar : (k : ZMod 2) = 0 := by
      rw [parity_pow h v₀ k] at hv
      have : parity v₀ + (k : ZMod 2) = parity v₀ + 0 := by simpa using hv
      exact add_left_cancel this
    have hmod : k % 2 = 0 := by
      have hv0 := congrArg ZMod.val hpar
      simpa [ZMod.val_natCast] using hv0
    interval_cases k
    · rfl
    · exfalso; norm_num at hmod
    · exact h02
    · exfalso; norm_num at hmod
    · exact h4
    · exfalso; norm_num at hmod
    · exact h6
    · exfalso; norm_num at hmod
  set v₀ : Vertex 2 := fun _ => 0
  set a := dirOf σ v₀
  set b := dirOf σ ((σ ^ 1) v₀)
  set c := third a b
  have hab : a ≠ b := (ham_step_ne h v₀).symm
  have hd2_ne_b : dirOf σ ((σ ^ 2) v₀) ≠ b := ham_step_ne h ((σ ^ 1) v₀)
  rcases fin3_trichotomy hab (dirOf σ ((σ ^ 2) v₀)) with h02 | h2b | h2c
  · exact hconst_of_d0_eq_d2 v₀ h02
  · exact (hd2_ne_b h2b).elim
  · -- Now d_0 = a, d_1 = b, d_2 = c; test d_3.
    have hd3_ne_c : dirOf σ ((σ ^ 3) v₀) ≠ c := by
      intro h3c; exact ham_step_ne h ((σ ^ 2) v₀) (h3c.trans h2c.symm)
    rcases fin3_trichotomy hab (dirOf σ ((σ ^ 3) v₀)) with h3a | h3b | h3c
    · -- Impossible branch: d_0 = a, d_1 = b, d_2 = c, d_3 = a forces a collision before step 8.
      exfalso
      have hv1 : (σ ^ 1) v₀ = bumpAt a v₀ := by
        rw [pow_one, ← bumpAt_dirOf h.1 v₀]
      have hv2 : (σ ^ 2) v₀ = bumpAt b (bumpAt a v₀) := by
        change (σ ^ (1 + 1)) v₀ = _
        rw [← ham_apply_pow, ← bumpAt_dirOf h.1]
        change bumpAt b ((σ ^ 1) v₀) = _
        rw [hv1]
      have hv3 : (σ ^ 3) v₀ = bumpAt c (bumpAt b (bumpAt a v₀)) := by
        change (σ ^ (2 + 1)) v₀ = _
        rw [← ham_apply_pow, ← bumpAt_dirOf h.1, h2c, hv2]
      have hv4 : (σ ^ 4) v₀ = bumpAt c (bumpAt b v₀) := by
        change (σ ^ (3 + 1)) v₀ = _
        rw [← ham_apply_pow, ← bumpAt_dirOf h.1, h3a, hv3,
          bumpAt_comm_m2 a c, bumpAt_comm_m2 a b, bumpAt_self_m2]
      have hd4_ne_a : dirOf σ ((σ ^ 4) v₀) ≠ a := by
        intro h4a; exact ham_step_ne h ((σ ^ 3) v₀) (h4a.trans h3a.symm)
      rcases fin3_trichotomy hab (dirOf σ ((σ ^ 4) v₀)) with h4a | h4b | h4c
      · exact hd4_ne_a h4a
      · -- d_4 = b ⇒ v_5 = c(v_0), forces d_5 = a, d_6 = b, v_7 = v_3
        have hv5 : (σ ^ 5) v₀ = bumpAt c v₀ := by
          change (σ ^ (4 + 1)) v₀ = _
          rw [← ham_apply_pow, ← bumpAt_dirOf h.1, h4b, hv4, bumpAt_comm_m2 b c, bumpAt_self_m2]
        have hd5_ne_b : dirOf σ ((σ ^ 5) v₀) ≠ b := by
          intro h5b; exact ham_step_ne h ((σ ^ 4) v₀) (h5b.trans h4b.symm)
        have hd5_ne_c : dirOf σ ((σ ^ 5) v₀) ≠ c := by
          intro hc5
          have h6 : (σ ^ 6) v₀ = v₀ := by
            change (σ ^ (5 + 1)) v₀ = _
            rw [← ham_apply_pow, ← bumpAt_dirOf h.1, hc5, hv5, bumpAt_self_m2]
          exact ham_pow_ne_self h v₀ (by norm_num) (by norm_num) h6
        have hd5 : dirOf σ ((σ ^ 5) v₀) = a := by
          rcases fin3_trichotomy hab (dirOf σ ((σ ^ 5) v₀)) with h1 | h2 | h3
          · exact h1
          · exact (hd5_ne_b h2).elim
          · exact (hd5_ne_c h3).elim
        have hv6 : (σ ^ 6) v₀ = bumpAt a (bumpAt c v₀) := by
          change (σ ^ (5 + 1)) v₀ = _
          rw [← ham_apply_pow, ← bumpAt_dirOf h.1, hd5, hv5]
        have hd6_ne_a : dirOf σ ((σ ^ 6) v₀) ≠ a := by
          intro h6a; exact ham_step_ne h ((σ ^ 5) v₀) (h6a.trans hd5.symm)
        have hd6_ne_c : dirOf σ ((σ ^ 6) v₀) ≠ c := by
          intro hc6
          have h7 : (σ ^ 7) v₀ = (σ ^ 1) v₀ := by
            change (σ ^ (6 + 1)) v₀ = _
            rw [← ham_apply_pow, ← bumpAt_dirOf h.1, hc6, hv6,
              bumpAt_comm_m2 c a, bumpAt_self_m2, hv1]
          exact ham_pow_inj_lt8 h v₀ (by norm_num) (by norm_num) h7.symm
        have hd6 : dirOf σ ((σ ^ 6) v₀) = b := by
          rcases fin3_trichotomy hab (dirOf σ ((σ ^ 6) v₀)) with h1 | h2 | h3
          · exact (hd6_ne_a h1).elim
          · exact h2
          · exact (hd6_ne_c h3).elim
        have h7 : (σ ^ 7) v₀ = (σ ^ 3) v₀ := by
          change (σ ^ (6 + 1)) v₀ = _
          rw [← ham_apply_pow, ← bumpAt_dirOf h.1, hd6, hv6, hv3,
            bumpAt_comm_m2 a c, bumpAt_comm_m2 b c]
        exact ham_pow_inj_lt8 h v₀ (by norm_num) (by norm_num) h7.symm
      · -- d_4 = c ⇒ v_5 = b(v_0), forces d_5 = a, v_6 = v_2
        have hv5 : (σ ^ 5) v₀ = bumpAt b v₀ := by
          change (σ ^ (4 + 1)) v₀ = _
          rw [← ham_apply_pow, ← bumpAt_dirOf h.1, h4c, hv4, bumpAt_self_m2]
        have hd5_ne_c : dirOf σ ((σ ^ 5) v₀) ≠ c := by
          intro h5c; exact ham_step_ne h ((σ ^ 4) v₀) (h5c.trans h4c.symm)
        have hd5_ne_b : dirOf σ ((σ ^ 5) v₀) ≠ b := by
          intro hb5
          have h6 : (σ ^ 6) v₀ = v₀ := by
            change (σ ^ (5 + 1)) v₀ = _
            rw [← ham_apply_pow, ← bumpAt_dirOf h.1, hb5, hv5, bumpAt_self_m2]
          exact ham_pow_ne_self h v₀ (by norm_num) (by norm_num) h6
        have hd5 : dirOf σ ((σ ^ 5) v₀) = a := by
          rcases fin3_trichotomy hab (dirOf σ ((σ ^ 5) v₀)) with h1 | h2 | h3
          · exact h1
          · exact (hd5_ne_b h2).elim
          · exact (hd5_ne_c h3).elim
        have h6 : (σ ^ 6) v₀ = (σ ^ 2) v₀ := by
          change (σ ^ (5 + 1)) v₀ = _
          rw [← ham_apply_pow, ← bumpAt_dirOf h.1, hd5, hv5, hv2, bumpAt_comm_m2 a b]
        exact ham_pow_inj_lt8 h v₀ (by norm_num) (by norm_num) h6.symm
    · -- d_3 = b = d_1: apply `hconst_of_d0_eq_d2` at `v₁ = σ v₀`!
      have h13 : dirOf σ ((σ ^ 2) (σ v₀)) = dirOf σ (σ v₀) := by
        have h3eq : (σ ^ 2) (σ v₀) = (σ ^ 3) v₀ := by
          change (σ ^ 2) (σ v₀) = (σ ^ (2 + 1)) v₀
          rw [pow_succ]; rfl
        rw [h3eq, ← pow_one σ]
        exact h3b
      exact hconst_of_d0_eq_d2 (σ v₀) h13
    · exact (hd3_ne_c h3c).elim

/-! ### Opposite-Parity Coordinate Law -/

private lemma ham_other_parity_ne_a {σ : Equiv.Perm (Vertex 2)}
    (h : IsDirectedHamiltonianCycle (cubeAdj (m := 2)) σ)
    {par : ZMod 2} {a : Fin 3} (hconst : ∀ v, parity v = par → dirOf σ v = a)
    {w : Vertex 2} (hw : parity w = par + 1) :
    dirOf σ w ≠ a := by
  intro ha
  have hp : parity (σ w) = par := by
    rw [← bumpAt_dirOf h.1 w, parity_bumpAt, hw, zmod2_add_one_add_one]
  have h1 : dirOf σ (σ w) = a := hconst (σ w) hp
  exact ham_step_ne h w (h1.trans ha.symm)

private lemma ham_sq_on_other_parity {σ : Equiv.Perm (Vertex 2)}
    (h : IsDirectedHamiltonianCycle (cubeAdj (m := 2)) σ)
    {par : ZMod 2} {a : Fin 3} (hconst : ∀ v, parity v = par → dirOf σ v = a)
    {w : Vertex 2} (hw : parity w = par + 1) :
    (σ ^ 2) w = bumpAt a (bumpAt (dirOf σ w) w) := by
  have hp : parity (σ w) = par := by
    rw [← bumpAt_dirOf h.1 w, parity_bumpAt, hw, zmod2_add_one_add_one]
  rw [pow_two]; change σ (σ w) = _
  rw [← bumpAt_dirOf h.1 (σ w), hconst (σ w) hp, ← bumpAt_dirOf h.1 w]

private lemma ham_other_parity_step_flips {σ : Equiv.Perm (Vertex 2)}
    (h : IsDirectedHamiltonianCycle (cubeAdj (m := 2)) σ)
    {par : ZMod 2} {a : Fin 3} (hconst : ∀ v, parity v = par → dirOf σ v = a)
    {w : Vertex 2} (hw : parity w = par + 1) :
    dirOf σ ((σ ^ 2) w) ≠ dirOf σ w := by
  intro heq
  have hp2 : parity ((σ ^ 2) w) = par + 1 := by
    rw [parity_pow h w 2, hw, show ((2 : ℕ) : ZMod 2) = 0 from rfl, add_zero]
  have h4 : (σ ^ 4) w = w := by
    have h4eq : (σ ^ 4) w = (σ ^ 2) ((σ ^ 2) w) := by
      change (σ ^ (2 + 2)) w = _
      rw [pow_add]; rfl
    rw [h4eq, ham_sq_on_other_parity h hconst hp2, heq, ham_sq_on_other_parity h hconst hw,
      bumpAt_comm_m2 (dirOf σ w) a, bumpAt_self_m2, bumpAt_self_m2]
  exact ham_pow_ne_self h w (by norm_num) (by norm_num) h4

private lemma vertex2_same_parity_eq_or_bump2 {a : Fin 3} {v w : Vertex 2}
    (hp : parity v = parity w) (ha : v a = w a) (hne : v ≠ w) :
    ∀ b : Fin 3, b ≠ a → w = bumpAt (third a b) (bumpAt b v) := by
  intro b hba
  set c := third a b
  have hab : a ≠ b := hba.symm
  have hac : a ≠ c := (third_ne_left hab).symm
  have hbc : b ≠ c := (third_ne_right hab).symm
  have hdiff_bc : v b ≠ w b ∧ v c ≠ w c := by
    have hsum : v a + v b + v c = w a + w b + w c := by
      have hp' : v 0 + v 1 + v 2 = w 0 + w 1 + w 2 := hp
      fin_cases a <;> fin_cases b <;> dsimp only [c, third] at hba ⊢
      · exact (hba rfl).elim
      · exact hp'
      · calc v 0 + v 2 + v 1 = v 0 + v 1 + v 2 := by ring
          _ = w 0 + w 1 + w 2 := hp'
          _ = w 0 + w 2 + w 1 := by ring
      · calc v 1 + v 0 + v 2 = v 0 + v 1 + v 2 := by ring
          _ = w 0 + w 1 + w 2 := hp'
          _ = w 1 + w 0 + w 2 := by ring
      · exact (hba rfl).elim
      · calc v 1 + v 2 + v 0 = v 0 + v 1 + v 2 := by ring
          _ = w 0 + w 1 + w 2 := hp'
          _ = w 1 + w 2 + w 0 := by ring
      · calc v 2 + v 0 + v 1 = v 0 + v 1 + v 2 := by ring
          _ = w 0 + w 1 + w 2 := hp'
          _ = w 2 + w 0 + w 1 := by ring
      · calc v 2 + v 1 + v 0 = v 0 + v 1 + v 2 := by ring
          _ = w 0 + w 1 + w 2 := hp'
          _ = w 2 + w 1 + w 0 := by ring
      · exact (hba rfl).elim
    rw [ha] at hsum
    have hbc_sum : v b + v c = w b + w c := by
      have h1 : w a + (v b + v c) = w a + (w b + w c) := by
        rw [← add_assoc, ← add_assoc, hsum]
      exact add_left_cancel h1
    constructor
    · intro hvb
      rw [hvb] at hbc_sum
      have hvc : v c = w c := add_left_cancel hbc_sum
      apply hne; funext i
      rcases fin3_trichotomy hab i with rfl | rfl | hi
      · exact ha
      · exact hvb
      · subst hi; exact hvc
    · intro hvc
      rw [hvc] at hbc_sum
      have hvb : v b = w b := add_right_cancel hbc_sum
      apply hne; funext i
      rcases fin3_trichotomy hab i with rfl | rfl | hi
      · exact ha
      · exact hvb
      · subst hi; exact hvc
  funext i
  rcases fin3_trichotomy hab i with hi | hi | hi
  · rw [hi, bumpAt_apply_of_ne (Ne.symm hac), bumpAt_apply_of_ne (Ne.symm hab), ha]
  · rw [hi, bumpAt_apply_of_ne (Ne.symm hbc), bumpAt_apply_self]
    rcases zmod2_eq_or_eq_add_one (v b) (w b) with h1 | h2
    · exact (hdiff_bc.1 h1.symm).elim
    · exact h2
  · rw [hi]
    change w c = bumpAt c (bumpAt b v) c
    rw [bumpAt_apply_self, bumpAt_apply_of_ne hbc]
    rcases zmod2_eq_or_eq_add_one (v c) (w c) with h1 | h2
    · exact (hdiff_bc.2 h1.symm).elim
    · exact h2

/-- **Theorem 2 (Opposite-Parity Coordinate Law):** If `σ` is constant with direction `a`
on parity `par`, then on parity `par + 1`, two vertices receive the same bump direction
if and only if they have the same `a`-coordinate. -/
theorem ham_cycle_other_parity_eq_iff {σ : Equiv.Perm (Vertex 2)}
    (h : IsDirectedHamiltonianCycle (cubeAdj (m := 2)) σ)
    {par : ZMod 2} {a : Fin 3} (hconst : ∀ v, parity v = par → dirOf σ v = a)
    {v w : Vertex 2} (hv : parity v = par + 1) (hw : parity w = par + 1) :
    v a = w a ↔ dirOf σ v = dirOf σ w := by
  have hsame : ∀ x u : Vertex 2, parity x = par + 1 → parity u = par + 1 →
      x a = u a → dirOf σ u = dirOf σ x := by
    intro x u hx hu hau
    by_cases hxu : x = u
    · subst hxu; rfl
    · set bx := dirOf σ x
      have hba : bx ≠ a := ham_other_parity_ne_a h hconst hx
      have hab : a ≠ bx := hba.symm
      set cx := third a bx
      have hu_eq : u = bumpAt cx (bumpAt bx x) :=
        vertex2_same_parity_eq_or_bump2 (hx.trans hu.symm) hau hxu bx hba
      set x2 := (σ ^ 2) x
      have hx2_par : parity x2 = par + 1 := by
        rw [parity_pow h x 2, hx, show ((2 : ℕ) : ZMod 2) = 0 from rfl, add_zero]
      have hd2_ne_a : dirOf σ x2 ≠ a := ham_other_parity_ne_a h hconst hx2_par
      have hd2_ne_b : dirOf σ x2 ≠ bx := ham_other_parity_step_flips h hconst hx
      have hd2 : dirOf σ x2 = cx := by
        rcases fin3_trichotomy hab (dirOf σ x2) with h1 | h2 | h3
        · exact (hd2_ne_a h1).elim
        · exact (hd2_ne_b h2).elim
        · exact h3
      have hx4 : (σ ^ 2) x2 = u := by
        rw [ham_sq_on_other_parity h hconst hx2_par, hd2]
        dsimp only [x2]
        rw [ham_sq_on_other_parity h hconst hx, bumpAt_comm_m2 cx a, bumpAt_self_m2, hu_eq]
      have hdu_ne_a : dirOf σ u ≠ a := ham_other_parity_ne_a h hconst hu
      have hdu_ne_c : dirOf σ u ≠ cx := by
        rw [← hx4, ← hd2]; exact ham_other_parity_step_flips h hconst hx2_par
      rcases fin3_trichotomy hab (dirOf σ u) with h1 | h2 | h3
      · exact (hdu_ne_a h1).elim
      · exact h2
      · exact (hdu_ne_c h3).elim
  constructor
  · intro ha
    exact (hsame v w hv hw ha).symm
  · intro hdir
    by_contra hne_a
    set v2 := (σ ^ 2) v
    have hv2_par : parity v2 = par + 1 := by
      rw [parity_pow h v 2, hv, show ((2 : ℕ) : ZMod 2) = 0 from rfl, add_zero]
    have hv2_a : v2 a = v a + 1 := by
      dsimp only [v2]
      rw [ham_sq_on_other_parity h hconst hv, bumpAt_apply_self,
        bumpAt_apply_of_ne (ham_other_parity_ne_a h hconst hv)]
    have hw_a : v2 a = w a := by
      rcases zmod2_eq_or_eq_add_one (v a) (w a) with h1 | h2
      · exact (hne_a h1.symm).elim
      · rw [hv2_a, h2]
    have hdir_w : dirOf σ w = dirOf σ v2 := hsame v2 w hv2_par hw hw_a
    exact ham_other_parity_step_flips h hconst hv (hdir_w.symm.trans hdir.symm)

/-! ### Main Resolution: Impossibility of Hamiltonian Arc Decomposition at `m = 2` -/

/-- **Full Upstream Resolution (`FormalConjectures/Paper/ClaudesCycles.lean`):**
The cube digraph on `(ZMod 2)^3` admits no decomposition of its 24 directed arcs into
three edge-disjoint directed Hamiltonian cycles (Aubert–Schneider 1982). -/
theorem cube_hamiltonian_arc_decomposition_impossible_m2 :
    ¬ HasHamiltonianArcDecomposition 2 := by
  rintro ⟨σ, hcyc, hpart⟩
  have hdir_bij : ∀ v : Vertex 2, Function.Bijective (fun c : Fin 3 => dirOf (σ c) v) := by
    intro v
    refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨?_, rfl⟩
    intro b
    rcases hpart v b with ⟨c, hc, -⟩
    exact ⟨c, dirOf_eq_of_bumpAt hc⟩
  have hdir_inj : ∀ v : Vertex 2, Function.Injective (fun c : Fin 3 => dirOf (σ c) v) :=
    fun v => (hdir_bij v).1
  -- Extract each cycle's constant parity and constant direction.
  obtain ⟨p0, a0, hc0⟩ := ham_cycle_constant_on_parity (hcyc 0)
  obtain ⟨p1, a1, hc1⟩ := ham_cycle_constant_on_parity (hcyc 1)
  obtain ⟨p2, a2, hc2⟩ := ham_cycle_constant_on_parity (hcyc 2)
  -- Helper: if two distinct cycles are constant on parity `par`, all three are constant on `par`,
  -- and we reach a contradiction on `par + 1`.
  have hcontra_of_two : ∀ (par : ZMod 2) (i j k : Fin 3),
      i ≠ j → i ≠ k → j ≠ k →
      (∃ ai, ∀ v, parity v = par → dirOf (σ i) v = ai) →
      (∃ aj, ∀ v, parity v = par → dirOf (σ j) v = aj) → False := by
    intro par i j k hij hik hjk ⟨ai, hi⟩ ⟨aj, hj⟩
    -- Pick a witness vertex of parity `par` to see `ai ≠ aj`.
    let wpar : Vertex 2 := fun t => if t = 0 then par else 0
    have hwpar : parity wpar = par := by simp [parity, wpar]
    have haij : ai ≠ aj := by
      intro heq
      have h1 : dirOf (σ i) wpar = dirOf (σ j) wpar := by rw [hi wpar hwpar, hj wpar hwpar, heq]
      exact hij (hdir_inj wpar h1)
    set ak := third ai aj
    -- The third cycle `k` MUST be constant with value `ak` on parity `par`.
    have hk : ∀ v, parity v = par → dirOf (σ k) v = ak := by
      intro v hv
      have hki : dirOf (σ k) v ≠ ai := by
        rw [← hi v hv]; exact fun heq => hik (hdir_inj v heq).symm
      have hkj : dirOf (σ k) v ≠ aj := by
        rw [← hj v hv]; exact fun heq => hjk (hdir_inj v heq).symm
      rcases fin3_trichotomy haij (dirOf (σ k) v) with h1 | h2 | h3
      · exact (hki h1).elim
      · exact (hkj h2).elim
      · exact h3
    -- On any vertex `v` of parity `par + 1`, the three outgoing directions form a derangement
    -- of `{ai, aj, ak}`, so `dir (σ i) v = aj ↔ dir (σ j) v = ak`.
    have hderang : ∀ v, parity v = par + 1 →
        (dirOf (σ i) v = aj ↔ dirOf (σ j) v = ak) := by
      intro v hv
      have hdi_ne : dirOf (σ i) v ≠ ai := ham_other_parity_ne_a (hcyc i) hi hv
      have hdj_ne : dirOf (σ j) v ≠ aj := ham_other_parity_ne_a (hcyc j) hj hv
      have hdk_ne : dirOf (σ k) v ≠ ak := ham_other_parity_ne_a (hcyc k) hk hv
      have hdi_ne_dj : dirOf (σ i) v ≠ dirOf (σ j) v := fun heq => hij (hdir_inj v heq)
      have hdi_ne_dk : dirOf (σ i) v ≠ dirOf (σ k) v := fun heq => hik (hdir_inj v heq)
      have hdj_ne_dk : dirOf (σ j) v ≠ dirOf (σ k) v := fun heq => hjk (hdir_inj v heq)
      constructor
      · intro hdi
        rcases fin3_trichotomy haij (dirOf (σ j) v) with h1 | h2 | h3
        · rcases fin3_trichotomy haij (dirOf (σ k) v) with hk1 | hk2 | hk3
          · exact (hdj_ne_dk (h1.trans hk1.symm)).elim
          · exact (hdi_ne_dk (hdi.trans hk2.symm)).elim
          · exact (hdk_ne hk3).elim
        · exact (hdj_ne h2).elim
        · exact h3
      · intro hdj
        rcases fin3_trichotomy haij (dirOf (σ i) v) with h1 | h2 | h3
        · exact (hdi_ne h1).elim
        · exact h2
        · exact (hdi_ne_dj (h3.trans hdj.symm)).elim
    -- Construct two vertices `u, w` of parity `par + 1` agreeing at `ai` and differing at `aj`.
    let u : Vertex 2 := fun t => if t = aj then par + 1 else 0
    let w : Vertex 2 := bumpAt ak (bumpAt aj u)
    have haki : ak ≠ ai := third_ne_left haij
    have hakj : ak ≠ aj := third_ne_right haij
    have hu_par : parity u = par + 1 := by
      fin_cases aj <;> simp [parity, u]
    have hw_par : parity w = par + 1 := by
      rw [parity_bumpAt, parity_bumpAt, hu_par, zmod2_add_one_add_one]
    have h_eq_ai : u ai = w ai := by
      simp only [w, bumpAt_apply_of_ne haki, bumpAt_apply_of_ne haij.symm]
    have h_ne_aj : u aj ≠ w aj := by
      simp only [w, bumpAt_apply_of_ne hakj, bumpAt_apply_self]
      exact (zmod2_ne_add_one (u aj)).symm
    have hdi_eq : dirOf (σ i) u = dirOf (σ i) w :=
      (ham_cycle_other_parity_eq_iff (hcyc i) hi hu_par hw_par).mp h_eq_ai
    have hdj_ne : dirOf (σ j) u ≠ dirOf (σ j) w := by
      intro heq
      exact h_ne_aj ((ham_cycle_other_parity_eq_iff (hcyc j) hj hu_par hw_par).mpr heq)
    -- Contradiction from the derangement equivalence at `u` and `w`!
    have hdj_u_ne : dirOf (σ j) u ≠ aj := ham_other_parity_ne_a (hcyc j) hj hu_par
    have hdj_w_ne : dirOf (σ j) w ≠ aj := ham_other_parity_ne_a (hcyc j) hj hw_par
    rcases fin3_trichotomy haij (dirOf (σ j) u) with hu1 | hu2 | hu3
    · rcases fin3_trichotomy haij (dirOf (σ j) w) with hw1 | hw2 | hw3
      · exact hdj_ne (hu1.trans hw1.symm)
      · exact hdj_w_ne hw2
      · have hdi_w : dirOf (σ i) w = aj := (hderang w hw_par).mpr hw3
        have hdi_u : dirOf (σ i) u = aj := hdi_eq.trans hdi_w
        have hdj_u_ak : dirOf (σ j) u = ak := (hderang u hu_par).mp hdi_u
        exact haki (hdj_u_ak.symm.trans hu1)
    · exact hdj_u_ne hu2
    · have hdi_u : dirOf (σ i) u = aj := (hderang u hu_par).mpr hu3
      have hdi_w : dirOf (σ i) w = aj := hdi_eq.symm.trans hdi_u
      have hdj_w_ak : dirOf (σ j) w = ak := (hderang w hw_par).mp hdi_w
      exact hdj_ne (hu3.trans hdj_w_ak.symm)
  -- Pigeonhole on `p0, p1, p2 : ZMod 2`: at least two are equal!
  by_cases h01 : p0 = p1
  · exact hcontra_of_two p0 0 1 2 (by norm_num) (by norm_num) (by norm_num)
      ⟨a0, hc0⟩ ⟨a1, fun v hv => hc1 v (hv.trans h01)⟩
  · by_cases h02 : p0 = p2
    · exact hcontra_of_two p0 0 2 1 (by norm_num) (by norm_num) (by norm_num)
        ⟨a0, hc0⟩ ⟨a2, fun v hv => hc2 v (hv.trans h02)⟩
    · have h12 : p1 = p2 := by
        fin_cases p0 <;> fin_cases p1 <;> fin_cases p2 <;>
          first | rfl | exact absurd rfl h01 | exact absurd rfl h02
      exact hcontra_of_two p1 1 2 0 (by norm_num) (by norm_num) (by norm_num)
        ⟨a1, hc1⟩ ⟨a2, fun v hv => hc2 v (hv.trans h12)⟩

end PegBoard129_ClaudesCyclesM2Impossibility

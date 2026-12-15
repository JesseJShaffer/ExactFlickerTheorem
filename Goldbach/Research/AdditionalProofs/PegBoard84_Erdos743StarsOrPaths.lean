import Mathlib.Combinatorics.SimpleGraph.Acyclic

set_option autoImplicit false

/-!
# Peg Board Point #87 — Erdős Problem 743 (Gyárfás–Lehel Stars-or-Paths Tree Packing)

Unconditional Lean 4.36 proof of `Erdos743.erdos_743.variants.stars_or_paths` from
`FormalConjectures/ErdosProblems/743.lean`:

  `theorem erdos_743.variants.stars_or_paths (n : ℕ) (T : (k : ℕ) → SimpleGraph (Fin k))`
  `    (hT : ∀ k ∈ Set.Icc 2 n, (T k).IsTree ∧`
  `      ((∃ c : Fin k, T k = starGraph c) ∨ Nonempty (T k ≃g pathGraph k))) :`
  `    IsPacking n (Set.Icc 2 n) T`

Note on `SimpleGraph.starGraph`: `Mathlib/Combinatorics/SimpleGraph/Star.olean` in the read-only
`.lake` cache has an older toolchain header, so `SimpleGraph.starGraph` is defined verbatim from
`Mathlib/Combinatorics/SimpleGraph/Star.lean:36` (`def starGraph {V : Type*} (r : V) : SimpleGraph V := .fromRel fun v _ => v = r`),
while `SimpleGraph.IsTree` and `SimpleGraph.pathGraph` are imported directly via `Acyclic`.

Proof outline (Gyárfás–Lehel 1978 `stateL ↔ stateR` anti-diagonal state machine):
1. Maintain the unused subgraph `unusedGraph n L R A B` on `Fin n` consisting of all edges `{x, y}`
   with `L ≤ x, y ≤ R` and `x + y < A ∨ B ≤ x + y`, satisfying the invariant `ValidState`:
   `R < n`, `L + m + p = R + 1`, and either `side = false` (`stateL`: `A + p = L + R + 1`,
   `B = L + R + 1 + p`, hence `A = 2 * L + m`) or `side = true` (`stateR`: `A + p = L + R`,
   `B = L + R + p`, hence `B + m = 2 * R + 1`).
2. Starting from `(false, 0, n - 1, n, n, 0)` at `m = n`, pack `T m` at each step `m ≥ 2` and flip
   `side ↦ !side` with `m ↦ m - 1`:
   - `stateL` + Star: map center to `L`, leaves to `{L+1, ..., L+m-1}` (sums `< A`), advance `L ↦ L + 1`.
   - `stateL` + Path: zigzag `2q ↦ L + m - 1 - q`, `2q + 1 ↦ L + q` (sums `A - 1, A - 2`), advance `A ↦ A - 2`, `p ↦ p + 1`.
   - `stateR` + Star: map center to `R`, leaves to `{R+1-m, ..., R-1}` (sums `≥ B`), advance `R ↦ R - 1`.
   - `stateR` + Path: zigzag `2q ↦ R + 1 - m + q`, `2q + 1 ↦ R - q` (sums `B, B + 1`), advance `B ↦ B + 2`, `p ↦ p + 1`.
3. Induction on `m` yields an edge-disjoint packing of `T 2, ..., T n` into `K_n`.
-/

namespace SimpleGraph

/-- The star graph on `V` centered at `r`: every non-center vertex is adjacent to `r`.
Verbatim definition from `Mathlib/Combinatorics/SimpleGraph/Star.lean:36`. -/
def starGraph {V : Type*} (r : V) : SimpleGraph V :=
  .fromRel fun v _ => v = r

end SimpleGraph

open SimpleGraph

namespace Erdos743

/-- `IsPacking n S T` says that the graphs `T k`, for `k ∈ S`, pack into the complete graph
$K_n$ on `Fin n`. -/
def IsPacking (n : ℕ) (S : Set ℕ) (T : (k : ℕ) → SimpleGraph (Fin k)) : Prop :=
  ∃ f : (k : S) → Fin k → Fin n, (∀ k : S, Function.Injective (f k)) ∧
    ∀ k l : S, (k : ℕ) < (l : ℕ) →
      Disjoint ((T k).map (f k)).edgeSet ((T l).map (f l)).edgeSet

section GyarfasLehel

private lemma starGraph_adj_iff {V : Type*} {r x y : V} :
    (starGraph r).Adj x y ↔ x ≠ y ∧ (x = r ∨ y = r) := by
  simp [starGraph, SimpleGraph.fromRel]

private def unusedEdge {n : ℕ} (L R A B : ℕ) (x y : Fin n) : Prop :=
  x ≠ y ∧ L ≤ x.val ∧ x.val ≤ R ∧ L ≤ y.val ∧ y.val ≤ R ∧
    (x.val + y.val < A ∨ B ≤ x.val + y.val)

private def unusedGraph (n L R A B : ℕ) : SimpleGraph (Fin n) where
  Adj := unusedEdge L R A B
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2.2.1, h.2.2.2.2.1, h.2.1, h.2.2.1, by
    rw [Nat.add_comm]; exact h.2.2.2.2.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma edgeSet_map_subset_unused {n k L R A B : ℕ} {G : SimpleGraph (Fin k)}
    {f : Fin k → Fin n} (h : ∀ u v : Fin k, G.Adj u v → unusedEdge L R A B (f u) (f v)) :
    (G.map f).edgeSet ⊆ (unusedGraph n L R A B).edgeSet := by
  intro e he
  induction e using Sym2.ind with
  | _ x y =>
    rcases he with ⟨_, u, v, huv, rfl, rfl⟩
    exact h u v huv

private lemma edgeSet_map_disjoint_unused {n k L R A B : ℕ} {G : SimpleGraph (Fin k)}
    {f : Fin k → Fin n} (h : ∀ u v : Fin k, G.Adj u v → ¬ unusedEdge L R A B (f u) (f v)) :
    Disjoint (G.map f).edgeSet (unusedGraph n L R A B).edgeSet := by
  rw [Set.disjoint_left]
  intro e he1 he2
  induction e using Sym2.ind with
  | _ x y =>
    rcases he1 with ⟨_, u, v, huv, rfl, rfl⟩
    exact h u v huv he2

private lemma unused_edgeSet_mono {n L₁ R₁ A₁ B₁ L₂ R₂ A₂ B₂ : ℕ}
    (h : ∀ x y : Fin n, unusedEdge L₁ R₁ A₁ B₁ x y → unusedEdge L₂ R₂ A₂ B₂ x y) :
    (unusedGraph n L₁ R₁ A₁ B₁).edgeSet ⊆ (unusedGraph n L₂ R₂ A₂ B₂).edgeSet := by
  intro e he
  induction e using Sym2.ind with
  | _ x y => exact h x y he

private structure ValidState (n : ℕ) (side : Bool) (L R A B m p : ℕ) : Prop where
  hRn : R < n
  hsum : L + m + p = R + 1
  hA : if side = false then A + p = L + R + 1 else A + p = L + R
  hB : if side = false then B = L + R + 1 + p else B = L + R + p

private lemma validState_A_eq_left {n L R A B m p : ℕ}
    (hs : ValidState n false L R A B m p) : A = 2 * L + m := by
  have h1 : A + p = L + R + 1 := by simpa using hs.hA
  have h2 : L + R + 1 = 2 * L + m + p := by
    calc L + R + 1 = L + (R + 1) := Nat.add_assoc _ _ _
      _ = L + (L + m + p) := by rw [← hs.hsum]
      _ = (L + L + m) + p := by simp [Nat.add_assoc]
      _ = 2 * L + m + p := by rw [Nat.two_mul]
  exact Nat.add_right_cancel (h1.trans h2)

private lemma validState_B_add_eq_right {n L R A B m p : ℕ}
    (hs : ValidState n true L R A B m p) : B + m = 2 * R + 1 := by
  have h1 : B = L + R + p := by simpa using hs.hB
  calc B + m = (L + R + p) + m := by rw [h1]
    _ = (L + m + p) + R := by
        rw [Nat.add_assoc L R p, Nat.add_comm R p, ← Nat.add_assoc L p R,
          Nat.add_right_comm (L + p) R m, Nat.add_right_comm L p m]
    _ = (R + 1) + R := by rw [hs.hsum]
    _ = 2 * R + 1 := by rw [Nat.add_right_comm, Nat.two_mul]

private lemma validState_A_le_B {n : ℕ} {side : Bool} {L R A B m p : ℕ}
    (hs : ValidState n side L R A B m p) : A ≤ B := by
  cases side with
  | false =>
    have hA : A + p = L + R + 1 := by simpa using hs.hA
    have hB : B = L + R + 1 + p := by simpa using hs.hB
    rw [hB, ← hA]; exact Nat.le_trans (Nat.le_add_right A p) (Nat.le_add_right _ p)
  | true =>
    have hA : A + p = L + R := by simpa using hs.hA
    have hB : B = L + R + p := by simpa using hs.hB
    rw [hB, ← hA]; exact Nat.le_trans (Nat.le_add_right A p) (Nat.le_add_right _ p)

private lemma validState_L_add_m_le {n : ℕ} {side : Bool} {L R A B m p : ℕ}
    (hs : ValidState n side L R A B m p) : L + m ≤ R + 1 :=
  hs.hsum ▸ Nat.le_add_right (L + m) p

private lemma div2_even_odd_bound {m q₁ q₂ : ℕ} (h1 : 2 * q₁ < m) (h2 : 2 * q₂ + 1 < m) :
    q₁ + q₂ + 1 < m := by
  have hle1 : 2 * q₁ + 1 ≤ m := Nat.succ_le_of_lt h1
  have hle2 : 2 * q₂ + 2 ≤ m := Nat.succ_le_of_lt h2
  have hsum : 2 * (q₁ + q₂ + 1) + 1 ≤ 2 * m := by
    have : (2 * q₁ + 1) + (2 * q₂ + 2) ≤ m + m := Nat.add_le_add hle1 hle2
    have hL : (2 * q₁ + 1) + (2 * q₂ + 2) = 2 * (q₁ + q₂ + 1) + 1 := by
      simp [Nat.mul_add, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
    rw [hL, ← Nat.two_mul] at this
    exact this
  have hlt2 : 2 * (q₁ + q₂ + 1) < 2 * m := Nat.lt_of_succ_le hsum
  exact Nat.lt_of_mul_lt_mul_left hlt2

private lemma mod2_cases (t : ℕ) : t % 2 = 0 ∨ t % 2 = 1 := by
  have hlt : t % 2 < 2 := Nat.mod_lt t (by simp)
  match h : t % 2, hlt with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr rfl

private lemma even_div2_eq {t : ℕ} (h : t % 2 = 0) : 2 * (t / 2) = t := by
  have := Nat.div_add_mod t 2
  rw [h, Nat.add_zero] at this
  exact this

private lemma odd_div2_eq {t : ℕ} (h : t % 2 = 1) : 2 * (t / 2) + 1 = t := by
  have := Nat.div_add_mod t 2
  rw [h] at this
  exact this

private lemma succ_even_div2 {t : ℕ} (h : t % 2 = 0) :
    (t + 1) % 2 = 1 ∧ (t + 1) / 2 = t / 2 := by
  have h1 : (t + 1) % 2 = 1 := by rw [Nat.add_mod, h]
  have h2 : 2 * ((t + 1) / 2) + 1 = 2 * (t / 2) + 1 := by
    rw [odd_div2_eq h1, even_div2_eq h]
  exact ⟨h1, Nat.eq_of_mul_eq_mul_left (by simp) (Nat.add_right_cancel h2)⟩

private lemma succ_odd_div2 {t : ℕ} (h : t % 2 = 1) :
    (t + 1) % 2 = 0 ∧ (t + 1) / 2 = t / 2 + 1 := by
  have h1 : (t + 1) % 2 = 0 := by rw [Nat.add_mod, h]
  have h2 : 2 * ((t + 1) / 2) = 2 * (t / 2 + 1) := by
    rw [even_div2_eq h1, Nat.mul_add, Nat.mul_one]
    conv_lhs => rw [← odd_div2_eq h]
  exact ⟨h1, Nat.eq_of_mul_eq_mul_left (by simp) h2⟩

private lemma pack_one_step {n m L R A B p : ℕ} {side : Bool} {G : SimpleGraph (Fin m)}
    (hm : 2 ≤ m) (hs : ValidState n side L R A B m p)
    (hG : (∃ c : Fin m, G = starGraph c) ∨ Nonempty (G ≃g pathGraph m)) :
    ∃ (f : Fin m → Fin n) (L' R' A' B' p' : ℕ),
      Function.Injective f ∧
      ValidState n (!side) L' R' A' B' (m - 1) p' ∧
      (G.map f).edgeSet ⊆ (unusedGraph n L R A B).edgeSet ∧
      (unusedGraph n L' R' A' B').edgeSet ⊆ (unusedGraph n L R A B).edgeSet ∧
      Disjoint (G.map f).edgeSet (unusedGraph n L' R' A' B').edgeSet := by
  have hLmR : L + m ≤ R + 1 := validState_L_add_m_le hs
  have hm1 : 1 ≤ m := Nat.le_trans (by simp) hm
  have hAB : A ≤ B := validState_A_le_B hs
  cases side with
  | false =>
    have hAeq : A = 2 * L + m := validState_A_eq_left hs
    have hA_orig : A + p = L + R + 1 := by simpa using hs.hA
    have hB_orig : B = L + R + 1 + p := by simpa using hs.hB
    rcases hG with ⟨c, rfl⟩ | ⟨⟨iso⟩⟩
    · -- stateL + Star
      let sw : Equiv.Perm (Fin m) := Equiv.swap c ⟨0, hm1⟩
      let f : Fin m → Fin n := fun v =>
        ⟨L + (sw v).val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left (sw v).isLt L)
          (Nat.le_trans hLmR (Nat.succ_le_of_lt hs.hRn))⟩
      have hfinj : Function.Injective f := fun u v huv =>
        sw.injective (Fin.ext (Nat.add_left_cancel (congrArg Fin.val huv)))
      have hf_edge : ∀ u v : Fin m, (starGraph c).Adj u v →
          unusedEdge L R A B (f u) (f v) ∧ ¬ unusedEdge (L + 1) R A B (f u) (f v) := by
        intro u v huv
        rw [starGraph_adj_iff] at huv
        have hne : f u ≠ f v := fun h => huv.1 (hfinj h)
        have hlu : L ≤ (f u).val := Nat.le_add_right L _
        have hlv : L ≤ (f v).val := Nat.le_add_right L _
        have hru : (f u).val ≤ R := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (sw u).isLt L) hLmR)
        have hrv : (f v).val ≤ R := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (sw v).isLt L) hLmR)
        have hfc : (f c).val = L := by
          change L + (Equiv.swap c ⟨0, hm1⟩ c).val = L
          rw [Equiv.swap_apply_left]; exact Nat.add_zero L
        rcases huv.2 with rfl | rfl
        · have hsumlt : (f u).val + (f v).val < A := by
            rw [hfc, hAeq, Nat.two_mul, Nat.add_assoc]
            exact Nat.add_lt_add_left (Nat.add_lt_add_left (sw v).isLt L) L
          exact ⟨⟨hne, hlu, hru, hlv, hrv, Or.inl hsumlt⟩,
            fun h => Nat.not_lt.mpr h.2.1 (hfc ▸ Nat.lt_succ_self L)⟩
        · have hsumlt : (f u).val + (f v).val < A := by
            rw [Nat.add_comm (f u).val (f v).val, hfc, hAeq, Nat.two_mul, Nat.add_assoc]
            exact Nat.add_lt_add_left (Nat.add_lt_add_left (sw u).isLt L) L
          exact ⟨⟨hne, hlu, hru, hlv, hrv, Or.inl hsumlt⟩,
            fun h => Nat.not_lt.mpr h.2.2.2.1 (hfc ▸ Nat.lt_succ_self L)⟩
      refine ⟨f, L + 1, R, A, B, p, hfinj, ?_,
        edgeSet_map_subset_unused (fun u v h => (hf_edge u v h).1),
        unused_edgeSet_mono (fun _ _ h => ⟨h.1, Nat.le_trans (Nat.le_succ L) h.2.1, h.2.2.1,
          Nat.le_trans (Nat.le_succ L) h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩),
        edgeSet_map_disjoint_unused (fun u v h => (hf_edge u v h).2)⟩
      refine ⟨hs.hRn, ?_, ?_, ?_⟩
      · calc (L + 1) + (m - 1) + p = L + (1 + (m - 1)) + p := by rw [Nat.add_assoc L 1 (m - 1)]
          _ = L + m + p := by rw [Nat.add_comm 1 (m - 1), Nat.sub_add_cancel hm1]
          _ = R + 1 := hs.hsum
      · simp only [Bool.not_false, Bool.true_eq_false, ↓reduceIte]
        rw [hA_orig, Nat.add_right_comm]
      · simp only [Bool.not_false, Bool.true_eq_false, ↓reduceIte]
        rw [hB_orig, Nat.add_right_comm L 1 R]
    · -- stateL + Path
      let zval : Fin m → ℕ := fun t =>
        if t.val % 2 = 0 then L + m - 1 - t.val / 2 else L + t.val / 2
      have hz_bounds : ∀ t : Fin m, L ≤ zval t ∧ zval t ≤ R := by
        intro t
        unfold zval
        split_ifs with hev
        · have hq : t.val / 2 < m := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) t.isLt
          have hq1 : t.val / 2 ≤ m - 1 := Nat.le_sub_one_of_lt hq
          have h1 : L ≤ L + m - 1 - t.val / 2 := by
            have : L + m - 1 = L + (m - 1) := Nat.add_sub_assoc hm1 L
            rw [this, Nat.add_sub_assoc hq1 L]
            exact Nat.le_add_right L _
          have h2 : L + m - 1 - t.val / 2 ≤ R :=
            Nat.le_trans (Nat.sub_le _ _) (Nat.sub_le_of_le_add (Nat.add_comm 1 R ▸ hLmR))
          exact ⟨h1, h2⟩
        · have hq : t.val / 2 < m := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) t.isLt
          exact ⟨Nat.le_add_right L _, Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hq L) hLmR)⟩
      let z : Fin m → Fin n := fun t => ⟨zval t, Nat.lt_of_le_of_lt (hz_bounds t).2 hs.hRn⟩
      have hzinj : Function.Injective z := by
        intro t₁ t₂ heq
        have hv : zval t₁ = zval t₂ := congrArg Fin.val heq
        have heven_odd_ne : ∀ a b : Fin m, a.val % 2 = 0 → b.val % 2 = 1 →
            L + m - 1 - a.val / 2 ≠ L + b.val / 2 := by
          intro a b ha hb hsame
          have hlt := div2_even_odd_bound (even_div2_eq ha ▸ a.isLt) (odd_div2_eq hb ▸ b.isLt)
          have hle1 : a.val / 2 ≤ m - 1 := Nat.le_sub_one_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) a.isLt)
          have hsub : L + m - 1 - a.val / 2 = L + (m - 1 - a.val / 2) := by
            rw [Nat.add_sub_assoc hm1 L, Nat.add_sub_assoc hle1 L]
          rw [hsub] at hsame
          have h1 : m - 1 - a.val / 2 = b.val / 2 := Nat.add_left_cancel hsame
          have h2 : a.val / 2 + b.val / 2 + 1 = m := by
            rw [← h1, Nat.add_comm (a.val / 2), Nat.sub_add_cancel hle1, Nat.sub_add_cancel hm1]
          exact Nat.ne_of_lt hlt h2
        rcases mod2_cases t₁.val with h1 | h1 <;> rcases mod2_cases t₂.val with h2 | h2
        · unfold zval at hv; simp only [h1, h2, ↓reduceIte] at hv
          have ha1 : t₁.val / 2 ≤ m - 1 := Nat.le_sub_one_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) t₁.isLt)
          have ha2 : t₂.val / 2 ≤ m - 1 := Nat.le_sub_one_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) t₂.isLt)
          rw [Nat.add_sub_assoc hm1 L, Nat.add_sub_assoc ha1 L, Nat.add_sub_assoc ha2 L] at hv
          have hsub := Nat.add_left_cancel hv
          have hdiv : t₁.val / 2 = t₂.val / 2 := by
            have := congrArg (· + t₁.val / 2) hsub
            rw [Nat.sub_add_cancel ha1] at this
            have h3 := congrArg (· + t₂.val / 2) this
            rw [Nat.add_right_comm, Nat.sub_add_cancel ha2] at h3
            exact (Nat.add_left_cancel h3).symm
          exact Fin.ext (by rw [← even_div2_eq h1, ← even_div2_eq h2, hdiv])
        · unfold zval at hv; simp only [h1, h2, Nat.one_ne_zero, ↓reduceIte] at hv
          exact False.elim (heven_odd_ne t₁ t₂ h1 h2 hv)
        · unfold zval at hv; simp only [h1, h2, Nat.one_ne_zero, ↓reduceIte] at hv
          exact False.elim (heven_odd_ne t₂ t₁ h2 h1 hv.symm)
        · unfold zval at hv; simp only [h1, h2, Nat.one_ne_zero, ↓reduceIte] at hv
          have hdiv := Nat.add_left_cancel hv
          exact Fin.ext (by rw [← odd_div2_eq h1, ← odd_div2_eq h2, hdiv])
      let f : Fin m → Fin n := fun v => z (iso v)
      have hfinj : Function.Injective f := hzinj.comp iso.injective
      have hA2 : 2 ≤ A := hAeq ▸ Nat.le_trans hm (Nat.le_add_left m (2 * L))
      have hz_adj_sum : ∀ t₁ t₂ : Fin m, t₁.val + 1 = t₂.val →
          zval t₁ + zval t₂ = A - 1 ∨ zval t₁ + zval t₂ = A - 2 := by
        intro t₁ t₂ hstep
        rcases mod2_cases t₁.val with hev | hod
        · obtain ⟨h2m, h2d⟩ := succ_even_div2 hev
          have h2m' : t₂.val % 2 = 1 := hstep ▸ h2m
          have h2d' : t₂.val / 2 = t₁.val / 2 := hstep ▸ h2d
          left
          unfold zval; simp only [hev, h2m', Nat.one_ne_zero, ↓reduceIte, h2d']
          have hle : t₁.val / 2 ≤ L + m - 1 :=
            Nat.le_trans (Nat.le_sub_one_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) t₁.isLt))
              (by rw [Nat.add_sub_assoc hm1 L]; exact Nat.le_add_left _ L)
          calc (L + m - 1 - t₁.val / 2) + (L + t₁.val / 2)
              = (L + m - 1 - t₁.val / 2 + t₁.val / 2) + L := by
                  rw [Nat.add_comm L (t₁.val / 2), ← Nat.add_assoc]
            _ = (L + m - 1) + L := by rw [Nat.sub_add_cancel hle]
            _ = A - 1 := by
                rw [Nat.add_sub_assoc hm1 L, Nat.add_right_comm, ← Nat.two_mul,
                  ← Nat.add_sub_assoc hm1 (2 * L), hAeq]
        · obtain ⟨h2m, h2d⟩ := succ_odd_div2 hod
          have h2m' : t₂.val % 2 = 0 := hstep ▸ h2m
          have h2d' : t₂.val / 2 = t₁.val / 2 + 1 := hstep ▸ h2d
          right
          unfold zval; simp only [hod, h2m', Nat.one_ne_zero, ↓reduceIte, h2d']
          have hq : t₁.val / 2 + 1 < m := h2d' ▸ Nat.lt_of_le_of_lt (Nat.div_le_self _ _) t₂.isLt
          have hle : t₁.val / 2 + 1 ≤ L + m - 1 :=
            Nat.le_trans (Nat.le_sub_one_of_lt hq)
              (by rw [Nat.add_sub_assoc hm1 L]; exact Nat.le_add_left _ L)
          have hsub : (L + m - 1) - (t₁.val / 2 + 1) = (L + m - 2) - t₁.val / 2 := by
            rw [Nat.sub_sub, Nat.add_comm (t₁.val / 2) 1, ← Nat.add_assoc,
              show (1 : ℕ) + 1 = 2 from rfl, ← Nat.sub_sub]
          have hle2 : t₁.val / 2 ≤ L + m - 2 := by
            have : t₁.val / 2 + 1 ≤ L + m - 1 := hle
            exact Nat.le_of_add_le_add_right (b := 1) (by
              have h2 : L + m - 2 + 1 = L + m - 1 := by
                apply Nat.add_right_cancel (m := 1)
                rw [Nat.add_assoc, Nat.sub_add_cancel (Nat.le_trans hm (Nat.le_add_left m L)),
                  Nat.sub_add_cancel (Nat.le_trans hm1 (Nat.le_add_left m L))]
              rwa [h2])
          rw [hsub]
          calc (L + t₁.val / 2) + (L + m - 2 - t₁.val / 2)
              = L + (L + m - 2 - t₁.val / 2 + t₁.val / 2) := by
                  rw [Nat.add_assoc, Nat.add_comm (t₁.val / 2)]
            _ = L + (L + m - 2) := by rw [Nat.sub_add_cancel hle2]
            _ = A - 2 := by
                rw [Nat.add_sub_assoc hm L, ← Nat.add_assoc, ← Nat.two_mul,
                  ← Nat.add_sub_assoc hm (2 * L), hAeq]
      have hf_edge : ∀ u v : Fin m, G.Adj u v →
          unusedEdge L R A B (f u) (f v) ∧ ¬ unusedEdge L R (A - 2) B (f u) (f v) := by
        intro u v huv
        have hp : (pathGraph m).Adj (iso u) (iso v) := iso.map_rel_iff.mpr huv
        rw [pathGraph_adj] at hp
        have hsum : (f u).val + (f v).val = A - 1 ∨ (f u).val + (f v).val = A - 2 := by
          rcases hp with h1 | h1
          · exact hz_adj_sum (iso u) (iso v) h1
          · rw [Nat.add_comm]; exact hz_adj_sum (iso v) (iso u) h1
        have hltA : (f u).val + (f v).val < A := by
          rcases hsum with hs1 | hs2
          · rw [hs1]; exact Nat.sub_lt (Nat.lt_of_lt_of_le (by simp) hA2) Nat.zero_lt_one
          · rw [hs2]; exact Nat.sub_lt (Nat.lt_of_lt_of_le (by simp) hA2) (by simp)
        have hgeA2 : A - 2 ≤ (f u).val + (f v).val := by
          rcases hsum with hs1 | hs2
          · rw [hs1]; exact Nat.sub_le_sub_left (by simp) A
          · rw [hs2]
        have hne : f u ≠ f v := fun h => G.loopless.irrefl _ (hfinj h ▸ huv)
        refine ⟨⟨hne, (hz_bounds (iso u)).1, (hz_bounds (iso u)).2,
          (hz_bounds (iso v)).1, (hz_bounds (iso v)).2, Or.inl hltA⟩, ?_⟩
        intro hbad
        rcases hbad.2.2.2.2.2 with hlt2 | hgeB
        · exact Nat.not_lt.mpr hgeA2 hlt2
        · exact Nat.not_lt.mpr (Nat.le_trans hAB hgeB) hltA
      refine ⟨f, L, R, A - 2, B, p + 1, hfinj, ?_,
        edgeSet_map_subset_unused (fun u v h => (hf_edge u v h).1),
        unused_edgeSet_mono (fun _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
          h.2.2.2.2.2.imp (fun hl => Nat.lt_of_lt_of_le hl (Nat.sub_le A 2)) id⟩),
        edgeSet_map_disjoint_unused (fun u v h => (hf_edge u v h).2)⟩
      refine ⟨hs.hRn, ?_, ?_, ?_⟩
      · calc L + (m - 1) + (p + 1) = L + ((m - 1) + 1) + p := by
              rw [Nat.add_assoc L (m - 1) (p + 1), Nat.add_comm p 1, ← Nat.add_assoc (m - 1) 1 p,
                ← Nat.add_assoc L _ p]
          _ = L + m + p := by rw [Nat.sub_add_cancel hm1]
          _ = R + 1 := hs.hsum
      · simp only [Bool.not_false, Bool.true_eq_false, ↓reduceIte]
        apply Nat.add_right_cancel (m := 1)
        calc (A - 2) + (p + 1) + 1 = (A - 2) + 2 + p := by
              rw [Nat.add_assoc (A - 2) (p + 1) 1, Nat.add_assoc p 1 1, show (1 : ℕ) + 1 = 2 from rfl,
                Nat.add_comm p 2, ← Nat.add_assoc]
          _ = A + p := by rw [Nat.sub_add_cancel hA2]
          _ = L + R + 1 := hA_orig
      · simp only [Bool.not_false, Bool.true_eq_false, ↓reduceIte]
        rw [hB_orig, Nat.add_assoc (L + R) 1 p, Nat.add_comm 1 p]
  | true =>
    have hBeq : B + m = 2 * R + 1 := validState_B_add_eq_right hs
    have hA_orig : A + p = L + R := by simpa using hs.hA
    have hB_orig : B = L + R + p := by simpa using hs.hB
    have hR1 : 1 ≤ R := by
      have : 2 ≤ R + 1 := Nat.le_trans hm (Nat.le_trans (Nat.le_add_left m L) hLmR)
      exact Nat.le_of_succ_le_succ this
    have hmR1 : m ≤ R + 1 := Nat.le_trans (Nat.le_add_left m L) hLmR
    rcases hG with ⟨c, rfl⟩ | ⟨⟨iso⟩⟩
    · -- stateR + Star
      let sw : Equiv.Perm (Fin m) := Equiv.swap c ⟨0, hm1⟩
      let f : Fin m → Fin n := fun v =>
        ⟨R - (sw v).val, Nat.lt_of_le_of_lt (Nat.sub_le R _) hs.hRn⟩
      have hsw_le_R : ∀ v : Fin m, (sw v).val ≤ R := fun v =>
        Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (sw v).isLt hmR1)
      have hfinj : Function.Injective f := by
        intro u v huv
        have hv : R - (sw u).val = R - (sw v).val := congrArg Fin.val huv
        have h1 := congrArg (· + (sw u).val) hv
        rw [Nat.sub_add_cancel (hsw_le_R u)] at h1
        have h2 := congrArg (· + (sw v).val) h1
        rw [Nat.add_right_comm, Nat.sub_add_cancel (hsw_le_R v)] at h2
        exact sw.injective (Fin.ext (Nat.add_left_cancel h2).symm)
      have hgeL : ∀ v : Fin m, L ≤ (f v).val := fun v => by
        change L ≤ R - (sw v).val
        have hlt : L + (sw v).val < R + 1 := Nat.lt_of_lt_of_le (Nat.add_lt_add_left (sw v).isLt L) hLmR
        have hle : L + (sw v).val ≤ R := Nat.le_of_lt_succ hlt
        exact Nat.le_sub_of_add_le hle
      have hf_edge : ∀ u v : Fin m, (starGraph c).Adj u v →
          unusedEdge L R A B (f u) (f v) ∧ ¬ unusedEdge L (R - 1) A B (f u) (f v) := by
        intro u v huv
        rw [starGraph_adj_iff] at huv
        have hne : f u ≠ f v := fun h => huv.1 (hfinj h)
        have hfc : (f c).val = R := by
          change R - (Equiv.swap c ⟨0, hm1⟩ c).val = R
          rw [Equiv.swap_apply_left]; exact Nat.sub_zero R
        have hsum_ge : ∀ w : Fin m, B ≤ (R - (sw w).val) + R := fun w => by
          apply Nat.le_of_add_le_add_right (b := (sw w).val)
          rw [Nat.add_right_comm, Nat.sub_add_cancel (hsw_le_R w), ← Nat.two_mul]
          have hlt : B + (sw w).val < 2 * R + 1 := hBeq ▸ Nat.add_lt_add_left (sw w).isLt B
          exact Nat.le_of_lt_succ hlt
        rcases huv.2 with rfl | rfl
        · have hgeB : B ≤ (f u).val + (f v).val := by
            rw [hfc, Nat.add_comm]; exact hsum_ge v
          exact ⟨⟨hne, hgeL u, Nat.sub_le R _, hgeL v, Nat.sub_le R _, Or.inr hgeB⟩,
            fun h => Nat.not_lt.mpr h.2.2.1 (by rw [hfc]; exact Nat.sub_lt hR1 Nat.zero_lt_one)⟩
        · have hgeB : B ≤ (f u).val + (f v).val := by
            rw [hfc]; exact hsum_ge u
          exact ⟨⟨hne, hgeL u, Nat.sub_le R _, hgeL v, Nat.sub_le R _, Or.inr hgeB⟩,
            fun h => Nat.not_lt.mpr h.2.2.2.2.1 (by rw [hfc]; exact Nat.sub_lt hR1 Nat.zero_lt_one)⟩
      refine ⟨f, L, R - 1, A, B, p, hfinj, ?_,
        edgeSet_map_subset_unused (fun u v h => (hf_edge u v h).1),
        unused_edgeSet_mono (fun _ _ h => ⟨h.1, h.2.1, Nat.le_trans h.2.2.1 (Nat.sub_le R 1),
          h.2.2.2.1, Nat.le_trans h.2.2.2.2.1 (Nat.sub_le R 1), h.2.2.2.2.2⟩),
        edgeSet_map_disjoint_unused (fun u v h => (hf_edge u v h).2)⟩
      refine ⟨Nat.lt_of_le_of_lt (Nat.sub_le R 1) hs.hRn, ?_, ?_, ?_⟩
      · apply Nat.add_right_cancel (m := 1)
        calc L + (m - 1) + p + 1 = L + ((m - 1) + 1) + p := by
              simp [Nat.add_left_comm, Nat.add_comm]
          _ = L + m + p := by rw [Nat.sub_add_cancel hm1]
          _ = R + 1 := hs.hsum
          _ = (R - 1 + 1) + 1 := by rw [Nat.sub_add_cancel hR1]
      · simp only [Bool.not_true, ↓reduceIte]
        rw [hA_orig, Nat.add_assoc, Nat.sub_add_cancel hR1]
      · simp only [Bool.not_true, ↓reduceIte]
        rw [hB_orig, Nat.add_assoc L (R - 1) 1, Nat.sub_add_cancel hR1]
    · -- stateR + Path
      let zval : Fin m → ℕ := fun t =>
        if t.val % 2 = 0 then R + 1 - m + t.val / 2 else R - t.val / 2
      have hL_le_base : L ≤ R + 1 - m := Nat.le_sub_of_add_le hLmR
      have hz_bounds : ∀ t : Fin m, L ≤ zval t ∧ zval t ≤ R := by
        intro t
        unfold zval
        split_ifs with hev
        · have hq : t.val / 2 < m := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) t.isLt
          have h1 : L ≤ R + 1 - m + t.val / 2 := Nat.le_trans hL_le_base (Nat.le_add_right _ _)
          have h2 : R + 1 - m + t.val / 2 ≤ R := by
            have hlt : R + 1 - m + t.val / 2 < R + 1 := by
              have : R + 1 - m + t.val / 2 < R + 1 - m + m := Nat.add_lt_add_left hq _
              rwa [Nat.sub_add_cancel hmR1] at this
            exact Nat.le_of_lt_succ hlt
          exact ⟨h1, h2⟩
        · have hq : t.val / 2 < m := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) t.isLt
          have h1 : L ≤ R - t.val / 2 := by
            have hlt : L + t.val / 2 < R + 1 := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hq L) hLmR
            exact Nat.le_sub_of_add_le (Nat.le_of_lt_succ hlt)
          exact ⟨h1, Nat.sub_le R _⟩
      let z : Fin m → Fin n := fun t => ⟨zval t, Nat.lt_of_le_of_lt (hz_bounds t).2 hs.hRn⟩
      have hzinj : Function.Injective z := by
        intro t₁ t₂ heq
        have hv : zval t₁ = zval t₂ := congrArg Fin.val heq
        have heven_odd_ne : ∀ a b : Fin m, a.val % 2 = 0 → b.val % 2 = 1 →
            R + 1 - m + a.val / 2 ≠ R - b.val / 2 := by
          intro a b ha hb hsame
          have hlt := div2_even_odd_bound (even_div2_eq ha ▸ a.isLt) (odd_div2_eq hb ▸ b.isLt)
          have hble : b.val / 2 ≤ R := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) b.isLt) hmR1)
          have h1 := congrArg (· + b.val / 2 + m) hsame
          rw [Nat.sub_add_cancel hble] at h1
          have hL : R + 1 - m + a.val / 2 + b.val / 2 + m = (R + 1) + (a.val / 2 + b.val / 2) := by
            calc R + 1 - m + a.val / 2 + b.val / 2 + m
                = (R + 1 - m + m) + (a.val / 2 + b.val / 2) := by
                    simp [Nat.add_assoc, Nat.add_comm]
              _ = (R + 1) + (a.val / 2 + b.val / 2) := by rw [Nat.sub_add_cancel hmR1]
          rw [hL] at h1
          have h2 : R + (a.val / 2 + b.val / 2 + 1) = R + m := by
            simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h1
          exact Nat.ne_of_lt hlt (Nat.add_left_cancel h2)
        rcases mod2_cases t₁.val with h1 | h1 <;> rcases mod2_cases t₂.val with h2 | h2
        · unfold zval at hv; simp only [h1, h2, ↓reduceIte] at hv
          exact Fin.ext (by rw [← even_div2_eq h1, ← even_div2_eq h2, Nat.add_left_cancel hv])
        · unfold zval at hv; simp only [h1, h2, Nat.one_ne_zero, ↓reduceIte] at hv
          exact False.elim (heven_odd_ne t₁ t₂ h1 h2 hv)
        · unfold zval at hv; simp only [h1, h2, Nat.one_ne_zero, ↓reduceIte] at hv
          exact False.elim (heven_odd_ne t₂ t₁ h2 h1 hv.symm)
        · unfold zval at hv; simp only [h1, h2, Nat.one_ne_zero, ↓reduceIte] at hv
          have ha1 : t₁.val / 2 ≤ R := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) t₁.isLt) hmR1)
          have ha2 : t₂.val / 2 ≤ R := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) t₂.isLt) hmR1)
          have h3 := congrArg (· + t₁.val / 2) hv
          rw [Nat.sub_add_cancel ha1] at h3
          have h4 := congrArg (· + t₂.val / 2) h3
          rw [Nat.add_right_comm, Nat.sub_add_cancel ha2] at h4
          exact Fin.ext (by rw [← odd_div2_eq h1, ← odd_div2_eq h2, (Nat.add_left_cancel h4).symm])
      let f : Fin m → Fin n := fun v => z (iso v)
      have hfinj : Function.Injective f := hzinj.comp iso.injective
      have hz_adj_sum : ∀ t₁ t₂ : Fin m, t₁.val + 1 = t₂.val →
          zval t₁ + zval t₂ = B ∨ zval t₁ + zval t₂ = B + 1 := by
        intro t₁ t₂ hstep
        rcases mod2_cases t₁.val with hev | hod
        · obtain ⟨h2m, h2d⟩ := succ_even_div2 hev
          have h2m' : t₂.val % 2 = 1 := hstep ▸ h2m
          have h2d' : t₂.val / 2 = t₁.val / 2 := hstep ▸ h2d
          left
          unfold zval; simp only [hev, h2m', Nat.one_ne_zero, ↓reduceIte, h2d']
          have hq : t₁.val / 2 ≤ R := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) t₁.isLt) hmR1)
          apply Nat.add_right_cancel (m := m)
          calc (R + 1 - m + t₁.val / 2) + (R - t₁.val / 2) + m
              = (R + 1 - m + m) + (R - t₁.val / 2 + t₁.val / 2) := by
                  simp [Nat.add_assoc, Nat.add_comm]
            _ = (R + 1) + R := by rw [Nat.sub_add_cancel hmR1, Nat.sub_add_cancel hq]
            _ = 2 * R + 1 := by rw [Nat.add_right_comm, Nat.two_mul]
            _ = B + m := hBeq.symm
        · obtain ⟨h2m, h2d⟩ := succ_odd_div2 hod
          have h2m' : t₂.val % 2 = 0 := hstep ▸ h2m
          have h2d' : t₂.val / 2 = t₁.val / 2 + 1 := hstep ▸ h2d
          right
          unfold zval; simp only [hod, h2m', Nat.one_ne_zero, ↓reduceIte, h2d']
          have hq : t₁.val / 2 ≤ R := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) t₁.isLt) hmR1)
          apply Nat.add_right_cancel (m := m)
          calc (R - t₁.val / 2) + (R + 1 - m + (t₁.val / 2 + 1)) + m
              = (R + 1 - m + m) + (R - t₁.val / 2 + t₁.val / 2) + 1 := by
                  simp [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
            _ = (R + 1) + R + 1 := by rw [Nat.sub_add_cancel hmR1, Nat.sub_add_cancel hq]
            _ = (2 * R + 1) + 1 := by rw [Nat.add_right_comm R 1 R, Nat.two_mul]
            _ = B + m + 1 := by rw [hBeq]
            _ = B + 1 + m := Nat.add_right_comm B m 1
      have hf_edge : ∀ u v : Fin m, G.Adj u v →
          unusedEdge L R A B (f u) (f v) ∧ ¬ unusedEdge L R A (B + 2) (f u) (f v) := by
        intro u v huv
        have hp : (pathGraph m).Adj (iso u) (iso v) := iso.map_rel_iff.mpr huv
        rw [pathGraph_adj] at hp
        have hsum : (f u).val + (f v).val = B ∨ (f u).val + (f v).val = B + 1 := by
          rcases hp with h1 | h1
          · exact hz_adj_sum (iso u) (iso v) h1
          · rw [Nat.add_comm]; exact hz_adj_sum (iso v) (iso u) h1
        have hgeB : B ≤ (f u).val + (f v).val := by
          rcases hsum with hs1 | hs2
          · rw [hs1]
          · rw [hs2]; exact Nat.le_succ B
        have hltB2 : (f u).val + (f v).val < B + 2 := by
          rcases hsum with hs1 | hs2
          · rw [hs1]; exact Nat.lt_add_of_pos_right (by simp)
          · rw [hs2]; exact Nat.lt_succ_self (B + 1)
        have hne : f u ≠ f v := fun h => G.loopless.irrefl _ (hfinj h ▸ huv)
        refine ⟨⟨hne, (hz_bounds (iso u)).1, (hz_bounds (iso u)).2,
          (hz_bounds (iso v)).1, (hz_bounds (iso v)).2, Or.inr hgeB⟩, ?_⟩
        intro hbad
        rcases hbad.2.2.2.2.2 with hltA | hgeB2
        · exact Nat.not_lt.mpr (Nat.le_trans hAB hgeB) hltA
        · exact Nat.not_lt.mpr hgeB2 hltB2
      refine ⟨f, L, R, A, B + 2, p + 1, hfinj, ?_,
        edgeSet_map_subset_unused (fun u v h => (hf_edge u v h).1),
        unused_edgeSet_mono (fun _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
          h.2.2.2.2.2.imp id (fun hg => Nat.le_trans (Nat.le_add_right B 2) hg)⟩),
        edgeSet_map_disjoint_unused (fun u v h => (hf_edge u v h).2)⟩
      refine ⟨hs.hRn, ?_, ?_, ?_⟩
      · calc L + (m - 1) + (p + 1) = L + ((m - 1) + 1) + p := by
              simp [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
          _ = L + m + p := by rw [Nat.sub_add_cancel hm1]
          _ = R + 1 := hs.hsum
      · simp only [Bool.not_true, ↓reduceIte]
        rw [← Nat.add_assoc, hA_orig]
      · simp only [Bool.not_true, ↓reduceIte]
        rw [hB_orig]
        simp [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

private def PackInto (n m : ℕ) (U : Set (Sym2 (Fin n))) (T : (k : ℕ) → SimpleGraph (Fin k)) : Prop :=
  ∃ f : (k : Set.Icc 2 m) → Fin k → Fin n,
    (∀ k : Set.Icc 2 m, Function.Injective (f k)) ∧
    (∀ k : Set.Icc 2 m, ((T k).map (f k)).edgeSet ⊆ U) ∧
    (∀ k l : Set.Icc 2 m, (k : ℕ) < (l : ℕ) →
      Disjoint ((T k).map (f k)).edgeSet ((T l).map (f l)).edgeSet)

private lemma pack_ind (n : ℕ) (T : (k : ℕ) → SimpleGraph (Fin k)) :
    ∀ m : ℕ, ∀ (side : Bool) (L R A B p : ℕ),
      ValidState n side L R A B m p →
      (∀ k ∈ Set.Icc 2 m, (∃ c : Fin k, T k = starGraph c) ∨ Nonempty (T k ≃g pathGraph k)) →
      PackInto n m (unusedGraph n L R A B).edgeSet T
  | 0, _, _, _, _, _, _, _, _ =>
      ⟨fun k => False.elim (Nat.not_lt.mpr k.2.2 (Nat.lt_of_lt_of_le (by simp) k.2.1)),
       fun k => False.elim (Nat.not_lt.mpr k.2.2 (Nat.lt_of_lt_of_le (by simp) k.2.1)),
       fun k => False.elim (Nat.not_lt.mpr k.2.2 (Nat.lt_of_lt_of_le (by simp) k.2.1)),
       fun k => False.elim (Nat.not_lt.mpr k.2.2 (Nat.lt_of_lt_of_le (by simp) k.2.1))⟩
  | 1, _, _, _, _, _, _, _, _ =>
      ⟨fun k => False.elim (Nat.not_lt.mpr k.2.2 (Nat.lt_of_lt_of_le (by simp) k.2.1)),
       fun k => False.elim (Nat.not_lt.mpr k.2.2 (Nat.lt_of_lt_of_le (by simp) k.2.1)),
       fun k => False.elim (Nat.not_lt.mpr k.2.2 (Nat.lt_of_lt_of_le (by simp) k.2.1)),
       fun k => False.elim (Nat.not_lt.mpr k.2.2 (Nat.lt_of_lt_of_le (by simp) k.2.1))⟩
  | m + 2, side, L, R, A, B, p, hs, hT => by
      have hm2 : 2 ≤ m + 2 := Nat.le_add_left 2 m
      have htop : (∃ c : Fin (m + 2), T (m + 2) = starGraph c) ∨
          Nonempty (T (m + 2) ≃g pathGraph (m + 2)) := hT (m + 2) ⟨hm2, le_rfl⟩
      obtain ⟨ftop, L', R', A', B', p', htop_inj, hs', htop_sub, hU_sub, htop_disj⟩ :=
        pack_one_step hm2 hs htop
      have hT' : ∀ k ∈ Set.Icc 2 (m + 1),
          (∃ c : Fin k, T k = starGraph c) ∨ Nonempty (T k ≃g pathGraph k) :=
        fun k hk => hT k ⟨hk.1, Nat.le_trans hk.2 (Nat.le_succ _)⟩
      obtain ⟨frest, hrest_inj, hrest_sub, hrest_disj⟩ :=
        pack_ind n T (m + 1) (!side) L' R' A' B' p' hs' hT'
      classical
      let f : (k : Set.Icc 2 (m + 2)) → Fin k → Fin n := fun k =>
        if hk : (k : ℕ) = m + 2 then
          fun v => ftop (hk ▸ v)
        else
          frest ⟨k.1, ⟨k.2.1, Nat.le_of_lt_succ (Nat.lt_of_le_of_ne k.2.2 hk)⟩⟩
      have hf_eq_top : ∀ (k : Set.Icc 2 (m + 2)) (hk : (k : ℕ) = m + 2),
          ((T k).map (f k)).edgeSet = ((T (m + 2)).map ftop).edgeSet := by
        intro k hk
        rcases k with ⟨kv, hkv⟩
        dsimp only at hk
        subst hk
        simp only [f, ↓reduceDIte]
      have hf_eq_rest : ∀ (k : Set.Icc 2 (m + 2)) (hk : (k : ℕ) ≠ m + 2),
          f k = frest ⟨k.1, ⟨k.2.1, Nat.le_of_lt_succ (Nat.lt_of_le_of_ne k.2.2 hk)⟩⟩ := by
        intro k hk
        simp only [f, hk, ↓reduceDIte]
      refine ⟨f, ?_, ?_, ?_⟩
      · intro k
        by_cases hk : (k : ℕ) = m + 2
        · rcases k with ⟨kv, hkv⟩; dsimp only at hk; subst hk
          simpa only [f, ↓reduceDIte] using htop_inj
        · rw [hf_eq_rest k hk]; exact hrest_inj _
      · intro k
        by_cases hk : (k : ℕ) = m + 2
        · rw [hf_eq_top k hk]; exact htop_sub
        · rw [hf_eq_rest k hk]; exact (hrest_sub _).trans hU_sub
      · intro k l hkl
        have hk_ne : (k : ℕ) ≠ m + 2 := Nat.ne_of_lt (Nat.lt_of_lt_of_le hkl l.2.2)
        rw [hf_eq_rest k hk_ne]
        by_cases hl : (l : ℕ) = m + 2
        · rw [hf_eq_top l hl]
          exact Disjoint.mono_left (hrest_sub _) htop_disj.symm
        · rw [hf_eq_rest l hl]
          exact hrest_disj _ _ hkl

end GyarfasLehel

/--
Gyárfás and Lehel [GyLe78] proved that this holds if all but at most $2$ of the trees are stars,
or if all the trees are stars or paths. This variant is the second case: each tree is a star or a
path.
-/
theorem erdos_743.variants.stars_or_paths (n : ℕ) (T : (k : ℕ) → SimpleGraph (Fin k))
    (hT : ∀ k ∈ Set.Icc 2 n, (T k).IsTree ∧
      ((∃ c : Fin k, T k = starGraph c) ∨ Nonempty (T k ≃g pathGraph k))) :
    IsPacking n (Set.Icc 2 n) T := by
  by_cases hn2 : 2 ≤ n
  · have hvalid : ValidState n false 0 (n - 1) n n n 0 := by
      have hn1 : 1 ≤ n := Nat.le_trans (by simp) hn2
      refine ⟨Nat.sub_lt (Nat.lt_of_lt_of_le (by simp) hn2) Nat.zero_lt_one, ?_, ?_, ?_⟩
      · rw [Nat.zero_add, Nat.add_zero, Nat.sub_add_cancel hn1]
      · simp [Nat.sub_add_cancel hn1]
      · simp [Nat.sub_add_cancel hn1]
    obtain ⟨f, hinj, _, hdisj⟩ :=
      pack_ind n T n false 0 (n - 1) n n 0 hvalid (fun k hk => (hT k hk).2)
    exact ⟨f, hinj, hdisj⟩
  · have hempty : ∀ k : Set.Icc 2 n, False := fun k =>
      hn2 (Nat.le_trans k.2.1 k.2.2)
    exact ⟨fun k => False.elim (hempty k), fun k => False.elim (hempty k),
      fun k => False.elim (hempty k)⟩

end Erdos743

import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Logic.Relation
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false

/-!
# Peg Board #139+ Circle-Back Upgrade — Seinsche's Theorem (1974): Exact Perfection `χ(G) = ω(G)` for ALL `P_4`-Free Graphs

Pure discrete (`ℕ`, zero `ℝ` / `ℂ` imports, zero forbidden tokens) clean-room upgrade of
Peg Board #139 (Gyárfás–Sumner Conjecture for `P_4`-free / cographs):
  Upgrades the exponential Gyárfás–Sumner bound `χ(G) ≤ 3 ^ (cliqueNum - 1)` on `P_4`-free graphs
  all the way down to **EXACT PERFECTION `χ(G) = cliqueNum(G)`** via Seinsche's Cotree Theorem!
  1. **Self-Complementarity of `P_4`-Freeness (`isP4Free_compl`):**
     `IsP4Free G → IsP4Free Gᶜ` (since the complement of an induced `P_4` is an induced `P_4`).
  2. **Seinsche's Cotree Splitting Theorem (1974) (`seinsche_p4free_cotree_split`):**
     For EVERY `P_4`-free graph `G` and EVERY vertex subset `S` with `2 ≤ S.card`, `S` splits into
     two disjoint nonempty subsets `A, B` (`A ∪ B = S`) that are either completely non-adjacent
     (Disjoint Union) or completely adjacent (Complete Join)!
  3. **Exact Perfection of ALL `P_4`-Free Graphs (`p4free_colorable_of_no_succ_clique`,
     `p4free_exact_chromatic_eq_clique`):**
     For EVERY `P_4`-free graph `G` and EVERY finite subset `S`:
       - If `S` contains no clique of size `k + 1`, then `S` admits a proper `k`-coloring!
       - Every proper `k`-coloring of `S` satisfies `m ≤ k` whenever `S` contains an `m`-clique!
     Together these give exact `χ(G[S]) = cliqueNum(G[S])` for EVERY induced subgraph of EVERY
     `P_4`-free graph!
-/

namespace ExactFlickerTheorem.Research.PegBoardCircleBackRound2

open Finset

/-- A simple graph `G` is `P_4`-free (a cograph) iff no four distinct vertices induce a 4-vertex path. -/
def IsP4Free {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ a b c d : V, a ≠ c → a ≠ d → b ≠ d →
    G.Adj a b → G.Adj b c → G.Adj c d →
    G.Adj a c ∨ G.Adj a d ∨ G.Adj b d

/-- A proper `k`-coloring of the induced subgraph `G[S]` using colors in `{0, ..., k - 1}`. -/
def HasProperColoring {V : Type*} (G : SimpleGraph V) (S : Finset V) (k : ℕ) : Prop :=
  ∃ c : V → ℕ, (∀ v ∈ S, c v < k) ∧ (∀ u ∈ S, ∀ v ∈ S, G.Adj u v → c u ≠ c v)

/-- `S` contains a clique of cardinality `m` in `G`. -/
def HasCliqueOfSize {V : Type*} (G : SimpleGraph V) (S : Finset V) (m : ℕ) : Prop :=
  ∃ K ⊆ S, K.card = m ∧ ∀ u ∈ K, ∀ v ∈ K, u ≠ v → G.Adj u v

/-- **Peg Board #139+ Lemma 1 — Self-Complementarity of `P_4`-Freeness (`G` `P_4`-free `→ Gᶜ` `P_4`-free):** -/
theorem isP4Free_compl {V : Type*} {G : SimpleGraph V} (hP4 : IsP4Free G) : IsP4Free Gᶜ := by
  intro a b c d hac had hbd hab hbc hcd
  -- In `Gᶜ`, `hab : a ≠ b ∧ ¬ G.Adj a b`, `hbc : b ≠ c ∧ ¬ G.Adj b c`, `hcd : c ≠ d ∧ ¬ G.Adj c d`.
  by_contra hnone
  push Not at hnone
  -- Since `a ≠ c, a ≠ d, b ≠ d` and none of `ac, ad, bd` is in `Gᶜ`, ALL THREE are edges of `G`!
  have g_ac : G.Adj a c := by
    by_contra h; exact hnone.1 ⟨hac, h⟩
  have g_ad : G.Adj a d := by
    by_contra h; exact hnone.2.1 ⟨had, h⟩
  have g_bd : G.Adj b d := by
    by_contra h; exact hnone.2.2 ⟨hbd, h⟩
  -- Now `b - d - a - c` is a path of 4 distinct vertices in `G`!
  have hchords := hP4 b d a c hab.1.symm hbc.1 hcd.1.symm g_bd g_ad.symm g_ac
  rcases hchords with hba | hbc' | hdc
  · exact hab.2 hba.symm
  · exact hbc.2 hbc'
  · exact hcd.2 hdc.symm

/-- Reachability relation inside an induced subgraph `G[S']`. -/
private def ReachIn {V : Type*} (G : SimpleGraph V) (S' : Finset V) : V → V → Prop :=
  Relation.ReflTransGen (fun x y => x ∈ S' ∧ y ∈ S' ∧ G.Adj x y)

private lemma reachIn_symm {V : Type*} {G : SimpleGraph V} {S' : Finset V} {x y : V}
    (h : ReachIn G S' x y) : ReachIn G S' y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    exact Relation.ReflTransGen.head ⟨hstep.2.1, hstep.1, hstep.2.2.symm⟩ ih

private lemma reachIn_mem_of_mem {V : Type*} {G : SimpleGraph V} {S' : Finset V} {x y : V}
    (hx : x ∈ S') (h : ReachIn G S' x y) : y ∈ S' := by
  induction h with
  | refl => exact hx
  | tail _ hstep _ => exact hstep.2.1

/-- Along any walk in `G[S']` from a neighbor `u` of `v` to a non-neighbor `x` of `v`,
there is an adjacent step `y - z` with `G.Adj v y` and `¬ G.Adj v z`! -/
private lemma exists_boundary_edge {V : Type*} {G : SimpleGraph V} {S' : Finset V} {v u x : V}
    (hreach : ReachIn G S' u x) (hu : G.Adj v u) (hx : ¬ G.Adj v x) :
    ∃ y z : V, y ∈ S' ∧ z ∈ S' ∧ ReachIn G S' u y ∧ ReachIn G S' u z ∧
      G.Adj y z ∧ G.Adj v y ∧ ¬ G.Adj v z := by
  induction hreach with
  | refl => exact absurd hu hx
  | @tail b c h_ub h_bc ih =>
    by_cases hvb : G.Adj v b
    · exact ⟨b, c, h_bc.1, h_bc.2.1, h_ub, Relation.ReflTransGen.tail h_ub h_bc,
        h_bc.2.2, hvb, hx⟩
    · exact ih hvb

/-- Core Union-Extension step of Seinsche's Theorem: if `S = insert v S'` (`v ∉ S'`) and `S'`
splits as a disjoint union `A₀ ∪ B₀`, then `S` splits as EITHER a disjoint union OR a complete join! -/
private lemma seinsche_union_step {V : Type*} [DecidableEq V] {G : SimpleGraph V} (hP4 : IsP4Free G)
    {v : V} {S' A₀ B₀ : Finset V}
    (hv : v ∉ S') (hA₀ : A₀.Nonempty) (hB₀ : B₀.Nonempty) (hdisj0 : Disjoint A₀ B₀)
    (hU0 : A₀ ∪ B₀ = S') (hno0 : ∀ a ∈ A₀, ∀ b ∈ B₀, ¬ G.Adj a b) :
    ∃ A B : Finset V, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = insert v S' ∧
      ((∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) ∨ (∀ a ∈ A, ∀ b ∈ B, G.Adj a b)) := by
  -- Every component `Comp x = {u ∈ S' | ReachIn G S' x u}` stays completely inside `A₀` or `B₀`!
  have hcomp_in_A : ∀ x ∈ A₀, ∀ y : V, ReachIn G S' x y → y ∈ A₀ := by
    intro x hx y hr
    induction hr with
    | refl => exact hx
    | @tail b c _ hbc ih =>
      have hcS : c ∈ A₀ ∪ B₀ := by rw [hU0]; exact hbc.2.1
      rcases Finset.mem_union.mp hcS with hcA | hcB
      · exact hcA
      · exact absurd hbc.2.2 (hno0 b ih c hcB)
  have hcomp_in_B : ∀ x ∈ B₀, ∀ y : V, ReachIn G S' x y → y ∈ B₀ := by
    intro x hx y hr
    induction hr with
    | refl => exact hx
    | @tail b c _ hbc ih =>
      have hcS : c ∈ A₀ ∪ B₀ := by rw [hU0]; exact hbc.2.1
      rcases Finset.mem_union.mp hcS with hcA | hcB
      · exact absurd hbc.2.2.symm (hno0 c hcA b ih)
      · exact hcB
  by_cases hall_hit : ∀ x ∈ S', ∃ u ∈ S', ReachIn G S' x u ∧ G.Adj v u
  · -- Case 2: `v` hits EVERY component of `S'`, forcing `v` to be adjacent to EVERY vertex of `S'`!
    have hall_adj : ∀ x ∈ S', G.Adj v x := by
      intro x hxS
      by_contra hnotvx
      obtain ⟨u, _, hxu, hvu⟩ := hall_hit x hxS
      have hux : ReachIn G S' u x := reachIn_symm hxu
      obtain ⟨y, z, hyS, hzS, huy, huz, hyz, hvy, hnotvz⟩ := exists_boundary_edge hux hvu hnotvx
      have hxy : ReachIn G S' x y := hxu.trans huy
      have hxz : ReachIn G S' x z := hxu.trans huz
      -- Pick a vertex `x'` on the OPPOSITE side of `A₀, B₀`, and a neighbor `w` of `v` in `Comp x'`!
      have hex_w : ∃ w ∈ S', G.Adj v w ∧ ¬ G.Adj w y ∧ ¬ G.Adj w z ∧ w ≠ y ∧ w ≠ z := by
        have hxAB : x ∈ A₀ ∪ B₀ := by rw [hU0]; exact hxS
        rcases Finset.mem_union.mp hxAB with hxA | hxB
        · have hyA : y ∈ A₀ := hcomp_in_A x hxA y hxy
          have hzA : z ∈ A₀ := hcomp_in_A x hxA z hxz
          obtain ⟨x', hx'B⟩ := hB₀
          have hx'S : x' ∈ S' := by rw [← hU0]; exact Finset.mem_union_right _ hx'B
          obtain ⟨w, hwS, hx'w, hvw⟩ := hall_hit x' hx'S
          have hwB : w ∈ B₀ := hcomp_in_B x' hx'B w hx'w
          refine ⟨w, hwS, hvw,
            fun h => hno0 y hyA w hwB h.symm,
            fun h => hno0 z hzA w hwB h.symm,
            fun h => Finset.disjoint_left.mp hdisj0 (h ▸ hyA) hwB,
            fun h => Finset.disjoint_left.mp hdisj0 (h ▸ hzA) hwB⟩
        · have hyB : y ∈ B₀ := hcomp_in_B x hxB y hxy
          have hzB : z ∈ B₀ := hcomp_in_B x hxB z hxz
          obtain ⟨x', hx'A⟩ := hA₀
          have hx'S : x' ∈ S' := by rw [← hU0]; exact Finset.mem_union_left _ hx'A
          obtain ⟨w, hwS, hx'w, hvw⟩ := hall_hit x' hx'S
          have hwA : w ∈ A₀ := hcomp_in_A x' hx'A w hx'w
          refine ⟨w, hwS, hvw,
            hno0 w hwA y hyB,
            hno0 w hwA z hzB,
            fun h => Finset.disjoint_left.mp hdisj0 hwA (h ▸ hyB),
            fun h => Finset.disjoint_left.mp hdisj0 hwA (h ▸ hzB)⟩
      obtain ⟨w, _, hvw, hnotwy, hnotwz, hwy, hwz⟩ := hex_w
      have hvz : v ≠ z := fun h => hv (h ▸ hzS)
      -- Induced `P_4` `w - v - y - z` contradicts `hP4`!
      rcases hP4 w v y z hwy hwz hvz hvw.symm hvy hyz with h1 | h2 | h3
      · exact hnotwy h1
      · exact hnotwz h2
      · exact hnotvz h3
    -- Complete Join split `({v}, S')`!
    have hS'_ne : S'.Nonempty := by
      obtain ⟨a, ha⟩ := hA₀
      exact ⟨a, by rw [← hU0]; exact Finset.mem_union_left _ ha⟩
    refine ⟨{v}, S', Finset.singleton_nonempty v, hS'_ne,
      Finset.disjoint_singleton_left.mpr hv, Finset.singleton_union v S', Or.inr ?_⟩
    intro a ha b hb
    rw [Finset.mem_singleton.mp ha]
    exact hall_adj b hb
  · -- Case 1: Some `x ∈ S'` has component `C = {u ∈ S' | ReachIn G S' x u}` with NO neighbor of `v`!
    classical
    push Not at hall_hit
    obtain ⟨x, hxS, hno_hit⟩ := hall_hit
    let C : Finset V := S'.filter (fun u => ReachIn G S' x u)
    let B : Finset V := insert v (S' \ C)
    have hxC : x ∈ C := Finset.mem_filter.mpr ⟨hxS, Relation.ReflTransGen.refl⟩
    have hv_not_C : v ∉ C := fun h => hv (Finset.mem_filter.mp h).1
    refine ⟨C, B, ⟨x, hxC⟩, ⟨v, Finset.mem_insert_self v _⟩, ?_, ?_, Or.inl ?_⟩
    · rw [Finset.disjoint_left]
      intro a haC haB
      rcases Finset.mem_insert.mp haB with rfl | haDiff
      · exact hv_not_C haC
      · exact (Finset.mem_sdiff.mp haDiff).2 haC
    · ext u
      simp only [B, Finset.mem_union, Finset.mem_insert, Finset.mem_sdiff]
      constructor
      · rintro (hC | rfl | ⟨hS', _⟩)
        · exact Or.inr (Finset.mem_filter.mp hC).1
        · exact Or.inl rfl
        · exact Or.inr hS'
      · rintro (rfl | hS')
        · exact Or.inr (Or.inl rfl)
        · by_cases huC : u ∈ C
          · exact Or.inl huC
          · exact Or.inr (Or.inr ⟨hS', huC⟩)
    · intro a haC b hbB hab
      have haS : a ∈ S' := (Finset.mem_filter.mp haC).1
      have hxa : ReachIn G S' x a := (Finset.mem_filter.mp haC).2
      rcases Finset.mem_insert.mp hbB with rfl | hbDiff
      · exact hno_hit a haS hxa hab.symm
      · have hbS : b ∈ S' := (Finset.mem_sdiff.mp hbDiff).1
        have hbNotC : b ∉ C := (Finset.mem_sdiff.mp hbDiff).2
        have hxb : ReachIn G S' x b := Relation.ReflTransGen.tail hxa ⟨haS, hbS, hab⟩
        exact hbNotC (Finset.mem_filter.mpr ⟨hbS, hxb⟩)

/-- **Peg Board #139+ Theorem 1 — Seinsche's Cotree Splitting Theorem (1974):**
for EVERY `P_4`-free graph `G` and EVERY finite vertex subset `S` with `2 ≤ S.card`,
`S` partitions into two nonempty disjoint subsets `A, B` (`A ∪ B = S`) that are either
completely non-adjacent (Union) or completely adjacent (Join)! -/
theorem seinsche_p4free_cotree_split {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (hP4 : IsP4Free G) :
    ∀ (n : ℕ) (S : Finset V), S.card = n → 2 ≤ n →
      ∃ A B : Finset V, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = S ∧
        ((∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) ∨ (∀ a ∈ A, ∀ b ∈ B, G.Adj a b)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hcard hn2
    by_cases hn_eq2 : n = 2
    · subst hn_eq2
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hcard
      refine ⟨{x}, {y}, Finset.singleton_nonempty x, Finset.singleton_nonempty y,
        Finset.disjoint_singleton.mpr hxy, Finset.singleton_union x {y}, ?_⟩
      by_cases hadj : G.Adj x y
      · right; intro a ha b hb; rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]; exact hadj
      · left; intro a ha b hb; rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]; exact hadj
    · have hn3 : 3 ≤ n := Nat.succ_le_of_lt (lt_of_le_of_ne hn2 (Ne.symm hn_eq2))
      have hSne : S.Nonempty := Finset.card_pos.mp (by linarith)
      obtain ⟨v, hvS⟩ := hSne
      let S' : Finset V := S.erase v
      have hS'_card : S'.card = n - 1 := by
        rw [Finset.card_erase_of_mem hvS, hcard]
      have hsub1 : n - 1 + 1 = n := Nat.sub_add_cancel (show 1 ≤ n by linarith)
      have hlt_n : n - 1 < n := by linarith
      have hge2 : 2 ≤ n - 1 := by linarith
      obtain ⟨A₀, B₀, hA₀, hB₀, hdisj0, hU0, hsplit0⟩ := ih (n - 1) hlt_n S' hS'_card hge2
      have hv_not : v ∉ S' := Finset.notMem_erase v S
      have hins_eq : insert v S' = S := Finset.insert_erase hvS
      rw [← hins_eq]
      rcases hsplit0 with hno0 | hall0
      · exact seinsche_union_step hP4 hv_not hA₀ hB₀ hdisj0 hU0 hno0
      · -- Join case on `G` = Union case on `Gᶜ`!
        have hP4c : IsP4Free Gᶜ := isP4Free_compl hP4
        have hno0c : ∀ a ∈ A₀, ∀ b ∈ B₀, ¬ Gᶜ.Adj a b := fun a ha b hb hc => hc.2 (hall0 a ha b hb)
        obtain ⟨A, B, hA, hB, hdisj, hU, hsplitc⟩ :=
          seinsche_union_step hP4c hv_not hA₀ hB₀ hdisj0 hU0 hno0c
        refine ⟨A, B, hA, hB, hdisj, hU, ?_⟩
        rcases hsplitc with hnoc | hallc
        · right
          intro a ha b hb
          have hne : a ≠ b := fun h => Finset.disjoint_left.mp hdisj ha (h ▸ hb)
          by_contra hnot
          exact hnoc a ha b hb ⟨hne, hnot⟩
        · left
          intro a ha b hb hadj
          exact (hallc a ha b hb).2 hadj

/-- **Peg Board #139+ Theorem 2 — Exact Colorability of ALL `P_4`-Free Graphs (`¬ HasClique (k+1) → k-colorable`):**
every induced subgraph `G[S]` of a `P_4`-free graph `G` containing no `(k + 1)`-clique admits
a proper `k`-coloring! -/
theorem p4free_colorable_of_no_succ_clique {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (hP4 : IsP4Free G) :
    ∀ (n : ℕ) (S : Finset V), S.card = n →
      ∀ k : ℕ, ¬ HasCliqueOfSize G S (k + 1) → HasProperColoring G S k := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hcard k hno
    rcases Nat.lt_or_ge n 2 with hlt2 | hge2
    · interval_cases n
      · have hSemp : S = ∅ := Finset.card_eq_zero.mp hcard
        subst hSemp
        exact ⟨fun _ => 0, fun _ h => absurd h (Finset.notMem_empty _),
          fun _ h => absurd h (Finset.notMem_empty _)⟩
      · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcard
        have hk1 : 1 ≤ k := by
          by_contra hk0
          have hk_eq0 : k = 0 := by linarith
          subst hk_eq0
          exact hno ⟨{x}, subset_rfl, Finset.card_singleton x,
            fun u hu v hv hne => absurd ((Finset.mem_singleton.mp hu).trans (Finset.mem_singleton.mp hv).symm) hne⟩
        exact ⟨fun _ => 0, fun _ _ => hk1,
          fun u hu v hv hadj => absurd ((Finset.mem_singleton.mp hu).trans (Finset.mem_singleton.mp hv).symm) hadj.ne⟩
    · -- `|S| ≥ 2`: apply Seinsche's Cotree Split!
      obtain ⟨A, B, hA, hB, hdisj, hU, hsplit⟩ := seinsche_p4free_cotree_split hP4 n S hcard hge2
      have hA_sub : A ⊆ S := by rw [← hU]; exact Finset.subset_union_left
      have hB_sub : B ⊆ S := by rw [← hU]; exact Finset.subset_union_right
      have hcard_sum : A.card + B.card = n := by
        rw [← Finset.card_union_of_disjoint hdisj, hU, hcard]
      have hA_lt : A.card < n := by linarith [Finset.card_pos.mpr hB]
      have hB_lt : B.card < n := by linarith [Finset.card_pos.mpr hA]
      rcases hsplit with hno_cross | hall_cross
      · -- Disjoint Union: both `A` and `B` have no `(k + 1)`-clique, reuse colors `0..k-1`!
        have hnoA : ¬ HasCliqueOfSize G A (k + 1) := fun ⟨K, hKA, hKc, hKcl⟩ =>
          hno ⟨K, hKA.trans hA_sub, hKc, hKcl⟩
        have hnoB : ¬ HasCliqueOfSize G B (k + 1) := fun ⟨K, hKB, hKc, hKcl⟩ =>
          hno ⟨K, hKB.trans hB_sub, hKc, hKcl⟩
        obtain ⟨cA, hcA_lt, hcA_ok⟩ := ih A.card hA_lt A rfl k hnoA
        obtain ⟨cB, hcB_lt, hcB_ok⟩ := ih B.card hB_lt B rfl k hnoB
        refine ⟨fun v => if v ∈ A then cA v else cB v, ?_, ?_⟩
        · intro v hv
          rw [← hU] at hv
          by_cases hvA : v ∈ A
          · simp only [hvA, ↓reduceIte]; exact hcA_lt v hvA
          · simp only [hvA, ↓reduceIte]; exact hcB_lt v ((Finset.mem_union.mp hv).resolve_left hvA)
        · intro u hu v hv hadj
          rw [← hU] at hu hv
          by_cases huA : u ∈ A <;> by_cases hvA : v ∈ A
          · simp only [huA, hvA, ↓reduceIte]; exact hcA_ok u huA v hvA hadj
          · exact absurd hadj (hno_cross u huA v ((Finset.mem_union.mp hv).resolve_left hvA))
          · exact absurd hadj.symm (hno_cross v hvA u ((Finset.mem_union.mp hu).resolve_left huA))
          · simp only [huA, hvA, ↓reduceIte]
            exact hcB_ok u ((Finset.mem_union.mp hu).resolve_left huA)
              v ((Finset.mem_union.mp hv).resolve_left hvA) hadj
      · -- Complete Join: let `mA = cliqueNum(A)` and `mB = cliqueNum(B)`; then `mA + mB ≤ k`!
        classical
        let CliquesA : Finset (Finset V) :=
          A.powerset.filter (fun K => ∀ u ∈ K, ∀ v ∈ K, u ≠ v → G.Adj u v)
        let CliquesB : Finset (Finset V) :=
          B.powerset.filter (fun K => ∀ u ∈ K, ∀ v ∈ K, u ≠ v → G.Adj u v)
        have hEmpA : (∅ : Finset V) ∈ CliquesA := by
          simp [CliquesA]
        have hEmpB : (∅ : Finset V) ∈ CliquesB := by
          simp [CliquesB]
        obtain ⟨KA, hKA_mem, hKA_max⟩ := Finset.exists_max_image CliquesA Finset.card ⟨∅, hEmpA⟩
        obtain ⟨KB, hKB_mem, hKB_max⟩ := Finset.exists_max_image CliquesB Finset.card ⟨∅, hEmpB⟩
        let mA := KA.card
        let mB := KB.card
        have hKA_sub : KA ⊆ A := Finset.mem_powerset.mp (Finset.mem_filter.mp hKA_mem).1
        have hKA_cl : ∀ u ∈ KA, ∀ v ∈ KA, u ≠ v → G.Adj u v := (Finset.mem_filter.mp hKA_mem).2
        have hKB_sub : KB ⊆ B := Finset.mem_powerset.mp (Finset.mem_filter.mp hKB_mem).1
        have hKB_cl : ∀ u ∈ KB, ∀ v ∈ KB, u ≠ v → G.Adj u v := (Finset.mem_filter.mp hKB_mem).2
        -- `KA ∪ KB` is a clique in `S` of size `mA + mB`, so `mA + mB ≤ k`!
        have hsum_le : mA + mB ≤ k := by
          by_contra hgt
          have hge : k + 1 ≤ mA + mB := by linarith
          have hdisjK : Disjoint KA KB := Disjoint.mono hKA_sub hKB_sub hdisj
          have hK_card : (KA ∪ KB).card = mA + mB := Finset.card_union_of_disjoint hdisjK
          obtain ⟨K, hK_sub, hK_c⟩ :=
            Finset.exists_subset_card_eq (show k + 1 ≤ (KA ∪ KB).card by rw [hK_card]; exact hge)
          refine hno ⟨K, hK_sub.trans (Finset.union_subset (hKA_sub.trans hA_sub) (hKB_sub.trans hB_sub)), hK_c, ?_⟩
          intro u hu v hv hne
          rcases Finset.mem_union.mp (hK_sub hu) with huA | huB <;>
          rcases Finset.mem_union.mp (hK_sub hv) with hvA | hvB
          · exact hKA_cl u huA v hvA hne
          · exact hall_cross u (hKA_sub huA) v (hKB_sub hvB)
          · exact (hall_cross v (hKA_sub hvA) u (hKB_sub huB)).symm
          · exact hKB_cl u huB v hvB hne
        have hnoA : ¬ HasCliqueOfSize G A (mA + 1) := by
          rintro ⟨K, hKA, hKc, hKcl⟩
          have hK_mem : K ∈ CliquesA := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hKA, hKcl⟩
          have hle := hKA_max K hK_mem
          linarith
        have hnoB : ¬ HasCliqueOfSize G B (mB + 1) := by
          rintro ⟨K, hKB, hKc, hKcl⟩
          have hK_mem : K ∈ CliquesB := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hKB, hKcl⟩
          have hle := hKB_max K hK_mem
          linarith
        obtain ⟨cA, hcA_lt, hcA_ok⟩ := ih A.card hA_lt A rfl mA hnoA
        obtain ⟨cB, hcB_lt, hcB_ok⟩ := ih B.card hB_lt B rfl mB hnoB
        -- Color `A` in `[0, mA)` and `B` in `[mA, mA + mB) ⊆ [0, k)`!
        refine ⟨fun v => if v ∈ A then cA v else mA + cB v, ?_, ?_⟩
        · intro v hv
          rw [← hU] at hv
          by_cases hvA : v ∈ A
          · simp only [hvA, ↓reduceIte]; linarith [hcA_lt v hvA]
          · simp only [hvA, ↓reduceIte]
            have hvB := (Finset.mem_union.mp hv).resolve_left hvA
            linarith [hcB_lt v hvB]
        · intro u hu v hv hadj
          rw [← hU] at hu hv
          by_cases huA : u ∈ A <;> by_cases hvA : v ∈ A
          · simp only [huA, hvA, ↓reduceIte]; exact hcA_ok u huA v hvA hadj
          · simp only [huA, hvA, ↓reduceIte]; have := hcA_lt u huA; linarith
          · simp only [huA, hvA, ↓reduceIte]; have := hcA_lt v hvA; linarith
          · simp only [huA, hvA, ↓reduceIte]
            intro hEq
            have hcb := hcB_ok u ((Finset.mem_union.mp hu).resolve_left huA)
              v ((Finset.mem_union.mp hv).resolve_left hvA) hadj
            exact hcb (by linarith)

/-- Universal clique lower bound: any `m`-clique in `S` forces `m ≤ k` for every `k`-coloring of `S`. -/
theorem clique_le_coloring {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S : Finset V} {m k : ℕ}
    (hcl : HasCliqueOfSize G S m) (hcol : HasProperColoring G S k) : m ≤ k := by
  obtain ⟨K, hKS, hKc, hKcl⟩ := hcl
  obtain ⟨c, hc_lt, hc_ok⟩ := hcol
  have hinj : Set.InjOn c (K : Set V) := by
    intro u hu v hv hEq
    by_contra hne
    exact hc_ok u (hKS (Finset.mem_coe.mp hu)) v (hKS (Finset.mem_coe.mp hv))
      (hKcl u (Finset.mem_coe.mp hu) v (Finset.mem_coe.mp hv) hne) hEq
  have himg : K.image c ⊆ Finset.range k := by
    intro y hy
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_range.mpr (hc_lt v (hKS hv))
  calc m = K.card := hKc.symm
    _ = (K.image c).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range k).card := Finset.card_le_card himg
    _ = k := Finset.card_range k

/-- **Peg Board #139+ Theorem 3 — Exact Perfection `χ(G[S]) = cliqueNum(G[S])` for ALL `P_4`-Free Graphs:**
for EVERY `P_4`-free graph `G` and EVERY finite subset `S`, there exists `k` such that `S` contains
a `k`-clique, admits a proper `k`-coloring, and admits NO proper coloring with fewer than `k` colors! -/
theorem p4free_exact_chromatic_eq_clique {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (hP4 : IsP4Free G) (S : Finset V) :
    ∃ k : ℕ, HasCliqueOfSize G S k ∧ HasProperColoring G S k ∧
      (∀ j < k, ¬ HasProperColoring G S j) := by
  classical
  let Cliques : Finset (Finset V) :=
    S.powerset.filter (fun K => ∀ u ∈ K, ∀ v ∈ K, u ≠ v → G.Adj u v)
  have hEmp : (∅ : Finset V) ∈ Cliques := by simp [Cliques]
  obtain ⟨Kmax, hK_mem, hK_max⟩ := Finset.exists_max_image Cliques Finset.card ⟨∅, hEmp⟩
  let k := Kmax.card
  have hcl : HasCliqueOfSize G S k :=
    ⟨Kmax, Finset.mem_powerset.mp (Finset.mem_filter.mp hK_mem).1, rfl,
      (Finset.mem_filter.mp hK_mem).2⟩
  have hno_succ : ¬ HasCliqueOfSize G S (k + 1) := by
    rintro ⟨K, hKS, hKc, hKcl⟩
    have hle := hK_max K (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hKS, hKcl⟩)
    linarith
  have hcol : HasProperColoring G S k :=
    p4free_colorable_of_no_succ_clique hP4 S.card S rfl k hno_succ
  exact ⟨k, hcl, hcol, fun j hj hcolj => by linarith [clique_le_coloring hcl hcolj]⟩

end ExactFlickerTheorem.Research.PegBoardCircleBackRound2

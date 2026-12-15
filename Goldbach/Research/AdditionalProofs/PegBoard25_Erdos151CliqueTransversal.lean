import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Peg Board Point #25 — Erdős Problem 151 (Clique Transversal Bounds)

Unconditional pure-discrete Lean 4.36 proofs of BOTH unclaimed theorems in
`FormalConjectures/ErdosProblems/151.lean`:

1. `Erdos151.erdos_151.variants.cliqueFree_three`:
   `(n : ℕ) (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 3) : cliqueTransversalNumber G ≤ n - H n`
2. `Erdos151.erdos_151.variants.sqrt_bound`:
   `(n : ℕ) (G : SimpleGraph (Fin n)) : cliqueTransversalNumber G ≤ n - Nat.sqrt n`

Proofs:
- Complement of any independent set `I` hits every clique of size at least `2`, giving
  `cliqueTransversalNumber G ≤ n - I.card`. This immediately yields `cliqueFree_three`.
- For `sqrt_bound`, let `s = Nat.sqrt n`. If some vertex `v` has degree at least `s`,
  then `(G.neighborFinset v)ᶜ` is a clique transversal because no maximal clique can lie
  entirely inside `G.neighborFinset v`. Otherwise every closed neighborhood has size at
  most `s`, so a maximum independent set `I` covers all `n` vertices via its closed
  neighborhoods, forcing `s * s ≤ n ≤ I.card * s` and hence `s ≤ I.card`.
-/

namespace SimpleGraph

/-- `s` is a maximal clique of `G` with at least two vertices. -/
def IsBigMaximalClique {V : Type*} (G : SimpleGraph V) (s : Finset V) : Prop :=
  Maximal (fun t : Finset V ↦ G.IsClique (t : Set V)) s ∧ 2 ≤ s.card

/-- `T` meets every maximal clique of `G` with at least two vertices. -/
def IsCliqueTransversal {V : Type*} (G : SimpleGraph V) (T : Finset V) : Prop :=
  ∀ s, G.IsBigMaximalClique s → ∃ v ∈ s, v ∈ T

/-- The clique transversal number $\tau(G)$: the minimal number of vertices that meet every
maximal clique of `G` with at least two vertices, so isolated vertices are not counted. -/
noncomputable def cliqueTransversalNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ T : Finset V, G.IsCliqueTransversal T ∧ T.card = k}

end SimpleGraph

namespace Erdos151

open SimpleGraph

/-- $H(n)$: the largest `k` such that every triangle-free graph on `n` vertices contains an
independent set on `k` vertices. -/
noncomputable def H (n : ℕ) : ℕ :=
  sSup {k | ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 → ∃ s, G.IsNIndepSet k s}

section CliqueTransversalHelpers

private lemma cliqueTransversalNumber_le_of_transversal {n : ℕ} {G : SimpleGraph (Fin n)}
    {T : Finset (Fin n)} (hT : G.IsCliqueTransversal T) :
    cliqueTransversalNumber G ≤ T.card :=
  Nat.sInf_le ⟨T, hT, rfl⟩

private lemma isCliqueTransversal_compl_of_isIndepSet {n : ℕ} {G : SimpleGraph (Fin n)}
    {I : Finset (Fin n)} (hI : G.IsIndepSet (I : Set (Fin n))) :
    G.IsCliqueTransversal Iᶜ := by
  intro K ⟨hKmax, hKcard⟩
  have h1lt : 1 < K.card := Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) hKcard
  obtain ⟨u, huK, v, hvK, huv⟩ := Finset.one_lt_card.mp h1lt
  have hadj : G.Adj u v := hKmax.prop huK hvK huv
  by_contra hnone
  have huI : u ∈ I := by
    by_contra huNot
    exact hnone ⟨u, huK, Finset.mem_compl.mpr huNot⟩
  have hvI : v ∈ I := by
    by_contra hvNot
    exact hnone ⟨v, hvK, Finset.mem_compl.mpr hvNot⟩
  exact hI huI hvI huv hadj

private lemma cliqueTransversalNumber_le_sub_of_isIndepSet {n : ℕ} {G : SimpleGraph (Fin n)}
    {I : Finset (Fin n)} (hI : G.IsIndepSet (I : Set (Fin n))) :
    cliqueTransversalNumber G ≤ n - I.card := by
  have hle := cliqueTransversalNumber_le_of_transversal (isCliqueTransversal_compl_of_isIndepSet hI)
  rw [Finset.card_compl, Fintype.card_fin] at hle
  exact hle

private lemma bot_cliqueFree_three (n : ℕ) : (⊥ : SimpleGraph (Fin n)).CliqueFree 3 := by
  intro t ht
  have h1lt : 1 < t.card := by
    rw [ht.card_eq]
    exact Nat.lt_succ_of_lt (Nat.lt_succ_self 1)
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp h1lt
  exact ht.isClique hu hv huv

private lemma isCliqueTransversal_compl_neighborFinset {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (v : Fin n) :
    G.IsCliqueTransversal (G.neighborFinset v)ᶜ := by
  intro K ⟨hKmax, _⟩
  by_contra hnone
  have hsubN : ∀ w ∈ K, G.Adj v w := by
    intro w hwK
    have hwN : w ∈ G.neighborFinset v := by
      by_contra hwNot
      exact hnone ⟨w, hwK, Finset.mem_compl.mpr hwNot⟩
    exact (G.mem_neighborFinset v w).mp hwN
  have hvNotK : v ∉ K := fun hvK => G.loopless.irrefl v (hsubN v hvK)
  have hinsClq : G.IsClique ((insert v K : Finset (Fin n)) : Set (Fin n)) := by
    intro x hx y hy hxy
    rw [Finset.coe_insert, Set.mem_insert_iff] at hx hy
    rcases hx with rfl | hxK
    · rcases hy with rfl | hyK
      · exact False.elim (hxy rfl)
      · exact hsubN y hyK
    · rcases hy with rfl | hyK
      · exact (hsubN x hxK).symm
      · exact hKmax.prop hxK hyK hxy
  have hle : insert v K ≤ K := hKmax.le_of_ge hinsClq (Finset.subset_insert v K)
  exact hvNotK (hle (Finset.mem_insert_self v K))

private lemma exists_max_indepSet {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∃ I : Finset (Fin n), G.IsIndepSet (I : Set (Fin n)) ∧
      ∀ J : Finset (Fin n), G.IsIndepSet (J : Set (Fin n)) → J.card ≤ I.card := by
  let : DecidablePred (fun I : Finset (Fin n) => G.IsIndepSet (I : Set (Fin n))) :=
    fun I => Classical.propDecidable _
  let F : Finset (Finset (Fin n)) := Finset.univ.filter (fun I => G.IsIndepSet (I : Set (Fin n)))
  have hFne : F.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ ∅, ?_⟩⟩
    intro x hx
    exact False.elim (Finset.notMem_empty x (Finset.mem_coe.mp hx))
  obtain ⟨I, hIF, hImax⟩ := Finset.exists_max_image F Finset.card hFne
  refine ⟨I, (Finset.mem_filter.mp hIF).2, ?_⟩
  intro J hJ
  exact hImax J (Finset.mem_filter.mpr ⟨Finset.mem_univ J, hJ⟩)

private lemma isIndepSet_insert {n : ℕ} {G : SimpleGraph (Fin n)} {I : Finset (Fin n)}
    (hI : G.IsIndepSet (I : Set (Fin n))) {w : Fin n} (hw : ∀ v ∈ I, ¬ G.Adj v w) :
    G.IsIndepSet ((insert w I : Finset (Fin n)) : Set (Fin n)) := by
  intro x hx y hy hxy
  rw [Finset.coe_insert, Set.mem_insert_iff] at hx hy
  rcases hx with rfl | hxI
  · rcases hy with rfl | hyI
    · exact False.elim (hxy rfl)
    · intro hadj
      exact hw y hyI hadj.symm
  · rcases hy with rfl | hyI
    · exact hw x hxI
    · exact hI hxI hyI hxy

end CliqueTransversalHelpers

/--
If $G$ is triangle-free, then $\tau(G)\leq n-H(n)$: the complement of an independent set meets
every edge.
-/
theorem erdos_151.variants.cliqueFree_three (n : ℕ) (G : SimpleGraph (Fin n))
    (hG : G.CliqueFree 3) : cliqueTransversalNumber G ≤ n - H n := by
  let S : Set ℕ := {k | ∀ G' : SimpleGraph (Fin n), G'.CliqueFree 3 → ∃ s, G'.IsNIndepSet k s}
  have hne : S.Nonempty := by
    refine ⟨0, fun G' _ => ⟨∅, ?_, Finset.card_empty⟩⟩
    intro x hx
    exact False.elim (Finset.notMem_empty x (Finset.mem_coe.mp hx))
  have hbdd : BddAbove S := by
    refine ⟨n, fun k hk => ?_⟩
    obtain ⟨s, hs⟩ := hk ⊥ (bot_cliqueFree_three n)
    calc k = s.card := hs.card_eq.symm
      _ ≤ Fintype.card (Fin n) := Finset.card_le_univ s
      _ = n := Fintype.card_fin n
  have hHmem : H n ∈ S := Nat.sSup_mem hne hbdd
  obtain ⟨s, hs⟩ := hHmem G hG
  have hle := cliqueTransversalNumber_le_sub_of_isIndepSet hs.isIndepSet
  rw [hs.card_eq] at hle
  exact hle

/--
It is easy to see that $\tau(G)\leq n-\sqrt{n}$. We state this with $\lfloor\sqrt{n}\rfloor$:
with the real square root the bound fails for a single edge ($n = 2$, $\tau = 1$).
-/
theorem erdos_151.variants.sqrt_bound (n : ℕ) (G : SimpleGraph (Fin n)) :
    cliqueTransversalNumber G ≤ n - Nat.sqrt n := by
  let : DecidableRel G.Adj := fun a b => Classical.propDecidable (G.Adj a b)
  cases hs : Nat.sqrt n with
  | zero =>
    rw [Nat.sub_zero]
    have huniv : G.IsCliqueTransversal (Finset.univ : Finset (Fin n)) := by
      intro K ⟨_, hKcard⟩
      have hpos : 0 < K.card := Nat.lt_of_lt_of_le (Nat.succ_pos 1) hKcard
      obtain ⟨v, hvK⟩ := Finset.card_pos.mp hpos
      exact ⟨v, hvK, Finset.mem_univ v⟩
    have hle := cliqueTransversalNumber_le_of_transversal huniv
    rw [Finset.card_univ, Fintype.card_fin] at hle
    exact hle
  | succ r =>
    let s : ℕ := r + 1
    have hs_eq : Nat.sqrt n = s := hs
    have hs_pos : 0 < s := Nat.succ_pos r
    by_cases hdeg : ∃ v : Fin n, s ≤ (G.neighborFinset v).card
    · obtain ⟨v, hv⟩ := hdeg
      have hle := cliqueTransversalNumber_le_of_transversal
        (isCliqueTransversal_compl_neighborFinset G v)
      rw [Finset.card_compl, Fintype.card_fin] at hle
      exact hle.trans (Nat.sub_le_sub_left hv n)
    · have hlt : ∀ v : Fin n, (G.neighborFinset v).card < s := by
        intro v
        by_contra hge
        exact hdeg ⟨v, Nat.le_of_not_lt hge⟩
      have hclosed : ∀ v : Fin n, (insert v (G.neighborFinset v)).card ≤ s := by
        intro v
        have hvnot : v ∉ G.neighborFinset v := G.notMem_neighborFinset_self v
        rw [Finset.card_insert_of_notMem hvnot]
        exact hlt v
      obtain ⟨I, hIindep, hImax⟩ := exists_max_indepSet G
      have hcover : (Finset.univ : Finset (Fin n)) ⊆
          I.biUnion (fun v => insert v (G.neighborFinset v)) := by
        intro w _
        rw [Finset.mem_biUnion]
        by_cases hwI : w ∈ I
        · exact ⟨w, hwI, Finset.mem_insert_self w _⟩
        · by_contra hnoNbr
          have hnoAdj : ∀ v ∈ I, ¬ G.Adj v w := by
            intro v hvI hadj
            apply hnoNbr
            refine ⟨v, hvI, Finset.mem_insert_of_mem ?_⟩
            exact (G.mem_neighborFinset v w).mpr hadj
          have hinsIndep := isIndepSet_insert hIindep hnoAdj
          have hleMax := hImax (insert w I) hinsIndep
          rw [Finset.card_insert_of_notMem hwI] at hleMax
          exact Nat.not_succ_le_self I.card hleMax
      have hn_le : n ≤ I.card * s := by
        calc n = (Finset.univ : Finset (Fin n)).card := (Fintype.card_fin n).symm
          _ ≤ (I.biUnion (fun v => insert v (G.neighborFinset v))).card :=
            Finset.card_le_card hcover
          _ ≤ ∑ v ∈ I, (insert v (G.neighborFinset v)).card := Finset.card_biUnion_le
          _ ≤ ∑ _v ∈ I, s := Finset.sum_le_sum (fun v _ => hclosed v)
          _ = I.card * s := by rw [Finset.sum_const, smul_eq_mul]
      have hss_le : s * s ≤ I.card * s := by
        calc s * s = Nat.sqrt n * Nat.sqrt n := by rw [hs_eq]
          _ ≤ n := Nat.sqrt_le n
          _ ≤ I.card * s := hn_le
      have hs_le_I : s ≤ I.card := Nat.le_of_mul_le_mul_right hss_le hs_pos
      exact (cliqueTransversalNumber_le_sub_of_isIndepSet hIindep).trans
        (Nat.sub_le_sub_left hs_le_I n)

end Erdos151

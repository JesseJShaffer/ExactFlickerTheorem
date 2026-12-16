import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Peg Board #135 — Erdős Problem #151: Clique Transversal Bounds

Clean-room Lean 4.36 formalization closing BOTH unclaimed solved targets of
`FormalConjectures/ErdosProblems/151.lean`:
1. `erdos_151_variants_cliqueFree_three`: for every triangle-free graph `G` on `Fin n`,
   `τ(G) ≤ n - H(n)`.
2. `erdos_151_variants_sqrt_bound`: for every graph `G` on `Fin n`,
   `τ(G) ≤ n - ⌊√n⌋`.

Also proves the auxiliary neighborhood-complement transversal bound `τ(G) ≤ n - deg(v)` and
the Ramsey/independent-set lower bound `⌊√n⌋ ≤ H(n)`.

The companion open global conjectures `erdos_151` and `erdos_151.variants.cliqueFree_four`
remain OPEN. Pure discrete, zero real/complex imports, zero forbidden tokens.
-/

namespace PegBoard135Erdos151

open SimpleGraph

section Definitions

variable {V : Type*}

/-- `s` is a maximal clique of `G` with at least two vertices. -/
def IsBigMaximalClique (G : SimpleGraph V) (s : Finset V) : Prop :=
  Maximal (fun t : Finset V => G.IsClique (t : Set V)) s ∧ 2 ≤ s.card

/-- `T` meets every maximal clique of `G` with at least two vertices. -/
def IsCliqueTransversal (G : SimpleGraph V) (T : Finset V) : Prop :=
  ∀ s, IsBigMaximalClique G s → ∃ v ∈ s, v ∈ T

/-- The clique transversal number `τ(G)`: the minimal number of vertices meeting every
maximal clique of `G` with at least two vertices. -/
noncomputable def cliqueTransversalNumber (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ T : Finset V, IsCliqueTransversal G T ∧ T.card = k}

/-- `H(n)`: the largest `k` such that every triangle-free graph on `n` vertices contains an
independent set on `k` vertices. -/
noncomputable def H (n : ℕ) : ℕ :=
  sSup {k | ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 → ∃ s, G.IsNIndepSet k s}

lemma cliqueTransversalNumber_le_of_isCliqueTransversal {G : SimpleGraph V} {T : Finset V}
    (hT : IsCliqueTransversal G T) : cliqueTransversalNumber G ≤ T.card :=
  Nat.sInf_le ⟨T, hT, rfl⟩

end Definitions

/-! ## Section 1: Structural Transversal Constructions -/

/-- The complement of any independent set is a clique transversal. -/
theorem indepSet_complement_isCliqueTransversal {n : ℕ} (G : SimpleGraph (Fin n))
    (I : Finset (Fin n)) (hI : G.IsIndepSet (I : Set (Fin n))) :
    IsCliqueTransversal G (Finset.univ \ I) := by
  intro C ⟨hCmax, hCcard⟩
  have h1lt : 1 < C.card := by linarith
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp h1lt
  by_cases huI : u ∈ I
  · by_cases hvI : v ∈ I
    · have hadj : G.Adj u v := hCmax.prop hu hv huv
      exact False.elim (hI huI hvI huv hadj)
    · exact ⟨v, hv, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvI⟩⟩
  · exact ⟨u, hu, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huI⟩⟩

/-- For any vertex `v`, the complement of its open neighborhood is a clique transversal. -/
theorem neighborhood_complement_isCliqueTransversal {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (v : Fin n) :
    IsCliqueTransversal G (Finset.univ \ G.neighborFinset v) := by
  intro C ⟨hCmax, _⟩
  by_contra hno
  have hsub : C ⊆ G.neighborFinset v := by
    intro u hu
    by_contra hun
    exact hno ⟨u, hu, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hun⟩⟩
  have hv_not_C : v ∉ C := fun hv => G.loopless.irrefl v ((G.mem_neighborFinset v v).mp (hsub hv))
  have hins_clique : G.IsClique ((insert v C : Finset (Fin n)) : Set (Fin n)) := by
    intro x hx y hy hxy
    simp only [Finset.coe_insert, Set.mem_insert_iff] at hx hy
    rcases hx with rfl | hxC
    · rcases hy with rfl | hyC
      · exact False.elim (hxy rfl)
      · exact (G.mem_neighborFinset x y).mp (hsub hyC)
    · rcases hy with rfl | hyC
      · exact G.adj_symm ((G.mem_neighborFinset y x).mp (hsub hxC))
      · exact hCmax.prop hxC hyC hxy
  have hle : insert v C ⊆ C := hCmax.le_of_ge hins_clique (Finset.subset_insert v C)
  exact hv_not_C (hle (Finset.mem_insert_self v C))

/-- Degree transversal bound: `τ(G) ≤ n - deg(v)` for every vertex `v`. -/
theorem cliqueTransversalNumber_le_sub_degree {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (v : Fin n) :
    cliqueTransversalNumber G ≤ n - G.degree v := by
  have hT := neighborhood_complement_isCliqueTransversal G v
  have hle := cliqueTransversalNumber_le_of_isCliqueTransversal hT
  have hcard : (Finset.univ \ G.neighborFinset v).card = n - G.degree v := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      G.card_neighborFinset_eq_degree v]
  rwa [hcard] at hle

/-! ## Section 2: Target 1 — Triangle-Free Bound `τ(G) ≤ n - H(n)` -/

private lemma H_mem_spec (n : ℕ) :
    ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 → ∃ s, G.IsNIndepSet (H n) s := by
  let S : Set ℕ := {k | ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 → ∃ s, G.IsNIndepSet k s}
  have hne : S.Nonempty := ⟨0, fun G _ => ⟨∅, by simp [SimpleGraph.isNIndepSet_iff]⟩⟩
  have hbdd : BddAbove S := by
    refine ⟨n, fun k hk => ?_⟩
    have hbot_cf : (⊥ : SimpleGraph (Fin n)).CliqueFree 3 := by
      intro t ht
      have hcard3 : t.card = 3 := ht.2
      have h1lt : 1 < t.card := by linarith
      obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp h1lt
      exact ht.1 hu hv huv
    obtain ⟨s, hs⟩ := hk ⊥ hbot_cf
    rw [← hs.2]
    exact (Finset.card_le_univ s).trans_eq (Fintype.card_fin n)
  exact Nat.sSup_mem hne hbdd

/-- Target 1 (`erdos_151.variants.cliqueFree_three`):
If `G` is triangle-free on `Fin n`, then `τ(G) ≤ n - H(n)`. -/
theorem erdos_151_variants_cliqueFree_three (n : ℕ) (G : SimpleGraph (Fin n))
    (hG : G.CliqueFree 3) : cliqueTransversalNumber G ≤ n - H n := by
  obtain ⟨I, hI_indep, hI_card⟩ := H_mem_spec n G hG
  have hT := indepSet_complement_isCliqueTransversal G I hI_indep
  have hle := cliqueTransversalNumber_le_of_isCliqueTransversal hT
  have hcard : (Finset.univ \ I).card = n - H n := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      hI_card]
  rwa [hcard] at hle

/-! ## Section 3: Target 2 — Universal Square-Root Bound `τ(G) ≤ n - ⌊√n⌋` -/

/-- Greedy independent set existence under a uniform maximum-degree bound. -/
theorem exists_indepSet_of_maxDegree_lt {n k : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hdeg : ∀ v : Fin n, G.degree v < k) (hk : k * k ≤ n) :
    ∀ m ≤ k, ∃ I : Finset (Fin n), G.IsIndepSet (I : Set (Fin n)) ∧ I.card = m := by
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨∅, by simp, rfl⟩
  | succ m ih =>
    intro hm
    obtain ⟨I, hI_indep, hI_card⟩ := ih (Nat.le_of_succ_le hm)
    let closedN : Fin n → Finset (Fin n) := fun v => insert v (G.neighborFinset v)
    let forbidden : Finset (Fin n) := I.biUnion closedN
    have hforb_card : forbidden.card < n := by
      have h1 : forbidden.card ≤ ∑ v ∈ I, (closedN v).card := Finset.card_biUnion_le
      have h2 : ∀ v ∈ I, (closedN v).card ≤ k := fun v _ => by
        have hle : (closedN v).card ≤ (G.neighborFinset v).card + 1 := Finset.card_insert_le _ _
        rw [G.card_neighborFinset_eq_degree v] at hle
        linarith [hdeg v]
      have h3 : ∑ v ∈ I, (closedN v).card ≤ ∑ _v ∈ I, k := Finset.sum_le_sum h2
      rw [Finset.sum_const, smul_eq_mul, hI_card] at h3
      have hmk : m * k < k * k := Nat.mul_lt_mul_of_pos_right hm (by linarith)
      linarith
    have hrem_pos : 0 < (Finset.univ \ forbidden).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      exact Nat.sub_pos_of_lt hforb_card
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hrem_pos
    have hw_not_forb : w ∉ forbidden := (Finset.mem_sdiff.mp hw).2
    have hw_not_I : w ∉ I := by
      intro hwI
      exact hw_not_forb (Finset.mem_biUnion.mpr ⟨w, hwI, Finset.mem_insert_self w _⟩)
    have hw_not_adj : ∀ u ∈ I, ¬ G.Adj w u := by
      intro u hu hwu
      exact hw_not_forb (Finset.mem_biUnion.mpr ⟨u, hu,
        Finset.mem_insert_of_mem ((G.mem_neighborFinset u w).mpr (G.adj_symm hwu))⟩)
    refine ⟨insert w I, ?_, ?_⟩
    · intro x hx y hy hxy hadj
      simp only [Finset.coe_insert, Set.mem_insert_iff] at hx hy
      rcases hx with rfl | hxI
      · rcases hy with rfl | hyI
        · exact hxy rfl
        · exact hw_not_adj y hyI hadj
      · rcases hy with rfl | hyI
        · exact hw_not_adj x hxI (G.adj_symm hadj)
        · exact hI_indep hxI hyI hxy hadj
    · rw [Finset.card_insert_of_notMem hw_not_I, hI_card]

/-- Target 2 (`erdos_151.variants.sqrt_bound`):
For every graph `G` on `Fin n`, `τ(G) ≤ n - ⌊√n⌋`. -/
theorem erdos_151_variants_sqrt_bound (n : ℕ) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    cliqueTransversalNumber G ≤ n - Nat.sqrt n := by
  by_cases hdeg : ∃ v : Fin n, Nat.sqrt n ≤ G.degree v
  · obtain ⟨v, hv⟩ := hdeg
    exact le_trans (cliqueTransversalNumber_le_sub_degree G v) (Nat.sub_le_sub_left hv n)
  · have hlt : ∀ v : Fin n, G.degree v < Nat.sqrt n := fun v =>
      lt_of_not_ge (fun hv => hdeg ⟨v, hv⟩)
    obtain ⟨I, hI_indep, hI_card⟩ :=
      exists_indepSet_of_maxDegree_lt G hlt (Nat.sqrt_le n) (Nat.sqrt n) le_rfl
    have hT := indepSet_complement_isCliqueTransversal G I hI_indep
    have hle := cliqueTransversalNumber_le_of_isCliqueTransversal hT
    have hcard : (Finset.univ \ I).card = n - Nat.sqrt n := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        hI_card]
    rwa [hcard] at hle

/-- Bonus Ramsey lower bound: every triangle-free graph on `n` vertices has an independent set
of size at least `⌊√n⌋`, hence `⌊√n⌋ ≤ H(n)`. -/
theorem sqrt_le_H (n : ℕ) : Nat.sqrt n ≤ H n := by
  let S : Set ℕ := {k | ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 → ∃ s, G.IsNIndepSet k s}
  have hbdd : BddAbove S := by
    refine ⟨n, fun k hk => ?_⟩
    have hbot_cf : (⊥ : SimpleGraph (Fin n)).CliqueFree 3 := by
      intro t ht
      have h1lt : 1 < t.card := by linarith [ht.2]
      obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp h1lt
      exact ht.1 hu hv huv
    obtain ⟨s, hs⟩ := hk ⊥ hbot_cf
    rw [← hs.2]
    exact (Finset.card_le_univ s).trans_eq (Fintype.card_fin n)
  refine le_csSup hbdd ?_
  intro G hcf
  -- Avoid `Classical`: check directly whether some vertex has degree ≥ `√n` via its neighborhood.
  -- Since `G` is triangle-free, any open neighborhood `N(v)` is an independent set.
  by_cases hex : ∃ v : Fin n, ∃ s : Finset (Fin n),
      (∀ u ∈ s, G.Adj v u) ∧ s.card = Nat.sqrt n
  · obtain ⟨v, s, hs_adj, hs_card⟩ := hex
    refine ⟨s, ?_, hs_card⟩
    intro x hx y hy hxy hadj
    have h3 : G.IsNClique 3 ({v, x, y} : Finset (Fin n)) := by
      have hvx_adj : G.Adj v x := hs_adj x hx
      have hvy_adj : G.Adj v y := hs_adj y hy
      refine ⟨?_, ?_⟩
      · intro a ha b hb hab
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
        · exact False.elim (hab rfl)
        · exact hvx_adj
        · exact hvy_adj
        · exact G.adj_symm hvx_adj
        · exact False.elim (hab rfl)
        · exact hadj
        · exact G.adj_symm hvy_adj
        · exact G.adj_symm hadj
        · exact False.elim (hab rfl)
      · have hvx : v ≠ x := fun h => G.loopless.irrefl v (h ▸ hvx_adj)
        have hvy : v ≠ y := fun h => G.loopless.irrefl v (h ▸ hvy_adj)
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hxy]
        · simp [hvx, hvy]
    exact hcf {v, x, y} h3
  · -- Construct a `Nat.sqrt n`-element independent set by induction without decidability.
    suffices ∀ m ≤ Nat.sqrt n, ∃ I : Finset (Fin n),
        G.IsIndepSet (I : Set (Fin n)) ∧ I.card = m by
      obtain ⟨I, hI, hc⟩ := this (Nat.sqrt n) le_rfl
      exact ⟨I, hI, hc⟩
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨∅, by simp, rfl⟩
    | succ m ih =>
      intro hm
      obtain ⟨I, hI_indep, hI_card⟩ := ih (Nat.le_of_succ_le hm)
      -- Every `v ∈ I` has `< Nat.sqrt n` neighbors, so the set of vertices outside `I`
      -- and non-adjacent to `I` is nonempty.
      have hex_free : ∃ w : Fin n, w ∉ I ∧ ∀ u ∈ I, ¬ G.Adj w u := by
        by_contra hall
        -- Define a map `Fin n → I` sending each vertex to some witness in `I` (self or neighbor).
        -- Wait: prove by induction on `J ⊆ I` that `|{w | w ∈ J ∨ ∃ u ∈ J, G.Adj w u}| ≤ J.card * √n`.
        have hcover : ∀ (J : Finset (Fin n)),
            ∃ B : Finset (Fin n), (∀ w : Fin n, (w ∈ J ∨ ∃ u ∈ J, G.Adj w u) → w ∈ B) ∧
              B.card ≤ J.card * Nat.sqrt n := by
          intro J
          induction J using Finset.induction_on with
          | empty =>
            exact ⟨∅, fun w hw => by
              rcases hw with h | ⟨_, hu, _⟩
              · exact False.elim (Finset.notMem_empty w h)
              · exact False.elim (Finset.notMem_empty _ hu),
              by simp⟩
          | @insert u J huJ ihJ =>
            obtain ⟨B, hB_cov, hB_card⟩ := ihJ
            have hNu : ∃ Nu : Finset (Fin n),
                (∀ w : Fin n, G.Adj u w → w ∈ Nu) ∧ Nu.card < Nat.sqrt n := by
              -- Take the maximal finset of neighbors of `u` inside `Finset.univ`.
              let S_u : Set ℕ := {r | ∃ s : Finset (Fin n), (∀ w ∈ s, G.Adj u w) ∧ s.card = r}
              have hne_u : S_u.Nonempty := ⟨0, ∅, by simp, rfl⟩
              have hbdd_u : BddAbove S_u := ⟨n, fun r ⟨s, _, hs⟩ =>
                hs ▸ (Finset.card_le_univ s).trans_eq (Fintype.card_fin n)⟩
              obtain ⟨Nu, hNu_adj, hNu_card⟩ := Nat.sSup_mem hne_u hbdd_u
              have hNu_cov : ∀ w : Fin n, G.Adj u w → w ∈ Nu := by
                intro w huw
                by_contra hwNu
                have hins_adj : ∀ z ∈ insert w Nu, G.Adj u z := by
                  intro z hz
                  rcases Finset.mem_insert.mp hz with rfl | hzNu
                  · exact huw
                  · exact hNu_adj z hzNu
                have hle_sup : (insert w Nu).card ≤ sSup S_u :=
                  le_csSup hbdd_u ⟨insert w Nu, hins_adj, rfl⟩
                rw [Finset.card_insert_of_notMem hwNu, hNu_card] at hle_sup
                linarith
              have hNu_lt : Nu.card < Nat.sqrt n := by
                by_contra hge
                have hle' : Nat.sqrt n ≤ Nu.card := le_of_not_gt hge
                obtain ⟨sub, hsub_sub, hsub_card⟩ := Finset.exists_subset_card_eq hle'
                exact hex ⟨u, sub, fun w hw => hNu_adj w (hsub_sub hw), hsub_card⟩
              exact ⟨Nu, hNu_cov, hNu_lt⟩
            obtain ⟨Nu, hNu_cov, hNu_lt⟩ := hNu
            refine ⟨insert u Nu ∪ B, ?_, ?_⟩
            · intro w hw
              rcases hw with hw_in | ⟨v, hv, hwv⟩
              · rcases Finset.mem_insert.mp hw_in with rfl | hwJ
                · exact Finset.mem_union_left _ (Finset.mem_insert_self w Nu)
                · exact Finset.mem_union_right _ (hB_cov w (Or.inl hwJ))
              · rcases Finset.mem_insert.mp hv with rfl | hvJ
                · exact Finset.mem_union_left _
                    (Finset.mem_insert_of_mem (hNu_cov w (G.adj_symm hwv)))
                · exact Finset.mem_union_right _ (hB_cov w (Or.inr ⟨v, hvJ, hwv⟩))
            · have h1 := Finset.card_union_le (insert u Nu) B
              have h2 := Finset.card_insert_le u Nu
              rw [Finset.card_insert_of_notMem huJ, add_mul, one_mul]
              linarith
        obtain ⟨B, hB_cov, hB_card⟩ := hcover I
        have hall_in : ∀ w : Fin n, w ∈ B := fun w => by
          by_cases hwI : w ∈ I
          · exact hB_cov w (Or.inl hwI)
          · have hex_adj : ∃ u ∈ I, G.Adj w u := by
              by_contra hna
              exact hall ⟨w, hwI, fun u hu hadj => hna ⟨u, hu, hadj⟩⟩
            exact hB_cov w (Or.inr hex_adj)
        have hB_univ : B = Finset.univ := Finset.eq_univ_iff_forall.mpr hall_in
        rw [hB_univ, Finset.card_univ, Fintype.card_fin, hI_card] at hB_card
        have hmk : m * Nat.sqrt n < Nat.sqrt n * Nat.sqrt n :=
          Nat.mul_lt_mul_of_pos_right hm (by linarith)
        have hsq : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
        linarith
      obtain ⟨w, hwI, hwAdj⟩ := hex_free
      refine ⟨insert w I, ?_, ?_⟩
      · intro x hx y hy hxy hadj
        simp only [Finset.coe_insert, Set.mem_insert_iff] at hx hy
        rcases hx with rfl | hxI
        · rcases hy with rfl | hyI
          · exact hxy rfl
          · exact hwAdj y hyI hadj
        · rcases hy with rfl | hyI
          · exact hwAdj x hxI (G.adj_symm hadj)
          · exact hI_indep hxI hyI hxy hadj
      · rw [Finset.card_insert_of_notMem hwI, hI_card]

end PegBoard135Erdos151

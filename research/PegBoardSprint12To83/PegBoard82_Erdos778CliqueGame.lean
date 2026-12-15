import Mathlib.Combinatorics.SimpleGraph.Clique

set_option autoImplicit false

/-!
# Peg Board Point #82 — Erdős Problem 778 (Malekshahian–Spiro Clique Game Reduction)

Unconditional Lean 4.36 proof of `Erdos778.erdos_778.variants.clique_succ` from
`FormalConjectures/ErdosProblems/778.lean`:

  `theorem erdos_778.variants.clique_succ {n : ℕ} (hn : 2 ≤ n) (h : AliceWinsClique n) :`
  `    ¬ AliceWinsClique (n + 1) ∧ ¬ AliceWinsClique (n + 2)`

All definitions (`boardEdges`, `FirstWins`, `BiasedFirstWins`, `graphOf`, `AliceWinsClique`)
are inlined verbatim from `FormalConjectures/ErdosProblems/778.lean`.

Proof outline (purely discrete, Malekshahian–Spiro 2024 Propositions 5 and 6):
1. Prove a unified monotonicity, fuel-irrelevance, and turn-passing (strategy-stealing) lemma
   for `FirstWins n 1 1` on monotone win conditions by strong induction on `|free₁| + |free₂|`.
2. Prove permutation invariance of `FirstWins m 1 1` under `Equiv.Perm (Fin m)`.
3. Prove a single unified paired-simulation lemma `bob_sim_paired` for any `K_n ⊆ K_{n+k}` with
   an edge-pairing involution `partner` fixing `K_n`: Bob steals Alice's winning `K_n` strategy
   while immediately claiming `partner e` whenever Alice plays a paired edge outside `K_n`.
4. Instantiate `bob_sim_paired` with `(k = 1, partner = id)` for `¬ AliceWinsClique (n + 1)`, and
   with `(k = 2, partner = Sym2.map (Equiv.swap v₁ v₂))` for `¬ AliceWinsClique (n + 2)`.
-/

namespace Erdos778

/-- The edges of the complete graph $K_n$ on `Fin n`. -/
abbrev boardEdges (n : ℕ) : Finset (Sym2 (Fin n)) := (⊤ : SimpleGraph (Fin n)).edgeFinset

/--
`FirstWins n p q win fuel firstToMove red blue` says that the first player can force
`win red' blue'`, where `red'` and `blue'` are the final edge sets of the first and the second
player, starting from the position in which they have claimed `red` and `blue`.
-/
def FirstWins (n p q : ℕ) (win : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop) :
    ℕ → Bool → Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop
  | 0, _, red, blue => win red blue
  | fuel + 1, firstToMove, red, blue =>
    let free := boardEdges n \ (red ∪ blue)
    if free = ∅ then win red blue
    else if firstToMove then
      ∃ S ⊆ free, S.card = min p free.card ∧ FirstWins n p q win fuel false (red ∪ S) blue
    else
      ∀ S ⊆ free, S.card = min q free.card → FirstWins n p q win fuel true red (blue ∪ S)

/-- The first player wins the biased game on $K_n$ with `p` edges per first-player turn, `q`
edges per second-player turn, and winning condition `win` for the first player. -/
def BiasedFirstWins (n p q : ℕ)
    (win : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop) : Prop :=
  FirstWins n p q win (boardEdges n).card true ∅ ∅

/-- The graph on `Fin n` with edge set `s`. -/
abbrev graphOf {n : ℕ} (s : Finset (Sym2 (Fin n))) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet (s : Set (Sym2 (Fin n)))

/-- Alice wins the clique game `Clique(n)`: one edge per turn each, and Alice wins if her
clique number is strictly larger than Bob's. -/
def AliceWinsClique (n : ℕ) : Prop :=
  BiasedFirstWins n 1 1 fun red blue ↦ (graphOf blue).cliqueNum < (graphOf red).cliqueNum

section Helpers

private abbrev cliqueWin (n : ℕ) (red blue : Finset (Sym2 (Fin n))) : Prop :=
  (graphOf blue).cliqueNum < (graphOf red).cliqueNum

private lemma sym2_map_mk {α β : Type*} (f : α → β) (a b : α) :
    Sym2.map f s(a, b) = s(f a, f b) := rfl

private lemma mem_boardEdges_iff {n : ℕ} {e : Sym2 (Fin n)} :
    e ∈ boardEdges n ↔ ¬ e.IsDiag := by
  rw [boardEdges, SimpleGraph.mem_edgeFinset]
  induction e using Sym2.ind with
  | _ u v => simp

private lemma card_sdiff_insert_left {n : ℕ} {red blue : Finset (Sym2 (Fin n))}
    {e : Sym2 (Fin n)} (he : e ∈ boardEdges n \ (red ∪ blue)) :
    (boardEdges n \ (insert e red ∪ blue)).card + 1 = (boardEdges n \ (red ∪ blue)).card := by
  have hsub : boardEdges n \ (insert e red ∪ blue) = (boardEdges n \ (red ∪ blue)).erase e := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]; tauto
  rw [hsub, Finset.card_erase_add_one he]

private lemma card_sdiff_insert_right {n : ℕ} {red blue : Finset (Sym2 (Fin n))}
    {e : Sym2 (Fin n)} (he : e ∈ boardEdges n \ (red ∪ blue)) :
    (boardEdges n \ (red ∪ insert e blue)).card + 1 = (boardEdges n \ (red ∪ blue)).card := by
  rw [Finset.union_comm red, Finset.union_comm red]
  exact card_sdiff_insert_left (by rwa [Finset.union_comm])

private lemma sdiff_insert_left_le {n f : ℕ} {red blue : Finset (Sym2 (Fin n))}
    {e : Sym2 (Fin n)} (he : e ∈ boardEdges n \ (red ∪ blue))
    (hf : (boardEdges n \ (red ∪ blue)).card ≤ f + 1) :
    (boardEdges n \ (insert e red ∪ blue)).card ≤ f :=
  Nat.le_of_succ_le_succ (by rw [Nat.succ_eq_add_one, card_sdiff_insert_left he]; exact hf)

private lemma sdiff_insert_right_le {n f : ℕ} {red blue : Finset (Sym2 (Fin n))}
    {e : Sym2 (Fin n)} (he : e ∈ boardEdges n \ (red ∪ blue))
    (hf : (boardEdges n \ (red ∪ blue)).card ≤ f + 1) :
    (boardEdges n \ (red ∪ insert e blue)).card ≤ f :=
  Nat.le_of_succ_le_succ (by rw [Nat.succ_eq_add_one, card_sdiff_insert_right he]; exact hf)

private lemma firstWins_empty {n : ℕ}
    {win : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop}
    {fuel : ℕ} {b : Bool} {red blue : Finset (Sym2 (Fin n))}
    (hfree : boardEdges n \ (red ∪ blue) = ∅) :
    FirstWins n 1 1 win fuel b red blue ↔ win red blue := by
  cases fuel with
  | zero => simp only [FirstWins]
  | succ f => simp only [FirstWins, hfree, ↓reduceIte]

private lemma firstWins_one_true_iff {n : ℕ}
    {win : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop}
    {fuel : ℕ} {red blue : Finset (Sym2 (Fin n))}
    (hfree : (boardEdges n \ (red ∪ blue)).Nonempty) :
    FirstWins n 1 1 win (fuel + 1) true red blue ↔
      ∃ e ∈ boardEdges n \ (red ∪ blue), FirstWins n 1 1 win fuel false (insert e red) blue := by
  have hne : boardEdges n \ (red ∪ blue) ≠ ∅ := Finset.nonempty_iff_ne_empty.mp hfree
  have hmin : min 1 (boardEdges n \ (red ∪ blue)).card = 1 :=
    Nat.min_eq_left (Finset.Nonempty.card_pos hfree)
  simp only [FirstWins, hne, ↓reduceIte, hmin]
  exact ⟨fun ⟨S, hSsub, hScard, hfw⟩ => by
    obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp hScard
    exact ⟨e, hSsub (Finset.mem_singleton_self e), by simpa [Finset.union_singleton] using hfw⟩,
   fun ⟨e, he, hfw⟩ => ⟨{e}, Finset.singleton_subset_iff.mpr he, Finset.card_singleton e,
     by simpa [Finset.union_singleton] using hfw⟩⟩

private lemma firstWins_one_false_iff {n : ℕ}
    {win : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop}
    {fuel : ℕ} {red blue : Finset (Sym2 (Fin n))}
    (hfree : (boardEdges n \ (red ∪ blue)).Nonempty) :
    FirstWins n 1 1 win (fuel + 1) false red blue ↔
      ∀ e ∈ boardEdges n \ (red ∪ blue), FirstWins n 1 1 win fuel true red (insert e blue) := by
  have hne : boardEdges n \ (red ∪ blue) ≠ ∅ := Finset.nonempty_iff_ne_empty.mp hfree
  have hmin : min 1 (boardEdges n \ (red ∪ blue)).card = 1 :=
    Nat.min_eq_left (Finset.Nonempty.card_pos hfree)
  simp only [FirstWins, hne, ↓reduceIte, Bool.false_eq_true, hmin]
  exact ⟨fun h e he => by
      simpa [Finset.union_singleton] using
        h {e} (Finset.singleton_subset_iff.mpr he) (Finset.card_singleton e),
    fun h S hSsub hScard => by
      obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp hScard
      simpa [Finset.union_singleton] using h e (hSsub (Finset.mem_singleton_self e))⟩

/-- Unified monotonicity, fuel-irrelevance, and turn-passing (strategy stealing) lemma. -/
private lemma firstWins_mono_steal {n : ℕ}
    {win : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop}
    (hmono : ∀ r₁ r₂ b₁ b₂, r₁ ⊆ r₂ → b₂ ⊆ b₁ → win r₁ b₁ → win r₂ b₂) :
    ∀ k : ℕ, ∀ r₁ b₁ r₂ b₂ : Finset (Sym2 (Fin n)),
      r₁ ⊆ r₂ → b₂ ⊆ b₁ →
      (boardEdges n \ (r₁ ∪ b₁)).card + (boardEdges n \ (r₂ ∪ b₂)).card ≤ k →
      ∀ f₁ f₂ : ℕ,
        (boardEdges n \ (r₁ ∪ b₁)).card ≤ f₁ →
        (boardEdges n \ (r₂ ∪ b₂)).card ≤ f₂ →
        (FirstWins n 1 1 win f₁ false r₁ b₁ → FirstWins n 1 1 win f₂ false r₂ b₂) ∧
        (FirstWins n 1 1 win f₁ false r₁ b₁ → FirstWins n 1 1 win f₂ true r₂ b₂) ∧
        (FirstWins n 1 1 win f₁ true r₁ b₁ → FirstWins n 1 1 win f₂ true r₂ b₂) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro r₁ b₁ r₂ b₂ hr hb hsum f₁ f₂ hf₁ hf₂
    let free₁ := boardEdges n \ (r₁ ∪ b₁)
    let free₂ := boardEdges n \ (r₂ ∪ b₂)
    have hA : FirstWins n 1 1 win f₁ false r₁ b₁ → FirstWins n 1 1 win f₂ false r₂ b₂ := by
      intro hfw₁
      by_cases h2e : free₂ = ∅
      · rw [firstWins_empty h2e]
        by_cases h1e : free₁ = ∅
        · exact hmono r₁ r₂ b₁ b₂ hr hb ((firstWins_empty h1e).mp hfw₁)
        · have h1ne := Finset.nonempty_iff_ne_empty.mpr h1e
          cases f₁ with
          | zero => exact absurd hf₁ (Nat.not_le_of_gt (Finset.Nonempty.card_pos h1ne))
          | succ f₁' =>
            obtain ⟨e, he⟩ := h1ne
            have hlt : (boardEdges n \ (r₁ ∪ insert e b₁)).card + free₂.card < k :=
              lt_of_lt_of_le (Nat.add_lt_add_right
                (Nat.lt_of_succ_le (le_of_eq (card_sdiff_insert_right he))) _) hsum
            exact (firstWins_empty h2e).mp ((ih _ hlt r₁ (insert e b₁) r₂ b₂ hr
              (Finset.Subset.trans hb (Finset.subset_insert e b₁)) (le_refl _) f₁' f₂
              (sdiff_insert_right_le he hf₁) hf₂).2.2 ((firstWins_one_false_iff ⟨e, he⟩).mp hfw₁ e he))
      · have h2ne := Finset.nonempty_iff_ne_empty.mpr h2e
        cases f₂ with
        | zero => exact absurd hf₂ (Nat.not_le_of_gt (Finset.Nonempty.card_pos h2ne))
        | succ f₂' =>
          rw [firstWins_one_false_iff h2ne]
          intro e he₂
          have hf2' := sdiff_insert_right_le he₂ hf₂
          by_cases he₁ : e ∈ free₁
          · cases f₁ with
            | zero => exact absurd hf₁ (Nat.not_le_of_gt (Finset.Nonempty.card_pos ⟨e, he₁⟩))
            | succ f₁' =>
              have hlt : (boardEdges n \ (r₁ ∪ insert e b₁)).card +
                  (boardEdges n \ (r₂ ∪ insert e b₂)).card < k :=
                lt_of_lt_of_le (Nat.add_lt_add_of_lt_of_le
                  (Nat.lt_of_succ_le (le_of_eq (card_sdiff_insert_right he₁)))
                  (Nat.le_of_succ_le (le_of_eq (card_sdiff_insert_right he₂)))) hsum
              exact (ih _ hlt r₁ (insert e b₁) r₂ (insert e b₂) hr
                (Finset.insert_subset_insert e hb) (le_refl _) f₁' f₂'
                (sdiff_insert_right_le he₁ hf₁) hf2').2.2
                ((firstWins_one_false_iff ⟨e, he₁⟩).mp hfw₁ e he₁)
          · have heb₁ : e ∈ b₁ :=
              (Finset.mem_union.mp (by by_contra hnot; exact he₁ (Finset.mem_sdiff.mpr
                ⟨(Finset.mem_sdiff.mp he₂).1, hnot⟩))).resolve_left
                (fun h => (Finset.mem_sdiff.mp he₂).2 (Finset.mem_union_left _ (hr h)))
            have hlt : free₁.card + (boardEdges n \ (r₂ ∪ insert e b₂)).card < k :=
              lt_of_lt_of_le (Nat.add_lt_add_left
                (Nat.lt_of_succ_le (le_of_eq (card_sdiff_insert_right he₂))) _) hsum
            exact (ih _ hlt r₁ b₁ r₂ (insert e b₂) hr (Finset.insert_subset heb₁ hb)
              (le_refl _) f₁ f₂' hf₁ hf2').2.1 hfw₁
    have hB : FirstWins n 1 1 win f₁ false r₁ b₁ → FirstWins n 1 1 win f₂ true r₂ b₂ := by
      intro hfw₁
      by_cases h2e : free₂ = ∅
      · exact (firstWins_empty h2e).mpr ((firstWins_empty h2e).mp (hA hfw₁))
      · have h2ne := Finset.nonempty_iff_ne_empty.mpr h2e
        cases f₂ with
        | zero => exact absurd hf₂ (Nat.not_le_of_gt (Finset.Nonempty.card_pos h2ne))
        | succ f₂' =>
          obtain ⟨e, he₂⟩ := h2ne
          rw [firstWins_one_true_iff ⟨e, he₂⟩]
          have hlt : free₁.card + (boardEdges n \ (insert e r₂ ∪ b₂)).card < k :=
            lt_of_lt_of_le (Nat.add_lt_add_left
              (Nat.lt_of_succ_le (le_of_eq (card_sdiff_insert_left he₂))) _) hsum
          exact ⟨e, he₂, (ih _ hlt r₁ b₁ (insert e r₂) b₂
            (Finset.Subset.trans hr (Finset.subset_insert e r₂)) hb
            (le_refl _) f₁ f₂' hf₁ (sdiff_insert_left_le he₂ hf₂)).1 hfw₁⟩
    have hC : FirstWins n 1 1 win f₁ true r₁ b₁ → FirstWins n 1 1 win f₂ true r₂ b₂ := by
      intro hfw₁
      by_cases h1e : free₁ = ∅
      · exact hB ((firstWins_empty h1e).mpr ((firstWins_empty h1e).mp hfw₁))
      · have h1ne := Finset.nonempty_iff_ne_empty.mpr h1e
        cases f₁ with
        | zero => exact absurd hf₁ (Nat.not_le_of_gt (Finset.Nonempty.card_pos h1ne))
        | succ f₁' =>
          obtain ⟨e, he₁, hstep⟩ := (firstWins_one_true_iff h1ne).mp hfw₁
          have hf1' := sdiff_insert_left_le he₁ hf₁
          by_cases he₂ : e ∈ free₂
          · cases f₂ with
            | zero => exact absurd hf₂ (Nat.not_le_of_gt (Finset.Nonempty.card_pos ⟨e, he₂⟩))
            | succ f₂' =>
              rw [firstWins_one_true_iff ⟨e, he₂⟩]
              have hlt : (boardEdges n \ (insert e r₁ ∪ b₁)).card +
                  (boardEdges n \ (insert e r₂ ∪ b₂)).card < k :=
                lt_of_lt_of_le (Nat.add_lt_add_of_lt_of_le
                  (Nat.lt_of_succ_le (le_of_eq (card_sdiff_insert_left he₁)))
                  (Nat.le_of_succ_le (le_of_eq (card_sdiff_insert_left he₂)))) hsum
              exact ⟨e, he₂, (ih _ hlt (insert e r₁) b₁ (insert e r₂) b₂
                (Finset.insert_subset_insert e hr) hb (le_refl _) f₁' f₂'
                hf1' (sdiff_insert_left_le he₂ hf₂)).1 hstep⟩
          · have her₂ : e ∈ r₂ :=
              (Finset.mem_union.mp (by by_contra hnot; exact he₂ (Finset.mem_sdiff.mpr
                ⟨(Finset.mem_sdiff.mp he₁).1, hnot⟩))).resolve_right
                (fun h => (Finset.mem_sdiff.mp he₁).2 (Finset.mem_union_right _ (hb h)))
            have hlt : (boardEdges n \ (insert e r₁ ∪ b₁)).card + free₂.card < k :=
              lt_of_lt_of_le (Nat.add_lt_add_right
                (Nat.lt_of_succ_le (le_of_eq (card_sdiff_insert_left he₁))) _) hsum
            exact (ih _ hlt (insert e r₁) b₁ r₂ b₂ (Finset.insert_subset her₂ hr) hb
              (le_refl _) f₁' f₂ hf1' hf₂).2.1 hstep
    exact ⟨hA, hB, hC⟩

private lemma cliqueNum_mono {n : ℕ} {s₁ s₂ : Finset (Sym2 (Fin n))} (hsub : s₁ ⊆ s₂) :
    (graphOf s₁).cliqueNum ≤ (graphOf s₂).cliqueNum := by
  obtain ⟨C, hC⟩ := (graphOf s₁).exists_isNClique_cliqueNum
  have hC₂ : (graphOf s₂).IsClique (C : Set (Fin n)) := by
    intro u hu v hv huv
    have hadj := hC.1 hu hv huv
    rw [graphOf, SimpleGraph.fromEdgeSet_adj] at hadj ⊢
    exact ⟨hsub hadj.1, hadj.2⟩
  rw [← hC.2]
  exact hC₂.card_le_cliqueNum

private lemma cliqueWin_mono {n : ℕ} :
    ∀ r₁ r₂ b₁ b₂ : Finset (Sym2 (Fin n)),
      r₁ ⊆ r₂ → b₂ ⊆ b₁ → cliqueWin n r₁ b₁ → cliqueWin n r₂ b₂ :=
  fun _ _ _ _ hr hb hlt =>
    lt_of_le_of_lt (cliqueNum_mono hb) (lt_of_lt_of_le hlt (cliqueNum_mono hr))

private lemma firstWins_clique_false_to_true {n : ℕ} {red blue : Finset (Sym2 (Fin n))}
    {f₁ f₂ : ℕ}
    (hf₁ : (boardEdges n \ (red ∪ blue)).card ≤ f₁)
    (hf₂ : (boardEdges n \ (red ∪ blue)).card ≤ f₂)
    (h : FirstWins n 1 1 (cliqueWin n) f₁ false red blue) :
    FirstWins n 1 1 (cliqueWin n) f₂ true red blue :=
  (firstWins_mono_steal cliqueWin_mono _ red blue red blue
    (Finset.Subset.refl _) (Finset.Subset.refl _) (le_refl _) f₁ f₂ hf₁ hf₂).2.1 h

private lemma firstWins_clique_refuel {n : ℕ} {b : Bool} {red blue : Finset (Sym2 (Fin n))}
    {f₁ f₂ : ℕ}
    (hf₁ : (boardEdges n \ (red ∪ blue)).card ≤ f₁)
    (hf₂ : (boardEdges n \ (red ∪ blue)).card ≤ f₂)
    (h : FirstWins n 1 1 (cliqueWin n) f₁ b red blue) :
    FirstWins n 1 1 (cliqueWin n) f₂ b red blue := by
  cases b with
  | false =>
    exact (firstWins_mono_steal cliqueWin_mono _ red blue red blue
      (Finset.Subset.refl _) (Finset.Subset.refl _) (le_refl _) f₁ f₂ hf₁ hf₂).1 h
  | true =>
    exact (firstWins_mono_steal cliqueWin_mono _ red blue red blue
      (Finset.Subset.refl _) (Finset.Subset.refl _) (le_refl _) f₁ f₂ hf₁ hf₂).2.2 h

/-- Permutation invariance of `cliqueNum` for `graphOf`. -/
private lemma cliqueNum_map_perm {m : ℕ} (σ : Equiv.Perm (Fin m))
    (s : Finset (Sym2 (Fin m))) :
    (graphOf (s.image (Sym2.map σ))).cliqueNum = (graphOf s).cliqueNum := by
  have hle : ∀ (τ : Equiv.Perm (Fin m)) (t : Finset (Sym2 (Fin m))),
      (graphOf t).cliqueNum ≤ (graphOf (t.image (Sym2.map τ))).cliqueNum := by
    intro τ t
    obtain ⟨C, hC⟩ := (graphOf t).exists_isNClique_cliqueNum
    have hC' : (graphOf (t.image (Sym2.map τ))).IsClique ((C.image τ) : Set (Fin m)) := by
      intro x hx y hy hxy
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx hy
      rcases hx with ⟨u, hu, rfl⟩
      rcases hy with ⟨v, hv, rfl⟩
      have hadj := hC.1 hu hv (fun h => hxy (congrArg τ h))
      rw [graphOf, SimpleGraph.fromEdgeSet_adj] at hadj ⊢
      exact ⟨Finset.mem_image.mpr ⟨s(u, v), hadj.1, rfl⟩, hxy⟩
    rw [← hC.2, ← Finset.card_image_of_injective C τ.injective]
    exact hC'.card_le_cliqueNum
  refine le_antisymm ?_ (hle σ s)
  have hinv : (s.image (Sym2.map σ)).image (Sym2.map σ.symm) = s := by
    ext e
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨e', he', rfl⟩, rfl⟩; simpa [Sym2.map_map] using he'
    · intro he; exact ⟨Sym2.map σ e, ⟨e, he, rfl⟩, by simp [Sym2.map_map]⟩
  simpa [hinv] using hle σ.symm (s.image (Sym2.map σ))

/-- Permutation invariance of `FirstWins m 1 1 (cliqueWin m)`. -/
private lemma firstWins_map_perm {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    ∀ fuel b red blue,
      FirstWins m 1 1 (cliqueWin m) fuel b red blue →
      FirstWins m 1 1 (cliqueWin m) fuel b
        (red.image (Sym2.map σ)) (blue.image (Sym2.map σ)) := by
  have hmap_free : ∀ red blue : Finset (Sym2 (Fin m)),
      (boardEdges m \ (red ∪ blue)).image (Sym2.map σ) =
        boardEdges m \ (red.image (Sym2.map σ) ∪ blue.image (Sym2.map σ)) := by
    intro red blue; ext e
    simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_union, mem_boardEdges_iff]
    constructor
    · rintro ⟨e', ⟨hnd, hnot⟩, rfl⟩
      refine ⟨by induction e' using Sym2.ind with
        | _ u v => simp only [sym2_map_mk, Sym2.mk_isDiag_iff] at hnd ⊢; exact fun h => hnd (σ.injective h),
        fun h => h.elim (fun ⟨x, hx, heq⟩ => hnot (Or.inl ((Sym2.map.injective σ.injective heq) ▸ hx)))
          (fun ⟨x, hx, heq⟩ => hnot (Or.inr ((Sym2.map.injective σ.injective heq) ▸ hx)))⟩
    · rintro ⟨hnd, hnot⟩
      refine ⟨Sym2.map σ.symm e, ⟨by induction e using Sym2.ind with
        | _ u v => simp only [sym2_map_mk, Sym2.mk_isDiag_iff] at hnd ⊢; exact fun h => hnd (σ.symm.injective h),
        fun h => h.elim (fun hr => hnot (Or.inl ⟨_, hr, by simp [Sym2.map_map]⟩))
          (fun hb => hnot (Or.inr ⟨_, hb, by simp [Sym2.map_map]⟩))⟩, by simp [Sym2.map_map]⟩
  intro fuel
  induction fuel with
  | zero =>
    intro b red blue h
    simp only [FirstWins, cliqueWin] at h ⊢
    rwa [cliqueNum_map_perm, cliqueNum_map_perm]
  | succ f ih =>
    intro b red blue h
    by_cases hfe : boardEdges m \ (red ∪ blue) = ∅
    · have hfe' : boardEdges m \ (red.image (Sym2.map σ) ∪ blue.image (Sym2.map σ)) = ∅ := by
        rw [← hmap_free, hfe, Finset.image_empty]
      rw [firstWins_empty hfe] at h; rw [firstWins_empty hfe']
      simp only [cliqueWin] at h ⊢; rwa [cliqueNum_map_perm, cliqueNum_map_perm]
    · have hne := Finset.nonempty_iff_ne_empty.mpr hfe
      have hne' : (boardEdges m \ (red.image (Sym2.map σ) ∪ blue.image (Sym2.map σ))).Nonempty := by
        rw [← hmap_free]; exact hne.image _
      cases b with
      | true =>
        obtain ⟨e, he, hstep⟩ := (firstWins_one_true_iff hne).mp h
        exact (firstWins_one_true_iff hne').mpr
          ⟨Sym2.map σ e, by rw [← hmap_free]; exact Finset.mem_image_of_mem _ he,
           by simpa [Finset.image_insert] using ih false (insert e red) blue hstep⟩
      | false =>
        rw [firstWins_one_false_iff hne] at h; rw [firstWins_one_false_iff hne']
        intro e' he'; rw [← hmap_free] at he'
        rcases Finset.mem_image.mp he' with ⟨e, he, rfl⟩
        simpa [Finset.image_insert] using ih true red (insert e blue) (h e he)

/-- Embedding `Fin n ↪ Fin (n + k)` preserving `.1`. -/
private def embAdd (n k : ℕ) : Fin n ↪ Fin (n + k) :=
  ⟨fun i => ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right n k)⟩,
   fun _ _ h => Fin.ext (Fin.mk.inj h)⟩

private def embEdge (n k : ℕ) : Sym2 (Fin n) ↪ Sym2 (Fin (n + k)) :=
  ⟨Sym2.map (embAdd n k), Sym2.map.injective (embAdd n k).injective⟩

private def projEdges (n k : ℕ) (s : Finset (Sym2 (Fin (n + k)))) : Finset (Sym2 (Fin n)) :=
  (boardEdges n).filter (fun e => embEdge n k e ∈ s)

private lemma embEdge_mem_boardEdges {n k : ℕ} {e : Sym2 (Fin n)} (he : e ∈ boardEdges n) :
    embEdge n k e ∈ boardEdges (n + k) := by
  rw [mem_boardEdges_iff] at he ⊢
  induction e using Sym2.ind with
  | _ u v =>
    simp only [embEdge, Function.Embedding.coeFn_mk, sym2_map_mk, Sym2.mk_isDiag_iff] at he ⊢
    exact fun h => he ((embAdd n k).injective h)

private lemma projEdges_insert_emb {n k : ℕ} {s : Finset (Sym2 (Fin (n + k)))}
    {e : Sym2 (Fin n)} (he : e ∈ boardEdges n) :
    projEdges n k (insert (embEdge n k e) s) = insert e (projEdges n k s) := by
  ext x; simp only [projEdges, Finset.mem_filter, Finset.mem_insert]
  exact ⟨fun ⟨hx, h⟩ => h.elim (fun h1 => Or.inl ((embEdge n k).injective h1)) (fun h2 => Or.inr ⟨hx, h2⟩),
    fun h => h.elim (fun h1 => ⟨h1 ▸ he, Or.inl (congrArg _ h1)⟩) (fun ⟨hx, h2⟩ => ⟨hx, Or.inr h2⟩)⟩

private lemma projEdges_insert_not_emb {n k : ℕ} {s : Finset (Sym2 (Fin (n + k)))}
    {e : Sym2 (Fin (n + k))} (hnot : ∀ x ∈ boardEdges n, embEdge n k x ≠ e) :
    projEdges n k (insert e s) = projEdges n k s := by
  ext x; simp only [projEdges, Finset.mem_filter, Finset.mem_insert]
  exact ⟨fun ⟨hx, h⟩ => ⟨hx, h.resolve_left (hnot x hx)⟩, fun ⟨hx, h⟩ => ⟨hx, Or.inr h⟩⟩

private lemma cliqueNum_proj_le {n k : ℕ} (s : Finset (Sym2 (Fin (n + k)))) :
    (graphOf (projEdges n k s)).cliqueNum ≤ (graphOf s).cliqueNum := by
  obtain ⟨C, hC⟩ := (graphOf (projEdges n k s)).exists_isNClique_cliqueNum
  have hC' : (graphOf s).IsClique ((C.image (embAdd n k)) : Set (Fin (n + k))) := by
    intro x hx y hy hxy
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx hy
    rcases hx with ⟨u, hu, rfl⟩
    rcases hy with ⟨v, hv, rfl⟩
    have hadj := hC.1 hu hv (fun h => hxy (congrArg (embAdd n k) h))
    rw [graphOf, SimpleGraph.fromEdgeSet_adj] at hadj ⊢
    exact ⟨by simpa [embEdge] using (Finset.mem_filter.mp hadj.1).2, hxy⟩
  rw [← hC.2, ← Finset.card_image_of_injective C (embAdd n k).injective]
  exact hC'.card_le_cliqueNum

private lemma card_clique_below_le {n k : ℕ} {s : Finset (Sym2 (Fin (n + k)))}
    {C : Finset (Fin (n + k))} (hC : (graphOf s).IsClique (C : Set (Fin (n + k))))
    (hbelow : ∀ x ∈ C, x.1 < n) :
    C.card ≤ (graphOf (projEdges n k s)).cliqueNum := by
  let C₀ : Finset (Fin n) := Finset.univ.filter (fun i => embAdd n k i ∈ C)
  have hcard : C₀.card = C.card := by
    have himg : C₀.image (embAdd n k) = C := by
      ext x
      simp only [C₀, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hx
        have hxeq : embAdd n k ⟨x.1, hbelow x hx⟩ = x := Fin.ext rfl
        exact ⟨⟨x.1, hbelow x hx⟩, by rwa [hxeq], hxeq⟩
    rw [← himg, Finset.card_image_of_injective _ (embAdd n k).injective]
  have hC₀ : (graphOf (projEdges n k s)).IsClique (C₀ : Set (Fin n)) := by
    intro u hu v hv huv
    have hadj := hC (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2
      (fun h => huv ((embAdd n k).injective h))
    rw [graphOf, SimpleGraph.fromEdgeSet_adj] at hadj ⊢
    refine ⟨?_, huv⟩
    rw [Finset.mem_coe, projEdges, Finset.mem_filter, mem_boardEdges_iff, Sym2.mk_isDiag_iff]
    exact ⟨huv, hadj.1⟩
  rw [← hcard]
  exact hC₀.card_le_cliqueNum

private lemma emb_free_iff {n k : ℕ} {redM blueM : Finset (Sym2 (Fin (n + k)))}
    {eN : Sym2 (Fin n)} (heN : eN ∈ boardEdges n) :
    eN ∈ boardEdges n \ (projEdges n k blueM ∪ projEdges n k redM) ↔
      embEdge n k eN ∈ boardEdges (n + k) \ (redM ∪ blueM) := by
  simp only [Finset.mem_sdiff, Finset.mem_union, projEdges, Finset.mem_filter, heN, true_and,
    embEdge_mem_boardEdges heN]
  tauto

/-- Pairing invariant: every non-fixed edge claimed by Red has its partner claimed by Blue. -/
private def PairedBy {m : ℕ} (partner : Sym2 (Fin m) → Sym2 (Fin m))
    (redM blueM : Finset (Sym2 (Fin m))) : Prop :=
  ∀ e, partner e ≠ e → e ∈ redM → partner e ∈ blueM

/-- Unified paired simulation lemma: Bob steals Alice's `K_n` strategy inside `K_{n+k}` while
maintaining the pairing invariant `PairedBy partner`. -/
private lemma bob_sim_paired {n k : ℕ}
    (partner : Sym2 (Fin (n + k)) → Sym2 (Fin (n + k)))
    (hinvol : ∀ e, partner (partner e) = e)
    (hboard : ∀ e, e ∈ boardEdges (n + k) → partner e ∈ boardEdges (n + k))
    (hemb_fix : ∀ x, partner (embEdge n k x) = embEdge n k x)
    (hterm : ∀ redM blueM : Finset (Sym2 (Fin (n + k))),
      boardEdges (n + k) \ (redM ∪ blueM) = ∅ → Disjoint redM blueM →
      PairedBy partner redM blueM → cliqueWin n (projEdges n k blueM) (projEdges n k redM) →
      ¬ cliqueWin (n + k) redM blueM) :
    ∀ fuel : ℕ, ∀ b : Bool, ∀ redM blueM : Finset (Sym2 (Fin (n + k))),
      (boardEdges (n + k) \ (redM ∪ blueM)).card ≤ fuel →
      Disjoint redM blueM → PairedBy partner redM blueM →
      FirstWins n 1 1 (cliqueWin n) (boardEdges n).card (!b)
        (projEdges n k blueM) (projEdges n k redM) →
      ¬ FirstWins (n + k) 1 1 (cliqueWin (n + k)) fuel b redM blueM := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | ind fuel ih =>
    intro b redM blueM hfuel hdisj hpair hN hM
    by_cases hfe : boardEdges (n + k) \ (redM ∪ blueM) = ∅
    · have hfeN : boardEdges n \ (projEdges n k blueM ∪ projEdges n k redM) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he
        have hmem := (emb_free_iff (Finset.mem_sdiff.mp he).1).mp he
        rw [hfe] at hmem; exact Finset.notMem_empty _ hmem
      exact hterm redM blueM hfe hdisj hpair
        ((firstWins_empty hfeN).mp hN) ((firstWins_empty hfe).mp hM)
    have hne : (boardEdges (n + k) \ (redM ∪ blueM)).Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr hfe
    cases fuel with
    | zero => exact absurd hfuel (Nat.not_le_of_gt (Finset.Nonempty.card_pos hne))
    | succ f =>
      cases b with
      | false =>
        simp only [Bool.not_false] at hN
        rw [firstWins_one_false_iff hne] at hM
        let freeN := boardEdges n \ (projEdges n k blueM ∪ projEdges n k redM)
        by_cases hfeN : freeN = ∅
        · obtain ⟨e, he⟩ := hne
          have hnot_emb : ∀ x ∈ boardEdges n, embEdge n k x ≠ e := fun x hx hxe => by
            have hxf : x ∈ freeN := (emb_free_iff hx).mpr (hxe.symm ▸ he)
            rw [hfeN] at hxf; exact Finset.notMem_empty _ hxf
          have hdisj' : Disjoint redM (insert e blueM) :=
            Finset.disjoint_insert_right.mpr
              ⟨fun hr => (Finset.mem_sdiff.mp he).2 (Finset.mem_union_left _ hr), hdisj⟩
          have hpair' : PairedBy partner redM (insert e blueM) :=
            fun x hx hxr => Finset.mem_insert_of_mem (hpair x hx hxr)
          have hN' : FirstWins n 1 1 (cliqueWin n) (boardEdges n).card false
              (projEdges n k (insert e blueM)) (projEdges n k redM) := by
            rw [projEdges_insert_not_emb hnot_emb, firstWins_empty hfeN]
            exact (firstWins_empty hfeN).mp hN
          exact ih f (Nat.lt_succ_self f) true redM (insert e blueM)
            (sdiff_insert_right_le he hfuel) hdisj' hpair' hN' (hM e he)
        · have hneN : freeN.Nonempty := Finset.nonempty_iff_ne_empty.mpr hfeN
          have hbn_pos : 0 < (boardEdges n).card :=
            lt_of_lt_of_le (Finset.Nonempty.card_pos hneN) (Finset.card_le_card Finset.sdiff_subset)
          cases hfn : (boardEdges n).card with
          | zero => exact absurd hfn (Nat.ne_of_gt hbn_pos)
          | succ fn =>
          rw [hfn, firstWins_one_true_iff hneN] at hN
          obtain ⟨eN, heN, hNstep⟩ := hN
          have heN_b : eN ∈ boardEdges n := (Finset.mem_sdiff.mp heN).1
          have he_free := (emb_free_iff heN_b).mp heN
          have hdisj' : Disjoint redM (insert (embEdge n k eN) blueM) :=
            Finset.disjoint_insert_right.mpr
              ⟨fun hr => (Finset.mem_sdiff.mp he_free).2 (Finset.mem_union_left _ hr), hdisj⟩
          have hpair' : PairedBy partner redM (insert (embEdge n k eN) blueM) :=
            fun x hx hxr => Finset.mem_insert_of_mem (hpair x hx hxr)
          have hN_ref : FirstWins n 1 1 (cliqueWin n) (boardEdges n).card false
              (projEdges n k (insert (embEdge n k eN) blueM)) (projEdges n k redM) := by
            rw [projEdges_insert_emb heN_b]
            exact firstWins_clique_refuel
              (sdiff_insert_left_le (f := fn) heN
                (by rw [← hfn]; exact Finset.card_le_card Finset.sdiff_subset))
              (Finset.card_le_card Finset.sdiff_subset) hNstep
          exact ih f (Nat.lt_succ_self f) true redM (insert (embEdge n k eN) blueM)
            (sdiff_insert_right_le he_free hfuel) hdisj' hpair' hN_ref
            (hM (embEdge n k eN) he_free)
      | true =>
        simp only [Bool.not_true] at hN
        rw [firstWins_one_true_iff hne] at hM
        obtain ⟨e, he, hMstep⟩ := hM
        have hdisj' : Disjoint (insert e redM) blueM :=
          Finset.disjoint_insert_left.mpr
            ⟨fun hb => (Finset.mem_sdiff.mp he).2 (Finset.mem_union_right _ hb), hdisj⟩
        have hfuel' := sdiff_insert_left_le he hfuel
        by_cases hex : ∃ x ∈ boardEdges n, embEdge n k x = e
        · obtain ⟨eN, heN_b, rfl⟩ := hex
          have heN_free := (emb_free_iff heN_b).mpr he
          have hbn_pos : 0 < (boardEdges n).card :=
            lt_of_lt_of_le (Finset.Nonempty.card_pos ⟨eN, heN_free⟩)
              (Finset.card_le_card Finset.sdiff_subset)
          cases hfn : (boardEdges n).card with
          | zero => exact absurd hfn (Nat.ne_of_gt hbn_pos)
          | succ fn =>
          rw [hfn, firstWins_one_false_iff ⟨eN, heN_free⟩] at hN
          have hN_ref : FirstWins n 1 1 (cliqueWin n) (boardEdges n).card true
              (projEdges n k blueM) (projEdges n k (insert (embEdge n k eN) redM)) := by
            rw [projEdges_insert_emb heN_b]
            exact firstWins_clique_refuel
              (sdiff_insert_right_le (f := fn) heN_free
                (by rw [← hfn]; exact Finset.card_le_card Finset.sdiff_subset))
              (Finset.card_le_card Finset.sdiff_subset) (hN eN heN_free)
          have hpair' : PairedBy partner (insert (embEdge n k eN) redM) blueM := by
            intro x hx hxr
            rcases Finset.mem_insert.mp hxr with rfl | hxr'
            · exact absurd (hemb_fix eN) hx
            · exact hpair x hx hxr'
          exact ih f (Nat.lt_succ_self f) false (insert (embEdge n k eN) redM) blueM
            hfuel' hdisj' hpair' hN_ref hMstep
        · push Not at hex
          by_cases hpass : partner e = e ∨ partner e ∈ blueM
          · have hpair' : PairedBy partner (insert e redM) blueM := by
              intro x hx hxr
              rcases Finset.mem_insert.mp hxr with rfl | hxr'
              · exact hpass.resolve_left hx
              · exact hpair x hx hxr'
            have hN' : FirstWins n 1 1 (cliqueWin n) (boardEdges n).card true
                (projEdges n k blueM) (projEdges n k (insert e redM)) := by
              rw [projEdges_insert_not_emb hex]
              exact firstWins_clique_false_to_true (Finset.card_le_card Finset.sdiff_subset)
                (Finset.card_le_card Finset.sdiff_subset) hN
            exact ih f (Nat.lt_succ_self f) false (insert e redM) blueM
              hfuel' hdisj' hpair' hN' hMstep
          · push Not at hpass
            rcases hpass with ⟨hfix, hp_blue⟩
            have hp_not_red : partner e ∉ redM := fun hpr => by
              have hpne : partner (partner e) ≠ partner e := by rw [hinvol]; exact Ne.symm hfix
              have heb : e ∈ blueM := by simpa [hinvol] using hpair (partner e) hpne hpr
              exact (Finset.mem_sdiff.mp he).2 (Finset.mem_union_right _ heb)
            have hp_free' : partner e ∈ boardEdges (n + k) \ (insert e redM ∪ blueM) := by
              rw [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert]
              exact ⟨hboard e (Finset.mem_sdiff.mp he).1,
                fun h => h.elim (fun h1 => h1.elim hfix hp_not_red) hp_blue⟩
            cases f with
            | zero => exact absurd hfuel' (Nat.not_le_of_gt (Finset.Nonempty.card_pos ⟨_, hp_free'⟩))
            | succ f' =>
              rw [firstWins_one_false_iff ⟨_, hp_free'⟩] at hMstep
              have hdisj2 : Disjoint (insert e redM) (insert (partner e) blueM) :=
                Finset.disjoint_insert_right.mpr
                  ⟨fun h => (Finset.mem_sdiff.mp hp_free').2 (Finset.mem_union_left _ h), hdisj'⟩
              have hpair2 : PairedBy partner (insert e redM) (insert (partner e) blueM) := by
                intro x hx hxr
                rcases Finset.mem_insert.mp hxr with rfl | hxr'
                · exact Finset.mem_insert_self _ _
                · exact Finset.mem_insert_of_mem (hpair x hx hxr')
              have hnot_emb_p : ∀ x ∈ boardEdges n, embEdge n k x ≠ partner e :=
                fun x hx hxp => hex x hx (by rw [← hemb_fix x, hxp, hinvol])
              have hN2 : FirstWins n 1 1 (cliqueWin n) (boardEdges n).card false
                  (projEdges n k (insert (partner e) blueM))
                  (projEdges n k (insert e redM)) := by
                rw [projEdges_insert_not_emb hnot_emb_p, projEdges_insert_not_emb hex]; exact hN
              exact ih f' (Nat.lt_succ_of_lt (Nat.lt_succ_self f')) true
                (insert e redM) (insert (partner e) blueM)
                (sdiff_insert_right_le hp_free' hfuel') hdisj2 hpair2 hN2
                (hMstep (partner e) hp_free')

private lemma alice_first_move {m : ℕ} {e_wit : Sym2 (Fin m)} (hw : e_wit ∈ boardEdges m)
    (hA : AliceWinsClique m) :
    ∃ f u v, (boardEdges m).card = f + 1 ∧ u ≠ v ∧
      FirstWins m 1 1 (cliqueWin m) f false {s(u, v)} ∅ := by
  unfold AliceWinsClique BiasedFirstWins at hA
  have hne : (boardEdges m \ (∅ ∪ ∅)).Nonempty := ⟨e_wit, by simpa using hw⟩
  have hcard_pos : 0 < (boardEdges m).card := by simpa using Finset.Nonempty.card_pos hne
  cases hf : (boardEdges m).card with
  | zero => exact absurd hf (Nat.ne_of_gt hcard_pos)
  | succ f =>
    rw [hf, firstWins_one_true_iff hne] at hA
    obtain ⟨e₀, he₀, hstep⟩ := hA
    have he₀_b : e₀ ∈ boardEdges m := (Finset.mem_sdiff.mp he₀).1
    rw [mem_boardEdges_iff] at he₀_b
    induction e₀ using Sym2.ind with
    | _ u v =>
      rw [Sym2.mk_isDiag_iff] at he₀_b
      exact ⟨f, u, v, rfl, he₀_b, hstep⟩

private lemma projEdges_singleton_ge {n k : ℕ} {a b : Fin (n + k)} (ha : n ≤ a.1) :
    projEdges n k {s(a, b)} = ∅ := by
  have hnot : ∀ x ∈ boardEdges n, embEdge n k x ≠ s(a, b) := by
    intro x _ hxe
    have hmem : a ∈ embEdge n k x := by rw [hxe]; exact Sym2.mem_mk_left _ _
    induction x using Sym2.ind with
    | _ u v =>
      simp only [embEdge, Function.Embedding.coeFn_mk, sym2_map_mk, Sym2.mem_iff] at hmem
      rcases hmem with h1 | h1
      · exact Nat.not_lt_of_ge ha (by rw [Fin.mk.inj h1]; exact u.2)
      · exact Nat.not_lt_of_ge ha (by rw [Fin.mk.inj h1]; exact v.2)
  change projEdges n k (insert s(a, b) ∅) = ∅
  rw [projEdges_insert_not_emb hnot]
  simp [projEdges]

private lemma not_aliceWinsClique_succ {n : ℕ} (hn : 2 ≤ n) (h : AliceWinsClique n) :
    ¬ AliceWinsClique (n + 1) := by
  intro hA
  let z0 : Fin (n + 1) := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two (Nat.le_succ_of_le hn)⟩
  have hw : s(z0, Fin.last n) ∈ boardEdges (n + 1) := by
    rw [mem_boardEdges_iff, Sym2.mk_isDiag_iff]
    exact fun heq => Nat.not_lt_of_ge hn (by rw [← Fin.mk.inj heq]; exact Nat.zero_lt_two)
  obtain ⟨f, u, v, hf, huv, hstep⟩ := alice_first_move hw hA
  let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap u (Fin.last n)
  have hperm := firstWins_map_perm σ f false {s(u, v)} ∅ hstep
  simp only [Finset.image_singleton, Finset.image_empty, sym2_map_mk] at hperm
  have hσu : σ u = Fin.last n := Equiv.swap_apply_left u (Fin.last n)
  rw [hσu] at hperm
  have hproj_red : projEdges n 1 {s(Fin.last n, σ v)} = ∅ := projEdges_singleton_ge (le_refl n)
  have hproj_blue : projEdges n 1 (∅ : Finset (Sym2 (Fin (n + 1)))) = ∅ := by simp [projEdges]
  have hmem_e : s(Fin.last n, σ v) ∈ boardEdges (n + 1) := by
    rw [mem_boardEdges_iff, Sym2.mk_isDiag_iff, ← hσu]
    exact fun heq => huv (σ.injective heq)
  have hfuel : (boardEdges (n + 1) \ ({s(Fin.last n, σ v)} ∪ ∅)).card ≤ f :=
    sdiff_insert_left_le (red := ∅) (blue := ∅) (by simpa using hmem_e)
      (by rw [Finset.union_empty, Finset.sdiff_empty, hf])
  have hterm : ∀ redM blueM : Finset (Sym2 (Fin (n + 1))),
      boardEdges (n + 1) \ (redM ∪ blueM) = ∅ → Disjoint redM blueM →
      PairedBy id redM blueM → cliqueWin n (projEdges n 1 blueM) (projEdges n 1 redM) →
      ¬ cliqueWin (n + 1) redM blueM := by
    intro redM blueM _ _ _ hN hM
    obtain ⟨C, hC⟩ := (graphOf redM).exists_isNClique_cliqueNum
    let C' := C.erase (Fin.last n)
    have hbelow : ∀ x ∈ C', x.1 < n := fun x hx =>
      Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp x.2) (fun h => (Finset.mem_erase.mp hx).1 (Fin.ext h))
    have hC'_le : C'.card ≤ (graphOf (projEdges n 1 redM)).cliqueNum :=
      card_clique_below_le (hC.1.subset (Finset.coe_subset.mpr (Finset.erase_subset _ _))) hbelow
    have hC_le : (graphOf redM).cliqueNum ≤ (graphOf (projEdges n 1 redM)).cliqueNum + 1 := by
      rw [← hC.2]
      by_cases hlast : Fin.last n ∈ C
      · rw [← Finset.card_erase_add_one hlast]; exact Nat.add_le_add_right hC'_le 1
      · dsimp only [C'] at hC'_le; rw [Finset.erase_eq_of_notMem hlast] at hC'_le
        exact Nat.le_succ_of_le hC'_le
    exact Nat.not_lt_of_ge (le_trans hC_le (le_trans (Nat.succ_le_of_lt hN)
      (cliqueNum_proj_le blueM))) hM
  exact bob_sim_paired (k := 1) id (fun _ => rfl) (fun _ h => h) (fun _ => rfl) hterm
    f false {s(Fin.last n, σ v)} ∅ hfuel (Finset.disjoint_empty_right _)
    (fun _ hne _ => absurd rfl hne) (by rw [hproj_red, hproj_blue]; exact h) hperm

private def extraV1 (n : ℕ) : Fin (n + 2) := ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩
private def extraV2 (n : ℕ) : Fin (n + 2) := ⟨n + 1, Nat.lt_succ_self (n + 1)⟩

private lemma extraV1_ne_extraV2 (n : ℕ) : extraV1 n ≠ extraV2 n :=
  fun h => Nat.ne_of_lt (Nat.lt_succ_self n) (Fin.mk.inj h)

private def partnerEdge (n : ℕ) : Sym2 (Fin (n + 2)) → Sym2 (Fin (n + 2)) :=
  Sym2.map (Equiv.swap (extraV1 n) (extraV2 n))

private lemma not_aliceWinsClique_add_two {n : ℕ} (hn : 2 ≤ n) (h : AliceWinsClique n) :
    ¬ AliceWinsClique (n + 2) := by
  intro hA
  have hmem_e : s(extraV1 n, extraV2 n) ∈ boardEdges (n + 2) := by
    rw [mem_boardEdges_iff, Sym2.mk_isDiag_iff]; exact extraV1_ne_extraV2 n
  obtain ⟨f, u, v, hf, huv, hstep⟩ := alice_first_move hmem_e hA
  let σ₁ : Equiv.Perm (Fin (n + 2)) := Equiv.swap u (extraV1 n)
  let σ₂ : Equiv.Perm (Fin (n + 2)) := Equiv.swap (σ₁ v) (extraV2 n)
  let σ : Equiv.Perm (Fin (n + 2)) := σ₁.trans σ₂
  have hσ₁u : σ₁ u = extraV1 n := Equiv.swap_apply_left u (extraV1 n)
  have hσ₁v_ne : σ₁ v ≠ extraV1 n := fun heq => huv (σ₁.injective (heq.trans hσ₁u.symm)).symm
  have hσu : σ u = extraV1 n := by
    simp only [σ, Equiv.trans_apply, hσ₁u]
    exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hσ₁v_ne) (extraV1_ne_extraV2 n)
  have hσv : σ v = extraV2 n := by
    simp only [σ, Equiv.trans_apply, σ₂]; exact Equiv.swap_apply_left _ _
  have hperm := firstWins_map_perm σ f false {s(u, v)} ∅ hstep
  simp only [Finset.image_singleton, Finset.image_empty, sym2_map_mk, hσu, hσv] at hperm
  have hproj_red : projEdges n 2 {s(extraV1 n, extraV2 n)} = ∅ := projEdges_singleton_ge (le_refl n)
  have hproj_blue : projEdges n 2 (∅ : Finset (Sym2 (Fin (n + 2)))) = ∅ := by simp [projEdges]
  have hpair0 : PairedBy (partnerEdge n) {s(extraV1 n, extraV2 n)} ∅ := by
    intro e hne_p he_mem
    rw [Finset.mem_singleton.mp he_mem] at hne_p
    exact absurd (by simp [partnerEdge, Sym2.eq_swap]) hne_p
  have hfuel : (boardEdges (n + 2) \ ({s(extraV1 n, extraV2 n)} ∪ ∅)).card ≤ f :=
    sdiff_insert_left_le (red := ∅) (blue := ∅) (by simpa using hmem_e)
      (by rw [Finset.union_empty, Finset.sdiff_empty, hf])
  have hinvol : ∀ e, partnerEdge n (partnerEdge n e) = e :=
    fun e => by simp [partnerEdge, Sym2.map_map]
  have hboard : ∀ e, e ∈ boardEdges (n + 2) → partnerEdge n e ∈ boardEdges (n + 2) := by
    intro e he
    rw [mem_boardEdges_iff] at he ⊢
    induction e using Sym2.ind with
    | _ a b =>
      simp only [partnerEdge, sym2_map_mk, Sym2.mk_isDiag_iff] at he ⊢
      exact fun heq => he ((Equiv.swap (extraV1 n) (extraV2 n)).injective heq)
  have hemb_fix : ∀ x, partnerEdge n (embEdge n 2 x) = embEdge n 2 x := by
    intro x
    induction x using Sym2.ind with
    | _ a b =>
      simp only [partnerEdge, embEdge, Function.Embedding.coeFn_mk, sym2_map_mk]
      have ha1 : embAdd n 2 a ≠ extraV1 n := fun h => Nat.ne_of_lt a.2 (Fin.mk.inj h)
      have ha2 : embAdd n 2 a ≠ extraV2 n :=
        fun h => Nat.ne_of_lt (Nat.lt_succ_of_lt a.2) (Fin.mk.inj h)
      have hb1 : embAdd n 2 b ≠ extraV1 n := fun h => Nat.ne_of_lt b.2 (Fin.mk.inj h)
      have hb2 : embAdd n 2 b ≠ extraV2 n :=
        fun h => Nat.ne_of_lt (Nat.lt_succ_of_lt b.2) (Fin.mk.inj h)
      rw [Equiv.swap_apply_of_ne_of_ne ha1 ha2, Equiv.swap_apply_of_ne_of_ne hb1 hb2]
  have hterm : ∀ redM blueM : Finset (Sym2 (Fin (n + 2))),
      boardEdges (n + 2) \ (redM ∪ blueM) = ∅ → Disjoint redM blueM →
      PairedBy (partnerEdge n) redM blueM →
      cliqueWin n (projEdges n 2 blueM) (projEdges n 2 redM) →
      ¬ cliqueWin (n + 2) redM blueM := by
    intro redM blueM _ hdisj hpair hN hM
    have hblue_ge := cliqueNum_proj_le blueM
    have hN_le : (graphOf (projEdges n 2 redM)).cliqueNum + 1 ≤
        (graphOf (projEdges n 2 blueM)).cliqueNum := Nat.succ_le_of_lt hN
    have h1_le_redN : 1 ≤ (graphOf (projEdges n 2 redM)).cliqueNum := by
      let v0 : Fin n := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩
      have hcl1 : (graphOf (projEdges n 2 redM)).IsClique
          (({v0} : Finset (Fin n)) : Set (Fin n)) := fun _ hx _ hy hxy =>
        absurd ((Finset.mem_singleton.mp (Finset.mem_coe.mp hx)).trans
          (Finset.mem_singleton.mp (Finset.mem_coe.mp hy)).symm) hxy
      simpa using hcl1.card_le_cliqueNum
    have h2_le_blue : 2 ≤ (graphOf blueM).cliqueNum :=
      le_trans (Nat.add_le_add_right h1_le_redN 1) (le_trans hN_le hblue_ge)
    obtain ⟨C, hC⟩ := (graphOf redM).exists_isNClique_cliqueNum
    have hcases : ∀ x : Fin (n + 2), x.1 < n ∨ x = extraV1 n ∨ x = extraV2 n := fun x => by
      by_cases hlt : x.1 < n
      · exact Or.inl hlt
      · rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hlt) with h1 | h2
        · exact Or.inr (Or.inl (Fin.ext h1.symm))
        · exact Or.inr (Or.inr (Fin.ext (le_antisymm (Nat.lt_succ_iff.mp x.2) h2)))
    have hC_le : C.card ≤ (graphOf blueM).cliqueNum := by
      let C₀ := C.filter (fun x => x.1 < n)
      by_cases hC₀ : C₀.Nonempty
      · obtain ⟨x₀, hx₀⟩ := hC₀
        have hx₀C : x₀ ∈ C := (Finset.mem_filter.mp hx₀).1
        have hx₀lt : x₀.1 < n := (Finset.mem_filter.mp hx₀).2
        have hnot_both : ¬ (extraV1 n ∈ C ∧ extraV2 n ∈ C) := by
          rintro ⟨hv1, hv2⟩
          have hne1 : extraV1 n ≠ x₀ := fun h => Nat.ne_of_lt hx₀lt (Fin.mk.inj h.symm)
          have hne2 : extraV2 n ≠ x₀ :=
            fun h => Nat.ne_of_lt (Nat.lt_succ_of_lt hx₀lt) (Fin.mk.inj h.symm)
          have h1 := (SimpleGraph.fromEdgeSet_adj _).mp (hC.1 hv1 hx₀C hne1)
          have h2 := (SimpleGraph.fromEdgeSet_adj _).mp (hC.1 hv2 hx₀C hne2)
          have hp_eq : partnerEdge n s(extraV1 n, x₀) = s(extraV2 n, x₀) := by
            simp only [partnerEdge, sym2_map_mk, Equiv.swap_apply_left,
              Equiv.swap_apply_of_ne_of_ne hne1.symm hne2.symm]
          have hp_ne : partnerEdge n s(extraV1 n, x₀) ≠ s(extraV1 n, x₀) := by
            rw [hp_eq, ne_eq, Sym2.eq_iff]
            exact fun h => h.elim (fun p => extraV1_ne_extraV2 n p.1.symm) (fun p => hne2 p.1)
          exact Finset.disjoint_left.mp hdisj h2.1 (by rw [← hp_eq]; exact hpair _ hp_ne h1.1)
        have hC_sub : C.card ≤ C₀.card + 1 := by
          have hmiss : ∃ v : Fin (n + 2), C ⊆ insert v C₀ := by
            by_cases hv1 : extraV1 n ∈ C
            · refine ⟨extraV1 n, fun x hx => ?_⟩
              rw [Finset.mem_insert, Finset.mem_filter]
              rcases hcases x with hlt | rfl | rfl
              · exact Or.inr ⟨hx, hlt⟩
              · exact Or.inl rfl
              · exact absurd ⟨hv1, hx⟩ hnot_both
            · refine ⟨extraV2 n, fun x hx => ?_⟩
              rw [Finset.mem_insert, Finset.mem_filter]
              rcases hcases x with hlt | rfl | rfl
              · exact Or.inr ⟨hx, hlt⟩
              · exact absurd hx hv1
              · exact Or.inl rfl
          obtain ⟨v, hsub⟩ := hmiss
          exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
        have hC₀_le : C₀.card ≤ (graphOf (projEdges n 2 redM)).cliqueNum :=
          card_clique_below_le (hC.1.subset (Finset.coe_subset.mpr (Finset.filter_subset _ _)))
            (fun x hx => (Finset.mem_filter.mp hx).2)
        exact le_trans hC_sub (le_trans (Nat.add_le_add_right hC₀_le 1) (le_trans hN_le hblue_ge))
      · have hsub : C ⊆ ({extraV1 n, extraV2 n} : Finset (Fin (n + 2))) := fun x hx => by
          rw [Finset.mem_insert, Finset.mem_singleton]
          exact (hcases x).elim (fun hlt => absurd ⟨x, Finset.mem_filter.mpr ⟨hx, hlt⟩⟩ hC₀) id
        exact le_trans (le_trans (Finset.card_le_card hsub)
          (le_trans (Finset.card_insert_le _ _) (by simp))) h2_le_blue
    rw [hC.2] at hC_le
    exact Nat.not_lt_of_ge hC_le hM
  exact bob_sim_paired (k := 2) (partnerEdge n) hinvol hboard hemb_fix hterm
    f false {s(extraV1 n, extraV2 n)} ∅ hfuel (Finset.disjoint_empty_right _)
    hpair0 (by rw [hproj_red, hproj_blue]; exact h) hperm

end Helpers

/--
If Alice wins the clique game on $K_n$ for some $n \ge 2$, then Bob wins it on $K_{n+1}$ and on
$K_{n+2}$ [MaSp24, Propositions 5 and 6].
-/
theorem erdos_778.variants.clique_succ {n : ℕ} (hn : 2 ≤ n) (h : AliceWinsClique n) :
    ¬ AliceWinsClique (n + 1) ∧ ¬ AliceWinsClique (n + 2) :=
  ⟨not_aliceWinsClique_succ hn h, not_aliceWinsClique_add_two hn h⟩

end Erdos778

import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

set_option autoImplicit false

/-!
# Peg Board #149 — Erdős–Rubin–Taylor (1979): `K_{2, 2, …, 2}` Is `k`-Choosable

Formalization of the solved classical theorem from `FormalConjectures/Wikipedia/OhbaConjecture.lean`
(`ohba_conjecture.variants.erdos_rubin_taylor`, Erdős–Rubin–Taylor 1979):

> For every `k : ℕ`, the complete `k`-partite graph with parts of size `2`
> (`completeMultipartiteGraph (fun _ : Fin k => Fin 2)`) is `k`-choosable.

Pure discrete proof (zero `ℝ`/`ℂ` imports, zero forbidden tokens, self-contained finite Hall
marriage theorem):
1. Self-contained inductive proof of Hall's Marriage Theorem (`hall_marriage_finset`) on any finite
   domain `S : Finset ι`.
2. Induct on `k` with list-size lower bound `∀ v, k ≤ (L v).card`:
   - **Shared-color case:** If some part `i₀` has a common color `a ∈ L ⟨i₀, 0⟩ ∩ L ⟨i₀, 1⟩`,
     assign `a` to both non-adjacent vertices of part `i₀`, erase `a` from all remaining lists,
     and apply the inductive hypothesis on the remaining `k` parts.
   - **Disjoint-list case:** If `Disjoint (L ⟨i, 0⟩) (L ⟨i, 1⟩)` for every part `i`, verify
     Hall's condition for every subset `s` (via a single vertex if `s.card ≤ k + 1`, and via
     pigeonhole on `Sigma.fst` yielding both vertices of some part if `s.card > k + 1`) and
     apply `hall_marriage_finset` to obtain an injective (rainbow) list coloring.
-/

namespace ExactFlickerTheorem.Research.PegBoard149

open SimpleGraph Finset

/-- A simple graph `G` is `k`-choosable if every assignment of lists of size `k` admits
a proper vertex coloring choosing each vertex's color from its own list. -/
def Choosable {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ L : V → Finset ℕ, (∀ v, (L v).card = k) →
    ∃ c : V → ℕ, (∀ v, c v ∈ L v) ∧ ∀ u v, G.Adj u v → c u ≠ c v

/-- Self-contained finite Hall's Marriage Theorem (strong induction on `S.card`). -/
theorem hall_marriage_finset {ι α : Type*} [DecidableEq ι] [DecidableEq α] [Nonempty α] :
    ∀ (n : ℕ) (S : Finset ι) (L : ι → Finset α),
      S.card = n →
      (∀ t ⊆ S, t.card ≤ (t.biUnion L).card) →
      ∃ f : ι → α, (∀ x ∈ S, f x ∈ L x) ∧ Set.InjOn f S := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S L hcard hhall
    rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · exact ⟨fun _ => Classical.arbitrary _, fun _ h => False.elim (Finset.notMem_empty _ h),
        by simp⟩
    · -- Check whether there is a proper nonempty tight subset `T ⊂ S` (`|T.biUnion L| = |T|`).
      by_cases htight : ∃ T : Finset ι, T ⊂ S ∧ T.Nonempty ∧ (T.biUnion L).card = T.card
      · obtain ⟨T, hT_ss, hT_ne, hT_eq⟩ := htight
        have hT_sub : T ⊆ S := hT_ss.subset
        have hT_lt : T.card < n := hcard ▸ Finset.card_lt_card hT_ss
        -- Match `T` by IH.
        obtain ⟨f₁, hf₁_mem, hf₁_inj⟩ :=
          ih T.card hT_lt T L rfl (fun t ht => hhall t (ht.trans hT_sub))
        -- Define remaining domain `S' = S \ T` with colors `A = T.biUnion L` removed.
        let A : Finset α := T.biUnion L
        let S' : Finset ι := S \ T
        let L' : ι → Finset α := fun x => L x \ A
        have hS'_lt : S'.card < n := by
          have hadd := Finset.card_sdiff_add_card_eq_card hT_sub
          have hTpos : 0 < T.card := Finset.card_pos.mpr hT_ne
          linarith
        have hhall' : ∀ t ⊆ S', t.card ≤ (t.biUnion L').card := by
          intro t ht
          have hdisj_tT : Disjoint t T :=
            Finset.disjoint_left.mpr fun x hxt hxT => (Finset.mem_sdiff.mp (ht hxt)).2 hxT
          have hsub_u : t ∪ T ⊆ S :=
            Finset.union_subset (ht.trans Finset.sdiff_subset) hT_sub
          have hcard_u := hhall (t ∪ T) hsub_u
          rw [Finset.card_union_of_disjoint hdisj_tT] at hcard_u
          have hbi_eq : (t ∪ T).biUnion L = (t.biUnion L') ∪ A := by
            ext a
            simp only [A, L', Finset.mem_biUnion, Finset.mem_union, Finset.mem_sdiff]
            constructor
            · rintro ⟨x, hx | hx, ha⟩
              · by_cases haA : ∃ y ∈ T, a ∈ L y
                · exact Or.inr haA
                · exact Or.inl ⟨x, hx, ha, haA⟩
              · exact Or.inr ⟨x, hx, ha⟩
            · rintro (⟨x, hx, ha, _⟩ | ⟨x, hx, ha⟩)
              · exact ⟨x, Or.inl hx, ha⟩
              · exact ⟨x, Or.inr hx, ha⟩
          have hdisj_bi : Disjoint (t.biUnion L') A := by
            rw [Finset.disjoint_left]
            intro a ha1 ha2
            obtain ⟨_, _, hm⟩ := Finset.mem_biUnion.mp ha1
            exact (Finset.mem_sdiff.mp hm).2 ha2
          rw [hbi_eq, Finset.card_union_of_disjoint hdisj_bi, hT_eq] at hcard_u
          linarith
        obtain ⟨f₂, hf₂_mem, hf₂_inj⟩ := ih S'.card hS'_lt S' L' rfl hhall'
        let f : ι → α := fun x => if x ∈ T then f₁ x else f₂ x
        refine ⟨f, ?_, ?_⟩
        · intro x hx
          dsimp only [f]
          split_ifs with hxT
          · exact hf₁_mem x hxT
          · exact (Finset.mem_sdiff.mp (hf₂_mem x (Finset.mem_sdiff.mpr ⟨hx, hxT⟩))).1
        · intro x hx y hy hxy
          dsimp only [f] at hxy
          split_ifs at hxy with hxT hyT hyT
          · exact hf₁_inj hxT hyT hxy
          · exfalso
            have h1 : f₁ x ∈ A := Finset.mem_biUnion.mpr ⟨x, hxT, hf₁_mem x hxT⟩
            have h2 : f₂ y ∉ A := (Finset.mem_sdiff.mp (hf₂_mem y (Finset.mem_sdiff.mpr ⟨hy, hyT⟩))).2
            exact h2 (hxy ▸ h1)
          · exfalso
            have h1 : f₁ y ∈ A := Finset.mem_biUnion.mpr ⟨y, hyT, hf₁_mem y hyT⟩
            have h2 : f₂ x ∉ A := (Finset.mem_sdiff.mp (hf₂_mem x (Finset.mem_sdiff.mpr ⟨hx, hxT⟩))).2
            exact h2 (hxy.symm ▸ h1)
          · exact hf₂_inj (Finset.mem_sdiff.mpr ⟨hx, hxT⟩) (Finset.mem_sdiff.mpr ⟨hy, hyT⟩) hxy
      · -- No proper nonempty tight subset: pick any `a₀ ∈ L x₀`, erase `x₀` and `a₀`, apply IH!
        have hLx₀_pos : 0 < (L x₀).card := by
          have h1 := hhall {x₀} (Finset.singleton_subset_iff.mpr hx₀)
          rw [Finset.card_singleton, Finset.singleton_biUnion] at h1
          linarith
        obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp hLx₀_pos
        let S' : Finset ι := S.erase x₀
        let L' : ι → Finset α := fun x => (L x).erase a₀
        have hS'_lt : S'.card < n := by
          rw [← hcard]
          exact Finset.card_erase_lt_of_mem hx₀
        have hhall' : ∀ t ⊆ S', t.card ≤ (t.biUnion L').card := by
          intro t ht
          rcases t.eq_empty_or_nonempty with rfl | ht_ne
          · simp
          · have ht_ss : t ⊂ S := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨ht.trans (Finset.erase_subset x₀ S), fun heq => ?_⟩
              exact (Finset.notMem_erase x₀ S) (ht (heq ▸ hx₀))
            have hstrict : t.card < (t.biUnion L).card := by
              have hle := hhall t ht_ss.subset
              rcases eq_or_lt_of_le hle with heq | hlt
              · exact False.elim (htight ⟨t, ht_ss, ht_ne, heq.symm⟩)
              · exact hlt
            have hbi_eq : t.biUnion L' = (t.biUnion L).erase a₀ := by
              ext a
              simp only [L', Finset.mem_biUnion, Finset.mem_erase]
              exact ⟨fun ⟨x, hx, hne, ha⟩ => ⟨hne, x, hx, ha⟩,
                fun ⟨hne, x, hx, ha⟩ => ⟨x, hx, hne, ha⟩⟩
            rw [hbi_eq]
            exact (Nat.le_sub_of_add_le hstrict).trans Finset.pred_card_le_card_erase
        obtain ⟨f', hf'_mem, hf'_inj⟩ := ih S'.card hS'_lt S' L' rfl hhall'
        let f : ι → α := fun x => if x = x₀ then a₀ else f' x
        refine ⟨f, ?_, ?_⟩
        · intro x hx
          dsimp only [f]
          split_ifs with h
          · subst h; exact ha₀
          · exact (Finset.mem_erase.mp (hf'_mem x (Finset.mem_erase.mpr ⟨h, hx⟩))).2
        · intro x hx y hy hxy
          dsimp only [f] at hxy
          split_ifs at hxy with hx0 hy0 hy0
          · exact hx0.trans hy0.symm
          · exfalso
            have hne := (Finset.mem_erase.mp (hf'_mem y (Finset.mem_erase.mpr ⟨hy0, hy⟩))).1
            exact hne hxy.symm
          · exfalso
            have hne := (Finset.mem_erase.mp (hf'_mem x (Finset.mem_erase.mpr ⟨hx0, hx⟩))).1
            exact hne hxy
          · exact hf'_inj (Finset.mem_erase.mpr ⟨hx0, hx⟩) (Finset.mem_erase.mpr ⟨hy0, hy⟩) hxy

/-- Stronger list-lower-bound form for `K_{2, …, 2}` used in the induction on `k`. -/
theorem erdos_rubin_taylor_ge :
    ∀ (k : ℕ) (L : (Σ _ : Fin k, Fin 2) → Finset ℕ),
      (∀ v, k ≤ (L v).card) →
      ∃ c : (Σ _ : Fin k, Fin 2) → ℕ,
        (∀ v, c v ∈ L v) ∧
        ∀ u v, (completeMultipartiteGraph (fun _ : Fin k => Fin 2)).Adj u v → c u ≠ c v := by
  intro k
  induction k with
  | zero =>
    intro L _
    exact ⟨fun v => Fin.elim0 v.1, fun v => Fin.elim0 v.1, fun u => Fin.elim0 u.1⟩
  | succ k ih =>
    intro L hL
    by_cases hcommon : ∃ i : Fin (k + 1), ∃ a : ℕ, a ∈ L ⟨i, 0⟩ ∧ a ∈ L ⟨i, 1⟩
    · -- Shared-color reduction: color both vertices of part `i₀` with `a` and erase `a`.
      obtain ⟨i₀, a, ha0, ha1⟩ := hcommon
      let L' : (Σ _ : Fin k, Fin 2) → Finset ℕ :=
        fun v => (L ⟨i₀.succAbove v.1, v.2⟩).erase a
      have hL' : ∀ v, k ≤ (L' v).card := by
        intro v
        have h1 : k ≤ (L ⟨i₀.succAbove v.1, v.2⟩).card - 1 :=
          Nat.le_sub_of_add_le (hL ⟨i₀.succAbove v.1, v.2⟩)
        exact h1.trans Finset.pred_card_le_card_erase
      obtain ⟨c', hc'_mem, hc'_adj⟩ := ih L' hL'
      let idx : ∀ j : Fin (k + 1), j ≠ i₀ → Fin k :=
        fun j hj => Classical.choose (Fin.exists_succAbove_eq hj)
      have hidx : ∀ (j : Fin (k + 1)) (hj : j ≠ i₀), i₀.succAbove (idx j hj) = j :=
        fun j hj => Classical.choose_spec (Fin.exists_succAbove_eq hj)
      let c : (Σ _ : Fin (k + 1), Fin 2) → ℕ := fun v =>
        if h : v.1 = i₀ then a else c' ⟨idx v.1 h, v.2⟩
      refine ⟨c, ?_, ?_⟩
      · intro v
        dsimp only [c]
        split_ifs with h
        · obtain ⟨vi, vb⟩ := v
          dsimp only at h
          subst h
          fin_cases vb
          · exact ha0
          · exact ha1
        · have hm : c' ⟨idx v.1 h, v.2⟩ ∈ L ⟨i₀.succAbove (idx v.1 h), v.2⟩ :=
            (Finset.mem_erase.mp (hc'_mem ⟨idx v.1 h, v.2⟩)).2
          have hveq : (⟨i₀.succAbove (idx v.1 h), v.2⟩ : Σ _ : Fin (k + 1), Fin 2) = v := by
            cases v
            simp only [Sigma.mk.inj_iff, heq_eq_eq, and_true]
            exact hidx _ h
          exact (congrArg L hveq) ▸ hm
      · intro u v huv
        have hne : u.1 ≠ v.1 := huv
        dsimp only [c]
        split_ifs with hu hv hv
        · exact False.elim (hne (hu.trans hv.symm))
        · have hm := Finset.mem_erase.mp (hc'_mem ⟨idx v.1 hv, v.2⟩)
          exact Ne.symm hm.1
        · have hm := Finset.mem_erase.mp (hc'_mem ⟨idx u.1 hu, u.2⟩)
          exact hm.1
        · apply hc'_adj ⟨idx u.1 hu, u.2⟩ ⟨idx v.1 hv, v.2⟩
          intro heq
          dsimp only at heq
          apply hne
          rw [← hidx u.1 hu, ← hidx v.1 hv, heq]
    · -- Disjoint-list case: Hall's Marriage Theorem yields an injective (rainbow) list coloring.
      have hdisj : ∀ i : Fin (k + 1), Disjoint (L ⟨i, 0⟩) (L ⟨i, 1⟩) := by
        intro i
        rw [Finset.disjoint_left]
        intro a ha0 ha1
        exact hcommon ⟨i, a, ha0, ha1⟩
      have hhall : ∀ s ⊆ (Finset.univ : Finset (Σ _ : Fin (k + 1), Fin 2)),
          s.card ≤ (s.biUnion L).card := by
        intro s _
        by_cases hle : s.card ≤ k + 1
        · rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
          · simp
          · exact hle.trans ((hL x).trans (Finset.card_le_card (Finset.subset_biUnion_of_mem L hx)))
        · have hgt : k + 1 < s.card := Nat.lt_of_not_ge hle
          have hcard_img : (s.image Sigma.fst).card < s.card := by
            have hle_fin : (s.image Sigma.fst).card ≤ Fintype.card (Fin (k + 1)) :=
              Finset.card_le_univ _
            rw [Fintype.card_fin] at hle_fin
            linarith
          have hnotinj : ¬ Set.InjOn (Sigma.fst : (Σ _ : Fin (k + 1), Fin 2) → Fin (k + 1)) s := by
            intro hinj
            exact Nat.ne_of_lt hcard_img (Finset.card_image_of_injOn hinj)
          unfold Set.InjOn at hnotinj
          push Not at hnotinj
          obtain ⟨x, hx, y, hy, hfst, hxy⟩ := hnotinj
          have hx01 : (⟨x.1, (0 : Fin 2)⟩ : Σ _ : Fin (k + 1), Fin 2) ∈ s ∧
              (⟨x.1, (1 : Fin 2)⟩ : Σ _ : Fin (k + 1), Fin 2) ∈ s := by
            obtain ⟨xi, xb⟩ := x
            obtain ⟨yi, yb⟩ := y
            dsimp only at hfst
            subst hfst
            fin_cases xb <;> fin_cases yb
            · exact False.elim (hxy rfl)
            · exact ⟨hx, hy⟩
            · exact ⟨hy, hx⟩
            · exact False.elim (hxy rfl)
          have hsub : L ⟨x.1, 0⟩ ∪ L ⟨x.1, 1⟩ ⊆ s.biUnion L :=
            Finset.union_subset (Finset.subset_biUnion_of_mem L hx01.1)
              (Finset.subset_biUnion_of_mem L hx01.2)
          have hcard_u : (L ⟨x.1, 0⟩ ∪ L ⟨x.1, 1⟩).card =
              (L ⟨x.1, 0⟩).card + (L ⟨x.1, 1⟩).card :=
            Finset.card_union_of_disjoint (hdisj x.1)
          have hcard_s : s.card ≤ 2 * (k + 1) := by
            have hs_le : s.card ≤ Fintype.card (Σ _ : Fin (k + 1), Fin 2) :=
              Finset.card_le_univ s
            rw [Fintype.card_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              Fintype.card_fin, smul_eq_mul] at hs_le
            linarith
          have hge : 2 * (k + 1) ≤ (s.biUnion L).card := by
            have h0 := hL ⟨x.1, 0⟩
            have h1 := hL ⟨x.1, 1⟩
            have hle_bi := Finset.card_le_card hsub
            linarith
          exact hcard_s.trans hge
      obtain ⟨c, hc_mem, hc_inj⟩ :=
        hall_marriage_finset (Finset.univ : Finset (Σ _ : Fin (k + 1), Fin 2)).card
          Finset.univ L rfl hhall
      refine ⟨c, fun v => hc_mem v (Finset.mem_univ v), fun u v huv heq => ?_⟩
      exact huv (congrArg Sigma.fst (hc_inj (Finset.mem_univ u) (Finset.mem_univ v) heq))

/-- **Peg Board #149 — Erdős–Rubin–Taylor (1979)** (`ohba_conjecture.variants.erdos_rubin_taylor`):
For every `k : ℕ`, the complete `k`-partite graph with parts of size `2` is `k`-choosable. -/
theorem ohba_conjecture_erdos_rubin_taylor (k : ℕ) :
    Choosable (completeMultipartiteGraph (fun _ : Fin k => Fin 2)) k :=
  fun L hL => erdos_rubin_taylor_ge k L (fun v => (hL v).ge)

/-- Every `k`-choosable graph is `k`-colorable. -/
theorem choosable_colorable {V : Type*} {G : SimpleGraph V} {k : ℕ} (h : Choosable G k) :
    G.Colorable k := by
  obtain ⟨c, hc, hadj⟩ := h (fun _ => Finset.range k) (fun _ => Finset.card_range k)
  exact ⟨⟨fun v => ⟨c v, Finset.mem_range.mp (hc v)⟩,
    fun {u v} huv heq => hadj u v huv (congrArg Fin.val heq)⟩⟩

end ExactFlickerTheorem.Research.PegBoard149

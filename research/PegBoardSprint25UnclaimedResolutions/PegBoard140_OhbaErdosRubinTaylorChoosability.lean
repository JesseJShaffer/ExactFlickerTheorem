import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Peg Board #140 — Erdős–Rubin–Taylor Choosability of `K_{2,2,...,2}` (`OhbaConjecture.lean`)

Full pure-discrete formalization of the Erdős–Rubin–Taylor Theorem (1979) that the
complete multipartite graph `K_{2,2,...,2}` with `k` parts of size `2` is `k`-choosable,
together with its exact choice number `ch(K_{2,2,...,2}) = k`, closing the unclaimed
`research solved` target `ohba_conjecture.variants.erdos_rubin_taylor` from
`FormalConjectures/Wikipedia/OhbaConjecture.lean`.

Includes a self-contained pure-discrete Halmos–Vaughan proof of Finite Hall's Marriage
Theorem over `Finset`. Companion theorem `ohba_conjecture` (Noel–Reed–Wu 2015) is not
claimed by this module.
-/

open SimpleGraph Finset

namespace PegBoard140_OhbaErdosRubinTaylorChoosability

variable {V : Type*}

/-- `G` is `k`-choosable if for every assignment `L` of a list of `k` colours to each
vertex there is a proper colouring `c` with `c v ∈ L v` for all `v`. -/
def Choosable (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ L : V → Finset ℕ, (∀ v, (L v).card = k) →
    ∃ c : V → ℕ, (∀ v, c v ∈ L v) ∧ ∀ u v, G.Adj u v → c u ≠ c v

/-- The choice number (list chromatic number) `ch(G)`: the least `k` for which `G` is
`k`-choosable. -/
noncomputable def choiceNumber (G : SimpleGraph V) : ℕ :=
  sInf {k | Choosable G k}

/-- A `k`-choosable graph is `k`-colourable (take the constant list `{0, ..., k - 1}`). -/
lemma Choosable.colorable {G : SimpleGraph V} {k : ℕ} (h : Choosable G k) : G.Colorable k := by
  obtain ⟨c, hc, hadj⟩ := h (fun _ => Finset.range k) (fun _ => Finset.card_range k)
  refine ⟨⟨fun v => ⟨c v, Finset.mem_range.mp (hc v)⟩, fun {u v} huv heq => hadj u v huv ?_⟩⟩
  exact congrArg Fin.val heq

/-- Every `k`-choosable graph is `k`-colourable, so `χ(G) ≤ ch(G)`. -/
theorem chromaticNumber_le_choiceNumber [Fintype V] (G : SimpleGraph V)
    (h : ∃ k, Choosable G k) : G.chromaticNumber ≤ choiceNumber G :=
  (Choosable.colorable (G := G) (Nat.sInf_mem (s := {k | Choosable G k}) h)).chromaticNumber_le

/-- Deterministically trims a `Finset ℕ` down to its `k` smallest elements. -/
private def trimFinset : ℕ → Finset ℕ → Finset ℕ
  | 0, _ => ∅
  | k + 1, s =>
      if h : s.Nonempty then
        insert (s.min' h) (trimFinset k (s.erase (s.min' h)))
      else ∅

private lemma trimFinset_subset : ∀ (k : ℕ) (s : Finset ℕ), trimFinset k s ⊆ s
  | 0, _ => Finset.empty_subset _
  | k + 1, s => by
      simp only [trimFinset]
      split_ifs with h
      · exact Finset.insert_subset (Finset.min'_mem s h)
          ((trimFinset_subset k (s.erase (s.min' h))).trans (Finset.erase_subset _ _))
      · exact Finset.empty_subset _

private lemma card_trimFinset : ∀ (k : ℕ) (s : Finset ℕ), k ≤ s.card → (trimFinset k s).card = k
  | 0, _, _ => rfl
  | k + 1, s, hcard => by
      have hne : s.Nonempty := Finset.card_pos.mp (Nat.lt_of_lt_of_le (Nat.succ_pos k) hcard)
      simp only [trimFinset, hne, ↓reduceDIte]
      have hnotmem : s.min' hne ∉ trimFinset k (s.erase (s.min' hne)) := fun hm =>
        (Finset.notMem_erase (s.min' hne) s) (trimFinset_subset k _ hm)
      rw [Finset.card_insert_of_notMem hnotmem]
      have hcard' : k ≤ (s.erase (s.min' hne)).card := by
        rw [Finset.card_erase_of_mem (Finset.min'_mem s hne)]
        exact Nat.le_sub_one_of_lt hcard
      rw [card_trimFinset k _ hcard']

/-- Monotonicity of list assignments: to colour from lists of size at least `k`,
it suffices to have `Choosable G k`. -/
lemma choosable_of_ge_lists {G : SimpleGraph V} {k : ℕ}
    (h : Choosable G k) (L : V → Finset ℕ) (hL : ∀ v, k ≤ (L v).card) :
    ∃ c : V → ℕ, (∀ v, c v ∈ L v) ∧ ∀ u v, G.Adj u v → c u ≠ c v := by
  let L' : V → Finset ℕ := fun v => trimFinset k (L v)
  obtain ⟨c, hc, hadj⟩ := h L' (fun v => card_trimFinset k (L v) (hL v))
  exact ⟨c, fun v => trimFinset_subset k (L v) (hc v), hadj⟩

/-! ### Part 1: Self-contained Halmos–Vaughan Finite Hall's Marriage Theorem -/

/-- Halmos–Vaughan induction core for Hall's Marriage Theorem over finite sets. -/
private lemma hall_marriage_aux {ι α : Type*} [DecidableEq ι] [DecidableEq α] [Nonempty α] :
    ∀ n : ℕ, ∀ (s : Finset ι) (t : ι → Finset α),
      s.card = n →
      (∀ u ⊆ s, u.card ≤ (u.biUnion t).card) →
      ∃ f : ι → α, (∀ i ∈ s, f i ∈ t i) ∧ Set.InjOn f s := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro s t hscard hhall
    rcases s.eq_empty_or_nonempty with rfl | hne
    · obtain ⟨a⟩ := ‹Nonempty α›
      exact ⟨fun _ => a, fun _ hi => absurd hi (Finset.notMem_empty _),
        fun _ hi => absurd hi (Finset.notMem_empty _)⟩
    · by_cases htight : ∃ u : Finset ι, u ⊂ s ∧ u.Nonempty ∧ u.card = (u.biUnion t).card
      · obtain ⟨u, hus, hune, hueq⟩ := htight
        have hu_lt : u.card < n := hscard ▸ Finset.card_lt_card hus
        have hu_hall : ∀ v ⊆ u, v.card ≤ (v.biUnion t).card := fun v hv =>
          hhall v (hv.trans hus.subset)
        obtain ⟨f₁, hf₁_mem, hf₁_inj⟩ := ih u.card hu_lt u t rfl hu_hall
        let T : Finset α := u.biUnion t
        let s' : Finset ι := s \ u
        let t' : ι → Finset α := fun i => t i \ T
        have hs'_card_add : s'.card + u.card = s.card := by
          rw [Finset.card_sdiff_of_subset hus.subset]
          exact Nat.sub_add_cancel (Finset.card_le_card hus.subset)
        have hs'_lt : s'.card < n := by
          have hpos : 0 < u.card := Finset.card_pos.mpr hune
          linarith
        have hs'_hall : ∀ v ⊆ s', v.card ≤ (v.biUnion t').card := by
          intro v hv
          have hdisj : Disjoint u v :=
            Finset.disjoint_of_subset_right hv Finset.disjoint_sdiff
          have huv_sub : u ∪ v ⊆ s := Finset.union_subset hus.subset (hv.trans Finset.sdiff_subset)
          have h1 : u.card + v.card ≤ ((u ∪ v).biUnion t).card := by
            rw [← Finset.card_union_of_disjoint hdisj]
            exact hhall (u ∪ v) huv_sub
          have hbiu : (u ∪ v).biUnion t = T ∪ v.biUnion t' := by
            ext a
            simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_sdiff, T, t']
            constructor
            · rintro ⟨i, hi | hi, hai⟩
              · exact Or.inl ⟨i, hi, hai⟩
              · by_cases haT : ∃ j ∈ u, a ∈ t j
                · exact Or.inl haT
                · exact Or.inr ⟨i, hi, hai, haT⟩
            · rintro (⟨i, hi, hai⟩ | ⟨i, hi, hai, _⟩)
              · exact ⟨i, Or.inl hi, hai⟩
              · exact ⟨i, Or.inr hi, hai⟩
          have hdisjT : Disjoint T (v.biUnion t') := by
            rw [Finset.disjoint_left]
            intro a haT hav
            simp only [Finset.mem_biUnion, Finset.mem_sdiff, t'] at hav
            obtain ⟨_, _, _, hnotT⟩ := hav
            exact hnotT haT
          rw [hbiu, Finset.card_union_of_disjoint hdisjT] at h1
          have hTcard : T.card = u.card := hueq.symm
          linarith
        obtain ⟨f₂, hf₂_mem, hf₂_inj⟩ := ih s'.card hs'_lt s' t' rfl hs'_hall
        let f : ι → α := fun i => if i ∈ u then f₁ i else f₂ i
        have hf_mem : ∀ i ∈ s, f i ∈ t i := by
          intro i hi
          by_cases hiu : i ∈ u
          · simp only [f, hiu, ↓reduceIte]
            exact hf₁_mem i hiu
          · simp only [f, hiu, ↓reduceIte]
            have his' : i ∈ s' := Finset.mem_sdiff.mpr ⟨hi, hiu⟩
            exact (Finset.mem_sdiff.mp (hf₂_mem i his')).1
        have hf_inj : Set.InjOn f s := by
          intro i hi j hj hij
          by_cases hiu : i ∈ u <;> by_cases hju : j ∈ u
          · simp only [f, hiu, hju, ↓reduceIte] at hij
            exact hf₁_inj hiu hju hij
          · exfalso
            simp only [f, hiu, hju, ↓reduceIte] at hij
            have hjs' : j ∈ s' := Finset.mem_sdiff.mpr ⟨hj, hju⟩
            have hfj_notT : f₂ j ∉ T := (Finset.mem_sdiff.mp (hf₂_mem j hjs')).2
            have hfi_T : f₁ i ∈ T := Finset.mem_biUnion.mpr ⟨i, hiu, hf₁_mem i hiu⟩
            exact hfj_notT (hij ▸ hfi_T)
          · exfalso
            simp only [f, hiu, hju, ↓reduceIte] at hij
            have his' : i ∈ s' := Finset.mem_sdiff.mpr ⟨hi, hiu⟩
            have hfi_notT : f₂ i ∉ T := (Finset.mem_sdiff.mp (hf₂_mem i his')).2
            have hfj_T : f₁ j ∈ T := Finset.mem_biUnion.mpr ⟨j, hju, hf₁_mem j hju⟩
            exact hfi_notT (hij.symm ▸ hfj_T)
          · simp only [f, hiu, hju, ↓reduceIte] at hij
            exact hf₂_inj (Finset.mem_sdiff.mpr ⟨hi, hiu⟩) (Finset.mem_sdiff.mpr ⟨hj, hju⟩) hij
        exact ⟨f, hf_mem, hf_inj⟩
      · push Not at htight
        obtain ⟨i₀, hi₀s⟩ := hne
        have hti₀_pos : 0 < (t i₀).card := by
          have h1 := hhall {i₀} (Finset.singleton_subset_iff.mpr hi₀s)
          simpa using h1
        obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp hti₀_pos
        let s' : Finset ι := s.erase i₀
        let t' : ι → Finset α := fun i => (t i).erase a₀
        have hs'_card : s'.card + 1 = n := hscard ▸ Finset.card_erase_add_one hi₀s
        have hs'_lt : s'.card < n := by linarith
        have hs'_hall : ∀ u ⊆ s', u.card ≤ (u.biUnion t').card := by
          intro u hu
          rcases u.eq_empty_or_nonempty with rfl | hune
          · simp
          · have hus : u ⊂ s := by
              refine Finset.ssubset_iff_subset_ne.mpr ⟨hu.trans (Finset.erase_subset _ _), ?_⟩
              intro heq
              have hi₀u : i₀ ∈ u := heq ▸ hi₀s
              exact (Finset.notMem_erase i₀ s) (hu hi₀u)
            have hle : u.card ≤ (u.biUnion t).card := hhall u hus.subset
            have hne_card : u.card ≠ (u.biUnion t).card := htight u hus hune
            have hstrict : u.card + 1 ≤ (u.biUnion t).card :=
              Nat.lt_of_le_of_ne hle hne_card
            have herase_sub : (u.biUnion t).erase a₀ ⊆ u.biUnion t' := by
              intro a ha
              obtain ⟨ha_ne, ha_biu⟩ := Finset.mem_erase.mp ha
              obtain ⟨i, hi, hai⟩ := Finset.mem_biUnion.mp ha_biu
              exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_erase.mpr ⟨ha_ne, hai⟩⟩
            have hcard_er : (u.biUnion t).card - 1 ≤ ((u.biUnion t).erase a₀).card := by
              by_cases hm : a₀ ∈ u.biUnion t
              · rw [Finset.card_erase_of_mem hm]
              · rw [Finset.erase_eq_of_notMem hm]
                exact Nat.sub_le _ _
            have hcard_le : ((u.biUnion t).erase a₀).card ≤ (u.biUnion t').card :=
              Finset.card_le_card herase_sub
            exact (Nat.le_sub_one_of_lt hstrict).trans (hcard_er.trans hcard_le)
        obtain ⟨f', hf'_mem, hf'_inj⟩ := ih s'.card hs'_lt s' t' rfl hs'_hall
        let f : ι → α := fun i => if i = i₀ then a₀ else f' i
        refine ⟨f, ?_, ?_⟩
        · intro i hi
          by_cases heq : i = i₀
          · subst heq
            simpa [f] using ha₀
          · simp only [f, heq, ↓reduceIte]
            exact Finset.mem_of_mem_erase (hf'_mem i (Finset.mem_erase.mpr ⟨heq, hi⟩))
        · intro i hi j hj hij
          by_cases h1 : i = i₀ <;> by_cases h2 : j = i₀
          · exact h1.trans h2.symm
          · exfalso
            simp only [f, h1, h2, ↓reduceIte] at hij
            have hmem := hf'_mem j (Finset.mem_erase.mpr ⟨h2, hj⟩)
            exact (Finset.mem_erase.mp hmem).1 hij.symm
          · exfalso
            simp only [f, h1, h2, ↓reduceIte] at hij
            have hmem := hf'_mem i (Finset.mem_erase.mpr ⟨h1, hi⟩)
            exact (Finset.mem_erase.mp hmem).1 hij
          · simp only [f, h1, h2, ↓reduceIte] at hij
            exact hf'_inj (Finset.mem_erase.mpr ⟨h1, hi⟩) (Finset.mem_erase.mpr ⟨h2, hj⟩) hij

/-- **Finite Hall's Marriage Theorem** (Halmos–Vaughan 1950): if every subset `u ⊆ s` has
`u.card ≤ (u.biUnion t).card`, then there is an injective system of distinct
representatives `f : ι → α` on `s` with `f i ∈ t i` for all `i ∈ s`. -/
theorem hall_marriage_finset {ι α : Type*} [DecidableEq ι] [DecidableEq α] [Nonempty α]
    (s : Finset ι) (t : ι → Finset α)
    (hhall : ∀ u ⊆ s, u.card ≤ (u.biUnion t).card) :
    ∃ f : ι → α, (∀ i ∈ s, f i ∈ t i) ∧ Set.InjOn f s :=
  hall_marriage_aux s.card s t rfl hhall

/-! ### Part 2: Erdős–Rubin–Taylor (1979) — `K_{2,2,...,2}` is `k`-choosable -/

/-- Every complete multipartite graph with `k` parts of size `2` is `k`-choosable
(Erdős–Rubin–Taylor 1979). Exact upstream target `ohba_conjecture.variants.erdos_rubin_taylor`. -/
theorem ohba_conjecture_erdos_rubin_taylor :
    ∀ k : ℕ, Choosable (completeMultipartiteGraph (fun _ : Fin k => Fin 2)) k
  | 0 => by
      intro L _
      exact ⟨fun v => Fin.elim0 v.1, fun v => Fin.elim0 v.1, fun u => Fin.elim0 u.1⟩
  | k + 1 => by
      intro L hL
      by_cases hover : ∃ i : Fin (k + 1), (L ⟨i, 0⟩ ∩ L ⟨i, 1⟩).Nonempty
      · -- Case 1: Some part `i₀` has a common colour `c₀` on both vertices.
        -- Colour both vertices of part `i₀` with `c₀`, delete `c₀` from all other lists,
        -- and apply the inductive hypothesis on the remaining `k` parts.
        obtain ⟨i₀, c₀, hc₀⟩ := hover
        obtain ⟨hc₀_0, hc₀_1⟩ := Finset.mem_inter.mp hc₀
        let L' : (Σ _ : Fin k, Fin 2) → Finset ℕ :=
          fun v => (L ⟨i₀.succAbove v.1, v.2⟩).erase c₀
        have hL'_ge : ∀ v : Σ _ : Fin k, Fin 2, k ≤ (L' v).card := by
          intro v
          dsimp only [L']
          have hcard : (L ⟨i₀.succAbove v.1, v.2⟩).card = k + 1 := hL _
          by_cases hm : c₀ ∈ L ⟨i₀.succAbove v.1, v.2⟩
          · rw [Finset.card_erase_of_mem hm, hcard]
            exact le_refl k
          · rw [Finset.erase_eq_of_notMem hm, hcard]
            exact Nat.le_succ k
        obtain ⟨c', hc'_mem, hc'_adj⟩ :=
          choosable_of_ge_lists (ohba_conjecture_erdos_rubin_taylor k) L' hL'_ge
        let invIdx : ∀ j : Fin (k + 1), j ≠ i₀ → Fin k := fun j hj =>
          if hlt : j < i₀ then ⟨j.1, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ i₀.2)⟩
          else ⟨j.1 - 1, by
            have hgt : i₀ < j := lt_of_le_of_ne (le_of_not_gt hlt) hj.symm
            have h1 : 1 ≤ j.1 := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hgt)
            have h2 : j.1 < k + 1 := j.2
            exact Nat.sub_lt_right_of_lt_add h1 h2⟩
        have hinv_spec : ∀ (j : Fin (k + 1)) (hj : j ≠ i₀), i₀.succAbove (invIdx j hj) = j := by
          intro j hj
          by_cases hlt : j < i₀
          · simp only [invIdx, hlt, ↓reduceDIte]
            rw [Fin.succAbove_of_castSucc_lt]
            · ext; rfl
            · exact hlt
          · simp only [invIdx, hlt, ↓reduceDIte]
            have hgt : i₀ < j := lt_of_le_of_ne (le_of_not_gt hlt) hj.symm
            have h1 : 1 ≤ j.1 := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hgt)
            rw [Fin.succAbove_of_le_castSucc]
            · ext
              simp only [Fin.val_succ]
              exact Nat.sub_add_cancel h1
            · change i₀.1 ≤ j.1 - 1
              exact Nat.le_sub_one_of_lt hgt
        let col : (Σ _ : Fin (k + 1), Fin 2) → ℕ := fun v =>
          if h : v.1 = i₀ then c₀ else c' ⟨invIdx v.1 h, v.2⟩
        refine ⟨col, ?_, ?_⟩
        · intro ⟨j, b⟩
          by_cases hji : j = i₀
          · subst hji
            simp only [col, ↓reduceDIte]
            fin_cases b
            · exact hc₀_0
            · exact hc₀_1
          · simp only [col, hji, ↓reduceDIte]
            have hm := hc'_mem ⟨invIdx j hji, b⟩
            simp only [L', hinv_spec j hji] at hm
            exact Finset.mem_of_mem_erase hm
        · intro ⟨j₁, b₁⟩ ⟨j₂, b₂⟩ hadj
          change j₁ ≠ j₂ at hadj
          by_cases h1 : j₁ = i₀ <;> by_cases h2 : j₂ = i₀
          · exact absurd (h1.trans h2.symm) hadj
          · simp only [col, h1, h2, ↓reduceDIte]
            have hm := hc'_mem ⟨invIdx j₂ h2, b₂⟩
            simp only [L'] at hm
            exact (Finset.mem_erase.mp hm).1.symm
          · simp only [col, h1, h2, ↓reduceDIte]
            have hm := hc'_mem ⟨invIdx j₁ h1, b₁⟩
            simp only [L'] at hm
            exact (Finset.mem_erase.mp hm).1
          · simp only [col, h1, h2, ↓reduceDIte]
            apply hc'_adj
            change invIdx j₁ h1 ≠ invIdx j₂ h2
            intro heq
            apply hadj
            rw [← hinv_spec j₁ h1, ← hinv_spec j₂ h2, heq]
      · -- Case 2: Every part `i` has disjoint lists `L ⟨i, 0⟩` and `L ⟨i, 1⟩`.
        -- Hall's condition holds on all `2(k+1)` vertices, yielding an injective list colouring.
        push Not at hover
        have hdisj : ∀ i : Fin (k + 1), Disjoint (L ⟨i, 0⟩) (L ⟨i, 1⟩) := fun i =>
          Finset.disjoint_iff_inter_eq_empty.mpr (hover i)
        have hhall : ∀ u : Finset (Σ _ : Fin (k + 1), Fin 2),
            u ⊆ Finset.univ → u.card ≤ (u.biUnion L).card := by
          intro u _
          rcases u.eq_empty_or_nonempty with rfl | hune
          · simp
          · by_cases hle : u.card ≤ k + 1
            · obtain ⟨v, hv⟩ := hune
              have hsub : L v ⊆ u.biUnion L := Finset.subset_biUnion_of_mem L hv
              have hcard := Finset.card_le_card hsub
              rw [hL v] at hcard
              exact hle.trans hcard
            · push Not at hle
              have hnotinj : ¬ Set.InjOn Sigma.fst (u : Set (Σ _ : Fin (k + 1), Fin 2)) := by
                intro hinj
                have hcard_img : (u.image Sigma.fst).card = u.card :=
                  Finset.card_image_of_injOn hinj
                have hle_k : (u.image Sigma.fst).card ≤ k + 1 := by
                  have hsub := Finset.card_le_card (Finset.subset_univ (u.image Sigma.fst))
                  simpa [Finset.card_univ, Fintype.card_fin] using hsub
                linarith
              simp only [Set.InjOn, Finset.mem_coe, not_forall] at hnotinj
              obtain ⟨v₁, hv₁, v₂, hv₂, hfst, hne⟩ := hnotinj
              have hboth : ⟨v₁.1, (0 : Fin 2)⟩ ∈ u ∧ ⟨v₁.1, (1 : Fin 2)⟩ ∈ u := by
                rcases v₁ with ⟨i, b₁⟩
                rcases v₂ with ⟨j, b₂⟩
                dsimp only at hfst
                subst hfst
                fin_cases b₁ <;> fin_cases b₂
                · exact absurd rfl hne
                · exact ⟨hv₁, hv₂⟩
                · exact ⟨hv₂, hv₁⟩
                · exact absurd rfl hne
              have hunion_sub : L ⟨v₁.1, 0⟩ ∪ L ⟨v₁.1, 1⟩ ⊆ u.biUnion L :=
                Finset.union_subset
                  (Finset.subset_biUnion_of_mem L hboth.1)
                  (Finset.subset_biUnion_of_mem L hboth.2)
              have hunion_card : (L ⟨v₁.1, 0⟩ ∪ L ⟨v₁.1, 1⟩).card = 2 * (k + 1) := by
                rw [Finset.card_union_of_disjoint (hdisj v₁.1), hL, hL]
                linarith
              have hu_le : u.card ≤ 2 * (k + 1) := by
                have h1 := Finset.card_le_card (Finset.subset_univ u)
                simpa [Finset.card_univ, Fintype.card_sigma, Fintype.card_fin,
                  Finset.sum_const, smul_eq_mul, mul_comm] using h1
              have h2 := Finset.card_le_card hunion_sub
              linarith
        obtain ⟨f, hf_mem, hf_inj⟩ := hall_marriage_finset Finset.univ L hhall
        refine ⟨f, fun v => hf_mem v (Finset.mem_univ v), fun u v hadj => ?_⟩
        intro heq
        have huv : u = v := hf_inj (Finset.mem_univ u) (Finset.mem_univ v) heq
        exact hadj (congrArg Sigma.fst huv)

/-- Exact choice number of `K_{2,2,...,2}`: `ch(K_{2,2,...,2}) = k` for all `k : ℕ`. -/
theorem choiceNumber_completeMultipartiteGraph_fin2 (k : ℕ) :
    choiceNumber (completeMultipartiteGraph (fun _ : Fin k => Fin 2)) = k := by
  let G := completeMultipartiteGraph (fun _ : Fin k => Fin 2)
  have hle : choiceNumber G ≤ k :=
    Nat.sInf_le (ohba_conjecture_erdos_rubin_taylor k)
  have hge : k ≤ choiceNumber G := by
    have hchi : G.chromaticNumber = (k : ℕ∞) := by
      simpa [G, Fintype.card_fin] using
        SimpleGraph.completeMultipartiteGraph.chromaticNumber (V := fun _ : Fin k => Fin 2)
          (fun _ => 0)
    have hle_chi : G.chromaticNumber ≤ (choiceNumber G : ℕ∞) :=
      chromaticNumber_le_choiceNumber G ⟨k, ohba_conjecture_erdos_rubin_taylor k⟩
    rw [hchi] at hle_chi
    exact Nat.cast_le.mp hle_chi
  exact le_antisymm hle hge

end PegBoard140_OhbaErdosRubinTaylorChoosability

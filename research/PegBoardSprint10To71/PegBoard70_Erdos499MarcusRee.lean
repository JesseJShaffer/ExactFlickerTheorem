import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Matrix.Mul

set_option autoImplicit false

/-!
# Peg Board Point #70 — Erdős Problem 499 (Marcus–Ree Diagonal Sum Lower Bound)

Unconditional Lean 4.36 proof of `Erdos499.erdos_499.variants.one_le` from
`FormalConjectures/ErdosProblems/499.lean`:

  `lemma erdos_499.variants.one_le :`
  `    ∀ n > 0, ∀ M ∈ doublyStochastic ℝ (Fin n), ∃ σ : Equiv.Perm (Fin n),`
  `      (∀ i, M i (σ i) ≠ 0) ∧ 1 ≤ ∑ i, M i (σ i)`

The `doublyStochastic` submonoid definition is inlined verbatim from
`Mathlib.Analysis.Convex.DoublyStochasticMatrix`. The proof establishes:
1. Halmos–Vaughan Hall marriage matching on `Fin n`;
2. Birkhoff–von Neumann convex decomposition of any doubly stochastic matrix into permutations;
3. The Marcus–Ree weighted average identity `∑ σ, w σ * (∑ i, M i (σ i)) = ∑ i, ∑ j, (M i j)^2`
   and row-wise Cauchy–Schwarz lower bound `≥ 1`, yielding a positive-weight permutation with
   strictly positive entries and diagonal sum `≥ 1`.
-/

open Finset Matrix

/--
A square matrix is doubly stochastic iff all entries are nonnegative, and left or right
multiplication by the vector of all 1s gives the vector of all 1s.
-/
def doublyStochastic (R n : Type*) [Fintype n] [DecidableEq n] [Semiring R] [PartialOrder R]
    [IsOrderedRing R] :
    Submonoid (Matrix n n R) where
  carrier := {M | (∀ i j, 0 ≤ M i j) ∧ M *ᵥ 1 = 1 ∧ 1 ᵥ* M = 1 }
  mul_mem' {M N} hM hN := by
    refine ⟨fun i j => Finset.sum_nonneg fun k _ => mul_nonneg (hM.1 i k) (hN.1 k j), ?_, ?_⟩
    · rw [← Matrix.mulVec_mulVec, hN.2.1, hM.2.1]
    · rw [← Matrix.vecMul_vecMul, hM.2.2, hN.2.2]
  one_mem' := by
    refine ⟨fun i j => ?_, by simp, by simp⟩
    by_cases h : i = j
    · subst h
      simp
    · simp [Matrix.one_apply_ne h]

namespace Erdos499

section Helpers

private lemma mem_doublyStochastic_sums {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M ∈ doublyStochastic ℝ (Fin n)) :
    (∀ i j, 0 ≤ M i j) ∧ (∀ i, ∑ j, M i j = 1) ∧ (∀ j, ∑ i, M i j = 1) := by
  refine ⟨hM.1, fun i => ?_, fun j => ?_⟩
  · have h := congrFun hM.2.1 i
    simpa [Matrix.mulVec, dotProduct] using h
  · have h := congrFun hM.2.2 j
    simpa [Matrix.vecMul, dotProduct] using h

private lemma hall_fin {n : ℕ} :
    ∀ m : ℕ, ∀ (S : Finset (Fin n)) (f : Fin n → Finset (Fin n)),
      S.card = m →
      (∀ A ⊆ S, A.card ≤ (A.biUnion f).card) →
      ∃ g : Fin n → Fin n, Set.InjOn g (S : Set (Fin n)) ∧ ∀ a ∈ S, g a ∈ f a := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro S f hcard hhall
    by_cases hm0 : m = 0
    · subst hm0
      have hS : S = ∅ := Finset.card_eq_zero.mp hcard
      subst hS
      exact ⟨id, by simp, by simp⟩
    · by_cases htight : ∃ T : Finset (Fin n), T ⊂ S ∧ T.Nonempty ∧ (T.biUnion f).card = T.card
      · rcases htight with ⟨T, hTsub, hTne, hTcard⟩
        have hTlt : T.card < m := by
          rw [← hcard]
          exact Finset.card_lt_card hTsub
        have hThall : ∀ A ⊆ T, A.card ≤ (A.biUnion f).card :=
          fun A hAT => hhall A (hAT.trans hTsub.1)
        obtain ⟨g₁, hg₁_inj, hg₁_mem⟩ := ih T.card hTlt T f rfl hThall
        set U : Finset (Fin n) := T.biUnion f
        set f' : Fin n → Finset (Fin n) := fun a => f a \ U
        have hST_lt : (S \ T).card < m := by
          have h1 : (S \ T).card + T.card = S.card := Finset.card_sdiff_add_card_eq_card hTsub.1
          have h2 : 0 < T.card := Finset.card_pos.mpr hTne
          linarith
        have hSThall : ∀ A ⊆ S \ T, A.card ≤ (A.biUnion f').card := by
          intro A hA
          have hdisjTA : Disjoint T A :=
            Finset.disjoint_left.mpr fun x hxT hxA => (Finset.mem_sdiff.mp (hA hxA)).2 hxT
          have hTAsub : T ∪ A ⊆ S := Finset.union_subset hTsub.1 (hA.trans Finset.sdiff_subset)
          have hhallTA : (T ∪ A).card ≤ ((T ∪ A).biUnion f).card := hhall (T ∪ A) hTAsub
          have hcardTA : (T ∪ A).card = T.card + A.card := Finset.card_union_of_disjoint hdisjTA
          have hunion_eq : (T ∪ A).biUnion f = U ∪ A.biUnion f' := by
            ext y
            simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_sdiff, U, f']
            constructor
            · rintro ⟨x, hxT | hxA, hyfx⟩
              · exact Or.inl ⟨x, hxT, hyfx⟩
              · by_cases hyU : ∃ z ∈ T, y ∈ f z
                · exact Or.inl hyU
                · exact Or.inr ⟨x, hxA, hyfx, hyU⟩
            · rintro (⟨x, hxT, hyfx⟩ | ⟨x, hxA, hyfx, -⟩)
              · exact ⟨x, Or.inl hxT, hyfx⟩
              · exact ⟨x, Or.inr hxA, hyfx⟩
          have hdisjU : Disjoint U (A.biUnion f') := by
            refine Finset.disjoint_left.mpr fun y hyU hyA => ?_
            rcases Finset.mem_biUnion.mp hyA with ⟨x, -, hyfx⟩
            exact (Finset.mem_sdiff.mp hyfx).2 hyU
          have hcardU : ((T ∪ A).biUnion f).card = U.card + (A.biUnion f').card := by
            rw [hunion_eq, Finset.card_union_of_disjoint hdisjU]
          linarith
        obtain ⟨g₂, hg₂_inj, hg₂_mem⟩ := ih (S \ T).card hST_lt (S \ T) f' rfl hSThall
        let g : Fin n → Fin n := fun a => if a ∈ T then g₁ a else g₂ a
        refine ⟨g, ?_, ?_⟩
        · intro a ha b hb hgab
          have haS : a ∈ S := ha
          have hbS : b ∈ S := hb
          dsimp only [g] at hgab
          by_cases haT : a ∈ T <;> by_cases hbT : b ∈ T
          · simp only [haT, hbT, ↓reduceIte] at hgab
            exact hg₁_inj haT hbT hgab
          · simp only [haT, hbT, ↓reduceIte] at hgab
            have h1 : g₁ a ∈ U := Finset.mem_biUnion.mpr ⟨a, haT, hg₁_mem a haT⟩
            have h2 : g₂ b ∈ f' b := hg₂_mem b (Finset.mem_sdiff.mpr ⟨hbS, hbT⟩)
            rw [hgab] at h1
            exact ((Finset.mem_sdiff.mp h2).2 h1).elim
          · simp only [haT, hbT, ↓reduceIte] at hgab
            have h1 : g₁ b ∈ U := Finset.mem_biUnion.mpr ⟨b, hbT, hg₁_mem b hbT⟩
            have h2 : g₂ a ∈ f' a := hg₂_mem a (Finset.mem_sdiff.mpr ⟨haS, haT⟩)
            rw [← hgab] at h1
            exact ((Finset.mem_sdiff.mp h2).2 h1).elim
          · simp only [haT, hbT, ↓reduceIte] at hgab
            exact hg₂_inj (Finset.mem_sdiff.mpr ⟨haS, haT⟩)
              (Finset.mem_sdiff.mpr ⟨hbS, hbT⟩) hgab
        · intro a ha
          dsimp only [g]
          split_ifs with haT
          · exact hg₁_mem a haT
          · exact (Finset.mem_sdiff.mp (hg₂_mem a (Finset.mem_sdiff.mpr ⟨ha, haT⟩))).1
      · have hstrict : ∀ A : Finset (Fin n), A ⊂ S → A.Nonempty →
            A.card + 1 ≤ (A.biUnion f).card := by
          intro A hAsub hAne
          have hle : A.card ≤ (A.biUnion f).card := hhall A hAsub.1
          have hne : (A.biUnion f).card ≠ A.card := fun heq => htight ⟨A, hAsub, hAne, heq⟩
          have hlt : A.card < (A.biUnion f).card := lt_of_le_of_ne hle hne.symm
          exact hlt
        have hSne : S.Nonempty := Finset.card_pos.mp (by rw [hcard]; exact Nat.pos_of_ne_zero hm0)
        obtain ⟨a₀, ha₀S⟩ := hSne
        have hfa₀ : 1 ≤ (f a₀).card := by
          have h1 := hhall {a₀} (Finset.singleton_subset_iff.mpr ha₀S)
          simpa using h1
        obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp (by linarith : 0 < (f a₀).card)
        set S' : Finset (Fin n) := S.erase a₀
        set f' : Fin n → Finset (Fin n) := fun a => (f a).erase b₀
        have hS'lt : S'.card < m := by
          rw [← hcard]
          exact Finset.card_erase_lt_of_mem ha₀S
        have hS'hall : ∀ A ⊆ S', A.card ≤ (A.biUnion f').card := by
          intro A hA
          by_cases hAne : A.Nonempty
          · have hAsub : A ⊂ S := by
              refine Finset.ssubset_iff_subset_ne.mpr
                ⟨hA.trans (Finset.erase_subset a₀ S), ?_⟩
              intro hEq
              have ha₀A : a₀ ∈ A := hEq ▸ ha₀S
              exact (Finset.notMem_erase a₀ S) (hA ha₀A)
            have h1 : A.card + 1 ≤ (A.biUnion f).card := hstrict A hAsub hAne
            have heq_er : A.biUnion f' = (A.biUnion f).erase b₀ := by
              ext y
              simp only [Finset.mem_biUnion, Finset.mem_erase, f']
              constructor
              · rintro ⟨x, hxA, hyne, hyfx⟩
                exact ⟨hyne, x, hxA, hyfx⟩
              · rintro ⟨hyne, x, hxA, hyfx⟩
                exact ⟨x, hxA, hyne, hyfx⟩
            rw [heq_er]
            have her_le : (A.biUnion f).card - 1 ≤ ((A.biUnion f).erase b₀).card :=
              Finset.pred_card_le_card_erase
            have hsub : A.card ≤ (A.biUnion f).card - 1 := Nat.le_sub_of_add_le h1
            exact le_trans hsub her_le
          · rw [Finset.not_nonempty_iff_eq_empty.mp hAne]
            simp
        obtain ⟨g', hg'_inj, hg'_mem⟩ := ih S'.card hS'lt S' f' rfl hS'hall
        let g : Fin n → Fin n := fun a => if a = a₀ then b₀ else g' a
        refine ⟨g, ?_, ?_⟩
        · intro a ha b hb hgab
          have haS : a ∈ S := ha
          have hbS : b ∈ S := hb
          dsimp only [g] at hgab
          by_cases ha0 : a = a₀ <;> by_cases hb0 : b = a₀
          · exact ha0.trans hb0.symm
          · simp only [ha0, hb0, ↓reduceIte] at hgab
            have hb' : g' b ∈ f' b := hg'_mem b (Finset.mem_erase.mpr ⟨hb0, hbS⟩)
            exact ((Finset.mem_erase.mp hb').1 hgab.symm).elim
          · simp only [ha0, hb0, ↓reduceIte] at hgab
            have ha' : g' a ∈ f' a := hg'_mem a (Finset.mem_erase.mpr ⟨ha0, haS⟩)
            exact ((Finset.mem_erase.mp ha').1 hgab).elim
          · simp only [ha0, hb0, ↓reduceIte] at hgab
            exact hg'_inj (Finset.mem_erase.mpr ⟨ha0, haS⟩)
              (Finset.mem_erase.mpr ⟨hb0, hbS⟩) hgab
        · intro a ha
          dsimp only [g]
          split_ifs with ha0
          · rwa [ha0]
          · exact (Finset.mem_erase.mp (hg'_mem a (Finset.mem_erase.mpr ⟨ha0, ha⟩))).2

private lemma exists_perm_pos_of_scaled_ds {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} {s : ℝ}
    (hs : 0 < s) (hnn : ∀ i j, 0 ≤ M i j)
    (hrow : ∀ i, ∑ j, M i j = s) (hcol : ∀ j, ∑ i, M i j = s) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, 0 < M i (σ i) := by
  classical
  let f : Fin n → Finset (Fin n) := fun i => Finset.univ.filter (fun j => M i j ≠ 0)
  have hhall : ∀ A ⊆ (Finset.univ : Finset (Fin n)), A.card ≤ (A.biUnion f).card := by
    intro A _
    have h1 : ∑ i ∈ A, ∑ j ∈ f i, M i j = (A.card : ℝ) * s := by
      have hinner : ∀ i : Fin n, ∑ j ∈ f i, M i j = s := by
        intro i
        rw [← hrow i]
        refine Finset.sum_subset (Finset.subset_univ _) ?_
        intro j _ hjnot
        by_contra hne
        exact hjnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
      simp_rw [hinner, Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ i : Fin n, ∑ j ∈ A.biUnion f, M i j = ((A.biUnion f).card : ℝ) * s := by
      rw [Finset.sum_comm (f := fun i j => M i j)]
      simp_rw [hcol, Finset.sum_const, nsmul_eq_mul]
    have hle : ∑ i ∈ A, ∑ j ∈ f i, M i j ≤ ∑ i : Fin n, ∑ j ∈ A.biUnion f, M i j := by
      calc
        ∑ i ∈ A, ∑ j ∈ f i, M i j
            ≤ ∑ i ∈ A, ∑ j ∈ A.biUnion f, M i j := by
          refine Finset.sum_le_sum fun i hi => ?_
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_biUnion_of_mem f hi)
            (fun j _ _ => hnn i j)
        _ ≤ ∑ i : Fin n, ∑ j ∈ A.biUnion f, M i j := by
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
            (fun i _ _ => Finset.sum_nonneg fun j _ => hnn i j)
    have hmul : (A.card : ℝ) * s ≤ ((A.biUnion f).card : ℝ) * s := by linarith
    have hcast : (A.card : ℝ) ≤ ((A.biUnion f).card : ℝ) := le_of_mul_le_mul_right hmul hs
    exact_mod_cast hcast
  obtain ⟨g, hg_inj, hg_mem⟩ := hall_fin (Finset.univ : Finset (Fin n)).card
    (Finset.univ : Finset (Fin n)) f rfl hhall
  have hginj : Function.Injective g := fun a b hab =>
    hg_inj (Finset.mem_univ a) (Finset.mem_univ b) hab
  have hgbij : Function.Bijective g := Finite.injective_iff_bijective.mp hginj
  refine ⟨Equiv.ofBijective g hgbij, fun i => ?_⟩
  have hne : M i (g i) ≠ 0 := (Finset.mem_filter.mp (hg_mem i (Finset.mem_univ i))).2
  exact lt_of_le_of_ne (hnn i (g i)) hne.symm

private lemma birkhoff_decomp {n : ℕ} (hn : 0 < n) :
    ∀ d : ℕ, ∀ (M : Matrix (Fin n) (Fin n) ℝ) (s : ℝ),
      open scoped Classical in
      (Finset.univ.filter (fun p : Fin n × Fin n => M p.1 p.2 ≠ 0)).card = d →
      0 ≤ s →
      (∀ i j, 0 ≤ M i j) →
      (∀ i, ∑ j, M i j = s) →
      (∀ j, ∑ i, M i j = s) →
      ∃ w : Equiv.Perm (Fin n) → ℝ,
        (∀ σ, 0 ≤ w σ) ∧
        (∑ σ : Equiv.Perm (Fin n), w σ = s) ∧
        (∀ i j, M i j = ∑ σ : Equiv.Perm (Fin n), if σ i = j then w σ else 0) := by
  classical
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro M s hd hs hnn hrow hcol
    rcases eq_or_lt_of_le hs with rfl | hs_pos
    · refine ⟨fun _ => 0, fun _ => le_rfl, by simp, fun i j => ?_⟩
      have hzero : M i j = 0 := by
        have hsum : ∑ k : Fin n, M i k = 0 := hrow i
        have hle : M i j ≤ ∑ k : Fin n, M i k :=
          Finset.single_le_sum (fun k _ => hnn i k) (Finset.mem_univ j)
        linarith [hnn i j]
      simp [hzero]
    · obtain ⟨σ, hσ⟩ := exists_perm_pos_of_scaled_ds hs_pos hnn hrow hcol
      have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty :=
        ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      obtain ⟨i₀, -, hi₀_min⟩ := Finset.exists_min_image Finset.univ (fun i => M i (σ i)) huniv_ne
      set c : ℝ := M i₀ (σ i₀)
      have hc_pos : 0 < c := hσ i₀
      have hc_le_s : c ≤ s := by
        rw [← hrow i₀]
        exact Finset.single_le_sum (fun j _ => hnn i₀ j) (Finset.mem_univ (σ i₀))
      let N : Matrix (Fin n) (Fin n) ℝ := fun i j => M i j - if σ i = j then c else 0
      have hN_nn : ∀ i j, 0 ≤ N i j := by
        intro i j
        dsimp only [N]
        split_ifs with h
        · subst h
          have hle := hi₀_min i (Finset.mem_univ i)
          linarith
        · linarith [hnn i j]
      have hN_row : ∀ i, ∑ j, N i j = s - c := by
        intro i
        simp only [N, Finset.sum_sub_distrib, hrow i, Finset.sum_ite_eq, Finset.mem_univ,
          ↓reduceIte]
      have hN_col : ∀ j, ∑ i, N i j = s - c := by
        intro j
        have hite : ∑ i : Fin n, (if σ i = j then c else 0) = c := by
          have heq : (fun i : Fin n => if σ i = j then c else 0) =
              (fun i : Fin n => if i = σ.symm j then c else 0) := by
            funext i
            by_cases h : σ i = j
            · have h' : i = σ.symm j := (Equiv.eq_symm_apply σ).mpr h
              simp [h']
            · have h' : i ≠ σ.symm j := fun h' => h ((Equiv.eq_symm_apply σ).mp h')
              simp [h, h']
          rw [heq]
          simp
        simp only [N, Finset.sum_sub_distrib, hcol j, hite]
      set suppN := Finset.univ.filter (fun p : Fin n × Fin n => N p.1 p.2 ≠ 0)
      set suppM := Finset.univ.filter (fun p : Fin n × Fin n => M p.1 p.2 ≠ 0)
      have hssub : suppN ⊂ suppM := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
        · intro p hp
          have hNp : N p.1 p.2 ≠ 0 := (Finset.mem_filter.mp hp).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ p, ?_⟩
          intro hMp
          apply hNp
          dsimp only [N]
          have hne : σ p.1 ≠ p.2 := by
            intro h
            have hpos := hσ p.1
            rw [h, hMp] at hpos
            linarith
          simp [hMp, hne]
        · intro hEq
          have hmemM : (i₀, σ i₀) ∈ suppM :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne_of_gt hc_pos⟩
          have hmemN : (i₀, σ i₀) ∈ suppN := hEq ▸ hmemM
          have hNp : N i₀ (σ i₀) ≠ 0 := (Finset.mem_filter.mp hmemN).2
          apply hNp
          simp [N, c]
      have hcard_lt : suppN.card < d := by
        rw [← hd]
        exact Finset.card_lt_card hssub
      obtain ⟨w', hw'_nn, hw'_sum, hw'_eq⟩ :=
        ih suppN.card hcard_lt N (s - c) rfl (by linarith) hN_nn hN_row hN_col
      let w : Equiv.Perm (Fin n) → ℝ := fun τ => w' τ + if τ = σ then c else 0
      refine ⟨w, fun τ => ?_, ?_, fun i j => ?_⟩
      · dsimp only [w]
        split_ifs <;> linarith [hw'_nn τ]
      · simp only [w, Finset.sum_add_distrib, hw'_sum, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte]
        ring
      · have hsplit :
            (∑ τ : Equiv.Perm (Fin n), if τ i = j then w τ else 0) =
              (∑ τ : Equiv.Perm (Fin n), if τ i = j then w' τ else 0) +
              (∑ τ : Equiv.Perm (Fin n), if τ i = j then (if τ = σ then c else 0) else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun τ _ => ?_
          dsimp only [w]
          split_ifs <;> ring
        have hsing :
            (∑ τ : Equiv.Perm (Fin n), if τ i = j then (if τ = σ then c else 0) else 0) =
              if σ i = j then c else 0 := by
          have hrew :
              (fun τ : Equiv.Perm (Fin n) => if τ i = j then (if τ = σ then c else 0) else 0) =
              (fun τ : Equiv.Perm (Fin n) => if τ = σ then (if σ i = j then c else 0) else 0) := by
            funext τ
            by_cases hτ : τ = σ
            · subst hτ
              simp
            · simp [hτ]
          rw [hrew]
          simp
        rw [hsplit, ← hw'_eq i j, hsing]
        dsimp only [N]
        ring

private lemma sq_sum_le_mul_sum_sq {n : ℕ} (f : Fin n → ℝ) :
    (∑ j : Fin n, f j) ^ 2 ≤ (n : ℝ) * ∑ j : Fin n, (f j) ^ 2 := by
  have hnonneg : (0 : ℝ) ≤ ∑ j : Fin n, ∑ k : Fin n, (f j - f k) ^ 2 :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => sq_nonneg _
  have hexpand :
      (∑ j : Fin n, ∑ k : Fin n, (f j - f k) ^ 2) =
        2 * ((n : ℝ) * ∑ j : Fin n, (f j) ^ 2 - (∑ j : Fin n, f j) ^ 2) := by
    have hstep :
        (∑ j : Fin n, ∑ k : Fin n, (f j - f k) ^ 2) =
          (∑ j : Fin n, ∑ _k : Fin n, (f j) ^ 2) -
          2 * (∑ j : Fin n, ∑ k : Fin n, f j * f k) +
          (∑ _j : Fin n, ∑ k : Fin n, (f k) ^ 2) := by
      have hterm :
          ∀ j k : Fin n, (f j - f k) ^ 2 = (f j) ^ 2 - 2 * (f j * f k) + (f k) ^ 2 := by
        intro j k
        ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hstep]
    have h1 : (∑ j : Fin n, ∑ _k : Fin n, (f j) ^ 2) = (n : ℝ) * ∑ j : Fin n, (f j) ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum]
    have h2 : (∑ _j : Fin n, ∑ k : Fin n, (f k) ^ 2) = (n : ℝ) * ∑ k : Fin n, (f k) ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h3 : (∑ j : Fin n, ∑ k : Fin n, f j * f k) = (∑ j : Fin n, f j) ^ 2 := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
    rw [h1, h2, h3]
    ring
  linarith

end Helpers

/--
A weaker version of Erdős' problem 499, which asks whether for every doubly stochastic matrix, there
exists a permutation $σ \in S_n$ with $M_{i, σ(i)} ≠ 0$ and such that
$$
\sum_{1 \leq i \leq n} M_{i, σ(i)} \geq 1
$$
Proved by Marcus and Ree [MaRe59].
-/
lemma erdos_499.variants.one_le :
    ∀ n > 0, ∀ M ∈ doublyStochastic ℝ (Fin n), ∃ σ : Equiv.Perm (Fin n),
      (∀ i, M i (σ i) ≠ 0) ∧ 1 ≤ ∑ i, M i (σ i) := by
  classical
  intro n hn M hM
  obtain ⟨hnn, hrow, hcol⟩ := mem_doublyStochastic_sums hM
  obtain ⟨w, hw_nn, hw_sum, hw_eq⟩ := birkhoff_decomp hn
    (Finset.univ.filter (fun p : Fin n × Fin n => M p.1 p.2 ≠ 0)).card M 1 rfl
    (by norm_num : (0 : ℝ) ≤ 1) hnn hrow hcol
  have havg :
      ∑ σ : Equiv.Perm (Fin n), w σ * (∑ i : Fin n, M i (σ i)) =
        ∑ i : Fin n, ∑ j : Fin n, (M i j) ^ 2 := by
    calc
      ∑ σ : Equiv.Perm (Fin n), w σ * (∑ i : Fin n, M i (σ i))
          = ∑ σ : Equiv.Perm (Fin n), ∑ i : Fin n, w σ * M i (σ i) := by
        refine Finset.sum_congr rfl fun σ _ => Finset.mul_sum _ _ _
      _ = ∑ i : Fin n, ∑ σ : Equiv.Perm (Fin n), w σ * M i (σ i) := Finset.sum_comm
      _ = ∑ i : Fin n, ∑ σ : Equiv.Perm (Fin n),
            ∑ j : Fin n, (if σ i = j then w σ * M i j else 0) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun σ _ => ?_
        simp
      _ = ∑ i : Fin n, ∑ j : Fin n,
            ∑ σ : Equiv.Perm (Fin n), (if σ i = j then w σ * M i j else 0) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ i : Fin n, ∑ j : Fin n, (M i j) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have hfactor :
            (∑ σ : Equiv.Perm (Fin n), if σ i = j then w σ * M i j else 0) =
              (∑ σ : Equiv.Perm (Fin n), if σ i = j then w σ else 0) * M i j := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun σ _ => ?_
          split_ifs <;> ring
        rw [hfactor, ← hw_eq i j, sq]
  have hsq_ge_one : (1 : ℝ) ≤ ∑ i : Fin n, ∑ j : Fin n, (M i j) ^ 2 := by
    have hrow_cs : ∀ i : Fin n, (1 : ℝ) ≤ (n : ℝ) * ∑ j : Fin n, (M i j) ^ 2 := by
      intro i
      have hcs := sq_sum_le_mul_sum_sq (fun j => M i j)
      rw [hrow i] at hcs
      linarith
    have hsum_cs : (n : ℝ) ≤ (n : ℝ) * ∑ i : Fin n, ∑ j : Fin n, (M i j) ^ 2 := by
      have h1 : ∑ _i : Fin n, (1 : ℝ) ≤ ∑ i : Fin n, (n : ℝ) * ∑ j : Fin n, (M i j) ^ 2 :=
        Finset.sum_le_sum fun i _ => hrow_cs i
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        ← Finset.mul_sum] at h1
      exact h1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hmul : (n : ℝ) * 1 ≤ (n : ℝ) * ∑ i : Fin n, ∑ j : Fin n, (M i j) ^ 2 := by linarith
    exact le_of_mul_le_mul_left hmul hn_pos
  set S : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter (fun σ => 0 < w σ)
  have hsumS_w : ∑ σ ∈ S, w σ = 1 := by
    rw [← hw_sum]
    refine Finset.sum_subset (Finset.subset_univ S) fun σ _ hnot => ?_
    have hle : w σ ≤ 0 := le_of_not_gt fun hpos =>
      hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ σ, hpos⟩)
    linarith [hw_nn σ]
  have hsumS_avg : ∑ σ ∈ S, w σ * (∑ i : Fin n, M i (σ i)) =
      ∑ σ : Equiv.Perm (Fin n), w σ * (∑ i : Fin n, M i (σ i)) := by
    refine Finset.sum_subset (Finset.subset_univ S) fun σ _ hnot => ?_
    have hle : w σ ≤ 0 := le_of_not_gt fun hpos =>
      hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ σ, hpos⟩)
    have hzero : w σ = 0 := le_antisymm hle (hw_nn σ)
    rw [hzero, zero_mul]
  have hSne : S.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty] at hsumS_w
    linarith
  have hexists : ∃ σ ∈ S, 1 ≤ ∑ i : Fin n, M i (σ i) := by
    by_contra hall
    push Not at hall
    have hlt : ∑ σ ∈ S, w σ * (∑ i : Fin n, M i (σ i)) < ∑ σ ∈ S, w σ * 1 := by
      refine Finset.sum_lt_sum_of_nonempty hSne fun σ hσ => ?_
      have hwpos : 0 < w σ := (Finset.mem_filter.mp hσ).2
      exact mul_lt_mul_of_pos_left (hall σ hσ) hwpos
    simp only [mul_one, hsumS_w, hsumS_avg, havg] at hlt
    linarith
  obtain ⟨σ, hσS, hσ_sum⟩ := hexists
  have hwpos : 0 < w σ := (Finset.mem_filter.mp hσS).2
  refine ⟨σ, fun i => ?_, hσ_sum⟩
  have hge : w σ ≤ M i (σ i) := by
    rw [hw_eq i (σ i)]
    have hsingle := Finset.single_le_sum (f := fun τ : Equiv.Perm (Fin n) =>
        if τ i = σ i then w τ else 0)
      (fun τ _ => by split_ifs; exact hw_nn τ; exact le_rfl) (Finset.mem_univ σ)
    simpa using hsingle
  exact ne_of_gt (lt_of_lt_of_le hwpos hge)

end Erdos499

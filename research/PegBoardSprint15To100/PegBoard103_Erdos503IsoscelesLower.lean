import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit false

/-!
# Peg Board Point #103 — Erdős Problem 503 (Alweiss $\binom{n+1}{2}$ Isosceles Lower Bound)

Unconditional Lean 4.36 proof of `Erdos503.erdos_503.variants.lower_bound` from
`FormalConjectures/ErdosProblems/503.lean`:

  `theorem erdos_503.variants.lower_bound (n : ℕ) :`
  `  ∃ m ∈ {(A.ncard) | (A : Set (ℝ^n)) (hA : A.IsIsosceles)}, (n + 1).choose 2 ≤ m`

Proof (Alweiss's 2-distance set on the hyperplane `∑ x_k = 0` in `ℝ^(n+1)`):
1. For `n = 0`, `(0 + 1).choose 2 = 0` and `A = {0}` is nonempty and vacuously `Set.IsIsosceles`.
2. For `n ≥ 1`, let `H := (Submodule.span ℝ {v₁})ᗮ ⊆ EuclideanSpace ℝ (Fin (n + 1))` where
   `v₁ = (1, ..., 1)`. Then `Module.finrank ℝ H = n`, so `stdOrthonormalBasis ℝ H` gives a
   linear isometry equivalence `φ : H ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)`.
3. For each 2-element subset `s ∈ Finset.univ.powersetCard 2` of `Fin (n + 1)`, define
   `p(s) ∈ H` by `p(s)_k = 1_{k ∈ s} - 2 / (n + 1)`.
4. For any distinct 2-element subsets `s ≠ t`, `‖p(s) - p(t)‖^2 = 4 - 2 |s ∩ t| ∈ {2, 4}`, so
   `dist (φ (p s)) (φ (p t)) ∈ {√2, 2}`.
5. Hence `s ↦ φ (p s)` is injective on `powersetCard 2`, yielding a set `A ⊆ ℝ^n` of size
   `(n + 1).choose 2 ≥ 1` in which every pairwise distance between distinct points takes one of
   two values `{√2, 2}`; thus among any three distinct points of `A`, at least two distances match.
-/

scoped[EuclideanGeometry] notation "ℝ^" n:65 => EuclideanSpace ℝ (Fin n)

/-- The ternary relation `r` holds triplewise on the set `s` if `r x y z` for all distinct
`x, y, z ∈ s`. Inlined verbatim from `FormalConjecturesForMathlib/Data/Set/Triplewise.lean:36`. -/
protected def Set.Triplewise {α : Type*} (s : Set α) (r : α → α → α → Prop) : Prop :=
  ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃z⦄, z ∈ s → x ≠ y → y ≠ z → x ≠ z → r x y z

/-- Three points determine an isosceles triangle if at least two pairwise distances coincide.
Inlined verbatim from `FormalConjecturesForMathlib/Geometry/2d.lean:262`. -/
def IsIsosceles {α : Type*} [Dist α] (p q r : α) : Prop :=
  dist p q = dist q r ∨ dist q r = dist r p ∨ dist r p = dist p q

/-- A set is isosceles if it is nonempty and every three distinct points determine an isosceles
triangle. Inlined verbatim from `FormalConjecturesForMathlib/Geometry/2d.lean:265`. -/
nonrec def Set.IsIsosceles {α : Type} [Dist α] (A : Set α) :=
  Nonempty A ∧ A.Triplewise (IsIsosceles · · ·)

namespace Erdos503

open scoped EuclideanGeometry

section HyperplaneConstruction

private noncomputable def onesVec (n : ℕ) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (fun _ : Fin (n + 1) => (1 : ℝ))

private lemma onesVec_ne_zero (n : ℕ) : onesVec n ≠ 0 := by
  intro h
  have h0 : (onesVec n) 0 = (0 : EuclideanSpace ℝ (Fin (n + 1))) 0 := congrArg (fun v => v 0) h
  change (1 : ℝ) = 0 at h0
  exact one_ne_zero h0

private noncomputable def zeroSumSubspace (n : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1))) :=
  (Submodule.span ℝ {onesVec n})ᗮ

private lemma finrank_zeroSumSubspace (n : ℕ) :
    Module.finrank ℝ (zeroSumSubspace n) = n := by
  have hsum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {onesVec n})
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1 := finrank_euclideanSpace_fin
  have h1 : Module.finrank ℝ (Submodule.span ℝ {onesVec n}) = 1 :=
    finrank_span_singleton (onesVec_ne_zero n)
  rw [h1, hE] at hsum
  exact Nat.add_left_cancel (by rw [Nat.add_comm 1 n]; exact hsum)

private noncomputable def projVec (n : ℕ) (s : Finset (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (fun k => (if k ∈ s then (1 : ℝ) else 0) - 2 / ((n + 1 : ℕ) : ℝ))

private lemma projVec_mem_zeroSum {n : ℕ} {s : Finset (Fin (n + 1))} (hs : s.card = 2) :
    projVec n s ∈ zeroSumSubspace n := by
  rw [zeroSumSubspace, Submodule.mem_orthogonal_singleton_iff_inner_left]
  have hdot : inner ℝ (projVec n s) (onesVec n) =
      ∑ k : Fin (n + 1), ((if k ∈ s then (1 : ℝ) else 0) - 2 / ((n + 1 : ℕ) : ℝ)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, projVec, onesVec]
  rw [hdot, Finset.sum_sub_distrib, Finset.sum_boole, Finset.filter_mem_eq_inter,
    Finset.univ_inter, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hs]
  have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  field_simp [hne]
  ring

private lemma dist_sq_projVec {n : ℕ} {s t : Finset (Fin (n + 1))}
    (hs : s.card = 2) (ht : t.card = 2) :
    dist (projVec n s) (projVec n t) ^ 2 = (4 : ℝ) - 2 * ((s ∩ t).card : ℝ) := by
  rw [EuclideanSpace.dist_sq_eq]
  have hterm : ∀ k : Fin (n + 1),
      dist ((projVec n s) k) ((projVec n t) k) ^ 2 =
        (if k ∈ s then (1 : ℝ) else 0) + (if k ∈ t then (1 : ℝ) else 0) -
          2 * (if k ∈ s ∩ t then (1 : ℝ) else 0) := by
    intro k
    rw [Real.dist_eq, sq_abs]
    simp only [projVec, WithLp.ofLp_toLp, Finset.mem_inter]
    by_cases hks : k ∈ s <;> by_cases hkt : k ∈ t <;>
      simp only [hks, hkt, ↓reduceIte, and_self, and_false, false_and] <;> ring
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, hs, ht]
  norm_num

private lemma inter_card_eq_zero_or_one {n : ℕ} {s t : Finset (Fin (n + 1))}
    (hs : s.card = 2) (ht : t.card = 2) (hst : s ≠ t) :
    (s ∩ t).card = 0 ∨ (s ∩ t).card = 1 := by
  have hle : (s ∩ t).card ≤ 2 := hs ▸ Finset.card_le_card Finset.inter_subset_left
  have hne2 : (s ∩ t).card ≠ 2 := by
    intro h2
    have hsub1 : s ∩ t = s := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hs, h2])
    have hsub2 : s ∩ t = t := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [ht, h2])
    exact hst (hsub1.symm.trans hsub2)
  have hlt2 : (s ∩ t).card < 2 := lt_of_le_of_ne hle hne2
  rcases Nat.lt_succ_iff.mp hlt2 with hle1
  cases h : (s ∩ t).card with
  | zero => exact Or.inl rfl
  | succ k =>
    cases k with
    | zero => exact Or.inr rfl
    | succ k' =>
      rw [h] at hle1
      exact False.elim (Nat.not_succ_le_self 1 (Nat.le_trans (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k'))) hle1))

private lemma dist_projVec_two_values {n : ℕ} {s t : Finset (Fin (n + 1))}
    (hs : s.card = 2) (ht : t.card = 2) (hst : s ≠ t) :
    dist (projVec n s) (projVec n t) = 2 ∨ dist (projVec n s) (projVec n t) = Real.sqrt 2 := by
  have hsq := dist_sq_projVec hs ht
  rcases inter_card_eq_zero_or_one hs ht hst with h0 | h1
  · left
    rw [h0] at hsq
    have hsq4 : dist (projVec n s) (projVec n t) ^ 2 = 2 ^ 2 := by norm_num at hsq ⊢; linarith
    nlinarith [dist_nonneg (x := projVec n s) (y := projVec n t)]
  · right
    rw [h1] at hsq
    have hsq2 : dist (projVec n s) (projVec n t) ^ 2 = Real.sqrt 2 ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]
      norm_num at hsq ⊢
      linarith
    nlinarith [dist_nonneg (x := projVec n s) (y := projVec n t), Real.sqrt_nonneg 2]

private lemma isosceles_of_two_distances {α : Type*} [Dist α] {A : Set α} {d₁ d₂ : ℝ}
    (h : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → dist x y = d₁ ∨ dist x y = d₂) :
    A.Triplewise (IsIsosceles · · ·) := by
  intro x hx y hy z hz hxy hyz hxz
  rcases h x hx y hy hxy with h1 | h1 <;>
  rcases h y hy z hz hyz with h2 | h2 <;>
  rcases h z hz x hx hxz.symm with h3 | h3
  · exact Or.inl (h1.trans h2.symm)
  · exact Or.inl (h1.trans h2.symm)
  · exact Or.inr (Or.inr (h3.trans h1.symm))
  · exact Or.inr (Or.inl (h2.trans h3.symm))
  · exact Or.inr (Or.inl (h2.trans h3.symm))
  · exact Or.inr (Or.inr (h3.trans h1.symm))
  · exact Or.inl (h1.trans h2.symm)
  · exact Or.inl (h1.trans h2.symm)

end HyperplaneConstruction

/--
Alweiss observed a lower bound of $\binom{n + 1}{2}$ from the vectors $e_i + e_j$ ($i \neq j$) in
the hyperplane $\sum x_k = 2$ of $\mathbb{R}^{n+1}$, isometric to $\mathbb{R}^n$.
-/
theorem erdos_503.variants.lower_bound (n : ℕ) :
    ∃ m ∈ {(A.ncard) | (A : Set (ℝ^n)) (_hA : A.IsIsosceles)}, (n + 1).choose 2 ≤ m := by
  cases n with
  | zero =>
    refine ⟨1, ⟨{(0 : ℝ^0)}, ⟨⟨⟨0, Set.mem_singleton 0⟩⟩, ?_⟩, Set.ncard_singleton 0⟩, Nat.zero_le 1⟩
    intro x hx y hy _ _ hxy _ _
    exact False.elim (hxy ((Set.mem_singleton_iff.mp hx).trans (Set.mem_singleton_iff.mp hy).symm))
  | succ m =>
    set n := m + 1
    let H := zeroSumSubspace n
    let b := (stdOrthonormalBasis ℝ H).reindex (finCongr (finrank_zeroSumSubspace n))
    let φ : H ≃ₗᵢ[ℝ] ℝ^n := b.repr
    let pairs : Finset (Finset (Fin (n + 1))) := (Finset.univ : Finset (Fin (n + 1))).powersetCard 2
    let lift : pairs → ℝ^n := fun s => φ ⟨projVec n s.1, projVec_mem_zeroSum (Finset.mem_powersetCard.mp s.2).2⟩
    have hlift_dist : ∀ s t : pairs, dist (lift s) (lift t) = dist (projVec n s.1) (projVec n t.1) := by
      intro s t
      exact φ.isometry.dist_eq _ _
    have hlift_inj : Function.Injective lift := by
      intro s t hst
      by_contra hne
      have hne1 : s.1 ≠ t.1 := fun h => hne (Subtype.ext h)
      have hd0 : dist (projVec n s.1) (projVec n t.1) = 0 := by
        rw [← hlift_dist s t, hst, dist_self]
      rcases dist_projVec_two_values (Finset.mem_powersetCard.mp s.2).2
          (Finset.mem_powersetCard.mp t.2).2 hne1 with h2 | hs2
      · linarith
      · have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
        linarith
    let A : Set (ℝ^n) := Set.range lift
    have hcard_pairs : pairs.card = (n + 1).choose 2 := by
      simp only [pairs, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hA_card : A.ncard = (n + 1).choose 2 := by
      rw [Set.ncard_range_of_injective hlift_inj, Nat.card_eq_fintype_card, Fintype.card_coe,
        hcard_pairs]
    have hA_nonempty : Nonempty A := by
      have hpos : 0 < pairs.card := by
        rw [hcard_pairs]
        exact Nat.choose_pos (Nat.succ_le_succ (Nat.succ_pos m))
      obtain ⟨s, hs⟩ := Finset.card_pos.mp hpos
      exact ⟨⟨lift ⟨s, hs⟩, ⟨⟨s, hs⟩, rfl⟩⟩⟩
    have hA_iso : A.IsIsosceles := by
      refine ⟨hA_nonempty, isosceles_of_two_distances (d₁ := 2) (d₂ := Real.sqrt 2) ?_⟩
      rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ hne
      have hne1 : s.1 ≠ t.1 := fun h => hne (congrArg lift (Subtype.ext h))
      rw [hlift_dist s t]
      exact dist_projVec_two_values (Finset.mem_powersetCard.mp s.2).2
        (Finset.mem_powersetCard.mp t.2).2 hne1
    exact ⟨A.ncard, ⟨A, hA_iso, rfl⟩, le_of_eq hA_card.symm⟩

end Erdos503

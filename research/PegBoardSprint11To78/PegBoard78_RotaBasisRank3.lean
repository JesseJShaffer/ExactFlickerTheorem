import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option autoImplicit false

/-!
# Peg Board Point #78 — Rota's Basis Conjecture for Rank at Most 3

Unconditional Lean 4.36 proof of `RotaBasisConjecture.rota_basis_conjecture.variants.rank_le_three`
from `FormalConjectures/Wikipedia/RotaBasisConjecture.lean` (Chan 1995):

  `theorem rota_basis_conjecture.variants.rank_le_three {α : Type*} (M : Matroid α) (n : ℕ)`
  `    (hn : n ≤ 3) (hr : M.eRank = n) (B : Fin n → Set α) (hB : ∀ i, M.IsBase (B i))`
  `    (hdisj : Pairwise (Disjoint on B)) :`
  `    ∃ C : Fin n → Set α, (∀ i, M.IsBase (C i)) ∧ Pairwise (Disjoint on C) ∧`
  `      ∀ i j, (C i ∩ B j).ncard = 1`
-/

namespace RotaBasisConjecture

open Function

/-! ### Basic matroid flat-geometry helpers -/

private lemma isBase_of_indep_encard_eq {α : Type*} {M : Matroid α} {n : ℕ} {I : Set α}
    (hr : M.eRank = n) (hI : M.Indep I) (hcard : I.encard = n) : M.IsBase I := by
  obtain ⟨B, hB, hIB⟩ := hI.exists_isBase_superset
  have hBcard : B.encard = n := hB.encard_eq_eRank.trans hr
  have hfin : I.Finite := (Set.finite_of_encard_eq_coe hBcard).subset hIB
  have hEq : I = B := hfin.eq_of_subset_of_encard_le hIB (by rw [hcard, hBcard])
  exact hEq ▸ hB

private lemma indep_singleton_of_mem_base {α : Type*} {M : Matroid α} {B : Set α} {x : α}
    (hB : M.IsBase B) (hx : x ∈ B) : M.Indep {x} :=
  hB.indep.subset (Set.singleton_subset_iff.mpr hx)

private lemma mem_cl_pair_left {α : Type*} {M : Matroid α} {x y : α}
    (hx : x ∈ M.E) (hy : y ∈ M.E) : x ∈ M.closure {x, y} :=
  M.subset_closure {x, y} (Set.insert_subset hx (Set.singleton_subset_iff.mpr hy)) (Set.mem_insert x {y})

private lemma mem_cl_pair_right {α : Type*} {M : Matroid α} {x y : α}
    (hx : x ∈ M.E) (hy : y ∈ M.E) : y ∈ M.closure {x, y} :=
  M.subset_closure {x, y} (Set.insert_subset hx (Set.singleton_subset_iff.mpr hy))
    (Set.mem_insert_of_mem x (Set.mem_singleton y))

private lemma not_mem_cl_empty_of_indep {α : Type*} {M : Matroid α} {x : α}
    (hx : M.Indep {x}) : x ∉ M.closure ∅ := by
  intro hmem
  have hle : M.eRk {x} ≤ M.eRk (M.closure ∅) := M.eRk_mono (Set.singleton_subset_iff.mpr hmem)
  rw [hx.eRk_eq_encard, Set.encard_singleton, M.eRk_closure_eq] at hle
  have h0 : M.eRk ∅ ≤ 0 := (M.eRk_le_encard ∅).trans (by simp)
  have h10 : (1 : ℕ∞) ≤ 0 := le_trans hle h0
  norm_num at h10

private lemma cl_singleton_eq_of_mem {α : Type*} {M : Matroid α} {x y : α}
    (hy : M.Indep {y}) (hyx : y ∈ M.closure {x}) : M.closure {y} = M.closure {x} := by
  have hmem : y ∈ M.closure (insert x ∅) \ M.closure ∅ :=
    ⟨by simpa using hyx, not_mem_cl_empty_of_indep hy⟩
  have hxy : x ∈ M.closure {y} := by simpa using (M.closure_exchange hmem).1
  exact Set.Subset.antisymm
    (M.closure_subset_closure_of_subset_closure (Set.singleton_subset_iff.mpr hyx))
    (M.closure_subset_closure_of_subset_closure (Set.singleton_subset_iff.mpr hxy))

private lemma mem_cl_singleton_symm {α : Type*} {M : Matroid α} {x y : α}
    (hx : M.Indep {x}) (hy : M.Indep {y}) (hyx : y ∈ M.closure {x}) : x ∈ M.closure {y} := by
  rw [cl_singleton_eq_of_mem hy hyx]
  exact M.subset_closure {x} hx.subset_ground (Set.mem_singleton x)

private lemma indep_pair_of_not_mem_cl {α : Type*} {M : Matroid α} {x y : α}
    (hx : M.Indep {x}) (hyE : y ∈ M.E) (hyx : y ∉ M.closure {x}) : M.Indep {x, y} := by
  rw [Set.pair_comm]
  exact hx.insert_indep_iff.mpr (Or.inl ⟨hyE, hyx⟩)

private lemma ne_of_not_mem_cl_singleton {α : Type*} {M : Matroid α} {x y : α}
    (hxE : x ∈ M.E) (hyx : y ∉ M.closure {x}) : x ≠ y := by
  rintro rfl
  exact hyx (M.subset_closure {x} (Set.singleton_subset_iff.mpr hxE) (Set.mem_singleton x))

private lemma not_mem_cl_of_mem_base_ne {α : Type*} {M : Matroid α} {B : Set α} {x y : α}
    (hB : M.IsBase B) (hx : x ∈ B) (hy : y ∈ B) (hne : x ≠ y) : y ∉ M.closure {x} := by
  have hind : M.Indep (insert y {x}) :=
    hB.indep.subset (Set.insert_subset hy (Set.singleton_subset_iff.mpr hx))
  rcases (indep_singleton_of_mem_base hB hx).insert_indep_iff.mp hind with h | h
  · exact h.2
  · exact absurd (Set.mem_singleton_iff.mp h).symm hne

private lemma cl_pair_eq_of_mem {α : Type*} {M : Matroid α} {x y z : α}
    (hx : M.Indep {x}) (hyE : y ∈ M.E) (hz : z ∈ M.closure {x, y}) (hzx : z ∉ M.closure {x}) :
    M.closure {x, z} = M.closure {x, y} := by
  have hmem : z ∈ M.closure (insert y {x}) \ M.closure {x} :=
    ⟨by simpa [Set.pair_comm] using hz, hzx⟩
  have hyxz : y ∈ M.closure {x, z} := by simpa [Set.pair_comm] using (M.closure_exchange hmem).1
  have hxE : x ∈ M.E := hx.subset_ground (Set.mem_singleton x)
  have hzE : z ∈ M.E := M.closure_subset_ground {x, y} hz
  exact Set.Subset.antisymm
    (M.closure_subset_closure_of_subset_closure
      (Set.insert_subset (mem_cl_pair_left hxE hyE) (Set.singleton_subset_iff.mpr hz)))
    (M.closure_subset_closure_of_subset_closure
      (Set.insert_subset (mem_cl_pair_left hxE hzE) (Set.singleton_subset_iff.mpr hyxz)))

private lemma cl_pair_eq_of_two_mem {α : Type*} {M : Matroid α} {x y u v : α}
    (hx : M.Indep {x}) (hyE : y ∈ M.E) (hu : M.Indep {u}) (hv : M.Indep {v})
    (hvu : v ∉ M.closure {u}) (huL : u ∈ M.closure {x, y}) (hvL : v ∈ M.closure {x, y}) :
    M.closure {u, v} = M.closure {x, y} := by
  have hxE : x ∈ M.E := hx.subset_ground (Set.mem_singleton x)
  by_cases hux : u ∈ M.closure {x}
  · have hvx : v ∉ M.closure {x} := by rwa [← cl_singleton_eq_of_mem hu hux]
    have hxv : M.closure {x, v} = M.closure {x, y} := cl_pair_eq_of_mem hx hyE hvL hvx
    have huv_not : u ∉ M.closure {v} := fun h => hvu (mem_cl_singleton_symm hv hu h)
    have hu_vx : u ∈ M.closure {v, x} := by rwa [Set.pair_comm, hxv]
    rw [Set.pair_comm, cl_pair_eq_of_mem hv hxE hu_vx huv_not, Set.pair_comm, hxv]
  · have hxu : M.closure {x, u} = M.closure {x, y} := cl_pair_eq_of_mem hx hyE huL hux
    have hv_ux : v ∈ M.closure {u, x} := by rwa [Set.pair_comm, hxu]
    rw [cl_pair_eq_of_mem hu hxE hv_ux hvu, Set.pair_comm, hxu]

private lemma cl_pair_inter_mem_singleton {α : Type*} {M : Matroid α} {x y z w : α}
    (hx : M.Indep {x}) (hyE : y ∈ M.E) (hzE : z ∈ M.E)
    (hzy : z ∉ M.closure {x, y}) (hwy : w ∈ M.closure {x, y}) (hwz : w ∈ M.closure {x, z}) :
    w ∈ M.closure {x} := by
  by_contra hwx
  have h1 := cl_pair_eq_of_mem hx hyE hwy hwx
  have h2 := cl_pair_eq_of_mem hx hzE hwz hwx
  have hz_mem : z ∈ M.closure {x, z} := mem_cl_pair_right (hx.subset_ground (Set.mem_singleton x)) hzE
  rw [← h2, h1] at hz_mem
  exact hzy hz_mem

private lemma not_base_subset_cl_pair {α : Type*} {M : Matroid α} {B : Set α} {x y : α}
    (hr : M.eRank = 3) (hB : M.IsBase B) : ¬ B ⊆ M.closure {x, y} := by
  intro hsub
  have h1 : M.eRk B ≤ M.eRk (M.closure {x, y}) := M.eRk_mono hsub
  rw [hB.indep.eRk_eq_encard, hB.encard_eq_eRank, hr, M.eRk_closure_eq] at h1
  have h2 : M.eRk {x, y} ≤ ({x, y} : Set α).encard := M.eRk_le_encard {x, y}
  have h3 : ({x, y} : Set α).encard ≤ 2 :=
    (Set.encard_insert_le {y} x).trans (by rw [Set.encard_singleton]; norm_num)
  have h32 : (3 : ℕ∞) ≤ 2 := le_trans h1 (le_trans h2 h3)
  norm_num at h32

private lemma isBase_triple_of_not_mem_cl {α : Type*} {M : Matroid α} {x y z : α}
    (hr : M.eRank = 3) (hx : M.Indep {x}) (hyE : y ∈ M.E) (hzE : z ∈ M.E)
    (hyx : y ∉ M.closure {x}) (hzxy : z ∉ M.closure {x, y}) : M.IsBase {x, y, z} := by
  have hxE : x ∈ M.E := hx.subset_ground (Set.mem_singleton x)
  have hxy : M.Indep {x, y} := indep_pair_of_not_mem_cl hx hyE hyx
  have hxyz : M.Indep {x, y, z} := by
    have := hxy.insert_indep_iff.mpr (Or.inl ⟨hzE, hzxy⟩)
    rwa [show insert z ({x, y} : Set α) = {x, y, z} by ext t; simp [or_comm, or_left_comm]] at this
  have hxy_ne : x ≠ y := ne_of_not_mem_cl_singleton hxE hyx
  have hxz_ne : x ≠ z := fun h => hzxy (h ▸ mem_cl_pair_left hxE hyE)
  have hyz_ne : y ≠ z := fun h => hzxy (h ▸ mem_cl_pair_right hxE hyE)
  have hcard : ({x, y, z} : Set α).encard = 3 :=
    Set.encard_eq_three.mpr ⟨x, y, z, hxy_ne, hxz_ne, hyz_ne, rfl⟩
  exact isBase_of_indep_encard_eq hr hxyz (by simpa using hcard)

/-! ### Small `Fin 3` helpers -/

private def mkFin3 {α : Type*} (x0 x1 x2 : α) : Fin 3 → α :=
  fun i => if i = 0 then x0 else if i = 1 then x1 else x2

private lemma mkFin3_inj {α : Type*} {x0 x1 x2 : α}
    (h01 : x0 ≠ x1) (h02 : x0 ≠ x2) (h12 : x1 ≠ x2) :
    Function.Injective (mkFin3 x0 x1 x2) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp only [mkFin3] at hij
  · rfl
  · exact absurd hij h01
  · exact absurd hij h02
  · exact absurd hij.symm h01
  · rfl
  · exact absurd hij h12
  · exact absurd hij.symm h02
  · exact absurd hij.symm h12
  · rfl

private lemma fin3_third (i j : Fin 3) (hij : i ≠ j) :
    ∃ k : Fin 3, k ≠ i ∧ k ≠ j ∧ ∀ t : Fin 3, t = i ∨ t = j ∨ t = k := by
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact ⟨2, by norm_num, by norm_num, fun t => by fin_cases t <;> simp⟩
  · exact ⟨1, by norm_num, by norm_num, fun t => by fin_cases t <;> simp⟩
  · exact ⟨2, by norm_num, by norm_num, fun t => by fin_cases t <;> simp⟩
  · exact absurd rfl hij
  · exact ⟨0, by norm_num, by norm_num, fun t => by fin_cases t <;> simp⟩
  · exact ⟨1, by norm_num, by norm_num, fun t => by fin_cases t <;> simp⟩
  · exact ⟨0, by norm_num, by norm_num, fun t => by fin_cases t <;> simp⟩
  · exact absurd rfl hij

private lemma rota_of_perm {α : Type*} {M : Matroid α} {n : ℕ}
    {B : Fin n → Set α} (π : Equiv.Perm (Fin n))
    (h : ∃ C : Fin n → Set α, (∀ i, M.IsBase (C i)) ∧ Pairwise (Disjoint on C) ∧
      ∀ i j, (C i ∩ B (π j)).ncard = 1) :
    ∃ C : Fin n → Set α, (∀ i, M.IsBase (C i)) ∧ Pairwise (Disjoint on C) ∧
      ∀ i j, (C i ∩ B j).ncard = 1 := by
  rcases h with ⟨C, hC, hCdisj, hCint⟩
  exact ⟨C, hC, hCdisj, fun i j => by simpa using hCint i (π.symm j)⟩

/-! ### Rank 2 -/

private lemma rota_rank_two {α : Type*} (M : Matroid α) (hr : M.eRank = 2)
    (B : Fin 2 → Set α) (hB : ∀ i, M.IsBase (B i)) (hdisj : Pairwise (Disjoint on B)) :
    ∃ C : Fin 2 → Set α, (∀ i, M.IsBase (C i)) ∧ Pairwise (Disjoint on C) ∧
      ∀ i j, (C i ∩ B j).ncard = 1 := by
  obtain ⟨a₀, a₁, ha_ne, hB0⟩ := Set.encard_eq_two.mp ((hB 0).encard_eq_eRank.trans hr)
  obtain ⟨b₀, b₁, hb_ne, hB1⟩ := Set.encard_eq_two.mp ((hB 1).encard_eq_eRank.trans hr)
  have ha₀B : a₀ ∈ B 0 := hB0.symm ▸ Set.mem_insert a₀ {a₁}
  have ha₁B : a₁ ∈ B 0 := hB0.symm ▸ Set.mem_insert_of_mem a₀ (Set.mem_singleton a₁)
  have hb₀B : b₀ ∈ B 1 := hB1.symm ▸ Set.mem_insert b₀ {b₁}
  have hb₁B : b₁ ∈ B 1 := hB1.symm ▸ Set.mem_insert_of_mem b₀ (Set.mem_singleton b₁)
  have hdisj01 : Disjoint (B 0) (B 1) := hdisj (by norm_num : (0 : Fin 2) ≠ 1)
  have hne_ab : ∀ x ∈ B 0, ∀ y ∈ B 1, x ≠ y := fun x hx y hy h =>
    Set.disjoint_left.mp hdisj01 hx (h ▸ hy)
  have ha₀I := indep_singleton_of_mem_base (hB 0) ha₀B
  have ha₁I := indep_singleton_of_mem_base (hB 0) ha₁B
  have hb₀I := indep_singleton_of_mem_base (hB 1) hb₀B
  have hb₁I := indep_singleton_of_mem_base (hB 1) hb₁B
  have make_sol : ∀ y₀ y₁ : α, y₀ ∈ B 1 → y₁ ∈ B 1 → y₀ ≠ y₁ →
      y₀ ∉ M.closure {a₀} → y₁ ∉ M.closure {a₁} →
      ∃ C : Fin 2 → Set α, (∀ i, M.IsBase (C i)) ∧ Pairwise (Disjoint on C) ∧
        ∀ i j, (C i ∩ B j).ncard = 1 := by
    intro y₀ y₁ hy₀B hy₁B hyne hy₀cl hy₁cl
    let C : Fin 2 → Set α := fun i => if i = 0 then {a₀, y₀} else {a₁, y₁}
    have hfin2 : ∀ t : Fin 2, t = 0 ∨ t = 1 := fun t => by
      fin_cases t
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hinter : ∀ (u v : α) (S T : Set α), Disjoint S T → u ∈ S → v ∈ T →
        (({u, v} : Set α) ∩ S).ncard = 1 := fun u v S T hd hu hv => by
      rw [show ({u, v} : Set α) ∩ S = {u} by
        ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        exact ⟨fun ⟨hx, hxS⟩ => hx.elim id fun h => absurd (h ▸ hxS) (Set.disjoint_right.mp hd hv),
          fun h => ⟨Or.inl h, h ▸ hu⟩⟩, Set.ncard_singleton]
    refine ⟨C, fun i => ?_, fun i j hij => ?_, fun i j => ?_⟩
    · rcases hfin2 i with rfl | rfl <;> simp only [C]
      · exact isBase_of_indep_encard_eq hr
          (indep_pair_of_not_mem_cl ha₀I ((hB 1).subset_ground hy₀B) hy₀cl)
          (by simpa using Set.encard_eq_two.mpr ⟨a₀, y₀, hne_ab _ ha₀B _ hy₀B, rfl⟩)
      · exact isBase_of_indep_encard_eq hr
          (indep_pair_of_not_mem_cl ha₁I ((hB 1).subset_ground hy₁B) hy₁cl)
          (by simpa using Set.encard_eq_two.mpr ⟨a₁, y₁, hne_ab _ ha₁B _ hy₁B, rfl⟩)
    · have h01 : Disjoint ({a₀, y₀} : Set α) {a₁, y₁} := Set.disjoint_left.mpr fun x h0 h1 => by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h0 h1
        rcases h0 with rfl | rfl <;> rcases h1 with h | h
        · exact ha_ne h
        · exact hne_ab _ ha₀B _ hy₁B h
        · exact hne_ab _ ha₁B _ hy₀B h.symm
        · exact hyne h
      rcases hfin2 i with rfl | rfl <;> rcases hfin2 j with rfl | rfl
      · exact absurd rfl hij
      · exact h01
      · exact h01.symm
      · exact absurd rfl hij
    · rcases hfin2 i with rfl | rfl <;> rcases hfin2 j with rfl | rfl
      · exact hinter a₀ y₀ (B 0) (B 1) hdisj01 ha₀B hy₀B
      · simpa [C, Set.pair_comm] using hinter y₀ a₀ (B 1) (B 0) hdisj01.symm hy₀B ha₀B
      · exact hinter a₁ y₁ (B 0) (B 1) hdisj01 ha₁B hy₁B
      · simpa [C, Set.pair_comm] using hinter y₁ a₁ (B 1) (B 0) hdisj01.symm hy₁B ha₁B
  by_cases h00 : b₀ ∈ M.closure {a₀}
  · have hcl : M.closure {b₀} = M.closure {a₀} := cl_singleton_eq_of_mem hb₀I h00
    refine make_sol b₁ b₀ hb₁B hb₀B hb_ne.symm
      (fun h => not_mem_cl_of_mem_base_ne (hB 1) hb₀B hb₁B hb_ne (hcl.symm ▸ h))
      (fun h => not_mem_cl_of_mem_base_ne (hB 0) ha₀B ha₁B ha_ne
        (hcl ▸ (cl_singleton_eq_of_mem hb₀I h).symm ▸
          M.subset_closure {a₁} ha₁I.subset_ground (Set.mem_singleton a₁)))
  · by_cases h11 : b₁ ∈ M.closure {a₁}
    · have hcl : M.closure {b₁} = M.closure {a₁} := cl_singleton_eq_of_mem hb₁I h11
      refine make_sol b₁ b₀ hb₁B hb₀B hb_ne.symm
        (fun h => not_mem_cl_of_mem_base_ne (hB 0) ha₀B ha₁B ha_ne
          ((cl_singleton_eq_of_mem hb₁I h).symm ▸ hcl ▸
            M.subset_closure {a₁} ha₁I.subset_ground (Set.mem_singleton a₁)))
        (fun h => not_mem_cl_of_mem_base_ne (hB 1) hb₁B hb₀B hb_ne.symm (hcl.symm ▸ h))
    · exact make_sol b₀ b₁ hb₀B hb₁B hb_ne h00 h11

/-! ### `3 × 3` Hall's marriage lemma -/

private lemma hall_three_at_zero (P : Fin 3 → Fin 3 → Prop)
    (h1 : ∀ i, ∃ k, P i k)
    (h2 : ∀ i j, i ≠ j → ∃ k₁ k₂, k₁ ≠ k₂ ∧ (P i k₁ ∨ P j k₁) ∧ (P i k₂ ∨ P j k₂))
    (h3 : ∀ k, ∃ i, P i k) (hp00 : P 0 0) :
    ∃ τ : Fin 3 → Fin 3, Function.Bijective τ ∧ ∀ i, P i (τ i) := by
  have mk : ∀ k0 k1 k2 : Fin 3, k0 ≠ k1 → k0 ≠ k2 → k1 ≠ k2 →
      P 0 k0 → P 1 k1 → P 2 k2 →
      ∃ τ : Fin 3 → Fin 3, Function.Bijective τ ∧ ∀ i, P i (τ i) :=
    fun k0 k1 k2 h01 h02 h12 p0 p1 p2 =>
      ⟨mkFin3 k0 k1 k2, Finite.injective_iff_bijective.mp (mkFin3_inj h01 h02 h12),
        fun i => by fin_cases i <;> assumption⟩
  have hnot_only0 : ∀ i j : Fin 3, i ≠ j → (¬ P i 1 ∧ ¬ P i 2 ∧ ¬ P j 1 ∧ ¬ P j 2) → False := by
    rintro i j hij ⟨a1, a2, b1, b2⟩
    obtain ⟨k1, k2, hk12, hka, hkb⟩ := h2 i j hij
    fin_cases k1 <;> fin_cases k2 <;> simp_all
  have hcol_or : ∀ i : Fin 3, ¬ P i 1 → ¬ P i 2 → P i 0 := fun i h1' h2' => by
    obtain ⟨k, hk⟩ := h1 i; fin_cases k <;> simp_all
  by_cases h11 : P 1 1
  · by_cases h22 : P 2 2
    · exact mk 0 1 2 (by norm_num) (by norm_num) (by norm_num) hp00 h11 h22
    · by_cases h21 : P 2 1
      · by_cases h12 : P 1 2
        · exact mk 0 2 1 (by norm_num) (by norm_num) (by norm_num) hp00 h12 h21
        · have hp02 : P 0 2 := by obtain ⟨i, hi⟩ := h3 2; fin_cases i <;> simp_all
          obtain ⟨k1, k2, hk12, ha, hb⟩ := h2 1 2 (by norm_num)
          have h0 : P 1 0 ∨ P 2 0 := by fin_cases k1 <;> fin_cases k2 <;> simp_all
          rcases h0 with hp10 | hp20
          · exact mk 2 0 1 (by norm_num) (by norm_num) (by norm_num) hp02 hp10 h21
          · exact mk 2 1 0 (by norm_num) (by norm_num) (by norm_num) hp02 h11 hp20
      · have hp20 : P 2 0 := hcol_or 2 h21 h22
        by_cases h02 : P 0 2
        · exact mk 2 1 0 (by norm_num) (by norm_num) (by norm_num) h02 h11 hp20
        · have hp12 : P 1 2 := by obtain ⟨i, hi⟩ := h3 2; fin_cases i <;> simp_all
          have hp01 : P 0 1 := by
            by_contra h01
            exact hnot_only0 0 2 (by norm_num) ⟨h01, h02, h21, h22⟩
          exact mk 1 2 0 (by norm_num) (by norm_num) (by norm_num) hp01 hp12 hp20
  · by_cases h12 : P 1 2
    · by_cases h21 : P 2 1
      · exact mk 0 2 1 (by norm_num) (by norm_num) (by norm_num) hp00 h12 h21
      · by_cases h22 : P 2 2
        · have hp01 : P 0 1 := by obtain ⟨i, hi⟩ := h3 1; fin_cases i <;> simp_all
          obtain ⟨k1, k2, hk12, ha, hb⟩ := h2 1 2 (by norm_num)
          have h0 : P 1 0 ∨ P 2 0 := by fin_cases k1 <;> fin_cases k2 <;> simp_all
          rcases h0 with hp10 | hp20
          · exact mk 1 0 2 (by norm_num) (by norm_num) (by norm_num) hp01 hp10 h22
          · exact mk 1 2 0 (by norm_num) (by norm_num) (by norm_num) hp01 h12 hp20
        · have hp20 : P 2 0 := hcol_or 2 h21 h22
          have hp01 : P 0 1 := by obtain ⟨i, hi⟩ := h3 1; fin_cases i <;> simp_all
          exact mk 1 2 0 (by norm_num) (by norm_num) (by norm_num) hp01 h12 hp20
    · have hp10 : P 1 0 := hcol_or 1 h11 h12
      by_cases h01 : P 0 1
      · by_cases h22 : P 2 2
        · exact mk 1 0 2 (by norm_num) (by norm_num) (by norm_num) h01 hp10 h22
        · have hp02 : P 0 2 := by obtain ⟨i, hi⟩ := h3 2; fin_cases i <;> simp_all
          have hp21 : P 2 1 := by
            by_contra h21
            exact hnot_only0 1 2 (by norm_num) ⟨h11, h12, h21, h22⟩
          exact mk 2 0 1 (by norm_num) (by norm_num) (by norm_num) hp02 hp10 hp21
      · have hp02 : P 0 2 := by
          by_contra h02
          exact hnot_only0 0 1 (by norm_num) ⟨h01, h02, h11, h12⟩
        have hp21 : P 2 1 := by obtain ⟨i, hi⟩ := h3 1; fin_cases i <;> simp_all
        exact mk 2 0 1 (by norm_num) (by norm_num) (by norm_num) hp02 hp10 hp21

private lemma hall_three (P : Fin 3 → Fin 3 → Prop)
    (h1 : ∀ i, ∃ k, P i k)
    (h2 : ∀ i j, i ≠ j → ∃ k₁ k₂, k₁ ≠ k₂ ∧ (P i k₁ ∨ P j k₁) ∧ (P i k₂ ∨ P j k₂))
    (h3 : ∀ k, ∃ i, P i k) :
    ∃ τ : Fin 3 → Fin 3, Function.Bijective τ ∧ ∀ i, P i (τ i) := by
  obtain ⟨k0, hk0⟩ := h1 0
  let sw : Equiv.Perm (Fin 3) := Equiv.swap 0 k0
  let Q : Fin 3 → Fin 3 → Prop := fun i k => P i (sw k)
  have hQ1 : ∀ i, ∃ k, Q i k := fun i =>
    let ⟨k, hk⟩ := h1 i; ⟨sw.symm k, by simpa [Q] using hk⟩
  have hQ2 : ∀ i j, i ≠ j → ∃ k₁ k₂, k₁ ≠ k₂ ∧ (Q i k₁ ∨ Q j k₁) ∧ (Q i k₂ ∨ Q j k₂) := by
    intro i j hij
    obtain ⟨k₁, k₂, hne, ha, hb⟩ := h2 i j hij
    exact ⟨sw.symm k₁, sw.symm k₂, fun h => hne (sw.symm.injective h),
      by simpa [Q] using ha, by simpa [Q] using hb⟩
  have hQ3 : ∀ k, ∃ i, Q i k := fun k => h3 (sw k)
  have hQ00 : Q 0 0 := by simpa [Q, sw] using hk0
  obtain ⟨τ, hτbij, hτQ⟩ := hall_three_at_zero Q hQ1 hQ2 hQ3 hQ00
  exact ⟨sw ∘ τ, sw.bijective.comp hτbij, hτQ⟩

/-! ### Rank 3: from obstruction-free matching to transversal bases -/

private lemma rota_of_good_matching {α : Type*} (M : Matroid α) (hr : M.eRank = 3)
    (B : Fin 3 → Set α) (hB : ∀ i, M.IsBase (B i)) (hdisj : Pairwise (Disjoint on B))
    (a b c : Fin 3 → α)
    (ha_B : ∀ i, a i ∈ B 0) (ha_inj : Function.Injective a)
    (hb_B : ∀ i, b i ∈ B 1) (hb_inj : Function.Injective b)
    (hc_B : ∀ i, c i ∈ B 2) (hc_inj : Function.Injective c)
    (hB2_eq : B 2 = {c 0, c 1, c 2})
    (hnp : ∀ i, b i ∉ M.closure {a i})
    (hdist : ∀ i j, i ≠ j → M.closure {a i, b i} ≠ M.closure {a j, b j})
    (hnoconc : ∀ k, ¬ (∀ i, c k ∈ M.closure {a i, b i})) :
    ∃ C : Fin 3 → Set α, (∀ i, M.IsBase (C i)) ∧ Pairwise (Disjoint on C) ∧
      ∀ i j, (C i ∩ B j).ncard = 1 := by
  let L : Fin 3 → Set α := fun i => M.closure {a i, b i}
  let P : Fin 3 → Fin 3 → Prop := fun i k => c k ∉ L i
  have h1 : ∀ i, ∃ k, P i k := by
    intro i; by_contra hall; push Not at hall
    refine not_base_subset_cl_pair (x := a i) (y := b i) hr (hB 2) ?_
    rw [hB2_eq]
    intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact not_not.mp (hall 0)
    · exact not_not.mp (hall 1)
    · exact not_not.mp (hall 2)
  have h2 : ∀ i j, i ≠ j → ∃ k₁ k₂, k₁ ≠ k₂ ∧ (P i k₁ ∨ P j k₁) ∧ (P i k₂ ∨ P j k₂) := by
    intro i j hij; by_contra hno2; push Not at hno2
    have hatmost : ∀ k₁ k₂ : Fin 3, k₁ ≠ k₂ → ¬ (c k₁ ∈ L i ∧ c k₁ ∈ L j ∧ c k₂ ∈ L i ∧ c k₂ ∈ L j) := by
      rintro k₁ k₂ hk12 ⟨h1i, h1j, h2i, h2j⟩
      have hck12 := not_mem_cl_of_mem_base_ne (hB 2) (hc_B k₁) (hc_B k₂) (fun h => hk12 (hc_inj h))
      have hLi := cl_pair_eq_of_two_mem (indep_singleton_of_mem_base (hB 0) (ha_B i))
        ((hB 1).subset_ground (hb_B i)) (indep_singleton_of_mem_base (hB 2) (hc_B k₁))
        (indep_singleton_of_mem_base (hB 2) (hc_B k₂)) hck12 h1i h2i
      have hLj := cl_pair_eq_of_two_mem (indep_singleton_of_mem_base (hB 0) (ha_B j))
        ((hB 1).subset_ground (hb_B j)) (indep_singleton_of_mem_base (hB 2) (hc_B k₁))
        (indep_singleton_of_mem_base (hB 2) (hc_B k₂)) hck12 h1j h2j
      exact hdist i j hij (hLi.symm.trans hLj)
    by_cases h0 : P i 0 ∨ P j 0
    · have h1f := hno2 0 1 (by norm_num) h0
      have h2f := hno2 0 2 (by norm_num) h0
      exact hatmost 1 2 (by norm_num) ⟨not_not.mp h1f.1, not_not.mp h1f.2, not_not.mp h2f.1, not_not.mp h2f.2⟩
    · push Not at h0
      by_cases h1c : P i 1 ∨ P j 1
      · have h2f := hno2 1 2 (by norm_num) h1c
        exact hatmost 0 2 (by norm_num) ⟨not_not.mp h0.1, not_not.mp h0.2, not_not.mp h2f.1, not_not.mp h2f.2⟩
      · push Not at h1c
        exact hatmost 0 1 (by norm_num) ⟨not_not.mp h0.1, not_not.mp h0.2, not_not.mp h1c.1, not_not.mp h1c.2⟩
  have h3 : ∀ k, ∃ i, P i k := fun k => by
    by_contra hall; push Not at hall
    exact hnoconc k fun i => not_not.mp (hall i)
  obtain ⟨τ, hτbij, hτP⟩ := hall_three P h1 h2 h3
  let C : Fin 3 → Set α := fun i => {a i, b i, c (τ i)}
  have hdisj_el : ∀ r s : Fin 3, r ≠ s → ∀ x ∈ B r, ∀ y ∈ B s, x ≠ y :=
    fun r s hrs x hx y hy h => Set.disjoint_left.mp (hdisj hrs) hx (h ▸ hy)
  refine ⟨C, fun i => isBase_triple_of_not_mem_cl hr (indep_singleton_of_mem_base (hB 0) (ha_B i))
      ((hB 1).subset_ground (hb_B i)) ((hB 2).subset_ground (hc_B (τ i))) (hnp i) (hτP i),
    fun i j hij => Set.disjoint_left.mpr fun x hxi hxj => ?_, fun i j => ?_⟩
  · simp only [C, Set.mem_insert_iff, Set.mem_singleton_iff] at hxi hxj
    rcases hxi with rfl | rfl | rfl <;> rcases hxj with h | h | h
    · exact hij (ha_inj h)
    · exact hdisj_el 0 1 (by norm_num) _ (ha_B i) _ (hb_B j) h
    · exact hdisj_el 0 2 (by norm_num) _ (ha_B i) _ (hc_B (τ j)) h
    · exact hdisj_el 1 0 (by norm_num) _ (hb_B i) _ (ha_B j) h
    · exact hij (hb_inj h)
    · exact hdisj_el 1 2 (by norm_num) _ (hb_B i) _ (hc_B (τ j)) h
    · exact hdisj_el 2 0 (by norm_num) _ (hc_B (τ i)) _ (ha_B j) h
    · exact hdisj_el 2 1 (by norm_num) _ (hc_B (τ i)) _ (hb_B j) h
    · exact hij (hτbij.1 (hc_inj h))
  · have hj3 : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
    rcases hj3 with rfl | rfl | rfl
    · rw [show C i ∩ B 0 = {a i} by
        ext x; simp only [C, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        refine ⟨fun ⟨hx, hB0x⟩ => ?_, fun h => ⟨Or.inl h, h ▸ ha_B i⟩⟩
        rcases hx with rfl | rfl | rfl
        · rfl
        · exact absurd hB0x (Set.disjoint_right.mp (hdisj (by norm_num : (0 : Fin 3) ≠ 1)) (hb_B i))
        · exact absurd hB0x (Set.disjoint_right.mp (hdisj (by norm_num : (0 : Fin 3) ≠ 2)) (hc_B (τ i))),
        Set.ncard_singleton]
    · rw [show C i ∩ B 1 = {b i} by
        ext x; simp only [C, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        refine ⟨fun ⟨hx, hB1x⟩ => ?_, fun h => ⟨Or.inr (Or.inl h), h ▸ hb_B i⟩⟩
        rcases hx with rfl | rfl | rfl
        · exact absurd hB1x (Set.disjoint_left.mp (hdisj (by norm_num : (0 : Fin 3) ≠ 1)) (ha_B i))
        · rfl
        · exact absurd hB1x (Set.disjoint_right.mp (hdisj (by norm_num : (1 : Fin 3) ≠ 2)) (hc_B (τ i))),
        Set.ncard_singleton]
    · rw [show C i ∩ B 2 = {c (τ i)} by
        ext x; simp only [C, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        refine ⟨fun ⟨hx, hB2x⟩ => ?_, fun h => ⟨Or.inr (Or.inr h), h ▸ hc_B (τ i)⟩⟩
        rcases hx with rfl | rfl | rfl
        · exact absurd hB2x (Set.disjoint_left.mp (hdisj (by norm_num : (0 : Fin 3) ≠ 2)) (ha_B i))
        · exact absurd hB2x (Set.disjoint_left.mp (hdisj (by norm_num : (1 : Fin 3) ≠ 2)) (hb_B i))
        · rfl,
        Set.ncard_singleton]

/-! ### Rank 3 Case 1: `B 0` and `B 1` share at least one parallel pair -/

private lemma rota_parallel_cycle {α : Type*} (M : Matroid α) (hr : M.eRank = 3)
    (B : Fin 3 → Set α) (hB : ∀ i, M.IsBase (B i)) (hdisj : Pairwise (Disjoint on B))
    (a0 a1 a2 b0 b1 b2 c0 c1 c2 : α)
    (ha01 : a0 ≠ a1) (ha02 : a0 ≠ a2) (ha12 : a1 ≠ a2) (hB0 : B 0 = {a0, a1, a2})
    (hb01 : b0 ≠ b1) (hb02 : b0 ≠ b2) (hb12 : b1 ≠ b2) (hB1 : B 1 = {b0, b1, b2})
    (hc01 : c0 ≠ c1) (hc02 : c0 ≠ c2) (hc12 : c1 ≠ c2) (hB2 : B 2 = {c0, c1, c2})
    (hpar0 : b0 ∈ M.closure {a0})
    (hb2_na1 : b2 ∉ M.closure {a1})
    (hb1_n02 : b1 ∉ M.closure {a0, a2})
    (hb2_n01 : b2 ∉ M.closure {a0, a1}) :
    ∃ C : Fin 3 → Set α, (∀ i, M.IsBase (C i)) ∧ Pairwise (Disjoint on C) ∧
      ∀ i j, (C i ∩ B j).ncard = 1 := by
  have ha0B : a0 ∈ B 0 := hB0.symm ▸ Set.mem_insert _ _
  have ha1B : a1 ∈ B 0 := hB0.symm ▸ Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  have ha2B : a2 ∈ B 0 := hB0.symm ▸ Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hb0B : b0 ∈ B 1 := hB1.symm ▸ Set.mem_insert _ _
  have hb1B : b1 ∈ B 1 := hB1.symm ▸ Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  have hb2B : b2 ∈ B 1 := hB1.symm ▸ Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hc0B : c0 ∈ B 2 := hB2.symm ▸ Set.mem_insert _ _
  have hc1B : c1 ∈ B 2 := hB2.symm ▸ Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  have hc2B : c2 ∈ B 2 := hB2.symm ▸ Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have ha0I := indep_singleton_of_mem_base (hB 0) ha0B
  have ha1I := indep_singleton_of_mem_base (hB 0) ha1B
  have ha2I := indep_singleton_of_mem_base (hB 0) ha2B
  have hb0I := indep_singleton_of_mem_base (hB 1) hb0B
  have hb1I := indep_singleton_of_mem_base (hB 1) hb1B
  have hb2I := indep_singleton_of_mem_base (hB 1) hb2B
  have ha0E := (hB 0).subset_ground ha0B; have ha1E := (hB 0).subset_ground ha1B; have ha2E := (hB 0).subset_ground ha2B
  have hb0E := (hB 1).subset_ground hb0B; have hb1E := (hB 1).subset_ground hb1B; have hb2E := (hB 1).subset_ground hb2B
  have hcl_b0a0 : M.closure {b0} = M.closure {a0} := cl_singleton_eq_of_mem hb0I hpar0
  have hb1_na0 : b1 ∉ M.closure {a0} := by
    rw [← hcl_b0a0]; exact not_mem_cl_of_mem_base_ne (hB 1) hb0B hb1B hb01
  have hb0_na2 : b0 ∉ M.closure {a2} := fun h =>
    not_mem_cl_of_mem_base_ne (hB 0) ha0B ha2B ha02
      (hcl_b0a0 ▸ (cl_singleton_eq_of_mem hb0I h).symm ▸ M.subset_closure {a2} ha2I.subset_ground (Set.mem_singleton a2))
  have hL02 : M.closure {a2, b0} = M.closure {a0, a2} :=
    cl_pair_eq_of_two_mem ha0I ha2E ha2I hb0I hb0_na2 (mem_cl_pair_right ha0E ha2E)
      (M.closure_subset_closure (Set.singleton_subset_iff.mpr (Set.mem_insert a0 {a2})) hpar0)
  have ha1_n02 : a1 ∉ M.closure {a0, a2} := fun h =>
    not_base_subset_cl_pair hr (hB 0)
      (hB0 ▸ Set.insert_subset (mem_cl_pair_left ha0E ha2E) (Set.insert_subset h (Set.singleton_subset_iff.mpr (mem_cl_pair_right ha0E ha2E))))
  have hb2_na0b1 : b2 ∉ M.closure {a0, b1} := fun h => by
    have hcl : M.closure {a0, b1} = M.closure {b0, b1} :=
      cl_pair_eq_of_two_mem hb0I hb1E ha0I hb1I hb1_na0
        (M.closure_subset_closure (Set.singleton_subset_iff.mpr (Set.mem_insert b0 {b1}))
          (mem_cl_singleton_symm ha0I hb0I hpar0))
        (mem_cl_pair_right hb0E hb1E)
    exact not_base_subset_cl_pair hr (hB 1)
      (hB1 ▸ Set.insert_subset (mem_cl_pair_left hb0E hb1E)
        (Set.insert_subset (mem_cl_pair_right hb0E hb1E) (Set.singleton_subset_iff.mpr (hcl ▸ h))))
  refine rota_of_good_matching M hr B hB hdisj (mkFin3 a0 a1 a2) (mkFin3 b1 b2 b0) (mkFin3 c0 c1 c2)
    (fun i => by fin_cases i <;> simp [mkFin3, ha0B, ha1B, ha2B]) (mkFin3_inj ha01 ha02 ha12)
    (fun i => by fin_cases i <;> simp [mkFin3, hb0B, hb1B, hb2B]) (mkFin3_inj hb12 hb01.symm hb02.symm)
    (fun i => by fin_cases i <;> simp [mkFin3, hc0B, hc1B, hc2B]) (mkFin3_inj hc01 hc02 hc12)
    (by simpa [mkFin3] using hB2) ?_ ?_ ?_
  · intro i; fin_cases i
    · exact hb1_na0
    · exact hb2_na1
    · exact hb0_na2
  · intro i j hij
    have h01 : M.closure {a0, b1} ≠ M.closure {a1, b2} := fun heq => hb2_na0b1 (heq ▸ mem_cl_pair_right ha1E hb2E)
    have h02 : M.closure {a0, b1} ≠ M.closure {a2, b0} := fun heq => hb1_n02 (hL02 ▸ heq ▸ mem_cl_pair_right ha0E hb1E)
    have h12 : M.closure {a1, b2} ≠ M.closure {a2, b0} := fun heq => ha1_n02 (hL02 ▸ heq ▸ mem_cl_pair_left ha1E hb2E)
    fin_cases i <;> fin_cases j <;> simp only [mkFin3]
    · exact absurd rfl hij
    · exact h01
    · exact h02
    · exact h01.symm
    · exact absurd rfl hij
    · exact h12
    · exact h02.symm
    · exact h12.symm
    · exact absurd rfl hij
  · intro k hconc
    have hck_a0 : mkFin3 c0 c1 c2 k ∈ M.closure {a0} :=
      cl_pair_inter_mem_singleton ha0I ha2E hb1E hb1_n02 (hL02 ▸ hconc 2) (hconc 0)
    have hckB : mkFin3 c0 c1 c2 k ∈ B 2 := by fin_cases k <;> simp [mkFin3, hc0B, hc1B, hc2B]
    have hckI := indep_singleton_of_mem_base (hB 2) hckB
    have ha0_in_1 : a0 ∈ M.closure {a1, b2} :=
      M.closure_subset_closure_of_subset_closure (Set.singleton_subset_iff.mpr (hconc 1))
        (mem_cl_singleton_symm ha0I hckI hck_a0)
    have h_eq : M.closure {a1, a0} = M.closure {a1, b2} :=
      cl_pair_eq_of_mem ha1I hb2E ha0_in_1 (not_mem_cl_of_mem_base_ne (hB 0) ha1B ha0B ha01.symm)
    exact hb2_n01 (by rw [Set.pair_comm, h_eq]; exact mem_cl_pair_right ha1E hb2E)

private lemma rota_rank_three_with_parallel {α : Type*} (M : Matroid α) (hr : M.eRank = 3)
    (B : Fin 3 → Set α) (hB : ∀ i, M.IsBase (B i)) (hdisj : Pairwise (Disjoint on B))
    (a0 a1 a2 b0 b1 b2 c0 c1 c2 : α)
    (ha01 : a0 ≠ a1) (ha02 : a0 ≠ a2) (ha12 : a1 ≠ a2) (hB0 : B 0 = {a0, a1, a2})
    (hb01 : b0 ≠ b1) (hb02 : b0 ≠ b2) (hb12 : b1 ≠ b2) (hB1 : B 1 = {b0, b1, b2})
    (hc01 : c0 ≠ c1) (hc02 : c0 ≠ c2) (hc12 : c1 ≠ c2) (hB2 : B 2 = {c0, c1, c2})
    (hpar0 : b0 ∈ M.closure {a0}) :
    ∃ C : Fin 3 → Set α, (∀ i, M.IsBase (C i)) ∧ Pairwise (Disjoint on C) ∧
      ∀ i j, (C i ∩ B j).ncard = 1 := by
  have ha0B : a0 ∈ B 0 := hB0.symm ▸ Set.mem_insert _ _
  have ha1B : a1 ∈ B 0 := hB0.symm ▸ Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  have ha2B : a2 ∈ B 0 := hB0.symm ▸ Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hb0B : b0 ∈ B 1 := hB1.symm ▸ Set.mem_insert _ _
  have hb1B : b1 ∈ B 1 := hB1.symm ▸ Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  have hb2B : b2 ∈ B 1 := hB1.symm ▸ Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have ha0I := indep_singleton_of_mem_base (hB 0) ha0B
  have hb0I := indep_singleton_of_mem_base (hB 1) hb0B
  have ha0E := (hB 0).subset_ground ha0B; have ha1E := (hB 0).subset_ground ha1B; have ha2E := (hB 0).subset_ground ha2B
  have hcl_b0a0 : M.closure {b0} = M.closure {a0} := cl_singleton_eq_of_mem hb0I hpar0
  have hb1_na0 : b1 ∉ M.closure {a0} := by
    rw [← hcl_b0a0]; exact not_mem_cl_of_mem_base_ne (hB 1) hb0B hb1B hb01
  have hb2_na0 : b2 ∉ M.closure {a0} := by
    rw [← hcl_b0a0]; exact not_mem_cl_of_mem_base_ne (hB 1) hb0B hb2B hb02
  have ha2_n01 : a2 ∉ M.closure {a0, a1} := fun h =>
    not_base_subset_cl_pair hr (hB 0)
      (hB0 ▸ Set.insert_subset (mem_cl_pair_left ha0E ha1E) (Set.insert_subset (mem_cl_pair_right ha0E ha1E) (Set.singleton_subset_iff.mpr h)))
  have hnb01 : ¬ (b1 ∈ M.closure {a0, a1} ∧ b2 ∈ M.closure {a0, a1}) := fun ⟨h1, h2⟩ =>
    not_base_subset_cl_pair hr (hB 1) (hB1 ▸ Set.insert_subset
      (M.closure_subset_closure (Set.singleton_subset_iff.mpr (Set.mem_insert a0 {a1})) hpar0)
      (Set.insert_subset h1 (Set.singleton_subset_iff.mpr h2)))
  have hnb02 : ¬ (b1 ∈ M.closure {a0, a2} ∧ b2 ∈ M.closure {a0, a2}) := fun ⟨h1, h2⟩ =>
    not_base_subset_cl_pair hr (hB 1) (hB1 ▸ Set.insert_subset
      (M.closure_subset_closure (Set.singleton_subset_iff.mpr (Set.mem_insert a0 {a2})) hpar0)
      (Set.insert_subset h1 (Set.singleton_subset_iff.mpr h2)))
  have hB0_swap : B 0 = {a0, a2, a1} := by
    rw [hB0]; ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have h1_excl : b1 ∈ M.closure {a0, a1} → b1 ∉ M.closure {a0, a2} := fun h1 h2 =>
    hb1_na0 (cl_pair_inter_mem_singleton ha0I ha1E ha2E ha2_n01 h1 h2)
  have h2_excl : b2 ∈ M.closure {a0, a1} → b2 ∉ M.closure {a0, a2} := fun h1 h2 =>
    hb2_na0 (cl_pair_inter_mem_singleton ha0I ha1E ha2E ha2_n01 h1 h2)
  by_cases h11 : b1 ∈ M.closure {a1}
  · have h101 : b1 ∈ M.closure {a0, a1} :=
      M.closure_subset_closure (Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem a0 (Set.mem_singleton a1))) h11
    have h2n01 : b2 ∉ M.closure {a0, a1} := fun h => hnb01 ⟨h101, h⟩
    have h2na1 : b2 ∉ M.closure {a1} := fun h =>
      h2n01 (M.closure_subset_closure (Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem a0 (Set.mem_singleton a1))) h)
    exact rota_parallel_cycle M hr B hB hdisj a0 a1 a2 b0 b1 b2 c0 c1 c2
      ha01 ha02 ha12 hB0 hb01 hb02 hb12 hB1 hc01 hc02 hc12 hB2 hpar0 h2na1 (h1_excl h101) h2n01
  · by_cases h21 : b2 ∈ M.closure {a1}
    · have h201 : b2 ∈ M.closure {a0, a1} :=
        M.closure_subset_closure (Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem a0 (Set.mem_singleton a1))) h21
      have h1n01 : b1 ∉ M.closure {a0, a1} := fun h => hnb01 ⟨h, h201⟩
      have h2n02 : b2 ∉ M.closure {a0, a2} := h2_excl h201
      have h2na2 : b2 ∉ M.closure {a2} := fun h =>
        h2n02 (M.closure_subset_closure (Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem a0 (Set.mem_singleton a2))) h)
      exact rota_parallel_cycle M hr B hB hdisj a0 a2 a1 b0 b1 b2 c0 c1 c2
        ha02 ha01 ha12.symm hB0_swap hb01 hb02 hb12 hB1 hc01 hc02 hc12 hB2 hpar0 h2na2 h1n01 h2n02
    · by_cases h22 : b2 ∈ M.closure {a2}
      · have h202 : b2 ∈ M.closure {a0, a2} :=
          M.closure_subset_closure (Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem a0 (Set.mem_singleton a2))) h22
        exact rota_parallel_cycle M hr B hB hdisj a0 a1 a2 b0 b1 b2 c0 c1 c2
          ha01 ha02 ha12 hB0 hb01 hb02 hb12 hB1 hc01 hc02 hc12 hB2 hpar0 h21
          (fun h => hnb02 ⟨h, h202⟩) (fun h => h2_excl h h202)
      · by_cases hok : b1 ∉ M.closure {a0, a1} ∧ b2 ∉ M.closure {a0, a2}
        · exact rota_parallel_cycle M hr B hB hdisj a0 a2 a1 b0 b1 b2 c0 c1 c2
            ha02 ha01 ha12.symm hB0_swap hb01 hb02 hb12 hB1 hc01 hc02 hc12 hB2 hpar0 h22 hok.1 hok.2
        · push Not at hok
          by_cases h101 : b1 ∈ M.closure {a0, a1}
          · exact rota_parallel_cycle M hr B hB hdisj a0 a1 a2 b0 b1 b2 c0 c1 c2
              ha01 ha02 ha12 hB0 hb01 hb02 hb12 hB1 hc01 hc02 hc12 hB2 hpar0 h21
              (h1_excl h101) (fun h => hnb01 ⟨h101, h⟩)
          · have h202 : b2 ∈ M.closure {a0, a2} := hok h101
            exact rota_parallel_cycle M hr B hB hdisj a0 a1 a2 b0 b1 b2 c0 c1 c2
              ha01 ha02 ha12 hB0 hb01 hb02 hb12 hB1 hc01 hc02 hc12 hB2 hpar0 h21
              (fun h => hnb02 ⟨h, h202⟩) (fun h => h2_excl h h202)

/-! ### Rank 3 Case 2: All 9 elements pairwise non-parallel -/

private lemma rota_rank_three_no_parallel {α : Type*} (M : Matroid α) (hr : M.eRank = 3)
    (B : Fin 3 → Set α) (hB : ∀ i, M.IsBase (B i)) (hdisj : Pairwise (Disjoint on B))
    (hnonpar : ∀ r s : Fin 3, r ≠ s → ∀ x ∈ B r, ∀ y ∈ B s, y ∉ M.closure {x}) :
    ∃ C : Fin 3 → Set α, (∀ i, M.IsBase (C i)) ∧ Pairwise (Disjoint on C) ∧
      ∀ i j, (C i ∩ B j).ncard = 1 := by
  classical
  obtain ⟨a0, a1, a2, ha01, ha02, ha12, hB0⟩ := Set.encard_eq_three.mp ((hB 0).encard_eq_eRank.trans hr)
  obtain ⟨b0, b1, b2, hb01, hb02, hb12, hB1⟩ := Set.encard_eq_three.mp ((hB 1).encard_eq_eRank.trans hr)
  obtain ⟨c0, c1, c2, hc01, hc02, hc12, hB2⟩ := Set.encard_eq_three.mp ((hB 2).encard_eq_eRank.trans hr)
  let a := mkFin3 a0 a1 a2
  let b := mkFin3 b0 b1 b2
  let c := mkFin3 c0 c1 c2
  have ha_B : ∀ i, a i ∈ B 0 := fun i => by fin_cases i <;> simp [a, mkFin3, hB0]
  have hb_B : ∀ i, b i ∈ B 1 := fun i => by fin_cases i <;> simp [b, mkFin3, hB1]
  have hc_B : ∀ i, c i ∈ B 2 := fun i => by fin_cases i <;> simp [c, mkFin3, hB2]
  have ha_inj : Function.Injective a := mkFin3_inj ha01 ha02 ha12
  have hb_inj : Function.Injective b := mkFin3_inj hb01 hb02 hb12
  have hc_inj : Function.Injective c := mkFin3_inj hc01 hc02 hc12
  have hB0_a : B 0 = {a 0, a 1, a 2} := by simpa [a, mkFin3] using hB0
  have hB1_b : B 1 = {b 0, b 1, b 2} := by simpa [b, mkFin3] using hB1
  have hB2_c : B 2 = {c 0, c 1, c 2} := by simpa [c, mkFin3] using hB2
  by_cases hcopl : ∃ i j r s : Fin 3, i ≠ j ∧ r ≠ s ∧
      b r ∈ M.closure {a i, a j} ∧ b s ∈ M.closure {a i, a j}
  · obtain ⟨i0, i1, r0, r1, hi01, hr01, hbr0, hbr1⟩ := hcopl
    obtain ⟨i2, hi20, hi21, hicov⟩ := fin3_third i0 i1 hi01
    obtain ⟨r2, hr20, hr21, hrcov⟩ := fin3_third r0 r1 hr01
    have hbr2_not : b r2 ∉ M.closure {a i0, a i1} := fun hbr2 =>
      not_base_subset_cl_pair (x := a i0) (y := a i1) hr (hB 1) fun x hx => by
        have hcov : ∀ t : Fin 3, b t ∈ M.closure {a i0, a i1} := fun t => by
          rcases hrcov t with rfl | rfl | rfl <;> assumption
        rw [hB1_b] at hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl
        exacts [hcov 0, hcov 1, hcov 2]
    have hai2_not : a i2 ∉ M.closure {a i0, a i1} := fun hai2 =>
      not_base_subset_cl_pair (x := a i0) (y := a i1) hr (hB 0) fun x hx => by
        have h0m := mem_cl_pair_left ((hB 0).subset_ground (ha_B i0)) ((hB 0).subset_ground (ha_B i1))
        have h1m := mem_cl_pair_right ((hB 0).subset_ground (ha_B i0)) ((hB 0).subset_ground (ha_B i1))
        have hcov : ∀ t : Fin 3, a t ∈ M.closure {a i0, a i1} := fun t => by
          rcases hicov t with rfl | rfl | rfl <;> assumption
        rw [hB0_a] at hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl
        exacts [hcov 0, hcov 1, hcov 2]
    have hL0 : M.closure {a i0, b r0} = M.closure {a i0, a i1} :=
      cl_pair_eq_of_mem (indep_singleton_of_mem_base (hB 0) (ha_B i0))
        ((hB 0).subset_ground (ha_B i1)) hbr0 (hnonpar 0 1 (by norm_num) _ (ha_B i0) _ (hb_B r0))
    refine rota_of_good_matching M hr B hB hdisj (mkFin3 (a i0) (a i1) (a i2))
      (mkFin3 (b r0) (b r2) (b r1)) c
      (fun t => by fin_cases t <;> simp [mkFin3, ha_B])
      (mkFin3_inj (fun h => hi01 (ha_inj h)) (fun h => hi20.symm (ha_inj h)) (fun h => hi21.symm (ha_inj h)))
      (fun t => by fin_cases t <;> simp [mkFin3, hb_B])
      (mkFin3_inj (fun h => hr20.symm (hb_inj h)) (fun h => hr01 (hb_inj h)) (fun h => hr21 (hb_inj h)))
      hc_B hc_inj hB2_c
      (fun t => hnonpar 0 1 (by norm_num) _ (by fin_cases t <;> simp [mkFin3, ha_B]) _
        (by fin_cases t <;> simp [mkFin3, hb_B])) ?_ ?_
    · intro x y hxy
      have h01 : M.closure {a i0, b r0} ≠ M.closure {a i1, b r2} := fun heq =>
        hbr2_not (hL0 ▸ heq ▸ mem_cl_pair_right ((hB 0).subset_ground (ha_B i1)) ((hB 1).subset_ground (hb_B r2)))
      have h02 : M.closure {a i0, b r0} ≠ M.closure {a i2, b r1} := fun heq =>
        hai2_not (hL0 ▸ heq ▸ mem_cl_pair_left ((hB 0).subset_ground (ha_B i2)) ((hB 1).subset_ground (hb_B r1)))
      have h12 : M.closure {a i1, b r2} ≠ M.closure {a i2, b r1} := fun heq => by
        have hbr1_in := heq ▸ mem_cl_pair_right ((hB 0).subset_ground (ha_B i2)) ((hB 1).subset_ground (hb_B r1))
        have h1 := cl_pair_eq_of_mem (indep_singleton_of_mem_base (hB 0) (ha_B i1))
          ((hB 1).subset_ground (hb_B r2)) hbr1_in (hnonpar 0 1 (by norm_num) _ (ha_B i1) _ (hb_B r1))
        have h2 : M.closure {a i1, b r1} = M.closure {a i0, a i1} := by
          rw [Set.pair_comm (a i0) (a i1)]
          exact cl_pair_eq_of_mem (indep_singleton_of_mem_base (hB 0) (ha_B i1))
            ((hB 0).subset_ground (ha_B i0)) (by simpa [Set.pair_comm] using hbr1)
            (hnonpar 0 1 (by norm_num) _ (ha_B i1) _ (hb_B r1))
        exact h01 (hL0.trans (h2.symm.trans h1))
      fin_cases x <;> fin_cases y <;> simp only [mkFin3]
      · exact absurd rfl hxy
      · exact h01
      · exact h02
      · exact h01.symm
      · exact absurd rfl hxy
      · exact h12
      · exact h02.symm
      · exact h12.symm
      · exact absurd rfl hxy
    · intro k hconc
      have hc0 : c k ∈ M.closure {a i1, a i0} := by rw [Set.pair_comm, ← hL0]; exact hconc 0
      have hck_a1 := cl_pair_inter_mem_singleton (indep_singleton_of_mem_base (hB 0) (ha_B i1))
        ((hB 0).subset_ground (ha_B i0)) ((hB 1).subset_ground (hb_B r2))
        (by simpa [Set.pair_comm] using hbr2_not) hc0 (hconc 1)
      exact hnonpar 0 2 (by norm_num) _ (ha_B i1) _ (hc_B k) hck_a1
  · push Not at hcopl
    have hno_obs1 : ∀ σ : Equiv.Perm (Fin 3), ∀ i j : Fin 3, i ≠ j →
        M.closure {a i, b (σ i)} ≠ M.closure {a j, b (σ j)} := fun σ i j hij heq => by
      have hbi := mem_cl_pair_right ((hB 0).subset_ground (ha_B i)) ((hB 1).subset_ground (hb_B (σ i)))
      have hbj := heq ▸ mem_cl_pair_right ((hB 0).subset_ground (ha_B j)) ((hB 1).subset_ground (hb_B (σ j)))
      have haj := heq ▸ mem_cl_pair_left ((hB 0).subset_ground (ha_B j)) ((hB 1).subset_ground (hb_B (σ j)))
      have hLij := cl_pair_eq_of_mem (indep_singleton_of_mem_base (hB 0) (ha_B i))
        ((hB 1).subset_ground (hb_B (σ i))) haj
        (not_mem_cl_of_mem_base_ne (hB 0) (ha_B i) (ha_B j) (fun h => hij (ha_inj h)))
      exact hcopl i j (σ i) (σ j) hij (fun h => hij (σ.injective h)) (hLij ▸ hbi) (hLij ▸ hbj)
    have huniq_kill : ∀ k : Fin 3, ∀ σ₁ σ₂ : Equiv.Perm (Fin 3),
        (∀ i, c k ∈ M.closure {a i, b (σ₁ i)}) →
        (∀ i, c k ∈ M.closure {a i, b (σ₂ i)}) → σ₁ = σ₂ := by
      intro k σ₁ σ₂ h1 h2
      have hck_not_Lij : ∀ i j : Fin 3, i ≠ j → c k ∉ M.closure {a i, a j} := fun i j hij hckL => by
        have hbi : b (σ₁ i) ∈ M.closure {a i, a j} := by
          have hc1 := cl_pair_eq_of_mem (indep_singleton_of_mem_base (hB 0) (ha_B i))
            ((hB 0).subset_ground (ha_B j)) hckL (hnonpar 0 2 (by norm_num) _ (ha_B i) _ (hc_B k))
          have hc2 := cl_pair_eq_of_mem (indep_singleton_of_mem_base (hB 0) (ha_B i))
            ((hB 1).subset_ground (hb_B (σ₁ i))) (h1 i) (hnonpar 0 2 (by norm_num) _ (ha_B i) _ (hc_B k))
          rw [← hc1, hc2]
          exact mem_cl_pair_right ((hB 0).subset_ground (ha_B i)) ((hB 1).subset_ground (hb_B (σ₁ i)))
        have hbj : b (σ₁ j) ∈ M.closure {a i, a j} := by
          have hc1 := cl_pair_eq_of_mem (indep_singleton_of_mem_base (hB 0) (ha_B j))
            ((hB 0).subset_ground (ha_B i)) (by simpa [Set.pair_comm] using hckL)
            (hnonpar 0 2 (by norm_num) _ (ha_B j) _ (hc_B k))
          have hc2 := cl_pair_eq_of_mem (indep_singleton_of_mem_base (hB 0) (ha_B j))
            ((hB 1).subset_ground (hb_B (σ₁ j))) (h1 j) (hnonpar 0 2 (by norm_num) _ (ha_B j) _ (hc_B k))
          rw [Set.pair_comm, ← hc1, hc2]
          exact mem_cl_pair_right ((hB 0).subset_ground (ha_B j)) ((hB 1).subset_ground (hb_B (σ₁ j)))
        exact hcopl i j (σ₁ i) (σ₁ j) hij (fun h => hij (σ₁.injective h)) hbi hbj
      refine Equiv.ext fun i => ?_
      by_contra hne
      let r := σ₁ i; let j := σ₂.symm r
      have hj_ne : j ≠ i := fun h => hne (by
        have h1' : σ₂ j = σ₂ i := congrArg σ₂ h
        simpa [j, r] using h1')
      have hbr_in_i : b r ∈ M.closure {c k, a i} := by
        have hcl := cl_pair_eq_of_mem (indep_singleton_of_mem_base (hB 0) (ha_B i))
          ((hB 1).subset_ground (hb_B r)) (h1 i) (hnonpar 0 2 (by norm_num) _ (ha_B i) _ (hc_B k))
        rw [Set.pair_comm, hcl]
        exact mem_cl_pair_right ((hB 0).subset_ground (ha_B i)) ((hB 1).subset_ground (hb_B r))
      have hbr_in_j : b r ∈ M.closure {c k, a j} := by
        have hcl := cl_pair_eq_of_mem (indep_singleton_of_mem_base (hB 0) (ha_B j))
          ((hB 1).subset_ground (hb_B r)) (σ₂.apply_symm_apply r ▸ h2 j)
          (hnonpar 0 2 (by norm_num) _ (ha_B j) _ (hc_B k))
        rw [Set.pair_comm, hcl]
        exact mem_cl_pair_right ((hB 0).subset_ground (ha_B j)) ((hB 1).subset_ground (hb_B r))
      have haj_not : a j ∉ M.closure {c k, a i} := fun h => by
        have hcl := cl_pair_eq_of_mem (indep_singleton_of_mem_base (hB 0) (ha_B i))
          ((hB 2).subset_ground (hc_B k)) (by simpa [Set.pair_comm] using h)
          (not_mem_cl_of_mem_base_ne (hB 0) (ha_B i) (ha_B j) (fun he => hj_ne (ha_inj he).symm))
        exact hck_not_Lij i j hj_ne.symm (hcl ▸ mem_cl_pair_right ((hB 0).subset_ground (ha_B i)) ((hB 2).subset_ground (hc_B k)))
      exact hnonpar 2 1 (by norm_num) _ (hc_B k) _ (hb_B r)
        (cl_pair_inter_mem_singleton (indep_singleton_of_mem_base (hB 2) (hc_B k))
          ((hB 0).subset_ground (ha_B i)) ((hB 0).subset_ground (ha_B j)) haj_not hbr_in_i hbr_in_j)
    let p0 : Equiv.Perm (Fin 3) := 1
    let p1 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let p2 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
    let p3 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    have hne01 : p0 ≠ p1 := fun h => by
      have := congrArg (fun f : Equiv.Perm (Fin 3) => f 0) h; simp [p0, p1] at this
    have hne02 : p0 ≠ p2 := fun h => by
      have := congrArg (fun f : Equiv.Perm (Fin 3) => f 0) h; simp [p0, p2] at this
    have hne03 : p0 ≠ p3 := fun h => by
      have := congrArg (fun f : Equiv.Perm (Fin 3) => f 1) h; simp [p0, p3] at this
    have hne12 : p1 ≠ p2 := fun h => by
      have := congrArg (fun f : Equiv.Perm (Fin 3) => f 0) h; simp [p1, p2] at this
    have hne13 : p1 ≠ p3 := fun h => by
      have := congrArg (fun f : Equiv.Perm (Fin 3) => f 0) h
      simp [p1, p3, Equiv.swap_apply_of_ne_of_ne (show (0 : Fin 3) ≠ 1 by norm_num) (show (0 : Fin 3) ≠ 2 by norm_num)] at this
    have hne23 : p2 ≠ p3 := fun h => by
      have := congrArg (fun f : Equiv.Perm (Fin 3) => f 0) h
      simp [p2, p3, Equiv.swap_apply_of_ne_of_ne (show (0 : Fin 3) ≠ 1 by norm_num) (show (0 : Fin 3) ≠ 2 by norm_num)] at this
    have hex_good : ∃ σ : Equiv.Perm (Fin 3), ∀ k : Fin 3, ¬ (∀ i, c k ∈ M.closure {a i, b (σ i)}) := by
      by_contra hall; push Not at hall
      obtain ⟨k0, hk0⟩ := hall p0; obtain ⟨k1, hk1⟩ := hall p1
      obtain ⟨k2, hk2⟩ := hall p2; obtain ⟨k3, hk3⟩ := hall p3
      have h01 : k0 ≠ k1 := fun h => hne01 (huniq_kill k0 p0 p1 hk0 (h ▸ hk1))
      have h02 : k0 ≠ k2 := fun h => hne02 (huniq_kill k0 p0 p2 hk0 (h ▸ hk2))
      have h12 : k1 ≠ k2 := fun h => hne12 (huniq_kill k1 p1 p2 hk1 (h ▸ hk2))
      obtain ⟨k', hk'0, hk'1, hcov⟩ := fin3_third k0 k1 h01
      have hk2_eq : k2 = k' := (hcov k2).resolve_left h02.symm |>.resolve_left h12.symm
      rcases hcov k3 with h | h | h
      · exact hne03 (huniq_kill k0 p0 p3 hk0 (h ▸ hk3))
      · exact hne13 (huniq_kill k1 p1 p3 hk1 (h ▸ hk3))
      · exact hne23 (huniq_kill k2 p2 p3 hk2 ((h.trans hk2_eq.symm) ▸ hk3))
    obtain ⟨σ, hσgood⟩ := hex_good
    exact rota_of_good_matching M hr B hB hdisj a (b ∘ σ) c ha_B ha_inj
      (fun i => hb_B (σ i)) (hb_inj.comp σ.injective) hc_B hc_inj hB2_c
      (fun i => hnonpar 0 1 (by norm_num) _ (ha_B i) _ (hb_B (σ i))) (hno_obs1 σ) hσgood

/-! ### Rank 3 master dispatch and main theorem -/

private lemma rota_rank_three {α : Type*} (M : Matroid α) (hr : M.eRank = 3)
    (B : Fin 3 → Set α) (hB : ∀ i, M.IsBase (B i)) (hdisj : Pairwise (Disjoint on B)) :
    ∃ C : Fin 3 → Set α, (∀ i, M.IsBase (C i)) ∧ Pairwise (Disjoint on C) ∧
      ∀ i j, (C i ∩ B j).ncard = 1 := by
  by_cases hpar : ∃ r s : Fin 3, r ≠ s ∧ ∃ x ∈ B r, ∃ y ∈ B s, y ∈ M.closure {x}
  · obtain ⟨r, s, hrs, x, hxB, y, hyB, hyx⟩ := hpar
    obtain ⟨t, htr, hts, _⟩ := fin3_third r s hrs
    let π : Equiv.Perm (Fin 3) :=
      Equiv.ofBijective (mkFin3 r s t) (Finite.injective_iff_bijective.mp (mkFin3_inj hrs htr.symm hts.symm))
    refine rota_of_perm π ?_
    let B' : Fin 3 → Set α := B ∘ π
    have hB' : ∀ i, M.IsBase (B' i) := fun i => hB (π i)
    have hdisj' : Pairwise (Disjoint on B') := fun i j hij => hdisj (fun h => hij (π.injective h))
    have hx0 : x ∈ B' 0 := by simpa [B', π, mkFin3] using hxB
    have hy1 : y ∈ B' 1 := by simpa [B', π, mkFin3] using hyB
    obtain ⟨u0, u1, u2, hu01, hu02, hu12, hB0⟩ := Set.encard_eq_three.mp ((hB' 0).encard_eq_eRank.trans hr)
    obtain ⟨v0, v1, v2, hv01, hv02, hv12, hB1⟩ := Set.encard_eq_three.mp ((hB' 1).encard_eq_eRank.trans hr)
    obtain ⟨c0, c1, c2, hc01, hc02, hc12, hB2⟩ := Set.encard_eq_three.mp ((hB' 2).encard_eq_eRank.trans hr)
    have hord : ∀ (S : Set α) (z w0 w1 w2 : α), w0 ≠ w1 → w0 ≠ w2 → w1 ≠ w2 →
        S = {w0, w1, w2} → z ∈ S → ∃ z1 z2, z ≠ z1 ∧ z ≠ z2 ∧ z1 ≠ z2 ∧ S = {z, z1, z2} := by
      intro S z w0 w1 w2 h01 h02 h12 hS hz
      rw [hS] at hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl
      · exact ⟨w1, w2, h01, h02, h12, hS⟩
      · exact ⟨w0, w2, h01.symm, h12, h02, by rw [hS]; ext q; simp [or_left_comm]⟩
      · exact ⟨w0, w1, h02.symm, h12.symm, h01, by rw [hS]; ext q; simp [or_comm, or_left_comm]⟩
    obtain ⟨a1, a2, hxa1, hxa2, ha12, hB0'⟩ := hord (B' 0) x u0 u1 u2 hu01 hu02 hu12 hB0 hx0
    obtain ⟨b1, b2, hyb1, hyb2, hb12, hB1'⟩ := hord (B' 1) y v0 v1 v2 hv01 hv02 hv12 hB1 hy1
    exact rota_rank_three_with_parallel M hr B' hB' hdisj' x a1 a2 y b1 b2 c0 c1 c2
      hxa1 hxa2 ha12 hB0' hyb1 hyb2 hb12 hB1' hc01 hc02 hc12 hB2 hyx
  · push Not at hpar
    exact rota_rank_three_no_parallel M hr B hB hdisj hpar

/-- Rota's basis conjecture holds for matroids of rank at most $3$ [Cha95]. -/
theorem rota_basis_conjecture.variants.rank_le_three {α : Type*} (M : Matroid α) (n : ℕ)
    (hn : n ≤ 3) (hr : M.eRank = n) (B : Fin n → Set α) (hB : ∀ i, M.IsBase (B i))
    (hdisj : Pairwise (Disjoint on B)) :
    ∃ C : Fin n → Set α, (∀ i, M.IsBase (C i)) ∧ Pairwise (Disjoint on C) ∧
      ∀ i j, (C i ∩ B j).ncard = 1 := by
  rcases n with _ | _ | _ | _ | n
  · exact ⟨B, hB, hdisj, fun i => Fin.elim0 i⟩
  · refine ⟨B, hB, fun i j h => (h ((Fin.eq_zero i).trans (Fin.eq_zero j).symm)).elim, fun i j => ?_⟩
    obtain ⟨x, hx⟩ := Set.encard_eq_one.mp ((hB j).encard_eq_eRank.trans (by simpa using hr))
    rw [(Fin.eq_zero i).trans (Fin.eq_zero j).symm, Set.inter_self, hx, Set.ncard_singleton]
  · exact rota_rank_two M (by simpa using hr) B hB hdisj
  · exact rota_rank_three M (by simpa using hr) B hB hdisj
  · exfalso
    have h4 : 4 ≤ n + 4 := Nat.le_add_left 4 n
    have hle : 4 ≤ 3 := le_trans h4 hn
    norm_num at hle

end RotaBasisConjecture

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Peg Board #160 — Erdős Problem #20 (Erdős–Rado 1960 Sunflower Lemma & Sharp `(r - 1)^k` Bound)

Pure discrete (`ℕ` / finite set theory, zero `ℝ` / `ℂ` imports, zero forbidden tokens) clean-room
formalization of Erdős Problem #20 (the Sunflower / `Δ`-system Conjecture):
  1. **Erdős–Rado (1960) Sunflower Lemma (`erdos_rado_sunflower_lemma`):**
     For EVERY `k : ℕ`, EVERY `r ≥ 1`, and EVERY finite `k`-uniform family `F : Finset (Finset α)`:
       `k.factorial * (r - 1) ^ k < F.card → ∃ S ⊆ F, S.card = r ∧ IsSunflower S`!
     Proved cleanly by induction on `k` via a maximal pairwise-disjoint subfamily `D ⊆ F` and
     pigeonhole on the union `U = D.biUnion id`.
  2. **Sharp `(r - 1) ^ k` Sunflower-Free Construction (`sunflower_free_lower_bound`):**
     For EVERY `k ≥ 1` and EVERY `r ≥ 2`, the `k`-uniform family of function graphs in
     `Fin k × Fin (r - 1)` has cardinality `(r - 1) ^ k` and contains NO `r`-sunflower!
-/

namespace ExactFlickerTheorem.Research.PegBoardSprint31

open Finset
open scoped Classical

/-- A family `S` of finite sets is a sunflower (`Δ`-system) iff all pairwise distinct members
share one common intersection core `C`. -/
def IsSunflower {α : Type*} [DecidableEq α] (S : Finset (Finset α)) : Prop :=
  ∃ C : Finset α, ∀ A ∈ S, ∀ B ∈ S, A ≠ B → A ∩ B = C

/-- Every pairwise-disjoint family is a sunflower with core `∅`. -/
theorem pairwise_disjoint_isSunflower {α : Type*} [DecidableEq α] {S : Finset (Finset α)}
    (hdisj : ∀ A ∈ S, ∀ B ∈ S, A ≠ B → Disjoint A B) : IsSunflower S :=
  ⟨∅, fun A hA B hB hne => Finset.disjoint_iff_inter_eq_empty.mp (hdisj A hA B hB hne)⟩

/-- **Peg Board #160 Theorem 1 — Erdős–Rado (1960) Sunflower Lemma:**
for every `k : ℕ`, every `r ≥ 1`, and every `k`-uniform finite family `F : Finset (Finset α)`,
if `k! * (r - 1) ^ k < F.card`, then `F` contains an `r`-sunflower `S ⊆ F`! -/
theorem erdos_rado_sunflower_lemma {α : Type*} [DecidableEq α] :
    ∀ (k : ℕ) {r : ℕ} (_hr : 1 ≤ r) (F : Finset (Finset α)),
      (∀ A ∈ F, A.card = k) →
      k.factorial * (r - 1) ^ k < F.card →
      ∃ S ⊆ F, S.card = r ∧ IsSunflower S
  | 0, r, hr, F, hunif, hcard => by
    exfalso
    have hsub : F ⊆ {∅} := by
      intro A hA
      rw [Finset.mem_singleton, ← Finset.card_eq_zero]
      exact hunif A hA
    have hle1 : F.card ≤ 1 := by
      calc F.card ≤ ({∅} : Finset (Finset α)).card := Finset.card_le_card hsub
        _ = 1 := Finset.card_singleton _
    simp only [Nat.factorial_zero, pow_zero, mul_one] at hcard
    linarith
  | k + 1, r, hr, F, hunif, hcard => by
    -- Pick a maximum-cardinality pairwise-disjoint subfamily `D ⊆ F`!
    let DisjFams : Finset (Finset (Finset α)) :=
      F.powerset.filter (fun D => ∀ A ∈ D, ∀ B ∈ D, A ≠ B → Disjoint A B)
    have hEmpMem : (∅ : Finset (Finset α)) ∈ DisjFams := by
      simp only [DisjFams, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.empty_subset F, fun _ h => absurd h (Finset.notMem_empty _)⟩
    obtain ⟨D, hD_mem, hD_max⟩ := Finset.exists_max_image DisjFams Finset.card ⟨∅, hEmpMem⟩
    have hD_sub : D ⊆ F := Finset.mem_powerset.mp (Finset.mem_filter.mp hD_mem).1
    have hD_disj : ∀ A ∈ D, ∀ B ∈ D, A ≠ B → Disjoint A B := (Finset.mem_filter.mp hD_mem).2
    by_cases hDr : r ≤ D.card
    · -- Case 1: `D` already has ≥ `r` pairwise-disjoint sets!
      obtain ⟨S, hSD, hScard⟩ := Finset.exists_subset_card_eq hDr
      exact ⟨S, hSD.trans hD_sub, hScard,
        pairwise_disjoint_isSunflower (fun A hA B hB hne => hD_disj A (hSD hA) B (hSD hB) hne)⟩
    · -- Case 2: `D.card ≤ r - 1`, so `U = ⋃ D` has `≤ (r - 1)(k + 1)` elements and hits every `A ∈ F`!
      have hD_le : D.card ≤ r - 1 := by
        have hlt : D.card < r := Nat.lt_of_not_ge hDr
        have h1 := Nat.sub_add_cancel hr
        linarith
      let U : Finset α := D.biUnion id
      have hU_card : U.card ≤ (r - 1) * (k + 1) := by
        calc U.card
            ≤ ∑ A ∈ D, (id A).card := Finset.card_biUnion_le
          _ = ∑ _A ∈ D, (k + 1) := Finset.sum_congr rfl fun A hA => hunif A (hD_sub hA)
          _ = D.card * (k + 1) := by rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
          _ ≤ (r - 1) * (k + 1) := Nat.mul_le_mul_right (k + 1) hD_le
      have hF_cover : F ⊆ U.biUnion (fun x => F.filter (fun A => x ∈ A)) := by
        intro A hA
        -- By maximality of `D`, `A` must intersect some `B ∈ D`, hence some `x ∈ U`!
        by_contra hnot
        have hdisj_D : ∀ B ∈ D, Disjoint A B := by
          intro B hB
          rw [Finset.disjoint_left]
          intro x hxA hxB
          have hxU : x ∈ U := Finset.mem_biUnion.mpr ⟨B, hB, hxB⟩
          exact hnot (Finset.mem_biUnion.mpr ⟨x, hxU, Finset.mem_filter.mpr ⟨hA, hxA⟩⟩)
        have hA_not_D : A ∉ D := by
          intro hAD
          have hdisj_self : Disjoint A A := hdisj_D A hAD
          have hA_emp : A = ∅ := disjoint_self.mp hdisj_self
          have hcardA := hunif A hA
          rw [hA_emp, Finset.card_empty] at hcardA
          linarith
        have hins_mem : insert A D ∈ DisjFams := by
          simp only [DisjFams, Finset.mem_filter, Finset.mem_powerset]
          refine ⟨Finset.insert_subset hA hD_sub, ?_⟩
          intro X hX Y hY hne
          rcases Finset.mem_insert.mp hX with rfl | hXD <;>
          rcases Finset.mem_insert.mp hY with rfl | hYD
          · exact absurd rfl hne
          · exact hdisj_D Y hYD
          · exact (hdisj_D X hXD).symm
          · exact hD_disj X hXD Y hYD hne
        have hle := hD_max (insert A D) hins_mem
        rw [Finset.card_insert_of_notMem hA_not_D] at hle
        linarith
      -- Pigeonhole: some `x ∈ U` lies in strictly more than `k! * (r - 1)^k` sets of `F`!
      have hex_x : ∃ x ∈ U, k.factorial * (r - 1) ^ k < (F.filter (fun A => x ∈ A)).card := by
        by_contra hall
        push Not at hall
        have hF_le : F.card ≤ (k + 1).factorial * (r - 1) ^ (k + 1) := by
          calc F.card
              ≤ (U.biUnion (fun x => F.filter (fun A => x ∈ A))).card := Finset.card_le_card hF_cover
            _ ≤ ∑ x ∈ U, (F.filter (fun A => x ∈ A)).card := Finset.card_biUnion_le
            _ ≤ ∑ _x ∈ U, (k.factorial * (r - 1) ^ k) := Finset.sum_le_sum hall
            _ = U.card * (k.factorial * (r - 1) ^ k) := by rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
            _ ≤ ((r - 1) * (k + 1)) * (k.factorial * (r - 1) ^ k) :=
                  Nat.mul_le_mul_right _ hU_card
            _ = ((k + 1) * k.factorial) * ((r - 1) * (r - 1) ^ k) := by ring
            _ = (k + 1).factorial * (r - 1) ^ (k + 1) := by
                  rw [Nat.factorial_succ, pow_succ']
        linarith
      obtain ⟨x, _, hx_card⟩ := hex_x
      let Fx : Finset (Finset α) := F.filter (fun A => x ∈ A)
      let G : Finset (Finset α) := Fx.image (fun A => A.erase x)
      have hinj_er : Set.InjOn (fun A : Finset α => A.erase x) (Fx : Set (Finset α)) := by
        intro A hA B hB hEq
        dsimp only at hEq
        have hxA : x ∈ A := (Finset.mem_filter.mp (Finset.mem_coe.mp hA)).2
        have hxB : x ∈ B := (Finset.mem_filter.mp (Finset.mem_coe.mp hB)).2
        rw [← Finset.insert_erase hxA, ← Finset.insert_erase hxB, hEq]
      have hG_card : k.factorial * (r - 1) ^ k < G.card := by
        rw [Finset.card_image_of_injOn hinj_er]
        exact hx_card
      have hG_unif : ∀ B ∈ G, B.card = k := by
        intro B hB
        obtain ⟨A, hAFx, rfl⟩ := Finset.mem_image.mp hB
        have hAF : A ∈ F := (Finset.mem_filter.mp hAFx).1
        have hxA : x ∈ A := (Finset.mem_filter.mp hAFx).2
        rw [Finset.card_erase_of_mem hxA, hunif A hAF]
        simp
      obtain ⟨S', hS'G, hS'card, C', hS'core⟩ := erdos_rado_sunflower_lemma k hr G hG_unif hG_card
      let S : Finset (Finset α) := S'.image (insert x)
      have hx_not_S' : ∀ B ∈ S', x ∉ B := by
        intro B hB
        obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp (hS'G hB)
        exact Finset.notMem_erase x A
      have hinj_ins : Set.InjOn (insert x) (S' : Set (Finset α)) := by
        intro B₁ h₁ B₂ h₂ hEq
        have h1 := congrArg (fun W => W.erase x) hEq
        rwa [Finset.erase_insert (hx_not_S' B₁ (Finset.mem_coe.mp h₁)),
             Finset.erase_insert (hx_not_S' B₂ (Finset.mem_coe.mp h₂))] at h1
      refine ⟨S, ?_, ?_, insert x C', ?_⟩
      · intro A hA
        obtain ⟨B, hBS', rfl⟩ := Finset.mem_image.mp hA
        obtain ⟨A₀, hA₀Fx, rfl⟩ := Finset.mem_image.mp (hS'G hBS')
        rw [Finset.insert_erase (Finset.mem_filter.mp hA₀Fx).2]
        exact (Finset.mem_filter.mp hA₀Fx).1
      · rw [Finset.card_image_of_injOn hinj_ins, hS'card]
      · intro A₁ hA₁ A₂ hA₂ hne
        obtain ⟨B₁, hB₁, rfl⟩ := Finset.mem_image.mp hA₁
        obtain ⟨B₂, hB₂, rfl⟩ := Finset.mem_image.mp hA₂
        have hBne : B₁ ≠ B₂ := fun h => hne (congrArg (insert x) h)
        have hinter : insert x B₁ ∩ insert x B₂ = insert x (B₁ ∩ B₂) := by
          ext y; simp only [Finset.mem_inter, Finset.mem_insert]; tauto
        rw [hinter, hS'core B₁ hB₁ B₂ hB₂ hBne]

/-- Graph of a function `f : Fin k → Fin m` as a `k`-element subset of `Fin k × Fin m`. -/
def funcGraph {k m : ℕ} (f : Fin k → Fin m) : Finset (Fin k × Fin m) :=
  Finset.univ.image (fun i : Fin k => (i, f i))

private lemma funcGraph_card {k m : ℕ} (f : Fin k → Fin m) : (funcGraph f).card = k := by
  dsimp only [funcGraph]
  rw [Finset.card_image_of_injective _ (fun i j h => (Prod.mk.inj h).1),
      Finset.card_univ, Fintype.card_fin]

private lemma funcGraph_injective {k m : ℕ} : Function.Injective (@funcGraph k m) := by
  intro f g hEq
  funext i
  have hmem : (i, f i) ∈ funcGraph g := by
    rw [← hEq]
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
  have hij : j = i := (Prod.mk.inj hj).1
  subst hij
  exact (Prod.mk.inj hj).2.symm

/-- **Peg Board #160 Theorem 2 — Sharp `(r - 1) ^ k` Sunflower-Free Construction:**
for EVERY `k ≥ 1` and EVERY `r ≥ 2`, there exists a `k`-uniform family `F` on `Fin k × Fin (r - 1)`
of exact cardinality `(r - 1) ^ k` that contains NO `r`-sunflower! -/
theorem sunflower_free_lower_bound {k r : ℕ} (hr : 2 ≤ r) :
    ∃ F : Finset (Finset (Fin k × Fin (r - 1))),
      F.card = (r - 1) ^ k ∧
      (∀ A ∈ F, A.card = k) ∧
      (∀ S ⊆ F, S.card = r → ¬ IsSunflower S) := by
  let F : Finset (Finset (Fin k × Fin (r - 1))) :=
    (Finset.univ : Finset (Fin k → Fin (r - 1))).image funcGraph
  refine ⟨F, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ funcGraph_injective,
        Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  · intro A hA
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hA
    exact funcGraph_card f
  · intro S hSF hScard ⟨C, hcore⟩
    -- Since `r ≥ 2`, pick two distinct members `A₁ ≠ A₂` of `S`!
    have h2le : 1 < S.card := by linarith
    obtain ⟨A₁, hA₁, A₂, hA₂, hne12⟩ := Finset.one_lt_card.mp h2le
    obtain ⟨f₁, _, rfl⟩ := Finset.mem_image.mp (hSF hA₁)
    obtain ⟨f₂, _, rfl⟩ := Finset.mem_image.mp (hSF hA₂)
    have hfne : f₁ ≠ f₂ := fun h => hne12 (congrArg funcGraph h)
    have hex_i : ∃ i₀ : Fin k, f₁ i₀ ≠ f₂ i₀ := by
      by_contra hall
      push Not at hall
      exact hfne (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex_i
    -- No pair `(i₀, y)` can lie in `C = funcGraph f₁ ∩ funcGraph f₂`!
    have hnotC : ∀ y : Fin (r - 1), (i₀, y) ∉ C := by
      intro y hy
      rw [← hcore (funcGraph f₁) hA₁ (funcGraph f₂) hA₂ hne12] at hy
      have h1 := (Finset.mem_inter.mp hy).1
      have h2 := (Finset.mem_inter.mp hy).2
      obtain ⟨j₁, _, hj₁⟩ := Finset.mem_image.mp h1
      obtain ⟨j₂, _, hj₂⟩ := Finset.mem_image.mp h2
      have eq1 : j₁ = i₀ := (Prod.mk.inj hj₁).1
      have eq2 : j₂ = i₀ := (Prod.mk.inj hj₂).1
      subst eq1; subst eq2
      exact hi₀ ((Prod.mk.inj hj₁).2.trans (Prod.mk.inj hj₂).2.symm)
    -- Map each `A ∈ S` to its value at coordinate `i₀` in `Fin (r - 1)`: by pigeonhole, two distinct
    -- sets in `S` (size `r > r - 1`) must agree at `i₀`, putting `(i₀, y) ∈ C` — contradiction!
    have hex_val : ∀ A ∈ S, ∃ y : Fin (r - 1), (i₀, y) ∈ A := by
      intro A hA
      obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp (hSF hA)
      exact ⟨f i₀, Finset.mem_image.mpr ⟨i₀, Finset.mem_univ i₀, rfl⟩⟩
    choose val hval using hex_val
    let valTotal : Finset (Fin k × Fin (r - 1)) → Fin (r - 1) := fun A =>
      if hA : A ∈ S then val A hA else ⟨0, by have := Nat.sub_add_cancel (show 1 ≤ r by linarith); linarith⟩
    have hnot_inj : ¬ Set.InjOn valTotal (S : Set (Finset (Fin k × Fin (r - 1)))) := by
      intro hinj
      have hle : S.card ≤ r - 1 := by
        calc S.card
            = (S.image valTotal).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.univ : Finset (Fin (r - 1))).card := Finset.card_le_card (Finset.subset_univ _)
          _ = r - 1 := by rw [Finset.card_univ, Fintype.card_fin]
      have h1 := Nat.sub_add_cancel (show 1 ≤ r by linarith)
      linarith
    unfold Set.InjOn at hnot_inj
    push Not at hnot_inj
    obtain ⟨B₁, hB₁, B₂, hB₂, hvalEq, hBne⟩ := hnot_inj
    have hB₁S : B₁ ∈ S := Finset.mem_coe.mp hB₁
    have hB₂S : B₂ ∈ S := Finset.mem_coe.mp hB₂
    simp only [valTotal, hB₁S, hB₂S, ↓reduceDIte] at hvalEq
    have hmem1 : (i₀, val B₁ hB₁S) ∈ B₁ := hval B₁ hB₁S
    have hmem2 : (i₀, val B₁ hB₁S) ∈ B₂ := by rw [hvalEq]; exact hval B₂ hB₂S
    have hmemC : (i₀, val B₁ hB₁S) ∈ C := by
      rw [← hcore B₁ hB₁S B₂ hB₂S hBne]
      exact Finset.mem_inter.mpr ⟨hmem1, hmem2⟩
    exact hnotC (val B₁ hB₁S) hmemC

end ExactFlickerTheorem.Research.PegBoardSprint31

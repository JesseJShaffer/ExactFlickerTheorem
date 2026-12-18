import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Peg Board #182 — Ramsey's Hypergraph Theorem (1930) & Erdős–Szekeres Binomial Graph Bound (1935)

100% pure discrete (`ℕ` / `Finset`, zero `ℝ` / `ℂ`, zero forbidden tokens) formalization of:

1. **Monochromatic Subset Predicate (`IsMonoHyper k col c S`):**
   Every `k`-element subset `e ⊆ S` (`e ∈ S.powersetCard k`) has color `col e = c`.
2. **HEADLINE 1 — Erdős–Szekeres Binomial Graph Ramsey Bound (1935) (`erdos_szekeres_graph_ramsey`):**
   For every `s ≥ 1, t ≥ 1` and every `2`-coloring of `2`-element subsets of a finite set `V`
   with `Nat.choose (s + t - 2) (s - 1) ≤ V.card`, there exists a `0`-monochromatic `s`-subset OR
   a `1`-monochromatic `t`-subset!
3. **HEADLINE 2 — Full 2-Color `k`-Uniform Hypergraph Ramsey's Theorem (1930) (`ramsey_hypergraph_two_color`):**
   For EVERY uniformity `k : ℕ` and target sizes `s, t : ℕ`, there exists `N : ℕ` such that every
   `Bool`-coloring of `k`-element subsets of any `V` with `N ≤ V.card` admits a `true`-monochromatic
   `s`-subset or a `false`-monochromatic `t`-subset (proved cleanly by double induction on `k` and `s + t`
   via the greedy canonical vertex-extraction sequence of length `R_{k-1}(s - 1, t - 1) + 1`!).
4. **HEADLINE 3 — Full Multicolor `r`-Color `k`-Uniform Hypergraph Ramsey's Theorem (1930) (`ramsey_hypergraph_multicolor`):**
   For EVERY uniformity `k : ℕ`, color count `r ≥ 1`, and target vector `s : Fin r → ℕ`, there exists
   `N : ℕ` such that every `Fin r`-coloring of `k`-element subsets of any `V` with `N ≤ V.card` admits
   a color `c : Fin r` and a `c`-monochromatic subset of size `s c`!
5. **HEADLINE 4 — Sharpness Witness `R(s, 2) = s` (`ramsey_graph_s_two_sharp`):**
   The all-`true` coloring on `Finset.range (s - 1)` avoids both `true`-monochromatic `s`-sets and
   `false`-monochromatic `2`-sets!
-/

namespace ExactFlickerTheorem.Goldbach.Research.AdditionalProofs.PegBoard182_RamseyHypergraphAndErdosSzekeresBound

open scoped BigOperators

section

/-- A subset `S ⊆ V` is `c`-monochromatic for `k`-subset coloring `col` if every `k`-element
    subset `e ∈ S.powersetCard k` satisfies `col e = c`. -/
def IsMonoHyper {α β : Type*} [DecidableEq α] (k : ℕ) (col : Finset α → β) (c : β) (S : Finset α) : Prop :=
  ∀ e ∈ S.powersetCard k, col e = c

private theorem isMonoHyper_empty {α β : Type*} [DecidableEq α] (k : ℕ) (col : Finset α → β) (c : β)
    (hk : 1 ≤ k) : IsMonoHyper k col c ∅ := by
  intro e he
  have hcard := (Finset.mem_powersetCard.mp he).2
  have hsub := (Finset.mem_powersetCard.mp he).1
  have he0 : e = ∅ := Finset.subset_empty.mp hsub
  rw [he0, Finset.card_empty] at hcard
  linarith

private theorem isMonoHyper_singleton {α β : Type*} [DecidableEq α] (k : ℕ) (col : Finset α → β)
    (c : β) (x : α) (hk : 2 ≤ k) : IsMonoHyper k col c {x} := by
  intro e he
  have hcard := (Finset.mem_powersetCard.mp he).2
  have hle : e.card ≤ ({x} : Finset α).card := Finset.card_le_card (Finset.mem_powersetCard.mp he).1
  rw [Finset.card_singleton] at hle
  linarith

private theorem isMonoHyper_insert_of_induced {α β : Type*} [DecidableEq α] {k : ℕ}
    {col : Finset α → β} {c : β} {v : α} {S : Finset α}
    (hv : v ∉ S)
    (hS : IsMonoHyper (k + 1) col c S)
    (hlink : IsMonoHyper k (fun f => col (insert v f)) c S) :
    IsMonoHyper (k + 1) col c (insert v S) := by
  intro e he
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp he
  by_cases hve : v ∈ e
  · set f := e.erase v
    have hf_sub : f ⊆ S := by
      intro x hx
      obtain ⟨hxne, hxe⟩ := Finset.mem_erase.mp hx
      rcases Finset.mem_insert.mp (hsub hxe) with rfl | hxS
      · exact False.elim (hxne rfl)
      · exact hxS
    have hf_card : f.card = k := by
      have := Finset.card_erase_add_one hve; linarith
    have he_eq : insert v f = e := Finset.insert_erase hve
    have hres := hlink f (Finset.mem_powersetCard.mpr ⟨hf_sub, hf_card⟩)
    dsimp only at hres
    rwa [he_eq] at hres
  · have he_sub : e ⊆ S := fun x hx => by
      rcases Finset.mem_insert.mp (hsub hx) with rfl | hxS
      · exact False.elim (hve hx)
      · exact hxS
    exact hS e (Finset.mem_powersetCard.mpr ⟨he_sub, hcard⟩)

/-! ## Section 1: HEADLINE 1 — Erdős–Szekeres Binomial Graph Ramsey Bound (1935) -/

/-- **HEADLINE 1 — Erdős–Szekeres Binomial Graph Ramsey Bound (1935):**
    For every `s ≥ 1`, `t ≥ 1`, and any `Bool`-coloring of `2`-element subsets of a finite set `V`
    with `Nat.choose (s + t - 2) (s - 1) ≤ V.card`, there exists either a `true`-monochromatic
    subset of size `s` or a `false`-monochromatic subset of size `t`. -/
theorem erdos_szekeres_graph_ramsey {α : Type*} [DecidableEq α] :
    ∀ (m : ℕ) (s t : ℕ), 1 ≤ s → 1 ≤ t → s + t = m →
      ∀ (V : Finset α) (col : Finset α → Bool),
        Nat.choose (s + t - 2) (s - 1) ≤ V.card →
        (∃ S ⊆ V, S.card = s ∧ IsMonoHyper 2 col true S) ∨
        (∃ T ⊆ V, T.card = t ∧ IsMonoHyper 2 col false T) := by
  intro m
  induction m with
  | zero => intro s t hs _ hm; linarith
  | succ m ih =>
    intro s t hs ht hsum V col hcard
    rcases Nat.eq_or_lt_of_le hs with rfl | hs2
    · -- `s = 1`: `C(t - 1, 0) = 1 ≤ V.card`, pick any single vertex
      have hne : V.Nonempty := Finset.card_pos.mp (by simpa using hcard)
      obtain ⟨v, hv⟩ := hne
      exact Or.inl ⟨{v}, Finset.singleton_subset_iff.mpr hv, Finset.card_singleton v,
        isMonoHyper_singleton 2 col true v le_rfl⟩
    · rcases Nat.eq_or_lt_of_le ht with rfl | ht2
      · -- `t = 1`: `C(s - 1, s - 1) = 1 ≤ V.card`, pick any single vertex
        have hpos : 1 ≤ V.card := by
          have h1 : Nat.choose (s + 1 - 2) (s - 1) = 1 := by
            obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, (Nat.sub_add_cancel hs).symm⟩
            have heq : s' + 1 + 1 - 2 = s' := by
              rw [show s' + 1 + 1 = s' + 2 by ring, Nat.add_sub_cancel]
            rw [heq, Nat.add_sub_cancel, Nat.choose_self]
          linarith
        obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
        exact Or.inr ⟨{v}, Finset.singleton_subset_iff.mpr hv, Finset.card_singleton v,
          isMonoHyper_singleton 2 col false v le_rfl⟩
      · -- `s ≥ 2, t ≥ 2`: pick a pivot `v ∈ V` and split `V.erase v` by `col {v, u}`
        have hpos : 0 < V.card := by
          have hc_pos : 0 < Nat.choose (s + t - 2) (s - 1) := by
            obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, (Nat.sub_add_cancel hs).symm⟩
            obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, (Nat.sub_add_cancel ht).symm⟩
            have heq : s' + 1 + (t' + 1) - 2 = s' + t' := by
              rw [show s' + 1 + (t' + 1) = (s' + t') + 2 by ring, Nat.add_sub_cancel]
            rw [heq, Nat.add_sub_cancel]
            exact Nat.choose_pos (Nat.le_add_right s' t')
          exact lt_of_lt_of_le hc_pos hcard
        obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
        set W := V.erase v
        set A := W.filter fun u => col {v, u} = true
        set B := W.filter fun u => col {v, u} = false
        have hW_card : A.card + B.card = W.card := by
          have hdisj : Disjoint A B := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by rw [h1] at h2; cases h2
          have hunion : A ∪ B = W := by
            ext u; simp only [A, B, Finset.mem_union, Finset.mem_filter]
            constructor
            · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
            · intro hu; cases h : col {v, u}
              · exact Or.inr ⟨hu, rfl⟩
              · exact Or.inl ⟨hu, rfl⟩
          rw [← Finset.card_union_of_disjoint hdisj, hunion]
        -- Pascal's identity: `C(s + t - 2, s - 1) = C(s + t - 3, s - 2) + C(s + t - 3, s - 1)`
        have hpascal : Nat.choose (s + t - 2) (s - 1) =
            Nat.choose ((s - 1) + t - 2) ((s - 1) - 1) + Nat.choose (s + (t - 1) - 2) (s - 1) := by
          obtain ⟨s', rfl⟩ : ∃ s', s = s' + 2 := ⟨s - 2, (Nat.sub_add_cancel hs2).symm⟩
          obtain ⟨t', rfl⟩ : ∃ t', t = t' + 2 := ⟨t - 2, (Nat.sub_add_cancel ht2).symm⟩
          have e1 : s' + 2 + (t' + 2) - 2 = (s' + t' + 1) + 1 := by
            rw [show s' + 2 + (t' + 2) = (s' + t' + 1 + 1) + 2 by ring, Nat.add_sub_cancel]
          have e2 : s' + 2 - 1 = s' + 1 := by rw [show s' + 2 = (s' + 1) + 1 by ring, Nat.add_sub_cancel]
          have e3 : s' + 2 - 1 + (t' + 2) - 2 = s' + t' + 1 := by
            rw [e2, show s' + 1 + (t' + 2) = (s' + t' + 1) + 2 by ring, Nat.add_sub_cancel]
          have e4 : s' + 2 - 1 - 1 = s' := by rw [e2, Nat.add_sub_cancel]
          have e5 : s' + 2 + (t' + 2 - 1) - 2 = s' + t' + 1 := by
            have ht1 : t' + 2 - 1 = t' + 1 := by rw [show t' + 2 = (t' + 1) + 1 by ring, Nat.add_sub_cancel]
            rw [ht1, show s' + 2 + (t' + 1) = (s' + t' + 1) + 2 by ring, Nat.add_sub_cancel]
          rw [e1, e3, e4, e5, e2, Nat.choose_succ_succ]
        have hW_ge : Nat.choose ((s - 1) + t - 2) ((s - 1) - 1) + Nat.choose (s + (t - 1) - 2) (s - 1) ≤ W.card + 1 := by
          have := Finset.card_erase_add_one hv
          linarith
        -- Pigeonhole: either `A.card ≥ C((s-1)+t-2, s-2)` or `B.card ≥ C(s+(t-1)-2, s-1)`!
        by_cases hA : Nat.choose ((s - 1) + t - 2) ((s - 1) - 1) ≤ A.card
        · have hs'1 : 1 ≤ s - 1 := Nat.le_sub_of_add_le hs2
          have hsum' : (s - 1) + t = m := by
            have := Nat.sub_add_cancel hs; linarith
          rcases ih (s - 1) t hs'1 ht hsum' A col hA with ⟨S, hSA, hScard, hSmono⟩ | ⟨T, hTA, hTcard, hTmono⟩
          · have hvS : v ∉ S := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp (hSA h)).1).1 rfl
            refine Or.inl ⟨insert v S, ?_, ?_, ?_⟩
            · exact Finset.insert_subset hv (hSA.trans ((Finset.filter_subset _ W).trans (Finset.erase_subset v V)))
            · rw [Finset.card_insert_of_notMem hvS, hScard, Nat.sub_add_cancel hs]
            · refine isMonoHyper_insert_of_induced hvS hSmono fun f hf => ?_
              obtain ⟨hf_sub, hf_card⟩ := Finset.mem_powersetCard.mp hf
              obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hf_card
              have huA : u ∈ A := hSA (hf_sub (Finset.mem_singleton_self u))
              exact (Finset.mem_filter.mp huA).2
          · exact Or.inr ⟨T, hTA.trans ((Finset.filter_subset _ W).trans (Finset.erase_subset v V)), hTcard, hTmono⟩
        · have hB : Nat.choose (s + (t - 1) - 2) (s - 1) ≤ B.card := by linarith
          have ht'1 : 1 ≤ t - 1 := Nat.le_sub_of_add_le ht2
          have hsum' : s + (t - 1) = m := by
            have := Nat.sub_add_cancel ht; linarith
          rcases ih s (t - 1) hs ht'1 hsum' B col hB with ⟨S, hSB, hScard, hSmono⟩ | ⟨T, hTB, hTcard, hTmono⟩
          · exact Or.inl ⟨S, hSB.trans ((Finset.filter_subset _ W).trans (Finset.erase_subset v V)), hScard, hSmono⟩
          · have hvT : v ∉ T := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp (hTB h)).1).1 rfl
            refine Or.inr ⟨insert v T, ?_, ?_, ?_⟩
            · exact Finset.insert_subset hv (hTB.trans ((Finset.filter_subset _ W).trans (Finset.erase_subset v V)))
            · rw [Finset.card_insert_of_notMem hvT, hTcard, Nat.sub_add_cancel ht]
            · refine isMonoHyper_insert_of_induced hvT hTmono fun f hf => ?_
              obtain ⟨hf_sub, hf_card⟩ := Finset.mem_powersetCard.mp hf
              obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hf_card
              have huB : u ∈ B := hTB (hf_sub (Finset.mem_singleton_self u))
              exact (Finset.mem_filter.mp huB).2

/-! ## Section 2: HEADLINE 2 — Full 2-Color `k`-Uniform Hypergraph Ramsey's Theorem (1930) -/

/-- Step lemma for the `(k + 1)`-uniform Ramsey induction: given the `k`-uniform Ramsey property on
    `(R_k(s - 1, t), R_k(s, t - 1))`, proves the `(k + 1)`-uniform Ramsey existence for all `s, t`. -/
private theorem ramsey_hypergraph_step.{u} {k : ℕ}
    (hk_ramsey : ∀ (s t : ℕ), ∃ N : ℕ, ∀ {α : Type u} [DecidableEq α] (V : Finset α) (col : Finset α → Bool),
      N ≤ V.card →
      (∃ S ⊆ V, S.card = s ∧ IsMonoHyper k col true S) ∨
      (∃ T ⊆ V, T.card = t ∧ IsMonoHyper k col false T)) :
    ∀ (m s t : ℕ), s + t = m →
      ∃ N : ℕ, ∀ {α : Type u} [DecidableEq α] (V : Finset α) (col : Finset α → Bool),
        N ≤ V.card →
        (∃ S ⊆ V, S.card = s ∧ IsMonoHyper (k + 1) col true S) ∨
        (∃ T ⊆ V, T.card = t ∧ IsMonoHyper (k + 1) col false T) := by
  intro m
  induction m with
  | zero =>
    intro s t hm
    have hs0 : s = 0 := by linarith
    refine ⟨0, fun V col _ => Or.inl ⟨∅, Finset.empty_subset V, by rw [hs0, Finset.card_empty],
      isMonoHyper_empty (k + 1) col true (Nat.succ_pos k)⟩⟩
  | succ m ih =>
    intro s t hm
    rcases Nat.eq_zero_or_pos s with rfl | hs_pos
    · exact ⟨0, fun V col _ => Or.inl ⟨∅, Finset.empty_subset V, by rw [Finset.card_empty],
        isMonoHyper_empty (k + 1) col true (Nat.succ_pos k)⟩⟩
    · rcases Nat.eq_zero_or_pos t with rfl | ht_pos
      · exact ⟨0, fun V col _ => Or.inr ⟨∅, Finset.empty_subset V, by rw [Finset.card_empty],
          isMonoHyper_empty (k + 1) col false (Nat.succ_pos k)⟩⟩
      · obtain ⟨N1, hN1⟩ := ih (s - 1) t (by have := Nat.sub_add_cancel hs_pos; linarith)
        obtain ⟨N2, hN2⟩ := ih s (t - 1) (by have := Nat.sub_add_cancel ht_pos; linarith)
        obtain ⟨M, hM⟩ := hk_ramsey N1 N2
        refine ⟨M + 1, fun {α} _ V col hcard => ?_⟩
        have hpos : 0 < V.card := by linarith
        obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
        set W := V.erase v
        have hW_card : M ≤ W.card := by
          have := Finset.card_erase_add_one hv; linarith
        -- Apply `k`-uniform Ramsey on `W` with the induced link coloring `f ↦ col (insert v f)`!
        rcases hM W (fun f => col (insert v f)) hW_card with
          ⟨A, hAW, hAcard, hAmono⟩ | ⟨B, hBW, hBcard, hBmono⟩
        · -- `A ⊆ W` has size `N1`, and every `k`-subset `f ⊆ A` satisfies `col (insert v f) = true`!
          rcases hN1 A col hAcard.ge with ⟨S, hSA, hScard, hSmono⟩ | ⟨T, hTA, hTcard, hTmono⟩
          · have hvS : v ∉ S := fun h => (Finset.mem_erase.mp (hAW (hSA h))).1 rfl
            refine Or.inl ⟨insert v S,
              Finset.insert_subset hv (hSA.trans (hAW.trans (Finset.erase_subset v V))),
              by rw [Finset.card_insert_of_notMem hvS, hScard, Nat.sub_add_cancel hs_pos],
              isMonoHyper_insert_of_induced hvS hSmono fun f hf =>
                hAmono f (Finset.mem_powersetCard.mpr
                  ⟨(Finset.mem_powersetCard.mp hf).1.trans hSA, (Finset.mem_powersetCard.mp hf).2⟩)⟩
          · exact Or.inr ⟨T, hTA.trans (hAW.trans (Finset.erase_subset v V)), hTcard, hTmono⟩
        · -- `B ⊆ W` has size `N2`, and every `k`-subset `f ⊆ B` satisfies `col (insert v f) = false`!
          rcases hN2 B col hBcard.ge with ⟨S, hSB, hScard, hSmono⟩ | ⟨T, hTB, hTcard, hTmono⟩
          · exact Or.inl ⟨S, hSB.trans (hBW.trans (Finset.erase_subset v V)), hScard, hSmono⟩
          · have hvT : v ∉ T := fun h => (Finset.mem_erase.mp (hBW (hTB h))).1 rfl
            refine Or.inr ⟨insert v T,
              Finset.insert_subset hv (hTB.trans (hBW.trans (Finset.erase_subset v V))),
              by rw [Finset.card_insert_of_notMem hvT, hTcard, Nat.sub_add_cancel ht_pos],
              isMonoHyper_insert_of_induced hvT hTmono fun f hf =>
                hBmono f (Finset.mem_powersetCard.mpr
                  ⟨(Finset.mem_powersetCard.mp hf).1.trans hTB, (Finset.mem_powersetCard.mp hf).2⟩)⟩

/-- **HEADLINE 2 — Ramsey's Finite `k`-Uniform 2-Color Hypergraph Theorem (1930):**
    For EVERY uniformity `k : ℕ` and target sizes `s, t : ℕ`, there exists `N : ℕ` such that every
    `Bool`-coloring of `k`-subsets of any finite set `V` with `N ≤ V.card` admits a `true`-monochromatic
    `s`-subset or a `false`-monochromatic `t`-subset. -/
theorem ramsey_hypergraph_two_color.{u} :
    ∀ (k s t : ℕ), ∃ N : ℕ, ∀ {α : Type u} [DecidableEq α] (V : Finset α) (col : Finset α → Bool),
      N ≤ V.card →
      (∃ S ⊆ V, S.card = s ∧ IsMonoHyper k col true S) ∨
      (∃ T ⊆ V, T.card = t ∧ IsMonoHyper k col false T) := by
  intro k
  induction k with
  | zero =>
    intro s t
    refine ⟨max s t, fun V col hcard => ?_⟩
    cases h0 : col ∅
    · obtain ⟨T, hTV, hTcard⟩ := Finset.exists_subset_card_eq ((le_max_right s t).trans hcard)
      refine Or.inr ⟨T, hTV, hTcard, fun e he => ?_⟩
      have he0 : e = ∅ := Finset.card_eq_zero.mp (Finset.mem_powersetCard.mp he).2
      rw [he0, h0]
    · obtain ⟨S, hSV, hScard⟩ := Finset.exists_subset_card_eq ((le_max_left s t).trans hcard)
      refine Or.inl ⟨S, hSV, hScard, fun e he => ?_⟩
      have he0 : e = ∅ := Finset.card_eq_zero.mp (Finset.mem_powersetCard.mp he).2
      rw [he0, h0]
  | succ k ih =>
    intro s t
    exact ramsey_hypergraph_step ih (s + t) s t rfl

/-! ## Section 3: HEADLINE 3 — Full Multicolor `r`-Color `k`-Uniform Hypergraph Ramsey Theorem (1930) -/

/-- **HEADLINE 3 — Full Multicolor `k`-Uniform Hypergraph Ramsey's Theorem (1930):**
    For EVERY uniformity `k : ℕ`, color count `r ≥ 1`, and target sizes `s : Fin r → ℕ`, there exists
    `N : ℕ` such that every `Fin r`-coloring of `k`-subsets of any `V` with `N ≤ V.card` contains
    a color `c : Fin r` and a `c`-monochromatic subset of size `s c`. -/
theorem ramsey_hypergraph_multicolor.{u} (k : ℕ) :
    ∀ (r : ℕ), 1 ≤ r → ∀ (s : Fin r → ℕ),
      ∃ N : ℕ, ∀ {α : Type u} [DecidableEq α] (V : Finset α) (col : Finset α → Fin r),
        N ≤ V.card →
        ∃ c : Fin r, ∃ S ⊆ V, S.card = s c ∧ IsMonoHyper k col c S := by
  intro r
  induction r with
  | zero => intro h; exact False.elim (Nat.not_succ_le_zero 0 h)
  | succ r ih =>
    intro _ s
    cases r with
    | zero =>
      -- `r = 1`: only one color `0 : Fin 1`!
      refine ⟨s 0, fun V col hcard => ?_⟩
      obtain ⟨S, hSV, hScard⟩ := Finset.exists_subset_card_eq hcard
      exact ⟨0, S, hSV, hScard, fun e _ => Fin.eq_zero (col e)⟩
    | succ r' =>
      -- Merge color `0` vs remaining `r' + 1` colors `Fin.succ`
      let s' : Fin (r' + 1) → ℕ := fun i => s i.succ
      obtain ⟨M, hM⟩ := ih (Nat.succ_pos r') s'
      obtain ⟨N, hN⟩ := ramsey_hypergraph_two_color k (s 0) M
      refine ⟨N, fun {α} _ V col hcard => ?_⟩
      let col2 : Finset α → Bool := fun e => col e == 0
      rcases hN V col2 hcard with ⟨S, hSV, hScard, hSmono⟩ | ⟨T, hTV, hTcard, hTmono⟩
      · refine ⟨0, S, hSV, hScard, fun e he => ?_⟩
        have h := hSmono e he
        dsimp only [col2] at h
        exact beq_iff_eq.mp h
      · -- Every `k`-subset of `T` has `col e ≠ 0`, so it projects into `Fin (r' + 1)` via `Fin.pred`!
        let col' : Finset α → Fin (r' + 1) := fun e =>
          if h0 : col e = 0 then 0 else (col e).pred h0
        obtain ⟨c', S, hST, hScard, hSmono⟩ := hM T col' hTcard.ge
        refine ⟨c'.succ, S, hST.trans hTV, hScard, fun e he => ?_⟩
        have hne0 : col e ≠ 0 := by
          have hf := hTmono e (Finset.mem_powersetCard.mpr
            ⟨(Finset.mem_powersetCard.mp he).1.trans hST, (Finset.mem_powersetCard.mp he).2⟩)
          dsimp only [col2] at hf
          intro h0; rw [h0] at hf; cases hf
        have hc := hSmono e he
        dsimp only [col'] at hc
        rw [dite_eq_right hne0] at hc
        calc col e = ((col e).pred hne0).succ := (Fin.succ_pred (col e) hne0).symm
          _ = c'.succ := congrArg Fin.succ hc

/-! ## Section 4: HEADLINE 4 — Sharpness `R(s, 2) = s` -/

/-- **HEADLINE 4 — Exact Sharpness Witness `R(s, 2) = s` (`s ≥ 1`):**
    The constant `true` coloring on `Finset.range (s - 1)` contains NO `true`-monochromatic
    `s`-subset and NO `false`-monochromatic `2`-subset. -/
theorem ramsey_graph_s_two_sharp {s : ℕ} (hs : 1 ≤ s) :
    let V := Finset.range (s - 1)
    let col : Finset ℕ → Bool := fun _ => true
    V.card = s - 1 ∧
    (¬ ∃ S ⊆ V, S.card = s ∧ IsMonoHyper 2 col true S) ∧
    (¬ ∃ T ⊆ V, T.card = 2 ∧ IsMonoHyper 2 col false T) := by
  dsimp only
  refine ⟨Finset.card_range (s - 1), ?_, ?_⟩
  · rintro ⟨S, hSV, hScard, _⟩
    have hle : S.card ≤ (Finset.range (s - 1)).card := Finset.card_le_card hSV
    rw [hScard, Finset.card_range] at hle
    have := Nat.sub_add_cancel hs
    linarith
  · rintro ⟨T, _, hTcard, hTmono⟩
    have h := hTmono T (Finset.mem_powersetCard.mpr ⟨Finset.Subset.refl T, hTcard⟩)
    cases h

end

end ExactFlickerTheorem.Goldbach.Research.AdditionalProofs.PegBoard182_RamseyHypergraphAndErdosSzekeresBound

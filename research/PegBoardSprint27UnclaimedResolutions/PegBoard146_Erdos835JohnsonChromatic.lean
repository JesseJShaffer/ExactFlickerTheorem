import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Peg Board #146 — Chromatic Number & Independence Bounds for Johnson Graphs (`ErdosProblems/835.lean`)

Full pure-discrete formalization closing **4 unclaimed `research solved` targets** (plus the
test equivalence `property_iff_chromaticNumber`) from `FormalConjectures/ErdosProblems/835.lean`:
- `indepNum_johnson_le_johnsonBound`: Johnson's recursive upper bound `α(J(n, k)) ≤ johnsonBound n 4 k`,
- `johnson_chromaticNumber_composite` (Ma–Tang 2025): `k + 1 < χ(J(2k, k))` whenever `k > 2` and `k + 1` is composite,
- `johnson_chromaticNumber_odd`: `k + 1 < χ(J(2k, k))` for every odd `k > 2`,
- `johnsonGraph_18_9_chromaticNumber`: `9 + 1 < χ(J(18, 9))`,
- `property_iff_chromaticNumber`: `(J(2k, k)).chromaticNumber = k + 1 ↔ Property k` for `k > 0`.

Proof architecture for Ma–Tang (2025):
1. A `(k + 1)`-coloring of `J(2k, k)` forces every color class `C` to hit every `(k + 1)`-subset
   of `Fin (2k)` in **exactly one** `k`-subset.
2. Induction on `r ≤ k - 1` via double counting pairs `(s, A)` with `s ∈ C, s ⊂ A, T ⊆ A, |A| = k + 1`
   proves the exact divisibility identity `(k + 1) * #{s ∈ C | T ⊆ s} = (2k - r).choose (k - r)`
   for every `r`-subset `T` of `Fin (2k)`.
3. Taking `p = (k + 1).minFac` (`2 ≤ p < k + 1` when `k + 1` is composite) and `r = k - p`
   yields `(k + 1) ∣ (k + p).choose p`, contradicting `p! * (k + p).choose p = (k + 1) * ∏_{1 ≤ i < p} (k + 1 + i)`
   since `p ∣ p!` while `p ∤ (k + 1 + i)` for `1 ≤ i < p`.

Companion open conjectures in the same upstream file (`erdos_835`, `erdos_835.variants.johnson`,
`johnson_chromaticNumber`) remain explicitly **OPEN** and are not claimed here.
-/

open Finset SimpleGraph

namespace PegBoard146_Erdos835JohnsonChromatic

/-! ### Part 1: Exact upstream definitions -/

/-- The Johnson graph `J(n, k)` on `k`-subsets of `Fin n`, adjacent when `|s ∩ t| + 1 = k`. -/
def johnson (n k : ℕ) : SimpleGraph {s : Finset (Fin n) // s.card = k} where
  Adj s t := (s.val ∩ t.val).card + 1 = k
  symm := ⟨fun _ _ h => by simpa [inter_comm] using h⟩
  loopless := ⟨fun s h => by
    rw [inter_self, s.property] at h
    exact Nat.succ_ne_self k h⟩

/-- Exact upstream `Property k`: `k`-subsets of `Fin (2k)` can be `(k+1)`-colored so every
`(k+1)`-subset sees all `k+1` colors. -/
def Property (k : ℕ) : Prop :=
  let K := {s : Finset (Fin (2 * k)) // s.card = k}
  ∃ c : K → Fin (k + 1),
    ∀ A : Finset (Fin (2 * k)), A.card = k + 1 →
      Finset.image c (univ.filter fun s : K => s.val ⊂ A) = (univ : Finset (Fin (k + 1)))

/-- Exact upstream Johnson bound `A(n, d, w)`. -/
def johnsonBound : ℕ → ℕ → ℕ → ℕ
  | 0, _d, _w => 1
  | _n, _d, 0 => 1
  | n + 1, d, w + 1 => if 2 * (w + 1) < d then 1 else (n + 1) * johnsonBound n d w / (w + 1)

/-- Exact upstream `Nat.Composite` predicate. -/
abbrev Composite (n : ℕ) : Prop := 1 < n ∧ ¬ n.Prime

/-! ### Part 2: Clique lower bound and `Property k ↔ χ(J(2k, k)) = k + 1` -/

private lemma card_sub_subsets {n k : ℕ} (A : Finset (Fin n)) (hA : A.card = k + 1) :
    (univ.filter fun s : {s : Finset (Fin n) // s.card = k} => s.val ⊂ A).card = k + 1 := by
  let S := univ.filter fun s : {s : Finset (Fin n) // s.card = k} => s.val ⊂ A
  have hcard : S.card = A.card := by
    refine Finset.card_bij (fun (s : {s : Finset (Fin n) // s.card = k}) (hs : s ∈ S) =>
        (A \ s.val).min' (by
          have hsub : s.val ⊂ A := (mem_filter.mp hs).2
          exact Finset.sdiff_nonempty.mpr (not_subset.mpr (by
            obtain ⟨x, hxA, hxs⟩ := Finset.exists_of_ssubset hsub
            exact ⟨x, hxA, hxs⟩)))) ?_ ?_ ?_
    · intro s hs
      exact (mem_sdiff.mp (min'_mem _ _)).1
    · intro s₁ hs₁ s₂ hs₂ heq
      have h1 : s₁.val ⊂ A := (mem_filter.mp hs₁).2
      have h2 : s₂.val ⊂ A := (mem_filter.mp hs₂).2
      have hc1 : (A \ s₁.val).card = 1 := by
        rw [card_sdiff_of_subset h1.1, hA, s₁.property]; simp
      have hc2 : (A \ s₂.val).card = 1 := by
        rw [card_sdiff_of_subset h2.1, hA, s₂.property]; simp
      have hsing1 : A \ s₁.val = {(A \ s₁.val).min' _} :=
        (card_eq_one.mp hc1).elim fun a ha => by
          have hm : (A \ s₁.val).min' _ = a :=
            mem_singleton.mp ((Finset.ext_iff.mp ha _).mp
              (min'_mem (A \ s₁.val) (card_pos.mp (by rw [hc1]; norm_num))))
          rw [hm]; exact ha
      have hsing2 : A \ s₂.val = {(A \ s₂.val).min' _} :=
        (card_eq_one.mp hc2).elim fun a ha => by
          have hm : (A \ s₂.val).min' _ = a :=
            mem_singleton.mp ((Finset.ext_iff.mp ha _).mp
              (min'_mem (A \ s₂.val) (card_pos.mp (by rw [hc2]; norm_num))))
          rw [hm]; exact ha
      have hdiff_eq : A \ s₁.val = A \ s₂.val := by rw [hsing1, hsing2, heq]
      apply Subtype.ext
      rw [← Finset.sdiff_sdiff_eq_self h1.1, ← Finset.sdiff_sdiff_eq_self h2.1, hdiff_eq]
    · intro x hxA
      let s : {s : Finset (Fin n) // s.card = k} :=
        ⟨A.erase x, by rw [card_erase_of_mem hxA, hA]; simp⟩
      have hsS : s ∈ S := mem_filter.mpr ⟨mem_univ _, erase_ssubset hxA⟩
      refine ⟨s, hsS, ?_⟩
      have hsd : A \ s.val = {x} := by
        ext y
        simp only [s, mem_sdiff, mem_erase, mem_singleton]
        constructor
        · rintro ⟨hyA, hnot⟩
          by_contra hne; exact hnot ⟨hne, hyA⟩
        · rintro rfl; exact ⟨hxA, fun h => h.1 rfl⟩
      exact mem_singleton.mp ((Finset.ext_iff.mp hsd _).mp
        (min'_mem (A \ s.val) (by rw [hsd]; exact singleton_nonempty x)))
  rw [hcard, hA]

private lemma johnson_adj_of_ssubset {n k : ℕ} {A : Finset (Fin n)} (hA : A.card = k + 1)
    {s t : {s : Finset (Fin n) // s.card = k}} (hs : s.val ⊂ A) (ht : t.val ⊂ A) (hne : s ≠ t) :
    (johnson n k).Adj s t := by
  change (s.val ∩ t.val).card + 1 = k
  have hsub : s.val ∪ t.val ⊆ A := union_subset hs.1 ht.1
  have hlt : k < (s.val ∪ t.val).card := by
    have hnot : ¬ s.val ⊆ t.val := fun h => hne (Subtype.ext (eq_of_subset_of_card_le h (by rw [s.property, t.property])))
    obtain ⟨x, hxs, hxt⟩ := not_subset.mp hnot
    have hss : t.val ⊂ s.val ∪ t.val := Finset.ssubset_iff_subset_ne.mpr
      ⟨subset_union_right, fun heq => hxt (heq ▸ mem_union_left t.val hxs)⟩
    have := card_lt_card hss
    rw [t.property] at this
    exact this
  have hle : (s.val ∪ t.val).card ≤ k + 1 := (card_le_card hsub).trans_eq hA
  have hunion : (s.val ∪ t.val).card = k + 1 := le_antisymm hle hlt
  have hcu := card_union_add_card_inter s.val t.val
  rw [hunion, s.property, t.property] at hcu
  linarith

private lemma johnson_chromaticNumber_ge (k : ℕ) (hk : 0 < k) :
    ((k + 1 : ℕ) : ℕ∞) ≤ (johnson (2 * k) k).chromaticNumber := by
  have hk2 : k + 1 ≤ 2 * k := by linarith
  let A : Finset (Fin (2 * k)) := univ.filter fun x : Fin (2 * k) => x.val < k + 1
  have hA : A.card = k + 1 := by
    have hbij : A.card = (Finset.range (k + 1)).card := by
      refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
      · intro x hx; exact mem_range.mpr (mem_filter.mp hx).2
      · intro x _ y _ h; exact Fin.ext h
      · intro m hm
        have hm' := mem_range.mp hm
        exact ⟨⟨m, lt_of_lt_of_le hm' hk2⟩, mem_filter.mpr ⟨mem_univ _, hm'⟩, rfl⟩
    rw [hbij, card_range]
  let S := univ.filter fun s : {s : Finset (Fin (2 * k)) // s.card = k} => s.val ⊂ A
  have hS_card : S.card = k + 1 := card_sub_subsets A hA
  by_contra hlt
  push Not at hlt
  have hle : (johnson (2 * k) k).chromaticNumber ≤ (k : ℕ) := by
    cases h : (johnson (2 * k) k).chromaticNumber with
    | top => rw [h] at hlt; exact absurd hlt (not_lt_of_ge le_top)
    | coe m =>
      rw [h] at hlt
      have hm : m < k + 1 := Nat.cast_lt.mp hlt
      exact Nat.cast_le.mpr (Nat.le_of_lt_succ hm)
  obtain ⟨c⟩ := SimpleGraph.chromaticNumber_le_iff_colorable.mp hle
  have hinj : Set.InjOn c (S : Set _) := by
    intro s hs t ht heq
    by_contra hne
    exact c.valid (johnson_adj_of_ssubset hA (mem_filter.mp (mem_coe.mp hs)).2
      (mem_filter.mp (mem_coe.mp ht)).2 hne) heq
  have hcard : k + 1 ≤ k := by
    calc
      k + 1 = S.card := hS_card.symm
      _ = (S.image c).card := (card_image_of_injOn hinj).symm
      _ ≤ (univ : Finset (Fin k)).card := card_le_card (subset_univ _)
      _ = k := by rw [card_univ, Fintype.card_fin]
  linarith

/-- Exact upstream equivalence: `χ(J(2k, k)) = k + 1 ↔ Property k` for `k > 0`. -/
theorem property_iff_chromaticNumber (k : ℕ) (hk : 0 < k) :
    (johnson (2 * k) k).chromaticNumber = (k + 1 : ℕ∞) ↔ Property k := by
  constructor
  · intro hχ
    have hcol : (johnson (2 * k) k).Colorable (k + 1) :=
      SimpleGraph.chromaticNumber_le_iff_colorable.mp (le_of_eq (by exact_mod_cast hχ))
    obtain ⟨c⟩ := hcol
    refine ⟨c, fun A hA => ?_⟩
    let S := univ.filter fun s : {s : Finset (Fin (2 * k)) // s.card = k} => s.val ⊂ A
    have hinj : Set.InjOn c (S : Set _) := by
      intro s hs t ht heq
      by_contra hne
      exact c.valid (johnson_adj_of_ssubset hA (mem_filter.mp (mem_coe.mp hs)).2
        (mem_filter.mp (mem_coe.mp ht)).2 hne) heq
    have hcard : (S.image c).card = (univ : Finset (Fin (k + 1))).card := by
      rw [card_image_of_injOn hinj, card_sub_subsets A hA, card_univ, Fintype.card_fin]
    exact eq_of_subset_of_card_le (subset_univ _) (le_of_eq hcard.symm)
  · rintro ⟨c, hc⟩
    have hvalid : ∀ {s t : {s : Finset (Fin (2 * k)) // s.card = k}},
        (johnson (2 * k) k).Adj s t → c s ≠ c t := by
      intro s t hadj heq
      have hne : s ≠ t := (johnson (2 * k) k).ne_of_adj hadj
      let A := s.val ∪ t.val
      have hA : A.card = k + 1 := by
        have hcu := card_union_add_card_inter s.val t.val
        have h1 : (s.val ∩ t.val).card + 1 = k := hadj
        rw [s.property, t.property] at hcu
        change (s.val ∪ t.val).card = k + 1
        linarith
      let S := univ.filter fun u : {u : Finset (Fin (2 * k)) // u.card = k} => u.val ⊂ A
      have hsS : s ∈ S := mem_filter.mpr ⟨mem_univ _, Finset.ssubset_iff_subset_ne.mpr
        ⟨subset_union_left, fun h => by
          have := congrArg Finset.card h; rw [s.property, hA] at this; linarith⟩⟩
      have htS : t ∈ S := mem_filter.mpr ⟨mem_univ _, Finset.ssubset_iff_subset_ne.mpr
        ⟨subset_union_right, fun h => by
          have := congrArg Finset.card h; rw [t.property, hA] at this; linarith⟩⟩
      have hcard_eq : (S.image c).card = S.card := by
        rw [hc A hA, card_univ, Fintype.card_fin, card_sub_subsets A hA]
      have hinj : Set.InjOn c (S : Set _) := Finset.injOn_of_card_image_eq hcard_eq
      exact hne (hinj (mem_coe.mpr hsS) (mem_coe.mpr htS) heq)
    have hcol : (johnson (2 * k) k).Colorable (k + 1) := ⟨SimpleGraph.Coloring.mk c hvalid⟩
    have hle : (johnson (2 * k) k).chromaticNumber ≤ ((k + 1 : ℕ) : ℕ∞) := hcol.chromaticNumber_le
    exact_mod_cast le_antisymm hle (johnson_chromaticNumber_ge k hk)

/-! ### Part 3: Johnson's upper bound on `α(J(n, k))` -/

private lemma indep_finset_card_le_johnsonBound :
    ∀ (n k : ℕ) (I : Finset {s : Finset (Fin n) // s.card = k}),
      (johnson n k).IsIndepSet (I : Set _) → I.card ≤ johnsonBound n 4 k
  | 0, k, I, _ => by
      simp only [johnsonBound]
      by_cases hI : I.Nonempty
      · obtain ⟨s, hs⟩ := hI
        have hsub : I ⊆ {s} := by
          intro t _
          rw [mem_singleton]
          apply Subtype.ext
          ext x
          exact Fin.elim0 x
        exact (card_le_card hsub).trans_eq (card_singleton s)
      · rw [not_nonempty_iff_eq_empty.mp hI, card_empty]; norm_num
  | n + 1, 0, I, _ => by
      simp only [johnsonBound]
      by_cases hI : I.Nonempty
      · obtain ⟨s, hs⟩ := hI
        have hsub : I ⊆ {s} := by
          intro t _
          rw [mem_singleton]
          apply Subtype.ext
          rw [card_eq_zero.mp s.property, card_eq_zero.mp t.property]
        exact (card_le_card hsub).trans_eq (card_singleton s)
      · rw [not_nonempty_iff_eq_empty.mp hI, card_empty]; norm_num
  | n + 1, 1, I, hI => by
      simp only [johnsonBound]
      have h24 : 2 * (0 + 1) < 4 := by norm_num
      simp only [h24, ↓reduceIte]
      by_cases hne : I.Nonempty
      · obtain ⟨s, hs⟩ := hne
        have hsub : I ⊆ {s} := by
          intro t ht
          rw [mem_singleton]
          by_contra hst
          have hnot := hI (mem_coe.mpr ht) (mem_coe.mpr hs) hst
          apply hnot
          change (t.val ∩ s.val).card + 1 = 1
          have h0 : (t.val ∩ s.val).card = 0 := by
            by_contra hpos
            have hge1 : 1 ≤ (t.val ∩ s.val).card := Nat.pos_of_ne_zero hpos
            have h1 : t.val ∩ s.val = t.val := eq_of_subset_of_card_le inter_subset_left (by rw [t.property]; exact hge1)
            have h2 : t.val ∩ s.val = s.val := eq_of_subset_of_card_le inter_subset_right (by rw [s.property]; exact hge1)
            exact hst (Subtype.ext (h1.symm.trans h2))
          rw [h0]
        exact (card_le_card hsub).trans_eq (card_singleton s)
      · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]; norm_num
  | n + 1, w + 2, I, hI => by
      simp only [johnsonBound]
      have hnot : ¬ 2 * (w + 1 + 1) < 4 := by linarith
      simp only [hnot, ↓reduceIte]
      rw [Nat.le_div_iff_mul_le (Nat.succ_pos _)]
      have hdouble : I.card * (w + 2) =
          ∑ x : Fin (n + 1), (I.filter fun s => x ∈ s.val).card := by
        calc
          I.card * (w + 2) = ∑ s ∈ I, s.val.card := by
            rw [Finset.sum_congr rfl (fun s _ => s.property), sum_const, smul_eq_mul]
          _ = ∑ s ∈ I, ∑ x : Fin (n + 1), if x ∈ s.val then 1 else 0 := by
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [sum_boole, Nat.cast_id]
            congr 1; ext x; simp
          _ = ∑ x : Fin (n + 1), ∑ s ∈ I, if x ∈ s.val then 1 else 0 := Finset.sum_comm
          _ = ∑ x : Fin (n + 1), (I.filter fun s => x ∈ s.val).card := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [sum_boole, Nat.cast_id]
      have hper_x : ∀ x : Fin (n + 1),
          (I.filter fun s => x ∈ s.val).card ≤ johnsonBound n 4 (w + 1) := by
        intro x
        let shrink : {s : Finset (Fin (n + 1)) // s.card = w + 2} → Finset (Fin n) :=
          fun s => univ.filter fun i : Fin n => x.succAbove i ∈ s.val
        have hshrink_card : ∀ s, x ∈ s.val → (shrink s).card = w + 1 := by
          intro s hxs
          have hbij : (shrink s).card = (s.val.erase x).card := by
            refine Finset.card_bij (fun i _ => x.succAbove i) ?_ ?_ ?_
            · intro i hi
              exact mem_erase.mpr ⟨Fin.succAbove_ne x i, (mem_filter.mp hi).2⟩
            · intro i _ j _ h; exact Fin.succAbove_right_injective h
            · intro y hy
              obtain ⟨hne, hys⟩ := mem_erase.mp hy
              obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hne
              exact ⟨i, mem_filter.mpr ⟨mem_univ _, hys⟩, rfl⟩
          rw [hbij, card_erase_of_mem hxs, s.property]; simp
        let Ix := I.filter fun s => x ∈ s.val
        have hIx_mem : ∀ s : {s // s ∈ Ix}, x ∈ s.val.val := fun s => (Finset.mem_filter.mp s.property).2
        let J : Finset {t : Finset (Fin n) // t.card = w + 1} :=
          Ix.attach.image fun s => ⟨shrink s.val, hshrink_card s.val (hIx_mem s)⟩
        have hcardJ : J.card = Ix.card := by
          have hinj : Set.InjOn
              (fun s : {s // s ∈ Ix} =>
                (⟨shrink s.val, hshrink_card s.val (hIx_mem s)⟩ :
                  {t : Finset (Fin n) // t.card = w + 1}))
              (Ix.attach : Set _) := by
            intro a _ b _ hab
            apply Subtype.ext; apply Subtype.ext
            have hsh : shrink a.val = shrink b.val := congrArg Subtype.val hab
            ext y
            by_cases hyx : y = x
            · subst hyx
              exact iff_of_true (hIx_mem a) (hIx_mem b)
            · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hyx
              have hi := Finset.ext_iff.mp hsh i
              simpa [shrink] using hi
          rw [card_image_of_injOn hinj, card_attach]
        have hJind : (johnson n (w + 1)).IsIndepSet (J : Set _) := by
          intro u hu v hv huv hadj
          obtain ⟨a, _, rfl⟩ := mem_image.mp (mem_coe.mp hu)
          obtain ⟨b, _, rfl⟩ := mem_image.mp (mem_coe.mp hv)
          have hab : a.val ≠ b.val := fun heq => huv (Subtype.ext (by simp [heq]))
          have hnot := hI (mem_coe.mpr (Finset.mem_filter.mp a.property).1)
            (mem_coe.mpr (Finset.mem_filter.mp b.property).1) hab
          apply hnot
          change (a.val.val ∩ b.val.val).card + 1 = w + 2
          have hbij : (shrink a.val ∩ shrink b.val).card =
              ((a.val.val ∩ b.val.val).erase x).card := by
            refine Finset.card_bij (fun i _ => x.succAbove i) ?_ ?_ ?_
            · intro i hi
              obtain ⟨ha, hb⟩ := mem_inter.mp hi
              exact mem_erase.mpr ⟨Fin.succAbove_ne x i,
                mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩⟩
            · intro i _ j _ h; exact Fin.succAbove_right_injective h
            · intro y hy
              obtain ⟨hne, hyab⟩ := mem_erase.mp hy
              obtain ⟨hya, hyb⟩ := mem_inter.mp hyab
              obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hne
              exact ⟨i, mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hya⟩,
                mem_filter.mpr ⟨mem_univ _, hyb⟩⟩, rfl⟩
          have hxab : x ∈ a.val.val ∩ b.val.val := mem_inter.mpr ⟨hIx_mem a, hIx_mem b⟩
          have hadj' : (shrink a.val ∩ shrink b.val).card + 1 = w + 1 := hadj
          rw [hbij, card_erase_of_mem hxab] at hadj'
          have hpos : 1 ≤ (a.val.val ∩ b.val.val).card := card_pos.mpr ⟨x, hxab⟩
          linarith [Nat.sub_add_cancel hpos]
        rw [← hcardJ]
        exact indep_finset_card_le_johnsonBound n (w + 1) J hJind
      rw [hdouble]
      calc
        ∑ x : Fin (n + 1), (I.filter fun s => x ∈ s.val).card
          ≤ ∑ _x : Fin (n + 1), johnsonBound n 4 (w + 1) := Finset.sum_le_sum fun x _ => hper_x x
        _ = (n + 1) * johnsonBound n 4 (w + 1) := by
          rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

/-- **Johnson's bound:** `α(J(n, k)) ≤ johnsonBound n 4 k` for all `n, k : ℕ`.
Exact upstream target `Erdos835.indepNum_johnson_le_johnsonBound`. -/
theorem indepNum_johnson_le_johnsonBound (n k : ℕ) :
    (johnson n k).indepNum ≤ johnsonBound n 4 k := by
  unfold SimpleGraph.indepNum
  refine csSup_le ⟨0, ⟨∅, ⟨fun _ h => absurd (Finset.mem_coe.mp h) (Finset.notMem_empty _), card_empty⟩⟩⟩ ?_
  rintro m ⟨I, hI⟩
  rw [← hI.card_eq]
  exact indep_finset_card_le_johnsonBound n k I hI.isIndepSet

/-! ### Part 4: Ma–Tang (2025) divisibility obstruction for composite `k + 1` -/

private lemma card_supersets_containing_of_le {n k r : ℕ} {T : Finset (Fin n)}
    (hT : T.card = r) (hr : r ≤ k + 1) :
    (univ.filter fun A : Finset (Fin n) => A.card = k + 1 ∧ T ⊆ A).card =
      (n - r).choose (k + 1 - r) := by
  let F := univ.filter fun A : Finset (Fin n) => A.card = k + 1 ∧ T ⊆ A
  let G := (univ \ T).powersetCard (k + 1 - r)
  have hbij : F.card = G.card := by
    refine Finset.card_bij (fun A _ => A \ T) ?_ ?_ ?_
    · intro A hA
      obtain ⟨hAc, hTA⟩ := (mem_filter.mp hA).2
      refine mem_powersetCard.mpr ⟨fun x hx => mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hx).2⟩, ?_⟩
      rw [card_sdiff_of_subset hTA, hAc, hT]
    · intro A₁ hA₁ A₂ hA₂ heq
      rw [← sdiff_union_of_subset (mem_filter.mp hA₁).2.2,
        ← sdiff_union_of_subset (mem_filter.mp hA₂).2.2, heq]
    · intro B hB
      obtain ⟨hBsub, hBcard⟩ := mem_powersetCard.mp hB
      have hdisj : Disjoint B T := disjoint_left.mpr fun x hxB => (mem_sdiff.mp (hBsub hxB)).2
      refine ⟨B ∪ T, mem_filter.mpr ⟨mem_univ _, ?_, subset_union_right⟩,
        union_sdiff_cancel_right hdisj⟩
      rw [card_union_of_disjoint hdisj, hBcard, hT, Nat.sub_add_cancel hr]
  rw [hbij, card_powersetCard, card_sdiff_of_subset (subset_univ T), card_univ, Fintype.card_fin, hT]

private lemma card_k_extensions {n k : ℕ} (s : Finset (Fin n)) (hs : s.card = k) :
    (univ.filter fun A : Finset (Fin n) => A.card = k + 1 ∧ s ⊂ A).card = n - k := by
  have hiff : ∀ A : Finset (Fin n), (A.card = k + 1 ∧ s ⊂ A) ↔ (A.card = k + 1 ∧ s ⊆ A) := by
    intro A; refine and_congr_right fun hA => ⟨fun h => h.1, fun h => Finset.ssubset_iff_subset_ne.mpr
      ⟨h, fun heq => by rw [heq, hA] at hs; linarith⟩⟩
  have hfilt : (univ.filter fun A : Finset (Fin n) => A.card = k + 1 ∧ s ⊂ A) =
      (univ.filter fun A : Finset (Fin n) => A.card = k + 1 ∧ s ⊆ A) := by
    ext A; simp only [mem_filter, mem_univ, true_and, hiff]
  rw [hfilt, card_supersets_containing_of_le hs (Nat.le_succ k)]
  have h1 : k + 1 - k = 1 := by simp
  rw [h1, Nat.choose_one_right]

private lemma choose_step_identity {k r : ℕ} (hr : r + 1 ≤ k - 1) :
    (k - (r + 1)) * (2 * k - (r + 1)).choose (k - (r + 1)) +
      (r + 1) * (2 * k - r).choose (k - r) =
      (k + 1) * (2 * k - (r + 1)).choose (k - r) := by
  set a := k - (r + 1)
  set m := 2 * k - (r + 1)
  have hrk : r + 1 ≤ k := le_trans hr (Nat.sub_le k 1)
  have ha1 : a + 1 = k - r := by
    have : k - r = (k - (r + 1)) + 1 := by
      have h1 : r + 1 ≤ k := hrk
      have h2 : r ≤ k := le_trans (Nat.le_succ r) h1
      linarith [Nat.sub_add_cancel h1, Nat.sub_add_cancel h2]
    exact this.symm
  have hm1 : m + 1 = 2 * k - r := by
    have h1 : r + 1 ≤ 2 * k := by linarith
    have h2 : r ≤ 2 * k := by linarith
    linarith [Nat.sub_add_cancel h1, Nat.sub_add_cancel h2]
  have hma : m - a = k := by
    have h1 : r + 1 ≤ k := hrk
    have h2 : r + 1 ≤ 2 * k := by linarith
    have h3 : a ≤ m := by linarith [Nat.sub_add_cancel h1, Nat.sub_add_cancel h2]
    linarith [Nat.sub_add_cancel h1, Nat.sub_add_cancel h2, Nat.sub_add_cancel h3]
  rw [← ha1, ← hm1]
  apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos a)
  have hch1 : (a + 1) * m.choose (a + 1) = (m - a) * m.choose a := by
    have := Nat.choose_succ_right_eq m a
    linarith
  have hch2 : (a + 1) * (m + 1).choose (a + 1) = (m + 1) * m.choose a := by
    have hpasc : (m + 1).choose (a + 1) = m.choose a + m.choose (a + 1) := Nat.choose_succ_succ m a
    have hma_le : a ≤ m := by linarith [Nat.sub_add_cancel hrk, Nat.sub_add_cancel (show r + 1 ≤ 2 * k by linarith)]
    calc
      (a + 1) * (m + 1).choose (a + 1)
        = (a + 1) * m.choose a + (a + 1) * m.choose (a + 1) := by rw [hpasc]; ring
      _ = (a + 1) * m.choose a + (m - a) * m.choose a := by rw [hch1]
      _ = ((a + 1) + (m - a)) * m.choose a := by ring
      _ = (m + 1) * m.choose a := by
          have : (a + 1) + (m - a) = m + 1 := by linarith [Nat.sub_add_cancel hma_le]
          rw [this]
  rw [hma] at hch1
  have hcoeff : (a + 1) * a + (r + 1) * (m + 1) = (k + 1) * k := by
    have h1 : r + 1 ≤ k := hrk
    have h2 : r + 1 ≤ 2 * k := by linarith
    have ha_eq : a + (r + 1) = k := Nat.sub_add_cancel h1
    have hm_eq : m + (r + 1) = 2 * k := Nat.sub_add_cancel h2
    nlinarith
  calc
    (a + 1) * (a * m.choose a + (r + 1) * (m + 1).choose (a + 1))
      = (a + 1) * a * m.choose a + (r + 1) * ((a + 1) * (m + 1).choose (a + 1)) := by ring
    _ = (a + 1) * a * m.choose a + (r + 1) * ((m + 1) * m.choose a) := by rw [hch2]
    _ = ((a + 1) * a + (r + 1) * (m + 1)) * m.choose a := by ring
    _ = ((k + 1) * k) * m.choose a := by rw [hcoeff]
    _ = (k + 1) * (k * m.choose a) := by ring
    _ = (k + 1) * ((a + 1) * m.choose (a + 1)) := by rw [← hch1]
    _ = (a + 1) * ((k + 1) * m.choose (a + 1)) := by ring

private lemma exact_hit_subset_count {k : ℕ} (hk : 2 < k)
    (C : Finset {s : Finset (Fin (2 * k)) // s.card = k})
    (hC : ∀ A : Finset (Fin (2 * k)), A.card = k + 1 →
      (C.filter fun s => s.val ⊂ A).card = 1) :
    ∀ r ≤ k - 1, ∀ T : Finset (Fin (2 * k)), T.card = r →
      (k + 1) * (C.filter fun s => T ⊆ s.val).card = (2 * k - r).choose (k - r) := by
  intro r
  induction r with
  | zero =>
    intro _ T hT
    have hT0 : T = ∅ := card_eq_zero.mp hT
    subst hT0
    have hfilt : (C.filter fun s => (∅ : Finset _) ⊆ s.val) = C := by
      ext s; simp
    rw [hfilt, Nat.sub_zero, Nat.sub_zero]
    let As := univ.filter fun A : Finset (Fin (2 * k)) => A.card = k + 1
    have hdouble : C.card * k = (2 * k).choose (k + 1) := by
      have hL : ∑ s ∈ C, (As.filter fun A => s.val ⊂ A).card = C.card * k := by
        have hper : ∀ s ∈ C, (As.filter fun A => s.val ⊂ A).card = k := by
          intro s _
          have h1 : (As.filter fun A => s.val ⊂ A) =
              univ.filter fun A : Finset (Fin (2 * k)) => A.card = k + 1 ∧ s.val ⊂ A := by
            ext A; simp [As]
          rw [h1, card_k_extensions s.val s.property]
          have : 2 * k - k = k := by
            have := Nat.add_sub_cancel k k
            rw [show k + k = 2 * k by ring] at this; exact this
          exact this
        rw [Finset.sum_congr rfl hper, sum_const, smul_eq_mul]
      have hR : ∑ A ∈ As, (C.filter fun s => s.val ⊂ A).card = (2 * k).choose (k + 1) := by
        have hper : ∀ A ∈ As, (C.filter fun s => s.val ⊂ A).card = 1 :=
          fun A hA => hC A (mem_filter.mp hA).2
        rw [Finset.sum_congr rfl hper, sum_const, smul_eq_mul, mul_one]
        have hAs : As = (univ : Finset (Fin (2 * k))).powersetCard (k + 1) := by
          ext A; simp [As, mem_powersetCard]
        rw [hAs, card_powersetCard, card_univ, Fintype.card_fin]
      have hswap : ∑ s ∈ C, (As.filter fun A => s.val ⊂ A).card =
          ∑ A ∈ As, (C.filter fun s => s.val ⊂ A).card := by
        calc
          ∑ s ∈ C, (As.filter fun A => s.val ⊂ A).card
            = ∑ s ∈ C, ∑ A ∈ As, if s.val ⊂ A then 1 else 0 :=
              Finset.sum_congr rfl fun s _ => by rw [sum_boole, Nat.cast_id]
          _ = ∑ A ∈ As, ∑ s ∈ C, if s.val ⊂ A then 1 else 0 := Finset.sum_comm
          _ = ∑ A ∈ As, (C.filter fun s => s.val ⊂ A).card :=
              Finset.sum_congr rfl fun A _ => by rw [sum_boole, Nat.cast_id]
      rw [← hL, hswap, hR]
    apply Nat.eq_of_mul_eq_mul_left (by linarith : 0 < k)
    have hch : (k + 1) * (2 * k).choose (k + 1) = k * (2 * k).choose k := by
      have := Nat.choose_succ_right_eq (2 * k) k
      have hsub : 2 * k - k = k := by
        have := Nat.add_sub_cancel k k
        rw [show k + k = 2 * k by ring] at this; exact this
      rw [hsub] at this; linarith
    calc
      k * ((k + 1) * C.card) = (k + 1) * (C.card * k) := by ring
      _ = (k + 1) * (2 * k).choose (k + 1) := by rw [hdouble]
      _ = k * (2 * k).choose k := hch
  | succ r ih =>
    intro hr T hT
    let As := univ.filter fun A : Finset (Fin (2 * k)) => A.card = k + 1 ∧ T ⊆ A
    have hR : ∑ A ∈ As, (C.filter fun s => s.val ⊂ A).card =
        (2 * k - (r + 1)).choose (k - r) := by
      have hper : ∀ A ∈ As, (C.filter fun s => s.val ⊂ A).card = 1 :=
        fun A hA => hC A (mem_filter.mp hA).2.1
      rw [Finset.sum_congr rfl hper, sum_const, smul_eq_mul, mul_one]
      have hle : r + 1 ≤ k + 1 := by linarith [Nat.sub_add_cancel (show 1 ≤ k by linarith)]
      rw [card_supersets_containing_of_le hT hle]
      have hsub : k + 1 - (r + 1) = k - r := Nat.succ_sub_succ k r
      rw [hsub]
    have hswap : ∑ s ∈ C, (As.filter fun A => s.val ⊂ A).card =
        ∑ A ∈ As, (C.filter fun s => s.val ⊂ A).card := by
      calc
        ∑ s ∈ C, (As.filter fun A => s.val ⊂ A).card
          = ∑ s ∈ C, ∑ A ∈ As, if s.val ⊂ A then 1 else 0 :=
            Finset.sum_congr rfl fun s _ => by rw [sum_boole, Nat.cast_id]
        _ = ∑ A ∈ As, ∑ s ∈ C, if s.val ⊂ A then 1 else 0 := Finset.sum_comm
        _ = ∑ A ∈ As, (C.filter fun s => s.val ⊂ A).card :=
            Finset.sum_congr rfl fun A _ => by rw [sum_boole, Nat.cast_id]
    let Csub := C.filter fun s => T ⊆ s.val
    let Cnot := C.filter fun s => ¬ T ⊆ s.val
    have hL_split : ∑ s ∈ C, (As.filter fun A => s.val ⊂ A).card =
        (∑ s ∈ Csub, (As.filter fun A => s.val ⊂ A).card) +
          ∑ s ∈ Cnot, (As.filter fun A => s.val ⊂ A).card :=
      (Finset.sum_filter_add_sum_filter_not C (fun s => T ⊆ s.val) _).symm
    have hL_sub : ∑ s ∈ Csub, (As.filter fun A => s.val ⊂ A).card = Csub.card * k := by
      have hper : ∀ s ∈ Csub, (As.filter fun A => s.val ⊂ A).card = k := by
        intro s hs
        have hTs : T ⊆ s.val := (mem_filter.mp hs).2
        have hfilt : (As.filter fun A => s.val ⊂ A) =
            univ.filter fun A : Finset (Fin (2 * k)) => A.card = k + 1 ∧ s.val ⊂ A := by
          ext A
          simp only [As, mem_filter, mem_univ, true_and]
          exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hTs.trans h.2.1⟩, h.2⟩⟩
        rw [hfilt, card_k_extensions s.val s.property]
        have := Nat.add_sub_cancel k k
        rw [show k + k = 2 * k by ring] at this; exact this
      rw [Finset.sum_congr rfl hper, sum_const, smul_eq_mul]
    have hL_not : ∑ s ∈ Cnot, (As.filter fun A => s.val ⊂ A).card =
        ∑ x ∈ T, ((C.filter fun s => T.erase x ⊆ s.val).card - Csub.card) := by
      have hper_s : ∀ s ∈ Cnot, (As.filter fun A => s.val ⊂ A).card =
          ∑ x ∈ T, if T.erase x ⊆ s.val ∧ x ∉ s.val then 1 else 0 := by
        intro s hs
        have hnotT : ¬ T ⊆ s.val := (mem_filter.mp hs).2
        by_cases hex : ∃ x ∈ T, T.erase x ⊆ s.val ∧ x ∉ s.val
        · obtain ⟨x, hxT, herase, hxns⟩ := hex
          have huniq_A : (As.filter fun A => s.val ⊂ A) = {insert x s.val} := by
            ext A
            simp only [As, mem_filter, mem_univ, true_and, mem_singleton]
            constructor
            · rintro ⟨⟨hAc, hTA⟩, hsA⟩
              have hsub : insert x s.val ⊆ A := insert_subset (hTA hxT) hsA.1
              have hcard : (insert x s.val).card = k + 1 := by
                rw [card_insert_of_notMem hxns, s.property]
              exact (eq_of_subset_of_card_le hsub (by rw [hAc, hcard])).symm
            · rintro rfl
              refine ⟨⟨by rw [card_insert_of_notMem hxns, s.property], ?_⟩, ssubset_insert hxns⟩
              intro y hyT
              by_cases hyx : y = x
              · rw [hyx]; exact mem_insert_self x s.val
              · exact mem_insert_of_mem (herase (mem_erase.mpr ⟨hyx, hyT⟩))
          have huniq_x : (∑ y ∈ T, if T.erase y ⊆ s.val ∧ y ∉ s.val then 1 else 0) = 1 := by
            rw [Finset.sum_eq_single x]
            · exact ite_eq_left_iff.mpr fun h => absurd ⟨herase, hxns⟩ h
            · intro y hyT hyx
              have hyin : y ∈ s.val := herase (mem_erase.mpr ⟨hyx, hyT⟩)
              simp only [hyin, not_true_eq_false, and_false, ↓reduceIte]
            · intro hxnt; exact absurd hxT hxnt
          rw [huniq_A, card_singleton, huniq_x]
        · have hempty : (As.filter fun A => s.val ⊂ A) = ∅ := by
            ext A
            simp only [As, mem_filter, mem_univ, true_and, notMem_empty, iff_false]
            rintro ⟨⟨hAc, hTA⟩, hsA⟩
            obtain ⟨x, hxT, hxns⟩ := not_subset.mp hnotT
            have hsub : insert x s.val ⊆ A := insert_subset (hTA hxT) hsA.1
            have hcard : (insert x s.val).card = k + 1 := by
              rw [card_insert_of_notMem hxns, s.property]
            have hAeq : insert x s.val = A := eq_of_subset_of_card_le hsub (by rw [hAc, hcard])
            apply hex
            refine ⟨x, hxT, ?_, hxns⟩
            intro y hy
            obtain ⟨hyx, hyT⟩ := mem_erase.mp hy
            have hyA : y ∈ insert x s.val := hAeq ▸ hTA hyT
            exact (mem_insert.mp hyA).resolve_left hyx
          have hzero : (∑ y ∈ T, if T.erase y ⊆ s.val ∧ y ∉ s.val then 1 else 0) = 0 := by
            refine Finset.sum_eq_zero fun y hyT => ?_
            have hbad : ¬ (T.erase y ⊆ s.val ∧ y ∉ s.val) := fun h => hex ⟨y, hyT, h⟩
            simp only [hbad, ↓reduceIte]
          rw [hempty, card_empty, hzero]
      rw [Finset.sum_congr rfl hper_s, Finset.sum_comm]
      refine Finset.sum_congr rfl fun x hxT => ?_
      rw [sum_boole, Nat.cast_id]
      have hset : (Cnot.filter fun s => T.erase x ⊆ s.val ∧ x ∉ s.val) =
          (C.filter fun s => T.erase x ⊆ s.val) \ Csub := by
        ext s
        simp only [Cnot, Csub, mem_filter, mem_sdiff]
        constructor
        · rintro ⟨⟨hsC, hnotT⟩, herase, _⟩
          exact ⟨⟨hsC, herase⟩, fun h => hnotT h.2⟩
        · rintro ⟨⟨hsC, herase⟩, hnot⟩
          have hnotT : ¬ T ⊆ s.val := fun hTsub => hnot ⟨hsC, hTsub⟩
          have hxns : x ∉ s.val := fun hxs => hnotT fun y hyT => by
            by_cases hyx : y = x
            · subst hyx; exact hxs
            · exact herase (mem_erase.mpr ⟨hyx, hyT⟩)
          exact ⟨⟨hsC, hnotT⟩, herase, hxns⟩
      have hsub_C : Csub ⊆ C.filter fun s => T.erase x ⊆ s.val := fun s hs => by
        obtain ⟨hsC, hTs⟩ := mem_filter.mp hs
        exact mem_filter.mpr ⟨hsC, (erase_subset x T).trans hTs⟩
      rw [hset, card_sdiff_of_subset hsub_C]
    have htot : Csub.card * k + ∑ x ∈ T, ((C.filter fun s => T.erase x ⊆ s.val).card - Csub.card) =
        (2 * k - (r + 1)).choose (k - r) := by
      rw [← hL_sub, ← hL_not, ← hL_split, hswap, hR]
    have hih_sum : (k + 1) * ∑ x ∈ T, ((C.filter fun s => T.erase x ⊆ s.val).card - Csub.card) +
        (r + 1) * ((k + 1) * Csub.card) = (r + 1) * (2 * k - r).choose (k - r) := by
      have hper : ∀ x ∈ T, (k + 1) * ((C.filter fun s => T.erase x ⊆ s.val).card - Csub.card) +
          (k + 1) * Csub.card = (2 * k - r).choose (k - r) := by
        intro x hxT
        have hsub_C : Csub ⊆ C.filter fun s => T.erase x ⊆ s.val := fun s hs =>
          mem_filter.mpr ⟨(mem_filter.mp hs).1, (erase_subset x T).trans (mem_filter.mp hs).2⟩
        have hle : Csub.card ≤ (C.filter fun s => T.erase x ⊆ s.val).card := card_le_card hsub_C
        rw [← mul_add, Nat.sub_add_cancel hle]
        exact ih (le_trans (Nat.le_succ r) hr) (T.erase x) (by rw [card_erase_of_mem hxT, hT]; simp)
      calc
        (k + 1) * ∑ x ∈ T, ((C.filter fun s => T.erase x ⊆ s.val).card - Csub.card) +
            (r + 1) * ((k + 1) * Csub.card)
          = (∑ x ∈ T, (k + 1) * ((C.filter fun s => T.erase x ⊆ s.val).card - Csub.card)) +
              ∑ _x ∈ T, (k + 1) * Csub.card := by
            rw [Finset.mul_sum, sum_const, hT, smul_eq_mul]
        _ = ∑ x ∈ T, ((k + 1) * ((C.filter fun s => T.erase x ⊆ s.val).card - Csub.card) +
              (k + 1) * Csub.card) := (Finset.sum_add_distrib).symm
        _ = ∑ _x ∈ T, (2 * k - r).choose (k - r) := Finset.sum_congr rfl hper
        _ = (r + 1) * (2 * k - r).choose (k - r) := by rw [sum_const, hT, smul_eq_mul]
    have hmul : (k + 1) * (Csub.card * k) +
        (k + 1) * ∑ x ∈ T, ((C.filter fun s => T.erase x ⊆ s.val).card - Csub.card) =
        (k + 1) * (2 * k - (r + 1)).choose (k - r) := by
      rw [← mul_add, htot]
    have hpos : 0 < k - (r + 1) := by
      have : r + 1 ≤ k - 1 := hr
      have h1 : k - 1 + 1 = k := Nat.sub_add_cancel (by linarith)
      have h2 : r + 1 ≤ k := by linarith
      linarith [Nat.sub_add_cancel h2]
    have hstep := choose_step_identity hr
    have hbal : (k - (r + 1)) * ((k + 1) * Csub.card) + (r + 1) * (2 * k - r).choose (k - r) =
        (k + 1) * (2 * k - (r + 1)).choose (k - r) := by
      have hkr : (k - (r + 1)) + (r + 1) = k :=
        Nat.sub_add_cancel (by linarith [Nat.sub_add_cancel (show 1 ≤ k by linarith)])
      have h1 : (k - (r + 1)) * ((k + 1) * Csub.card) + (r + 1) * ((k + 1) * Csub.card) =
          (k + 1) * (Csub.card * k) := by
        calc
          (k - (r + 1)) * ((k + 1) * Csub.card) + (r + 1) * ((k + 1) * Csub.card)
            = ((k - (r + 1)) + (r + 1)) * ((k + 1) * Csub.card) := by ring
          _ = k * ((k + 1) * Csub.card) := by rw [hkr]
          _ = (k + 1) * (Csub.card * k) := by ring
      linarith
    apply Nat.eq_of_mul_eq_mul_left hpos
    linarith

private lemma prime_dvd_finset_prod {p : ℕ} (hp : p.Prime) {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → ℕ) (h : p ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, p ∣ f i := by
  induction s using Finset.induction with
  | empty =>
    rw [prod_empty] at h
    exact absurd (Nat.le_of_dvd (by norm_num) h) (not_le_of_gt hp.one_lt)
  | @insert a s ha ih =>
    rw [prod_insert ha] at h
    rcases hp.dvd_mul.mp h with h1 | h2
    · exact ⟨a, mem_insert_self a s, h1⟩
    · obtain ⟨i, his, hi⟩ := ih h2
      exact ⟨i, mem_insert_of_mem his, hi⟩

private lemma not_dvd_choose_add_prime {k p : ℕ} (hp : p.Prime) (hdvd : p ∣ k + 1) :
    ¬ (k + 1 ∣ (k + p).choose p) := by
  rintro ⟨q, hq⟩
  have hdesc : (k + p).descFactorial p = p.factorial * (k + p).choose p :=
    Nat.descFactorial_eq_factorial_mul_choose (k + p) p
  have hprod : (k + p).descFactorial p = ∏ i ∈ Finset.range p, (k + 1 + i) := by
    have haux : ∀ m n : ℕ, (n + m).descFactorial m = ∏ i ∈ Finset.range m, (n + 1 + i) := by
      intro m; induction m with
      | zero => intro n; simp
      | succ m ih =>
        intro n
        rw [show n + (m + 1) = (n + m) + 1 by ring, Nat.succ_descFactorial_succ, ih n,
          Finset.prod_range_succ, mul_comm]
        congr 1; ring
    exact haux p k
  have hsplit : ∏ i ∈ Finset.range p, (k + 1 + i) =
      (k + 1) * ∏ i ∈ Finset.Ico 1 p, (k + 1 + i) := by
    have hr : Finset.range p = insert 0 (Finset.Ico 1 p) := by
      ext i
      simp only [mem_range, mem_insert, mem_Ico]
      constructor
      · intro hi
        by_cases h0 : i = 0
        · exact Or.inl h0
        · exact Or.inr ⟨Nat.pos_of_ne_zero h0, hi⟩
      · rintro (rfl | ⟨_, hi⟩)
        · exact hp.pos
        · exact hi
    rw [hr, prod_insert (by simp)]
  have heq : (k + 1) * (p.factorial * q) = (k + 1) * ∏ i ∈ Finset.Ico 1 p, (k + 1 + i) := by
    calc
      (k + 1) * (p.factorial * q) = p.factorial * ((k + 1) * q) := by ring
      _ = p.factorial * (k + p).choose p := by rw [← hq]
      _ = (k + p).descFactorial p := hdesc.symm
      _ = ∏ i ∈ Finset.range p, (k + 1 + i) := hprod
      _ = (k + 1) * ∏ i ∈ Finset.Ico 1 p, (k + 1 + i) := hsplit
  have hcancel : p.factorial * q = ∏ i ∈ Finset.Ico 1 p, (k + 1 + i) :=
    Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k) heq
  have hpdvd : p ∣ ∏ i ∈ Finset.Ico 1 p, (k + 1 + i) := by
    rw [← hcancel]
    exact dvd_mul_of_dvd_left (Nat.dvd_factorial hp.pos (le_refl p)) q
  obtain ⟨i, hi, hpi⟩ := prime_dvd_finset_prod hp _ _ hpdvd
  have hpi' : p ∣ i := (Nat.dvd_add_right hdvd).mp hpi
  obtain ⟨hi1, hip⟩ := mem_Ico.mp hi
  exact not_le_of_gt hip (Nat.le_of_dvd hi1 hpi')

private lemma property_exists_exact_hit_class {k : ℕ} (h : Property k) :
    ∃ C : Finset {s : Finset (Fin (2 * k)) // s.card = k},
      ∀ A : Finset (Fin (2 * k)), A.card = k + 1 → (C.filter fun s => s.val ⊂ A).card = 1 := by
  obtain ⟨c, hc⟩ := h
  refine ⟨univ.filter fun s => c s = 0, fun A hA => ?_⟩
  let S := univ.filter fun s : {s : Finset (Fin (2 * k)) // s.card = k} => s.val ⊂ A
  have hcard_eq : (S.image c).card = S.card := by
    rw [hc A hA, card_univ, Fintype.card_fin, card_sub_subsets A hA]
  have hinj : Set.InjOn c (S : Set _) := Finset.injOn_of_card_image_eq hcard_eq
  have h0 : (0 : Fin (k + 1)) ∈ S.image c := by rw [hc A hA]; exact mem_univ 0
  obtain ⟨s₀, hs₀S, hcs₀⟩ := mem_image.mp h0
  have hsing : ((univ.filter fun s => c s = 0).filter fun s => s.val ⊂ A) = {s₀} := by
    ext s
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨hcs, hsA⟩
      exact hinj (mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, hsA⟩)) (mem_coe.mpr hs₀S) (hcs.trans hcs₀.symm)
    · rintro rfl
      exact ⟨hcs₀, (mem_filter.mp hs₀S).2⟩
  rw [hsing, card_singleton]

private lemma exists_fin_subset_card (n r : ℕ) (hr : r ≤ n) :
    ∃ T : Finset (Fin n), T.card = r := by
  refine ⟨univ.filter fun x : Fin n => x.val < r, ?_⟩
  have hbij : (univ.filter fun x : Fin n => x.val < r).card = (Finset.range r).card := by
    refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
    · intro x hx; exact mem_range.mpr (mem_filter.mp hx).2
    · intro x _ y _ hxy; exact Fin.ext hxy
    · intro m hm
      have hm' := mem_range.mp hm
      exact ⟨⟨m, lt_of_lt_of_le hm' hr⟩, mem_filter.mpr ⟨mem_univ _, hm'⟩, rfl⟩
  rw [hbij, card_range]

/-- **Ma–Tang (2025):** For every `k > 2` with `k + 1` composite, `k + 1 < χ(J(2k, k))`.
Exact upstream target `Erdos835.johnson_chromaticNumber_composite`. -/
theorem johnson_chromaticNumber_composite (k : ℕ) (hk : 2 < k) (h : Composite (k + 1)) :
    ((k + 1 : ℕ) : ℕ∞) < (johnson (2 * k) k).chromaticNumber := by
  have hge := johnson_chromaticNumber_ge k (by linarith)
  refine lt_of_le_of_ne hge ?_
  intro heq
  have heq' : (johnson (2 * k) k).chromaticNumber = (k + 1 : ℕ∞) :=
    heq.symm.trans (Nat.cast_succ k)
  obtain ⟨C, hC⟩ := property_exists_exact_hit_class ((property_iff_chromaticNumber k (by linarith)).mp heq')
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd (ne_of_gt h.1)
  have hp_lt : p < k + 1 := lt_of_le_of_ne (Nat.le_of_dvd (Nat.succ_pos k) hpdvd) fun hpeq =>
    h.2 (hpeq ▸ hp)
  have hp_le_k : p ≤ k := Nat.le_of_lt_succ hp_lt
  obtain ⟨r, hr_eq⟩ : ∃ r : ℕ, r = k - p := ⟨k - p, rfl⟩
  have hr_le : r ≤ k - 1 := by
    have hp2 : 2 ≤ p := hp.two_le
    rw [hr_eq]
    linarith [Nat.sub_add_cancel hp_le_k, Nat.sub_add_cancel (show 1 ≤ k by linarith)]
  obtain ⟨T, hT⟩ := exists_fin_subset_card (2 * k) r (by rw [hr_eq]; linarith [Nat.sub_le k p])
  have hdiv := exact_hit_subset_count hk C hC r hr_le T hT
  have h2kr : 2 * k - r = k + p := by
    rw [hr_eq]
    have := Nat.sub_add_cancel hp_le_k
    have hle : k - p ≤ 2 * k := by linarith
    linarith [Nat.sub_add_cancel hle]
  have hkr : k - r = p := by
    rw [hr_eq]
    have := Nat.sub_add_cancel hp_le_k
    have hle : k - p ≤ k := Nat.sub_le k p
    linarith [Nat.sub_add_cancel hle]
  rw [h2kr, hkr] at hdiv
  exact not_dvd_choose_add_prime hp hpdvd ⟨_, hdiv.symm⟩

/-- Every odd `k > 2` satisfies `k + 1 < χ(J(2k, k))`.
Exact upstream target `Erdos835.johnson_chromaticNumber_odd`. -/
theorem johnson_chromaticNumber_odd (k : ℕ) (hk : 2 < k) (h : Odd k) :
    ((k + 1 : ℕ) : ℕ∞) < (johnson (2 * k) k).chromaticNumber := by
  refine johnson_chromaticNumber_composite k hk ⟨by linarith, ?_⟩
  obtain ⟨m, rfl⟩ := h
  intro hpr
  have h2 : 2 ∣ 2 * m + 1 + 1 := ⟨m + 1, by ring⟩
  rcases (Nat.dvd_prime hpr).mp h2 with h1 | h2eq
  · norm_num at h1
  · linarith

/-- Explicit `k = 9` case: `9 + 1 < χ(J(18, 9))`.
Exact upstream target `Erdos835.johnsonGraph_18_9_chromaticNumber`. -/
theorem johnsonGraph_18_9_chromaticNumber :
    ((9 + 1 : ℕ) : ℕ∞) < (johnson 18 9).chromaticNumber :=
  johnson_chromaticNumber_odd 9 (by norm_num) ⟨4, by norm_num⟩

end PegBoard146_Erdos835JohnsonChromatic

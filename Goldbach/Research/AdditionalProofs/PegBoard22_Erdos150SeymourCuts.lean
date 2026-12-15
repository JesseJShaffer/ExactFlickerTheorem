import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Peg Board Point #22 — Erdős Problem 150 (Seymour Minimal Cuts Lower Bound)

Unconditional pure-discrete Lean 4.36 proof of `Erdos150.erdos_150.variants.seymour`
from `FormalConjectures/ErdosProblems/150.lean`:

  `theorem erdos_150.variants.seymour (m : ℕ) : 3 ^ m ≤ maxMinimalCuts (3 * m + 2)`

Construction (Seymour): On `Fin (3 * m + 2)`, take terminals `s = 0` and `t = 1` joined
by `m` internally disjoint paths of length `4`, namely
`s — (3*i + 2) — (3*i + 3) — (3*i + 4) — t` for `i : Fin m`.
Choosing one interior vertex from each path yields `3 ^ m` distinct minimal cuts.
-/

namespace Erdos150

/-- A *minimal cut* of a graph `G` is a minimal set `T` of vertices whose removal disconnects
`G`, that is, `G - T` fails to be preconnected while `G - S` is preconnected for every `S ⊂ T`. -/
def IsMinimalCut {V : Type*} (G : SimpleGraph V) (T : Set V) : Prop :=
  ¬ (G.induce Tᶜ).Preconnected ∧ ∀ S ⊂ T, (G.induce Sᶜ).Preconnected

/-- The maximum number $c(n)$ of minimal cuts a graph on $n$ vertices can have. -/
noncomputable def maxMinimalCuts (n : ℕ) : ℕ :=
  sSup {k | ∃ G : SimpleGraph (Fin n), {T : Set (Fin n) | IsMinimalCut G T}.ncard = k}

section SeymourConstruction

private def sVert (m : ℕ) : Fin (3 * m + 2) :=
  ⟨0, Nat.succ_pos (3 * m + 1)⟩

private def tVert (m : ℕ) : Fin (3 * m + 2) :=
  ⟨1, Nat.succ_lt_succ (Nat.succ_pos (3 * m))⟩

private lemma pathVert_lt (m : ℕ) (i : Fin m) (j : Fin 3) :
    3 * i.1 + 2 + j.1 < 3 * m + 2 := by
  have hi : i.1 + 1 ≤ m := i.2
  have hj : j.1 ≤ 2 := Nat.le_of_lt_succ j.2
  have h1 : 3 * i.1 + 3 ≤ 3 * m := by
    calc 3 * i.1 + 3 = 3 * (i.1 + 1) := by ring
      _ ≤ 3 * m := Nat.mul_le_mul_left 3 hi
  have h2 : 3 * i.1 + 2 + j.1 ≤ 3 * i.1 + 4 := by
    calc 3 * i.1 + 2 + j.1 ≤ 3 * i.1 + 2 + 2 := Nat.add_le_add_left hj _
      _ = 3 * i.1 + 4 := by ring
  calc 3 * i.1 + 2 + j.1 ≤ 3 * i.1 + 4 := h2
    _ = (3 * i.1 + 3) + 1 := by ring
    _ ≤ 3 * m + 1 := Nat.add_le_add_right h1 1
    _ < 3 * m + 2 := Nat.lt_succ_self (3 * m + 1)

private def pathVert (m : ℕ) (i : Fin m) (j : Fin 3) : Fin (3 * m + 2) :=
  ⟨3 * i.1 + 2 + j.1, pathVert_lt m i j⟩

private lemma sVert_ne_tVert (m : ℕ) : sVert m ≠ tVert m := by
  intro h
  have hv : (0 : ℕ) = 1 := congrArg Fin.val h
  exact Nat.zero_ne_one hv

private lemma sVert_ne_pathVert (m : ℕ) (i : Fin m) (j : Fin 3) :
    sVert m ≠ pathVert m i j := by
  intro h
  have hv : 0 = 3 * i.1 + 2 + j.1 := congrArg Fin.val h
  have hpos : 0 < 3 * i.1 + 2 + j.1 := by
    calc 0 < 2 := Nat.succ_pos 1
      _ ≤ 3 * i.1 + 2 := Nat.le_add_left 2 (3 * i.1)
      _ ≤ 3 * i.1 + 2 + j.1 := Nat.le_add_right _ j.1
  rw [← hv] at hpos
  exact Nat.lt_irrefl 0 hpos

private lemma tVert_ne_pathVert (m : ℕ) (i : Fin m) (j : Fin 3) :
    tVert m ≠ pathVert m i j := by
  intro h
  have hv : 1 = 3 * i.1 + 2 + j.1 := congrArg Fin.val h
  have hgt : 1 < 3 * i.1 + 2 + j.1 := by
    calc 1 < 2 := Nat.lt_succ_self 1
      _ ≤ 3 * i.1 + 2 := Nat.le_add_left 2 (3 * i.1)
      _ ≤ 3 * i.1 + 2 + j.1 := Nat.le_add_right _ j.1
  rw [← hv] at hgt
  exact Nat.lt_irrefl 1 hgt

private lemma pathVert_inj (m : ℕ) {i₁ i₂ : Fin m} {j₁ j₂ : Fin 3}
    (h : pathVert m i₁ j₁ = pathVert m i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have hv : 3 * i₁.1 + 2 + j₁.1 = 3 * i₂.1 + 2 + j₂.1 := congrArg Fin.val h
  have hsub : 3 * i₁.1 + j₁.1 = 3 * i₂.1 + j₂.1 := by
    have h' : (3 * i₁.1 + j₁.1) + 2 = (3 * i₂.1 + j₂.1) + 2 := by
      calc (3 * i₁.1 + j₁.1) + 2 = 3 * i₁.1 + 2 + j₁.1 := by ring
        _ = 3 * i₂.1 + 2 + j₂.1 := hv
        _ = (3 * i₂.1 + j₂.1) + 2 := by ring
    exact Nat.add_right_cancel h'
  have hmod : j₁.1 = j₂.1 := by
    have h1 : (3 * i₁.1 + j₁.1) % 3 = (3 * i₂.1 + j₂.1) % 3 := congrArg (· % 3) hsub
    rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt j₁.2, Nat.mod_eq_of_lt j₂.2] at h1
    exact h1
  have hdiv : i₁.1 = i₂.1 := by
    have h2 : (3 * i₁.1 + j₁.1) / 3 = (3 * i₂.1 + j₂.1) / 3 := congrArg (· / 3) hsub
    rw [Nat.mul_add_div (Nat.succ_pos 2), Nat.mul_add_div (Nat.succ_pos 2),
      Nat.div_eq_of_lt j₁.2, Nat.div_eq_of_lt j₂.2, Nat.add_zero, Nat.add_zero] at h2
    exact h2
  exact ⟨Fin.ext hdiv, Fin.ext hmod⟩

private lemma vertex_decomp (m : ℕ) (x : Fin (3 * m + 2)) :
    x = sVert m ∨ x = tVert m ∨ ∃ (i : Fin m) (j : Fin 3), x = pathVert m i j := by
  cases hx : x.1 with
  | zero =>
    left
    exact Fin.ext hx
  | succ n =>
    cases hn : n with
    | zero =>
      right; left
      exact Fin.ext (by rw [hx, hn]; rfl)
    | succ k =>
      right; right
      have hk : k + 2 = x.1 := by rw [hx, hn]
      have hk_lt : k < 3 * m := by
        have hlt : k + 2 < 3 * m + 2 := by rw [hk]; exact x.2
        exact Nat.lt_of_add_lt_add_right hlt
      have hi_lt : k / 3 < m := Nat.div_lt_of_lt_mul hk_lt
      have hj_lt : k % 3 < 3 := Nat.mod_lt k (Nat.succ_pos 2)
      refine ⟨⟨k / 3, hi_lt⟩, ⟨k % 3, hj_lt⟩, Fin.ext ?_⟩
      change x.1 = 3 * (k / 3) + 2 + k % 3
      have hdm : 3 * (k / 3) + k % 3 = k := Nat.div_add_mod k 3
      calc x.1 = k + 2 := hk.symm
        _ = (3 * (k / 3) + k % 3) + 2 := by rw [hdm]
        _ = 3 * (k / 3) + 2 + k % 3 := by ring

private def seymourStep (m : ℕ) (x y : Fin (3 * m + 2)) : Prop :=
  ∃ i : Fin m,
    (x = sVert m ∧ y = pathVert m i 0) ∨
    (x = pathVert m i 0 ∧ y = pathVert m i 1) ∨
    (x = pathVert m i 1 ∧ y = pathVert m i 2) ∨
    (x = pathVert m i 2 ∧ y = tVert m)

private lemma seymourStep_ne (m : ℕ) {x y : Fin (3 * m + 2)} (h : seymourStep m x y) :
    x ≠ y := by
  rcases h with ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact sVert_ne_pathVert m i 0
  · intro hEq
    have h01 : (0 : Fin 3) = 1 := (pathVert_inj m hEq).2
    exact Nat.zero_ne_one (congrArg Fin.val h01)
  · intro hEq
    have h12 : (1 : Fin 3) = 2 := (pathVert_inj m hEq).2
    exact Nat.zero_ne_one (Nat.succ.inj (congrArg Fin.val h12))
  · exact (tVert_ne_pathVert m i 2).symm

private def seymourGraph (m : ℕ) : SimpleGraph (Fin (3 * m + 2)) where
  Adj x y := seymourStep m x y ∨ seymourStep m y x
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by
    rcases h with h | h
    · exact seymourStep_ne m h rfl
    · exact seymourStep_ne m h rfl⟩

private def cutSet (m : ℕ) (f : Fin m → Fin 3) : Set (Fin (3 * m + 2)) :=
  Set.range (fun i : Fin m => pathVert m i (f i))

private lemma sVert_not_mem_cutSet (m : ℕ) (f : Fin m → Fin 3) :
    sVert m ∉ cutSet m f := by
  rintro ⟨i, hi⟩
  exact sVert_ne_pathVert m i (f i) hi.symm

private lemma tVert_not_mem_cutSet (m : ℕ) (f : Fin m → Fin 3) :
    tVert m ∉ cutSet m f := by
  rintro ⟨i, hi⟩
  exact tVert_ne_pathVert m i (f i) hi.symm

private lemma pathVert_mem_cutSet_iff (m : ℕ) (f : Fin m → Fin 3) (i : Fin m) (j : Fin 3) :
    pathVert m i j ∈ cutSet m f ↔ j = f i := by
  constructor
  · rintro ⟨i', hi'⟩
    obtain ⟨rfl, hj⟩ := pathVert_inj m hi'
    exact hj.symm
  · rintro rfl
    exact ⟨i, rfl⟩

private lemma cutSet_injective (m : ℕ) : Function.Injective (cutSet m) := by
  intro f g hfg
  funext i
  have hmem : pathVert m i (f i) ∈ cutSet m g := by
    rw [← hfg]
    exact ⟨i, rfl⟩
  exact (pathVert_mem_cutSet_iff m g i (f i)).mp hmem

private def onSSide (m : ℕ) (f : Fin m → Fin 3) (x : Fin (3 * m + 2)) : Prop :=
  x = sVert m ∨ ∃ (i : Fin m) (j : Fin 3), x = pathVert m i j ∧ j < f i

private lemma onSSide_sVert (m : ℕ) (f : Fin m → Fin 3) : onSSide m f (sVert m) :=
  Or.inl rfl

private lemma not_onSSide_tVert (m : ℕ) (f : Fin m → Fin 3) : ¬ onSSide m f (tVert m) := by
  rintro (h | ⟨i, j, h, -⟩)
  · exact sVert_ne_tVert m h.symm
  · exact tVert_ne_pathVert m i j h

private lemma onSSide_pathVert_iff (m : ℕ) (f : Fin m → Fin 3) (i : Fin m) (j : Fin 3) :
    onSSide m f (pathVert m i j) ↔ j < f i := by
  constructor
  · rintro (h | ⟨i', j', h, hlt⟩)
    · exact False.elim (sVert_ne_pathVert m i j h.symm)
    · obtain ⟨rfl, rfl⟩ := pathVert_inj m h
      exact hlt
  · intro hlt
    exact Or.inr ⟨i, j, rfl, hlt⟩

private lemma fin3_ne_zero_ne_one_eq_two {a : Fin 3} (h0 : a ≠ 0) (h1 : a ≠ 1) : a = 2 := by
  fin_cases a
  · exact False.elim (h0 rfl)
  · exact False.elim (h1 rfl)
  · rfl

private lemma fin3_ne_one_ne_two_eq_zero {a : Fin 3} (h1 : a ≠ 1) (h2 : a ≠ 2) : a = 0 := by
  fin_cases a
  · rfl
  · exact False.elim (h1 rfl)
  · exact False.elim (h2 rfl)

private lemma onSSide_iff_of_seymourStep (m : ℕ) (f : Fin m → Fin 3)
    {x y : Fin (3 * m + 2)} (hx : x ∉ cutSet m f) (hy : y ∉ cutSet m f)
    (hstep : seymourStep m x y) :
    onSSide m f x ↔ onSSide m f y := by
  rcases hstep with ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · have hne0 : (0 : Fin 3) ≠ f i := fun h => hy ((pathVert_mem_cutSet_iff m f i 0).mpr h)
    have hpos : (0 : Fin 3) < f i := lt_of_le_of_ne (Fin.zero_le (f i)) hne0
    rw [onSSide_pathVert_iff]
    exact ⟨fun _ => hpos, fun _ => onSSide_sVert m f⟩
  · have hne0 : f i ≠ 0 := fun h => hx ((pathVert_mem_cutSet_iff m f i 0).mpr h.symm)
    have hne1 : f i ≠ 1 := fun h => hy ((pathVert_mem_cutSet_iff m f i 1).mpr h.symm)
    have hf2 : f i = 2 := fin3_ne_zero_ne_one_eq_two hne0 hne1
    rw [onSSide_pathVert_iff, onSSide_pathVert_iff, hf2]
    exact ⟨fun _ => Nat.lt_succ_self 1, fun _ => Nat.succ_pos 1⟩
  · have hne1 : f i ≠ 1 := fun h => hx ((pathVert_mem_cutSet_iff m f i 1).mpr h.symm)
    have hne2 : f i ≠ 2 := fun h => hy ((pathVert_mem_cutSet_iff m f i 2).mpr h.symm)
    have hf0 : f i = 0 := fin3_ne_one_ne_two_eq_zero hne1 hne2
    rw [onSSide_pathVert_iff, onSSide_pathVert_iff, hf0]
    exact ⟨fun h => False.elim (Nat.not_lt_zero 1 h), fun h => False.elim (Nat.not_lt_zero 2 h)⟩
  · rw [onSSide_pathVert_iff]
    have hnot2 : ¬ ((2 : Fin 3) < f i) := by
      intro hlt
      exact Nat.not_lt_of_ge (Nat.le_of_lt_succ (f i).2) hlt
    exact ⟨fun h => False.elim (hnot2 h), fun h => False.elim (not_onSSide_tVert m f h)⟩

private lemma onSSide_iff_of_induce_adj (m : ℕ) (f : Fin m → Fin 3)
    {u v : ↑((cutSet m f)ᶜ)} (hadj : ((seymourGraph m).induce (cutSet m f)ᶜ).Adj u v) :
    onSSide m f u.1 ↔ onSSide m f v.1 := by
  rcases hadj with hstep | hstep
  · exact onSSide_iff_of_seymourStep m f u.2 v.2 hstep
  · exact (onSSide_iff_of_seymourStep m f v.2 u.2 hstep).symm

private lemma onSSide_iff_of_walk (m : ℕ) (f : Fin m → Fin 3)
    {u v : ↑((cutSet m f)ᶜ)} (w : ((seymourGraph m).induce (cutSet m f)ᶜ).Walk u v) :
    onSSide m f u.1 ↔ onSSide m f v.1 := by
  induction w with
  | nil => exact Iff.rfl
  | cons hadj _ ih => exact (onSSide_iff_of_induce_adj m f hadj).trans ih

private lemma cutSet_disconnects (m : ℕ) (f : Fin m → Fin 3) :
    ¬ ((seymourGraph m).induce (cutSet m f)ᶜ).Preconnected := by
  intro hpre
  let u : ↑((cutSet m f)ᶜ) := ⟨sVert m, sVert_not_mem_cutSet m f⟩
  let v : ↑((cutSet m f)ᶜ) := ⟨tVert m, tVert_not_mem_cutSet m f⟩
  obtain ⟨w⟩ := hpre u v
  have hiff := onSSide_iff_of_walk m f w
  exact not_onSSide_tVert m f (hiff.mp (onSSide_sVert m f))

private lemma adj_of_step {m : ℕ} {S : Set (Fin (3 * m + 2))} {u v : ↑(Sᶜ)}
    (hstep : seymourStep m u.1 v.1) :
    ((seymourGraph m).induce Sᶜ).Adj u v :=
  Or.inl hstep

private lemma cutSet_minimal_preconnected (m : ℕ) (f : Fin m → Fin 3)
    {S : Set (Fin (3 * m + 2))} (hS : S ⊂ cutSet m f) :
    ((seymourGraph m).induce Sᶜ).Preconnected := by
  obtain ⟨hSsub, hSnot⟩ := hS
  have hex : ∃ w ∈ cutSet m f, w ∉ S := by
    by_contra hnone
    apply hSnot
    intro w hw
    by_contra hwS
    exact hnone ⟨w, hw, hwS⟩
  obtain ⟨w, ⟨i₀, rfl⟩, hwS⟩ := hex
  have hsMem : sVert m ∈ Sᶜ := fun hs => sVert_not_mem_cutSet m f (hSsub hs)
  have htMem : tVert m ∈ Sᶜ := fun ht => tVert_not_mem_cutSet m f (hSsub ht)
  have hpath0_mem : ∀ j : Fin 3, pathVert m i₀ j ∈ Sᶜ := by
    intro j hjS
    by_cases hj : j = f i₀
    · rw [hj] at hjS
      exact hwS hjS
    · exact hj ((pathVert_mem_cutSet_iff m f i₀ j).mp (hSsub hjS))
  let H := (seymourGraph m).induce Sᶜ
  let s' : ↑(Sᶜ) := ⟨sVert m, hsMem⟩
  let t' : ↑(Sᶜ) := ⟨tVert m, htMem⟩
  let p0 : ↑(Sᶜ) := ⟨pathVert m i₀ 0, hpath0_mem 0⟩
  let p1 : ↑(Sᶜ) := ⟨pathVert m i₀ 1, hpath0_mem 1⟩
  let p2 : ↑(Sᶜ) := ⟨pathVert m i₀ 2, hpath0_mem 2⟩
  have hst : H.Reachable s' t' := by
    have e0 : H.Adj s' p0 := adj_of_step ⟨i₀, Or.inl ⟨rfl, rfl⟩⟩
    have e1 : H.Adj p0 p1 := adj_of_step ⟨i₀, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    have e2 : H.Adj p1 p2 := adj_of_step ⟨i₀, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    have e3 : H.Adj p2 t' := adj_of_step ⟨i₀, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
    exact ((e0.reachable.trans e1.reachable).trans e2.reachable).trans e3.reachable
  have hreach_s : ∀ u : ↑(Sᶜ), H.Reachable u s' := by
    intro u
    rcases vertex_decomp m u.1 with hu | hu | ⟨i, j, hu⟩
    · have hu' : u = s' := Subtype.ext hu
      rw [hu']
    · have hu' : u = t' := Subtype.ext hu
      rw [hu']
      exact hst.symm
    · fin_cases j
      · have e : H.Adj s' u := by
          apply adj_of_step
          exact ⟨i, Or.inl ⟨rfl, hu⟩⟩
        exact e.symm.reachable
      · by_cases hf0 : f i = 0
        · have h2mem : pathVert m i 2 ∈ Sᶜ := by
            intro h2S
            have h20 : (2 : Fin 3) = 0 := by
              rw [← hf0]
              exact (pathVert_mem_cutSet_iff m f i 2).mp (hSsub h2S)
            exact Nat.zero_ne_one (congrArg (· / 2) (congrArg Fin.val h20.symm))
          let q2 : ↑(Sᶜ) := ⟨pathVert m i 2, h2mem⟩
          have e1 : H.Adj u q2 := adj_of_step ⟨i, Or.inr (Or.inr (Or.inl ⟨hu, rfl⟩))⟩
          have e2 : H.Adj q2 t' := adj_of_step ⟨i, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
          exact (e1.reachable.trans e2.reachable).trans hst.symm
        · have h0mem : pathVert m i 0 ∈ Sᶜ := by
            intro h0S
            have h0eq : (0 : Fin 3) = f i := (pathVert_mem_cutSet_iff m f i 0).mp (hSsub h0S)
            exact hf0 h0eq.symm
          let q0 : ↑(Sᶜ) := ⟨pathVert m i 0, h0mem⟩
          have e0 : H.Adj s' q0 := adj_of_step ⟨i, Or.inl ⟨rfl, rfl⟩⟩
          have e1 : H.Adj q0 u := adj_of_step ⟨i, Or.inr (Or.inl ⟨rfl, hu⟩)⟩
          exact (e0.reachable.trans e1.reachable).symm
      · have e : H.Adj u t' := by
          apply adj_of_step
          exact ⟨i, Or.inr (Or.inr (Or.inr ⟨hu, rfl⟩))⟩
        exact e.reachable.trans hst.symm
  intro u v
  exact (hreach_s u).trans (hreach_s v).symm

private lemma isMinimalCut_cutSet (m : ℕ) (f : Fin m → Fin 3) :
    IsMinimalCut (seymourGraph m) (cutSet m f) :=
  ⟨cutSet_disconnects m f, fun _ hS => cutSet_minimal_preconnected m f hS⟩

private lemma bddAbove_minimalCuts (n : ℕ) :
    BddAbove {k | ∃ G : SimpleGraph (Fin n), {T : Set (Fin n) | IsMinimalCut G T}.ncard = k} := by
  refine ⟨(Set.univ : Set (Set (Fin n))).ncard, ?_⟩
  rintro k ⟨G, rfl⟩
  exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite Set.univ)

end SeymourConstruction

/--
Seymour observed that $c(3m+2)\geq 3^m$, as seen by the graph of $m$ independent paths of length
$4$ joining two vertices.
-/
theorem erdos_150.variants.seymour (m : ℕ) : 3 ^ m ≤ maxMinimalCuts (3 * m + 2) := by
  have hsub : Set.range (cutSet m) ⊆ {T : Set (Fin (3 * m + 2)) | IsMinimalCut (seymourGraph m) T} := by
    rintro T ⟨f, rfl⟩
    exact isMinimalCut_cutSet m f
  have hcard_range : (Set.range (cutSet m)).ncard = 3 ^ m := by
    rw [Set.ncard_range_of_injective (cutSet_injective m)]
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hle_graph : 3 ^ m ≤ {T : Set (Fin (3 * m + 2)) | IsMinimalCut (seymourGraph m) T}.ncard := by
    rw [← hcard_range]
    exact Set.ncard_le_ncard hsub (Set.toFinite _)
  have hmem : {T : Set (Fin (3 * m + 2)) | IsMinimalCut (seymourGraph m) T}.ncard ∈
      {k | ∃ G : SimpleGraph (Fin (3 * m + 2)), {T : Set (Fin (3 * m + 2)) | IsMinimalCut G T}.ncard = k} :=
    ⟨seymourGraph m, rfl⟩
  exact hle_graph.trans (le_csSup (bddAbove_minimalCuts (3 * m + 2)) hmem)

end Erdos150

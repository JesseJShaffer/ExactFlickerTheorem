import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Order.Lattice.Nat

set_option autoImplicit false

/-!
# Peg Board Point #96 — Erdős Problem 150 (Disproof of Erdős–Nešetřil `c(3m + 2) = 3^m`)

Unconditional pure-discrete Lean 4.36 proof of `Erdos150.erdos_150.variants.erdos_nesetril` from
`FormalConjectures/ErdosProblems/150.lean`:

  `theorem erdos_150.variants.erdos_nesetril : ¬ ∀ m : ℕ, maxMinimalCuts (3 * m + 2) = 3 ^ m`

Proof:
1. Specialize to `m = 1` (`3 * 1 + 2 = 5`, `3 ^ 1 = 3`).
2. Consider the 5-cycle `C₅ : SimpleGraph (Fin 5)` with edges `u + 1 = v ∨ v + 1 = u`.
3. `{0, 2}` is a minimal cut of `C₅`: removing `{0, 2}` isolates vertex `1` from vertex `3`, while
   removing any proper subset `S ⊂ {0, 2}` omits either `0` (yielding the spanning path
   `1 — 0 — 4 — 3` plus `2 — 1` if `2 ∉ S`) or `2` (yielding `1 — 2 — 3 — 4` plus `0 — 1` if
   `0 ∉ S`).
4. Rotational translations `u ↦ u + k` (`k : Fin 5`) are automorphisms of `C₅`, producing `5`
   pairwise distinct minimal cuts `{k, k + 2}`.
5. Hence `5 ≤ {T | IsMinimalCut C₅ T}.ncard ≤ maxMinimalCuts 5`, contradicting `maxMinimalCuts 5 = 3`.
-/

namespace Erdos150

/-- A *minimal cut* of a graph `G` is a minimal set `T` of vertices whose removal disconnects
`G`, that is, `G - T` fails to be preconnected while `G - S` is preconnected for every `S ⊂ T`. -/
def IsMinimalCut {V : Type*} (G : SimpleGraph V) (T : Set V) : Prop :=
  ¬ (G.induce Tᶜ).Preconnected ∧ ∀ S ⊂ T, (G.induce Sᶜ).Preconnected

/-- The maximum number $c(n)$ of minimal cuts a graph on $n$ vertices can have. -/
noncomputable def maxMinimalCuts (n : ℕ) : ℕ :=
  sSup {k | ∃ G : SimpleGraph (Fin n), {T : Set (Fin n) | IsMinimalCut G T}.ncard = k}

section CycleFive

private def cycle5 : SimpleGraph (Fin 5) where
  Adj u v := u + 1 = v ∨ v + 1 = u
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by
    intro v h
    rcases h with h | h <;>
    · have h1 : (1 : Fin 5) = 0 := add_left_cancel (h.trans (add_zero v).symm)
      have h1val : (1 : ℕ) = 0 := congrArg Fin.val h1
      cases h1val⟩

private lemma not_preconnected_zero_two :
    ¬ (cycle5.induce ({(0 : Fin 5), 2} : Set (Fin 5))ᶜ).Preconnected := by
  intro hconn
  have h1 : (1 : Fin 5) ∈ ({(0 : Fin 5), 2} : Set (Fin 5))ᶜ := by
    rintro (h | h) <;> cases congrArg Fin.val h
  have h3 : (3 : Fin 5) ∈ ({(0 : Fin 5), 2} : Set (Fin 5))ᶜ := by
    rintro (h | h) <;> cases congrArg Fin.val h
  obtain ⟨w⟩ := hconn ⟨1, h1⟩ ⟨3, h3⟩
  cases w with
  | @cons _ y _ hxy _ =>
    rcases hxy with h | h
    · exact y.2 (Or.inr h.symm)
    · have hy0 : y.1 = 0 := by
        have hadd : y.1 + 1 = 0 + 1 := by simpa using h
        exact add_right_cancel hadd
      exact y.2 (Or.inl hy0)

private lemma preconnected_of_ssubset_zero_two {S : Set (Fin 5)}
    (hS : S ⊂ ({(0 : Fin 5), 2} : Set (Fin 5))) :
    (cycle5.induce Sᶜ).Preconnected := by
  have hsub : S ⊆ {(0 : Fin 5), 2} := hS.1
  have h1 : (1 : Fin 5) ∈ Sᶜ := fun h => by
    rcases hsub h with h0 | h2
    · cases congrArg Fin.val h0
    · cases congrArg Fin.val h2
  have h3 : (3 : Fin 5) ∈ Sᶜ := fun h => by
    rcases hsub h with h0 | h2
    · cases congrArg Fin.val h0
    · cases congrArg Fin.val h2
  have h4 : (4 : Fin 5) ∈ Sᶜ := fun h => by
    rcases hsub h with h0 | h2
    · cases congrArg Fin.val h0
    · cases congrArg Fin.val h2
  obtain ⟨x, hx_pair, hx_notS⟩ := Set.exists_of_ssubset hS
  rcases hx_pair with rfl | rfl
  · have h0 : (0 : Fin 5) ∈ Sᶜ := hx_notS
    let v0 : ↑Sᶜ := ⟨0, h0⟩
    let v1 : ↑Sᶜ := ⟨1, h1⟩
    let v3 : ↑Sᶜ := ⟨3, h3⟩
    let v4 : ↑Sᶜ := ⟨4, h4⟩
    have e01 : (cycle5.induce Sᶜ).Adj v0 v1 := Or.inl rfl
    have e40 : (cycle5.induce Sᶜ).Adj v4 v0 := Or.inl (by change (4 : Fin 5) + 1 = 0; rfl)
    have e34 : (cycle5.induce Sᶜ).Adj v3 v4 := Or.inl rfl
    have hall : ∀ u : ↑Sᶜ, (cycle5.induce Sᶜ).Reachable v0 u := by
      rintro ⟨⟨uv, huv⟩, hu⟩
      match uv, huv with
      | 0, _ => exact SimpleGraph.Reachable.refl v0
      | 1, _ => exact e01.reachable
      | 2, _ =>
        have e12 : (cycle5.induce Sᶜ).Adj v1 ⟨⟨2, by simp⟩, hu⟩ := Or.inl rfl
        exact e01.reachable.trans e12.reachable
      | 3, _ => exact (e34.reachable.trans e40.reachable).symm
      | 4, _ => exact e40.reachable.symm
    intro a b
    exact (hall a).symm.trans (hall b)
  · have h2 : (2 : Fin 5) ∈ Sᶜ := hx_notS
    let v1 : ↑Sᶜ := ⟨1, h1⟩
    let v2 : ↑Sᶜ := ⟨2, h2⟩
    let v3 : ↑Sᶜ := ⟨3, h3⟩
    let v4 : ↑Sᶜ := ⟨4, h4⟩
    have e12 : (cycle5.induce Sᶜ).Adj v1 v2 := Or.inl rfl
    have e23 : (cycle5.induce Sᶜ).Adj v2 v3 := Or.inl rfl
    have e34 : (cycle5.induce Sᶜ).Adj v3 v4 := Or.inl rfl
    have hall : ∀ u : ↑Sᶜ, (cycle5.induce Sᶜ).Reachable v2 u := by
      rintro ⟨⟨uv, huv⟩, hu⟩
      match uv, huv with
      | 0, _ =>
        have e01 : (cycle5.induce Sᶜ).Adj ⟨⟨0, by simp⟩, hu⟩ v1 := Or.inl rfl
        exact (e01.reachable.trans e12.reachable).symm
      | 1, _ => exact e12.reachable.symm
      | 2, _ => exact SimpleGraph.Reachable.refl v2
      | 3, _ => exact e23.reachable
      | 4, _ => exact e23.reachable.trans e34.reachable
    intro a b
    exact (hall a).symm.trans (hall b)

private lemma isMinimalCut_zero_two : IsMinimalCut cycle5 {(0 : Fin 5), 2} :=
  ⟨not_preconnected_zero_two, fun _ hS => preconnected_of_ssubset_zero_two hS⟩

private def rotIso (k : Fin 5) : cycle5 ≃g cycle5 where
  toEquiv := Equiv.addRight k
  map_rel_iff' := by
    intro u v
    change ((u + k) + 1 = v + k ∨ (v + k) + 1 = u + k) ↔ (u + 1 = v ∨ v + 1 = u)
    have h1 : ∀ a b : Fin 5, (a + k) + 1 = b + k ↔ a + 1 = b := by
      intro a b
      rw [add_right_comm a k 1]
      exact add_right_cancel_iff
    rw [h1 u v, h1 v u]

private lemma preconnected_induce_rot_iff (k : Fin 5) (T : Set (Fin 5)) :
    (cycle5.induce ((rotIso k) '' T)ᶜ).Preconnected ↔ (cycle5.induce Tᶜ).Preconnected := by
  let e := rotIso k
  have himg : ∀ v : Fin 5, e v ∈ (e '' T)ᶜ ↔ v ∈ Tᶜ := by
    intro v
    simp [e]
  let φ : ↑Tᶜ ≃ ↑(e '' T)ᶜ :=
    { toFun := fun x => ⟨e x.1, (himg x.1).mpr x.2⟩
      invFun := fun y => ⟨e.symm y.1, (himg (e.symm y.1)).mp (by simp [y.2])⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1) }
  let iso : cycle5.induce Tᶜ ≃g cycle5.induce (e '' T)ᶜ :=
    { toEquiv := φ
      map_rel_iff' := fun {a b} => e.map_rel_iff }
  constructor
  · intro hconn a b
    obtain ⟨w⟩ := hconn (iso a) (iso b)
    exact ⟨(w.map iso.symm.toHom).copy (iso.symm_apply_apply a) (iso.symm_apply_apply b)⟩
  · intro hconn a b
    obtain ⟨w⟩ := hconn (iso.symm a) (iso.symm b)
    exact ⟨(w.map iso.toHom).copy (iso.apply_symm_apply a) (iso.apply_symm_apply b)⟩

private lemma isMinimalCut_rot (k : Fin 5) {T : Set (Fin 5)} (hT : IsMinimalCut cycle5 T) :
    IsMinimalCut cycle5 ((rotIso k) '' T) := by
  let e := rotIso k
  refine ⟨?_, ?_⟩
  · rw [preconnected_induce_rot_iff]
    exact hT.1
  · intro S hS
    have hpre : e ⁻¹' S ⊂ T := by
      refine ⟨fun x hx => ?_, fun hsub => hS.2 ?_⟩
      · rcases hS.1 hx with ⟨y, hyT, hyx⟩
        exact e.injective hyx ▸ hyT
      · intro y hy
        rcases hy with ⟨x, hxT, rfl⟩
        exact hsub hxT
    have hEq : e '' (e ⁻¹' S) = S := e.toEquiv.image_preimage S
    rw [← hEq, preconnected_induce_rot_iff]
    exact hT.2 (e ⁻¹' S) hpre

private def rotCut (k : Fin 5) : Set (Fin 5) :=
  (rotIso k) '' {(0 : Fin 5), 2}

private lemma rotCut_eq (k : Fin 5) : rotCut k = {k, 2 + k} := by
  ext x
  simp only [rotCut, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨y, rfl | rfl, rfl⟩
    · left; change (0 : Fin 5) + k = k; exact zero_add k
    · right; rfl
  · rintro (hx | hx)
    · exact ⟨0, Or.inl rfl, by rw [hx]; exact zero_add k⟩
    · exact ⟨2, Or.inr rfl, hx.symm⟩

private lemma rotCut_injective : Function.Injective rotCut := by
  intro k l hkl
  rw [rotCut_eq, rotCut_eq] at hkl
  have hk : k ∈ ({l, 2 + l} : Set (Fin 5)) := hkl ▸ Set.mem_insert k {2 + k}
  have hl : l ∈ ({k, 2 + k} : Set (Fin 5)) := hkl.symm ▸ Set.mem_insert l {2 + l}
  rcases hk with hkl0 | hkl2
  · exact hkl0
  · rcases hl with hlk0 | hlk2
    · exact hlk0.symm
    · exfalso
      have h4 : (4 : Fin 5) + l = 0 + l := by
        calc
          (4 : Fin 5) + l = 2 + (2 + l) := by rw [← add_assoc]; rfl
          _ = 2 + k := by rw [hkl2]
          _ = l := hlk2.symm
          _ = 0 + l := (zero_add l).symm
      have h40 : (4 : Fin 5) = 0 := add_right_cancel h4
      cases congrArg Fin.val h40

end CycleFive

/--
Asked by Erdős and Nešetřil, who also ask whether $c(3m+2)=3^m$.
-/
theorem erdos_150.variants.erdos_nesetril :
    ¬ ∀ m : ℕ, maxMinimalCuts (3 * m + 2) = 3 ^ m := by
  intro hall
  have h5 : maxMinimalCuts 5 = 3 := hall 1
  let cuts : Set (Set (Fin 5)) := {T : Set (Fin 5) | IsMinimalCut cycle5 T}
  have hsub : Set.range rotCut ⊆ cuts := by
    rintro _ ⟨k, rfl⟩
    exact isMinimalCut_rot k isMinimalCut_zero_two
  have h5_le_cuts : 5 ≤ cuts.ncard := by
    have hrange : (Set.range rotCut).ncard = 5 := by
      rw [Set.ncard_range_of_injective rotCut_injective, Nat.card_eq_fintype_card, Fintype.card_fin]
    have hle : (Set.range rotCut).ncard ≤ cuts.ncard :=
      Set.ncard_le_ncard hsub (Set.toFinite cuts)
    exact le_of_eq_of_le hrange.symm hle
  have hbdd : BddAbove {k | ∃ H : SimpleGraph (Fin 5),
      {T : Set (Fin 5) | IsMinimalCut H T}.ncard = k} := by
    refine ⟨Nat.card (Set (Fin 5)), ?_⟩
    rintro k ⟨H, rfl⟩
    rw [← Set.ncard_univ]
    exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite Set.univ)
  have h5_le_max : 5 ≤ maxMinimalCuts 5 := h5_le_cuts.trans (le_csSup hbdd ⟨cycle5, rfl⟩)
  rw [h5] at h5_le_max
  exact Nat.not_succ_le_self 3 (Nat.le_trans (Nat.le_succ 4) h5_le_max)

end Erdos150

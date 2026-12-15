import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic

set_option autoImplicit false

/-!
# Peg Board Point #83 — Erdős Problem 1198 (Hindman's Finite Sums Theorem)

Unconditional Lean 4.36 proof of `Erdos1198.erdos_1198.variants.hindman` from
`FormalConjectures/ErdosProblems/1198.lean`:

  `theorem erdos_1198.variants.hindman :`
  `    ∀ c : ℕ → Fin 2, ∃ a : ℕ → ℕ, StrictMono a ∧ 0 < a 0 ∧ ∃ col : Fin 2,`
  `      ∀ T : Finset ℕ, T.Nonempty → c (∑ i ∈ T, a i) = col`

Proof outline (Galvin–Glazer 1975 / Ellis–Numakura idempotent ultrafilter, purely order-theoretic
without Stone–Čech topology imports):
1. Equip `Ultrafilter ℕ` with the associative semigroup operation
   `uadd u v := u.bind (fun x => v.map (fun y => x + y))`.
2. Define closed sets directly via filter kernels `UClosed K ↔ ∀ u, (u : Filter ℕ) ≤ ker K → u ∈ K`
   and prove without topology imports that:
   - the non-principal ultrafilters `NP := {u | (u : Filter ℕ) ≤ Filter.atTop}` form a nonempty
     closed subsemigroup,
   - descending chains of nonempty closed sets have nonempty closed intersection,
   - right translation `(· + p) '' K` and fibers `{q ∈ K | q + p = p}` preserve closedness.
3. Apply `zorn_superset` (Ellis–Numakura lemma) to obtain an idempotent `p ∈ NP` with `uadd p p = p`.
4. Given `c : ℕ → Fin 2`, pick `col` with `A := c ⁻¹' {col} ∈ p`, pass to
   `A* := {x ∈ A | {y | x + y ∈ A} ∈ p} ∈ p`, recursively extract `a n` and `S n` preserving
   `Good S := S ∈ p ∧ S ⊆ A* ∧ ∀ x ∈ S, {y | x + y ∈ S} ∈ p`, and induct on `T.card` by peeling
   `T.min'`.
-/

open Finset

namespace Erdos1198

section GalvinGlazer

/-- Addition on `Ultrafilter ℕ` (the Stone–Čech extension of `(ℕ, +)`). -/
private def uadd (u v : Ultrafilter ℕ) : Ultrafilter ℕ :=
  u.bind (fun x => v.map (fun y => x + y))

/-- Shift preimage `{x | {y | x + y ∈ A} ∈ v}`. -/
private def shift (v : Ultrafilter ℕ) (A : Set ℕ) : Set ℕ :=
  {x : ℕ | {y : ℕ | x + y ∈ A} ∈ v}

private lemma mem_uadd (u v : Ultrafilter ℕ) (A : Set ℕ) :
    A ∈ uadd u v ↔ shift v A ∈ u :=
  Iff.rfl

private lemma uadd_assoc (u v w : Ultrafilter ℕ) :
    uadd (uadd u v) w = uadd u (uadd v w) := by
  ext A
  simp only [mem_uadd, shift]
  have heq : {x : ℕ | {y : ℕ | x + y ∈ {z : ℕ | {k : ℕ | z + k ∈ A} ∈ w}} ∈ v} =
      {x : ℕ | {y : ℕ | {k : ℕ | y + k ∈ {m : ℕ | x + m ∈ A}} ∈ w} ∈ v} := by
    ext x
    change {y : ℕ | {k : ℕ | x + y + k ∈ A} ∈ w} ∈ v ↔
      {y : ℕ | {k : ℕ | x + (y + k) ∈ A} ∈ w} ∈ v
    simp only [add_assoc]
  rw [heq]

private lemma shift_inter (v : Ultrafilter ℕ) (A B : Set ℕ) :
    shift v (A ∩ B) = shift v A ∩ shift v B := by
  ext x
  change {y : ℕ | x + y ∈ A ∧ x + y ∈ B} ∈ v ↔
    {y : ℕ | x + y ∈ A} ∈ v ∧ {y : ℕ | x + y ∈ B} ∈ v
  have h : {y : ℕ | x + y ∈ A ∧ x + y ∈ B} =
      {y : ℕ | x + y ∈ A} ∩ {y : ℕ | x + y ∈ B} := rfl
  rw [h]
  exact Filter.inter_mem_iff

private lemma ultrafilter_eq_of_le {u v : Ultrafilter ℕ} (h : (u : Filter ℕ) ≤ v) :
    u = v := by
  ext A
  constructor
  · intro hA
    by_contra hnot
    have hc : Aᶜ ∈ u := h (Ultrafilter.compl_mem_iff_notMem.mpr hnot)
    have hemp : (∅ : Set ℕ) ∈ u := by
      simpa [Set.inter_compl_self] using Filter.inter_mem hA hc
    exact u.empty_notMem hemp
  · exact fun hA => h hA

/-- The kernel filter of a set of ultrafilters: sets belonging to every member of `K`. -/
private def ker (K : Set (Ultrafilter ℕ)) : Filter ℕ where
  sets := {A : Set ℕ | ∀ u ∈ K, A ∈ u}
  univ_sets := fun _ _ => Filter.univ_mem
  sets_of_superset hA hAB := fun u hu => Filter.mem_of_superset (hA u hu) hAB
  inter_sets hA hB := fun u hu => Filter.inter_mem (hA u hu) (hB u hu)

private lemma ker_mono {K₁ K₂ : Set (Ultrafilter ℕ)} (h : K₁ ⊆ K₂) :
    ker K₁ ≤ ker K₂ :=
  fun _ hA u hu => hA u (h hu)

/-- A subset of `Ultrafilter ℕ` is closed if it contains every ultrafilter refining its kernel. -/
private def UClosed (K : Set (Ultrafilter ℕ)) : Prop :=
  ∀ u : Ultrafilter ℕ, (u : Filter ℕ) ≤ ker K → u ∈ K

private lemma uClosed_of_filter (F : Filter ℕ) :
    UClosed {u : Ultrafilter ℕ | (u : Filter ℕ) ≤ F} := by
  intro u hu
  have hF : ker {w : Ultrafilter ℕ | (w : Filter ℕ) ≤ F} ≤ F :=
    fun _ hA _ hw => hw hA
  exact le_trans hu hF

/-- Non-principal (tail) ultrafilters on `ℕ`. -/
private def NP : Set (Ultrafilter ℕ) :=
  {u : Ultrafilter ℕ | (u : Filter ℕ) ≤ Filter.atTop}

private lemma mem_NP_Ioi {u : Ultrafilter ℕ} (hu : u ∈ NP) (m : ℕ) : Set.Ioi m ∈ u :=
  hu (Filter.Ioi_mem_atTop m)

private lemma uClosed_NP : UClosed NP :=
  uClosed_of_filter Filter.atTop

private lemma nonempty_NP : NP.Nonempty :=
  Ultrafilter.exists_le Filter.atTop

private lemma uadd_mem_NP {u v : Ultrafilter ℕ} (hv : v ∈ NP) : uadd u v ∈ NP := by
  intro A hA
  rw [Filter.mem_atTop_sets] at hA
  obtain ⟨N, hN⟩ := hA
  change A ∈ uadd u v
  rw [mem_uadd]
  have huniv : shift v A = Set.univ := by
    ext x
    change {y : ℕ | x + y ∈ A} ∈ v ↔ True
    rw [iff_true]
    exact Filter.mem_of_superset (mem_NP_Ioi hv N) fun y hy =>
      hN (x + y) (le_trans (le_of_lt hy) (Nat.le_add_left y x))
  rw [huniv]
  exact Filter.univ_mem

private lemma uClosed_sInter {c : Set (Set (Ultrafilter ℕ))}
    (hc : ∀ K ∈ c, UClosed K) : UClosed (⋂₀ c) := by
  intro u hu K hK
  exact hc K hK u (le_trans hu (ker_mono (Set.sInter_subset_of_mem hK)))

/-- Nonempty chains of nonempty closed sets have nonempty intersection. -/
private lemma chain_sInter_nonempty {c : Set (Set (Ultrafilter ℕ))}
    (hc_ne : c.Nonempty)
    (hchain : IsChain (· ⊆ ·) c)
    (hclosed : ∀ K ∈ c, UClosed K)
    (hne : ∀ K ∈ c, K.Nonempty) :
    (⋂₀ c).Nonempty := by
  let F : Filter ℕ :=
    { sets := {A : Set ℕ | ∃ K ∈ c, A ∈ ker K}
      univ_sets := by
        obtain ⟨K₀, hK₀⟩ := hc_ne
        exact ⟨K₀, hK₀, Filter.univ_mem⟩
      sets_of_superset := by
        rintro A B ⟨K, hK, hAK⟩ hAB
        exact ⟨K, hK, Filter.mem_of_superset hAK hAB⟩
      inter_sets := by
        rintro A B ⟨K₁, hK₁, hA⟩ ⟨K₂, hK₂, hB⟩
        rcases hchain.total hK₁ hK₂ with h12 | h21
        · exact ⟨K₁, hK₁, Filter.inter_mem hA (ker_mono h12 hB)⟩
        · exact ⟨K₂, hK₂, Filter.inter_mem (ker_mono h21 hA) hB⟩ }
  have hneBot : F.NeBot := by
    rw [Filter.neBot_iff]
    intro hbot
    have hemp : (∅ : Set ℕ) ∈ F := by rw [hbot]; trivial
    rcases hemp with ⟨K, hK, hKemp⟩
    obtain ⟨u, hu⟩ := hne K hK
    exact u.empty_notMem (hKemp u hu)
  obtain ⟨u, hu⟩ := Ultrafilter.exists_le F
  exact ⟨u, fun K hK => hclosed K hK u fun A hA => hu ⟨K, hK, hA⟩⟩

/-- Right translation `(· + p)` maps closed sets to closed sets. -/
private lemma uClosed_image_uadd_right {K : Set (Ultrafilter ℕ)} (hK : UClosed K)
    (p : Ultrafilter ℕ) :
    UClosed ((fun q => uadd q p) '' K) := by
  intro w hw
  let G : Filter ℕ :=
    { sets := {S : Set ℕ | ∃ B ∈ ker K, ∃ A ∈ w, B ∩ shift p A ⊆ S}
      univ_sets := ⟨Set.univ, Filter.univ_mem, Set.univ, Filter.univ_mem, Set.subset_univ _⟩
      sets_of_superset := by
        rintro S T ⟨B, hB, A, hA, hsub⟩ hST
        exact ⟨B, hB, A, hA, Set.Subset.trans hsub hST⟩
      inter_sets := by
        rintro S₁ S₂ ⟨B₁, hB₁, A₁, hA₁, hsub₁⟩ ⟨B₂, hB₂, A₂, hA₂, hsub₂⟩
        refine ⟨B₁ ∩ B₂, Filter.inter_mem hB₁ hB₂, A₁ ∩ A₂, Filter.inter_mem hA₁ hA₂, ?_⟩
        rw [shift_inter]
        intro x ⟨⟨hxB1, hxB2⟩, ⟨hxA1, hxA2⟩⟩
        exact ⟨hsub₁ ⟨hxB1, hxA1⟩, hsub₂ ⟨hxB2, hxA2⟩⟩ }
  have hneBot : G.NeBot := by
    rw [Filter.neBot_iff]
    intro hbot
    have hemp : (∅ : Set ℕ) ∈ G := by rw [hbot]; trivial
    rcases hemp with ⟨B, hB, A, hA, hsub⟩
    have hAc_ker : Aᶜ ∈ ker ((fun q => uadd q p) '' K) := by
      rintro _ ⟨q, hq, rfl⟩
      rw [Ultrafilter.compl_mem_iff_notMem, mem_uadd]
      intro hshift
      have hmem : (∅ : Set ℕ) ∈ q :=
        Filter.mem_of_superset (Filter.inter_mem (hB q hq) hshift) hsub
      exact q.empty_notMem hmem
    have hAc_w : Aᶜ ∈ w := hw hAc_ker
    exact w.empty_notMem (by simpa [Set.inter_compl_self] using Filter.inter_mem hA hAc_w)
  obtain ⟨q, hq⟩ := Ultrafilter.exists_le G
  have hqK : q ∈ K := hK q fun B hB =>
    hq ⟨B, hB, Set.univ, Filter.univ_mem, fun _ hx => hx.1⟩
  have hle : (uadd q p : Filter ℕ) ≤ w := fun A hA => by
    change A ∈ uadd q p
    rw [mem_uadd]
    exact hq ⟨Set.univ, Filter.univ_mem, A, hA, fun _ hx => hx.2⟩
  exact ⟨q, hqK, ultrafilter_eq_of_le hle⟩

/-- Fibers `{q ∈ K | uadd q p = p}` of closed sets are closed. -/
private lemma uClosed_fiber_uadd_right {K : Set (Ultrafilter ℕ)} (hK : UClosed K)
    (p : Ultrafilter ℕ) :
    UClosed {q ∈ K | uadd q p = p} := by
  intro u hu
  have huK : u ∈ K := hK u (le_trans hu (ker_mono (fun _ hq => hq.1)))
  have hle : (uadd u p : Filter ℕ) ≤ p := fun A hA => by
    change A ∈ uadd u p
    rw [mem_uadd]
    refine hu fun q hq => ?_
    rw [← mem_uadd, hq.2]
    exact hA
  exact ⟨huK, ultrafilter_eq_of_le hle⟩

/-- Ellis–Numakura lemma: there exists a non-principal idempotent ultrafilter `p + p = p`. -/
private lemma exists_idempotent_NP : ∃ p ∈ NP, uadd p p = p := by
  let S : Set (Set (Ultrafilter ℕ)) :=
    {K | K.Nonempty ∧ UClosed K ∧ K ⊆ NP ∧ ∀ u ∈ K, ∀ v ∈ K, uadd u v ∈ K}
  have hzorn : ∃ K, Minimal (fun X => X ∈ S) K := by
    refine zorn_superset S fun c hc hchain => ?_
    by_cases hce : c = ∅
    · refine ⟨NP, ⟨nonempty_NP, uClosed_NP, Set.Subset.rfl, fun _ _ _ hv => uadd_mem_NP hv⟩, ?_⟩
      intro s hs; rw [hce] at hs; exact False.elim hs
    · have hc_ne : c.Nonempty := Set.nonempty_iff_ne_empty.mpr hce
      rcases hc_ne with ⟨K₀, hK₀⟩
      refine ⟨⋂₀ c, ⟨?_, ?_, ?_, ?_⟩, fun K hK => Set.sInter_subset_of_mem hK⟩
      · exact chain_sInter_nonempty ⟨K₀, hK₀⟩ hchain
          (fun K hK => (hc hK).2.1) (fun K hK => (hc hK).1)
      · exact uClosed_sInter (fun K hK => (hc hK).2.1)
      · exact Set.Subset.trans (Set.sInter_subset_of_mem hK₀) (hc hK₀).2.2.1
      · intro u hu v hv K hK
        exact (hc hK).2.2.2 u (hu K hK) v (hv K hK)
  obtain ⟨K, ⟨hKne, hKcl, hKNP, hKmul⟩, hKmin⟩ := hzorn
  obtain ⟨p, hpK⟩ := hKne
  let M : Set (Ultrafilter ℕ) := (fun q => uadd q p) '' K
  have hM_sub : M ⊆ K := by rintro _ ⟨q, hq, rfl⟩; exact hKmul q hq p hpK
  have hM_in : M ∈ S := by
    refine ⟨⟨uadd p p, p, hpK, rfl⟩, uClosed_image_uadd_right hKcl p,
      Set.Subset.trans hM_sub hKNP, ?_⟩
    rintro _ ⟨q₁, hq₁, rfl⟩ _ ⟨q₂, hq₂, rfl⟩
    exact ⟨uadd (uadd q₁ p) q₂, hKmul _ (hKmul q₁ hq₁ p hpK) q₂ hq₂,
      uadd_assoc (uadd q₁ p) q₂ p⟩
  have hMK : M = K := Set.Subset.antisymm hM_sub (hKmin hM_in hM_sub)
  have hpM : p ∈ M := hMK.symm ▸ hpK
  rcases hpM with ⟨q₀, hq₀K, hq₀p⟩
  let K' : Set (Ultrafilter ℕ) := {q ∈ K | uadd q p = p}
  have hK'_sub : K' ⊆ K := fun _ hq => hq.1
  have hK'_in : K' ∈ S := by
    refine ⟨⟨q₀, hq₀K, hq₀p⟩, uClosed_fiber_uadd_right hKcl p,
      Set.Subset.trans hK'_sub hKNP, ?_⟩
    rintro q₁ ⟨hq₁K, hq₁p⟩ q₂ ⟨hq₂K, hq₂p⟩
    exact ⟨hKmul q₁ hq₁K q₂ hq₂K, by rw [uadd_assoc, hq₂p, hq₁p]⟩
  have hK'K : K' = K := Set.Subset.antisymm hK'_sub (hKmin hK'_in hK'_sub)
  have hpK' : p ∈ K' := hK'K.symm ▸ hpK
  exact ⟨p, hKNP hpK, hpK'.2⟩

/-- Invariant for the Galvin–Glazer sequence extraction. -/
private def Good (p : Ultrafilter ℕ) (Astar S : Set ℕ) : Prop :=
  S ∈ p ∧ S ⊆ Astar ∧ ∀ x ∈ S, {y : ℕ | x + y ∈ S} ∈ p

private lemma good_step {p : Ultrafilter ℕ} {Astar S : Set ℕ} {x : ℕ}
    (hS : Good p Astar S) (hx : x ∈ S) :
    Good p Astar (S ∩ {y : ℕ | x + y ∈ S}) := by
  refine ⟨Filter.inter_mem hS.1 (hS.2.2 x hx), Set.Subset.trans Set.inter_subset_left hS.2.1, ?_⟩
  rintro z ⟨hzS, hxzS⟩
  have h1 : {y : ℕ | z + y ∈ S} ∈ p := hS.2.2 z hzS
  have h2 : {y : ℕ | (x + z) + y ∈ S} ∈ p := hS.2.2 (x + z) hxzS
  refine Filter.mem_of_superset (Filter.inter_mem h1 h2) fun y ⟨hy1, hy2⟩ => ?_
  exact ⟨hy1, by simpa [add_assoc] using hy2⟩

private lemma exists_next_element {p : Ultrafilter ℕ} (hpNP : p ∈ NP)
    {Astar S : Set ℕ} (hS : Good p Astar S) (m : ℕ) :
    ∃ x : ℕ, x ∈ S ∧ m < x := by
  have hmem : S ∩ Set.Ioi m ∈ p := Filter.inter_mem hS.1 (mem_NP_Ioi hpNP m)
  obtain ⟨x, hxS, hxm⟩ := Ultrafilter.nonempty_of_mem hmem
  exact ⟨x, hxS, hxm⟩

/-- State of the Galvin–Glazer recursion: `(a_n, S_n, a_n ∈ S_n, Good p Astar S_n)`. -/
private noncomputable def ggRec {p : Ultrafilter ℕ} (hpNP : p ∈ NP)
    {Astar : Set ℕ} (hA0 : Good p Astar Astar) :
    ℕ → {t : ℕ × Set ℕ // t.1 ∈ t.2 ∧ Good p Astar t.2}
  | 0 =>
    let hex := exists_next_element hpNP hA0 0
    ⟨(hex.choose, Astar), hex.choose_spec.1, hA0⟩
  | n + 1 =>
    let prev := ggRec hpNP hA0 n
    let Snext := prev.1.2 ∩ {y : ℕ | prev.1.1 + y ∈ prev.1.2}
    let hgood := good_step prev.2.2 prev.2.1
    let hex := exists_next_element hpNP hgood prev.1.1
    ⟨(hex.choose, Snext), hex.choose_spec.1, hgood⟩

end GalvinGlazer

/--
The case where every $S_j$ is a singleton (Hindman's theorem [Hi74]): for every $2$-colouring of
$\mathbb{N}$ there is an infinite set all of whose finite sums of distinct elements have the same
colour.
-/
theorem erdos_1198.variants.hindman :
    ∀ c : ℕ → Fin 2, ∃ a : ℕ → ℕ, StrictMono a ∧ 0 < a 0 ∧ ∃ col : Fin 2,
      ∀ T : Finset ℕ, T.Nonempty → c (∑ i ∈ T, a i) = col := by
  intro c
  obtain ⟨p, hpNP, hpidem⟩ := exists_idempotent_NP
  have hunion : (c ⁻¹' {(0 : Fin 2)}) ∪ (c ⁻¹' {(1 : Fin 2)}) = Set.univ := by
    ext n
    simp only [Set.mem_union, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    rcases c n with ⟨v, hv⟩
    cases v with
    | zero => exact Or.inl rfl
    | succ v' =>
      cases v' with
      | zero => exact Or.inr rfl
      | succ v'' => exact absurd hv (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le v''))))
  have hcol_ex : ∃ col : Fin 2, c ⁻¹' {col} ∈ p := by
    have hu : (c ⁻¹' {(0 : Fin 2)}) ∪ (c ⁻¹' {(1 : Fin 2)}) ∈ p := by
      rw [hunion]; exact Filter.univ_mem
    rcases (Ultrafilter.union_mem_iff).mp hu with h0 | h1
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
  obtain ⟨col, hAp⟩ := hcol_ex
  let A : Set ℕ := c ⁻¹' {col}
  let Astar : Set ℕ := A ∩ shift p A
  have hAstar_p : Astar ∈ p := by
    refine Filter.inter_mem hAp ?_
    change shift p A ∈ p
    rw [← mem_uadd, hpidem]
    exact hAp
  have hAstar_good : Good p Astar Astar := by
    refine ⟨hAstar_p, Set.Subset.rfl, fun x ⟨_, hxshift⟩ => ?_⟩
    have hshift2 : {y : ℕ | x + y ∈ shift p A} ∈ p := by
      have h1 : {y : ℕ | x + y ∈ A} ∈ uadd p p := by rw [hpidem]; exact hxshift
      rw [mem_uadd] at h1
      have heq : shift p {y : ℕ | x + y ∈ A} = {y : ℕ | x + y ∈ shift p A} := by
        ext y
        change {z : ℕ | x + (y + z) ∈ A} ∈ p ↔ {z : ℕ | x + y + z ∈ A} ∈ p
        simp only [add_assoc]
      rwa [heq] at h1
    exact Filter.inter_mem hxshift hshift2
  let seq := ggRec hpNP hAstar_good
  let a : ℕ → ℕ := fun n => (seq n).1.1
  let S : ℕ → Set ℕ := fun n => (seq n).1.2
  have ha_mem : ∀ n, a n ∈ S n := fun n => (seq n).2.1
  have hS_sub_Astar : ∀ n, S n ⊆ Astar := fun n => (seq n).2.2.2.1
  have ha0_pos : 0 < a 0 :=
    (exists_next_element hpNP hAstar_good 0).choose_spec.2
  have ha_step : ∀ n, a n < a (n + 1) := fun n =>
    (exists_next_element hpNP (good_step (seq n).2.2 (seq n).2.1) (a n)).choose_spec.2
  have ha_mono : StrictMono a := strictMono_nat_of_lt_succ ha_step
  have hS_succ : ∀ n, S (n + 1) = S n ∩ {y : ℕ | a n + y ∈ S n} := fun _ => rfl
  have hS_anti : ∀ {i j : ℕ}, i ≤ j → S j ⊆ S i := by
    intro i j hij
    induction hij with
    | refl => exact Set.Subset.rfl
    | @step m _ ih =>
      exact Set.Subset.trans (by rw [hS_succ]; exact Set.inter_subset_left) ih
  have hsum_mem : ∀ k : ℕ, ∀ T : Finset ℕ, T.card = k → ∀ hT : T.Nonempty,
      ∑ i ∈ T, a i ∈ S (T.min' hT) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro T hcard hT
      let m := T.min' hT
      have hm : m ∈ T := Finset.min'_mem T hT
      let T' := T.erase m
      by_cases hT' : T'.Nonempty
      · have hcard_lt : T'.card < k := by
          rw [← hcard]; exact Finset.card_erase_lt_of_mem hm
        have hih := ih T'.card hcard_lt T' rfl hT'
        let m' := T'.min' hT'
        have hm'_mem : m' ∈ T' := Finset.min'_mem T' hT'
        have hm_lt : m < m' :=
          lt_of_le_of_ne (Finset.min'_le T m' (Finset.mem_of_mem_erase hm'_mem))
            (Finset.ne_of_mem_erase hm'_mem).symm
        have hsub : S m' ⊆ S (m + 1) := hS_anti (Nat.succ_le_of_lt hm_lt)
        have hmem_succ : ∑ i ∈ T', a i ∈ S (m + 1) := hsub hih
        rw [hS_succ] at hmem_succ
        have hadd : a m + ∑ i ∈ T', a i ∈ S m := hmem_succ.2
        rwa [Finset.add_sum_erase T a hm] at hadd
      · have hTeq : T = {m} := by
          ext x
          simp only [Finset.mem_singleton]
          constructor
          · intro hx
            by_contra hne
            exact hT' ⟨x, Finset.mem_erase.mpr ⟨hne, hx⟩⟩
          · rintro rfl; exact hm
        have hsum_eq : ∑ i ∈ T, a i = a m := by rw [hTeq, Finset.sum_singleton]
        rw [hsum_eq]
        exact ha_mem m
  refine ⟨a, ha_mono, ha0_pos, col, fun T hT => ?_⟩
  have hmemA : ∑ i ∈ T, a i ∈ A := (hS_sub_Astar (T.min' hT) (hsum_mem T.card T rfl hT)).1
  exact Set.mem_singleton_iff.mp hmemA

end Erdos1198

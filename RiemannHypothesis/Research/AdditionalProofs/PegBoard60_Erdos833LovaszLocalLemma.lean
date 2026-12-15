import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Peg Board Point #60 — Erdős Problem 833 (Minimum Maximum Degree in 3-Chromatic Hypergraphs)

Unconditional Lean 4.36 proof of `Erdos833.erdos_833` from
`FormalConjectures/ErdosProblems/833.lean`:

  `theorem erdos_833 :`
  `    ∃ c : ℝ, 0 < c ∧ ∀ r : ℕ, 2 ≤ r →`
  `    ∀ (n : ℕ) (H : Finset (Finset (Fin n))),`
  `      H.IsUniform r → H.HasHypergraphChromaticNumber 3 →`
  `        ∃ v : Fin n, (1 + c) ^ r ≤ (H.hypergraphDegree v : ℝ)`

Proof summary (Erdős–Lovász 1975 via elementary finite-counting Symmetric Lovász Local Lemma):
1. Set `c = 1 / 100`.
2. For every `r ≥ 2`, if every vertex lies in at most `1` edge of an `r`-uniform hypergraph `H`,
   then the edges are pairwise disjoint; coloring the minimum vertex of each edge `0` and all other
   vertices `1` yields a proper `2`-coloring. Hence chromatic number `3` forces a vertex of degree
   at least `2`, which exceeds `(101 / 100) ^ r` for all `2 ≤ r ≤ 10`.
3. For `r ≥ 11`, an elementary induction gives `8 * r * (101 / 100) ^ r ≤ 2 ^ r`. If every vertex
   had degree `< (101 / 100) ^ r`, then `Δ = max_v deg(v)` would satisfy `4 * p * d ≤ 1` where
   `p = 2 / 2 ^ r` and `d = r * Δ`.
4. Over the finite space `Fin n → Bool`, splitting coordinates on an edge `e` vs. `eᶜ` proves the
   exact product-independence identity `2 ^ r * |badIn e S₂| = 2 * |goodSet S₂|` whenever `e` is
   disjoint from every edge in `S₂`. Strong induction on `S.card` yields the symmetric LLL lower
   bound `|goodSet (insert e S)| ≥ (1 - 2 * p) * |goodSet S|` and `0 < |goodSet H|`, producing a
   proper `2`-coloring and contradicting chromatic number `3`.
-/

namespace Finset

variable {V : Type*} [DecidableEq V]

/-- Every edge has exactly `r` vertices. -/
def IsUniform (H : Finset (Finset V)) (r : ℕ) : Prop := ∀ e ∈ H, e.card = r

/-- A weak proper coloring has no monochromatic edge. -/
def IsProperHypergraphColoring (H : Finset (Finset V)) {C : Type*} (c : V → C) : Prop :=
  ∀ e ∈ H, ∃ x ∈ e, ∃ y ∈ e, c x ≠ c y

/-- The edge family has a weak proper coloring with `k` colors. -/
def HypergraphColorable (H : Finset (Finset V)) (k : ℕ) : Prop :=
  ∃ c : V → Fin k, H.IsProperHypergraphColoring c

/-- The weak chromatic number is exactly `k`. -/
def HasHypergraphChromaticNumber (H : Finset (Finset V)) (k : ℕ) : Prop :=
  H.HypergraphColorable k ∧ ∀ j < k, ¬ H.HypergraphColorable j

/-- The number of hyperedges containing a vertex. -/
def hypergraphDegree (H : Finset (Finset V)) (v : V) : ℕ := #{e ∈ H | v ∈ e}

end Finset

namespace Erdos833

section Helpers

private lemma exists_deg_ge_two {r n : ℕ} (hr : 2 ≤ r) (H : Finset (Finset (Fin n)))
    (hU : H.IsUniform r) (hnot2 : ¬ H.HypergraphColorable 2) :
    ∃ v : Fin n, 2 ≤ H.hypergraphDegree v := by
  by_contra h
  push Not at h
  have hdisj : ∀ e₁ ∈ H, ∀ e₂ ∈ H, e₁ ≠ e₂ → Disjoint e₁ e₂ := by
    intro e₁ he₁ e₂ he₂ hne
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    have hsub : ({e₁, e₂} : Finset (Finset (Fin n))) ⊆ H.filter (fun e => v ∈ e) := by
      intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨he₁, hv₁⟩
      · exact Finset.mem_filter.mpr ⟨he₂, hv₂⟩
    have hcard : 2 ≤ H.hypergraphDegree v := by
      calc
        2 = ({e₁, e₂} : Finset (Finset (Fin n))).card := (Finset.card_pair hne).symm
        _ ≤ (H.filter (fun e => v ∈ e)).card := Finset.card_le_card hsub
        _ = H.hypergraphDegree v := rfl
    have hlt := h v
    linarith
  let mins : Finset (Fin n) :=
    H.attach.image (fun e =>
      e.1.min' (Finset.card_pos.mp (by rw [hU e.1 e.2]; linarith)))
  let col : Fin n → Fin 2 := fun v => if v ∈ mins then 0 else 1
  apply hnot2
  refine ⟨col, ?_⟩
  intro e he
  have hne_e : e.Nonempty := Finset.card_pos.mp (by rw [hU e he]; linarith)
  let x : Fin n := e.min' hne_e
  have hx_mem : x ∈ e := Finset.min'_mem e hne_e
  have hx_mins : x ∈ mins := by
    simp only [mins, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    exact ⟨e, he, rfl⟩
  have h1lt : 1 < e.card := by rw [hU e he]; linarith
  obtain ⟨y, hy_mem, hyx⟩ := Finset.exists_mem_ne h1lt x
  have hy_not_mins : y ∉ mins := by
    intro hy_m
    simp only [mins, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hy_m
    rcases hy_m with ⟨e', he', hy_eq⟩
    have hy_e' : y ∈ e' := by
      rw [← hy_eq]
      exact Finset.min'_mem e' _
    have heq : e = e' := by
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj e he e' he' hne) hy_mem hy_e'
    subst heq
    exact hyx hy_eq.symm
  refine ⟨x, hx_mem, y, hy_mem, ?_⟩
  simp only [col, hx_mins, hy_not_mins, ↓reduceIte]
  intro heq
  have hval := congrArg Fin.val heq
  norm_num at hval

private lemma pow_small_le_two {r : ℕ} (hr : r ≤ 10) :
    (1 + (1 : ℝ) / 100) ^ r ≤ 2 := by
  have h1 : (1 : ℝ) ≤ 1 + (1 : ℝ) / 100 := by norm_num
  calc
    (1 + (1 : ℝ) / 100) ^ r ≤ (1 + (1 : ℝ) / 100) ^ 10 := pow_le_pow_right₀ h1 hr
    _ ≤ 2 := by norm_num

private lemma exp_beats_linear_ge_11 :
    ∀ k : ℕ, 8 * ((k + 11 : ℕ) : ℝ) * (1 + (1 : ℝ) / 100) ^ (k + 11) ≤ (2 : ℝ) ^ (k + 11) := by
  intro k
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hstep : ((k + 1 + 11 : ℕ) : ℝ) * (1 + (1 : ℝ) / 100) ≤ 2 * ((k + 11 : ℕ) : ℝ) := by
      push_cast
      linarith
    have hpow_nonneg : 0 ≤ (1 + (1 : ℝ) / 100) ^ (k + 11) := by positivity
    calc
      8 * ((k + 1 + 11 : ℕ) : ℝ) * (1 + (1 : ℝ) / 100) ^ (k + 1 + 11)
          = 8 * (((k + 1 + 11 : ℕ) : ℝ) * (1 + (1 : ℝ) / 100)) *
              (1 + (1 : ℝ) / 100) ^ (k + 11) := by
        rw [show k + 1 + 11 = (k + 11) + 1 by ring, pow_succ]
        ring
      _ ≤ 8 * (2 * ((k + 11 : ℕ) : ℝ)) * (1 + (1 : ℝ) / 100) ^ (k + 11) := by
        have h1 : 8 * (((k + 1 + 11 : ℕ) : ℝ) * (1 + (1 : ℝ) / 100)) ≤
            8 * (2 * ((k + 11 : ℕ) : ℝ)) := by linarith
        exact mul_le_mul_of_nonneg_right h1 hpow_nonneg
      _ = 2 * (8 * ((k + 11 : ℕ) : ℝ) * (1 + (1 : ℝ) / 100) ^ (k + 11)) := by ring
      _ ≤ 2 * (2 : ℝ) ^ (k + 11) := by linarith
      _ = (2 : ℝ) ^ (k + 1 + 11) := by
        rw [show k + 1 + 11 = (k + 11) + 1 by ring, pow_succ]
        ring

private lemma bernoulli_sub {x : ℝ} (hx1 : x ≤ 1) (k : ℕ) :
    1 - (k : ℝ) * x ≤ (1 - x) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1mx : 0 ≤ 1 - x := by linarith
    have hmul : (1 - (k : ℝ) * x) * (1 - x) ≤ (1 - x) ^ k * (1 - x) :=
      mul_le_mul_of_nonneg_right ih h1mx
    have hquad : 1 - ((k + 1 : ℕ) : ℝ) * x ≤ (1 - (k : ℝ) * x) * (1 - x) := by
      push_cast
      have hkx2 : 0 ≤ (k : ℝ) * x ^ 2 := by positivity
      nlinarith
    rw [pow_succ]
    linarith

private def IsGood {n : ℕ} (e : Finset (Fin n)) (f : Fin n → Bool) : Prop :=
  ∃ u ∈ e, ∃ v ∈ e, f u ≠ f v

private instance instDecidableIsGood {n : ℕ} (e : Finset (Fin n)) (f : Fin n → Bool) :
    Decidable (IsGood e f) := by
  unfold IsGood
  infer_instance

private def goodSet {n : ℕ} (S : Finset (Finset (Fin n))) : Finset (Fin n → Bool) :=
  Finset.univ.filter (fun f => ∀ e ∈ S, IsGood e f)

private def badIn {n : ℕ} (e : Finset (Fin n)) (S : Finset (Finset (Fin n))) :
    Finset (Fin n → Bool) :=
  (goodSet S).filter (fun f => ¬ IsGood e f)

private lemma card_goodSet_insert_add_badIn {n : ℕ} (e : Finset (Fin n))
    (S : Finset (Finset (Fin n))) :
    (goodSet (insert e S)).card + (badIn e S).card = (goodSet S).card := by
  have heq : goodSet (insert e S) = (goodSet S).filter (fun f => IsGood e f) := by
    ext f
    simp only [goodSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h
      exact ⟨fun e' he' => h e' (Or.inr he'), h e (Or.inl rfl)⟩
    · rintro ⟨hS, he⟩ e' (rfl | he')
      · exact he
      · exact hS e' he'
  rw [heq]
  have hdisj : Disjoint ((goodSet S).filter (fun f => IsGood e f)) (badIn e S) := by
    rw [Finset.disjoint_left]
    intro f h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hunion : (goodSet S).filter (fun f => IsGood e f) ∪ badIn e S = goodSet S := by
    ext f
    simp only [badIn, Finset.mem_union, Finset.mem_filter]
    tauto
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

private lemma badIn_subset_of_subset {n : ℕ} {e : Finset (Fin n)}
    {S₁ S₂ : Finset (Finset (Fin n))} (hsub : S₁ ⊆ S₂) :
    badIn e S₂ ⊆ badIn e S₁ := by
  intro f hf
  simp only [badIn, goodSet, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
  exact ⟨fun e' he' => hf.1 e' (hsub he'), hf.2⟩

private lemma not_isGood_iff {n : ℕ} {e : Finset (Fin n)} (hne : e.Nonempty) (f : Fin n → Bool) :
    ¬ IsGood e f ↔ (∀ u ∈ e, f u = false) ∨ (∀ u ∈ e, f u = true) := by
  constructor
  · intro hnot
    obtain ⟨u₀, hu₀⟩ := hne
    have hall : ∀ u ∈ e, f u = f u₀ := by
      intro u hu
      by_contra hne_val
      exact hnot ⟨u, hu, u₀, hu₀, hne_val⟩
    cases hval : f u₀ with
    | false =>
      left
      intro u hu
      rw [hall u hu, hval]
    | true =>
      right
      intro u hu
      rw [hall u hu, hval]
  · rintro (hf | ht) ⟨u, hu, v, hv, huv⟩
    · exact huv ((hf u hu).trans (hf v hv).symm)
    · exact huv ((ht u hu).trans (ht v hv).symm)

private def splitFun {n : ℕ} (e : Finset (Fin n)) :
    (Fin n → Bool) ≃ (({x : Fin n // x ∈ e} → Bool) × ({x : Fin n // x ∉ e} → Bool)) where
  toFun f := (fun x => f x.1, fun x => f x.1)
  invFun p x := if hx : x ∈ e then p.1 ⟨x, hx⟩ else p.2 ⟨x, hx⟩
  left_inv f := by
    funext x
    by_cases hx : x ∈ e <;> simp [hx]
  right_inv p := by
    rcases p with ⟨g, h⟩
    ext x
    · simp [x.2]
    · simp [x.2]

private lemma card_badIn_disjoint_exact {n r : ℕ} (e : Finset (Fin n))
    (he_card : e.card = r) (hr : 1 ≤ r) (S₂ : Finset (Finset (Fin n)))
    (hdisj : ∀ e' ∈ S₂, Disjoint e e') :
    2 ^ r * (badIn e S₂).card = 2 * (goodSet S₂).card := by
  have hne : e.Nonempty := Finset.card_pos.mp (by linarith)
  let eOut : Finset ({x : Fin n // x ∉ e} → Bool) :=
    Finset.univ.filter (fun h =>
      (splitFun e).symm (fun _ => false, h) ∈ goodSet S₂)
  have hmem_good : ∀ f : Fin n → Bool,
      f ∈ goodSet S₂ ↔ (splitFun e f).2 ∈ eOut := by
    intro f
    have hagree : ∀ e' ∈ S₂, ∀ u ∈ e',
        ((splitFun e).symm (fun _ => false, (splitFun e f).2)) u = f u := by
      intro e' he' u hu
      have hu_not : u ∉ e := Finset.disjoint_right.mp (hdisj e' he') hu
      simp [splitFun, hu_not]
    constructor
    · intro hf
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [goodSet, Finset.mem_filter] at hf ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      intro e' he'
      obtain ⟨u, hu, v, hv, huv⟩ := hf.2 e' he'
      exact ⟨u, hu, v, hv, by rw [hagree e' he' u hu, hagree e' he' v hv]; exact huv⟩
    · intro hf
      rw [Finset.mem_filter] at hf
      have hf2 := hf.2
      rw [goodSet, Finset.mem_filter] at hf2 ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      intro e' he'
      obtain ⟨u, hu, v, hv, huv⟩ := hf2.2 e' he'
      exact ⟨u, hu, v, hv, by rw [← hagree e' he' u hu, ← hagree e' he' v hv]; exact huv⟩
  have hgood_image : (goodSet S₂).image (splitFun e) =
      (Finset.univ : Finset ({x : Fin n // x ∈ e} → Bool)) ×ˢ eOut := by
    ext p
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact (hmem_good f).mp hf
    · intro hp
      refine ⟨(splitFun e).symm p, ?_, (splitFun e).apply_symm_apply p⟩
      rw [hmem_good, (splitFun e).apply_symm_apply]
      exact hp
  have hcard_good : (goodSet S₂).card = 2 ^ r * eOut.card := by
    have h1 : ((goodSet S₂).image (splitFun e)).card = (goodSet S₂).card :=
      Finset.card_image_of_injective _ (splitFun e).injective
    rw [← h1, hgood_image, Finset.card_product, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_coe, he_card]
  let constPair : Finset ({x : Fin n // x ∈ e} → Bool) :=
    {fun _ => false, fun _ => true}
  have hconst_ne : (fun _ : {x : Fin n // x ∈ e} => false) ≠ (fun _ => true) := by
    intro heq
    obtain ⟨u₀, hu₀⟩ := hne
    have h := congrFun heq ⟨u₀, hu₀⟩
    cases h
  have hbad_image : (badIn e S₂).image (splitFun e) = constPair ×ˢ eOut := by
    ext p
    simp only [Finset.mem_image, Finset.mem_product, constPair, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨f, hf, rfl⟩
      have hfg : f ∈ goodSet S₂ := (Finset.mem_filter.mp hf).1
      have hnb : ¬ IsGood e f := (Finset.mem_filter.mp hf).2
      refine ⟨?_, (hmem_good f).mp hfg⟩
      rcases (not_isGood_iff hne f).mp hnb with hfalse | htrue
      · left
        funext x
        exact hfalse x.1 x.2
      · right
        funext x
        exact htrue x.1 x.2
    · rintro ⟨hp1, hp2⟩
      refine ⟨(splitFun e).symm p, ?_, (splitFun e).apply_symm_apply p⟩
      rw [badIn, Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · rw [hmem_good, (splitFun e).apply_symm_apply]
        exact hp2
      · rw [not_isGood_iff hne]
        rcases hp1 with hfalse | htrue
        · left
          intro u hu
          simp [splitFun, hu, hfalse]
        · right
          intro u hu
          simp [splitFun, hu, htrue]
  have hcard_bad : (badIn e S₂).card = 2 * eOut.card := by
    have h1 : ((badIn e S₂).image (splitFun e)).card = (badIn e S₂).card :=
      Finset.card_image_of_injective _ (splitFun e).injective
    rw [← h1, hbad_image, Finset.card_product, Finset.card_pair hconst_ne]
  rw [hcard_bad, hcard_good]
  ring

private lemma card_intersecting_le {n r Δ : ℕ} (H : Finset (Finset (Fin n)))
    (hU : H.IsUniform r) (hΔ : ∀ v : Fin n, H.hypergraphDegree v ≤ Δ)
    {e : Finset (Fin n)} (he : e ∈ H) :
    (H.filter (fun e' => ¬ Disjoint e e')).card ≤ r * Δ := by
  have hsub : H.filter (fun e' => ¬ Disjoint e e') ⊆
      e.biUnion (fun v => H.filter (fun e' => v ∈ e')) := by
    intro e' he'
    simp only [Finset.mem_filter, Finset.mem_biUnion] at he' ⊢
    rcases he' with ⟨he'H, hnd⟩
    rw [Finset.not_disjoint_iff] at hnd
    rcases hnd with ⟨v, hve, hve'⟩
    exact ⟨v, hve, he'H, hve'⟩
  calc
    (H.filter (fun e' => ¬ Disjoint e e')).card
        ≤ (e.biUnion (fun v => H.filter (fun e' => v ∈ e'))).card := Finset.card_le_card hsub
    _ ≤ ∑ v ∈ e, (H.filter (fun e' => v ∈ e')).card := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ e, Δ := Finset.sum_le_sum (fun v _ => hΔ v)
    _ = e.card * Δ := by simp
    _ = r * Δ := by rw [hU e he]

private lemma symmetric_lll {n r Δ : ℕ} (hr : 3 ≤ r) (H : Finset (Finset (Fin n)))
    (hU : H.IsUniform r) (hΔ : ∀ v : Fin n, H.hypergraphDegree v ≤ Δ)
    (hcond : 4 * (2 / (2 : ℝ) ^ r) * ((r * Δ : ℕ) : ℝ) ≤ 1) :
    0 < (goodSet H).card := by
  set p : ℝ := 2 / (2 : ℝ) ^ r
  set d : ℕ := r * Δ
  have hp_pos : 0 < p := by positivity
  have h2p_le_half : 2 * p ≤ 1 / 2 := by
    have h8 : (8 : ℝ) ≤ (2 : ℝ) ^ r := by
      have : 2 ^ 3 ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
      exact_mod_cast this
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
    have : 2 * p = 4 / (2 : ℝ) ^ r := by simp [p]; ring
    rw [this, div_le_div_iff₀ hpow_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have h1m2p_pos : 0 < 1 - 2 * p := by linarith
  have hmain : ∀ m : ℕ, ∀ S : Finset (Finset (Fin n)), S ⊆ H → S.card = m →
      0 < (goodSet S).card ∧
        ∀ e ∈ H, e ∉ S →
          (1 - 2 * p) * ((goodSet S).card : ℝ) ≤ ((goodSet (insert e S)).card : ℝ) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro S hSH hScard
      have hpos : 0 < (goodSet S).card := by
        rcases S.eq_empty_or_nonempty with rfl | hne
        · have hemp : goodSet (∅ : Finset (Finset (Fin n))) = Finset.univ := by
            ext f
            simp [goodSet]
          rw [hemp, Finset.card_univ, Fintype.card_fun, Fintype.card_bool]
          exact Nat.pos_of_ne_zero (by positivity)
        · obtain ⟨e₀, he₀⟩ := hne
          let S' := S.erase e₀
          have hS'H : S' ⊆ H := (Finset.erase_subset e₀ S).trans hSH
          have hS'card : S'.card < m := by
            rw [← hScard]
            exact Finset.card_erase_lt_of_mem he₀
          have he₀H : e₀ ∈ H := hSH he₀
          have he₀not : e₀ ∉ S' := Finset.notMem_erase e₀ S
          obtain ⟨hpos', hstep'⟩ := ih S'.card hS'card S' hS'H rfl
          have hins : insert e₀ S' = S := Finset.insert_erase he₀
          have hbound := hstep' e₀ he₀H he₀not
          rw [hins] at hbound
          have hpos_real : (0 : ℝ) < ((goodSet S').card : ℝ) := by exact_mod_cast hpos'
          have hS_real : (0 : ℝ) < ((goodSet S).card : ℝ) := by nlinarith
          exact_mod_cast hS_real
      refine ⟨hpos, ?_⟩
      intro e heH heS
      let S₁ : Finset (Finset (Fin n)) := S.filter (fun e' => ¬ Disjoint e e')
      let S₂ : Finset (Finset (Fin n)) := S.filter (fun e' => Disjoint e e')
      have hS_union : S₁ ∪ S₂ = S := by
        ext e'
        simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]
        tauto
      have hS₁₂_disj : Disjoint S₁ S₂ := by
        rw [Finset.disjoint_left]
        intro e' h1 h2
        exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have hS₁_le_d : S₁.card ≤ d := by
        have hsub : S₁ ⊆ H.filter (fun e' => ¬ Disjoint e e') := by
          intro e' he'
          exact Finset.mem_filter.mpr ⟨hSH (Finset.mem_filter.mp he').1,
            (Finset.mem_filter.mp he').2⟩
        exact le_trans (Finset.card_le_card hsub) (card_intersecting_le H hU hΔ heH)
      have hchain : ∀ A : Finset (Finset (Fin n)), A ⊆ S₁ →
          (1 - 2 * p) ^ A.card * ((goodSet S₂).card : ℝ) ≤
            ((goodSet (A ∪ S₂)).card : ℝ) := by
        intro A
        induction A using Finset.induction_on with
        | empty =>
          intro _
          simp
        | @insert a A haA ihA =>
          intro hsub
          have haS₁ : a ∈ S₁ := hsub (Finset.mem_insert_self a A)
          have hAS₁ : A ⊆ S₁ := (Finset.subset_insert a A).trans hsub
          have haH : a ∈ H := hSH (Finset.mem_filter.mp haS₁).1
          have haS₂ : a ∉ S₂ := Finset.disjoint_left.mp hS₁₂_disj haS₁
          have ha_not : a ∉ A ∪ S₂ := by
            simp only [Finset.mem_union, not_or]
            exact ⟨haA, haS₂⟩
          have hsub_S : A ∪ S₂ ⊆ S := by
            rw [← hS_union]
            exact Finset.union_subset_union_left hAS₁
          have hssub : A ∪ S₂ ⊂ S := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨hsub_S, ?_⟩
            intro heq
            have haS : a ∈ S := (Finset.mem_filter.mp haS₁).1
            rw [← heq] at haS
            exact ha_not haS
          have hcard_lt : (A ∪ S₂).card < m := by
            rw [← hScard]
            exact Finset.card_lt_card hssub
          have hIH_step := (ih (A ∪ S₂).card hcard_lt (A ∪ S₂) (hsub_S.trans hSH) rfl).2
            a haH ha_not
          have hihA := ihA hAS₁
          rw [Finset.card_insert_of_notMem haA, pow_succ', mul_assoc, Finset.insert_union]
          exact le_trans (mul_le_mul_of_nonneg_left hihA (le_of_lt h1m2p_pos)) hIH_step
      have hS_ge_S₂ : (1 - 2 * p) ^ S₁.card * ((goodSet S₂).card : ℝ) ≤ ((goodSet S).card : ℝ) := by
        have hc := hchain S₁ subset_rfl
        rwa [hS_union] at hc
      have hhalf_le : (1 : ℝ) / 2 ≤ (1 - 2 * p) ^ S₁.card := by
        have hbern : 1 - (S₁.card : ℝ) * (2 * p) ≤ (1 - 2 * p) ^ S₁.card :=
          bernoulli_sub (by linarith) S₁.card
        have hS₁_real : (S₁.card : ℝ) ≤ (d : ℝ) := by exact_mod_cast hS₁_le_d
        have hmul : (S₁.card : ℝ) * (2 * p) ≤ (d : ℝ) * (2 * p) :=
          mul_le_mul_of_nonneg_right hS₁_real (by linarith)
        linarith
      have hS₂_le_2S : ((goodSet S₂).card : ℝ) ≤ 2 * ((goodSet S).card : ℝ) := by
        have h0 : (0 : ℝ) ≤ ((goodSet S₂).card : ℝ) := Nat.cast_nonneg _
        nlinarith
      have hbad_exact : ((badIn e S₂).card : ℝ) = p * ((goodSet S₂).card : ℝ) := by
        have hex := card_badIn_disjoint_exact e (hU e heH) (by linarith) S₂
          (fun e' he' => (Finset.mem_filter.mp he').2)
        have hex_real : (2 : ℝ) ^ r * ((badIn e S₂).card : ℝ) =
            2 * ((goodSet S₂).card : ℝ) := by exact_mod_cast hex
        have hpow_ne : (2 : ℝ) ^ r ≠ 0 := by positivity
        simp only [p]
        rw [div_mul_eq_mul_div, eq_div_iff hpow_ne]
        linarith
      have hbad_sub : ((badIn e S).card : ℝ) ≤ ((badIn e S₂).card : ℝ) := by
        have hsub : S₂ ⊆ S := Finset.filter_subset _ S
        exact_mod_cast Finset.card_le_card (badIn_subset_of_subset hsub)
      have hbad_bound : ((badIn e S).card : ℝ) ≤ 2 * p * ((goodSet S).card : ℝ) := by
        calc
          ((badIn e S).card : ℝ) ≤ ((badIn e S₂).card : ℝ) := hbad_sub
          _ = p * ((goodSet S₂).card : ℝ) := hbad_exact
          _ ≤ p * (2 * ((goodSet S).card : ℝ)) :=
            mul_le_mul_of_nonneg_left hS₂_le_2S (le_of_lt hp_pos)
          _ = 2 * p * ((goodSet S).card : ℝ) := by ring
      have hsplit : ((goodSet (insert e S)).card : ℝ) + ((badIn e S).card : ℝ) =
          ((goodSet S).card : ℝ) := by
        exact_mod_cast card_goodSet_insert_add_badIn e S
      linarith
  exact (hmain H.card H subset_rfl rfl).1

private lemma colorable_two_of_goodSet_pos {n : ℕ} (H : Finset (Finset (Fin n)))
    (hpos : 0 < (goodSet H).card) :
    H.HypergraphColorable 2 := by
  obtain ⟨f, hf⟩ := Finset.card_pos.mp hpos
  have hf_good := (Finset.mem_filter.mp hf).2
  refine ⟨fun v => if f v then 1 else 0, ?_⟩
  intro e he
  obtain ⟨u, hu, v, hv, huv⟩ := hf_good e he
  refine ⟨u, hu, v, hv, ?_⟩
  cases hfu : f u <;> cases hfv : f v
  · exact absurd (hfu.trans hfv.symm) huv
  · intro heq
    simp only [hfu, hfv] at heq
    have hval := congrArg Fin.val heq
    norm_num at hval
  · intro heq
    simp only [hfu, hfv] at heq
    have hval := congrArg Fin.val heq
    norm_num at hval
  · exact absurd (hfu.trans hfv.symm) huv

end Helpers

/--
Does there exist an absolute constant $c>0$ such that, for all $r\geq 2$, in any $r$-uniform
hypergraph with chromatic number $3$ there is a vertex contained in at least $(1+c)^r$ many edges?

This was solved by Erdős and Lovász [ErLo75], who proved in particular that there is a vertex
contained in at least $\frac{2^{r-1}}{4r}$ many edges.
-/
theorem erdos_833 :
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℕ, 2 ≤ r →
    ∀ (n : ℕ) (H : Finset (Finset (Fin n))),
      H.IsUniform r → H.HasHypergraphChromaticNumber 3 →
        ∃ v : Fin n, (1 + c) ^ r ≤ (H.hypergraphDegree v : ℝ) := by
  refine ⟨(1 : ℝ) / 100, by norm_num, ?_⟩
  intro r hr n H hU hχ
  have hnot2 : ¬ H.HypergraphColorable 2 := hχ.2 2 (by norm_num)
  rcases le_or_gt r 10 with hr10 | hr11
  · obtain ⟨v, hv⟩ := exists_deg_ge_two hr H hU hnot2
    refine ⟨v, le_trans (pow_small_le_two hr10) (by exact_mod_cast hv)⟩
  · by_contra hall
    push Not at hall
    set Δ : ℕ := Finset.univ.sup (fun v : Fin n => H.hypergraphDegree v) with hΔ_def
    have hΔ_le : ∀ v : Fin n, H.hypergraphDegree v ≤ Δ := fun v =>
      Finset.le_sup (f := fun v : Fin n => H.hypergraphDegree v) (Finset.mem_univ v)
    have hΔ_lt : (Δ : ℝ) < (1 + (1 : ℝ) / 100) ^ r := by
      rcases (Finset.univ : Finset (Fin n)).eq_empty_or_nonempty with hemp | hne
      · have hΔ0 : Δ = 0 := by simp [hΔ_def, hemp]
        rw [hΔ0]
        positivity
      · obtain ⟨v₀, -, hv₀⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin n)) hne
          (fun v : Fin n => H.hypergraphDegree v)
        rw [hΔ_def, hv₀]
        exact hall v₀
    have hk_eq : r = (r - 11) + 11 := by
      have : 11 ≤ r := hr11
      exact (Nat.sub_add_cancel this).symm
    have hexp : 8 * (r : ℝ) * (1 + (1 : ℝ) / 100) ^ r ≤ (2 : ℝ) ^ r := by
      rw [hk_eq]
      exact exp_beats_linear_ge_11 (r - 11)
    have hcond : 4 * (2 / (2 : ℝ) ^ r) * ((r * Δ : ℕ) : ℝ) ≤ 1 := by
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
      have hr_nonneg : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      have hmul : 8 * (r : ℝ) * (Δ : ℝ) ≤ 8 * (r : ℝ) * (1 + (1 : ℝ) / 100) ^ r := by
        nlinarith
      have h8 : 8 * (r : ℝ) * (Δ : ℝ) ≤ (2 : ℝ) ^ r := le_trans hmul hexp
      push_cast
      rw [show 4 * (2 / (2 : ℝ) ^ r) * ((r : ℝ) * (Δ : ℝ)) =
        (8 * (r : ℝ) * (Δ : ℝ)) / (2 : ℝ) ^ r by ring]
      exact (div_le_one hpow_pos).mpr h8
    have hgood : 0 < (goodSet H).card :=
      symmetric_lll (by linarith) H hU hΔ_le hcond
    exact hnot2 (colorable_two_of_goodSet_pos H hgood)

end Erdos833

import Goldbach.Research.AdditionalProofs.PegBoard156_Erdos812DiagonalRamseyStepLower
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Sym.Card

set_option autoImplicit false

/-!
# Peg Board #156 Upgrade — Erdős's 1947 Exponential Diagonal Ramsey Lower Bound

Circle-Back Round 3 upgrade of `PegBoard156_Erdos812DiagonalRamseyStepLower.lean`, reusing the
exact upstream `NoCliqueOfSize` and `NoIndepOfSize` definitions in 100% pure discrete `ℕ` / `Finset`
(zero probability library, zero `ℝ` / `ℂ` imports):

1. **Exact Edge-Space Cardinality (`card_offDiag_sym2_fin`, `card_edgesIn`):**
   Models labeled simple graphs on `Fin n` canonically via edge-indicator colorings
   `c : {e : Sym2 (Fin n) // ¬ e.IsDiag} → Bool`, proving `Fintype.card = Nat.choose n 2` for the
   off-diagonal edge type and `Nat.choose S.card 2` for edges inside any vertex subset `S`.
2. **Exact Monochromatic Coloring Count (`card_monoColorings`):**
   For every vertex subset `S` and color `b : Bool`, the number of edge colorings making `S`
   monochromatic of color `b` is exactly `2 ^ (Nat.choose n 2 - Nat.choose S.card 2)`.
3. **Erdős (1947) Pure-`ℕ` Counting Theorem (`erdos_1947_ramsey_counting_lower`):**
   Whenever `2 * Nat.choose n k < 2 ^ Nat.choose k 2`, there exists `G : SimpleGraph (Fin n)` with
   `NoCliqueOfSize G k ∧ NoIndepOfSize G k`.
4. **Explicit Exponential Diagonal Ramsey Lower Bound (`erdos_1947_exponential_ramsey_lower`):**
   For every `k ≥ 3`, proves `2 * Nat.choose (2 ^ (k / 2)) k < 2 ^ Nat.choose k 2`, giving an
   explicit `(K_k, I_k)`-free graph on `2 ^ (k / 2)` vertices (`R(k, k) > 2 ^ (k / 2)`),
   plus strict dominance over Peg Board #156's quadratic `(k - 1) ^ 2`-vertex bound for all
   `k ≥ 10` (`erdos_1947_strictly_beats_quadratic`) and via `2 ^ (k / 2)` for all `k ≥ 18`.
-/

namespace ExactFlickerTheorem.Research.PegBoardCircleBack3

open Finset
open ExactFlickerTheorem.Research.PegBoardSprint30

/-! ## Section 1: Off-Diagonal `Sym2` Edge Space & Exact Subset Edge Counting -/

/-- The canonical type of undirected loopless edges on `Fin n`. -/
abbrev OffDiagEdge (n : ℕ) := {e : Sym2 (Fin n) // ¬ e.IsDiag}

/-- A 2-coloring of all edges of `K_n`. -/
abbrev EdgeColoring (n : ℕ) := OffDiagEdge n → Bool

/-- Underlying vertex pair of a `Sym2 (Fin n)` element as a `Finset (Fin n)`. -/
private def edgeVerts {n : ℕ} (e : Sym2 (Fin n)) : Finset (Fin n) :=
  Sym2.lift ⟨fun u v => ({u, v} : Finset (Fin n)), fun u v => Finset.pair_comm u v⟩ e

@[simp] private lemma edgeVerts_mk {n : ℕ} (u v : Fin n) :
    edgeVerts s(u, v) = ({u, v} : Finset (Fin n)) := rfl

private lemma mem_edgeVerts_iff {n : ℕ} (e : Sym2 (Fin n)) (x : Fin n) :
    x ∈ edgeVerts e ↔ x ∈ e := by
  induction e using Sym2.ind with
  | _ u v =>
      simp [edgeVerts, Sym2.mem_iff]

private lemma card_edgeVerts_of_not_isDiag {n : ℕ} {e : Sym2 (Fin n)} (h : ¬ e.IsDiag) :
    (edgeVerts e).card = 2 := by
  induction e using Sym2.ind with
  | _ u v =>
      have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using h
      exact Finset.card_pair huv

private lemma edgeVerts_injective {n : ℕ} : Function.Injective (@edgeVerts n) := by
  intro e₁ e₂ h
  induction e₁ using Sym2.ind with
  | _ u₁ v₁ =>
      induction e₂ using Sym2.ind with
      | _ u₂ v₂ =>
          simp only [edgeVerts_mk] at h
          have hu₁ : u₁ ∈ ({u₂, v₂} : Finset (Fin n)) := by rw [← h]; simp
          have hv₁ : v₁ ∈ ({u₂, v₂} : Finset (Fin n)) := by rw [← h]; simp
          have hu₂ : u₂ ∈ ({u₁, v₁} : Finset (Fin n)) := by rw [h]; simp
          have hv₂ : v₂ ∈ ({u₁, v₁} : Finset (Fin n)) := by rw [h]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu₁ hv₁ hu₂ hv₂
          rw [Sym2.eq_iff]
          rcases hu₁ with rfl | rfl
          · rcases hv₁ with rfl | rfl
            · rcases hv₂ with rfl | rfl <;> simp
            · exact Or.inl ⟨rfl, rfl⟩
          · rcases hv₁ with rfl | rfl
            · exact Or.inr ⟨rfl, rfl⟩
            · rcases hu₂ with rfl | rfl <;> simp

/-- Finset of all loopless edges whose endpoints both belong to `S`. -/
def edgesIn {n : ℕ} (S : Finset (Fin n)) : Finset (OffDiagEdge n) :=
  Finset.univ.filter (fun e => ∀ v ∈ e.val, v ∈ S)

/-- Exact count of edges inside any vertex subset `S ⊆ Fin n`: `|edgesIn S| = Nat.choose |S| 2`. -/
theorem card_edgesIn {n : ℕ} (S : Finset (Fin n)) :
    (edgesIn S).card = Nat.choose S.card 2 := by
  rw [← Finset.card_powersetCard 2 S]
  refine Finset.card_bij (fun e _ => edgeVerts e.val) ?_ ?_ ?_
  · intro e he
    have hsub : ∀ v ∈ e.val, v ∈ S := (Finset.mem_filter.mp he).2
    refine Finset.mem_powersetCard.mpr ⟨fun v hv => hsub v ((mem_edgeVerts_iff e.val v).mp hv),
      card_edgeVerts_of_not_isDiag e.property⟩
  · intro e₁ _ e₂ _ h
    exact Subtype.ext (edgeVerts_injective h)
  · intro t ht
    obtain ⟨htsub, htcard⟩ := Finset.mem_powersetCard.mp ht
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp htcard
    have hnd : ¬ (s(u, v)).IsDiag := by simpa [Sym2.mk_isDiag_iff] using huv
    refine ⟨⟨s(u, v), hnd⟩, ?_, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx => ?_⟩
    have hx' : x ∈ ({u, v} : Finset (Fin n)) := (mem_edgeVerts_iff s(u, v) x).mpr hx
    exact htsub hx'

/-- Exact cardinality of the off-diagonal edge type `{e : Sym2 (Fin n) // ¬ e.IsDiag}`. -/
theorem card_offDiag_sym2_fin (n : ℕ) :
    Fintype.card {e : Sym2 (Fin n) // ¬ e.IsDiag} = Nat.choose n 2 := by
  have huniv : edgesIn (Finset.univ : Finset (Fin n)) = Finset.univ := by
    ext e
    simp [edgesIn]
  have h := card_edgesIn (Finset.univ : Finset (Fin n))
  rw [huniv, Finset.card_univ, Finset.card_univ, Fintype.card_fin] at h
  exact h

/-- Exact number of 2-edge-colorings of `K_n`: `2 ^ Nat.choose n 2`. -/
theorem card_edgeColoring (n : ℕ) :
    Fintype.card (EdgeColoring n) = 2 ^ Nat.choose n 2 := by
  rw [Fintype.card_fun, Fintype.card_bool, card_offDiag_sym2_fin]

/-! ## Section 2: Graph Extraction & Exact Monochromatic Coloring Count -/

/-- Simple graph on `Fin n` whose edges are precisely the `true`-colored edges of `c`. -/
def graphOfColoring {n : ℕ} (c : EdgeColoring n) : SimpleGraph (Fin n) where
  Adj u v := ∃ h : ¬ (s(u, v)).IsDiag, c ⟨s(u, v), h⟩ = true
  symm := ⟨fun _ _ ⟨h, hc⟩ =>
    ⟨by simpa [Sym2.eq_swap] using h, by simpa [Sym2.eq_swap] using hc⟩⟩
  loopless := ⟨fun u ⟨h, _⟩ => h (Sym2.mk_isDiag_iff.mpr rfl)⟩

/-- All edge colorings of `K_n` that assign color `b` to every edge inside `S`. -/
def monoColorings {n : ℕ} (S : Finset (Fin n)) (b : Bool) : Finset (EdgeColoring n) :=
  Finset.univ.filter (fun c => ∀ e ∈ edgesIn S, c e = b)

/-- **Exact Monochromatic Coloring Count:**
For every vertex subset `S ⊆ Fin n` and color `b : Bool`, the number of edge colorings making `S`
monochromatic of color `b` is `2 ^ (Nat.choose n 2 - Nat.choose S.card 2)`. -/
theorem card_monoColorings {n : ℕ} (S : Finset (Fin n)) (b : Bool) :
    (monoColorings S b).card = 2 ^ (Nat.choose n 2 - Nat.choose S.card 2) := by
  let eEquiv : {c : EdgeColoring n // c ∈ monoColorings S b} ≃
      ({e : OffDiagEdge n // e ∉ edgesIn S} → Bool) :=
    { toFun := fun c e => c.val e.val
      invFun := fun g =>
        ⟨fun e => if h : e ∈ edgesIn S then b else g ⟨e, h⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e he => by simp only [he, ↓reduceDIte]⟩⟩
      left_inv := fun c => by
        apply Subtype.ext
        funext e
        dsimp
        by_cases he : e ∈ edgesIn S
        · simp only [he]
          exact ((Finset.mem_filter.mp c.property).2 e he).symm
        · simp [he]
      right_inv := fun g => by
        funext e
        dsimp
        simp only [e.property, ↓reduceDIte] }
  calc (monoColorings S b).card
      = Fintype.card {c : EdgeColoring n // c ∈ monoColorings S b} := (Fintype.card_coe _).symm
    _ = Fintype.card ({e : OffDiagEdge n // e ∉ edgesIn S} → Bool) := Fintype.card_congr eEquiv
    _ = 2 ^ Fintype.card {e : OffDiagEdge n // e ∉ edgesIn S} := by
          rw [Fintype.card_fun, Fintype.card_bool]
    _ = 2 ^ (Fintype.card (OffDiagEdge n) - Fintype.card {e : OffDiagEdge n // e ∈ edgesIn S}) := by
          rw [Fintype.card_subtype_compl]
    _ = 2 ^ (Nat.choose n 2 - Nat.choose S.card 2) := by
          rw [Fintype.card_coe, card_offDiag_sym2_fin, card_edgesIn]

/-! ## Section 3: Erdős (1947) Pure-`ℕ` Counting Theorem -/

private lemma card_biUnion_monoColorings_le {n k : ℕ} (b : Bool) :
    (((Finset.univ : Finset (Fin n)).powersetCard k).biUnion (fun S => monoColorings S b)).card ≤
      Nat.choose n k * 2 ^ (Nat.choose n 2 - Nat.choose k 2) := by
  calc (((Finset.univ : Finset (Fin n)).powersetCard k).biUnion (fun S => monoColorings S b)).card
      ≤ ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, (monoColorings S b).card :=
          Finset.card_biUnion_le
    _ = ∑ _S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          2 ^ (Nat.choose n 2 - Nat.choose k 2) := by
          refine Finset.sum_congr rfl fun S hS => ?_
          rw [card_monoColorings, (Finset.mem_powersetCard.mp hS).2]
    _ = Nat.choose n k * 2 ^ (Nat.choose n 2 - Nat.choose k 2) := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul]

/-- **Erdős's 1947 Pure-`ℕ` Counting Lower Bound (`erdos_1947_ramsey_counting_lower`):**
Whenever `2 * Nat.choose n k < 2 ^ Nat.choose k 2`, the union of all colorings containing a
monochromatic `K_k` or `I_k` has strictly fewer than `2 ^ Nat.choose n 2` elements, yielding an
explicit `(K_k, I_k)`-free simple graph on `Fin n`. -/
theorem erdos_1947_ramsey_counting_lower (n k : ℕ)
    (h : 2 * Nat.choose n k < 2 ^ Nat.choose k 2) :
    ∃ G : SimpleGraph (Fin n), NoCliqueOfSize G k ∧ NoIndepOfSize G k := by
  by_cases hkn : k ≤ n
  · let badCliques : Finset (EdgeColoring n) :=
      ((Finset.univ : Finset (Fin n)).powersetCard k).biUnion (fun S => monoColorings S true)
    let badIndeps : Finset (EdgeColoring n) :=
      ((Finset.univ : Finset (Fin n)).powersetCard k).biUnion (fun S => monoColorings S false)
    let bad : Finset (EdgeColoring n) := badCliques ∪ badIndeps
    have hch_le : Nat.choose k 2 ≤ Nat.choose n 2 := Nat.choose_le_choose 2 hkn
    have hpow_pos : 0 < 2 ^ (Nat.choose n 2 - Nat.choose k 2) := by positivity
    have hbad_lt : bad.card < (Finset.univ : Finset (EdgeColoring n)).card := by
      have h1 : badCliques.card ≤ Nat.choose n k * 2 ^ (Nat.choose n 2 - Nat.choose k 2) :=
        card_biUnion_monoColorings_le true
      have h2 : badIndeps.card ≤ Nat.choose n k * 2 ^ (Nat.choose n 2 - Nat.choose k 2) :=
        card_biUnion_monoColorings_le false
      have h3 : bad.card ≤ (2 * Nat.choose n k) * 2 ^ (Nat.choose n 2 - Nat.choose k 2) := by
        calc bad.card
            ≤ badCliques.card + badIndeps.card := Finset.card_union_le _ _
          _ ≤ Nat.choose n k * 2 ^ (Nat.choose n 2 - Nat.choose k 2) +
                Nat.choose n k * 2 ^ (Nat.choose n 2 - Nat.choose k 2) := Nat.add_le_add h1 h2
          _ = (2 * Nat.choose n k) * 2 ^ (Nat.choose n 2 - Nat.choose k 2) := by ring
      have h4 :
          (2 * Nat.choose n k) * 2 ^ (Nat.choose n 2 - Nat.choose k 2) <
            2 ^ Nat.choose k 2 * 2 ^ (Nat.choose n 2 - Nat.choose k 2) :=
        Nat.mul_lt_mul_of_pos_right h hpow_pos
      have h5 :
          2 ^ Nat.choose k 2 * 2 ^ (Nat.choose n 2 - Nat.choose k 2) = 2 ^ Nat.choose n 2 := by
        rw [← pow_add, Nat.add_sub_of_le hch_le]
      rw [Finset.card_univ, card_edgeColoring]
      exact lt_of_le_of_lt h3 (h5 ▸ h4)
    have hne : (Finset.univ \ bad).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have hsub : (Finset.univ : Finset (EdgeColoring n)) ⊆ bad := Finset.sdiff_eq_empty_iff_subset.mp hempty
      exact not_lt_of_ge (Finset.card_le_card hsub) hbad_lt
    obtain ⟨c, hc⟩ := hne
    have hc_not_bad : c ∉ bad := (Finset.mem_sdiff.mp hc).2
    refine ⟨graphOfColoring c, ?_, ?_⟩
    · intro f hinj
      let S : Finset (Fin n) := Finset.univ.image f
      have hS_mem : S ∈ (Finset.univ : Finset (Fin n)).powersetCard k :=
        Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]⟩
      have hc_not_mono : c ∉ monoColorings S true := by
        intro hm
        exact hc_not_bad (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨S, hS_mem, hm⟩))
      have hex : ∃ e ∈ edgesIn S, c e ≠ true := by
        by_contra hall
        push Not at hall
        exact hc_not_mono (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩)
      obtain ⟨⟨e, hnd⟩, he_mem, hce⟩ := hex
      have he_sub : ∀ v ∈ e, v ∈ S := (Finset.mem_filter.mp he_mem).2
      induction e using Sym2.ind with
      | _ u v =>
          have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using hnd
          obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (he_sub u (Sym2.mem_mk_left u v))
          obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (he_sub v (Sym2.mem_mk_right u v))
          subst hi; subst hj
          refine ⟨i, j, fun hij => huv (congrArg f hij), ?_⟩
          rintro ⟨hnd', hc'⟩
          exact hce hc'
    · intro f hinj
      let S : Finset (Fin n) := Finset.univ.image f
      have hS_mem : S ∈ (Finset.univ : Finset (Fin n)).powersetCard k :=
        Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]⟩
      have hc_not_mono : c ∉ monoColorings S false := by
        intro hm
        exact hc_not_bad (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨S, hS_mem, hm⟩))
      have hex : ∃ e ∈ edgesIn S, c e ≠ false := by
        by_contra hall
        push Not at hall
        exact hc_not_mono (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩)
      obtain ⟨⟨e, hnd⟩, he_mem, hce⟩ := hex
      have hce_true : c ⟨e, hnd⟩ = true := by
        cases hval : c ⟨e, hnd⟩
        · exact absurd hval hce
        · rfl
      have he_sub : ∀ v ∈ e, v ∈ S := (Finset.mem_filter.mp he_mem).2
      induction e using Sym2.ind with
      | _ u v =>
          obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (he_sub u (Sym2.mem_mk_left u v))
          obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (he_sub v (Sym2.mem_mk_right u v))
          subst hi; subst hj
          exact ⟨i, j, hnd, hce_true⟩
  · refine ⟨⊥, ?_, ?_⟩
    · intro f hinj
      have hle := Fintype.card_le_of_injective f hinj
      rw [Fintype.card_fin, Fintype.card_fin] at hle
      exact absurd hle hkn
    · intro f hinj
      have hle := Fintype.card_le_of_injective f hinj
      rw [Fintype.card_fin, Fintype.card_fin] at hle
      exact absurd hle hkn

/-! ## Section 4: Explicit Exponential Lower Bound (`R(k, k) > 2 ^ (k / 2)`) & Comparison -/

private lemma two_pow_lt_factorial {k : ℕ} (hk : 4 ≤ k) : 2 ^ k < k.factorial := by
  induction k, hk using Nat.le_induction with
  | base => norm_num [Nat.factorial]
  | succ m hm ih =>
      rw [pow_succ', Nat.factorial_succ]
      have hm2 : 2 ≤ m + 1 := by linarith
      calc 2 * 2 ^ m
          < 2 * m.factorial := Nat.mul_lt_mul_of_pos_left ih (by norm_num)
        _ ≤ (m + 1) * m.factorial := Nat.mul_le_mul_right m.factorial hm2

private lemma erdos_1947_exponent_bound {k : ℕ} (hk : 2 ≤ k) :
    1 + (k / 2) * k ≤ Nat.choose k 2 + k := by
  have hdiv : 2 * (k / 2) ≤ k := Nat.mul_div_le k 2
  have hchoose_succ : Nat.choose (k + 1) 2 = Nat.choose k 2 + k := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]
  have htwo_choose : 2 * Nat.choose (k + 1) 2 = (k + 1) * k := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm (k + 1) k]
    exact Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd
  have h2le : 2 * (1 + (k / 2) * k) ≤ 2 * (Nat.choose k 2 + k) := by
    rw [← hchoose_succ, htwo_choose]
    have hmul : (2 * (k / 2)) * k ≤ k * k := Nat.mul_le_mul_right k hdiv
    nlinarith
  linarith

private lemma two_mul_choose_lt_of_pow_bound {n k : ℕ}
    (h : 2 * n ^ k < 2 ^ Nat.choose k 2 * k.factorial) :
    2 * Nat.choose n k < 2 ^ Nat.choose k 2 := by
  have hfac_pos : 0 < k.factorial := Nat.factorial_pos k
  have hdesc_eq : Nat.choose n k * k.factorial = Nat.descFactorial n k := by
    rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
  have hdesc_le : Nat.descFactorial n k ≤ n ^ k := Nat.descFactorial_le_pow n k
  have hmul_lt : (2 * Nat.choose n k) * k.factorial < 2 ^ Nat.choose k 2 * k.factorial := by
    calc (2 * Nat.choose n k) * k.factorial
        = 2 * (Nat.choose n k * k.factorial) := by ring
      _ = 2 * Nat.descFactorial n k := by rw [hdesc_eq]
      _ ≤ 2 * n ^ k := Nat.mul_le_mul_left 2 hdesc_le
      _ < 2 ^ Nat.choose k 2 * k.factorial := h
  exact Nat.lt_of_mul_lt_mul_right hmul_lt

/-- Exact pure-`ℕ` inequality `2 * Nat.choose (2 ^ (k / 2)) k < 2 ^ Nat.choose k 2` for all `k ≥ 3`. -/
theorem erdos_1947_choose_bound {k : ℕ} (hk : 3 ≤ k) :
    2 * Nat.choose (2 ^ (k / 2)) k < 2 ^ Nat.choose k 2 := by
  rcases eq_or_lt_of_le hk with rfl | hgt
  · norm_num [Nat.choose]
  · have hk4 : 4 ≤ k := hgt
    apply two_mul_choose_lt_of_pow_bound
    have hexp : 1 + (k / 2) * k ≤ Nat.choose k 2 + k := erdos_1947_exponent_bound (by linarith)
    have hfac : 2 ^ k < k.factorial := two_pow_lt_factorial hk4
    have hpow_pos : 0 < 2 ^ Nat.choose k 2 := by positivity
    calc 2 * (2 ^ (k / 2)) ^ k
        = 2 ^ 1 * 2 ^ ((k / 2) * k) := by rw [pow_one, ← pow_mul]
      _ = 2 ^ (1 + (k / 2) * k) := (pow_add 2 1 ((k / 2) * k)).symm
      _ ≤ 2 ^ (Nat.choose k 2 + k) := Nat.pow_le_pow_right (by norm_num) hexp
      _ = 2 ^ Nat.choose k 2 * 2 ^ k := pow_add 2 (Nat.choose k 2) k
      _ < 2 ^ Nat.choose k 2 * k.factorial := Nat.mul_lt_mul_of_pos_left hfac hpow_pos

/-- **Erdős's 1947 Exponential Diagonal Ramsey Lower Bound (`R(k, k) > 2 ^ (k / 2)`):**
For every `k ≥ 3`, there exists a `(K_k, I_k)`-free simple graph on `2 ^ (k / 2)` vertices. -/
theorem erdos_1947_exponential_ramsey_lower {k : ℕ} (hk : 3 ≤ k) :
    ∃ G : SimpleGraph (Fin (2 ^ (k / 2))), NoCliqueOfSize G k ∧ NoIndepOfSize G k :=
  erdos_1947_ramsey_counting_lower (2 ^ (k / 2)) k (erdos_1947_choose_bound hk)

/-- Explicit threshold where `2 ^ (k / 2)` strictly exceeds `(k - 1) ^ 2 + 1`: all `k ≥ 18`. -/
theorem two_pow_half_gt_pred_sq_succ {k : ℕ} (hk : 18 ≤ k) :
    (k - 1) ^ 2 + 1 < 2 ^ (k / 2) := by
  have hm_ge : 9 ≤ k / 2 := Nat.le_div_iff_mul_le (by norm_num) |>.mpr (by linarith)
  have haux : ∀ m : ℕ, 9 ≤ m → (2 * m) ^ 2 + 1 < 2 ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ r hr ih =>
        have hstep : (2 * (r + 1)) ^ 2 + 1 ≤ 2 * ((2 * r) ^ 2 + 1) := by nlinarith
        calc (2 * (r + 1)) ^ 2 + 1
            ≤ 2 * ((2 * r) ^ 2 + 1) := hstep
          _ < 2 * 2 ^ r := Nat.mul_lt_mul_of_pos_left ih (by norm_num)
          _ = 2 ^ (r + 1) := (pow_succ' 2 r).symm
  have h1 : k - 1 ≤ 2 * (k / 2) := by
    have hrem : k % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt k (by norm_num))
    have hdiv : 2 * (k / 2) + k % 2 = k := Nat.div_add_mod k 2
    have hsub : k - 1 + 1 = k := Nat.sub_add_cancel (by linarith)
    linarith
  have hsq : (k - 1) ^ 2 + 1 ≤ (2 * (k / 2)) ^ 2 + 1 := by nlinarith
  exact lt_of_le_of_lt hsq (haux (k / 2) hm_ge)

/-- **Strict Dominance over Peg Board #156's Quadratic Bound for ALL `k ≥ 10`:**
For every `k ≥ 10`, Erdős's 1947 counting theorem produces a `(K_k, I_k)`-free graph on
`(k - 1) ^ 2 + 1` vertices (and `2 ^ (k / 2) > (k - 1) ^ 2 + 1` vertices for `k ≥ 18`),
strictly beating the `(k - 1) ^ 2`-vertex quadratic construction of Peg Board #156. -/
theorem erdos_1947_strictly_beats_quadratic {k : ℕ} (hk : 10 ≤ k) :
    ∃ G : SimpleGraph (Fin ((k - 1) ^ 2 + 1)), NoCliqueOfSize G k ∧ NoIndepOfSize G k := by
  apply erdos_1947_ramsey_counting_lower ((k - 1) ^ 2 + 1) k
  by_cases h18 : 18 ≤ k
  · have hlt : (k - 1) ^ 2 + 1 < 2 ^ (k / 2) := two_pow_half_gt_pred_sq_succ h18
    have hmono : Nat.choose ((k - 1) ^ 2 + 1) k ≤ Nat.choose (2 ^ (k / 2)) k :=
      Nat.choose_le_choose k (Nat.le_of_lt hlt)
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 hmono) (erdos_1947_choose_bound (by linarith))
  · have hle17 : k ≤ 17 := Nat.le_of_lt_succ (Nat.lt_of_not_ge h18)
    apply two_mul_choose_lt_of_pow_bound
    have hcases :
        k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 := by
      rcases eq_or_lt_of_le hk with rfl | h11; · exact Or.inl rfl
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt h11) with rfl | h12; · exact Or.inr (Or.inl rfl)
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt h12) with rfl | h13; · exact Or.inr (Or.inr (Or.inl rfl))
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt h13) with rfl | h14; · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt h14) with rfl | h15; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt h15) with rfl | h16; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt h16) with rfl | h17; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (le_antisymm hle17 (Nat.succ_le_of_lt h17))))))))
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [Nat.choose, Nat.factorial]

end ExactFlickerTheorem.Research.PegBoardCircleBack3

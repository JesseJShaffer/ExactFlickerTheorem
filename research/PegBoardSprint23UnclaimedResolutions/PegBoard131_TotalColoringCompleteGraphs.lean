import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Nat.ModEq
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Zify

/-!
# Peg Board #131 — Exact Total Chromatic Number of Complete Graphs `K_n` (Behzad–Vizing)

*Upstream target:* `FormalConjectures/Wikipedia/TotalColoringConjecture.lean`
(`total_coloring_conjecture.variants.complete_graph`, unclaimed `research solved`, Behzad 1965 /
Vizing 1968 / Yap 1996).

## Main Results

Using the exact upstream definitions of `IsTotalColoring`, `TotalColorable`, and
`totalChromaticNumber`:

1. `totalColorable_completeGraph_odd`: For every odd `n`, `K_n` is totally `n`-colorable via
   the explicit modular construction `c(i) = 2i mod n`, `c({i, j}) = (i + j) mod n`.
2. `totalColorable_completeGraph_succ`: By restricting the odd `(n + 1)`-coloring along
   `Fin n ↪ Fin (n + 1)`, every even `K_n` is totally `(n + 1)`-colorable.
3. `le_totalChromaticNumber_completeGraph`: Every nonempty `K_n` requires at least `n` total
   colors (vertex `0` plus its `n - 1` incident edges receive `n` distinct colors).
4. `succ_le_totalChromaticNumber_completeGraph_even`: Every even `K_n` (`n ≥ 2`) requires at
   least `n + 1` total colors (double-counting color classes of disjoint edges against
   `2 |E(K_n)| = n (n - 1)`).
5. **Exact Behzad–Vizing Characterization:**
   - `totalChromaticNumber_completeGraph_zero : totalChromaticNumber (completeGraph (Fin 0)) = 0`
   - `totalChromaticNumber_completeGraph_odd : Odd n → totalChromaticNumber (completeGraph (Fin n)) = n`
   - `totalChromaticNumber_completeGraph_even : 2 ≤ n → Even n → totalChromaticNumber (completeGraph (Fin n)) = n + 1`
6. **Full Upstream Resolution (`total_coloring_conjecture_complete_graph`):**
   `∀ n : ℕ, totalChromaticNumber (completeGraph (Fin n)) ≤ (completeGraph (Fin n)).maxDegree + 2`.

## Companion Status
- The complete-graph variant (`total_coloring_conjecture.variants.complete_graph`) and its exact
  Behzad–Vizing value (`n` for odd `n`, `n + 1` for even `n ≥ 2`) are **proved unconditionally** here.
- The general Total Coloring Conjecture (`∀ G, χ''(G) ≤ Δ(G) + 2`) remains **OPEN**.
-/

open SimpleGraph

namespace PegBoard131_TotalColoringCompleteGraphs

/-! ### Exact Upstream Definitions (`TotalColouring.lean`) -/

/-- A function `c` on the vertices and edges of `G` is a **total coloring** if adjacent vertices,
distinct incident edges, and each vertex with its incident edges all receive different colors. -/
def IsTotalColoring {V : Type*} (G : SimpleGraph V) {ι : Type*} (c : V ⊕ G.edgeSet → ι) : Prop :=
  (∀ u v, G.Adj u v → c (Sum.inl u) ≠ c (Sum.inl v)) ∧
  (∀ e f : G.edgeSet, e ≠ f → (∃ v, v ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V)) →
    c (Sum.inr e) ≠ c (Sum.inr f)) ∧
  (∀ (v : V) (e : G.edgeSet), v ∈ (e : Sym2 V) → c (Sum.inl v) ≠ c (Sum.inr e))

/-- `G` is **totally `n`-colorable** if it has a total coloring with `n` colors. -/
def TotalColorable {V : Type*} (G : SimpleGraph V) (n : ℕ) : Prop :=
  ∃ c : V ⊕ G.edgeSet → Fin n, IsTotalColoring G c

/-- The **total chromatic number** `χ''(G)`: the least number of colors in a total coloring. -/
noncomputable def totalChromaticNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {n | TotalColorable G n}

/-! ### Modular Arithmetic Helpers -/

private lemma mod_add_cancel {a b c n : ℕ} (ha : a < n) (hb : b < n)
    (h : (c + a) % n = (c + b) % n) : a = b := by
  have hme : c + a ≡ c + b [MOD n] := h
  have hcancel : a ≡ b [MOD n] := Nat.ModEq.add_left_cancel' c hme
  change a % n = b % n at hcancel
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hcancel

private lemma coprime_two_of_odd {n : ℕ} (hodd : Odd n) : Nat.Coprime 2 n := by
  refine Nat.prime_two.coprime_iff_not_dvd.mpr ?_
  intro h2
  rcases hodd with ⟨k, rfl⟩
  rcases h2 with ⟨m, hm⟩
  have hmod := congrArg (· % 2) hm
  rw [Nat.mul_add_mod, Nat.mul_mod_right] at hmod
  norm_num at hmod

private lemma mod_two_mul_cancel {a b n : ℕ} (hodd : Odd n) (ha : a < n) (hb : b < n)
    (h : (2 * a) % n = (2 * b) % n) : a = b := by
  have hme : 2 * a ≡ 2 * b [MOD n] := h
  have hcancel : a ≡ b [MOD n] := Nat.ModEq.cancel_left_of_coprime (coprime_two_of_odd hodd).symm hme
  change a % n = b % n at hcancel
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hcancel

/-! ### Upper Bounds: Explicit Construction for Odd `n` and Restriction for Even `n` -/

/-- Explicit `n`-color total coloring of `K_n` for odd `n`:
`c(i) = 2i mod n` on vertices and `c({i, j}) = (i + j) mod n` on edges. -/
def oddCompleteColoring (n : ℕ) (hn : 0 < n) :
    Fin n ⊕ (completeGraph (Fin n)).edgeSet → Fin n
  | Sum.inl i => ⟨(2 * i.1) % n, Nat.mod_lt _ hn⟩
  | Sum.inr e =>
      Sym2.lift ⟨fun i j : Fin n => ⟨(i.1 + j.1) % n, Nat.mod_lt _ hn⟩,
        fun i j => by ext; simp [add_comm]⟩ e.1

theorem isTotalColoring_oddCompleteColoring {n : ℕ} (hodd : Odd n) :
    IsTotalColoring (completeGraph (Fin n)) (oddCompleteColoring n (by rcases hodd with ⟨k, rfl⟩; linarith)) := by
  have hn : 0 < n := by rcases hodd with ⟨k, rfl⟩; linarith
  refine ⟨?_, ?_, ?_⟩
  · -- Adjacent vertices receive distinct colors.
    intro u v huv heq
    have hval : (2 * u.1) % n = (2 * v.1) % n := congrArg Fin.val heq
    have huv_eq : u = v := Fin.ext (mod_two_mul_cancel hodd u.2 v.2 hval)
    exact huv huv_eq
  · -- Distinct incident edges receive distinct colors.
    rintro ⟨e, he⟩ ⟨f, hf⟩ hef ⟨v, hve, hvf⟩ hcol
    induction e using Sym2.ind with
    | _ a b =>
      induction f using Sym2.ind with
      | _ c d =>
        have hval : (a.1 + b.1) % n = (c.1 + d.1) % n := congrArg Fin.val hcol
        rw [Sym2.mem_iff] at hve hvf
        have hsym : s(a, b) = s(c, d) := by
          rcases hve with rfl | rfl <;> rcases hvf with rfl | rfl
          · have hbd : b = d := Fin.ext (mod_add_cancel b.2 d.2 hval)
            subst hbd; rfl
          · have hbc : b = c := Fin.ext (mod_add_cancel b.2 c.2 (by rwa [add_comm c.1 v.1] at hval))
            subst hbc; exact Sym2.eq_swap
          · have had : a = d := Fin.ext (mod_add_cancel a.2 d.2 (by rwa [add_comm a.1 v.1] at hval))
            subst had; exact Sym2.eq_swap
          · have hac : a = c := Fin.ext (mod_add_cancel a.2 c.2
              (by rwa [add_comm a.1 v.1, add_comm c.1 v.1] at hval))
            subst hac; rfl
        exact hef (Subtype.ext hsym)
  · -- A vertex and any incident edge receive distinct colors.
    rintro v ⟨e, he⟩ hve hcol
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := he
      have hval : (v.1 + v.1) % n = (a.1 + b.1) % n := by
        have h1 : (2 * v.1) % n = (a.1 + b.1) % n := congrArg Fin.val hcol
        rwa [two_mul] at h1
      rw [Sym2.mem_iff] at hve
      rcases hve with rfl | rfl
      · exact hab (Fin.ext (mod_add_cancel v.2 b.2 hval))
      · exact hab.symm (Fin.ext (mod_add_cancel v.2 a.2 (by rwa [add_comm a.1 v.1] at hval)))

theorem totalColorable_completeGraph_odd {n : ℕ} (hodd : Odd n) :
    TotalColorable (completeGraph (Fin n)) n :=
  ⟨oddCompleteColoring n (by rcases hodd with ⟨k, rfl⟩; linarith),
    isTotalColoring_oddCompleteColoring hodd⟩

/-- Monotonicity of total colorability for complete graphs: `K_m ↪ K_n` for `m ≤ n`. -/
theorem totalColorable_completeGraph_of_le {m n k : ℕ} (hmn : m ≤ n)
    (hc : TotalColorable (completeGraph (Fin n)) k) :
    TotalColorable (completeGraph (Fin m)) k := by
  rcases hc with ⟨c, hvc, hec, hinc⟩
  let emb : Fin m → Fin n := Fin.castLE hmn
  have hemb_inj : Function.Injective emb := Fin.castLE_injective hmn
  let mapEdge : (completeGraph (Fin m)).edgeSet → (completeGraph (Fin n)).edgeSet := fun e =>
    ⟨Sym2.map emb e.1, by
      rcases e with ⟨e', he'⟩
      induction e' using Sym2.ind with
      | _ a b =>
        show emb a ≠ emb b
        exact fun h => he' (hemb_inj h)⟩
  have hmapEdge_inj : Function.Injective mapEdge := by
    intro e f h
    have h1 : Sym2.map emb e.1 = Sym2.map emb f.1 := congrArg Subtype.val h
    exact Subtype.ext (Sym2.map.injective hemb_inj h1)
  refine ⟨fun x => match x with
    | Sum.inl v => c (Sum.inl (emb v))
    | Sum.inr e => c (Sum.inr (mapEdge e)), ?_, ?_, ?_⟩
  · intro u v huv
    exact hvc (emb u) (emb v) (fun h => huv (hemb_inj h))
  · intro e f hef ⟨v, hve, hvf⟩
    exact hec (mapEdge e) (mapEdge f) (fun h => hef (hmapEdge_inj h))
      ⟨emb v, Sym2.mem_map.mpr ⟨v, hve, rfl⟩, Sym2.mem_map.mpr ⟨v, hvf, rfl⟩⟩
  · intro v e hve
    exact hinc (emb v) (mapEdge e) (Sym2.mem_map.mpr ⟨v, hve, rfl⟩)

theorem totalColorable_completeGraph_even {n : ℕ} (heven : Even n) :
    TotalColorable (completeGraph (Fin n)) (n + 1) := by
  have hodd : Odd (n + 1) := Even.add_one heven
  exact totalColorable_completeGraph_of_le (Nat.le_succ n) (totalColorable_completeGraph_odd hodd)

theorem totalColorable_completeGraph_zero :
    TotalColorable (completeGraph (Fin 0)) 0 := by
  refine ⟨fun x => match x with
    | Sum.inl v => Fin.elim0 v
    | Sum.inr e => False.elim (by
      rcases e with ⟨e', _⟩
      induction e' using Sym2.ind with
      | _ a _ => exact Fin.elim0 a), ?_, ?_, ?_⟩
  · intro u; exact Fin.elim0 u
  · rintro ⟨e, _⟩; induction e using Sym2.ind with | _ a _ => exact Fin.elim0 a
  · intro v; exact Fin.elim0 v

/-! ### Exact Lower Bounds: General `n ≤ χ''(K_n)` and Even `n + 1 ≤ χ''(K_n)` -/

theorem le_of_totalColorable_completeGraph {n k : ℕ} (hn : 0 < n)
    (hc : TotalColorable (completeGraph (Fin n)) k) : n ≤ k := by
  rcases hc with ⟨c, _, hec, hinc⟩
  let v₀ : Fin n := ⟨0, hn⟩
  let f : Fin n → Fin k := fun u =>
    if h : u = v₀ then c (Sum.inl v₀)
    else c (Sum.inr ⟨s(v₀, u), Ne.symm h⟩)
  have hf_inj : Function.Injective f := by
    intro u w huw
    by_cases hu : u = v₀ <;> by_cases hw : w = v₀
    · exact hu.trans hw.symm
    · exfalso
      simp only [f, hu, hw, ↓reduceDIte] at huw
      exact hinc v₀ ⟨s(v₀, w), Ne.symm hw⟩ (Sym2.mem_mk_left v₀ w) huw
    · exfalso
      simp only [f, hu, hw, ↓reduceDIte] at huw
      exact hinc v₀ ⟨s(v₀, u), Ne.symm hu⟩ (Sym2.mem_mk_left v₀ u) huw.symm
    · simp only [f, hu, hw, ↓reduceDIte] at huw
      by_contra hne
      have hsym_ne : (⟨s(v₀, u), Ne.symm hu⟩ : (completeGraph (Fin n)).edgeSet) ≠
          ⟨s(v₀, w), Ne.symm hw⟩ := by
        intro heq
        have h1 : s(v₀, u) = s(v₀, w) := congrArg Subtype.val heq
        rw [Sym2.eq_iff] at h1
        rcases h1 with ⟨_, huw'⟩ | ⟨hv_w, _⟩
        · exact hne huw'
        · exact hw hv_w.symm
      exact hec _ _ hsym_ne ⟨v₀, Sym2.mem_mk_left v₀ u, Sym2.mem_mk_left v₀ w⟩ huw
  have hcard := Fintype.card_le_of_injective f hf_inj
  simpa using hcard

theorem completeGraph_degree (n : ℕ) (v : Fin n) :
    (completeGraph (Fin n)).degree v = n - 1 := by
  have hnb : (completeGraph (Fin n)).neighborFinset v = Finset.univ.erase v := by
    ext u
    simp [ne_comm]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_erase_of_mem (Finset.mem_univ v),
    Finset.card_univ, Fintype.card_fin]

theorem completeGraph_maxDegree (n : ℕ) :
    (completeGraph (Fin n)).maxDegree = n - 1 := by
  simp

private lemma completeGraph_twice_card_edgeSet (n : ℕ) :
    2 * Fintype.card (completeGraph (Fin n)).edgeSet = n * (n - 1) := by
  have hhs := SimpleGraph.sum_degrees_eq_twice_card_edges (completeGraph (Fin n))
  have hsum : ∑ v : Fin n, (completeGraph (Fin n)).degree v = n * (n - 1) := by
    simp
  have hcard_eq : (completeGraph (Fin n)).edgeFinset.card =
      Fintype.card (completeGraph (Fin n)).edgeSet := by
    exact Set.toFinset_card _
  linarith

/-- For every even `n ≥ 2`, `K_n` is NOT totally `n`-colorable. -/
theorem not_totalColorable_completeGraph_even {n : ℕ} (hn2 : 2 ≤ n) (heven : Even n) :
    ¬ TotalColorable (completeGraph (Fin n)) n := by
  rcases heven with ⟨m, rfl⟩
  have hm1 : 1 ≤ m := by linarith
  rintro ⟨c, hvc, hec, hinc⟩
  -- Vertex coloring `v ↦ c (Sum.inl v)` is injective on `Fin (m + m)`, hence bijective.
  have hv_inj : Function.Injective (fun v : Fin (m + m) => c (Sum.inl v)) := by
    intro u v huv
    by_contra hne
    exact hvc u v hne huv
  have hv_surj : Function.Surjective (fun v : Fin (m + m) => c (Sum.inl v)) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hv_inj, rfl⟩ |>.2
  -- For every color `col`, its edge color class `E_col` has cardinality at most `m - 1`.
  let E_col : Fin (m + m) → Finset (completeGraph (Fin (m + m))).edgeSet :=
    fun col => Finset.univ.filter (fun e => c (Sum.inr e) = col)
  have hE_bound : ∀ col : Fin (m + m), (E_col col).card ≤ m - 1 := by
    intro col
    obtain ⟨v_col, hv_col⟩ := hv_surj col
    let S : (completeGraph (Fin (m + m))).edgeSet → Finset (Fin (m + m)) :=
      fun e => Finset.univ.filter (fun u => u ∈ (e : Sym2 (Fin (m + m))))
    have hS_card : ∀ e : (completeGraph (Fin (m + m))).edgeSet, (S e).card = 2 := by
      rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := he
        have hSeq : S ⟨s(a, b), he⟩ = {a, b} := by
          ext u
          simp [S, Sym2.mem_iff]
        rw [hSeq, Finset.card_pair hab]
    have hS_disj : Set.PairwiseDisjoint (E_col col : Set _) S := by
      intro e he f hf hef
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro u hue huf
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hue huf
      simp only [E_col, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at he hf
      exact hec e f hef ⟨u, hue, huf⟩ (he.trans hf.symm)
    have hS_sub : (E_col col).biUnion S ⊆ Finset.univ.erase v_col := by
      intro u hu
      rw [Finset.mem_biUnion] at hu
      rcases hu with ⟨e, he_mem, huS⟩
      simp only [E_col, Finset.mem_filter, Finset.mem_univ, true_and] at he_mem
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at huS
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ u⟩
      intro huv
      subst huv
      exact hinc u e huS (hv_col.trans he_mem.symm)
    have hbi_card : ((E_col col).biUnion S).card = ∑ e ∈ E_col col, (S e).card :=
      Finset.card_biUnion hS_disj
    have hsum2 : ∑ e ∈ E_col col, (S e).card = 2 * (E_col col).card := by
      simp [hS_card, mul_comm]
    have herase : (Finset.univ.erase v_col).card = m + m - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ v_col), Finset.card_univ, Fintype.card_fin]
    have hle : 2 * (E_col col).card ≤ m + m - 1 := by
      calc 2 * (E_col col).card = ((E_col col).biUnion S).card := by rw [hbi_card, hsum2]
        _ ≤ (Finset.univ.erase v_col).card := Finset.card_le_card hS_sub
        _ = m + m - 1 := herase
    zify [hm1, show 1 ≤ m + m by linarith] at hle ⊢
    linarith
  -- Sum over all `m + m` colors to contradict `2 |E(K_{2m})| = 2m(2m - 1)`.
  have hsum_part : ∑ col : Fin (m + m), (E_col col).card =
      Fintype.card (completeGraph (Fin (m + m))).edgeSet := by
    have h := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (completeGraph (Fin (m + m))).edgeSet))
      (t := (Finset.univ : Finset (Fin (m + m))))
      (f := fun e => c (Sum.inr e))
      (fun _ _ => Finset.mem_univ _)
    simpa [E_col] using h.symm
  have hsum_le : ∑ col : Fin (m + m), (E_col col).card ≤ (m + m) * (m - 1) := by
    calc ∑ col : Fin (m + m), (E_col col).card
        ≤ ∑ _col : Fin (m + m), (m - 1) := Finset.sum_le_sum (fun col _ => hE_bound col)
      _ = (m + m) * (m - 1) := by simp
  have h2E := completeGraph_twice_card_edgeSet (m + m)
  have hbound : (m + m) * (m + m - 1) ≤ 2 * ((m + m) * (m - 1)) := by linarith
  zify [hm1, show 1 ≤ m + m by linarith] at hbound
  nlinarith

/-! ### Exact Behzad–Vizing Characterization & Upstream Conjecture Closure -/

theorem totalChromaticNumber_completeGraph_zero :
    totalChromaticNumber (completeGraph (Fin 0)) = 0 :=
  Nat.eq_zero_of_le_zero (Nat.sInf_le totalColorable_completeGraph_zero)

theorem totalChromaticNumber_completeGraph_odd {n : ℕ} (hodd : Odd n) :
    totalChromaticNumber (completeGraph (Fin n)) = n := by
  have hn : 0 < n := by rcases hodd with ⟨k, rfl⟩; linarith
  apply le_antisymm
  · exact Nat.sInf_le (totalColorable_completeGraph_odd hodd)
  · exact le_csInf ⟨n, totalColorable_completeGraph_odd hodd⟩
      (fun k hk => le_of_totalColorable_completeGraph hn hk)

theorem totalChromaticNumber_completeGraph_even {n : ℕ} (hn2 : 2 ≤ n) (heven : Even n) :
    totalChromaticNumber (completeGraph (Fin n)) = n + 1 := by
  have hn : 0 < n := by linarith
  apply le_antisymm
  · exact Nat.sInf_le (totalColorable_completeGraph_even heven)
  · refine le_csInf ⟨n + 1, totalColorable_completeGraph_even heven⟩ ?_
    intro k hk
    have hle : n ≤ k := le_of_totalColorable_completeGraph hn hk
    have hne : k ≠ n := fun hkn => not_totalColorable_completeGraph_even hn2 heven (hkn ▸ hk)
    exact Nat.succ_le_of_lt (lt_of_le_of_ne hle hne.symm)

/-- **Full Upstream Resolution (`FormalConjectures/Wikipedia/TotalColoringConjecture.lean`):**
Every complete graph `K_n` satisfies Behzad–Vizing's bound `χ''(K_n) ≤ Δ(K_n) + 2`. -/
theorem total_coloring_conjecture_complete_graph (n : ℕ) :
    totalChromaticNumber (completeGraph (Fin n)) ≤ (completeGraph (Fin n)).maxDegree + 2 := by
  rw [completeGraph_maxDegree]
  cases n with
  | zero =>
    rw [totalChromaticNumber_completeGraph_zero]
    norm_num
  | succ m =>
    rcases Nat.even_or_odd (m + 1) with heven | hodd
    · have hm2 : 2 ≤ m + 1 := by
        rcases heven with ⟨k, hk⟩
        have hk1 : 1 ≤ k := by linarith
        linarith
      rw [totalChromaticNumber_completeGraph_even hm2 heven]
      simp only [Nat.add_sub_cancel]
      linarith
    · rw [totalChromaticNumber_completeGraph_odd hodd]
      simp only [Nat.add_sub_cancel]
      linarith

end PegBoard131_TotalColoringCompleteGraphs

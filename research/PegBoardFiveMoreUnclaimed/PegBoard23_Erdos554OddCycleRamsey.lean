import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Peg Board Point #23 — Erdős Problem 554 (Odd Cycle Multicolour Ramsey Lower Bound)

Unconditional pure-discrete Lean 4.36 proof of `Erdos554.erdos_554.variants.lower_bound`
from `FormalConjectures/ErdosProblems/554.lean`:

  `theorem erdos_554.variants.lower_bound :`
  `  ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, 1 ≤ k →`
  `    n * 2 ^ k + 1 ≤ multicolourGraphRamsey k (cycleGraph (2 * n + 1))`

Proof (Bondy–Erdős 1973 / Erdős–Graham 1975):
1. Multicolour Ramsey existence (`exists_multicolour_ramsey_complete`): By strong induction
   on `∑ i : Fin k, r i`, every `k`-colouring of sufficiently large `K_N` contains a
   monochromatic `K_{r i}` in some colour `i`. Specialising to `r i = 2 * n + 1` gives
   nonemptiness of the Ramsey-forcing set in `sInf`.
2. Doubling lower bound (`exists_oddCycle_free_coloring`): By induction on `k ≥ 1`,
   construct a `k`-edge-colouring of `K_{n * 2 ^ k}` with no monochromatic `C_{2n+1}`.
   - Base `k = 1`: `n * 2 ^ 1 = 2 * n < 2 * n + 1`, so no injective map `Fin (2*n+1) → Fin (2*n)`
     exists.
   - Step `k → k + 1`: Partition `Fin (n * 2 ^ (k + 1))` into two halves of size `n * 2 ^ k`
     via `x ↦ x / M` and `x ↦ x % M`. Colour intra-half edges using the IH colouring on
     `Fin k` and all cross-half edges with the new colour `Fin.last k`. Any monochromatic
     `C_{2n+1}` in an old colour stays inside one half (connectedness), contradicting IH;
     any monochromatic `C_{2n+1}` in the new colour alternates halves around the odd cycle,
     forcing `half (φ 0) = half (φ (2*n)) ≠ half (φ 0)`.
-/

namespace SimpleGraph

/--
The `k`-colour Ramsey number `multicolourGraphRamsey k G` is the minimum number of vertices `n`
such that every `k`-colouring of the edges of the complete graph on `n` vertices contains a
monochromatic copy of `G`.
-/
noncomputable def multicolourGraphRamsey {α : Type*} [Fintype α] (k : ℕ) (G : SimpleGraph α) : ℕ :=
  sInf {n : ℕ | ∀ C : TopEdgeLabeling (Fin n) (Fin k), ∃ i, G.IsContained (C.labelGraph i)}

end SimpleGraph

namespace Erdos554

open SimpleGraph

section MulticolourRamseyExistence

private def copy_of_le_top {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
    (φ : Copy (completeGraph α) H) : Copy G H where
  toHom :=
    { toFun := φ
      map_rel' := fun {_ _} hab => φ.toHom.map_rel (G.ne_of_adj hab) }
  injective' := φ.injective

private def copy_completeGraph_zero {W : Type*} (H : SimpleGraph W) :
    Copy (completeGraph (Fin 0)) H where
  toHom :=
    { toFun := Fin.elim0
      map_rel' := fun {a} => a.elim0 }
  injective' := fun a => a.elim0

private def copy_of_pullback {V W K : Type*} {α : Type*} {G : SimpleGraph α}
    {C : TopEdgeLabeling W K} {e : V ↪ W} {i : K}
    (φ : Copy G ((C.pullback e).labelGraph i)) : Copy G (C.labelGraph i) where
  toHom :=
    { toFun := fun x => e (φ x)
      map_rel' := by
        intro a b hab
        have h1 := φ.toHom.map_rel hab
        rw [TopEdgeLabeling.labelGraph_adj] at h1 ⊢
        obtain ⟨hne, hcol⟩ := h1
        refine ⟨e.injective.ne hne, ?_⟩
        exact hcol }
  injective' := e.injective.comp φ.injective

private def extend_completeGraph_copy {N : ℕ} {K : Type*} {C : TopEdgeLabeling (Fin N) K}
    {i : K} {m : ℕ} {v₀ : Fin N} {e : Fin m ↪ Fin N}
    (hv₀ : ∀ y : Fin m, e y ≠ v₀)
    (hcol₀ : ∀ (y : Fin m) (h : v₀ ≠ e y), C.get v₀ (e y) h = i)
    {r : ℕ} (φ : Copy (completeGraph (Fin r)) ((C.pullback e).labelGraph i)) :
    Copy (completeGraph (Fin (r + 1))) (C.labelGraph i) := by
  let g : Fin (r + 1) → Fin N := Fin.lastCases v₀ (fun x => e (φ x))
  have hginj : Function.Injective g := by
    intro a b
    refine Fin.lastCases ?_ ?_ a
    · refine Fin.lastCases (fun _ => rfl) ?_ b
      intro y hy
      simp only [g, Fin.lastCases_last, Fin.lastCases_castSucc] at hy
      exact False.elim (hv₀ (φ y) hy.symm)
    · intro x
      refine Fin.lastCases ?_ ?_ b
      · intro hx
        simp only [g, Fin.lastCases_last, Fin.lastCases_castSucc] at hx
        exact False.elim (hv₀ (φ x) hx)
      · intro y hxy
        simp only [g, Fin.lastCases_castSucc] at hxy
        exact congrArg Fin.castSucc (φ.injective (e.injective hxy))
  refine
    { toHom :=
        { toFun := g
          map_rel' := ?_ }
      injective' := hginj }
  intro a b
  refine Fin.lastCases ?_ ?_ a
  · refine Fin.lastCases ?_ ?_ b
    · intro hEq
      exact False.elim (hEq rfl)
    · intro y hab
      rw [TopEdgeLabeling.labelGraph_adj]
      refine ⟨hginj.ne hab, ?_⟩
      simp only [g, Fin.lastCases_last, Fin.lastCases_castSucc]
      exact hcol₀ (φ y) _
  · intro x
    refine Fin.lastCases ?_ ?_ b
    · intro hab
      rw [TopEdgeLabeling.labelGraph_adj]
      refine ⟨hginj.ne hab, ?_⟩
      simp only [g, Fin.lastCases_last, Fin.lastCases_castSucc]
      rw [EdgeLabeling.get_comm]
      exact hcol₀ (φ x) _
    · intro y hab
      rw [TopEdgeLabeling.labelGraph_adj]
      refine ⟨hginj.ne hab, ?_⟩
      simp only [g, Fin.lastCases_castSucc]
      have hxy : x ≠ y := fun h => hab (congrArg Fin.castSucc h)
      have hadj := φ.toHom.map_rel hxy
      rw [TopEdgeLabeling.labelGraph_adj] at hadj
      obtain ⟨_, hget⟩ := hadj
      exact hget

private lemma exists_emb_of_card_le {N m : ℕ} {S : Finset (Fin N)} (hm : m ≤ S.card) :
    ∃ e : Fin m ↪ Fin N, ∀ x : Fin m, e x ∈ S := by
  let eqv : Fin S.card ≃ S := (S.equivFin).symm
  let e : Fin m ↪ Fin N :=
    { toFun := fun x => (eqv (Fin.castLE hm x)).1
      inj' := fun a b hab => by
        have hsub : eqv (Fin.castLE hm a) = eqv (Fin.castLE hm b) := Subtype.ext hab
        have hcast : Fin.castLE hm a = Fin.castLE hm b := eqv.injective hsub
        exact Fin.castLE_injective hm hcast }
  exact ⟨e, fun x => (eqv (Fin.castLE hm x)).2⟩

private lemma exists_multicolour_ramsey_complete_aux {k : ℕ} (hk : 1 ≤ k) :
    ∀ s : ℕ, ∀ r : Fin k → ℕ, (∑ i : Fin k, r i) = s →
      ∃ N : ℕ, ∀ C : TopEdgeLabeling (Fin N) (Fin k),
        ∃ i : Fin k, (completeGraph (Fin (r i))).IsContained (C.labelGraph i) := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro r hrs
    by_cases hzero : ∃ i₀ : Fin k, r i₀ = 0
    · obtain ⟨i₀, hi₀⟩ := hzero
      refine ⟨0, fun C => ⟨i₀, ?_⟩⟩
      rw [hi₀]
      exact ⟨copy_completeGraph_zero (C.labelGraph i₀)⟩
    · have hpos : ∀ i : Fin k, 1 ≤ r i := by
        intro i
        have hne : r i ≠ 0 := fun h => hzero ⟨i, h⟩
        exact Nat.pos_of_ne_zero hne
      have hsub : ∀ i : Fin k,
          ∃ N : ℕ, ∀ C : TopEdgeLabeling (Fin N) (Fin k),
            ∃ j : Fin k, (completeGraph (Fin (Function.update r i (r i - 1) j))).IsContained
              (C.labelGraph j) := by
        intro i
        have hsum_lt : (∑ j : Fin k, Function.update r i (r i - 1) j) < s := by
          have hupd : (∑ j : Fin k, Function.update r i (r i - 1) j) + 1 = ∑ j : Fin k, r j := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
              ← Finset.add_sum_erase _ r (Finset.mem_univ i)]
            have hrest : ∑ x ∈ Finset.univ.erase i, Function.update r i (r i - 1) x =
                ∑ x ∈ Finset.univ.erase i, r x := by
              refine Finset.sum_congr rfl ?_
              intro x hx
              exact Function.update_of_ne (Finset.ne_of_mem_erase hx) _ r
            rw [Function.update_self, hrest]
            have hri : (r i - 1) + 1 = r i := Nat.sub_add_cancel (hpos i)
            calc r i - 1 + ∑ x ∈ Finset.univ.erase i, r x + 1
                = (r i - 1 + 1) + ∑ x ∈ Finset.univ.erase i, r x := by ring
              _ = r i + ∑ x ∈ Finset.univ.erase i, r x := by rw [hri]
          rw [hrs] at hupd
          rw [← hupd]
          exact Nat.lt_succ_self _
        exact ih _ hsum_lt (Function.update r i (r i - 1)) rfl
      let Ns : Fin k → ℕ := fun i => Classical.choose (hsub i)
      have hNs : ∀ i : Fin k, ∀ C : TopEdgeLabeling (Fin (Ns i)) (Fin k),
          ∃ j : Fin k, (completeGraph (Fin (Function.update r i (r i - 1) j))).IsContained
            (C.labelGraph j) :=
        fun i => Classical.choose_spec (hsub i)
      let M : ℕ := ∑ i : Fin k, Ns i
      refine ⟨M + 1, fun C => ?_⟩
      let v₀ : Fin (M + 1) := ⟨0, Nat.succ_pos M⟩
      let col : Fin M → Fin k := fun x =>
        C.get v₀ ⟨x.1 + 1, Nat.succ_lt_succ x.2⟩
          (fun h => Nat.zero_ne_add_one x.1 (congrArg Fin.val h))
      let bucket : Fin k → Finset (Fin M) := fun i => Finset.univ.filter (fun x => col x = i)
      have hsum_buckets : ∑ i : Fin k, (bucket i).card = M := by
        have hcard := Finset.card_eq_sum_card_fiberwise
          (f := col) (s := (Finset.univ : Finset (Fin M))) (t := (Finset.univ : Finset (Fin k)))
          (fun x _ => Finset.mem_univ (col x))
        rw [Finset.card_univ, Fintype.card_fin] at hcard
        exact hcard.symm
      have hex_bucket : ∃ i₀ : Fin k, Ns i₀ ≤ (bucket i₀).card := by
        by_contra hnone
        have hlt : ∀ i ∈ (Finset.univ : Finset (Fin k)), (bucket i).card < Ns i := by
          intro i _
          by_contra hge
          exact hnone ⟨i, Nat.le_of_not_lt hge⟩
        have hne_univ : (Finset.univ : Finset (Fin k)).Nonempty :=
          ⟨⟨0, hk⟩, Finset.mem_univ _⟩
        have hsum_lt : (∑ i : Fin k, (bucket i).card) < ∑ i : Fin k, Ns i :=
          Finset.sum_lt_sum_of_nonempty hne_univ hlt
        rw [hsum_buckets] at hsum_lt
        exact Nat.lt_irrefl M hsum_lt
      obtain ⟨i₀, hi₀_card⟩ := hex_bucket
      obtain ⟨e₀, he₀⟩ := exists_emb_of_card_le hi₀_card
      let shift : Fin M ↪ Fin (M + 1) :=
        { toFun := fun x => ⟨x.1 + 1, Nat.succ_lt_succ x.2⟩
          inj' := fun a b hab => Fin.ext (Nat.succ.inj (congrArg Fin.val hab)) }
      let e : Fin (Ns i₀) ↪ Fin (M + 1) := e₀.trans shift
      have hv₀_ne : ∀ y : Fin (Ns i₀), e y ≠ v₀ := by
        intro y hy
        exact Nat.succ_ne_zero (e₀ y).1 (congrArg Fin.val hy)
      have hcol₀ : ∀ (y : Fin (Ns i₀)) (h : v₀ ≠ e y), C.get v₀ (e y) h = i₀ := by
        intro y h
        have hmem := he₀ y
        exact (Finset.mem_filter.mp hmem).2
      obtain ⟨j, ⟨φ⟩⟩ := hNs i₀ (C.pullback e)
      by_cases hji : j = i₀
      · subst hji
        refine ⟨j, ?_⟩
        have hupd_eq : Function.update r j (r j - 1) j = r j - 1 := Function.update_self j _ r
        let φ' : Copy (completeGraph (Fin (r j - 1))) ((C.pullback e).labelGraph j) :=
          hupd_eq ▸ φ
        have hfull := extend_completeGraph_copy hv₀_ne hcol₀ φ'
        have hrj : r j - 1 + 1 = r j := Nat.sub_add_cancel (hpos j)
        exact ⟨hrj ▸ hfull⟩
      · refine ⟨j, ?_⟩
        have hupd_eq : Function.update r i₀ (r i₀ - 1) j = r j :=
          Function.update_of_ne hji _ r
        let φ' : Copy (completeGraph (Fin (r j))) ((C.pullback e).labelGraph j) :=
          hupd_eq ▸ φ
        exact ⟨copy_of_pullback φ'⟩

private lemma exists_multicolour_ramsey_cycle (n k : ℕ) (hk : 1 ≤ k) :
    ∃ N : ℕ, ∀ C : TopEdgeLabeling (Fin N) (Fin k),
      ∃ i : Fin k, (cycleGraph (2 * n + 1)).IsContained (C.labelGraph i) := by
  obtain ⟨N, hN⟩ := exists_multicolour_ramsey_complete_aux hk
    (∑ _ : Fin k, (2 * n + 1)) (fun _ => 2 * n + 1) rfl
  refine ⟨N, fun C => ?_⟩
  obtain ⟨i, ⟨φ⟩⟩ := hN C
  exact ⟨i, ⟨copy_of_le_top φ⟩⟩

end MulticolourRamseyExistence

section OddCycleDoublingLowerBound

private lemma cycleGraph_adj_succ {n : ℕ} {a : ℕ} (ha : a + 1 < 2 * n + 1) :
    (cycleGraph (2 * n + 1)).Adj ⟨a, Nat.lt_of_succ_lt ha⟩ ⟨a + 1, ha⟩ := by
  rw [cycleGraph_adj']
  right
  rw [Fin.sub_val_of_le]
  · change a + 1 - a = 1
    exact Nat.add_sub_cancel_left a 1
  · exact Nat.le_succ a

private lemma cycleGraph_adj_zero_last {n : ℕ} (hn : 1 ≤ n) :
    (cycleGraph (2 * n + 1)).Adj ⟨0, Nat.succ_pos (2 * n)⟩ ⟨2 * n, Nat.lt_succ_self (2 * n)⟩ := by
  rw [cycleGraph_adj']
  left
  change (2 * n + 1 - 2 * n + 0) % (2 * n + 1) = 1
  have h1 : 2 * n + 1 - 2 * n + 0 = 1 := by
    rw [Nat.add_zero, Nat.add_sub_cancel_left]
  rw [h1]
  have hlt : 1 < 2 * n + 1 := by
    have h2 : 2 ≤ 2 * n := by
      calc 2 = 2 * 1 := by ring
        _ ≤ 2 * n := Nat.mul_le_mul_left 2 hn
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.le_trans h2 (Nat.le_succ _))
  exact Nat.mod_eq_of_lt hlt

private lemma fin2_eq_of_ne_of_ne {a b c : Fin 2} (hab : a ≠ b) (hbc : b ≠ c) : a = c := by
  fin_cases a <;> fin_cases b <;> fin_cases c
  · exact False.elim (hab rfl)
  · exact False.elim (hab rfl)
  · rfl
  · exact False.elim (hbc rfl)
  · exact False.elim (hbc rfl)
  · rfl
  · exact False.elim (hab rfl)
  · exact False.elim (hab rfl)

private lemma exists_oddCycle_free_coloring {n : ℕ} (hn : 1 ≤ n) :
    ∀ d : ℕ, ∃ C : TopEdgeLabeling (Fin (n * 2 ^ (d + 1))) (Fin (d + 1)),
      ∀ i : Fin (d + 1), ¬ (cycleGraph (2 * n + 1)).IsContained (C.labelGraph i) := by
  intro d
  induction d with
  | zero =>
    let C : TopEdgeLabeling (Fin (n * 2 ^ 1)) (Fin 1) :=
      EdgeLabeling.mk (fun _ _ _ => (0 : Fin 1)) (fun _ _ _ => rfl)
    refine ⟨C, fun i ⟨φ⟩ => ?_⟩
    have hle := Fintype.card_le_of_injective φ φ.injective
    rw [Fintype.card_fin, Fintype.card_fin] at hle
    have hpow : n * 2 ^ 1 = 2 * n := by ring
    rw [hpow] at hle
    exact Nat.not_succ_le_self (2 * n) hle
  | succ d ih =>
    obtain ⟨C₀, hC₀⟩ := ih
    let M : ℕ := n * 2 ^ (d + 1)
    have hM_pos : 0 < M := Nat.mul_pos hn (Nat.pow_pos (Nat.succ_pos 1))
    have h2M : n * 2 ^ (d + 2) = M * 2 := by
      change n * 2 ^ (d + 2) = n * 2 ^ (d + 1) * 2
      ring
    let half : Fin (n * 2 ^ (d + 2)) → Fin 2 := fun x =>
      ⟨x.1 / M, Nat.div_lt_of_lt_mul (h2M ▸ x.2)⟩
    let idx : Fin (n * 2 ^ (d + 2)) → Fin M := fun x =>
      ⟨x.1 % M, Nat.mod_lt x.1 hM_pos⟩
    have hpair_inj : ∀ {x y : Fin (n * 2 ^ (d + 2))},
        half x = half y → idx x = idx y → x = y := by
      intro x y h1 h2
      apply Fin.ext
      have hd : x.1 / M = y.1 / M := congrArg Fin.val h1
      have hm : x.1 % M = y.1 % M := congrArg Fin.val h2
      calc x.1 = M * (x.1 / M) + x.1 % M := (Nat.div_add_mod x.1 M).symm
        _ = M * (y.1 / M) + y.1 % M := by rw [hd, hm]
        _ = y.1 := Nat.div_add_mod y.1 M
    have hidx_ne : ∀ {x y : Fin (n * 2 ^ (d + 2))},
        x ≠ y → half x = half y → idx x ≠ idx y := by
      intro x y hxy hhalf hidx
      exact hxy (hpair_inj hhalf hidx)
    let f : ∀ x y : Fin (n * 2 ^ (d + 2)), (⊤ : SimpleGraph _).Adj x y → Fin (d + 2) :=
      fun x y hxy =>
        if hhalf : half x = half y then
          Fin.castSucc (C₀.get (idx x) (idx y) (hidx_ne hxy hhalf))
        else
          Fin.last (d + 1)
    have hf_symm : ∀ (x y : Fin (n * 2 ^ (d + 2))) (hxy : (⊤ : SimpleGraph _).Adj x y),
        f y x hxy.symm = f x y hxy := by
      intro x y hxy
      dsimp only [f]
      by_cases hhalf : half x = half y
      · rw [dite_eq_left_of_eq_true (eq_true hhalf), dite_eq_left_of_eq_true (eq_true hhalf.symm)]
        exact congrArg Fin.castSucc (C₀.get_comm (idx x) (idx y) _)
      · have hne' : ¬ (half y = half x) := fun h => hhalf h.symm
        rw [dite_eq_right_of_eq_false (eq_false hhalf), dite_eq_right_of_eq_false (eq_false hne')]
    let C : TopEdgeLabeling (Fin (n * 2 ^ (d + 2))) (Fin (d + 2)) :=
      EdgeLabeling.mk f hf_symm
    refine ⟨C, fun i => ?_⟩
    refine Fin.lastCases ?_ ?_ i
    · -- New colour `Fin.last (d + 1)`: all edges of `φ` must cross halves
      rintro ⟨φ⟩
      have hcross : ∀ u v : Fin (2 * n + 1), (cycleGraph (2 * n + 1)).Adj u v →
          half (φ u) ≠ half (φ v) := by
        intro u v huv hsame
        have hadj := φ.toHom.map_rel huv
        rw [TopEdgeLabeling.labelGraph_adj] at hadj
        obtain ⟨hne, hget⟩ := hadj
        change C.get (φ u) (φ v) hne = Fin.last (d + 1) at hget
        have hval : C.get (φ u) (φ v) hne = f (φ u) (φ v) hne := EdgeLabeling.get_mk f hf_symm _ _ _
        rw [hval] at hget
        dsimp only [f] at hget
        rw [dite_eq_left_of_eq_true (eq_true hsame)] at hget
        exact Fin.castSucc_ne_last _ hget
      have halt : ∀ m : ℕ, (hm : m < 2 * n + 1) →
          (m % 2 = 0 → half (φ ⟨m, hm⟩) = half (φ ⟨0, Nat.succ_pos (2 * n)⟩)) ∧
          (m % 2 = 1 → half (φ ⟨m, hm⟩) ≠ half (φ ⟨0, Nat.succ_pos (2 * n)⟩)) := by
        intro m
        induction m with
        | zero =>
          intro _
          exact ⟨fun _ => rfl, fun h => False.elim (Nat.zero_ne_one h)⟩
        | succ m ihm =>
          intro hm
          have hm0 : m < 2 * n + 1 := Nat.lt_of_succ_lt hm
          obtain ⟨heven, hodd⟩ := ihm hm0
          have hstep : half (φ ⟨m, hm0⟩) ≠ half (φ ⟨m + 1, hm⟩) :=
            hcross _ _ (cycleGraph_adj_succ hm)
          constructor
          · intro hmod
            have hm_mod : m % 2 = 1 := by
              have hlt2 : m % 2 < 2 := Nat.mod_lt m (Nat.succ_pos 1)
              cases h : m % 2 with
              | zero =>
                have hsucc : (m + 1) % 2 = 1 := by
                  rw [Nat.add_mod, h]
                rw [hsucc] at hmod
                exact False.elim (Nat.zero_ne_one hmod.symm)
              | succ t =>
                cases ht : t with
                | zero => rfl
                | succ u =>
                  rw [h, ht] at hlt2
                  exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 2 u) hlt2)
            exact (fin2_eq_of_ne_of_ne (hodd hm_mod).symm hstep).symm
          · intro hmod
            have hm_mod : m % 2 = 0 := by
              have hlt2 : m % 2 < 2 := Nat.mod_lt m (Nat.succ_pos 1)
              cases h : m % 2 with
              | zero => rfl
              | succ t =>
                cases ht : t with
                | zero =>
                  have hsucc : (m + 1) % 2 = 0 := by
                    rw [Nat.add_mod, h, ht]
                  rw [hsucc] at hmod
                  exact False.elim (Nat.zero_ne_one hmod)
                | succ u =>
                  rw [h, ht] at hlt2
                  exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 2 u) hlt2)
            rw [heven hm_mod] at hstep
            exact hstep.symm
      have h2n_even : (2 * n) % 2 = 0 := Nat.mul_mod_right 2 n
      have hsame_end :
          half (φ ⟨2 * n, Nat.lt_succ_self (2 * n)⟩) = half (φ ⟨0, Nat.succ_pos (2 * n)⟩) :=
        (halt (2 * n) (Nat.lt_succ_self (2 * n))).1 h2n_even
      have hdiff_end :
          half (φ ⟨0, Nat.succ_pos (2 * n)⟩) ≠ half (φ ⟨2 * n, Nat.lt_succ_self (2 * n)⟩) :=
        hcross _ _ (cycleGraph_adj_zero_last hn)
      exact hdiff_end hsame_end.symm
    · -- Old colour `Fin.castSucc j`: all edges of `φ` stay in one half, contradicting IH
      intro j
      rintro ⟨φ⟩
      have hsame_edge : ∀ u v : Fin (2 * n + 1), (cycleGraph (2 * n + 1)).Adj u v →
          half (φ u) = half (φ v) ∧ (C₀.labelGraph j).Adj (idx (φ u)) (idx (φ v)) := by
        intro u v huv
        have hadj := φ.toHom.map_rel huv
        rw [TopEdgeLabeling.labelGraph_adj] at hadj
        obtain ⟨hne, hget⟩ := hadj
        change C.get (φ u) (φ v) hne = Fin.castSucc j at hget
        have hval : C.get (φ u) (φ v) hne = f (φ u) (φ v) hne := EdgeLabeling.get_mk f hf_symm _ _ _
        rw [hval] at hget
        dsimp only [f] at hget
        by_cases hhalf : half (φ u) = half (φ v)
        · rw [dite_eq_left_of_eq_true (eq_true hhalf)] at hget
          have hj_eq : C₀.get (idx (φ u)) (idx (φ v)) (hidx_ne hne hhalf) = j :=
            Fin.castSucc_injective (d + 1) hget
          refine ⟨hhalf, ?_⟩
          rw [TopEdgeLabeling.labelGraph_adj]
          exact ⟨hidx_ne hne hhalf, hj_eq⟩
        · rw [dite_eq_right_of_eq_false (eq_false hhalf)] at hget
          exact False.elim (Fin.castSucc_ne_last j hget.symm)
      have hconst_half : ∀ m : ℕ, (hm : m < 2 * n + 1) →
          half (φ ⟨m, hm⟩) = half (φ ⟨0, Nat.succ_pos (2 * n)⟩) := by
        intro m
        induction m with
        | zero => intro _; rfl
        | succ m ihm =>
          intro hm
          have hm0 : m < 2 * n + 1 := Nat.lt_of_succ_lt hm
          have hstep := (hsame_edge _ _ (cycleGraph_adj_succ hm)).1
          exact hstep.symm.trans (ihm hm0)
      have hidx_inj : Function.Injective (fun u : Fin (2 * n + 1) => idx (φ u)) := by
        intro u v huv
        have hhalf_uv : half (φ u) = half (φ v) :=
          (hconst_half u.1 u.2).trans (hconst_half v.1 v.2).symm
        exact φ.injective (hpair_inj hhalf_uv huv)
      let ψ : Copy (cycleGraph (2 * n + 1)) (C₀.labelGraph j) :=
        { toHom :=
            { toFun := fun u => idx (φ u)
              map_rel' := fun {_ _} hab => (hsame_edge _ _ hab).2 }
          injective' := hidx_inj }
      exact hC₀ j ⟨ψ⟩

end OddCycleDoublingLowerBound

/--
Bondy and Erdős [BoEr73] and Erdős and Graham [ErGr75] proved the lower bound
$$n2^k+1\leq R_k(C_{2n+1})$$
for all $n, k \geq 1$. The condition $k \geq 1$ excludes the junk value $R_0(G) = 2$.
-/
theorem erdos_554.variants.lower_bound :
    ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, 1 ≤ k →
      n * 2 ^ k + 1 ≤ multicolourGraphRamsey k (cycleGraph (2 * n + 1)) := by
  intro n hn k hk
  unfold multicolourGraphRamsey
  apply le_csInf
  · exact exists_multicolour_ramsey_cycle n k hk
  · intro m hm
    by_contra hlt
    have hm_le : m ≤ n * 2 ^ k := Nat.le_of_lt_succ (Nat.lt_of_not_ge hlt)
    cases hk_eq : k with
    | zero =>
      rw [hk_eq] at hk
      exact Nat.not_succ_le_zero 0 hk
    | succ d =>
      rw [hk_eq] at hm hm_le
      obtain ⟨C, hC⟩ := exists_oddCycle_free_coloring hn d
      let e : Fin m ↪ Fin (n * 2 ^ (d + 1)) := Fin.castLEEmb hm_le
      obtain ⟨i, ⟨φ⟩⟩ := hm (C.pullback e)
      exact hC i ⟨copy_of_pullback φ⟩

end Erdos554

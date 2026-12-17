import Goldbach.Research.AdditionalProofs.PegBoard111_CernyAutomataAndMonotoneClosure
import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finite

set_option autoImplicit false

/-!
# Peg Board #111 Upgrade — Full Černý Closure for ALL Commutative & ALL Eulerian DFAs

Circle-Back Round 3 upgrade of `PegBoard111_CernyAutomataAndMonotoneClosure.lean`, reusing the exact
upstream `FiniteDFA`, `evalFrom`, `IsSynchronizingWord`, and `IsSynchronizing` definitions in
100% pure discrete `ℕ` / `ℚ` (zero `ℝ` / `ℂ` imports):

1. **Full Linear Černý Closure for ALL Commutative Synchronizing DFAs (`cerny_conjecture_commutative`):**
   Every commutative synchronizing DFA on `n` states has a synchronizing word of length at most
   `n - 1` (linear, strengthening `(n - 1) ^ 2`). Proved by strong induction showing that in any
   shortest synchronizing word, every letter strictly reduces the image cardinality.
2. **Automatic Strong Connectivity of Eulerian Synchronizing DFAs
   (`eulerian_synchronizing_strongly_connected`):**
   In any balanced-degree (Eulerian) synchronizing DFA, the reachable set from the synchronizing
   target is backward-closed by edge counting, forcing every state to be reachable from every state.
3. **Kari's Theorem (2003) for ALL Eulerian Synchronizing DFAs (`cerny_conjecture_eulerian`):**
   Pure-`ℚ` linear-algebraic proof over `σ → ℚ` showing that every nonempty proper subset `S` has
   a word `w` of length at most `n - 1` with `|preimage w S| > |S|`, yielding a synchronizing word
   of length at most `(n - 2) * (n - 1) + 1 ≤ (n - 1) ^ 2` for every `n ≥ 2` (and `0` for `n = 1`).
-/

namespace ExactFlickerTheorem.Research.PegBoardCircleBack3

open Finset
open ExactFlickerTheorem.Research.PegBoard111

/-! ## Section 1: Commutative Synchronizing DFAs (`w.length ≤ n - 1`) -/

/-- A DFA is commutative if every pair of input letters commutes on every state. -/
def IsCommutativeDFA {α σ : Type*} (M : FiniteDFA α σ) : Prop :=
  ∀ (q : σ) (a b : α), M.step (M.step q a) b = M.step (M.step q b) a

/-- Image of the entire state space under a word `w`. -/
def wordImage {α σ : Type*} [Fintype σ] [DecidableEq σ] (M : FiniteDFA α σ) (w : List α) :
    Finset σ :=
  Finset.univ.image (fun q => M.evalFrom q w)

private lemma evalFrom_step_comm {α σ : Type*} {M : FiniteDFA α σ} (hcomm : IsCommutativeDFA M)
    (a : α) : ∀ (u : List α) (q : σ), M.step (M.evalFrom q u) a = M.evalFrom (M.step q a) u
  | [], _ => rfl
  | b :: us, q => by
      simp only [FiniteDFA.evalFrom_cons]
      rw [evalFrom_step_comm hcomm a us (M.step q b), hcomm q b a]

private lemma wordImage_nil {α σ : Type*} [Fintype σ] [DecidableEq σ] (M : FiniteDFA α σ) :
    wordImage M [] = Finset.univ := by
  ext y
  simp [wordImage]

private lemma wordImage_append {α σ : Type*} [Fintype σ] [DecidableEq σ] (M : FiniteDFA α σ)
    (u v : List α) :
    wordImage M (u ++ v) = (wordImage M u).image (fun r => M.evalFrom r v) := by
  ext y
  simp only [wordImage, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨M.evalFrom q u, ⟨q, rfl⟩, (M.evalFrom_of_append q u v).symm⟩
  · rintro ⟨r, ⟨q, rfl⟩, rfl⟩
    exact ⟨q, M.evalFrom_of_append q u v⟩

private lemma wordImage_append_singleton_subset {α σ : Type*} [Fintype σ] [DecidableEq σ]
    {M : FiniteDFA α σ} (hcomm : IsCommutativeDFA M) (u : List α) (a : α) :
    wordImage M (u ++ [a]) ⊆ wordImage M u := by
  intro y hy
  simp only [wordImage, Finset.mem_image, Finset.mem_univ, true_and] at hy ⊢
  obtain ⟨q, rfl⟩ := hy
  refine ⟨M.step q a, ?_⟩
  rw [M.evalFrom_of_append, FiniteDFA.evalFrom_cons, FiniteDFA.evalFrom_nil]
  exact (evalFrom_step_comm hcomm a u q).symm

private lemma isSynchronizingWord_iff_card_wordImage_eq_one {α σ : Type*} [Fintype σ]
    [DecidableEq σ] [Nonempty σ] (M : FiniteDFA α σ) (w : List α) :
    IsSynchronizingWord M w ↔ (wordImage M w).card = 1 := by
  constructor
  · rintro ⟨p, hp⟩
    have himg : wordImage M w = {p} := by
      ext y
      simp only [wordImage, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨q, rfl⟩; exact hp q
      · rintro rfl
        obtain ⟨q₀⟩ := ‹Nonempty σ›
        exact ⟨q₀, hp q₀⟩
    rw [himg, Finset.card_singleton]
  · intro hcard
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hcard
    refine ⟨p, fun q => ?_⟩
    have hmem : M.evalFrom q w ∈ wordImage M w :=
      Finset.mem_image.mpr ⟨q, Finset.mem_univ q, rfl⟩
    rw [hp] at hmem
    exact Finset.mem_singleton.mp hmem

private lemma card_wordImage_take_add_le {α σ : Type*} [Fintype σ] [DecidableEq σ]
    (M : FiniteDFA α σ) (w : List α)
    (hstep : ∀ k < w.length, (wordImage M (w.take (k + 1))).card + 1 ≤ (wordImage M (w.take k)).card) :
    ∀ k ≤ w.length, (wordImage M (w.take k)).card + k ≤ Fintype.card σ := by
  intro k
  induction k with
  | zero =>
      intro _
      simp only [List.take_zero, wordImage_nil, Finset.card_univ, add_zero, le_refl]
  | succ k ih =>
      intro hk
      have h1 := hstep k hk
      have h2 := ih (Nat.le_of_lt hk)
      linarith

private lemma shorten_commutative_sync {α σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    {M : FiniteDFA α σ} (hcomm : IsCommutativeDFA M) :
    ∀ L : ℕ, ∀ w : List α, w.length = L → IsSynchronizingWord M w →
      ∃ w' : List α, IsSynchronizingWord M w' ∧ w'.length ≤ Fintype.card σ - 1 := by
  intro L
  induction L using Nat.strong_induction_on with
  | ind L ih =>
      intro w hwlen hsync
      by_cases hflat :
          ∃ i : Fin w.length,
            (wordImage M (w.take (i.val + 1))).card = (wordImage M (w.take i.val)).card
      · obtain ⟨i, hi⟩ := hflat
        let u : List α := w.take i.val
        let a : α := w[i]
        let v : List α := w.drop (i.val + 1)
        have htake : w.take (i.val + 1) = u ++ [a] := List.take_succ_eq_append_getElem i.isLt
        have hsub : wordImage M (u ++ [a]) ⊆ wordImage M u :=
          wordImage_append_singleton_subset hcomm u a
        have heq_img : wordImage M (u ++ [a]) = wordImage M u :=
          Finset.eq_of_subset_of_card_le hsub (by rw [← htake, hi])
        have hw_split : w = (u ++ [a]) ++ v := by
          rw [← htake, List.take_append_drop]
        have hsync' : IsSynchronizingWord M (u ++ v) := by
          rw [isSynchronizingWord_iff_card_wordImage_eq_one] at hsync ⊢
          have himg_eq : wordImage M (u ++ v) = wordImage M w := by
            rw [hw_split, wordImage_append, wordImage_append, heq_img]
          rw [himg_eq, hsync]
        have hlen_lt : (u ++ v).length < L := by
          rw [← hwlen, List.length_append]
          simp only [u, v, List.length_take, List.length_drop,
            Nat.min_eq_left (Nat.le_of_lt i.isLt)]
          have hadd : (i.val + 1) + (w.length - (i.val + 1)) = w.length :=
            Nat.add_sub_of_le (Nat.succ_le_of_lt i.isLt)
          linarith
        exact ih _ hlen_lt (u ++ v) rfl hsync'
      · push Not at hflat
        have hstep : ∀ k < w.length,
            (wordImage M (w.take (k + 1))).card + 1 ≤ (wordImage M (w.take k)).card := by
          intro k hk
          have htake : w.take (k + 1) = w.take k ++ [w[k]] := List.take_succ_eq_append_getElem hk
          have hle : (wordImage M (w.take (k + 1))).card ≤ (wordImage M (w.take k)).card := by
            rw [htake]
            exact Finset.card_le_card (wordImage_append_singleton_subset hcomm (w.take k) w[k])
          have hne : (wordImage M (w.take (k + 1))).card ≠ (wordImage M (w.take k)).card :=
            hflat ⟨k, hk⟩
          exact Nat.lt_of_le_of_ne hle hne
        have hbound := card_wordImage_take_add_le M w hstep w.length (le_refl _)
        rw [List.take_length] at hbound
        have h1 : (wordImage M w).card = 1 :=
          (isSynchronizingWord_iff_card_wordImage_eq_one M w).mp hsync
        rw [h1] at hbound
        have hpos : 1 ≤ Fintype.card σ := Fintype.card_pos
        have hsub : Fintype.card σ - 1 + 1 = Fintype.card σ := Nat.sub_add_cancel hpos
        exact ⟨w, hsync, by linarith⟩

/-- **Full Linear Černý Closure for ALL Commutative Synchronizing DFAs:**
Every commutative synchronizing DFA on `n` states has a synchronizing word of length at most
`n - 1`. -/
theorem cerny_conjecture_commutative {α σ : Type*} [Fintype σ] [DecidableEq σ]
    (M : FiniteDFA α σ) (hM : IsSynchronizing M) (hcomm : IsCommutativeDFA M) :
    ∃ w : List α, IsSynchronizingWord M w ∧ w.length ≤ Fintype.card σ - 1 := by
  have : Nonempty σ := isSynchronizing_nonempty hM
  obtain ⟨w, hw⟩ := hM
  exact shorten_commutative_sync hcomm w.length w rfl hw

/-- Corollary: Every commutative synchronizing DFA satisfies Černý's quadratic bound `(n - 1) ^ 2`. -/
theorem cerny_conjecture_commutative_sq {α σ : Type*} [Fintype σ] [DecidableEq σ]
    (M : FiniteDFA α σ) (hM : IsSynchronizing M) (hcomm : IsCommutativeDFA M) :
    ∃ w : List α, IsSynchronizingWord M w ∧ w.length ≤ (Fintype.card σ - 1) ^ 2 := by
  obtain ⟨w, hw, hlen⟩ := cerny_conjecture_commutative M hM hcomm
  refine ⟨w, hw, le_trans hlen ?_⟩
  set m := Fintype.card σ - 1
  cases m with
  | zero => simp
  | succ k => nlinarith

/-! ## Section 2: Eulerian DFAs — Degree Balance, Preimage Sum & Strong Connectivity -/

/-- A finite DFA over a nonempty finite alphabet is Eulerian when every state has in-degree equal
to its out-degree `Fintype.card α`. -/
def IsEulerianDFA {α σ : Type*} [Fintype α] [Fintype σ] [DecidableEq σ]
    (M : FiniteDFA α σ) : Prop :=
  Nonempty α ∧
    ∀ q : σ, (Finset.univ.filter fun p : σ × α => M.step p.1 p.2 = q).card = Fintype.card α

/-- Backward preimage of a state subset `S` under a word `w`. -/
def preimage {α σ : Type*} [Fintype σ] [DecidableEq σ]
    (M : FiniteDFA α σ) (w : List α) (S : Finset σ) : Finset σ :=
  Finset.univ.filter (fun q : σ => M.evalFrom q w ∈ S)

@[simp] private lemma mem_preimage {α σ : Type*} [Fintype σ] [DecidableEq σ]
    (M : FiniteDFA α σ) (w : List α) (S : Finset σ) (q : σ) :
    q ∈ preimage M w S ↔ M.evalFrom q w ∈ S := by
  simp [preimage]

@[simp] private lemma preimage_nil {α σ : Type*} [Fintype σ] [DecidableEq σ]
    (M : FiniteDFA α σ) (S : Finset σ) :
    preimage M [] S = S := by
  ext q
  simp only [mem_preimage, FiniteDFA.evalFrom_nil]

private lemma preimage_cons {α σ : Type*} [Fintype σ] [DecidableEq σ]
    (M : FiniteDFA α σ) (a : α) (w : List α) (S : Finset σ) :
    preimage M (a :: w) S = preimage M [a] (preimage M w S) := by
  ext q
  simp only [mem_preimage, FiniteDFA.evalFrom_cons, FiniteDFA.evalFrom_nil]

private lemma preimage_append {α σ : Type*} [Fintype σ] [DecidableEq σ]
    (M : FiniteDFA α σ) (v w : List α) (S : Finset σ) :
    preimage M (v ++ w) S = preimage M v (preimage M w S) := by
  ext q
  simp only [mem_preimage, M.evalFrom_of_append]

private lemma card_preimage_singleton {α σ : Type*} [Fintype σ] [DecidableEq σ]
    (M : FiniteDFA α σ) (a : α) (S : Finset σ) :
    (preimage M [a] S).card = ∑ q : σ, if M.step q a ∈ S then (1 : ℕ) else 0 := by
  rw [preimage, Finset.card_filter]
  rfl

/-- **Eulerian Preimage Balance Identity:**
In any Eulerian DFA, the sum of single-letter preimage cardinalities over all letters equals
`Fintype.card α * S.card` for every state subset `S`. -/
theorem eulerian_preimage_card_sum {α σ : Type*} [Fintype α] [Fintype σ] [DecidableEq σ]
    {M : FiniteDFA α σ} (hE : IsEulerianDFA M) (S : Finset σ) :
    ∑ a : α, (preimage M [a] S).card = Fintype.card α * S.card := by
  have h1 :
      ∑ a : α, (preimage M [a] S).card =
        ∑ p : σ × α, if M.step p.1 p.2 ∈ S then (1 : ℕ) else 0 := by
    calc ∑ a : α, (preimage M [a] S).card
        = ∑ a : α, ∑ q : σ, if M.step q a ∈ S then (1 : ℕ) else 0 :=
            Finset.sum_congr rfl fun a _ => card_preimage_singleton M a S
      _ = ∑ q : σ, ∑ a : α, if M.step q a ∈ S then (1 : ℕ) else 0 := Finset.sum_comm
      _ = ∑ p : σ × α, if M.step p.1 p.2 ∈ S then (1 : ℕ) else 0 :=
            (Fintype.sum_prod_type (fun p : σ × α => if M.step p.1 p.2 ∈ S then (1 : ℕ) else 0)).symm
  have h2 :
      ∑ p : σ × α, (if M.step p.1 p.2 ∈ S then (1 : ℕ) else 0) =
        ∑ s ∈ S, (Finset.univ.filter fun p : σ × α => M.step p.1 p.2 = s).card := by
    calc ∑ p : σ × α, (if M.step p.1 p.2 ∈ S then (1 : ℕ) else 0)
        = ∑ p : σ × α, ∑ s ∈ S, if M.step p.1 p.2 = s then (1 : ℕ) else 0 := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_ite_eq]
      _ = ∑ s ∈ S, ∑ p : σ × α, if M.step p.1 p.2 = s then (1 : ℕ) else 0 := Finset.sum_comm
      _ = ∑ s ∈ S, (Finset.univ.filter fun p : σ × α => M.step p.1 p.2 = s).card := by
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.card_filter]
  rw [h1, h2]
  calc ∑ s ∈ S, (Finset.univ.filter fun p : σ × α => M.step p.1 p.2 = s).card
      = ∑ _s ∈ S, Fintype.card α := Finset.sum_congr rfl fun s _ => hE.2 s
    _ = S.card * Fintype.card α := by rw [Finset.sum_const, smul_eq_mul]
    _ = Fintype.card α * S.card := Nat.mul_comm _ _

/-- **Automatic Universal Target Reachability:**
In any Eulerian synchronizing DFA, every state `s` is the target of some synchronizing word. -/
theorem eulerian_synchronizing_all_targets {α σ : Type*} [Fintype α] [Fintype σ] [DecidableEq σ]
    {M : FiniteDFA α σ} (hE : IsEulerianDFA M) (hM : IsSynchronizing M) :
    ∀ s : σ, ∃ w : List α, ∀ q : σ, M.evalFrom q w = s := by
  classical
  obtain ⟨wSync, s₀, hs₀⟩ := hM
  let R : Finset σ := Finset.univ.filter (fun r => ∃ v : List α, M.evalFrom s₀ v = r)
  have hs₀_mem : s₀ ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, [], rfl⟩
  have hfwd : ∀ r ∈ R, ∀ a : α, M.step r a ∈ R := by
    intro r hr a
    obtain ⟨v, hv⟩ := (Finset.mem_filter.mp hr).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, v ++ [a], ?_⟩
    rw [M.evalFrom_of_append, hv, FiniteDFA.evalFrom_cons, FiniteDFA.evalFrom_nil]
  let lhs : Finset (σ × α) := R ×ˢ (Finset.univ : Finset α)
  let rhs : Finset (σ × α) := Finset.univ.filter (fun p : σ × α => M.step p.1 p.2 ∈ R)
  have hsub : lhs ⊆ rhs := by
    intro p hp
    have h1 : p.1 ∈ R := (Finset.mem_product.mp hp).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, hfwd p.1 h1 p.2⟩
  have hcard_rhs : rhs.card = R.card * Fintype.card α := by
    have hsum :
        rhs.card = ∑ a : α, (preimage M [a] R).card := by
      calc rhs.card
          = ∑ p : σ × α, if M.step p.1 p.2 ∈ R then (1 : ℕ) else 0 := by
              rw [Finset.card_filter]
        _ = ∑ q : σ, ∑ a : α, if M.step q a ∈ R then (1 : ℕ) else 0 :=
              Fintype.sum_prod_type _
        _ = ∑ a : α, ∑ q : σ, if M.step q a ∈ R then (1 : ℕ) else 0 := Finset.sum_comm
        _ = ∑ a : α, (preimage M [a] R).card :=
              Finset.sum_congr rfl fun a _ => (card_preimage_singleton M a R).symm
    rw [hsum, eulerian_preimage_card_sum hE R, Nat.mul_comm]
  have hcard_lhs : lhs.card = R.card * Fintype.card α := by
    rw [Finset.card_product, Finset.card_univ]
  have heq : lhs = rhs :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard_lhs, hcard_rhs])
  have hbwd_step : ∀ (x : σ) (a : α), M.step x a ∈ R → x ∈ R := by
    intro x a hxa
    have hmem : (x, a) ∈ rhs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxa⟩
    rw [← heq] at hmem
    exact (Finset.mem_product.mp hmem).1
  have hbwd_word : ∀ (w : List α) (x : σ), M.evalFrom x w ∈ R → x ∈ R := by
    intro w
    induction w with
    | nil => intro x hx; simpa using hx
    | cons a ws ih =>
        intro x hx
        simp only [FiniteDFA.evalFrom_cons] at hx
        exact hbwd_step x a (ih (M.step x a) hx)
  intro s
  have hs_mem : s ∈ R := hbwd_word wSync s (by rw [hs₀ s]; exact hs₀_mem)
  obtain ⟨v, hv⟩ := (Finset.mem_filter.mp hs_mem).2
  exact ⟨wSync ++ v, fun q => by rw [M.evalFrom_of_append, hs₀ q, hv]⟩

/-- **Automatic Strong Connectivity:**
Every Eulerian synchronizing DFA is strongly connected. -/
theorem eulerian_synchronizing_strongly_connected {α σ : Type*} [Fintype α] [Fintype σ]
    [DecidableEq σ] {M : FiniteDFA α σ} (hE : IsEulerianDFA M) (hM : IsSynchronizing M) :
    ∀ q₁ q₂ : σ, ∃ w : List α, M.evalFrom q₁ w = q₂ := by
  intro q₁ q₂
  obtain ⟨w, hw⟩ := eulerian_synchronizing_all_targets hE hM q₂
  exact ⟨w, hw q₁⟩

/-! ## Section 3: Kari's Theorem (2003) — Pure-`ℚ` Linear-Algebraic Proof -/

/-- Pullback linear operator `(T_a v)(q) = v(M.step q a)` on `σ → ℚ`. -/
private def stepOp {α σ : Type*} (M : FiniteDFA α σ) (a : α) : (σ → ℚ) →ₗ[ℚ] (σ → ℚ) where
  toFun v q := v (M.step q a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Coordinate-sum functional `L(v) = ∑ q, v q` on `σ → ℚ`. -/
private def sumFunc (σ : Type*) [Fintype σ] : (σ → ℚ) →ₗ[ℚ] ℚ where
  toFun v := ∑ q : σ, v q
  map_add' u v := by simp [Finset.sum_add_distrib]
  map_smul' c v := by simp [Finset.mul_sum]

/-- Fraction-free centered indicator vector `v_S(T)(q) = |σ| * 1_T(q) - |S|` on `σ → ℚ`. -/
private def centeredVec {σ : Type*} [Fintype σ] [DecidableEq σ]
    (S T : Finset σ) : σ → ℚ :=
  fun q => (Fintype.card σ : ℚ) * (if q ∈ T then (1 : ℚ) else 0) - (S.card : ℚ)

private lemma stepOp_centeredVec {α σ : Type*} [Fintype σ] [DecidableEq σ]
    (M : FiniteDFA α σ) (a : α) (S T : Finset σ) :
    stepOp M a (centeredVec S T) = centeredVec S (preimage M [a] T) := by
  ext q
  simp only [stepOp, LinearMap.coe_mk, AddHom.coe_mk, centeredVec, mem_preimage,
    FiniteDFA.evalFrom_cons, FiniteDFA.evalFrom_nil]

private lemma sumFunc_centeredVec {σ : Type*} [Fintype σ] [DecidableEq σ] (S T : Finset σ) :
    sumFunc σ (centeredVec S T) =
      (Fintype.card σ : ℚ) * ((T.card : ℚ) - (S.card : ℚ)) := by
  simp only [sumFunc, LinearMap.coe_mk, AddHom.coe_mk, centeredVec]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  have hfilter : (Finset.univ.filter fun x : σ => x ∈ T) = T := by
    ext x; simp
  rw [hfilter]
  ring

private lemma centeredVec_self_ne_zero {σ : Type*} [Fintype σ] [DecidableEq σ]
    {S : Finset σ} (hpos : 1 ≤ S.card) (hlt : S.card < Fintype.card σ) :
    centeredVec S S ≠ 0 := by
  obtain ⟨q₀, hq₀⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hpos)
  intro hzero
  have hval : centeredVec S S q₀ = 0 := congrFun hzero q₀
  simp only [centeredVec, hq₀, ↓reduceIte, mul_one] at hval
  have hltQ : (S.card : ℚ) < (Fintype.card σ : ℚ) := Nat.cast_lt.mpr hlt
  linarith

private lemma finrank_ker_sumFunc {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ] :
    Module.finrank ℚ (LinearMap.ker (sumFunc σ)) = Fintype.card σ - 1 := by
  obtain ⟨q₀⟩ := ‹Nonempty σ›
  let e₀ : σ → ℚ := fun q => if q = q₀ then 1 else 0
  have he₀ : sumFunc σ e₀ = 1 := by simp [sumFunc, e₀]
  let equiv : (LinearMap.ker (sumFunc σ) × ℚ) ≃ₗ[ℚ] (σ → ℚ) :=
    { toFun := fun p => p.1.val + p.2 • e₀
      map_add' := fun p₁ p₂ => by
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, add_smul]
        abel
      map_smul' := fun r p => by
        simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, smul_add, smul_smul,
          smul_eq_mul, RingHom.id_apply]
      invFun := fun x =>
        (⟨x - (sumFunc σ x) • e₀, by
            rw [LinearMap.mem_ker, map_sub, map_smul, he₀, smul_eq_mul, mul_one, sub_self]⟩,
          sumFunc σ x)
      left_inv := fun p => by
        apply Prod.ext
        · apply Subtype.ext
          have hp : sumFunc σ p.1.val = 0 := LinearMap.mem_ker.mp p.1.property
          have hsum : sumFunc σ (p.1.val + p.2 • e₀) = p.2 := by
            rw [map_add, hp, zero_add, map_smul, he₀, smul_eq_mul, mul_one]
          simp [hsum]
        · have hp : sumFunc σ p.1.val = 0 := LinearMap.mem_ker.mp p.1.property
          simp [map_add, hp, map_smul, he₀]
      right_inv := fun x => by
        simp }
  have hdim : Module.finrank ℚ (LinearMap.ker (sumFunc σ)) + 1 = Fintype.card σ := by
    have h1 := LinearEquiv.finrank_eq equiv
    rw [Module.finrank_prod, Module.finrank_self, Module.finrank_fintype_fun_eq_card] at h1
    exact h1
  have hpos : 1 ≤ Fintype.card σ := Fintype.card_pos
  have hsub : Fintype.card σ - 1 + 1 = Fintype.card σ := Nat.sub_add_cancel hpos
  linarith

private lemma submodule_eq_of_le_of_finrank_eq {V : Type*} [AddCommGroup V] [Module ℚ V]
    [Module.Finite ℚ V] {U W : Submodule ℚ V} (hle : U ≤ W)
    (heq : Module.finrank ℚ U = Module.finrank ℚ W) : U = W := by
  let U' : Submodule ℚ W := U.comap W.subtype
  obtain ⟨C, hcompl⟩ := Submodule.exists_isCompl U'
  let eProd : (U' × C) ≃ₗ[ℚ] W := Submodule.prodEquivOfIsCompl U' C hcompl
  let eU : U' ≃ₗ[ℚ] U :=
    { toFun := fun x => ⟨x.val.val, x.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun u => ⟨⟨u.val, hle u.property⟩, u.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hsum : Module.finrank ℚ U + Module.finrank ℚ C = Module.finrank ℚ W := by
    have h1 := LinearEquiv.finrank_eq eProd
    rw [Module.finrank_prod, LinearEquiv.finrank_eq eU] at h1
    exact h1
  have hC0 : Module.finrank ℚ C = 0 := by linarith
  have hCbot : C = ⊥ := Submodule.finrank_eq_zero.mp hC0
  have hU'top : U' = ⊤ := by
    have hsup := hcompl.sup_eq_top
    rw [hCbot, sup_bot_eq] at hsup
    exact hsup
  apply le_antisymm hle
  intro w hw
  have hmem : (⟨w, hw⟩ : W) ∈ U' := by rw [hU'top]; trivial
  exact hmem

private lemma strict_chain_lower_bound (f : ℕ → ℕ) (h0 : 1 ≤ f 0) (m : ℕ)
    (hinc : ∀ j < m, f j < f (j + 1)) :
    ∀ k ≤ m, 1 + k ≤ f k := by
  intro k
  induction k with
  | zero => intro _; simpa using h0
  | succ k ih =>
      intro hk
      have h1 := ih (Nat.le_of_lt hk)
      have h2 := hinc k hk
      linarith

/-- **Kari's Extension Lemma (2003):**
In an Eulerian synchronizing DFA on `n ≥ 2` states, every nonempty proper state subset `S`
has a word `w` of length at most `n - 1` strictly expanding its preimage (`|preimage w S| > |S|`). -/
theorem kari_extension_lemma {α σ : Type*} [Fintype α] [Fintype σ] [DecidableEq σ]
    {M : FiniteDFA α σ} (hE : IsEulerianDFA M) (hM : IsSynchronizing M)
    {S : Finset σ} (hpos : 1 ≤ S.card) (hlt : S.card < Fintype.card σ) :
    ∃ w : List α, w.length ≤ Fintype.card σ - 1 ∧ S.card < (preimage M w S).card := by
  have : Nonempty σ := isSynchronizing_nonempty hM
  set n := Fintype.card σ
  have hn2 : 2 ≤ n := by linarith
  by_contra hno
  push Not at hno
  -- Step 1: By Eulerian balance, every word of length `≤ n - 1` preserves cardinality exactly.
  have hcard_eq : ∀ k ≤ n - 1, ∀ w : List α, w.length = k → (preimage M w S).card = S.card := by
    intro k
    induction k with
    | zero =>
        intro _ w hw
        have hnil : w = [] := List.eq_nil_of_length_eq_zero hw
        subst hnil
        simp
    | succ k ih =>
        intro hk w hw
        cases w with
        | nil => simp at hw
        | cons a u =>
            have hulen : u.length = k := by simpa using hw
            have hTcard : (preimage M u S).card = S.card := ih (Nat.le_of_lt hk) u hulen
            set T := preimage M u S
            have hle_all : ∀ b ∈ (Finset.univ : Finset α), (preimage M [b] T).card ≤ T.card := by
              intro b _
              have hlen_bu : (b :: u).length ≤ n - 1 := by
                simp only [List.length_cons, hulen]
                exact hk
              have hle := hno (b :: u) hlen_bu
              rw [preimage_cons] at hle
              rw [hTcard]
              exact hle
            have hsum_eq :
                ∑ b ∈ (Finset.univ : Finset α), (preimage M [b] T).card =
                  ∑ _b ∈ (Finset.univ : Finset α), T.card := by
              rw [eulerian_preimage_card_sum hE T, Finset.sum_const, Finset.card_univ, smul_eq_mul]
            have hall_eq := (Finset.sum_eq_sum_iff_of_le hle_all).mp hsum_eq
            have ha_eq := hall_eq a (Finset.mem_univ a)
            rw [preimage_cons, ha_eq, hTcard]
  -- Step 2: Build the ascending chain of `ℚ`-subspaces inside `ker (sumFunc σ)`.
  let Y : ℕ → Submodule ℚ (σ → ℚ) := fun k =>
    Submodule.span ℚ {x : σ → ℚ | ∃ w : List α, w.length ≤ k ∧ x = centeredVec S (preimage M w S)}
  have hY_mono : ∀ k, Y k ≤ Y (k + 1) := by
    intro k
    refine Submodule.span_mono ?_
    rintro x ⟨w, hwk, rfl⟩
    exact ⟨w, Nat.le_succ_of_le hwk, rfl⟩
  have hY_le_ker : ∀ k ≤ n - 1, Y k ≤ LinearMap.ker (sumFunc σ) := by
    intro k hk
    rw [Submodule.span_le]
    rintro x ⟨w, hwk, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, sumFunc_centeredVec,
      hcard_eq w.length (le_trans hwk hk) w rfl, sub_self, mul_zero]
  have hY0_pos : 1 ≤ Module.finrank ℚ (Y 0) := by
    have hv_mem : centeredVec S S ∈ Y 0 :=
      Submodule.subset_span ⟨[], le_refl 0, by simp⟩
    have hv_ne : centeredVec S S ≠ 0 := centeredVec_self_ne_zero hpos hlt
    have hne_bot : Y 0 ≠ ⊥ := by
      intro hbot
      rw [hbot, Submodule.mem_bot] at hv_mem
      exact hv_ne hv_mem
    have hfin_ne : Module.finrank ℚ (Y 0) ≠ 0 := by
      intro h0
      exact hne_bot (Submodule.finrank_eq_zero.mp h0)
    exact Nat.pos_of_ne_zero hfin_ne
  -- Step 3: Pigeonhole on dimensions forces `Y j = Y (j + 1)` for some `j < n - 1`.
  have hstall : ∃ j < n - 1, Y j = Y (j + 1) := by
    by_contra hnostall
    push Not at hnostall
    have hinc : ∀ j < n - 1, Module.finrank ℚ (Y j) < Module.finrank ℚ (Y (j + 1)) := by
      intro j hj
      have hle : Module.finrank ℚ (Y j) ≤ Module.finrank ℚ (Y (j + 1)) :=
        Submodule.finrank_mono (hY_mono j)
      have hne : Module.finrank ℚ (Y j) ≠ Module.finrank ℚ (Y (j + 1)) := by
        intro heq
        exact hnostall j hj (submodule_eq_of_le_of_finrank_eq (hY_mono j) heq)
      exact Nat.lt_of_le_of_ne hle hne
    have hlow := strict_chain_lower_bound (fun k => Module.finrank ℚ (Y k)) hY0_pos (n - 1) hinc
      (n - 1) (le_refl _)
    have hhi : Module.finrank ℚ (Y (n - 1)) ≤ n - 1 := by
      calc Module.finrank ℚ (Y (n - 1))
          ≤ Module.finrank ℚ (LinearMap.ker (sumFunc σ)) :=
            Submodule.finrank_mono (hY_le_ker (n - 1) (le_refl _))
        _ = n - 1 := finrank_ker_sumFunc
    linarith
  obtain ⟨j, hj_lt, hj_eq⟩ := hstall
  -- Step 4: `Y j` is invariant under every `stepOp M a`, hence contains `centeredVec S (preimage w S)` for all `w`.
  have hinv : ∀ (a : α) (x : σ → ℚ), x ∈ Y j → stepOp M a x ∈ Y j := by
    intro a x hx
    have hmap : Submodule.map (stepOp M a) (Y j) ≤ Y j := by
      calc Submodule.map (stepOp M a) (Y j)
          ≤ Y (j + 1) := by
            rw [Submodule.map_span_le]
            rintro y ⟨w, hwk, rfl⟩
            rw [stepOp_centeredVec, ← preimage_cons]
            exact Submodule.subset_span ⟨a :: w, by simpa using Nat.succ_le_succ hwk, rfl⟩
        _ = Y j := hj_eq.symm
    exact hmap ⟨x, hx, rfl⟩
  have hY0_le_Yj : Y 0 ≤ Y j := by
    refine Submodule.span_mono ?_
    rintro x ⟨w, hw0, rfl⟩
    exact ⟨w, le_trans hw0 (Nat.zero_le j), rfl⟩
  have hall_words : ∀ w : List α, centeredVec S (preimage M w S) ∈ Y j := by
    intro w
    induction w with
    | nil =>
        exact hY0_le_Yj (Submodule.subset_span ⟨[], le_refl 0, rfl⟩)
    | cons a u ih =>
        rw [preimage_cons, ← stepOp_centeredVec]
        exact hinv a _ ih
  -- Step 5: Evaluate on a word synchronizing all states into `s₁ ∈ S`, yielding a contradiction.
  obtain ⟨s₁, hs₁⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hpos)
  obtain ⟨wFull, hwFull⟩ := eulerian_synchronizing_all_targets hE hM s₁
  have hpre_univ : preimage M wFull S = Finset.univ := by
    ext q
    simp only [mem_preimage, Finset.mem_univ, iff_true]
    rw [hwFull q]
    exact hs₁
  have huniv_ker : centeredVec S Finset.univ ∈ LinearMap.ker (sumFunc σ) := by
    rw [← hpre_univ]
    exact hY_le_ker j (Nat.le_of_lt hj_lt) (hall_words wFull)
  rw [LinearMap.mem_ker, sumFunc_centeredVec, Finset.card_univ] at huniv_ker
  have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr (by linarith)
  have hdiff_pos : (0 : ℚ) < (n : ℚ) - (S.card : ℚ) := by
    have : (S.card : ℚ) < (n : ℚ) := Nat.cast_lt.mpr hlt
    linarith
  have hprod_pos : (0 : ℚ) < (n : ℚ) * ((n : ℚ) - (S.card : ℚ)) := mul_pos hn_pos hdiff_pos
  linarith

private lemma kari_grow_to_univ {α σ : Type*} [Fintype α] [Fintype σ] [DecidableEq σ]
    {M : FiniteDFA α σ} (hE : IsEulerianDFA M) (hM : IsSynchronizing M) :
    ∀ k : ℕ, ∀ S : Finset σ, Fintype.card σ - S.card ≤ k → 1 ≤ S.card →
      ∃ w : List α, w.length ≤ k * (Fintype.card σ - 1) ∧ preimage M w S = Finset.univ := by
  intro k
  induction k with
  | zero =>
      intro S hdiff _
      have hcard_le : S.card ≤ Fintype.card σ := by
        simpa [Finset.card_univ] using Finset.card_le_univ S
      have hcard_eq : S.card = Fintype.card σ := by
        have h0 : Fintype.card σ - S.card = 0 := Nat.eq_zero_of_le_zero hdiff
        exact le_antisymm hcard_le (Nat.sub_eq_zero_iff_le.mp h0)
      have hS_univ : S = Finset.univ :=
        Finset.eq_univ_of_card S hcard_eq
      exact ⟨[], by simp, by simp [hS_univ]⟩
  | succ k ih =>
      intro S hdiff hpos
      have hcard_le : S.card ≤ Fintype.card σ := by
        simpa [Finset.card_univ] using Finset.card_le_univ S
      rcases eq_or_lt_of_le hcard_le with hfull | hlt
      · exact ⟨[], by simp, by simp [Finset.eq_univ_of_card S hfull]⟩
      · obtain ⟨w₁, hlen₁, hgrow⟩ := kari_extension_lemma hE hM hpos hlt
        set S' := preimage M w₁ S
        have hpos' : 1 ≤ S'.card := by linarith
        have hdiff' : Fintype.card σ - S'.card ≤ k := by
          have h1 : Fintype.card σ - S.card + S.card = Fintype.card σ :=
            Nat.sub_add_cancel hcard_le
          have h2 : S'.card ≤ Fintype.card σ := by
            simpa [Finset.card_univ] using Finset.card_le_univ S'
          have h3 : Fintype.card σ - S'.card + S'.card = Fintype.card σ :=
            Nat.sub_add_cancel h2
          linarith
        obtain ⟨w₂, hlen₂, huniv₂⟩ := ih S' hdiff' hpos'
        refine ⟨w₂ ++ w₁, ?_, ?_⟩
        · rw [List.length_append, Nat.succ_mul]
          linarith
        · rw [preimage_append, huniv₂]

/-- **Kari's Theorem (2003) — Exact Bound for ALL Eulerian Synchronizing DFAs (`n ≥ 2`):**
Every Eulerian synchronizing DFA on `n ≥ 2` states has a synchronizing word of length at most
`(n - 2) * (n - 1) + 1`. -/
theorem cerny_conjecture_eulerian_kari_bound {α σ : Type*} [Fintype α] [Fintype σ] [DecidableEq σ]
    (M : FiniteDFA α σ) (hE : IsEulerianDFA M) (hM : IsSynchronizing M) (h2 : 2 ≤ Fintype.card σ) :
    ∃ w : List α, IsSynchronizingWord M w ∧
      w.length ≤ (Fintype.card σ - 2) * (Fintype.card σ - 1) + 1 := by
  obtain ⟨a₀, ha₀⟩ := exists_compressing_letter M hM h2
  have hlt_img : (Finset.univ.image (fun q => M.step q a₀)).card < (Finset.univ : Finset σ).card := by
    rw [Finset.card_univ]
    have hsub : Fintype.card σ - 1 + 1 = Fintype.card σ := Nat.sub_add_cancel (by linarith)
    linarith
  have hpair : ∃ x ∈ (Finset.univ : Finset σ), ∃ y ∈ (Finset.univ : Finset σ),
      x ≠ y ∧ M.step x a₀ = M.step y a₀ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt_img
      (fun q hq => Finset.mem_image.mpr ⟨q, hq, rfl⟩)
  obtain ⟨x, _, y, _, hxy, hstep_eq⟩ := hpair
  set s₁ := M.step x a₀
  set S₁ := preimage M [a₀] {s₁}
  have hx_mem : x ∈ S₁ := by simp [S₁, s₁]
  have hy_mem : y ∈ S₁ := by simp [S₁, s₁, hstep_eq]
  have hS₁_ge2 : 2 ≤ S₁.card := by
    have hsub : ({x, y} : Finset σ) ⊆ S₁ := by
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq'
      · exact hx_mem
      · rw [Finset.mem_singleton.mp hq']; exact hy_mem
    have hpair_card : ({x, y} : Finset σ).card = 2 := Finset.card_pair hxy
    linarith [Finset.card_le_card hsub]
  have hdiff : Fintype.card σ - S₁.card ≤ Fintype.card σ - 2 :=
    Nat.sub_le_sub_left hS₁_ge2 (Fintype.card σ)
  obtain ⟨w₂, hlen₂, huniv₂⟩ := kari_grow_to_univ hE hM (Fintype.card σ - 2) S₁ hdiff (by linarith)
  refine ⟨w₂ ++ [a₀], ⟨s₁, fun q => ?_⟩, ?_⟩
  · have hq : q ∈ preimage M (w₂ ++ [a₀]) {s₁} := by
      rw [preimage_append]
      change q ∈ preimage M w₂ S₁
      rw [huniv₂]
      exact Finset.mem_univ q
    simpa [preimage] using hq
  · rw [List.length_append, List.length_singleton]
    linarith

/-- **Full Černý Conjecture Closure for ALL Eulerian Synchronizing DFAs (Kari 2003):**
Every Eulerian synchronizing DFA on any finite state set `σ` has a synchronizing word of length at
most `(Fintype.card σ - 1) ^ 2`. -/
theorem cerny_conjecture_eulerian {α σ : Type*} [Fintype α] [Fintype σ] [DecidableEq σ]
    (M : FiniteDFA α σ) (hE : IsEulerianDFA M) (hM : IsSynchronizing M) :
    ∃ w : List α, IsSynchronizingWord M w ∧ w.length ≤ (Fintype.card σ - 1) ^ 2 := by
  have : Nonempty σ := isSynchronizing_nonempty hM
  have hpos : 1 ≤ Fintype.card σ := Fintype.card_pos
  by_cases h1 : Fintype.card σ = 1
  · obtain ⟨p⟩ := ‹Nonempty σ›
    refine ⟨[], ⟨p, fun q => ?_⟩, by simp⟩
    simp only [FiniteDFA.evalFrom_nil]
    have huniv : (Finset.univ : Finset σ).card ≤ 1 := by rw [Finset.card_univ]; exact le_of_eq h1
    exact Finset.card_le_one.mp huniv q (Finset.mem_univ q) p (Finset.mem_univ p)
  · have h2 : 2 ≤ Fintype.card σ := Nat.lt_of_le_of_ne hpos (Ne.symm h1)
    obtain ⟨w, hw, hlen⟩ := cerny_conjecture_eulerian_kari_bound M hE hM h2
    refine ⟨w, hw, le_trans hlen ?_⟩
    set m := Fintype.card σ - 2
    have hm1 : Fintype.card σ - 1 = m + 1 := by
      have hsub1 : Fintype.card σ - 1 + 1 = Fintype.card σ := Nat.sub_add_cancel hpos
      have hsub2 : m + 2 = Fintype.card σ := Nat.sub_add_cancel h2
      linarith
    rw [hm1]
    nlinarith

end ExactFlickerTheorem.Research.PegBoardCircleBack3

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Positivity

set_option autoImplicit false

/-!
# Peg Board Point #59 — Erdős Problem 481 (Repeated Elements in Affine Semigroups)

Unconditional Lean 4.36 proof of `Erdos481.erdos_481` from
`FormalConjectures/ErdosProblems/481.lean`:

  `theorem erdos_481 {r : ℕ} (a b : Fin r → ℕ) (ha : ∀ i, 0 < a i)`
  `    (hab : 1 < ∑ i, (1 : ℝ) / a i) :`
  `    ∃ k, ¬ ((T a b)^[k] [1]).Nodup`

Proof summary (Klarner 1982):
1. Track a paired list `T2 a b` evolving `(x, P) ↦ (a i * x + b i, a i * P)` from `[(1, 1)]`.
   After `k` steps, its first projections equal `(T a b)^[k] [1]`, its length is `r ^ k`, and every
   entry `(x, P)` satisfies `1 ≤ x`, `1 ≤ P`, and `x ≤ (1 + k * B) * P` where `B = ∑ i, b i`.
2. The sum of `1 / P` over the `k`-th paired list equals `S ^ k` where `S = ∑ i, (1 : ℝ) / a i > 1`,
   giving `S ^ k / (1 + k * B) ≤ ∑_{x ∈ A_k} 1 / x`.
3. If `A_k` has no duplicates, swapping its `r ^ k` positive integers into `Icc 1 (r ^ k)` and
   applying the dyadic harmonic bound `∑_{j=1}^{2^m} 1 / j ≤ m + 1` yields
   `∑_{x ∈ A_k} 1 / x ≤ r * k + 1`.
4. Writing `S = 1 + δ` with `δ > 0`, the cubic binomial lower bound
   `6 * (1 + δ) ^ k ≥ k * (k - 1) * (k - 2) * δ ^ 3` strictly exceeds
   `6 * (1 + k * B) * (r * k + 1)` for large `k`, yielding a contradiction.
-/

namespace Erdos481

/--
For a finite sequence of $n$ (not necessarily distinct) integers $A = (x_1,\ldots,x_n)$, the
sequence `T a b A` of length $rn$ given by $(a_ix_j+b_i)_{1\leq j\leq n, 1\leq i\leq r}$.
-/
def T {r : ℕ} (a b : Fin r → ℕ) (A : List ℕ) : List ℕ :=
  (List.finRange r).flatMap (fun i : Fin r => A.map (fun x : ℕ => a i * x + b i))

section Helpers

private def T2 {r : ℕ} (a b : Fin r → ℕ) (L : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (List.finRange r).flatMap (fun i : Fin r => L.map (fun p : ℕ × ℕ => (a i * p.1 + b i, a i * p.2)))

private lemma map_fst_T2 {r : ℕ} (a b : Fin r → ℕ) (L : List (ℕ × ℕ)) :
    (T2 a b L).map Prod.fst = T a b (L.map Prod.fst) := by
  unfold T2 T
  rw [List.map_flatMap]
  congr 1
  funext i
  rw [List.map_map, List.map_map]
  rfl

private lemma map_fst_T2_iter {r : ℕ} (a b : Fin r → ℕ) (k : ℕ) :
    ((T2 a b)^[k] [(1, 1)]).map Prod.fst = (T a b)^[k] [1] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', map_fst_T2, ih]

private lemma length_T2 {r : ℕ} (a b : Fin r → ℕ) (L : List (ℕ × ℕ)) :
    (T2 a b L).length = r * L.length := by
  unfold T2
  rw [List.length_flatMap]
  have hmap : ((List.finRange r).map (fun i : Fin r =>
      (L.map (fun p : ℕ × ℕ => (a i * p.1 + b i, a i * p.2))).length)) =
      List.replicate r L.length := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp
  rw [hmap, List.sum_replicate, smul_eq_mul]

private lemma length_T_iter {r : ℕ} (a b : Fin r → ℕ) (k : ℕ) :
    ((T a b)^[k] [1]).length = r ^ k := by
  rw [← map_fst_T2_iter, List.length_map]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', length_T2, ih, pow_succ']

private lemma mem_T2_iter_bounds {r : ℕ} (a b : Fin r → ℕ) (ha : ∀ i, 0 < a i) :
    ∀ k : ℕ, ∀ p ∈ (T2 a b)^[k] [(1, 1)],
      1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 ≤ (1 + k * (∑ i : Fin r, b i)) * p.2 := by
  intro k
  induction k with
  | zero =>
    intro p hp
    simp only [Function.iterate_zero_apply, List.mem_singleton] at hp
    subst hp
    exact ⟨le_rfl, le_rfl, by simp⟩
  | succ k ih =>
    intro p hp
    rw [Function.iterate_succ_apply'] at hp
    unfold T2 at hp
    rw [List.mem_flatMap] at hp
    rcases hp with ⟨i, -, hp⟩
    rw [List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩
    obtain ⟨hq1, hq2, hq3⟩ := ih q hq
    have hai : 1 ≤ a i := ha i
    have hP : 1 ≤ a i * q.2 := Nat.mul_le_mul hai hq2
    have hx : 1 ≤ a i * q.1 + b i := le_trans (Nat.mul_le_mul hai hq1) (Nat.le_add_right _ _)
    have hbi : b i ≤ ∑ j : Fin r, b j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    set B : ℕ := ∑ j : Fin r, b j
    have hbound : a i * q.1 + b i ≤ (1 + (k + 1) * B) * (a i * q.2) := by
      have h1 : a i * q.1 ≤ a i * ((1 + k * B) * q.2) := Nat.mul_le_mul_left (a i) hq3
      have h2 : b i ≤ B * (a i * q.2) := le_trans hbi (Nat.le_mul_of_pos_right B hP)
      have h3 : a i * q.1 + b i ≤ a i * ((1 + k * B) * q.2) + B * (a i * q.2) :=
        Nat.add_le_add h1 h2
      have h4 : a i * ((1 + k * B) * q.2) + B * (a i * q.2) = (1 + (k + 1) * B) * (a i * q.2) := by
        ring
      exact h4 ▸ h3
    exact ⟨hx, hP, hbound⟩

private lemma list_sum_map_finRange {r : ℕ} (f : Fin r → ℝ) :
    ((List.finRange r).map f).sum = ∑ i : Fin r, f i := by
  have h : (List.finRange r).toFinset = (Finset.univ : Finset (Fin r)) := by
    ext i
    simp
  rw [← h, List.sum_toFinset f (List.nodup_finRange r)]

private lemma sum_map_mul_left {α : Type*} (c : ℝ) (f : α → ℝ) (L : List α) :
    (L.map (fun x => c * f x)).sum = c * (L.map f).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

private lemma list_sum_flatMap {α : Type*} (f : α → List ℝ) (L : List α) :
    (L.flatMap f).sum = (L.map (fun x => (f x).sum)).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons, ih]

private lemma invSndSum_T2 {r : ℕ} (a b : Fin r → ℕ) (L : List (ℕ × ℕ)) :
    ((T2 a b L).map (fun p : ℕ × ℕ => (1 : ℝ) / (p.2 : ℝ))).sum =
      (∑ i : Fin r, (1 : ℝ) / (a i : ℝ)) * (L.map (fun p : ℕ × ℕ => (1 : ℝ) / (p.2 : ℝ))).sum := by
  unfold T2
  rw [List.map_flatMap, list_sum_flatMap]
  have hinner : ∀ i : Fin r,
      ((L.map (fun p : ℕ × ℕ => (a i * p.1 + b i, a i * p.2))).map
        (fun p => (1 : ℝ) / (p.2 : ℝ))).sum =
      ((1 : ℝ) / (a i : ℝ)) * (L.map (fun p => (1 : ℝ) / (p.2 : ℝ))).sum := by
    intro i
    rw [List.map_map]
    have hfun : ((fun p : ℕ × ℕ => (1 : ℝ) / (p.2 : ℝ)) ∘
        fun p : ℕ × ℕ => (a i * p.1 + b i, a i * p.2)) =
        (fun p : ℕ × ℕ => ((1 : ℝ) / (a i : ℝ)) * ((1 : ℝ) / (p.2 : ℝ))) := by
      funext p
      simp only [Function.comp_apply, Nat.cast_mul]
      rw [one_div_mul_one_div]
    rw [hfun, sum_map_mul_left]
  simp only [hinner]
  have hsum_mul : ∀ (M : List (Fin r)) (C : ℝ),
      (M.map (fun i => ((1 : ℝ) / (a i : ℝ)) * C)).sum =
      (M.map (fun i => (1 : ℝ) / (a i : ℝ))).sum * C := by
    intro M C
    induction M with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      ring
  rw [hsum_mul, list_sum_map_finRange]

private lemma invSndSum_T2_iter {r : ℕ} (a b : Fin r → ℕ) (k : ℕ) :
    (((T2 a b)^[k] [(1, 1)]).map (fun p => (1 : ℝ) / (p.2 : ℝ))).sum =
      (∑ i : Fin r, (1 : ℝ) / (a i : ℝ)) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', invSndSum_T2, ih, pow_succ']

private lemma list_sum_map_le_map {α : Type*} {L : List α} {f g : α → ℝ}
    (h : ∀ x ∈ L, f x ≤ g x) :
    (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

private lemma inv_sum_lower_bound {r : ℕ} (a b : Fin r → ℕ) (ha : ∀ i, 0 < a i) (k : ℕ) :
    (∑ i : Fin r, (1 : ℝ) / (a i : ℝ)) ^ k ≤
      (1 + (k : ℝ) * ((∑ i : Fin r, b i : ℕ) : ℝ)) *
        (((T a b)^[k] [1]).map (fun x : ℕ => (1 : ℝ) / (x : ℝ))).sum := by
  set B : ℕ := ∑ i : Fin r, b i
  set C : ℝ := 1 + (k : ℝ) * (B : ℝ)
  rw [← map_fst_T2_iter, List.map_map, ← invSndSum_T2_iter a b k]
  rw [← sum_map_mul_left]
  apply list_sum_map_le_map
  intro p hp
  obtain ⟨hp1, hp2, hp3⟩ := mem_T2_iter_bounds a b ha k p hp
  have hp1_pos : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast hp1
  have hp2_pos : (0 : ℝ) < (p.2 : ℝ) := by exact_mod_cast hp2
  have hp3_real : (p.1 : ℝ) ≤ C * (p.2 : ℝ) := by
    have hle : (p.1 : ℝ) ≤ (((1 + k * B) * p.2 : ℕ) : ℝ) := by exact_mod_cast hp3
    push_cast at hle
    exact hle
  simp only [Function.comp_apply]
  rw [div_le_iff₀ hp2_pos]
  calc
    (1 : ℝ) = (p.1 : ℝ) * ((1 : ℝ) / (p.1 : ℝ)) := by field_simp
    _ ≤ (C * (p.2 : ℝ)) * ((1 : ℝ) / (p.1 : ℝ)) := by
      exact mul_le_mul_of_nonneg_right hp3_real (by positivity)
    _ = C * ((1 : ℝ) / (p.1 : ℝ)) * (p.2 : ℝ) := by ring

private lemma sum_inv_le_harmonic (s : Finset ℕ) (hs : ∀ x ∈ s, 1 ≤ x) :
    ∑ x ∈ s, (1 : ℝ) / (x : ℝ) ≤ ∑ j ∈ Finset.Icc 1 s.card, (1 : ℝ) / (j : ℝ) := by
  rcases Nat.eq_zero_or_pos s.card with h0 | hpos
  · rw [Finset.card_eq_zero.mp h0]
    simp
  · set m : ℕ := s.card
    set I : Finset ℕ := Finset.Icc 1 m
    have hI_card : I.card = m := by simp [I]
    have hs_split : ∑ x ∈ s, (1 : ℝ) / (x : ℝ) =
        ∑ x ∈ s ∩ I, (1 : ℝ) / (x : ℝ) + ∑ x ∈ s \ I, (1 : ℝ) / (x : ℝ) := by
      have hu : s ∩ I ∪ s \ I = s := by
        ext x
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        tauto
      rw [← Finset.sum_union disjoint_inf_sdiff, hu]
    have hI_split : ∑ j ∈ I, (1 : ℝ) / (j : ℝ) =
        ∑ j ∈ s ∩ I, (1 : ℝ) / (j : ℝ) + ∑ j ∈ I \ s, (1 : ℝ) / (j : ℝ) := by
      have hu : I ∩ s ∪ I \ s = I := by
        ext x
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        tauto
      have hcomm : s ∩ I = I ∩ s := Finset.inter_comm s I
      rw [hcomm, ← Finset.sum_union disjoint_inf_sdiff, hu]
    have hcard_eq : (s \ I).card = (I \ s).card := by
      have h1 : (s ∩ I).card + (s \ I).card = m := Finset.card_inter_add_card_sdiff s I
      have h2 : (I ∩ s).card + (I \ s).card = m := by
        rw [Finset.card_inter_add_card_sdiff I s, hI_card]
      rw [Finset.inter_comm] at h2
      linarith
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hpos
    have hleft : ∑ x ∈ s \ I, (1 : ℝ) / (x : ℝ) ≤ ((s \ I).card : ℝ) * ((1 : ℝ) / (m : ℝ)) := by
      calc
        ∑ x ∈ s \ I, (1 : ℝ) / (x : ℝ) ≤ ∑ _x ∈ s \ I, (1 : ℝ) / (m : ℝ) := by
          apply Finset.sum_le_sum
          intro x hx
          have hxs : x ∈ s := (Finset.mem_sdiff.mp hx).1
          have hxI : x ∉ I := (Finset.mem_sdiff.mp hx).2
          have hx1 : 1 ≤ x := hs x hxs
          have hxm : m < x := by
            by_contra hle
            push Not at hle
            exact hxI (Finset.mem_Icc.mpr ⟨hx1, hle⟩)
          exact one_div_le_one_div_of_le hm_pos (by exact_mod_cast le_of_lt hxm)
        _ = ((s \ I).card : ℝ) * ((1 : ℝ) / (m : ℝ)) := by simp
    have hright : ((I \ s).card : ℝ) * ((1 : ℝ) / (m : ℝ)) ≤ ∑ j ∈ I \ s, (1 : ℝ) / (j : ℝ) := by
      calc
        ((I \ s).card : ℝ) * ((1 : ℝ) / (m : ℝ)) = ∑ _j ∈ I \ s, (1 : ℝ) / (m : ℝ) := by simp
        _ ≤ ∑ j ∈ I \ s, (1 : ℝ) / (j : ℝ) := by
          apply Finset.sum_le_sum
          intro j hj
          have hjI : j ∈ I := (Finset.mem_sdiff.mp hj).1
          have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hjI).1
          have hjm : j ≤ m := (Finset.mem_Icc.mp hjI).2
          have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj1
          exact one_div_le_one_div_of_le hj_pos (by exact_mod_cast hjm)
    rw [hs_split, hI_split]
    have hcard_real : ((s \ I).card : ℝ) = ((I \ s).card : ℝ) := by exact_mod_cast hcard_eq
    rw [hcard_real] at hleft
    linarith

private lemma dyadic_harmonic_bound (m : ℕ) :
    ∑ j ∈ Finset.Icc (1 : ℕ) (2 ^ m), (1 : ℝ) / (j : ℝ) ≤ (m : ℝ) + 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hle : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hle2 : 2 ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m)
    have hunion : Finset.Icc (1 : ℕ) (2 ^ (m + 1)) =
        Finset.Icc (1 : ℕ) (2 ^ m) ∪ Finset.Ioc (2 ^ m) (2 ^ (m + 1)) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
      constructor
      · intro ⟨h1, h2⟩
        rcases le_or_gt j (2 ^ m) with h | h
        · exact Or.inl ⟨h1, h⟩
        · exact Or.inr ⟨h, h2⟩
      · intro h
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨h1, le_trans h2 hle2⟩
        · exact ⟨le_trans hle (le_of_lt h1), h2⟩
    have hdisj : Disjoint (Finset.Icc (1 : ℕ) (2 ^ m)) (Finset.Ioc (2 ^ m) (2 ^ (m + 1))) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      have h1 := (Finset.mem_Icc.mp hj1).2
      have h2 := (Finset.mem_Ioc.mp hj2).1
      linarith
    rw [hunion, Finset.sum_union hdisj]
    have hblock : ∑ j ∈ Finset.Ioc (2 ^ m : ℕ) (2 ^ (m + 1)), (1 : ℝ) / (j : ℝ) ≤ 1 := by
      have hpow_pos : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
      calc
        ∑ j ∈ Finset.Ioc (2 ^ m : ℕ) (2 ^ (m + 1)), (1 : ℝ) / (j : ℝ)
            ≤ ∑ _j ∈ Finset.Ioc (2 ^ m : ℕ) (2 ^ (m + 1)), (1 : ℝ) / ((2 ^ m : ℕ) : ℝ) := by
          apply Finset.sum_le_sum
          intro j hj
          have hgt : 2 ^ m < j := (Finset.mem_Ioc.mp hj).1
          exact one_div_le_one_div_of_le hpow_pos (by exact_mod_cast le_of_lt hgt)
        _ = ((Finset.Ioc (2 ^ m : ℕ) (2 ^ (m + 1))).card : ℝ) * ((1 : ℝ) / ((2 ^ m : ℕ) : ℝ)) := by
          simp
        _ = ((2 ^ m : ℕ) : ℝ) * ((1 : ℝ) / ((2 ^ m : ℕ) : ℝ)) := by
          have hcard : (Finset.Ioc (2 ^ m : ℕ) (2 ^ (m + 1))).card = 2 ^ m := by
            rw [Nat.card_Ioc, pow_succ, mul_two, Nat.add_sub_cancel_left]
          rw [hcard]
        _ = 1 := by field_simp
    push_cast
    linarith

private lemma one_add_pow_ge_linear {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ) :
    (n : ℝ) * δ ≤ (1 + δ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : (1 : ℝ) ≤ (1 + δ) ^ n := one_le_pow₀ (by linarith)
    rw [pow_succ]
    push_cast
    nlinarith

private lemma one_add_pow_ge_quad {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ) :
    (n : ℝ) * ((n : ℝ) - 1) * δ ^ 2 ≤ 2 * (1 + δ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hlin := one_add_pow_ge_linear hδ n
    have hstep : 2 * (n : ℝ) * δ ^ 2 ≤ 2 * δ * (1 + δ) ^ n := by nlinarith
    have hid1 : ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) * δ ^ 2 =
        (n : ℝ) * ((n : ℝ) - 1) * δ ^ 2 + 2 * (n : ℝ) * δ ^ 2 := by
      push_cast; ring
    have hid2 : 2 * (1 + δ) ^ (n + 1) = 2 * (1 + δ) ^ n + 2 * δ * (1 + δ) ^ n := by
      rw [pow_succ]; ring
    linarith

private lemma one_add_pow_ge_cubic {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ) :
    (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * δ ^ 3 ≤ 6 * (1 + δ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hquad := one_add_pow_ge_quad hδ n
    have hstep : 3 * (n : ℝ) * ((n : ℝ) - 1) * δ ^ 3 ≤ 6 * δ * (1 + δ) ^ n := by nlinarith
    have hid1 : ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) * (((n + 1 : ℕ) : ℝ) - 2) * δ ^ 3 =
        (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * δ ^ 3 +
          3 * (n : ℝ) * ((n : ℝ) - 1) * δ ^ 3 := by
      push_cast; ring
    have hid2 : 6 * (1 + δ) ^ (n + 1) = 6 * (1 + δ) ^ n + 6 * δ * (1 + δ) ^ n := by
      rw [pow_succ]; ring
    linarith

end Helpers

/--
Let $a_1,\ldots,a_r,b_1,\ldots,b_r\in \mathbb{N}$ such that $\sum_{i}\frac{1}{a_i}>1$. For any
finite sequence of $n$ (not necessarily distinct) integers $A=(x_1,\ldots,x_n)$ let $T(A)$ denote
the sequence of length $rn$ given by
$$(a_ix_j+b_i)_{1\leq j\leq n, 1\leq i\leq r}.$$
Prove that, if $A_1=(1)$ and $A_{i+1}=T(A_i)$, then there must be some $A_k$ with repeated
elements.

This is true. This appears to have first been shown by Klarner [Kl82], with a generalisation
given by Kolpakov and Talambutsa [KoTa22]. Essentially the same proof was found independently by
Barreto in the comment section.
-/
theorem erdos_481 {r : ℕ} (a b : Fin r → ℕ) (ha : ∀ i, 0 < a i)
    (hab : 1 < ∑ i, (1 : ℝ) / a i) :
    ∃ k, ¬ ((T a b)^[k] [1]).Nodup := by
  by_contra hall
  push Not at hall
  set S : ℝ := ∑ i : Fin r, (1 : ℝ) / (a i : ℝ)
  set δ : ℝ := S - 1
  have hδ : 0 < δ := sub_pos.mpr hab
  have hS : S = 1 + δ := by ring
  set B : ℕ := ∑ i : Fin r, b i
  have hkey : ∀ k : ℕ, S ^ k ≤ (1 + (k : ℝ) * (B : ℝ)) * ((r : ℝ) * (k : ℝ) + 1) := by
    intro k
    have hlow := inv_sum_lower_bound a b ha k
    set A : List ℕ := (T a b)^[k] [1] with hA_def
    have hnodup : A.Nodup := hall k
    have hpos : ∀ x ∈ A.toFinset, 1 ≤ x := by
      intro x hx
      rw [List.mem_toFinset, hA_def, ← map_fst_T2_iter, List.mem_map] at hx
      rcases hx with ⟨p, hp, rfl⟩
      exact (mem_T2_iter_bounds a b ha k p hp).1
    have hlist_sum : (A.map (fun x : ℕ => (1 : ℝ) / (x : ℝ))).sum =
        ∑ x ∈ A.toFinset, (1 : ℝ) / (x : ℝ) :=
      (List.sum_toFinset (fun x : ℕ => (1 : ℝ) / (x : ℝ)) hnodup).symm
    have hcard : A.toFinset.card = r ^ k := by
      rw [List.toFinset_card_of_nodup hnodup, hA_def, length_T_iter]
    have hr_le : r ^ k ≤ 2 ^ (r * k) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left (le_of_lt Nat.lt_two_pow_self) k
    have hup : ∑ x ∈ A.toFinset, (1 : ℝ) / (x : ℝ) ≤ (r : ℝ) * (k : ℝ) + 1 := by
      calc
        ∑ x ∈ A.toFinset, (1 : ℝ) / (x : ℝ)
            ≤ ∑ j ∈ Finset.Icc 1 A.toFinset.card, (1 : ℝ) / (j : ℝ) :=
          sum_inv_le_harmonic A.toFinset hpos
        _ = ∑ j ∈ Finset.Icc (1 : ℕ) (r ^ k), (1 : ℝ) / (j : ℝ) := by rw [hcard]
        _ ≤ ∑ j ∈ Finset.Icc (1 : ℕ) (2 ^ (r * k)), (1 : ℝ) / (j : ℝ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro j hj
            exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
              le_trans (Finset.mem_Icc.mp hj).2 hr_le⟩
          · intro j _ _
            positivity
        _ ≤ ((r * k : ℕ) : ℝ) + 1 := dyadic_harmonic_bound (r * k)
        _ = (r : ℝ) * (k : ℝ) + 1 := by push_cast; ring
    have hfac_nonneg : 0 ≤ 1 + (k : ℝ) * (B : ℝ) := by positivity
    calc
      S ^ k ≤ (1 + (k : ℝ) * (B : ℝ)) * (A.map (fun x : ℕ => (1 : ℝ) / (x : ℝ))).sum := hlow
      _ = (1 + (k : ℝ) * (B : ℝ)) * ∑ x ∈ A.toFinset, (1 : ℝ) / (x : ℝ) := by rw [hlist_sum]
      _ ≤ (1 + (k : ℝ) * (B : ℝ)) * ((r : ℝ) * (k : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hup hfac_nonneg
  set M : ℝ := 24 * (1 + (B : ℝ)) * ((r : ℝ) + 1) / δ ^ 3
  obtain ⟨k0, hk0⟩ := exists_nat_gt M
  set k : ℕ := max k0 4
  have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_right k0 4
  have hkM : M < (k : ℝ) := lt_of_lt_of_le hk0 (by exact_mod_cast le_max_left k0 4)
  have h1 : (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * δ ^ 3 ≤ 6 * S ^ k := by
    rw [hS]
    exact one_add_pow_ge_cubic (le_of_lt hδ) k
  have h2 : 6 * S ^ k ≤ 6 * (1 + (k : ℝ) * (B : ℝ)) * ((r : ℝ) * (k : ℝ) + 1) := by
    have hk_key := hkey k
    linarith
  have h3 : 6 * (1 + (k : ℝ) * (B : ℝ)) * ((r : ℝ) * (k : ℝ) + 1) ≤
      6 * (1 + (B : ℝ)) * ((r : ℝ) + 1) * (k : ℝ) ^ 2 := by
    have hB0 : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
    have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    have hA : 1 + (k : ℝ) * (B : ℝ) ≤ (1 + (B : ℝ)) * (k : ℝ) := by nlinarith
    have hC : (r : ℝ) * (k : ℝ) + 1 ≤ ((r : ℝ) + 1) * (k : ℝ) := by nlinarith
    have hA0 : 0 ≤ 1 + (k : ℝ) * (B : ℝ) := by positivity
    have hC0 : 0 ≤ ((r : ℝ) + 1) * (k : ℝ) := by positivity
    nlinarith
  have h4 : (k : ℝ) ^ 3 * δ ^ 3 / 4 ≤ (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * δ ^ 3 := by
    have hδ3 : 0 < δ ^ 3 := by positivity
    have hk_half1 : (k : ℝ) / 2 ≤ (k : ℝ) - 1 := by linarith
    have hk_half2 : (k : ℝ) / 2 ≤ (k : ℝ) - 2 := by linarith
    have hprod : (k : ℝ) ^ 3 / 4 ≤ (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) := by nlinarith
    nlinarith
  have h5 : (k : ℝ) ^ 3 * δ ^ 3 / 4 ≤ 6 * (1 + (B : ℝ)) * ((r : ℝ) + 1) * (k : ℝ) ^ 2 :=
    le_trans h4 (le_trans h1 (le_trans h2 h3))
  have hδ3_pos : 0 < δ ^ 3 := by positivity
  have hM_mul : 24 * (1 + (B : ℝ)) * ((r : ℝ) + 1) < (k : ℝ) * δ ^ 3 := by
    have hlt := (div_lt_iff₀ hδ3_pos).mp hkM
    linarith
  have hk2_pos : 0 < (k : ℝ) ^ 2 := by positivity
  nlinarith

end Erdos481

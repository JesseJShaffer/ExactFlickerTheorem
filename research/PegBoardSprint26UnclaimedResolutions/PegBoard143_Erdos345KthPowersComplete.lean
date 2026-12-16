import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Peg Board #143 — Additive Completeness of Positive `k`-th Powers (`ErdosProblems/345.lean`)

Full pure-discrete formalization of Sprague (1948) / Birch (1959) / Kim (2017): for every
`k ≥ 1`, every sufficiently large natural number is a sum of distinct positive `k`-th powers,
closing the unclaimed `research solved` target `kthPowers_isAddComplete` from
`FormalConjectures/ErdosProblems/345.lean`.

The proof is 100% elementary and discrete (zero Waring's problem, zero `ℝ`/`ℂ`):
1. A multilinear `k`-fold finite-difference identity over `S ⊆ Fin k` produces disjoint pairs
   of `2^(k - 1)` positive `k`-th powers with exact step `L * s^k`, where
   `L = k! * ∏_{i < k} 2^i`.
2. Cascading scales `s = 2^t` (`2^k` copies per scale) builds an unbroken arithmetic
   progression of step `L` whose span `2^((k + 1) * T)` outstrips `(M_T + 1)^k + S_res`.
3. Adding `L` residue-seed bases `1 + j * L` (`j = 1, ..., L`) converts step `L` into a solid
   consecutive interval of length `≥ (M_T + 1)^k`.
4. Richert's greedy completeness lemma extends the interval to all `n ≥ A`.

Companion open conjecture `erdos_345` remains explicitly **OPEN** and is not claimed here.
-/

open Finset Filter

namespace PegBoard143_Erdos345KthPowersComplete

/-- The set of finite subset sums of a set `A ⊆ ℕ`. -/
def subsetSums (A : Set ℕ) : Set ℕ :=
  {n | ∃ B : Finset ℕ, (B : Set ℕ) ⊆ A ∧ n = ∑ i ∈ B, i}

/-- A set `A ⊆ ℕ` is additively complete if every sufficiently large natural number is a
finite subset sum of `A`. -/
def IsAddComplete (A : Set ℕ) : Prop :=
  ∀ᶠ n in Filter.atTop, n ∈ subsetSums A

/-- The set of positive `k`-th powers `{n^k | n > 0}`. -/
def kthPowers (k : ℕ) : Set ℕ :=
  {x | ∃ n : ℕ, 0 < n ∧ n ^ k = x}

/-! ### Part 1: Richert's greedy completeness lemma for positive `k`-th powers -/

/-- Every integer in `[A, A + W]` is the sum of `k`-th powers of distinct positive bases `≤ M`. -/
private def HasInterval (k M A W : ℕ) : Prop :=
  ∀ n : ℕ, A ≤ n → n ≤ A + W →
    ∃ B : Finset ℕ, (∀ b ∈ B, 0 < b ∧ b ≤ M) ∧ ∑ b ∈ B, b ^ k = n

/-- For `k ≥ 1` and `m ≥ 2^k`, `(m + 1)^k ≤ 2 * m^k`. -/
private lemma succ_pow_le_two_mul_pow {k m : ℕ} (hk : 0 < k) (hm : 2 ^ k ≤ m) :
    (m + 1) ^ k ≤ 2 * m ^ k := by
  rw [add_pow]
  rw [Finset.sum_range_succ]
  simp only [one_pow, mul_one, Nat.choose_self]
  have hrest : ∑ i ∈ Finset.range k, m ^ i * k.choose i ≤ m ^ k := by
    have hle1 : ∑ i ∈ Finset.range k, m ^ i * k.choose i ≤
        ∑ i ∈ Finset.range k, m ^ (k - 1) * k.choose i := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hik : i ≤ k - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hi)
      have hmpos : 1 ≤ m := le_trans (Nat.one_le_pow k 2 (by norm_num)) hm
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hmpos hik)
    have hle2 : ∑ i ∈ Finset.range k, m ^ (k - 1) * k.choose i ≤ 2 ^ k * m ^ (k - 1) := by
      rw [← Finset.mul_sum, mul_comm]
      have hsub : ∑ i ∈ Finset.range k, k.choose i ≤ ∑ i ∈ Finset.range (k + 1), k.choose i := by
        rw [Finset.sum_range_succ]
        exact Nat.le_add_right _ _
      rw [Nat.sum_range_choose k] at hsub
      exact Nat.mul_le_mul_right _ hsub
    have hle3 : 2 ^ k * m ^ (k - 1) ≤ m ^ k := by
      calc
        2 ^ k * m ^ (k - 1) ≤ m * m ^ (k - 1) := Nat.mul_le_mul_right _ hm
        _ = m ^ (k - 1 + 1) := by rw [pow_succ, mul_comm]
        _ = m ^ k := by rw [Nat.sub_add_cancel hk]
    exact hle1.trans (hle2.trans hle3)
  linarith

/-- Adding one fresh power `(M + 1)^k` extends an interval `[A, A + W]` when `(M + 1)^k ≤ W`. -/
private lemma hasInterval_step {k M A W : ℕ} (hI : HasInterval k M A W)
    (hW : (M + 1) ^ k ≤ W) :
    HasInterval k (M + 1) A (W + (M + 1) ^ k) := by
  intro n hAn hn_hi
  by_cases hle : n ≤ A + W
  · obtain ⟨B, hB, hsum⟩ := hI n hAn hle
    exact ⟨B, fun b hb => ⟨(hB b hb).1, Nat.le_succ_of_le (hB b hb).2⟩, hsum⟩
  · push Not at hle
    have hsub_ge : A ≤ n - (M + 1) ^ k := by
      have h1 : A + (M + 1) ^ k ≤ n := by linarith
      exact Nat.le_sub_of_add_le h1
    have hsub_le : n - (M + 1) ^ k ≤ A + W := Nat.sub_le_of_le_add (by linarith)
    obtain ⟨B, hB, hsum⟩ := hI (n - (M + 1) ^ k) hsub_ge hsub_le
    have hnotmem : M + 1 ∉ B := fun hm => by linarith [(hB (M + 1) hm).2]
    refine ⟨insert (M + 1) B, ?_, ?_⟩
    · intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hbB
      · exact ⟨Nat.succ_pos M, le_refl _⟩
      · exact ⟨(hB b hbB).1, Nat.le_succ_of_le (hB b hbB).2⟩
    · rw [Finset.sum_insert hnotmem, hsum]
      have hge : (M + 1) ^ k ≤ n := by linarith
      linarith [Nat.sub_add_cancel hge]

/-- **Richert's Greedy Completeness Lemma:** a single interval `[A, A + W]` from bases `≤ M`
with `2^k ≤ M` and `(M + 1)^k ≤ W` yields `IsAddComplete (kthPowers k)`. -/
private lemma isAddComplete_of_hasInterval {k M A W : ℕ} (hk : 0 < k) (hM : 2 ^ k ≤ M)
    (hI : HasInterval k M A W) (hW : (M + 1) ^ k ≤ W) :
    IsAddComplete (kthPowers k) := by
  have hgrow : ∀ t : ℕ, ∃ Wt : ℕ, HasInterval k (M + t) A Wt ∧ (M + t + 1) ^ k ≤ Wt ∧ W + t ≤ Wt := by
    intro t
    induction t with
    | zero =>
      exact ⟨W, hI, hW, by simp⟩
    | succ t ih =>
      obtain ⟨Wt, hIt, hWt, hlin⟩ := ih
      refine ⟨Wt + (M + t + 1) ^ k, hasInterval_step hIt hWt, ?_, ?_⟩
      · have hle : 2 ^ k ≤ M + t + 1 := by linarith
        have h2 := succ_pow_le_two_mul_pow hk hle
        have hstep : M + (t + 1) + 1 = M + t + 1 + 1 := by ring
        rw [hstep]
        linarith
      · have hpos : 1 ≤ (M + t + 1) ^ k := Nat.one_le_pow k _ (Nat.succ_pos _)
        linarith
  rw [IsAddComplete, Filter.eventually_atTop]
  refine ⟨A, fun n hAn => ?_⟩
  obtain ⟨Wt, hIt, _, hlin⟩ := hgrow n
  have hn_le : n ≤ A + Wt := by linarith
  obtain ⟨B, hB, hsum⟩ := hIt n hAn hn_le
  refine ⟨B.image (fun b => b ^ k), ?_, ?_⟩
  · intro x hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    exact ⟨b, (hB b hb).1, rfl⟩
  · rw [Finset.sum_image]
    · exact hsum.symm
    · intro b₁ _ b₂ _ heq
      exact Nat.pow_left_injective (Nat.ne_of_gt hk) heq

/-! ### Part 2: Multilinear `k`-fold finite-difference identity -/

/-- Subset sum of `h : Fin m → ℕ` over `S : Finset (Fin m)`. -/
private def subSum {m : ℕ} (h : Fin m → ℕ) (S : Finset (Fin m)) : ℕ :=
  ∑ i ∈ S, h i

/-- Multilinear finite-difference identity over `Finset (Fin m)`:
for `d ≤ m`, `∑ S, (-1)^(m - |S|) * (r + ∑_{i ∈ S} h i)^d` equals `m! * ∏ h i` if `d = m`
and `0` if `d < m`. -/
theorem multilinear_diff_pow :
    ∀ (m : ℕ) (d : ℕ), d ≤ m → ∀ (r : ℕ) (h : Fin m → ℕ),
      ∑ S : Finset (Fin m), (-1 : ℤ) ^ (m - S.card) * ((r + subSum h S : ℕ) : ℤ) ^ d =
        if d = m then (m.factorial : ℤ) * ∏ i : Fin m, (h i : ℤ) else 0
  | 0, d, hdm, _, _ => by
      have hd0 : d = 0 := Nat.eq_zero_of_le_zero hdm
      subst hd0
      simp
  | m + 1, d, hdm, r, h => by
      let h' : Fin m → ℕ := fun i => h i.castSucc
      let c : ℕ := h (Fin.last m)
      -- Split `Finset (Fin (m + 1))` into subsets omitting `Fin.last m` and containing `Fin.last m`.
      let emb : Finset (Fin m) → Finset (Fin (m + 1)) := fun T => T.map Fin.castSuccEmb
      let dropLastSet : Finset (Fin (m + 1)) → Finset (Fin m) :=
        fun S => Finset.univ.filter fun i : Fin m => i.castSucc ∈ S
      let S0 : Finset (Finset (Fin (m + 1))) := Finset.univ.filter fun S => Fin.last m ∉ S
      let S1 : Finset (Finset (Fin (m + 1))) := Finset.univ.filter fun S => Fin.last m ∈ S
      have hdisj : Disjoint S0 S1 := by
        rw [Finset.disjoint_left]
        intro S h0 h1
        exact (Finset.mem_filter.mp h0).2 (Finset.mem_filter.mp h1).2
      have hunion : S0 ∪ S1 = Finset.univ := by
        ext S
        simp only [S0, S1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact iff_true_intro (em' (Fin.last m ∈ S))
      have hsub_emb : ∀ T : Finset (Fin m), subSum h (emb T) = subSum h' T := by
        intro T
        simp only [subSum, emb, Finset.sum_map, Fin.castSuccEmb_apply, h']
      have hnot_last : ∀ T : Finset (Fin m), Fin.last m ∉ emb T := by
        intro T hm
        obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hm
        exact Fin.castSucc_ne_last i hi
      have hcard_emb : ∀ T : Finset (Fin m), (emb T).card = T.card := fun T => Finset.card_map _
      have hdrop_emb : ∀ T : Finset (Fin m), dropLastSet (emb T) = T := by
        intro T
        ext i
        simp only [dropLastSet, emb, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_map, Fin.castSuccEmb_apply]
        exact ⟨fun ⟨j, hj, hij⟩ => Fin.castSucc_injective m hij ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩
      have hdrop_ins : ∀ T : Finset (Fin m), dropLastSet (insert (Fin.last m) (emb T)) = T := by
        intro T
        ext i
        simp only [dropLastSet, emb, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply, Fin.castSucc_ne_last, false_or]
        exact ⟨fun ⟨j, hj, hij⟩ => Fin.castSucc_injective m hij ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩
      have hsum0 :
          ∑ S ∈ S0, (-1 : ℤ) ^ (m + 1 - S.card) * ((r + subSum h S : ℕ) : ℤ) ^ d =
            ∑ T : Finset (Fin m),
              -((-1 : ℤ) ^ (m - T.card) * ((r + subSum h' T : ℕ) : ℤ) ^ d) := by
        refine Finset.sum_bij (fun S _ => dropLastSet S) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro A hA B hB heq
          have hAn : Fin.last m ∉ A := (Finset.mem_filter.mp hA).2
          have hBn : Fin.last m ∉ B := (Finset.mem_filter.mp hB).2
          ext x
          refine Fin.lastCases ?_ (fun i => ?_) x
          · exact iff_of_false hAn hBn
          · have hi := Finset.ext_iff.mp heq i
            simpa only [dropLastSet, Finset.mem_filter, Finset.mem_univ, true_and] using hi
        · intro T _
          exact ⟨emb T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot_last T⟩, hdrop_emb T⟩
        · intro S hS
          have hSn : Fin.last m ∉ S := (Finset.mem_filter.mp hS).2
          set T := dropLastSet S
          have hS_eq : S = emb T := by
            ext x
            refine Fin.lastCases ?_ (fun i => ?_) x
            · exact iff_of_false hSn (hnot_last T)
            · simp only [T, dropLastSet, emb, Finset.mem_map, Finset.mem_filter,
                Finset.mem_univ, true_and, Fin.castSuccEmb_apply]
              exact ⟨fun hi => ⟨i, hi, rfl⟩, fun ⟨j, hj, hij⟩ => Fin.castSucc_injective m hij ▸ hj⟩
          have hTle : T.card ≤ m := by
            have := Finset.card_le_card (Finset.subset_univ T)
            simpa [Finset.card_univ, Fintype.card_fin] using this
          have hsub_step : m + 1 - T.card = (m - T.card) + 1 := Nat.succ_sub hTle
          conv_lhs => rw [hS_eq]
          rw [hcard_emb, hsub_emb, hsub_step, pow_succ]
          ring
      have hsum1 :
          ∑ S ∈ S1, (-1 : ℤ) ^ (m + 1 - S.card) * ((r + subSum h S : ℕ) : ℤ) ^ d =
            ∑ T : Finset (Fin m),
              (-1 : ℤ) ^ (m - T.card) * (((r + subSum h' T : ℕ) : ℤ) + (c : ℤ)) ^ d := by
        refine Finset.sum_bij (fun S _ => dropLastSet S) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro A hA B hB heq
          have hAm : Fin.last m ∈ A := (Finset.mem_filter.mp hA).2
          have hBm : Fin.last m ∈ B := (Finset.mem_filter.mp hB).2
          ext x
          refine Fin.lastCases ?_ (fun i => ?_) x
          · exact iff_of_true hAm hBm
          · have hi := Finset.ext_iff.mp heq i
            simpa only [dropLastSet, Finset.mem_filter, Finset.mem_univ, true_and] using hi
        · intro T _
          exact ⟨insert (Fin.last m) (emb T),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _⟩, hdrop_ins T⟩
        · intro S hS
          have hSm : Fin.last m ∈ S := (Finset.mem_filter.mp hS).2
          set T := dropLastSet S
          have hS_eq : S = insert (Fin.last m) (emb T) := by
            ext x
            refine Fin.lastCases ?_ (fun i => ?_) x
            · exact iff_of_true hSm (Finset.mem_insert_self _ _)
            · simp only [T, dropLastSet, emb, Finset.mem_insert, Finset.mem_map,
                Finset.mem_filter, Finset.mem_univ, true_and, Fin.castSuccEmb_apply,
                Fin.castSucc_ne_last, false_or]
              exact ⟨fun hi => ⟨i, hi, rfl⟩, fun ⟨j, hj, hij⟩ => Fin.castSucc_injective m hij ▸ hj⟩
          conv_lhs => rw [hS_eq]
          rw [Finset.card_insert_of_notMem (hnot_last T), hcard_emb, Nat.add_sub_add_right]
          have hss : subSum h (insert (Fin.last m) (emb T)) = subSum h' T + c := by
            unfold subSum
            rw [Finset.sum_insert (hnot_last T), add_comm]
            change subSum h (emb T) + h (Fin.last m) = subSum h' T + c
            rw [hsub_emb]
          rw [hss]
          push_cast
          ring
      have hsplit :
          ∑ S : Finset (Fin (m + 1)), (-1 : ℤ) ^ (m + 1 - S.card) * ((r + subSum h S : ℕ) : ℤ) ^ d =
            ∑ T : Finset (Fin m), (-1 : ℤ) ^ (m - T.card) *
              ((((r + subSum h' T : ℕ) : ℤ) + (c : ℤ)) ^ d - ((r + subSum h' T : ℕ) : ℤ) ^ d) := by
        rw [← hunion, Finset.sum_union hdisj, hsum0, hsum1, add_comm, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun T _ => ?_
        ring
      rw [hsplit]
      -- Expand `(A + c)^d - A^d` via binomial theorem and swap sums.
      have hexp : ∀ A : ℤ,
          (A + (c : ℤ)) ^ d - A ^ d =
            ∑ j ∈ Finset.range d, A ^ j * (c : ℤ) ^ (d - j) * (d.choose j : ℤ) := by
        intro A
        rw [add_pow, Finset.sum_range_succ]
        simp
      have hswap :
          ∑ T : Finset (Fin m), (-1 : ℤ) ^ (m - T.card) *
            ((((r + subSum h' T : ℕ) : ℤ) + (c : ℤ)) ^ d - ((r + subSum h' T : ℕ) : ℤ) ^ d) =
          ∑ j ∈ Finset.range d,
            ((c : ℤ) ^ (d - j) * (d.choose j : ℤ)) *
              (∑ T : Finset (Fin m), (-1 : ℤ) ^ (m - T.card) * ((r + subSum h' T : ℕ) : ℤ) ^ j) := by
        have h1 :
            ∑ T : Finset (Fin m), (-1 : ℤ) ^ (m - T.card) *
              ((((r + subSum h' T : ℕ) : ℤ) + (c : ℤ)) ^ d - ((r + subSum h' T : ℕ) : ℤ) ^ d) =
            ∑ T : Finset (Fin m), ∑ j ∈ Finset.range d,
              ((c : ℤ) ^ (d - j) * (d.choose j : ℤ)) *
                ((-1 : ℤ) ^ (m - T.card) * ((r + subSum h' T : ℕ) : ℤ) ^ j) := by
          refine Finset.sum_congr rfl fun T _ => ?_
          rw [hexp, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
        rw [h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
      rw [hswap]
      by_cases hdeq : d = m + 1
      · subst hdeq
        simp only [↓reduceIte]
        rw [Finset.sum_range_succ]
        have hlow :
            ∑ j ∈ Finset.range m,
              ((c : ℤ) ^ (m + 1 - j) * ((m + 1).choose j : ℤ)) *
                (∑ T : Finset (Fin m), (-1 : ℤ) ^ (m - T.card) * ((r + subSum h' T : ℕ) : ℤ) ^ j) = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          have hjm : j < m := Finset.mem_range.mp hj
          rw [multilinear_diff_pow m j (Nat.le_of_lt hjm) r h']
          have hjne : j ≠ m := Nat.ne_of_lt hjm
          simp [hjne]
        rw [hlow, zero_add, multilinear_diff_pow m m (le_refl m) r h']
        simp only [↓reduceIte, Nat.add_sub_cancel_left, pow_one, Nat.choose_succ_self_right,
          Nat.factorial_succ, Fin.prod_univ_castSucc]
        push_cast
        change (c : ℤ) * ((m : ℤ) + 1) * ((m.factorial : ℤ) * ∏ i : Fin m, (h' i : ℤ)) =
          ((m : ℤ) + 1) * (m.factorial : ℤ) * ((∏ i : Fin m, (h' i : ℤ)) * (c : ℤ))
        ring
      · simp only [hdeq, ↓reduceIte]
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjd : j < d := Finset.mem_range.mp hj
        have hdm' : d ≤ m := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hdm hdeq)
        have hjm : j < m := Nat.lt_of_lt_of_le hjd hdm'
        rw [multilinear_diff_pow m j (Nat.le_of_lt hjm) r h']
        have hjne : j ≠ m := Nat.ne_of_lt hjm
        simp [hjne]

/-! ### Part 3: Binary uniqueness and AP-block cascade -/

/-- Binary subset sum upper bound: `∑ i ∈ S, 2^i.1 < 2^k`. -/
private lemma binary_subSum_lt (k : ℕ) (S : Finset (Fin k)) :
    ∑ i ∈ S, 2 ^ i.1 < 2 ^ k := by
  have hle : ∑ i ∈ S, 2 ^ i.1 ≤ ∑ i : Fin k, 2 ^ i.1 :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ S)
  have hgeom : ∑ i : Fin k, 2 ^ i.1 + 1 = 2 ^ k := by
    clear hle S
    induction k with
    | zero => simp
    | succ m ihm =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [pow_succ]
      linarith
  linarith

/-- Uniqueness of binary subset sums `∑ i ∈ S, 2^i.1` for `S : Finset (Fin k)`. -/
private lemma binary_subSum_inj :
    ∀ {k : ℕ} {S₁ S₂ : Finset (Fin k)},
      (∑ i ∈ S₁, 2 ^ i.1) = (∑ i ∈ S₂, 2 ^ i.1) → S₁ = S₂
  | 0, S₁, S₂, _ => by
      ext i; exact Fin.elim0 i
  | k + 1, S₁, S₂, heq => by
      let T₁ : Finset (Fin k) := Finset.univ.filter fun i : Fin k => i.castSucc ∈ S₁
      let T₂ : Finset (Fin k) := Finset.univ.filter fun i : Fin k => i.castSucc ∈ S₂
      have hdecomp : ∀ (S : Finset (Fin (k + 1))) (T : Finset (Fin k)),
          T = (Finset.univ.filter fun i : Fin k => i.castSucc ∈ S) →
          ∑ i ∈ S, 2 ^ i.1 = (if Fin.last k ∈ S then 2 ^ k else 0) + ∑ i ∈ T, 2 ^ i.1 := by
        intro S T hT
        have hsum_er : ∑ i ∈ S.erase (Fin.last k), 2 ^ i.1 = ∑ i ∈ T, 2 ^ i.1 := by
          rw [hT]
          refine Finset.sum_bij (fun x hx => ⟨x.1, by
              have hne : x ≠ Fin.last k := (Finset.mem_erase.mp hx).1
              exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ x.2) (fun h => hne (Fin.ext h))⟩)
            (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have hmem := Finset.mem_of_mem_erase hx
              have heqx : (⟨x.1, by
                have hne : x ≠ Fin.last k := (Finset.mem_erase.mp hx).1
                exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ x.2) (fun h => hne (Fin.ext h))⟩ : Fin k).castSucc = x :=
                Fin.ext rfl
              rwa [heqx]⟩)
            (fun _ _ _ _ hxy => Fin.ext (Fin.mk.inj hxy))
            (fun y hy => ⟨y.castSucc, Finset.mem_erase.mpr
              ⟨Fin.castSucc_ne_last y, (Finset.mem_filter.mp hy).2⟩, Fin.ext rfl⟩)
            (fun _ _ => rfl)
        by_cases hm : Fin.last k ∈ S
        · simp only [hm, ↓reduceIte]
          rw [← Finset.add_sum_erase S (fun i : Fin (k + 1) => 2 ^ i.1) hm, hsum_er]
          simp
        · simp only [hm, ↓reduceIte, zero_add]
          rw [← Finset.erase_eq_of_notMem hm, hsum_er]
      have hd1 := hdecomp S₁ T₁ rfl
      have hd2 := hdecomp S₂ T₂ rfl
      have hb1 := binary_subSum_lt k T₁
      have hb2 := binary_subSum_lt k T₂
      have hlast_iff : Fin.last k ∈ S₁ ↔ Fin.last k ∈ S₂ := by
        by_cases h1 : Fin.last k ∈ S₁ <;> by_cases h2 : Fin.last k ∈ S₂
        · exact iff_of_true h1 h2
        · exfalso
          simp only [h1, h2, ↓reduceIte, zero_add] at hd1 hd2
          linarith [Nat.zero_le (∑ i ∈ T₁, 2 ^ i.1)]
        · exfalso
          simp only [h1, h2, ↓reduceIte, zero_add] at hd1 hd2
          linarith [Nat.zero_le (∑ i ∈ T₂, 2 ^ i.1)]
        · exact iff_of_false h1 h2
      have hTeq : T₁ = T₂ := by
        apply binary_subSum_inj
        by_cases h1 : Fin.last k ∈ S₁
        · have h2 : Fin.last k ∈ S₂ := hlast_iff.mp h1
          simp only [h1, h2, ↓reduceIte] at hd1 hd2; linarith
        · have h2 : Fin.last k ∉ S₂ := fun hm => h1 (hlast_iff.mpr hm)
          simp only [h1, h2, ↓reduceIte, zero_add] at hd1 hd2; linarith
      ext x
      refine Fin.lastCases hlast_iff (fun i => ?_) x
      have hi := Finset.ext_iff.mp hTeq i
      simpa only [T₁, T₂, Finset.mem_filter, Finset.mem_univ, true_and] using hi

/-- Canonical finite-difference step `stepL k = k! * ∏_{i : Fin k} 2^i.1`. -/
private def stepL (k : ℕ) : ℕ :=
  k.factorial * ∏ i : Fin k, 2 ^ i.1

private lemma stepL_pos (k : ℕ) : 0 < stepL k := by
  refine Nat.mul_pos (Nat.factorial_pos k) ?_
  induction k with
  | zero => simp
  | succ m ihm =>
    rw [Fin.prod_univ_castSucc]
    exact Nat.mul_pos ihm (Nat.pow_pos (by norm_num))

/-- Arithmetic progression of length `C + 1` with step `D` realizable as `k`-th power sums of
distinct bases strictly above `M_min` and at most `M`. -/
private def HasAP (k D M_min M A C : ℕ) : Prop :=
  ∀ j ≤ C, ∃ B : Finset ℕ, (∀ b ∈ B, M_min < b ∧ b ≤ M) ∧ ∑ b ∈ B, b ^ k = A + j * D

/-- A single scale-`s` interleaved block in `(M, M + s * 2^k]` adds `s` steps of size `stepL k * s^k`. -/
private lemma hasAP_add_scale_block {k M_min M A C s : ℕ} (hs : 0 < s) (hMM : M_min ≤ M)
    (hAP : HasAP k (stepL k) M_min M A C) (hgap : s ^ k ≤ C + 1) :
    ∃ A' : ℕ, HasAP k (stepL k) M_min (M + s * 2 ^ k) A' (C + s * s ^ k) := by
  let h : Fin k → ℕ := fun i => s * 2 ^ i.1
  let baseFn : Fin s → Finset (Fin k) → ℕ := fun r S => M + 1 + r.1 + subSum h S
  have hsubSum_eq : ∀ S : Finset (Fin k), subSum h S = s * ∑ i ∈ S, 2 ^ i.1 := by
    intro S
    simp only [subSum, h, Finset.mul_sum]
  have hbase_inj : ∀ r₁ r₂ S₁ S₂, baseFn r₁ S₁ = baseFn r₂ S₂ → r₁ = r₂ ∧ S₁ = S₂ := by
    intro r₁ r₂ S₁ S₂ heq
    simp only [baseFn, hsubSum_eq] at heq
    have h1 : r₁.1 + s * ∑ i ∈ S₁, 2 ^ i.1 = r₂.1 + s * ∑ i ∈ S₂, 2 ^ i.1 := by linarith
    have hmod := congrArg (· % s) h1
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt r₁.2, Nat.mod_eq_of_lt r₂.2] at hmod
    have hr : r₁ = r₂ := Fin.ext hmod
    subst hr
    have hmul : s * ∑ i ∈ S₁, 2 ^ i.1 = s * ∑ i ∈ S₂, 2 ^ i.1 := by linarith
    exact ⟨rfl, binary_subSum_inj (Nat.eq_of_mul_eq_mul_left hs hmul)⟩
  have hbase_bounds : ∀ r S, M < baseFn r S ∧ baseFn r S ≤ M + s * 2 ^ k := by
    intro r S
    simp only [baseFn, hsubSum_eq]
    have hlt := binary_subSum_lt k S
    have hleS : ∑ i ∈ S, 2 ^ i.1 ≤ 2 ^ k - 1 := Nat.le_sub_one_of_lt hlt
    have hr : r.1 + 1 ≤ s := r.2
    have h1 : s * ∑ i ∈ S, 2 ^ i.1 ≤ s * (2 ^ k - 1) := Nat.mul_le_mul_left s hleS
    have h2 : s + s * (2 ^ k - 1) = s * 2 ^ k := by
      have hp : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
      calc
        s + s * (2 ^ k - 1) = s * (1 + (2 ^ k - 1)) := by ring
        _ = s * 2 ^ k := by rw [add_comm, Nat.sub_add_cancel hp]
    constructor
    · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self M)
        (le_trans (Nat.le_add_right (M + 1) r.1) (Nat.le_add_right _ _))
    · linarith
  let evSet : Finset (Finset (Fin k)) := Finset.univ.filter fun S => Even (k - S.card)
  let odSet : Finset (Finset (Fin k)) := Finset.univ.filter fun S => ¬ Even (k - S.card)
  let E : Fin s → Finset ℕ := fun r => evSet.image (baseFn r)
  let O : Fin s → Finset ℕ := fun r => odSet.image (baseFn r)
  have hdiff_r : ∀ r : Fin s,
      ∑ b ∈ E r, b ^ k = (∑ b ∈ O r, b ^ k) + stepL k * s ^ k := by
    intro r
    have hdiff := multilinear_diff_pow k k (le_refl k) (M + 1 + r.1) h
    simp only [↓reduceIte] at hdiff
    have hprod : ∏ i : Fin k, (h i : ℤ) = (s : ℤ) ^ k * ∏ i : Fin k, ((2 ^ i.1 : ℕ) : ℤ) := by
      simp only [h, Nat.cast_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    have hstep_int :
        (k.factorial : ℤ) * ∏ i : Fin k, (h i : ℤ) = ((stepL k * s ^ k : ℕ) : ℤ) := by
      rw [hprod]
      simp only [stepL, Nat.cast_mul, Nat.cast_pow, Nat.cast_prod]
      ring
    have hdisj_eo : Disjoint evSet odSet := by
      rw [Finset.disjoint_left]
      intro S h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hunion_eo : evSet ∪ odSet = Finset.univ := by
      ext S
      simp only [evSet, odSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_true_intro (em (Even (k - S.card)))
    have hlhs :
        ∑ S : Finset (Fin k), (-1 : ℤ) ^ (k - S.card) * ((M + 1 + r.1 + subSum h S : ℕ) : ℤ) ^ k =
          ((∑ b ∈ E r, b ^ k : ℕ) : ℤ) - ((∑ b ∈ O r, b ^ k : ℕ) : ℤ) := by
      rw [← hunion_eo, Finset.sum_union hdisj_eo]
      have hEv :
          ∑ S ∈ evSet, (-1 : ℤ) ^ (k - S.card) * ((M + 1 + r.1 + subSum h S : ℕ) : ℤ) ^ k =
            ((∑ b ∈ E r, b ^ k : ℕ) : ℤ) := by
        rw [Finset.sum_image (fun S₁ _ S₂ _ heq => (hbase_inj r r S₁ S₂ heq).2), Nat.cast_sum]
        refine Finset.sum_congr rfl fun S hS => ?_
        have hev : Even (k - S.card) := (Finset.mem_filter.mp hS).2
        rw [Even.neg_one_pow hev, one_mul]
        simp [baseFn]
      have hOd :
          ∑ S ∈ odSet, (-1 : ℤ) ^ (k - S.card) * ((M + 1 + r.1 + subSum h S : ℕ) : ℤ) ^ k =
            -((∑ b ∈ O r, b ^ k : ℕ) : ℤ) := by
        rw [Finset.sum_image (fun S₁ _ S₂ _ heq => (hbase_inj r r S₁ S₂ heq).2), Nat.cast_sum,
          ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun S hS => ?_
        have hodd : Odd (k - S.card) := Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hS).2
        rw [Odd.neg_one_pow hodd]
        simp [baseFn]
      rw [hEv, hOd, sub_eq_add_neg]
    rw [hlhs, hstep_int] at hdiff
    have heq_int : ((∑ b ∈ E r, b ^ k : ℕ) : ℤ) =
        (((∑ b ∈ O r, b ^ k) + stepL k * s ^ k : ℕ) : ℤ) := by
      rw [Nat.cast_add]
      linarith
    exact Int.ofNat.inj heq_int
  let baseSum : ℕ := ∑ r : Fin s, ∑ b ∈ O r, b ^ k
  refine ⟨A + baseSum, fun q hq => ?_⟩
  let j : ℕ := min s (q / s ^ k)
  have hj_le : j ≤ s := min_le_left s _
  have hjsk_pos : 0 < s ^ k := Nat.pow_pos hs
  have hj_mul_le : j * s ^ k ≤ q := by
    calc
      j * s ^ k ≤ (q / s ^ k) * s ^ k := Nat.mul_le_mul_right _ (min_le_right _ _)
      _ ≤ q := Nat.div_mul_le_self q (s ^ k)
  let rem : ℕ := q - j * s ^ k
  have hrem_le : rem ≤ C := by
    by_cases hcase : q / s ^ k ≤ s
    · have hj_eq : j = q / s ^ k := min_eq_right hcase
      have hrem_eq : rem = q % s ^ k := by
        dsimp only [rem]
        rw [hj_eq]
        have hdm := Nat.div_add_mod q (s ^ k)
        have hle := Nat.div_mul_le_self q (s ^ k)
        linarith [mul_comm (s ^ k) (q / s ^ k), Nat.sub_add_cancel hle]
      have hlt : q % s ^ k < s ^ k := Nat.mod_lt q hjsk_pos
      linarith
    · push Not at hcase
      have hj_eq : j = s := min_eq_left (Nat.le_of_lt hcase)
      dsimp only [rem]
      rw [hj_eq]
      exact Nat.sub_le_of_le_add (by linarith)
  obtain ⟨B₀, hB₀, hsum₀⟩ := hAP rem hrem_le
  let blk : Fin s → Finset ℕ := fun r => if r.1 < j then E r else O r
  have hblk_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin s)) blk := by
    intro r₁ _ r₂ _ hne
    change Disjoint (blk r₁) (blk r₂)
    rw [Finset.disjoint_left]
    intro b hb₁ hb₂
    have hex : ∀ r, b ∈ blk r → ∃ S, baseFn r S = b := by
      intro r hb
      dsimp only [blk] at hb
      split_ifs at hb
      · obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hb; exact ⟨S, rfl⟩
      · obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hb; exact ⟨S, rfl⟩
    obtain ⟨S₁, h1⟩ := hex r₁ hb₁
    obtain ⟨S₂, h2⟩ := hex r₂ hb₂
    exact hne (hbase_inj r₁ r₂ S₁ S₂ (h1.trans h2.symm)).1
  let Bnew : Finset ℕ := (Finset.univ : Finset (Fin s)).biUnion blk
  have hBnew_gt : ∀ b ∈ Bnew, M < b ∧ b ≤ M + s * 2 ^ k := by
    intro b hb
    obtain ⟨r, _, hbr⟩ := Finset.mem_biUnion.mp hb
    dsimp only [blk] at hbr
    split_ifs at hbr
    · obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hbr; exact hbase_bounds r S
    · obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hbr; exact hbase_bounds r S
  have hdisj_0 : Disjoint B₀ Bnew := by
    rw [Finset.disjoint_left]
    intro b hb0 hb1
    linarith [(hB₀ b hb0).2, (hBnew_gt b hb1).1]
  have hsum_new : ∑ b ∈ Bnew, b ^ k = baseSum + j * (stepL k * s ^ k) := by
    rw [Finset.sum_biUnion hblk_disj]
    have hsplit_r :
        ∑ r : Fin s, ∑ b ∈ blk r, b ^ k =
          ∑ r : Fin s, ((∑ b ∈ O r, b ^ k) + if r.1 < j then stepL k * s ^ k else 0) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp only [blk]
      by_cases hlt : r.1 < j
      · simp only [hlt, ↓reduceIte, hdiff_r r]
      · simp only [hlt, ↓reduceIte, add_zero]
    rw [hsplit_r, Finset.sum_add_distrib]
    congr 1
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    congr 1
    have hcard_lt : ((Finset.univ : Finset (Fin s)).filter fun r : Fin s => r.1 < j).card = j := by
      have hbij : ((Finset.univ : Finset (Fin s)).filter fun r : Fin s => r.1 < j).card =
          (Finset.range j).card := by
        refine Finset.card_bij (fun r _ => r.1)
          (fun r hr => Finset.mem_range.mpr (Finset.mem_filter.mp hr).2)
          (fun _ _ _ _ heq => Fin.ext heq)
          (fun t ht => ⟨⟨t, Nat.lt_of_lt_of_le (Finset.mem_range.mp ht) hj_le⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ht⟩, rfl⟩)
      rw [hbij, Finset.card_range]
    exact hcard_lt
  refine ⟨B₀ ∪ Bnew, ?_, ?_⟩
  · intro b hb
    rcases Finset.mem_union.mp hb with h0 | h1
    · exact ⟨(hB₀ b h0).1, le_trans (hB₀ b h0).2 (Nat.le_add_right _ _)⟩
    · exact ⟨Nat.lt_of_le_of_lt hMM (hBnew_gt b h1).1, (hBnew_gt b h1).2⟩
  · rw [Finset.sum_union hdisj_0, hsum₀, hsum_new]
    have hq_eq : rem + j * s ^ k = q := Nat.sub_add_cancel hj_mul_le
    calc
      A + rem * stepL k + (baseSum + j * (stepL k * s ^ k))
          = A + baseSum + (rem + j * s ^ k) * stepL k := by ring
      _ = A + baseSum + q * stepL k := by rw [hq_eq]

/-- Adding `m` copies of scale-`s` blocks when `s^k ≤ C + 1` increases the AP length by
`m * s * s^k` and the max base by `m * s * 2^k`. -/
private lemma hasAP_add_scale_copies {k M_min M A C s : ℕ} (hs : 0 < s) (hMM : M_min ≤ M)
    (hAP : HasAP k (stepL k) M_min M A C) (hgap : s ^ k ≤ C + 1) :
    ∀ m : ℕ, ∃ A' : ℕ, HasAP k (stepL k) M_min (M + m * (s * 2 ^ k)) A' (C + m * (s * s ^ k))
  | 0 => ⟨A, by simpa using hAP⟩
  | m + 1 => by
      obtain ⟨A₁, hAP₁⟩ := hasAP_add_scale_copies hs hMM hAP hgap m
      have hgap₁ : s ^ k ≤ C + m * (s * s ^ k) + 1 :=
        le_trans hgap (Nat.add_le_add_right (Nat.le_add_right _ _) 1)
      have hMM₁ : M_min ≤ M + m * (s * 2 ^ k) := le_trans hMM (Nat.le_add_right _ _)
      obtain ⟨A₂, hAP₂⟩ := hasAP_add_scale_block hs hMM₁ hAP₁ hgap₁
      refine ⟨A₂, ?_⟩
      have hM : M + m * (s * 2 ^ k) + s * 2 ^ k = M + (m + 1) * (s * 2 ^ k) := by ring
      have hC : C + m * (s * s ^ k) + s * s ^ k = C + (m + 1) * (s * s ^ k) := by ring
      rwa [hM, hC] at hAP₂

/-- Dyadic cascade: starting strictly above base ceiling `M₀`, after `T` dyadic scales
`s = 2^0, ..., 2^T` (each repeated `2^k` times), we get `HasAP k (stepL k) M₀ M_T A_T C_T` with
`M₀ ≤ M_T`, `M_T ≤ M₀ + 2^(2*k + 1) * 2^T`, and `2^k * 2^((k + 1) * T) ≤ C_T`. -/
private lemma hasAP_dyadic_cascade (k M₀ : ℕ) :
    ∀ T : ℕ, ∃ M A C : ℕ,
      HasAP k (stepL k) M₀ M A C ∧
      M₀ ≤ M ∧
      M ≤ M₀ + 2 ^ (2 * k + 1) * 2 ^ T ∧
      2 ^ k * 2 ^ ((k + 1) * T) ≤ C := by
  intro T
  induction T with
  | zero =>
    have h0 : HasAP k (stepL k) M₀ M₀ 0 0 := fun j hj =>
      ⟨∅, fun _ h => absurd h (Finset.notMem_empty _), by simp [Nat.eq_zero_of_le_zero hj]⟩
    obtain ⟨A, hAP⟩ := hasAP_add_scale_copies (s := 1) one_pos (le_refl M₀) h0 (by simp) (2 ^ k)
    refine ⟨M₀ + 2 ^ k * (1 * 2 ^ k), A, 0 + 2 ^ k * (1 * 1 ^ k), hAP, Nat.le_add_right _ _, ?_, ?_⟩
    · have h1 : 2 ^ k * (1 * 2 ^ k) = 2 ^ (2 * k) := by
        rw [one_mul, ← pow_add, two_mul]
      have h2 : 2 ^ (2 * k) ≤ 2 ^ (2 * k + 1) * 2 ^ 0 := by
        rw [pow_zero, mul_one, pow_succ]
        linarith [Nat.one_le_pow (2 * k) 2 (by norm_num)]
      linarith
    · simp
  | succ T ih =>
    obtain ⟨M, A, C, hAP, hMge, hMle, hCge⟩ := ih
    let s : ℕ := 2 ^ (T + 1)
    have hs_pos : 0 < s := Nat.pow_pos (by norm_num)
    have hgap : s ^ k ≤ C + 1 := by
      have h1 : s ^ k = 2 ^ k * 2 ^ (k * T) := by
        dsimp only [s]
        rw [← pow_mul, mul_comm (T + 1) k, mul_add, mul_one, pow_add, mul_comm]
      have h2 : 2 ^ (k * T) ≤ 2 ^ ((k + 1) * T) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right T (Nat.le_succ k))
      have h3 : 2 ^ k * 2 ^ (k * T) ≤ 2 ^ k * 2 ^ ((k + 1) * T) :=
        Nat.mul_le_mul_left _ h2
      linarith
    obtain ⟨A', hAP'⟩ := hasAP_add_scale_copies hs_pos hMge hAP hgap (2 ^ k)
    refine ⟨M + 2 ^ k * (s * 2 ^ k), A', C + 2 ^ k * (s * s ^ k), hAP',
      le_trans hMge (Nat.le_add_right _ _), ?_, ?_⟩
    · have hstep : 2 ^ k * (s * 2 ^ k) = 2 ^ (2 * k) * 2 ^ (T + 1) := by
        dsimp only [s]
        calc
          2 ^ k * (2 ^ (T + 1) * 2 ^ k) = (2 ^ k * 2 ^ k) * 2 ^ (T + 1) := by ring
          _ = 2 ^ (2 * k) * 2 ^ (T + 1) := by rw [← pow_add, two_mul]
      have hpow : 2 ^ (2 * k + 1) * 2 ^ T + 2 ^ (2 * k) * 2 ^ (T + 1) =
          2 ^ (2 * k + 1) * 2 ^ (T + 1) := by
        rw [pow_succ 2 (2 * k), pow_succ 2 T]
        ring
      linarith
    · have hterm : 2 ^ k * (s * s ^ k) = 2 ^ k * 2 ^ ((k + 1) * (T + 1)) := by
        dsimp only [s]
        rw [← pow_succ', ← pow_mul, mul_comm (T + 1) (k + 1)]
      linarith

/-! ### Part 4: Residue seed and final completeness theorem -/

/-- **Sprague (1948) / Birch (1959) / Kim (2017): positive `k`-th powers are additively complete.**
Exact upstream target `kthPowers_isAddComplete` from `ErdosProblems/345.lean`. -/
theorem kthPowers_isAddComplete : ∀ k : ℕ, 0 < k → IsAddComplete (kthPowers k) := by
  intro k hk
  let L : ℕ := stepL k
  have hL_pos : 0 < L := stepL_pos k
  -- Residue seed: `L` distinct bases `u j = 1 + (j + 1) * L` (`j ∈ range L`), each `≡ 1 (mod L)`.
  let u : ℕ → ℕ := fun j => 1 + (j + 1) * L
  have hu_inj : Function.Injective u := fun j₁ j₂ heq => by
    have h1 : (j₁ + 1) * L = (j₂ + 1) * L := by dsimp only [u] at heq; linarith
    have h2 : j₁ + 1 = j₂ + 1 := Nat.eq_of_mul_eq_mul_right hL_pos h1
    linarith
  have hu_mod : ∀ (j e : ℕ), (u j) ^ e % L = 1 % L := by
    intro j e
    induction e with
    | zero => simp
    | succ e ihe =>
      rw [pow_succ, Nat.mul_mod, ihe]
      have hu1 : u j % L = 1 % L := by
        dsimp only [u]
        rw [Nat.add_mul_mod_self_right]
      rw [hu1, ← Nat.mul_mod, one_mul]
  let M₀ : ℕ := max (2 ^ k) (1 + L * L)
  have hu_le : ∀ j ∈ Finset.range L, 0 < u j ∧ u j ≤ M₀ := by
    intro j hj
    have hjlt : j < L := Finset.mem_range.mp hj
    refine ⟨Nat.add_pos_left one_pos _, le_trans ?_ (le_max_right _ _)⟩
    dsimp only [u]
    have h1 : (j + 1) * L ≤ L * L := Nat.mul_le_mul_right L hjlt
    linarith
  let R : ℕ → ℕ := fun r => ∑ j ∈ Finset.range r, (u j) ^ k
  let S_res : ℕ := R L
  have hR_le : ∀ r < L, R r ≤ S_res := fun r hr =>
    Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_of_lt hr))
  have hR_mod : ∀ r : ℕ, R r % L = r % L := by
    intro r
    induction r with
    | zero => simp [R]
    | succ r ihr =>
      dsimp only [R]
      rw [Finset.sum_range_succ, Nat.add_mod, ihr, hu_mod r k, ← Nat.add_mod]
  -- Choose dyadic depth `T` large enough that `(M + 1)^k + S_res ≤ L * C`.
  let Kconst : ℕ := M₀ + 2 ^ (2 * k + 1) + 1
  let T : ℕ := Kconst ^ k + S_res + 1
  obtain ⟨M, A, C, hAP, hMge, hMle, hCge⟩ := hasAP_dyadic_cascade k M₀ T
  have hM_bound : (M + 1) ^ k + S_res ≤ L * C := by
    have h2T_ge : 1 ≤ 2 ^ T := Nat.one_le_pow T 2 (by norm_num)
    have hM1 : M + 1 ≤ Kconst * 2 ^ T := by
      have h1 : M₀ + 1 ≤ (M₀ + 1) * 2 ^ T := Nat.le_mul_of_pos_right _ h2T_ge
      calc
        M + 1 ≤ M₀ + 1 + 2 ^ (2 * k + 1) * 2 ^ T := by linarith
        _ ≤ (M₀ + 1) * 2 ^ T + 2 ^ (2 * k + 1) * 2 ^ T := Nat.add_le_add_right h1 _
        _ = Kconst * 2 ^ T := by dsimp only [Kconst]; ring
    have hpowM : (M + 1) ^ k ≤ Kconst ^ k * 2 ^ (k * T) := by
      calc
        (M + 1) ^ k ≤ (Kconst * 2 ^ T) ^ k := Nat.pow_le_pow_left hM1 k
        _ = Kconst ^ k * (2 ^ T) ^ k := mul_pow _ _ _
        _ = Kconst ^ k * 2 ^ (k * T) := by rw [← pow_mul, mul_comm T k]
    have h2kT_pos : 1 ≤ 2 ^ (k * T) := Nat.one_le_pow _ 2 (by norm_num)
    have hS_le : S_res ≤ S_res * 2 ^ (k * T) := Nat.le_mul_of_pos_right _ h2kT_pos
    have hT_lt : Kconst ^ k + S_res ≤ 2 ^ T := by
      have hlt : T < 2 ^ T := Nat.lt_two_pow_self
      dsimp only [T] at hlt
      linarith
    have h2_prod : (Kconst ^ k + S_res) * 2 ^ (k * T) ≤ 2 ^ ((k + 1) * T) := by
      calc
        (Kconst ^ k + S_res) * 2 ^ (k * T) ≤ 2 ^ T * 2 ^ (k * T) :=
          Nat.mul_le_mul_right _ hT_lt
        _ = 2 ^ (T + k * T) := (pow_add 2 T (k * T)).symm
        _ = 2 ^ ((k + 1) * T) := by ring_nf
    have hLC : 2 ^ ((k + 1) * T) ≤ L * C := by
      have h2k : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
      have hC1 : 2 ^ ((k + 1) * T) ≤ C := by
        calc
          2 ^ ((k + 1) * T) = 1 * 2 ^ ((k + 1) * T) := (one_mul _).symm
          _ ≤ 2 ^ k * 2 ^ ((k + 1) * T) := Nat.mul_le_mul_right _ h2k
          _ ≤ C := hCge
      exact le_trans hC1 (Nat.le_mul_of_pos_left C hL_pos)
    linarith [add_mul (Kconst ^ k) S_res (2 ^ (k * T))]
  -- Combine the residue seed `[1, M₀]` with the AP `(M₀, M]` to cover `[A + S_res, A + L * C]`.
  let W : ℕ := L * C - S_res
  have hW_ge : (M + 1) ^ k ≤ W := Nat.le_sub_of_add_le hM_bound
  have hI : HasInterval k M (A + S_res) W := by
    intro n hn_lo hn_hi
    have hW_add : S_res + W = L * C := by
      have hSL : S_res ≤ L * C := le_trans (Nat.le_add_left _ _) hM_bound
      exact Nat.add_sub_of_le hSL
    have hn_le_LC : n ≤ A + L * C := by linarith
    have hn_ge_A : A ≤ n := by linarith
    let r : ℕ := (n - A) % L
    have hr_lt : r < L := Nat.mod_lt _ hL_pos
    have hR_le_S : R r ≤ S_res := hR_le r hr_lt
    have hn_ge_AR : A + R r ≤ n := by linarith
    have hmod_eq : (A + R r) % L = n % L := by
      calc
        (A + R r) % L = (A % L + R r % L) % L := Nat.add_mod A (R r) L
        _ = (A % L + r % L) % L := by rw [hR_mod r]
        _ = (A % L + (n - A) % L) % L := by simp only [r, Nat.mod_mod]
        _ = (A + (n - A)) % L := (Nat.add_mod A (n - A) L).symm
        _ = n % L := by rw [Nat.add_sub_of_le hn_ge_A]
    have hdvd : L ∣ n - (A + R r) := by
      rw [Nat.dvd_iff_mod_eq_zero]
      have h1 : (A + R r + (n - (A + R r))) % L = (A + R r) % L := by
        rw [Nat.add_sub_of_le hn_ge_AR, hmod_eq]
      have h2 := Nat.add_mod (A + R r) (n - (A + R r)) L
      rw [h1] at h2
      have h3 : (n - (A + R r)) % L < L := Nat.mod_lt _ hL_pos
      have h4 : (A + R r) % L < L := Nat.mod_lt _ hL_pos
      by_cases hsum_lt : (A + R r) % L + (n - (A + R r)) % L < L
      · rw [Nat.mod_eq_of_lt hsum_lt] at h2
        linarith
      · push Not at hsum_lt
        have hlt2 : (A + R r) % L + (n - (A + R r)) % L < 2 * L := by linarith
        have hsub_lt : (A + R r) % L + (n - (A + R r)) % L - L < L := by
          linarith [Nat.sub_add_cancel hsum_lt]
        have hmod_sub : ((A + R r) % L + (n - (A + R r)) % L) % L =
            (A + R r) % L + (n - (A + R r)) % L - L := by
          rw [Nat.mod_eq_sub_mod hsum_lt, Nat.mod_eq_of_lt hsub_lt]
        rw [hmod_sub] at h2
        linarith [Nat.sub_add_cancel hsum_lt]
    obtain ⟨j, hj_eq⟩ := hdvd
    have hj_le : j ≤ C := by
      have h1 : L * j ≤ L * C := by
        have hsub_le : n - (A + R r) ≤ L * C := by linarith [Nat.sub_add_cancel hn_ge_AR]
        linarith
      exact Nat.le_of_mul_le_mul_left h1 hL_pos
    obtain ⟨B_ap, hB_ap, hsum_ap⟩ := hAP j hj_le
    let B_res : Finset ℕ := (Finset.range r).image u
    have hdisj : Disjoint B_res B_ap := by
      rw [Finset.disjoint_left]
      intro b hb_res hb_ap
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hb_res
      have hiL : i ∈ Finset.range L :=
        Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp hi) hr_lt)
      linarith [(hu_le i hiL).2, (hB_ap (u i) hb_ap).1]
    have hsum_res : ∑ b ∈ B_res, b ^ k = R r := by
      rw [Finset.sum_image (fun i₁ _ i₂ _ h => hu_inj h)]
    refine ⟨B_res ∪ B_ap, ?_, ?_⟩
    · intro b hb
      rcases Finset.mem_union.mp hb with h1 | h2
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h1
        have hiL : i ∈ Finset.range L :=
          Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp hi) hr_lt)
        exact ⟨(hu_le i hiL).1, le_trans (hu_le i hiL).2 hMge⟩
      · exact ⟨Nat.lt_of_le_of_lt (Nat.zero_le M₀) (hB_ap b h2).1, (hB_ap b h2).2⟩
    · rw [Finset.sum_union hdisj, hsum_res, hsum_ap]
      have hmul_comm : j * L = L * j := mul_comm j L
      linarith [Nat.sub_add_cancel hn_ge_AR]
  exact isAddComplete_of_hasInterval hk (le_trans (le_max_left _ _) hMge) hI hW_ge

end PegBoard143_Erdos345KthPowersComplete

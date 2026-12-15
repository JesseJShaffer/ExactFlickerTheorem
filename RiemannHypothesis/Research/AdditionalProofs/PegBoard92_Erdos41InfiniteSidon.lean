import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Set.Card

set_option autoImplicit false

/-!
# Peg Board Point #95 — Erdős Problem 41 (Pairwise Sidon `liminf A(N) / √N = 0`)

Unconditional Lean 4.36 proof of `Erdos41.erdos_41.variants.pairwise` from
`FormalConjectures/ErdosProblems/41.lean`:

  `theorem erdos_41.variants.pairwise (A : Set ℕ) (hA₂ : NtupleCondition A 2) (hA : A.Infinite) :`
  `  Filter.atTop.liminf (fun N => (A ∩ Set.Icc 1 N).ncard / (N : ℝ).sqrt) = 0`

Proof (Erdős 1941 block-packing + Abel summation):
1. `NtupleCondition A 2` implies positive differences `b - a` (`a, b ∈ A`, `a < b`) uniquely
   determine `(a, b)`.
2. Counting ordered pairs in `A ∩ [1, N]` yields `A(N) * (A(N) - 1) ≤ 2 * N`, hence
   `A(N) ≤ 2 * √N + 1` for all `N : ℕ`.
3. For any `K ≥ 1` and `m ≥ 1`, partitioning each dyadic shell `J_s = Ioc (2^s * m) (2^(s+1) * m)`
   (`0 ≤ s < K`) into `2^s` disjoint blocks of length `m` yields at most `m` within-block pairs
   across all shells combined (all giving distinct differences in `[1, m]`). Applying
   Cauchy–Schwarz per shell gives `∑_{s=0}^{K-1} n_s^2 / 2^s ≤ 2 * m + A(2^K * m)`.
4. Assume for contradiction that `liminf A(N) / √N > 0`, so `A(N) ≥ c * √N` for all `N ≥ N₀`
   with `c > 0`. Taking `K = M^2` large (`M ≥ 18 / c + 4`) and `m ≥ max N₀ (4 * 2^K + 1)` gives
   `∑ n_s^2 / 2^s ≤ 4 * m`, so Cauchy–Schwarz yields `S = ∑ n_s / (√2)^s ≤ 2 * √K * √m`.
   On the other hand, Abel summation on `n_s = A(2^(s+1) m) - A(2^s m)` yields
   `S ≥ ((K - 1) * (√2 - 1) * c - 3) * √m`, contradicting `S ≤ 2 * √K * √m`.
-/

open Filter Set

namespace Erdos41

variable {α : Type} [AddCommMonoid α]

/--
`NtupleCondition A n` says that the sum of `n` elements of `A` determines the summands,
counted with multiplicity and up to permutation.
-/
def NtupleCondition (A : Set α) (n : ℕ) : Prop :=
  ∀ I J : Multiset α,
    (∀ i ∈ I, i ∈ A) →
    (∀ j ∈ J, j ∈ A) →
    I.card = n →
    J.card = n →
    I.sum = J.sum →
    I = J

section SidonProof

private lemma diff_inj_of_ntuple2 {A : Set ℕ} (hA₂ : NtupleCondition A 2)
    {a₁ b₁ a₂ b₂ : ℕ} (ha₁ : a₁ ∈ A) (hb₁ : b₁ ∈ A) (ha₂ : a₂ ∈ A) (hb₂ : b₂ ∈ A)
    (h1 : a₁ < b₁) (h2 : a₂ < b₂) (hdiff : b₁ - a₁ = b₂ - a₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hsum : b₁ + a₂ = b₂ + a₁ := by
    have e1 : b₁ - a₁ + a₁ = b₁ := Nat.sub_add_cancel (Nat.le_of_lt h1)
    have e2 : b₂ - a₂ + a₂ = b₂ := Nat.sub_add_cancel (Nat.le_of_lt h2)
    linarith
  let I : Multiset ℕ := b₁ ::ₘ {a₂}
  let J : Multiset ℕ := b₂ ::ₘ {a₁}
  have hIJ : I = J := by
    apply hA₂ I J
    · intro x hx
      simp only [I, Multiset.mem_cons, Multiset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    · intro x hx
      simp only [J, Multiset.mem_cons, Multiset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    · simp [I]
    · simp [J]
    · simpa [I, J] using hsum
  have hb₁_mem : b₁ ∈ J := hIJ ▸ Multiset.mem_cons_self b₁ {a₂}
  simp only [J, Multiset.mem_cons, Multiset.mem_singleton] at hb₁_mem
  rcases hb₁_mem with hbEq | hba
  · exact ⟨by linarith, hbEq⟩
  · exact False.elim (ne_of_gt h1 hba)

private lemma two_mul_ltPairs_card (S : Finset ℕ) :
    2 * (S.offDiag.filter (fun p => p.1 < p.2)).card = S.card * (S.card - 1) := by
  classical
  let P₁ := S.offDiag.filter (fun p => p.1 < p.2)
  let P₂ := S.offDiag.filter (fun p => p.2 < p.1)
  have hdisj : Disjoint P₁ P₂ := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact lt_asymm (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hp2).2
  have hunion : P₁ ∪ P₂ = S.offDiag := by
    ext p
    simp only [P₁, P₂, Finset.mem_union, Finset.mem_filter, Finset.mem_offDiag]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      rcases lt_or_gt_of_ne h.2.2 with hlt | hgt
      · exact Or.inl ⟨h, hlt⟩
      · exact Or.inr ⟨h, hgt⟩
  have hswap : P₁.card = P₂.card := by
    refine Finset.card_bij (fun p _ => p.swap) ?_ ?_ ?_
    · intro p hp
      simp only [P₁, P₂, Finset.mem_filter, Finset.mem_offDiag, Prod.fst_swap, Prod.snd_swap] at hp ⊢
      exact ⟨⟨hp.1.2.1, hp.1.1, hp.1.2.2.symm⟩, hp.2⟩
    · intro p _ q _ hpq
      exact Prod.swap_injective hpq
    · intro p hp
      refine ⟨p.swap, ?_, Prod.swap_swap p⟩
      simp only [P₁, P₂, Finset.mem_filter, Finset.mem_offDiag, Prod.fst_swap, Prod.snd_swap] at hp ⊢
      exact ⟨⟨hp.1.2.1, hp.1.1, hp.1.2.2.symm⟩, hp.2⟩
  have hoff : S.offDiag.card = S.card * (S.card - 1) := by
    rw [Finset.offDiag_card]
    cases h : S.card with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel]
      exact Nat.sub_eq_of_eq_add (by ring)
  calc
    2 * P₁.card = P₁.card + P₂.card := by rw [two_mul, hswap]
    _ = (P₁ ∪ P₂).card := (Finset.card_union_of_disjoint hdisj).symm
    _ = S.offDiag.card := by rw [hunion]
    _ = S.card * (S.card - 1) := hoff

private noncomputable def cnt (A : Set ℕ) (N : ℕ) : ℕ :=
  (A ∩ Icc 1 N).ncard

private lemma cnt_eq_filter_card (A : Set ℕ) [DecidablePred (· ∈ A)] (N : ℕ) :
    cnt A N = ((Finset.Icc 1 N).filter (· ∈ A)).card := by
  unfold cnt
  have hset : (A ∩ Icc 1 N) = ↑((Finset.Icc 1 N).filter (· ∈ A)) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Icc, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
    exact and_comm
  rw [hset, Set.ncard_coe_finset]

private lemma cnt_mul_pred_le {A : Set ℕ} (hA₂ : NtupleCondition A 2) (N : ℕ) :
    cnt A N * (cnt A N - 1) ≤ 2 * N := by
  classical
  rw [cnt_eq_filter_card]
  set S := (Finset.Icc 1 N).filter (· ∈ A)
  rw [← two_mul_ltPairs_card S]
  refine Nat.mul_le_mul_left 2 ?_
  let P := S.offDiag.filter (fun p => p.1 < p.2)
  have hmaps : Set.MapsTo (fun p : ℕ × ℕ => p.2 - p.1) (P : Set (ℕ × ℕ)) (Finset.Icc 1 N : Set ℕ) := by
    intro p hp
    simp only [P, S, Finset.mem_coe, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_Icc] at hp ⊢
    exact ⟨Nat.sub_pos_of_lt hp.2, Nat.le_trans (Nat.sub_le p.2 p.1) hp.1.2.1.1.2⟩
  have hinj : Set.InjOn (fun p : ℕ × ℕ => p.2 - p.1) (P : Set (ℕ × ℕ)) := by
    intro p hp q hq hEq
    simp only [P, S, Finset.mem_coe, Finset.mem_filter, Finset.mem_offDiag] at hp hq
    obtain ⟨h1, h2⟩ := diff_inj_of_ntuple2 hA₂ hp.1.1.2 hp.1.2.1.2 hq.1.1.2 hq.1.2.1.2 hp.2 hq.2 hEq
    exact Prod.ext h1 h2
  have hle := Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => p.2 - p.1) hmaps hinj
  simpa only [Nat.card_Icc, Nat.add_sub_cancel] using hle

private lemma cnt_le_two_sqrt_add_one {A : Set ℕ} (hA₂ : NtupleCondition A 2) (N : ℕ) :
    (cnt A N : ℝ) ≤ 2 * Real.sqrt (N : ℝ) + 1 := by
  have hsq : (cnt A N : ℝ) * ((cnt A N : ℝ) - 1) ≤ 2 * (N : ℝ) := by
    cases h : cnt A N with
    | zero =>
      simp only [Nat.cast_zero, zero_mul]
      positivity
    | succ r =>
      have hnat := cnt_mul_pred_le hA₂ N
      rw [h, Nat.add_sub_cancel] at hnat
      have hR : ((r + 1 : ℕ) : ℝ) * (r : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hnat
      push_cast at hR ⊢
      linarith
  have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hsqrt_sq : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt hN
  by_contra hgt
  have hgt' : 2 * Real.sqrt (N : ℝ) + 1 < (cnt A N : ℝ) := lt_of_not_ge hgt
  nlinarith [Real.sqrt_nonneg (N : ℝ)]

private lemma sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  have hnonneg : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexpand :
      ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
        2 * (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 - 2 * (∑ i ∈ s, f i) ^ 2 := by
    have hsub : ∀ i j, (f i - f j) ^ 2 = f i ^ 2 - 2 * (f i * f j) + f j ^ 2 := fun i j => by ring
    simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  linarith

private lemma block_packing_bound {A : Set ℕ} [DecidablePred (· ∈ A)]
    (hA₂ : NtupleCondition A 2) {m K : ℕ} (hm : 1 ≤ m) :
    ∑ s ∈ Finset.range K,
        ((((Finset.Ioc (2 ^ s * m) (2 ^ (s + 1) * m)).filter (· ∈ A)).card : ℝ) ^ 2) /
          ((2 ^ s : ℕ) : ℝ)
      ≤ 2 * (m : ℝ) + (cnt A (2 ^ K * m) : ℝ) := by
  let block : ℕ → ℕ → Finset ℕ :=
    fun s j => (Finset.Ioc (2 ^ s * m + j * m) (2 ^ s * m + (j + 1) * m)).filter (· ∈ A)
  let shell : ℕ → Finset ℕ :=
    fun s => (Finset.Ioc (2 ^ s * m) (2 ^ (s + 1) * m)).filter (· ∈ A)
  have hblock_disj_j : ∀ s, Set.PairwiseDisjoint (Finset.range (2 ^ s) : Set ℕ) (block s) := by
    intro s j₁ _ j₂ _ hne
    change Disjoint (block s j₁) (block s j₂)
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [block, Finset.mem_filter, Finset.mem_Ioc] at hx₁ hx₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : j₁ + 1 ≤ j₂ := Nat.succ_le_of_lt hlt
      have : (j₁ + 1) * m ≤ j₂ * m := Nat.mul_le_mul_right m hle
      linarith
    · have hle : j₂ + 1 ≤ j₁ := Nat.succ_le_of_lt hgt
      have : (j₂ + 1) * m ≤ j₁ * m := Nat.mul_le_mul_right m hle
      linarith
  have hshell_eq : ∀ s, shell s = (Finset.range (2 ^ s)).biUnion (block s) := by
    intro s
    ext x
    simp only [shell, block, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_biUnion,
      Finset.mem_range]
    constructor
    · rintro ⟨⟨hlo, hhi⟩, hxA⟩
      let j := (x - 1 - 2 ^ s * m) / m
      have hsub_lt : x - 1 - 2 ^ s * m < 2 ^ s * m := by
        have h2s : 2 ^ (s + 1) * m = 2 ^ s * m + 2 ^ s * m := by ring
        have h1 : 1 ≤ x := Nat.le_trans hm (Nat.le_trans (Nat.le_mul_of_pos_left m (Nat.two_pow_pos s)) (Nat.le_of_lt hlo))
        have hsub1 : x - 1 < 2 ^ (s + 1) * m := by
          have := Nat.sub_lt h1 Nat.zero_lt_one
          exact Nat.lt_of_lt_of_le this hhi
        exact Nat.sub_lt_left_of_lt_add (Nat.le_sub_one_of_lt hlo) (by linarith)
      have hj_lt : j < 2 ^ s := (Nat.div_lt_iff_lt_mul hm).mpr hsub_lt
      refine ⟨j, hj_lt, ⟨?_, ?_⟩, hxA⟩
      · have hmul_le : j * m ≤ x - 1 - 2 ^ s * m := Nat.div_mul_le_self _ m
        have h2 : 2 ^ s * m + j * m ≤ x - 1 := by
          have h1 : 2 ^ s * m ≤ x - 1 := Nat.le_sub_one_of_lt hlo
          have := Nat.add_le_add_left hmul_le (2 ^ s * m)
          rwa [Nat.add_sub_of_le h1] at this
        have hx1 : 1 ≤ x := Nat.lt_of_le_of_lt (Nat.zero_le _) hlo
        have hadd : x - 1 + 1 = x := Nat.sub_add_cancel hx1
        linarith
      · have hlt_mul : x - 1 - 2 ^ s * m < (j + 1) * m := by
          have := Nat.lt_div_mul_add (a := x - 1 - 2 ^ s * m) hm
          simpa [j, Nat.succ_mul] using this
        have h1 : 2 ^ s * m ≤ x - 1 := Nat.le_sub_one_of_lt hlo
        have hx1 : 1 ≤ x := Nat.lt_of_le_of_lt (Nat.zero_le _) hlo
        have hadd : x - 1 + 1 = x := Nat.sub_add_cancel hx1
        have hsub_add : 2 ^ s * m + (x - 1 - 2 ^ s * m) = x - 1 := Nat.add_sub_of_le h1
        linarith
    · rintro ⟨j, hj, ⟨hlo, hhi⟩, hxA⟩
      have h2s : 2 ^ (s + 1) * m = 2 ^ s * m + 2 ^ s * m := by ring
      have hj1 : j + 1 ≤ 2 ^ s := Nat.succ_le_of_lt hj
      have hmul : (j + 1) * m ≤ 2 ^ s * m := Nat.mul_le_mul_right m hj1
      exact ⟨⟨Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hlo, by linarith⟩, hxA⟩
  have hshell_card : ∀ s, (shell s).card = ∑ j ∈ Finset.range (2 ^ s), (block s j).card := by
    intro s
    rw [hshell_eq s, Finset.card_biUnion (hblock_disj_j s)]
  have hcs : ∀ s, ((shell s).card : ℝ) ^ 2 / ((2 ^ s : ℕ) : ℝ) ≤
      ∑ j ∈ Finset.range (2 ^ s), ((block s j).card : ℝ) ^ 2 := by
    intro s
    have hpos : (0 : ℝ) < ((2 ^ s : ℕ) : ℝ) := by exact_mod_cast Nat.two_pow_pos s
    rw [div_le_iff₀ hpos, hshell_card s, Nat.cast_sum, mul_comm]
    have hsq := sq_sum_le_card_mul_sum_sq (Finset.range (2 ^ s))
      (fun j => ((block s j).card : ℝ))
    simpa only [Finset.card_range] using hsq
  have hsum_shells_le :
      ∑ s ∈ Finset.range K, (shell s).card ≤ cnt A (2 ^ K * m) := by
    rw [cnt_eq_filter_card]
    have hdisj_s : Set.PairwiseDisjoint (Finset.range K : Set ℕ) shell := by
      intro s₁ _ s₂ _ hne
      change Disjoint (shell s₁) (shell s₂)
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [shell, Finset.mem_filter, Finset.mem_Ioc] at hx₁ hx₂
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : 2 ^ (s₁ + 1) ≤ 2 ^ s₂ := Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_of_lt hlt)
        have : 2 ^ (s₁ + 1) * m ≤ 2 ^ s₂ * m := Nat.mul_le_mul_right m hle
        linarith
      · have hle : 2 ^ (s₂ + 1) ≤ 2 ^ s₁ := Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_of_lt hgt)
        have : 2 ^ (s₂ + 1) * m ≤ 2 ^ s₁ * m := Nat.mul_le_mul_right m hle
        linarith
    rw [← Finset.card_biUnion hdisj_s]
    refine Finset.card_le_card ?_
    intro x hx
    simp only [Finset.mem_biUnion, Finset.mem_range, shell, Finset.mem_filter, Finset.mem_Ioc,
      Finset.mem_Icc] at hx ⊢
    rcases hx with ⟨s, hs, ⟨hlo, hhi⟩, hxA⟩
    have hpow : 2 ^ (s + 1) ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_of_lt hs)
    have hmul : 2 ^ (s + 1) * m ≤ 2 ^ K * m := Nat.mul_le_mul_right m hpow
    have h1 : 1 ≤ x := Nat.lt_of_le_of_lt (Nat.zero_le _) hlo
    exact ⟨⟨h1, le_trans hhi hmul⟩, hxA⟩
  -- Count within-block pairs across all (s, j)
  let pairsOf : ℕ → ℕ → Finset (ℕ × ℕ) :=
    fun s j => (block s j).offDiag.filter (fun p => p.1 < p.2)
  let idx := (Finset.range K).sigma (fun s => Finset.range (2 ^ s))
  have hpairs_disj : Set.PairwiseDisjoint (idx : Set (Σ _ : ℕ, ℕ))
      (fun u => pairsOf u.1 u.2) := by
    rintro ⟨u1, u2⟩ hu ⟨v1, v2⟩ hv huv
    change Disjoint (pairsOf u1 u2) (pairsOf v1 v2)
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [pairsOf, Finset.mem_filter, Finset.mem_offDiag] at hp1 hp2
    have h1 : p.1 ∈ block u1 u2 := hp1.1.1
    have h2 : p.1 ∈ block v1 v2 := hp2.1.1
    by_cases hs : u1 = v1
    · subst hs
      have hj : u2 ≠ v2 := fun h => huv (by subst h; rfl)
      have hmem_u : u2 ∈ Finset.range (2 ^ u1) := (Finset.mem_sigma.mp hu).2
      have hmem_v : v2 ∈ Finset.range (2 ^ u1) := (Finset.mem_sigma.mp hv).2
      exact Finset.disjoint_left.mp (hblock_disj_j u1 hmem_u hmem_v hj) h1 h2
    · have h1s : p.1 ∈ shell u1 := by
        rw [hshell_eq u1]
        exact Finset.mem_biUnion.mpr ⟨u2, (Finset.mem_sigma.mp hu).2, h1⟩
      have h2s : p.1 ∈ shell v1 := by
        rw [hshell_eq v1]
        exact Finset.mem_biUnion.mpr ⟨v2, (Finset.mem_sigma.mp hv).2, h2⟩
      simp only [shell, Finset.mem_filter, Finset.mem_Ioc] at h1s h2s
      rcases lt_or_gt_of_ne hs with hlt | hgt
      · have hle : 2 ^ (u1 + 1) ≤ 2 ^ v1 := Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_of_lt hlt)
        have : 2 ^ (u1 + 1) * m ≤ 2 ^ v1 * m := Nat.mul_le_mul_right m hle
        linarith
      · have hle : 2 ^ (v1 + 1) ≤ 2 ^ u1 := Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_of_lt hgt)
        have : 2 ^ (v1 + 1) * m ≤ 2 ^ u1 * m := Nat.mul_le_mul_right m hle
        linarith
  let allPairs := idx.biUnion (fun u => pairsOf u.1 u.2)
  have hallPairs_le : allPairs.card ≤ m := by
    have hmaps : Set.MapsTo (fun p : ℕ × ℕ => p.2 - p.1) (allPairs : Set (ℕ × ℕ))
        (Finset.Icc 1 m : Set ℕ) := by
      intro p hp
      simp only [allPairs, Finset.mem_coe, Finset.mem_biUnion, pairsOf, block,
        Finset.mem_filter, Finset.mem_offDiag, Finset.mem_Ioc, Finset.mem_Icc] at hp ⊢
      rcases hp with ⟨u, _, ⟨⟨⟨hlo1, _⟩, _⟩, ⟨⟨_, hhi2⟩, _⟩, _⟩, hlt⟩
      refine ⟨Nat.sub_pos_of_lt hlt, ?_⟩
      have hadd : 2 ^ u.1 * m + (u.2 + 1) * m = 2 ^ u.1 * m + u.2 * m + m := by ring
      exact Nat.sub_le_of_le_add (by linarith)
    have hinj : Set.InjOn (fun p : ℕ × ℕ => p.2 - p.1) (allPairs : Set (ℕ × ℕ)) := by
      intro p hp q hq hEq
      simp only [allPairs, Finset.mem_coe, Finset.mem_biUnion, pairsOf, block,
        Finset.mem_filter, Finset.mem_offDiag] at hp hq
      rcases hp with ⟨_, _, ⟨⟨_, hp1A⟩, ⟨_, hp2A⟩, _⟩, hplt⟩
      rcases hq with ⟨_, _, ⟨⟨_, hq1A⟩, ⟨_, hq2A⟩, _⟩, hqlt⟩
      obtain ⟨h1, h2⟩ := diff_inj_of_ntuple2 hA₂ hp1A hp2A hq1A hq2A hplt hqlt hEq
      exact Prod.ext h1 h2
    have hle := Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => p.2 - p.1) hmaps hinj
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using hle
  have hsq_decomp : ∀ s j,
      ((block s j).card : ℝ) ^ 2 = 2 * ((pairsOf s j).card : ℝ) + ((block s j).card : ℝ) := by
    intro s j
    have hnat := two_mul_ltPairs_card (block s j)
    cases h : (block s j).card with
    | zero =>
      rw [h] at hnat
      have hp0 : (pairsOf s j).card = 0 := by
        have : 2 * (pairsOf s j).card = 0 := hnat
        linarith
      simp [hp0]
    | succ r =>
      rw [h, Nat.add_sub_cancel] at hnat
      have hR : 2 * ((pairsOf s j).card : ℝ) = ((r + 1 : ℕ) : ℝ) * (r : ℝ) := by exact_mod_cast hnat
      push_cast at hR ⊢
      linarith
  have hsum_sq :
      ∑ s ∈ Finset.range K, ∑ j ∈ Finset.range (2 ^ s), ((block s j).card : ℝ) ^ 2
        = 2 * (allPairs.card : ℝ) + ∑ s ∈ Finset.range K, ((shell s).card : ℝ) := by
    simp_rw [hsq_decomp, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hcard_all : allPairs.card =
        ∑ s ∈ Finset.range K, ∑ j ∈ Finset.range (2 ^ s), (pairsOf s j).card := by
      rw [Finset.card_biUnion hpairs_disj, Finset.sum_sigma]
    have hsum_blk : ∑ s ∈ Finset.range K, ∑ j ∈ Finset.range (2 ^ s), ((block s j).card : ℝ) =
        ∑ s ∈ Finset.range K, ((shell s).card : ℝ) := by
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hshell_card s, Nat.cast_sum]
    rw [hsum_blk, hcard_all]
    push_cast
    rfl
  calc
    ∑ s ∈ Finset.range K, ((shell s).card : ℝ) ^ 2 / ((2 ^ s : ℕ) : ℝ)
        ≤ ∑ s ∈ Finset.range K, ∑ j ∈ Finset.range (2 ^ s), ((block s j).card : ℝ) ^ 2 :=
      Finset.sum_le_sum fun s _ => hcs s
    _ = 2 * (allPairs.card : ℝ) + ∑ s ∈ Finset.range K, ((shell s).card : ℝ) := hsum_sq
    _ ≤ 2 * (m : ℝ) + (cnt A (2 ^ K * m) : ℝ) := by
      have h1 : (allPairs.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hallPairs_le
      have h2 : ∑ s ∈ Finset.range K, ((shell s).card : ℝ) ≤ (cnt A (2 ^ K * m) : ℝ) := by
        rw [← Nat.cast_sum]
        exact_mod_cast hsum_shells_le
      linarith

private lemma abel_sum_identity (g : ℕ → ℝ) (r : ℝ) (hr : r ≠ 0) :
    ∀ K : ℕ, 1 ≤ K →
      ∑ s ∈ Finset.range K, (g (s + 1) - g s) / r ^ s =
        g K / r ^ (K - 1) - g 0 + (r - 1) * ∑ t ∈ Finset.Ico 1 K, g t / r ^ t := by
  intro K hK
  induction K with
  | zero => exact False.elim (Nat.not_succ_le_zero 0 hK)
  | succ k ih =>
    cases k with
    | zero => simp
    | succ k' =>
      set K' := k' + 1
      have hK' : 1 ≤ K' := Nat.succ_pos k'
      rw [Finset.sum_range_succ, ih hK']
      have hIco : Finset.Ico 1 (K' + 1) = insert K' (Finset.Ico 1 K') := by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_insert]
        constructor
        · rintro ⟨h1, h2⟩
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp h2) with hlt | rfl
          · exact Or.inr ⟨h1, hlt⟩
          · exact Or.inl rfl
        · rintro (rfl | ⟨h1, h2⟩)
          · exact ⟨hK', Nat.lt_succ_self K'⟩
          · exact ⟨h1, Nat.lt_succ_of_lt h2⟩
      have hnotmem : K' ∉ Finset.Ico 1 K' := by simp
      rw [hIco, Finset.sum_insert hnotmem]
      have hsub : K' + 1 - 1 = K' := Nat.add_sub_cancel K' 1
      have hpow : r ^ K' = r ^ (K' - 1) * r := by
        conv_lhs => rw [← Nat.sub_add_cancel hK', pow_succ]
      rw [hsub]
      have hrp : r ^ (K' - 1) ≠ 0 := pow_ne_zero _ hr
      rw [hpow]
      field_simp [hr, hrp]
      ring

private lemma shell_card_eq_cnt_sub (A : Set ℕ) [DecidablePred (· ∈ A)] (m s : ℕ) (hm : 1 ≤ m) :
    (((Finset.Ioc (2 ^ s * m) (2 ^ (s + 1) * m)).filter (· ∈ A)).card : ℝ) =
      (cnt A (2 ^ (s + 1) * m) : ℝ) - (cnt A (2 ^ s * m) : ℝ) := by
  rw [cnt_eq_filter_card, cnt_eq_filter_card]
  have h1 : 1 ≤ 2 ^ s * m := Nat.le_trans hm (Nat.le_mul_of_pos_left m (Nat.two_pow_pos s))
  have hle : 2 ^ s * m ≤ 2 ^ (s + 1) * m :=
    Nat.mul_le_mul_right m (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ s))
  have hdisj : Disjoint ((Finset.Icc 1 (2 ^ s * m)).filter (· ∈ A))
      ((Finset.Ioc (2 ^ s * m) (2 ^ (s + 1) * m)).filter (· ∈ A)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hx1 hx2
    linarith
  have hunion :
      (Finset.Icc 1 (2 ^ s * m)).filter (· ∈ A) ∪
          (Finset.Ioc (2 ^ s * m) (2 ^ (s + 1) * m)).filter (· ∈ A) =
        (Finset.Icc 1 (2 ^ (s + 1) * m)).filter (· ∈ A) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro (⟨⟨ha, hb⟩, hx⟩ | ⟨⟨ha, hb⟩, hx⟩)
      · exact ⟨⟨ha, le_trans hb hle⟩, hx⟩
      · exact ⟨⟨le_trans h1 (le_of_lt ha), hb⟩, hx⟩
    · rintro ⟨⟨ha, hb⟩, hx⟩
      rcases le_or_gt x (2 ^ s * m) with h | h
      · exact Or.inl ⟨⟨ha, h⟩, hx⟩
      · exact Or.inr ⟨⟨h, hb⟩, hx⟩
  have hcard : ((Finset.Icc 1 (2 ^ s * m)).filter (· ∈ A)).card +
      ((Finset.Ioc (2 ^ s * m) (2 ^ (s + 1) * m)).filter (· ∈ A)).card =
      ((Finset.Icc 1 (2 ^ (s + 1) * m)).filter (· ∈ A)).card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hR : (((Finset.Icc 1 (2 ^ s * m)).filter (· ∈ A)).card : ℝ) +
      (((Finset.Ioc (2 ^ s * m) (2 ^ (s + 1) * m)).filter (· ∈ A)).card : ℝ) =
      (((Finset.Icc 1 (2 ^ (s + 1) * m)).filter (· ∈ A)).card : ℝ) := by
    exact_mod_cast hcard
  linarith

private lemma no_positive_lower_bound {A : Set ℕ} (hA₂ : NtupleCondition A 2)
    {c : ℝ} (hc : 0 < c) {N₀ : ℕ}
    (hlow : ∀ N ≥ N₀, c * Real.sqrt (N : ℝ) ≤ (cnt A N : ℝ)) :
    False := by
  classical
  let M : ℕ := Nat.ceil (18 / c) + 4
  have hM_ge4 : 4 ≤ M := Nat.le_add_left 4 _
  have hM_R : (18 / c) + 4 ≤ (M : ℝ) := by
    have h1 : 18 / c ≤ (Nat.ceil (18 / c) : ℝ) := Nat.le_ceil _
    push_cast [M]
    linarith
  have hMc : 18 ≤ (M : ℝ) * c := by
    have h1 : 18 / c ≤ (M : ℝ) := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hc)
    rwa [div_mul_cancel₀ 18 (ne_of_gt hc)] at h2
  let K : ℕ := M ^ 2
  have hK_ge1 : 1 ≤ K := Nat.le_trans (by norm_num) (Nat.pow_le_pow_left hM_ge4 2)
  let m : ℕ := max (max N₀ 1) (4 * 2 ^ K + 1)
  have hm_geN0 : N₀ ≤ m := le_trans (le_max_left N₀ 1) (le_max_left _ _)
  have hm_ge1 : 1 ≤ m := le_trans (le_max_right N₀ 1) (le_max_left _ _)
  have hm_ge4 : 4 * 2 ^ K + 1 ≤ m := le_max_right _ _
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_ge1
  have hsqrtm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hcnt_top : (cnt A (2 ^ K * m) : ℝ) ≤ 2 * (m : ℝ) := by
    have h1 := cnt_le_two_sqrt_add_one hA₂ (2 ^ K * m)
    have h2 : 2 * Real.sqrt ((2 ^ K * m : ℕ) : ℝ) ≤ (m : ℝ) := by
      have hsq_le : (2 * Real.sqrt ((2 ^ K * m : ℕ) : ℝ)) ^ 2 ≤ (m : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        have hnat : 4 * (2 ^ K * m) ≤ m * m := by
          have : 4 * 2 ^ K ≤ m := Nat.le_trans (Nat.le_succ _) hm_ge4
          calc
            4 * (2 ^ K * m) = (4 * 2 ^ K) * m := by ring
            _ ≤ m * m := Nat.mul_le_mul_right m this
        have hR : (4 : ℝ) * ((2 ^ K * m : ℕ) : ℝ) ≤ (m : ℝ) * (m : ℝ) := by exact_mod_cast hnat
        nlinarith
      nlinarith [Real.sqrt_nonneg ((2 ^ K * m : ℕ) : ℝ)]
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge1
    linarith
  have hpack :
      ∑ s ∈ Finset.range K,
          ((((Finset.Ioc (2 ^ s * m) (2 ^ (s + 1) * m)).filter (· ∈ A)).card : ℝ) ^ 2) /
            ((2 ^ s : ℕ) : ℝ)
        ≤ 4 * (m : ℝ) := by
    have h := block_packing_bound hA₂ (K := K) hm_ge1
    linarith
  set r : ℝ := Real.sqrt 2
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by norm_num)
  have hr_sq : r ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr_sub_ge : (1 : ℝ) / 3 ≤ r - 1 := by
    have hsq : ((4 : ℝ) / 3) ^ 2 < r ^ 2 := by rw [hr_sq]; norm_num
    nlinarith
  let n_shell : ℕ → ℝ :=
    fun s => (((Finset.Ioc (2 ^ s * m) (2 ^ (s + 1) * m)).filter (· ∈ A)).card : ℝ)
  let S : ℝ := ∑ s ∈ Finset.range K, n_shell s / r ^ s
  have hS_upper : S ≤ 2 * (M : ℝ) * Real.sqrt (m : ℝ) := by
    have hcs := sq_sum_le_card_mul_sum_sq (Finset.range K) (fun s => n_shell s / r ^ s)
    simp only [Finset.card_range] at hcs
    have hterm_eq : ∀ s ∈ Finset.range K, (n_shell s / r ^ s) ^ 2 = (n_shell s) ^ 2 / ((2 ^ s : ℕ) : ℝ) := by
      intro s _
      rw [div_pow, ← pow_mul, mul_comm s 2, pow_mul, hr_sq]
      norm_cast
    rw [Finset.sum_congr rfl hterm_eq] at hcs
    have hS2 : S ^ 2 ≤ (K : ℝ) * (4 * (m : ℝ)) := by
      exact le_trans hcs (mul_le_mul_of_nonneg_left hpack (Nat.cast_nonneg K))
    have hRHS_eq : (2 * (M : ℝ) * Real.sqrt (m : ℝ)) ^ 2 = (K : ℝ) * (4 * (m : ℝ)) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hm_pos)]
      push_cast [K]
      ring
    have hRHS_nn : 0 ≤ 2 * (M : ℝ) * Real.sqrt (m : ℝ) := by positivity
    nlinarith
  -- Lower bound S via Abel summation
  let g : ℕ → ℝ := fun t => (cnt A (2 ^ t * m) : ℝ)
  have hS_eq : S = ∑ s ∈ Finset.range K, (g (s + 1) - g s) / r ^ s := by
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [show n_shell s = g (s + 1) - g s from shell_card_eq_cnt_sub A m s hm_ge1]
  have habel := abel_sum_identity g r (ne_of_gt hr_pos) K hK_ge1
  have hgK_nonneg : 0 ≤ g K / r ^ (K - 1) :=
    div_nonneg (Nat.cast_nonneg _) (pow_nonneg (le_of_lt hr_pos) _)
  have hg0_le : g 0 ≤ 3 * Real.sqrt (m : ℝ) := by
    have h1 : g 0 = (cnt A m : ℝ) := by simp [g]
    rw [h1]
    have h2 := cnt_le_two_sqrt_add_one hA₂ m
    have h3 : 1 ≤ Real.sqrt (m : ℝ) := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge1
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hm1
    linarith
  have hterm_low : ∀ t ∈ Finset.Ico 1 K, c * Real.sqrt (m : ℝ) ≤ g t / r ^ t := by
    intro t _
    have hge : N₀ ≤ 2 ^ t * m := le_trans hm_geN0 (Nat.le_mul_of_pos_left m (Nat.two_pow_pos t))
    have hgt := hlow (2 ^ t * m) hge
    have hsqrt_prod : Real.sqrt ((2 ^ t * m : ℕ) : ℝ) = r ^ t * Real.sqrt (m : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Real.sqrt_mul (pow_nonneg (by norm_num) t)]
      congr 1
      have hsq : (r ^ t) ^ 2 = (2 : ℝ) ^ t := by
        rw [← pow_mul, mul_comm t 2, pow_mul, hr_sq]
      rw [← hsq, Real.sqrt_sq (pow_nonneg (le_of_lt hr_pos) t)]
    rw [hsqrt_prod] at hgt
    rw [le_div_iff₀ (pow_pos hr_pos t)]
    change c * (r ^ t * Real.sqrt (m : ℝ)) ≤ g t at hgt
    linarith
  have hsum_low : ((K - 1 : ℕ) : ℝ) * (c * Real.sqrt (m : ℝ)) ≤
      ∑ t ∈ Finset.Ico 1 K, g t / r ^ t := by
    calc
      ((K - 1 : ℕ) : ℝ) * (c * Real.sqrt (m : ℝ))
          = ∑ _t ∈ Finset.Ico 1 K, c * Real.sqrt (m : ℝ) := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ ∑ t ∈ Finset.Ico 1 K, g t / r ^ t := Finset.sum_le_sum hterm_low
  have hS_lower :
      ((1 : ℝ) / 3) * (((K - 1 : ℕ) : ℝ) * (c * Real.sqrt (m : ℝ))) - 3 * Real.sqrt (m : ℝ) ≤ S := by
    rw [hS_eq, habel]
    have h1 : ((1 : ℝ) / 3) * (((K - 1 : ℕ) : ℝ) * (c * Real.sqrt (m : ℝ))) ≤
        (r - 1) * ∑ t ∈ Finset.Ico 1 K, g t / r ^ t := by
      exact mul_le_mul hr_sub_ge hsum_low (by positivity) (by linarith)
    linarith
  have hcomb : ((1 : ℝ) / 3) * (((K - 1 : ℕ) : ℝ) * c) - 3 ≤ 2 * (M : ℝ) := by
    have hprod : (((1 : ℝ) / 3) * (((K - 1 : ℕ) : ℝ) * c) - 3) * Real.sqrt (m : ℝ) ≤
        (2 * (M : ℝ)) * Real.sqrt (m : ℝ) := by linarith
    exact le_of_mul_le_mul_right hprod hsqrtm_pos
  have hK_sub : ((K - 1 : ℕ) : ℝ) = (M : ℝ) ^ 2 - 1 := by
    rw [Nat.cast_sub hK_ge1]
    push_cast [K]
    rfl
  rw [hK_sub] at hcomb
  have hMR4 : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge4
  have hM2_half : (M : ℝ) ^ 2 / 2 ≤ (M : ℝ) ^ 2 - 1 := by nlinarith
  have hbig : 3 * (M : ℝ) ≤ ((1 : ℝ) / 3) * (((M : ℝ) ^ 2 - 1) * c) := by
    have h1 : (M : ℝ) ^ 2 / 2 * c ≤ ((M : ℝ) ^ 2 - 1) * c :=
      mul_le_mul_of_nonneg_right hM2_half (le_of_lt hc)
    have h2 : 9 * (M : ℝ) ≤ (M : ℝ) ^ 2 / 2 * c := by nlinarith
    linarith
  linarith

end SidonProof

/--
Erdős proved that if the pairwise sums $a+b$ are all distinct aside from the trivial
coincidences, then
$$\liminf_{N \to \infty} \frac{\lvert A \cap \{1,\ldots,N\}\rvert}{N^{1/2}}=0.$$
-/
theorem erdos_41.variants.pairwise (A : Set ℕ) (hA₂ : NtupleCondition A 2) (hA : A.Infinite) :
    Filter.atTop.liminf (fun N => (A ∩ Icc 1 N).ncard / (N : ℝ).sqrt) = 0 := by
  have _ := hA
  let f : ℕ → ℝ := fun N => (A ∩ Icc 1 N).ncard / (N : ℝ).sqrt
  have hf_nonneg : ∀ N : ℕ, 0 ≤ f N := fun N =>
    div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  have hf_bdd_below : IsBoundedUnder (· ≥ ·) atTop f :=
    ⟨0, eventually_map.mpr (Filter.Eventually.of_forall hf_nonneg)⟩
  have hf_bdd_above : IsBoundedUnder (· ≤ ·) atTop f := by
    refine ⟨3, eventually_atTop.mpr ⟨1, fun N hN => ?_⟩⟩
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
    have hsqrt_ge1 : 1 ≤ Real.sqrt (N : ℝ) := by
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hN1
    show (cnt A N : ℝ) / Real.sqrt (N : ℝ) ≤ 3
    rw [div_le_iff₀ hsqrt_pos]
    have h := cnt_le_two_sqrt_add_one hA₂ N
    linarith
  have hzero_le : 0 ≤ atTop.liminf f :=
    le_liminf_of_le hf_bdd_above.isCoboundedUnder_ge (Filter.Eventually.of_forall hf_nonneg)
  refine le_antisymm ?_ hzero_le
  by_contra hgt
  have hpos : 0 < atTop.liminf f := lt_of_not_ge hgt
  set c := atTop.liminf f / 2
  have hc_pos : 0 < c := half_pos hpos
  have hc_lt : c < atTop.liminf f := half_lt_self hpos
  have hev : ∀ᶠ N in atTop, c < f N := eventually_lt_of_lt_liminf hc_lt hf_bdd_below
  rw [eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  refine no_positive_lower_bound hA₂ hc_pos (N₀ := max N₀ 1) fun N hN => ?_
  have h1 : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have h2 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast h2)
  have hlt := hN₀ N h1
  change c < (cnt A N : ℝ) / Real.sqrt (N : ℝ) at hlt
  exact le_of_lt ((lt_div_iff₀ hsqrt_pos).mp hlt)

end Erdos41

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Log

set_option autoImplicit false

/-!
# Peg Board Point #97 — Erdős Problem 168 (Existence of the Non-Ternary Density Limit)

Unconditional Lean 4.36 proof of `Erdos168.erdos_168.variants.limit_exists` from
`FormalConjectures/ErdosProblems/168.lean`:

  `theorem erdos_168.variants.limit_exists :`
  `  ∃ x, Filter.Tendsto (fun N => (F N / N : ℝ)) Filter.atTop (𝓝 x)`

Proof (Graham–Spencer–Witsenhausen `{2, 3}`-smooth coset decomposition):
1. Every positive integer `n ≥ 1` factors uniquely as `n = m * s` with `Nat.Coprime m 6` and
   `IsSmooth23 s` (`s = 2^a * 3^b`).
2. Triples `{n, 2*n, 3*n}` stay inside a single `6`-coprime fiber `m`. Defining `g M` as the
   maximum cardinality of a `NonTernary` subset of `{s ∈ Icc 1 M | IsSmooth23 s}`, we obtain
   the exact fiber decomposition `F N = ∑ m ∈ C6 N, g (N / m)`.
3. Since `g` is monotone with `g 0 = 0`, writing `d k = g k - g (k - 1)` and swapping sums gives
   `F N = ∑ k ∈ Icc 1 N, d k * (C6 (N / k)).card`.
4. Elementary counting mod `6` yields `|(C6 X).card - X / 3| ≤ 2`, hence
   `|(F N : ℝ) / N - (1 / 3) * ∑_{k=1}^N (d k : ℝ) / k| ≤ 3 * g N / N`.
5. Every `{2, 3}`-smooth `s ≤ M` has exponents `a, b ≤ Nat.log 2 M`, so `g M ≤ (Nat.log 2 M + 1)^2`.
   The elementary inequality `(k + 1)^4 ≤ 256 * 2^k` yields `g M ≤ 16 * √M` for all `M : ℕ`.
6. Summation by parts and telescoping `1 / (√k * (k + 1)) ≤ 2 * (1 / √k - 1 / √(k + 1))` bound
   the monotone sequence `a N = ∑_{k=1}^N (d k : ℝ) / k` uniformly by `48`, so `a N → ⨆ N, a N`.
   Since `3 * g N / N ≤ 48 / √N → 0`, `F N / N → (1 / 3) * ⨆ N, a N`.
-/

open scoped Topology

namespace Erdos168

/-- Say a finite set of natural numbers is *non ternary* if it contains no
3-term arithmetic progression of the form `n, 2n, 3n`. -/
def NonTernary (S : Finset ℕ) : Prop := ∀ n : ℕ, n ∉ S ∨ 2*n ∉ S ∨ 3*n ∉ S

/-- `IntervalNonTernarySets N` is the (fin)set of non ternary subsets of `{1,...,N}`. -/
def IntervalNonTernarySets (N : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 N).powerset.filter
    fun S => ∀ n ∈ Finset.Icc 1 (N / 3 : ℕ), n ∉ S ∨ 2*n ∉ S ∨ 3*n ∉ S

/-- `F N` is the size of the largest non ternary subset of `{1,...,N}`. -/
abbrev F (N : ℕ) : ℕ := (IntervalNonTernarySets N).sup Finset.card

section SmoothDecomposition

private lemma mem_IntervalNonTernarySets_iff (N : ℕ) (S : Finset ℕ) :
    S ∈ IntervalNonTernarySets N ↔ NonTernary S ∧ S ⊆ Finset.Icc 1 N := by
  unfold IntervalNonTernarySets NonTernary
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_Icc]
  constructor
  · rintro ⟨hsub, hnt⟩
    refine ⟨fun n => ?_, hsub⟩
    by_cases hn : n ∈ S
    · by_cases h2n : 2 * n ∈ S
      · by_cases h3n : 3 * n ∈ S
        · have h1 := (Finset.mem_Icc.mp (hsub hn)).1
          have h3 := (Finset.mem_Icc.mp (hsub h3n)).2
          have hle : n ≤ N / 3 := (Nat.le_div_iff_mul_le (by norm_num)).mpr (by linarith)
          rcases hnt n ⟨h1, hle⟩ with h | h | h
          · exact False.elim (h hn)
          · exact False.elim (h h2n)
          · exact False.elim (h h3n)
        · exact Or.inr (Or.inr h3n)
      · exact Or.inr (Or.inl h2n)
    · exact Or.inl hn
  · rintro ⟨hnt, hsub⟩
    exact ⟨hsub, fun n _ => hnt n⟩

private def IsSmooth23 (s : ℕ) : Prop :=
  ∃ a b : ℕ, s = 2 ^ a * 3 ^ b

private lemma isSmooth23_pos {s : ℕ} (hs : IsSmooth23 s) : 1 ≤ s := by
  rcases hs with ⟨a, b, rfl⟩
  exact Nat.mul_pos (Nat.pow_pos (by norm_num)) (Nat.pow_pos (by norm_num))

private lemma isSmooth23_mul_two {s : ℕ} (hs : IsSmooth23 s) : IsSmooth23 (2 * s) := by
  rcases hs with ⟨a, b, rfl⟩
  exact ⟨a + 1, b, by rw [pow_succ']; ring⟩

private lemma isSmooth23_mul_three {s : ℕ} (hs : IsSmooth23 s) : IsSmooth23 (3 * s) := by
  rcases hs with ⟨a, b, rfl⟩
  exact ⟨a, b + 1, by rw [pow_succ']; ring⟩

private lemma coprime_six_of_not_dvd {n : ℕ} (h2 : ¬ 2 ∣ n) (h3 : ¬ 3 ∣ n) :
    Nat.Coprime n 6 := by
  have hc2 : Nat.Coprime n 2 := by
    rw [Nat.Coprime]
    have hdvd2 : Nat.gcd n 2 ∣ 2 := Nat.gcd_dvd_right n 2
    have hpos : 0 < Nat.gcd n 2 := Nat.gcd_pos_of_pos_right n (by norm_num)
    have hle : Nat.gcd n 2 ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd2
    cases hd : Nat.gcd n 2 with
    | zero => rw [hd] at hpos; exact False.elim (lt_irrefl 0 hpos)
    | succ d =>
      cases d with
      | zero => rfl
      | succ d' =>
        cases d' with
        | zero =>
          have hd2 : Nat.gcd n 2 = 2 := hd
          exact False.elim (h2 (hd2 ▸ Nat.gcd_dvd_left n 2))
        | succ d'' => rw [hd] at hle; linarith
  have hc3 : Nat.Coprime n 3 := by
    rw [Nat.Coprime]
    have hdvd3 : Nat.gcd n 3 ∣ 3 := Nat.gcd_dvd_right n 3
    have hpos : 0 < Nat.gcd n 3 := Nat.gcd_pos_of_pos_right n (by norm_num)
    have hle : Nat.gcd n 3 ≤ 3 := Nat.le_of_dvd (by norm_num) hdvd3
    cases hd : Nat.gcd n 3 with
    | zero => rw [hd] at hpos; exact False.elim (lt_irrefl 0 hpos)
    | succ d =>
      cases d with
      | zero => rfl
      | succ d' =>
        cases d' with
        | zero =>
          rcases hd ▸ hdvd3 with ⟨k, hk⟩
          rcases le_or_gt k 1 with hk1 | hk2 <;> linarith
        | succ d'' =>
          cases d'' with
          | zero =>
            have hd3 : Nat.gcd n 3 = 3 := hd
            exact False.elim (h3 (hd3 ▸ Nat.gcd_dvd_left n 3))
          | succ d''' => rw [hd] at hle; linarith
  exact hc2.mul_right hc3

private lemma coprime_smooth23_of_coprime_six {m s : ℕ} (hm : Nat.Coprime m 6) (hs : IsSmooth23 s) :
    Nat.Coprime m s := by
  rcases hs with ⟨a, b, rfl⟩
  have h2 : Nat.Coprime m 2 := hm.coprime_dvd_right (by norm_num)
  have h3 : Nat.Coprime m 3 := hm.coprime_dvd_right (by norm_num)
  exact (h2.pow_right a).mul_right (h3.pow_right b)

private lemma exists_smooth23_decomp :
    ∀ n : ℕ, 1 ≤ n → ∃ m s : ℕ, Nat.Coprime m 6 ∧ IsSmooth23 s ∧ n = m * s := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases h2 : 2 ∣ n
    · rcases h2 with ⟨k, rfl⟩
      have hk_pos : 1 ≤ k := by
        cases k with
        | zero => simp at hn
        | succ k' => exact Nat.succ_pos k'
      have hk_lt : k < 2 * k := by linarith
      obtain ⟨m, s, hm, hs, hEq⟩ := ih k hk_lt hk_pos
      exact ⟨m, 2 * s, hm, isSmooth23_mul_two hs, by rw [hEq]; ring⟩
    · by_cases h3 : 3 ∣ n
      · rcases h3 with ⟨k, rfl⟩
        have hk_pos : 1 ≤ k := by
          cases k with
          | zero => simp at hn
          | succ k' => exact Nat.succ_pos k'
        have hk_lt : k < 3 * k := by linarith
        obtain ⟨m, s, hm, hs, hEq⟩ := ih k hk_lt hk_pos
        exact ⟨m, 3 * s, hm, isSmooth23_mul_three hs, by rw [hEq]; ring⟩
      · exact ⟨n, 1, coprime_six_of_not_dvd h2 h3, ⟨0, 0, by norm_num⟩, (mul_one n).symm⟩

private lemma unique_smooth23_decomp {m₁ s₁ m₂ s₂ : ℕ}
    (hm₁ : Nat.Coprime m₁ 6) (hs₁ : IsSmooth23 s₁)
    (hm₂ : Nat.Coprime m₂ 6) (hs₂ : IsSmooth23 s₂)
    (hEq : m₁ * s₁ = m₂ * s₂) : m₁ = m₂ ∧ s₁ = s₂ := by
  have h12 : m₁ ∣ m₂ := (coprime_smooth23_of_coprime_six hm₁ hs₂).dvd_of_dvd_mul_right ⟨s₁, hEq.symm⟩
  have h21 : m₂ ∣ m₁ := (coprime_smooth23_of_coprime_six hm₂ hs₁).dvd_of_dvd_mul_right ⟨s₂, hEq⟩
  have hm : m₁ = m₂ := Nat.dvd_antisymm h12 h21
  have hm_pos : 0 < m₁ := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, Nat.coprime_zero_left] at hm₁
    cases hm₁
  rw [hm] at hEq
  exact ⟨hm, Nat.eq_of_mul_eq_mul_left (hm ▸ hm_pos) hEq⟩

private noncomputable def smoothFinset (M : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 M).filter IsSmooth23

private noncomputable def smoothNonTernarySets (M : ℕ) : Finset (Finset ℕ) := by
  classical
  exact (smoothFinset M).powerset.filter NonTernary

private noncomputable def g (M : ℕ) : ℕ :=
  (smoothNonTernarySets M).sup Finset.card

private lemma g_zero : g 0 = 0 := by
  classical
  unfold g smoothNonTernarySets smoothFinset
  simp

private lemma g_mono {a b : ℕ} (hab : a ≤ b) : g a ≤ g b := by
  classical
  unfold g smoothNonTernarySets smoothFinset
  refine Finset.sup_mono ?_
  intro S hS
  simp only [Finset.mem_filter, Finset.mem_powerset] at hS ⊢
  refine ⟨fun x hx => ?_, hS.2⟩
  have hxa := hS.1 hx
  simp only [Finset.mem_filter, Finset.mem_Icc] at hxa ⊢
  exact ⟨⟨hxa.1.1, le_trans hxa.1.2 hab⟩, hxa.2⟩

private lemma exists_g_maximizer (M : ℕ) :
    ∃ T : Finset ℕ, T ⊆ smoothFinset M ∧ NonTernary T ∧ T.card = g M := by
  classical
  have hne : (smoothNonTernarySets M).Nonempty := by
    refine ⟨∅, ?_⟩
    simp only [smoothNonTernarySets, Finset.mem_filter, Finset.mem_powerset, Finset.empty_subset,
      true_and]
    intro n
    exact Or.inl (Finset.notMem_empty n)
  obtain ⟨T, hTmem, hTmax⟩ := Finset.exists_mem_eq_sup (smoothNonTernarySets M) hne Finset.card
  simp only [smoothNonTernarySets, Finset.mem_filter, Finset.mem_powerset] at hTmem
  exact ⟨T, hTmem.1, hTmem.2, hTmax.symm⟩

private def C6 (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun m => Nat.Coprime m 6)

private lemma F_eq_sum_C6_g (N : ℕ) :
    F N = ∑ m ∈ C6 N, g (N / m) := by
  classical
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun S hS => ?_
    rw [mem_IntervalNonTernarySets_iff] at hS
    rcases hS with ⟨hnt, hsub⟩
    let fiber : ℕ → Finset ℕ := fun m => (smoothFinset (N / m)).filter (fun s => m * s ∈ S)
    have hcard_S : S.card = ∑ m ∈ C6 N, (fiber m).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun x _ => x.1 * x.2) ?_ ?_ ?_ |>.symm
      · intro x hx
        simp only [Finset.mem_sigma, fiber, Finset.mem_filter] at hx
        exact hx.2.2
      · rintro ⟨x1, x2⟩ hx ⟨y1, y2⟩ hy hEq
        simp only [Finset.mem_sigma, C6, fiber, smoothFinset, Finset.mem_filter] at hx hy
        obtain ⟨hm, hs⟩ := unique_smooth23_decomp hx.1.2 hx.2.1.2 hy.1.2 hy.2.1.2 hEq
        subst hm
        subst hs
        rfl
      · intro n hn
        have hnIcc := Finset.mem_Icc.mp (hsub hn)
        obtain ⟨m, s, hm, hs, hEq⟩ := exists_smooth23_decomp n hnIcc.1
        have hs1 : 1 ≤ s := isSmooth23_pos hs
        have hm1 : 1 ≤ m := Nat.pos_of_ne_zero fun h0 => by
          rw [h0, zero_mul] at hEq
          linarith
        have hmN : m ≤ N := by
          have : m * 1 ≤ m * s := Nat.mul_le_mul_left m hs1
          linarith
        have hsdiv : s ≤ N / m := (Nat.le_div_iff_mul_le hm1).mpr (by rw [mul_comm, ← hEq]; exact hnIcc.2)
        refine ⟨⟨m, s⟩, ?_, hEq.symm⟩
        simp only [Finset.mem_sigma, C6, fiber, smoothFinset, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨⟨hm1, hmN⟩, hm⟩, ⟨⟨hs1, hsdiv⟩, hs⟩, hEq ▸ hn⟩
    rw [hcard_S]
    refine Finset.sum_le_sum fun m _ => ?_
    have hmem : fiber m ∈ smoothNonTernarySets (N / m) := by
      simp only [smoothNonTernarySets, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.filter_subset _ _, fun k => ?_⟩
      rcases hnt (m * k) with h1 | h2 | h3
      · exact Or.inl fun hk => h1 (Finset.mem_filter.mp hk).2
      · exact Or.inr (Or.inl fun hk => h2 (by rw [show 2 * (m * k) = m * (2 * k) by ring]; exact (Finset.mem_filter.mp hk).2))
      · exact Or.inr (Or.inr fun hk => h3 (by rw [show 3 * (m * k) = m * (3 * k) by ring]; exact (Finset.mem_filter.mp hk).2))
    exact Finset.le_sup (f := Finset.card) hmem
  · choose T hTsub hTnt hTcard using fun m => exists_g_maximizer (N / m)
    let piece : ℕ → Finset ℕ := fun m => (T m).image (fun s => m * s)
    have hdisj : Set.PairwiseDisjoint (C6 N : Set ℕ) piece := by
      intro m₁ hm₁ m₂ hm₂ hne
      change Disjoint (piece m₁) (piece m₂)
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [piece, Finset.mem_image] at hx₁ hx₂
      rcases hx₁ with ⟨s₁, hs₁, rfl⟩
      rcases hx₂ with ⟨s₂, hs₂, hEq⟩
      have hsm1 : IsSmooth23 s₁ := by
        have := hTsub m₁ hs₁
        simp only [smoothFinset, Finset.mem_filter] at this
        exact this.2
      have hsm2 : IsSmooth23 s₂ := by
        have := hTsub m₂ hs₂
        simp only [smoothFinset, Finset.mem_filter] at this
        exact this.2
      have hc1 : Nat.Coprime m₁ 6 := (Finset.mem_filter.mp hm₁).2
      have hc2 : Nat.Coprime m₂ 6 := (Finset.mem_filter.mp hm₂).2
      exact hne (unique_smooth23_decomp hc1 hsm1 hc2 hsm2 hEq.symm).1
    let S : Finset ℕ := (C6 N).biUnion piece
    have hScard : S.card = ∑ m ∈ C6 N, g (N / m) := by
      rw [Finset.card_biUnion hdisj]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm_pos : 0 < m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
      rw [Finset.card_image_of_injective _ (mul_right_injective₀ (Nat.ne_of_gt hm_pos)), hTcard m]
    have hSsub : S ⊆ Finset.Icc 1 N := by
      intro x hx
      simp only [S, piece, Finset.mem_biUnion, Finset.mem_image] at hx
      rcases hx with ⟨m, hm, s, hs, rfl⟩
      have hmIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
      have hsIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp (hTsub m hs)).1
      refine Finset.mem_Icc.mpr ⟨Nat.mul_pos hmIcc.1 hsIcc.1, ?_⟩
      have h1 := (Nat.le_div_iff_mul_le hmIcc.1).mp hsIcc.2
      linarith
    have hSnt : NonTernary S := by
      intro n
      by_cases h1 : n ∈ S
      · by_cases h2 : 2 * n ∈ S
        · by_cases h3 : 3 * n ∈ S
          · exfalso
            simp only [S, piece, Finset.mem_biUnion, Finset.mem_image] at h1 h2 h3
            rcases h1 with ⟨m₁, hm₁, s₁, hs₁, hEq1⟩
            rcases h2 with ⟨m₂, hm₂, s₂, hs₂, hEq2⟩
            rcases h3 with ⟨m₃, hm₃, s₃, hs₃, hEq3⟩
            have hsm1 : IsSmooth23 s₁ := (Finset.mem_filter.mp (hTsub m₁ hs₁)).2
            have hsm2 : IsSmooth23 s₂ := (Finset.mem_filter.mp (hTsub m₂ hs₂)).2
            have hsm3 : IsSmooth23 s₃ := (Finset.mem_filter.mp (hTsub m₃ hs₃)).2
            have hc1 : Nat.Coprime m₁ 6 := (Finset.mem_filter.mp hm₁).2
            have hc2 : Nat.Coprime m₂ 6 := (Finset.mem_filter.mp hm₂).2
            have hc3 : Nat.Coprime m₃ 6 := (Finset.mem_filter.mp hm₃).2
            have h2Eq : m₁ * (2 * s₁) = m₂ * s₂ := by rw [hEq2, ← hEq1]; ring
            have h3Eq : m₁ * (3 * s₁) = m₃ * s₃ := by rw [hEq3, ← hEq1]; ring
            obtain ⟨hm12, hs12⟩ := unique_smooth23_decomp hc1 (isSmooth23_mul_two hsm1) hc2 hsm2 h2Eq
            obtain ⟨hm13, hs13⟩ := unique_smooth23_decomp hc1 (isSmooth23_mul_three hsm1) hc3 hsm3 h3Eq
            have h2in : 2 * s₁ ∈ T m₁ := by rw [hs12, hm12]; exact hs₂
            have h3in : 3 * s₁ ∈ T m₁ := by rw [hs13, hm13]; exact hs₃
            rcases hTnt m₁ s₁ with ha | hb | hc
            · exact ha hs₁
            · exact hb h2in
            · exact hc h3in
          · exact Or.inr (Or.inr h3)
        · exact Or.inr (Or.inl h2)
      · exact Or.inl h1
    rw [← hScard]
    exact Finset.le_sup (f := Finset.card) ((mem_IntervalNonTernarySets_iff N S).mpr ⟨hSnt, hSsub⟩)

private noncomputable def dg (k : ℕ) : ℕ :=
  g k - g (k - 1)

private lemma Icc_one_succ (m : ℕ) :
    Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
  ext x
  simp only [Finset.mem_Icc, Finset.mem_insert]
  constructor
  · rintro ⟨h1, h2⟩
    rcases Nat.lt_or_eq_of_le h2 with hlt | rfl
    · exact Or.inr ⟨h1, Nat.lt_succ_iff.mp hlt⟩
    · exact Or.inl rfl
  · rintro (rfl | ⟨h1, h2⟩)
    · exact ⟨Nat.succ_pos m, le_rfl⟩
    · exact ⟨h1, Nat.le_succ_of_le h2⟩

private lemma Ico_one_succ {M : ℕ} (hM : 1 ≤ M) :
    Finset.Ico 1 (M + 1) = insert M (Finset.Ico 1 M) := by
  ext x
  simp only [Finset.mem_Ico, Finset.mem_insert]
  constructor
  · rintro ⟨h1, h2⟩
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp h2) with hlt | rfl
    · exact Or.inr ⟨h1, hlt⟩
    · exact Or.inl rfl
  · rintro (rfl | ⟨h1, h2⟩)
    · exact ⟨hM, Nat.lt_succ_self x⟩
    · exact ⟨h1, Nat.lt_succ_of_lt h2⟩

private lemma sum_dg_eq_g (M : ℕ) :
    ∑ k ∈ Finset.Icc 1 M, dg k = g M := by
  induction M with
  | zero =>
    have h0 : Finset.Icc 1 0 = ∅ := rfl
    rw [h0, Finset.sum_empty, g_zero]
  | succ m ih =>
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [Icc_one_succ, Finset.sum_insert hnot, ih]
    exact Nat.sub_add_cancel (g_mono (Nat.le_succ m))

private lemma F_eq_sum_dg_C6 (N : ℕ) :
    F N = ∑ k ∈ Finset.Icc 1 N, dg k * (C6 (N / k)).card := by
  rw [F_eq_sum_C6_g]
  simp_rw [← sum_dg_eq_g]
  have hlhs :
      ∑ m ∈ C6 N, ∑ k ∈ Finset.Icc 1 (N / m), dg k =
        ∑ m ∈ C6 N, ∑ k ∈ Finset.Icc 1 N, if m * k ≤ N then dg k else 0 := by
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext k
    simp only [Finset.mem_Icc, Finset.mem_filter]
    constructor
    · rintro ⟨hk1, hkdiv⟩
      have hmk : m * k ≤ N := by
        have := (Nat.le_div_iff_mul_le hm1).mp hkdiv
        linarith
      exact ⟨⟨hk1, le_trans (Nat.le_mul_of_pos_left k hm1) hmk⟩, hmk⟩
    · rintro ⟨⟨hk1, _⟩, hmk⟩
      exact ⟨hk1, (Nat.le_div_iff_mul_le hm1).mpr (by linarith)⟩
  rw [hlhs, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
  congr 2
  ext m
  simp only [C6, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨hm1, _⟩, hcop⟩, hmk⟩
    exact ⟨⟨hm1, (Nat.le_div_iff_mul_le hk1).mpr hmk⟩, hcop⟩
  · rintro ⟨⟨hm1, hmdiv⟩, hcop⟩
    have hmk : m * k ≤ N := (Nat.le_div_iff_mul_le hk1).mp hmdiv
    exact ⟨⟨⟨hm1, le_trans (Nat.le_mul_of_pos_right m hk1) hmk⟩, hcop⟩, hmk⟩

private lemma card_C6_six_mul (q : ℕ) : (C6 (6 * q)).card = 2 * q := by
  induction q with
  | zero =>
    unfold C6
    simp
  | succ q ih =>
    have hsplit :
        C6 (6 * (q + 1)) = C6 (6 * q) ∪ {6 * q + 1, 6 * q + 5} := by
      ext x
      simp only [C6, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hx1, hxhi⟩, hcop⟩
        rcases le_or_gt x (6 * q) with hle | hgt
        · exact Or.inl ⟨⟨hx1, hle⟩, hcop⟩
        · right
          have hnot2 : ¬ 2 ∣ x := fun hd => by
            have h2 := Nat.dvd_gcd hd (by norm_num : 2 ∣ 6)
            rw [hcop.gcd_eq_one] at h2
            exact Nat.not_succ_le_zero 0 (Nat.le_of_dvd (by norm_num) h2 |> Nat.le_pred_of_lt)
          have hnot3 : ¬ 3 ∣ x := fun hd => by
            have h3 := Nat.dvd_gcd hd (by norm_num : 3 ∣ 6)
            rw [hcop.gcd_eq_one] at h3
            exact Nat.not_succ_le_zero 1 (Nat.le_of_dvd (by norm_num) h3 |> Nat.le_pred_of_lt)
          have hdiff_le : x - 6 * q ≤ 6 := Nat.sub_le_of_le_add (by linarith)
          have hdiff_pos : 1 ≤ x - 6 * q := Nat.sub_pos_of_lt hgt
          have hx_eq : x = 6 * q + (x - 6 * q) := (Nat.add_sub_of_le (le_of_lt hgt)).symm
          set r := x - 6 * q
          match r, hdiff_pos, hdiff_le, hx_eq with
          | 1, _, _, he => exact Or.inl he
          | 2, _, _, he => exact False.elim (hnot2 ⟨3 * q + 1, by linarith⟩)
          | 3, _, _, he => exact False.elim (hnot3 ⟨2 * q + 1, by linarith⟩)
          | 4, _, _, he => exact False.elim (hnot2 ⟨3 * q + 2, by linarith⟩)
          | 5, _, _, he => exact Or.inr he
          | 6, _, _, he => exact False.elim (hnot2 ⟨3 * q + 3, by linarith⟩)
      · rintro (⟨⟨hx1, hxle⟩, hcop⟩ | rfl | rfl)
        · exact ⟨⟨hx1, by linarith⟩, hcop⟩
        · refine ⟨⟨by linarith, by linarith⟩, coprime_six_of_not_dvd ?_ ?_⟩
          · rintro ⟨k, hk⟩
            have h1 : (6 * q + 1) % 2 = 1 := by
              rw [show 6 * q + 1 = 1 + 2 * (3 * q) by ring, Nat.add_mul_mod_self_left]
            have h2 : (2 * k) % 2 = 0 := Nat.mul_mod_right 2 k
            rw [hk] at h1
            linarith
          · rintro ⟨k, hk⟩
            have h1 : (6 * q + 1) % 3 = 1 := by
              rw [show 6 * q + 1 = 1 + 3 * (2 * q) by ring, Nat.add_mul_mod_self_left]
            have h2 : (3 * k) % 3 = 0 := Nat.mul_mod_right 3 k
            rw [hk] at h1
            linarith
        · refine ⟨⟨by linarith, by linarith⟩, coprime_six_of_not_dvd ?_ ?_⟩
          · rintro ⟨k, hk⟩; have h1 : (6 * q + 5) % 2 = 1 := by rw [show 6 * q + 5 = 1 + 2 * (3 * q + 2) by ring, Nat.add_mul_mod_self_left]
            have h2 : (2 * k) % 2 = 0 := Nat.mul_mod_right 2 k
            rw [hk] at h1; linarith
          · rintro ⟨k, hk⟩; have h1 : (6 * q + 5) % 3 = 2 := by rw [show 6 * q + 5 = 2 + 3 * (2 * q + 1) by ring, Nat.add_mul_mod_self_left]
            have h2 : (3 * k) % 3 = 0 := Nat.mul_mod_right 3 k
            rw [hk] at h1; linarith
    have hdisj : Disjoint (C6 (6 * q)) {6 * q + 1, 6 * q + 5} := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have hle := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx1).1).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx2
      rcases hx2 with rfl | rfl <;> linarith
    have hne : 6 * q + 1 ≠ 6 * q + 5 := by intro h; linarith
    rw [hsplit, Finset.card_union_of_disjoint hdisj, ih, Finset.card_pair hne]
    ring

private lemma card_C6_approx (X : ℕ) :
    |((C6 X).card : ℝ) - (X : ℝ) / 3| ≤ 2 := by
  let q := X / 6
  have hlo : 6 * q ≤ X := Nat.mul_div_le X 6
  have hhi : X ≤ 6 * (q + 1) := by
    have hdiv : 6 * q + X % 6 = X := Nat.div_add_mod X 6
    have hmod : X % 6 < 6 := Nat.mod_lt X (by norm_num)
    linarith
  have hmono : ∀ {a b : ℕ}, a ≤ b → (C6 a).card ≤ (C6 b).card := fun hab =>
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hab))
  have hc_lo : 2 * q ≤ (C6 X).card := by
    rw [← card_C6_six_mul q]
    exact hmono hlo
  have hc_hi : (C6 X).card ≤ 2 * (q + 1) := by
    rw [← card_C6_six_mul (q + 1)]
    exact hmono hhi
  have hloR : (6 : ℝ) * (q : ℝ) ≤ (X : ℝ) := by exact_mod_cast hlo
  have hhiR : (X : ℝ) ≤ (6 : ℝ) * ((q : ℝ) + 1) := by exact_mod_cast hhi
  have hcloR : (2 : ℝ) * (q : ℝ) ≤ ((C6 X).card : ℝ) := by exact_mod_cast hc_lo
  have hchiR : ((C6 X).card : ℝ) ≤ (2 : ℝ) * ((q : ℝ) + 1) := by exact_mod_cast hc_hi
  rw [abs_le]
  constructor <;> linarith

private lemma pow_four_le_const_mul_two_pow : ∀ k : ℕ, (k + 1) ^ 4 ≤ 256 * 2 ^ k := by
  intro k
  induction k with
  | zero => norm_num
  | succ k ih =>
    by_cases hk : k < 5
    · match k, hk with
      | 0, _ => norm_num
      | 1, _ => norm_num
      | 2, _ => norm_num
      | 3, _ => norm_num
      | 4, _ => norm_num
    · have hk5 : 5 ≤ k := Nat.le_of_not_lt hk
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk5
      have hstep : (n + 5 + 1 + 1) ^ 4 ≤ 2 * (n + 5 + 1) ^ 4 := by
        have hdiff :
            (n + 5 + 1 + 1) ^ 4 + (n ^ 4 + 20 * n ^ 3 + 138 * n ^ 2 + 356 * n + 191) =
              2 * (n + 5 + 1) ^ 4 := by ring
        exact Nat.le_of_add_right_le (le_of_eq hdiff)
      calc
        (n + 5 + 1 + 1) ^ 4 ≤ 2 * (n + 5 + 1) ^ 4 := hstep
        _ ≤ 2 * (256 * 2 ^ (n + 5)) := Nat.mul_le_mul_left 2 ih
        _ = 256 * 2 ^ (n + 5 + 1) := by rw [pow_succ]; ring

private lemma g_le_log_sq (M : ℕ) : g M ≤ (Nat.log 2 M + 1) ^ 2 := by
  classical
  obtain ⟨T, hTsub, _, hTcard⟩ := exists_g_maximizer M
  rw [← hTcard]
  let B := Finset.range (Nat.log 2 M + 1) ×ˢ Finset.range (Nat.log 2 M + 1)
  have hsub : T ⊆ B.image (fun p => 2 ^ p.1 * 3 ^ p.2) := by
    intro s hs
    have hsm := hTsub hs
    simp only [smoothFinset, Finset.mem_filter, Finset.mem_Icc] at hsm
    rcases hsm with ⟨⟨_, hsM⟩, a, b, rfl⟩
    refine Finset.mem_image.mpr ⟨(a, b), ?_, rfl⟩
    simp only [B, Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff]
    have hMpos : M ≠ 0 := by
      have h1 : 1 ≤ 2 ^ a * 3 ^ b := Nat.mul_pos (Nat.pow_pos (by norm_num)) (Nat.pow_pos (by norm_num))
      linarith
    have ha_le : 2 ^ a ≤ M := le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by norm_num))) hsM
    have hb_le : 2 ^ b ≤ M := by
      have h23 : 2 ^ b ≤ 3 ^ b := Nat.pow_le_pow_left (by norm_num) b
      exact le_trans h23 (le_trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by norm_num))) hsM)
    exact ⟨(Nat.le_log_of_pow_le (by norm_num) ha_le), (Nat.le_log_of_pow_le (by norm_num) hb_le)⟩
  calc
    T.card ≤ (B.image (fun p => 2 ^ p.1 * 3 ^ p.2)).card := Finset.card_le_card hsub
    _ ≤ B.card := Finset.card_image_le
    _ = (Nat.log 2 M + 1) ^ 2 := by simp [B, sq]

private lemma g_le_sixteen_sqrt (M : ℕ) : (g M : ℝ) ≤ 16 * Real.sqrt (M : ℝ) := by
  cases M with
  | zero =>
    rw [g_zero]
    simp
  | succ m =>
    set M := m + 1
    have h1 : g M ^ 2 ≤ 256 * M := by
      have hlog := g_le_log_sq M
      have h2pow : 2 ^ Nat.log 2 M ≤ M := Nat.pow_log_le_self 2 (Nat.succ_ne_zero m)
      calc
        g M ^ 2 ≤ ((Nat.log 2 M + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left hlog 2
        _ = (Nat.log 2 M + 1) ^ 4 := by ring
        _ ≤ 256 * 2 ^ Nat.log 2 M := pow_four_le_const_mul_two_pow (Nat.log 2 M)
        _ ≤ 256 * M := Nat.mul_le_mul_left 256 h2pow
    have hsq : (g M : ℝ) ^ 2 ≤ (16 * Real.sqrt (M : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg M)]
      have hR : (g M : ℝ) ^ 2 ≤ 256 * (M : ℝ) := by exact_mod_cast h1
      linarith
    nlinarith [Nat.cast_nonneg (α := ℝ) (g M), Real.sqrt_nonneg (M : ℝ)]

private noncomputable def partialSeries (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 N, (dg k : ℝ) / (k : ℝ)

private lemma partialSeries_mono : Monotone partialSeries := by
  intro a b hab
  unfold partialSeries
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hab) ?_
  intro k _ _
  positivity

private lemma partialSeries_sbp (N : ℕ) (hN : 1 ≤ N) :
    partialSeries N =
      (g N : ℝ) / (N : ℝ) +
        ∑ k ∈ Finset.Ico 1 N, (g k : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) := by
  induction N with
  | zero => exact False.elim (Nat.not_succ_le_zero 0 hN)
  | succ m ih =>
    cases m with
    | zero =>
      unfold partialSeries dg
      simp [g_zero]
    | succ m' =>
      set M := m' + 1
      have hM : 1 ≤ M := Nat.succ_pos m'
      have hnotIcc : M + 1 ∉ Finset.Icc 1 M := by simp
      have hnotIco : M ∉ Finset.Ico 1 M := by simp
      unfold partialSeries at ih ⊢
      rw [Icc_one_succ, Finset.sum_insert hnotIcc, ih hM, Ico_one_succ hM, Finset.sum_insert hnotIco]
      have hdg : (dg (M + 1) : ℝ) = (g (M + 1) : ℝ) - (g M : ℝ) := by
        unfold dg
        rw [Nat.add_sub_cancel, Nat.cast_sub (g_mono (Nat.le_succ M))]
      rw [hdg]
      have hMne : (M : ℝ) ≠ 0 := by exact_mod_cast Nat.pos_iff_ne_zero.mp hM
      have hM1ne : ((M + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero M
      push_cast at hM1ne ⊢
      field_simp [hMne, hM1ne]
      ring

private lemma inv_sqrt_mul_succ_le (k : ℕ) (hk : 1 ≤ k) :
    (1 : ℝ) / (Real.sqrt (k : ℝ) * ((k : ℝ) + 1)) ≤
      2 * (1 / Real.sqrt (k : ℝ) - 1 / Real.sqrt ((k + 1 : ℕ) : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  have hsk : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  have hsk1 : 0 < Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hk1_pos
  have hsqk : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt (le_of_lt hk_pos)
  have hsqk1 : Real.sqrt ((k + 1 : ℕ) : ℝ) ^ 2 = (k : ℝ) + 1 := by
    rw [Real.sq_sqrt (le_of_lt hk1_pos)]; push_cast; rfl
  have hprod_le : Real.sqrt (k : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ) ≤ (k : ℝ) + 1 := by
    have hsq : (Real.sqrt (k : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ)) ^ 2 ≤ ((k : ℝ) + 1) ^ 2 := by
      rw [mul_pow, hsqk, hsqk1]
      nlinarith
    nlinarith
  have hdiff_id :
      (1 / Real.sqrt (k : ℝ) - 1 / Real.sqrt ((k + 1 : ℕ) : ℝ)) *
          (Real.sqrt (k : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ) *
            (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ))) = 1 := by
    have hne1 : Real.sqrt (k : ℝ) ≠ 0 := ne_of_gt hsk
    have hne2 : Real.sqrt ((k + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hsk1
    field_simp [hne1, hne2]
    nlinarith
  have hden_le :
      Real.sqrt (k : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ) *
        (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ))
      ≤ 2 * (Real.sqrt (k : ℝ) * ((k : ℝ) + 1)) := by
    nlinarith [hsqk1, hprod_le, hsk]
  have hpos_A : 0 < Real.sqrt (k : ℝ) * ((k : ℝ) + 1) := by positivity
  have hpos_B : 0 < Real.sqrt (k : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ) *
      (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ)) := by positivity
  have h1 : 1 / (Real.sqrt (k : ℝ) * ((k : ℝ) + 1)) ≤
      2 / (Real.sqrt (k : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ) *
        (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ))) := by
    rw [div_le_div_iff₀ hpos_A hpos_B]
    linarith
  have h2 : 1 / Real.sqrt (k : ℝ) - 1 / Real.sqrt ((k + 1 : ℕ) : ℝ) =
      1 / (Real.sqrt (k : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ) *
        (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ))) := by
    rw [eq_div_iff (ne_of_gt hpos_B)]
    exact hdiff_id
  rw [h2, mul_one_div]
  exact h1

private lemma sum_telescope_inv_sqrt (N : ℕ) (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Ico 1 N, (1 / Real.sqrt (k : ℝ) - 1 / Real.sqrt ((k + 1 : ℕ) : ℝ)) =
      1 - 1 / Real.sqrt (N : ℝ) := by
  induction N with
  | zero => exact False.elim (Nat.not_succ_le_zero 0 hN)
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m' =>
      set M := m' + 1
      have hM : 1 ≤ M := Nat.succ_pos m'
      have hnot : M ∉ Finset.Ico 1 M := by simp
      rw [Ico_one_succ hM, Finset.sum_insert hnot, ih hM]
      ring

private lemma partialSeries_le_48 (N : ℕ) : partialSeries N ≤ 48 := by
  cases N with
  | zero =>
    unfold partialSeries
    have h0 : Finset.Icc 1 0 = ∅ := rfl
    rw [h0, Finset.sum_empty]
    norm_num
  | succ m =>
    set N := m + 1
    have hN : 1 ≤ N := Nat.succ_pos m
    rw [partialSeries_sbp N hN]
    have h1 : (g N : ℝ) / (N : ℝ) ≤ 16 := by
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hsqrt_le : Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
        have hsq : Real.sqrt (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by
          rw [Real.sq_sqrt (le_of_lt hNpos)]
          nlinarith
        nlinarith [Real.sqrt_nonneg (N : ℝ)]
      rw [div_le_iff₀ hNpos]
      linarith [g_le_sixteen_sqrt N]
    have h2 : ∑ k ∈ Finset.Ico 1 N, (g k : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) ≤ 32 := by
      calc
        ∑ k ∈ Finset.Ico 1 N, (g k : ℝ) / ((k : ℝ) * ((k : ℝ) + 1))
            ≤ ∑ k ∈ Finset.Ico 1 N, 16 * (1 / (Real.sqrt (k : ℝ) * ((k : ℝ) + 1))) := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
              have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
              have hsk : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hkpos
              have hden : 0 < (k : ℝ) * ((k : ℝ) + 1) := by positivity
              have hg := g_le_sixteen_sqrt k
              have hrew : (16 * Real.sqrt (k : ℝ)) / ((k : ℝ) * ((k : ℝ) + 1)) =
                  16 * (1 / (Real.sqrt (k : ℝ) * ((k : ℝ) + 1))) := by
                have hsqk : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) :=
                  Real.mul_self_sqrt (le_of_lt hkpos)
                rw [mul_one_div, div_eq_div_iff (ne_of_gt hden) (by positivity)]
                calc
                  16 * Real.sqrt (k : ℝ) * (Real.sqrt (k : ℝ) * ((k : ℝ) + 1))
                      = 16 * (Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ)) * ((k : ℝ) + 1) := by ring
                  _ = 16 * ((k : ℝ) * ((k : ℝ) + 1)) := by rw [hsqk]; ring
              rw [← hrew]
              exact div_le_div_of_nonneg_right hg (le_of_lt hden)
        _ ≤ ∑ k ∈ Finset.Ico 1 N, 32 * (1 / Real.sqrt (k : ℝ) - 1 / Real.sqrt ((k + 1 : ℕ) : ℝ)) := by
              refine Finset.sum_le_sum fun k hk => ?_
              have h := inv_sqrt_mul_succ_le k (Finset.mem_Ico.mp hk).1
              linarith
        _ = 32 * (1 - 1 / Real.sqrt (N : ℝ)) := by
              rw [← Finset.mul_sum, sum_telescope_inv_sqrt N hN]
        _ ≤ 32 := by
              have hnn : 0 ≤ 1 / Real.sqrt (N : ℝ) := by positivity
              linarith
    linarith

private lemma abs_ratio_sub_third_partialSeries_le (N : ℕ) (hN : 1 ≤ N) :
    |(F N / N : ℝ) - (1 / 3) * partialSeries N| ≤ 48 / Real.sqrt (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  have hF : (F N : ℝ) = ∑ k ∈ Finset.Icc 1 N, (dg k : ℝ) * ((C6 (N / k)).card : ℝ) := by
    rw [F_eq_sum_dg_C6]
    push_cast
    rfl
  have hdiff :
      (F N : ℝ) - ((N : ℝ) / 3) * partialSeries N =
        ∑ k ∈ Finset.Icc 1 N, (dg k : ℝ) * (((C6 (N / k)).card : ℝ) - (N : ℝ) / (3 * (k : ℝ))) := by
    rw [hF, partialSeries, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hterm : ∀ k ∈ Finset.Icc 1 N,
      |(dg k : ℝ) * (((C6 (N / k)).card : ℝ) - (N : ℝ) / (3 * (k : ℝ)))| ≤ 3 * (dg k : ℝ) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have h1 := card_C6_approx (N / k)
    have hdiv_lo : (N : ℝ) / (k : ℝ) - 1 ≤ ((N / k : ℕ) : ℝ) := by
      have hnat : N < (N / k) * k + k := by
        have := Nat.div_add_mod N k
        have hmod : N % k < k := Nat.mod_lt N hk1
        linarith
      have hR : (N : ℝ) ≤ ((N / k : ℕ) : ℝ) * (k : ℝ) + (k : ℝ) := by
        exact_mod_cast Nat.le_of_lt hnat
      have hdiv : (N : ℝ) / (k : ℝ) ≤ ((N / k : ℕ) : ℝ) + 1 := by
        rw [div_le_iff₀ hkpos]; linarith
      linarith
    have hdiv_hi : ((N / k : ℕ) : ℝ) ≤ (N : ℝ) / (k : ℝ) := by
      rw [le_div_iff₀ hkpos]
      exact_mod_cast Nat.div_mul_le_self N k
    have h2 : |((C6 (N / k)).card : ℝ) - (N : ℝ) / (3 * (k : ℝ))| ≤ 3 := by
      rw [abs_le] at h1 ⊢
      have hdiv3 : (N : ℝ) / (3 * (k : ℝ)) = ((N : ℝ) / (k : ℝ)) / 3 := by ring
      rw [hdiv3]
      constructor <;> linarith
    nlinarith [Nat.cast_nonneg (α := ℝ) (dg k)]
  have hsum_abs : |(F N : ℝ) - ((N : ℝ) / 3) * partialSeries N| ≤ 3 * (g N : ℝ) := by
    rw [hdiff]
    calc
      |∑ k ∈ Finset.Icc 1 N, (dg k : ℝ) * (((C6 (N / k)).card : ℝ) - (N : ℝ) / (3 * (k : ℝ)))|
          ≤ ∑ k ∈ Finset.Icc 1 N,
              |(dg k : ℝ) * (((C6 (N / k)).card : ℝ) - (N : ℝ) / (3 * (k : ℝ)))| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 N, 3 * (dg k : ℝ) := Finset.sum_le_sum hterm
      _ = 3 * (g N : ℝ) := by
        rw [← Finset.mul_sum, ← Nat.cast_sum, sum_dg_eq_g]
  have hrew : (F N / N : ℝ) - (1 / 3) * partialSeries N =
      ((F N : ℝ) - ((N : ℝ) / 3) * partialSeries N) / (N : ℝ) := by
    have hne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
    field_simp [hne]
  rw [hrew, abs_div, abs_of_pos hNpos]
  calc
    |(F N : ℝ) - ((N : ℝ) / 3) * partialSeries N| / (N : ℝ)
        ≤ (3 * (g N : ℝ)) / (N : ℝ) := div_le_div_of_nonneg_right hsum_abs (le_of_lt hNpos)
    _ ≤ (3 * (16 * Real.sqrt (N : ℝ))) / (N : ℝ) :=
      div_le_div_of_nonneg_right (by linarith [g_le_sixteen_sqrt N]) (le_of_lt hNpos)
    _ = 48 / Real.sqrt (N : ℝ) := by
      have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) :=
        Real.mul_self_sqrt (le_of_lt hNpos)
      rw [div_eq_div_iff (ne_of_gt hNpos) (ne_of_gt hsqrt_pos)]
      calc
        3 * (16 * Real.sqrt (N : ℝ)) * Real.sqrt (N : ℝ)
            = 48 * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) := by ring
        _ = 48 * (N : ℝ) := by rw [hsq]

end SmoothDecomposition

/-- The limit $F(N)/N$ as $N \to \infty$ exists. (proved by Graham, Spencer, and Witsenhausen) -/
theorem erdos_168.variants.limit_exists :
    ∃ x, Filter.Tendsto (fun N => (F N / N : ℝ)) Filter.atTop (𝓝 x) := by
  have hbdd : BddAbove (Set.range partialSeries) :=
    ⟨48, by rintro _ ⟨N, rfl⟩; exact partialSeries_le_48 N⟩
  let L : ℝ := ⨆ N, partialSeries N
  have hL : Filter.Tendsto partialSeries Filter.atTop (𝓝 L) :=
    tendsto_atTop_ciSup partialSeries_mono hbdd
  have hL3 : Filter.Tendsto (fun N => (1 / 3 : ℝ) * partialSeries N) Filter.atTop (𝓝 ((1 / 3 : ℝ) * L)) :=
    hL.const_mul (1 / 3 : ℝ)
  refine ⟨(1 / 3 : ℝ) * L, ?_⟩
  rw [Metric.tendsto_atTop] at hL3 ⊢
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hL3 (ε / 2) (half_pos hε)
  let N₂ : ℕ := max 1 (Nat.ceil ((96 / ε) ^ 2) + 1)
  refine ⟨max N₁ N₂, fun N hN => ?_⟩
  have h1 : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have h2 : N₂ ≤ N := le_trans (le_max_right _ _) hN
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) h2
  have hdist1 : |(1 / 3 : ℝ) * partialSeries N - (1 / 3 : ℝ) * L| < ε / 2 := by
    simpa only [Real.dist_eq] using hN₁ N h1
  have hdist2 : |(F N / N : ℝ) - (1 / 3 : ℝ) * partialSeries N| < ε / 2 := by
    have hle := abs_ratio_sub_third_partialSeries_le N hN1
    have hgt : (96 / ε) ^ 2 < (N : ℝ) := by
      have hceil : (96 / ε) ^ 2 ≤ (Nat.ceil ((96 / ε) ^ 2) : ℝ) := Nat.le_ceil _
      have hlt : (Nat.ceil ((96 / ε) ^ 2) : ℝ) < (N₂ : ℝ) := by
        have hnat : Nat.ceil ((96 / ε) ^ 2) < N₂ :=
          Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
        exact_mod_cast hnat
      have hN2R : (N₂ : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2
      linarith
    have hsqrt_gt : 96 / ε < Real.sqrt (N : ℝ) := by
      have hpos : 0 < 96 / ε := div_pos (by norm_num) hε
      have hsq : (96 / ε) ^ 2 < Real.sqrt (N : ℝ) ^ 2 := by
        rwa [Real.sq_sqrt (Nat.cast_nonneg N)]
      nlinarith [Real.sqrt_nonneg (N : ℝ)]
    have hlt_eps : 48 / Real.sqrt (N : ℝ) < ε / 2 := by
      have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hN1)
      rw [div_lt_div_iff₀ hsqrt_pos (by norm_num)]
      have hmul := (div_lt_iff₀ hε).mp hsqrt_gt
      linarith
    exact lt_of_le_of_lt hle hlt_eps
  rw [Real.dist_eq]
  have htri := abs_add_le ((F N / N : ℝ) - (1 / 3 : ℝ) * partialSeries N)
    ((1 / 3 : ℝ) * partialSeries N - (1 / 3 : ℝ) * L)
  have heq : ((F N / N : ℝ) - (1 / 3 : ℝ) * partialSeries N) +
      ((1 / 3 : ℝ) * partialSeries N - (1 / 3 : ℝ) * L) =
      (F N / N : ℝ) - (1 / 3 : ℝ) * L := by ring
  rw [heq] at htri
  linarith

end Erdos168

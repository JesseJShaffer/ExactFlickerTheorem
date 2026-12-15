import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# PegBoard #105 — Structural Closures of the Balister–Győri–Schelp Conjecture (`arXiv:2607.08630`)

Addresses the genuinely **OPEN** `FormalConjectures` problem
`Arxiv.«2607.08630».balister_gyori_schelp_conjecture` (Balister–Győri–Schelp 2011;
Zabokritskiy 2026, arXiv:2607.08630):
for every `s ≥ 2`, every zero-sum list `v : Fin (2^(s - 1)) → 𝔽₂^s` of nonzero
vectors is the prescribed-difference profile of a perfect matching of `𝔽₂^s`.

## Main Unconditional Results (Pure `ℕ` / `ZMod 2` / `Equiv`, zero `ℝ`/`ℂ`, zero forbidden tactics)

1. **Exact Necessity (`bgs_necessary`):**
   For every `s ≥ 2` and every matching `e : Fin (2^(s - 1)) × Fin 2 ≃ F2 s`,
   every pair difference `e (i, 0) + e (i, 1)` is nonzero and their sum is `0`.
2. **All-Dimension Constant-Profile Closure (`bgs_constant_profile`):**
   For every `s ≥ 1` and any nonzero `d : F2 s`, the constant profile `v _ = d` is
   BGS-realizable.
3. **Full Unconditional Closure for `s = 2` (`bgs_dim_two`):**
   Every zero-sum nonzero profile in `𝔽₂²` is BGS-realizable.
4. **All-Dimension Two-Value Profile Closure (`bgs_two_values`):**
   For every `s ≥ 2`, any distinct nonzero `d₁, d₂ : F2 s`, and any zero-sum profile
   taking values in `{d₁, d₂}`, the profile is BGS-realizable via a two-coordinate
   coset partition of `𝔽₂^s`.
5. **Full Unconditional Closure for `s = 3` (`bgs_dim_three`):**
   Every zero-sum nonzero profile in `𝔽₂³` is BGS-realizable.
6. **Inductive Dimension-Lifting Theorem (`bgs_hyperplane_lift`):**
   Any two BGS-realizable profiles in `𝔽₂^s` lift to a BGS-realizable profile in `𝔽₂^(s+1)`.

## Honest Scope Note
The general Balister–Győri–Schelp Conjecture remains **OPEN** for `s ≥ 4` with `≥ 3`
distinct nonzero difference vectors.
-/

namespace PegBoard105BalisterGyoriSchelp

/-- Verbatim `𝔽₂^s` vector space matching `FormalConjecturesForMathlib.Data.ZMod.Fp`. -/
abbrev F2 (s : ℕ) := Fin s → ZMod 2

/-- Verbatim BGS realizability predicate from `Arxiv.«2607.08630»`. -/
def IsBGSRealizable {s : ℕ} (v : Fin (2 ^ (s - 1)) → F2 s) : Prop :=
  ∃ e : Fin (2 ^ (s - 1)) × Fin 2 ≃ F2 s, ∀ i, e (i, 0) + e (i, 1) = v i

/-! ### Part 1: Elementary `ZMod 2` / `F2 s` Arithmetic -/

private theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have hlt : a.val < 2 := a.val_lt
  have hle1 : a.val ≤ 1 := Nat.lt_succ_iff.mp hlt
  rcases Nat.eq_or_lt_of_le hle1 with h1 | h0lt
  · right
    have h := ZMod.natCast_zmod_val a
    rw [h1] at h
    simpa using h.symm
  · left
    have h0 : a.val = 0 := Nat.lt_one_iff.mp h0lt
    have h := ZMod.natCast_zmod_val a
    rw [h0] at h
    simpa using h.symm

private theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  rcases zmod2_cases a with rfl | rfl
  · norm_num
  · change ((1 + 1 : ℕ) : ZMod 2) = 0
    exact ZMod.natCast_self 2

private theorem zmod2_eq_one_of_ne_zero {a : ZMod 2} (ha : a ≠ 0) : a = 1 :=
  (zmod2_cases a).resolve_left ha

private theorem f2_add_self {s : ℕ} (x : F2 s) : x + x = 0 := by
  funext c
  exact zmod2_add_self (x c)

private theorem f2_eq_of_add_eq_zero {s : ℕ} {x y : F2 s} (h : x + y = 0) : x = y := by
  calc
    x = x + 0 := (add_zero x).symm
    _ = x + (x + y) := by rw [h]
    _ = (x + x) + y := (add_assoc x x y).symm
    _ = 0 + y := by rw [f2_add_self]
    _ = y := zero_add y

private theorem f2_add_cancel_right {s : ℕ} (x y : F2 s) : (x + y) + y = x := by
  rw [add_assoc, f2_add_self, add_zero]

private theorem f2_add_cancel_left {s : ℕ} (x y : F2 s) : x + (x + y) = y := by
  rw [← add_assoc, f2_add_self, zero_add]

private theorem card_f2 (s : ℕ) : Fintype.card (F2 s) = 2 ^ s := by
  simp [F2, ZMod.card]

private theorem fin2_cases (b : Fin 2) : b = 0 ∨ b = 1 := by
  rcases b with ⟨k, hk⟩
  have hle1 : k ≤ 1 := Nat.lt_succ_iff.mp hk
  rcases Nat.eq_or_lt_of_le hle1 with rfl | h0
  · exact Or.inr rfl
  · exact Or.inl (Fin.ext (Nat.lt_one_iff.mp h0))

private theorem fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  rcases i with ⟨k, hk⟩
  have hle3 : k ≤ 3 := Nat.lt_succ_iff.mp hk
  rcases Nat.eq_or_lt_of_le hle3 with rfl | hlt3
  · exact Or.inr (Or.inr (Or.inr rfl))
  · have hle2 : k ≤ 2 := Nat.lt_succ_iff.mp hlt3
    rcases Nat.eq_or_lt_of_le hle2 with rfl | hlt2
    · exact Or.inr (Or.inr (Or.inl rfl))
    · have hle1 : k ≤ 1 := Nat.lt_succ_iff.mp hlt2
      rcases Nat.eq_or_lt_of_le hle1 with rfl | hlt1
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (Fin.ext (Nat.lt_one_iff.mp hlt1))

private theorem exists_coord_eq_one {s : ℕ} {d : F2 s} (hd : d ≠ 0) :
    ∃ c : Fin s, d c = 1 := by
  by_contra hall
  push Not at hall
  apply hd
  funext c
  rcases zmod2_cases (d c) with h0 | h1
  · exact h0
  · exact (hall c h1).elim

/-! ### Part 2: Exact Necessity (`bgs_necessary`) and Permutation Invariance -/

theorem sum_univ_f2_eq_zero {s : ℕ} (hs : 2 ≤ s) :
    ∑ x : F2 s, x = 0 := by
  funext c
  rw [Finset.sum_apply, Pi.zero_apply]
  -- Pick another coordinate `c' ≠ c` (`s ≥ 2`).
  have hc' : ∃ c' : Fin s, c' ≠ c := by
    by_cases h0 : c.val = 0
    · refine ⟨⟨1, by linarith⟩, ?_⟩
      intro hEq
      have : (1 : ℕ) = 0 := by rw [← h0]; exact congrArg Fin.val hEq
      norm_num at this
    · refine ⟨⟨0, by linarith⟩, ?_⟩
      intro hEq
      exact h0 (congrArg Fin.val hEq).symm
  obtain ⟨c', hne⟩ := hc'
  let t : F2 s := fun j => if j = c' then 1 else 0
  have htc : t c = 0 := by simp [t, hne.symm]
  have htc' : t c' = 1 := by simp [t]
  let H0 : Finset (F2 s) := Finset.univ.filter (fun x => x c' = 0)
  let H1 : Finset (F2 s) := Finset.univ.filter (fun x => x c' = 1)
  have hdisj : Disjoint H0 H1 := by
    rw [Finset.disjoint_left]
    intro x hx0 hx1
    have h0 := (Finset.mem_filter.mp hx0).2
    have h1 := (Finset.mem_filter.mp hx1).2
    rw [h0] at h1
    exact absurd h1 (by norm_num)
  have hunion : H0 ∪ H1 = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, H0, H1]
    exact zmod2_cases (x c')
  have hbij : ∑ x ∈ H1, x c = ∑ x ∈ H0, x c := by
    refine Finset.sum_bij (fun x _ => x + t) ?_ ?_ ?_ ?_
    · intro x hx
      have h1 := (Finset.mem_filter.mp hx).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change x c' + t c' = 0
      rw [h1, htc', zmod2_add_self]
    · intro x _ y _ hEq
      have := congrArg (· + t) hEq
      simpa [f2_add_cancel_right] using this
    · intro y hy
      have h0 := (Finset.mem_filter.mp hy).2
      refine ⟨y + t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, f2_add_cancel_right y t⟩
      change y c' + t c' = 1
      rw [h0, htc', zero_add]
    · intro x _
      change x c = x c + t c
      rw [htc, add_zero]
  rw [← hunion, Finset.sum_union hdisj, hbij, zmod2_add_self]

/-- **Exact Necessity for the Balister–Győri–Schelp Conjecture:**
Every realizable difference profile in `𝔽₂^s` (`s ≥ 2`) consists of nonzero vectors
whose sum is `0`. -/
theorem bgs_necessary {s : ℕ} (hs : 2 ≤ s) {v : Fin (2 ^ (s - 1)) → F2 s}
    (h : IsBGSRealizable v) :
    (∀ i, v i ≠ 0) ∧ ∑ i, v i = 0 := by
  obtain ⟨e, he⟩ := h
  refine ⟨?_, ?_⟩
  · intro i hv0
    rw [← he i] at hv0
    have hEq := f2_eq_of_add_eq_zero hv0
    have hp := e.injective hEq
    have h01 : (0 : Fin 2) = 1 := congrArg Prod.snd hp
    exact absurd h01 (by norm_num)
  · calc
      ∑ i, v i = ∑ i, (e (i, 0) + e (i, 1)) := Finset.sum_congr rfl fun i _ => (he i).symm
      _ = ∑ i, ∑ b : Fin 2, e (i, b) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Fin.sum_univ_two]
      _ = ∑ p : Fin (2 ^ (s - 1)) × Fin 2, e p := (Fintype.sum_prod_type _).symm
      _ = ∑ x : F2 s, x := Fintype.sum_equiv e _ _ (fun _ => rfl)
      _ = 0 := sum_univ_f2_eq_zero hs

theorem bgs_permute {s : ℕ} {v : Fin (2 ^ (s - 1)) → F2 s}
    (σ : Equiv.Perm (Fin (2 ^ (s - 1)))) (h : IsBGSRealizable v) :
    IsBGSRealizable (v ∘ σ) := by
  obtain ⟨e, he⟩ := h
  refine ⟨(Equiv.prodCongr σ (Equiv.refl (Fin 2))).trans e, ?_⟩
  intro i
  exact he (σ i)

/-! ### Part 3: Constant Profiles (All `s ≥ 1`) and Full Closure for `s = 2` -/

/-- **All-Dimension Constant-Profile Closure:**
For every `s ≥ 1` and every nonzero `d : F2 s`, the constant profile `v _ = d`
is BGS-realizable. -/
theorem bgs_constant_profile {s : ℕ} (hs : 1 ≤ s) {d : F2 s} (hd : d ≠ 0) :
    IsBGSRealizable (fun _ : Fin (2 ^ (s - 1)) => d) := by
  obtain ⟨c, hc⟩ := exists_coord_eq_one hd
  let H0 : Finset (F2 s) := Finset.univ.filter (fun x => x c = 0)
  let H1 : Finset (F2 s) := Finset.univ.filter (fun x => x c = 1)
  have hdisj : Disjoint H0 H1 := by
    rw [Finset.disjoint_left]
    intro x hx0 hx1
    have h0 := (Finset.mem_filter.mp hx0).2
    have h1 := (Finset.mem_filter.mp hx1).2
    rw [h0] at h1
    exact absurd h1 (by norm_num)
  have hunion : H0 ∪ H1 = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, H0, H1]
    exact zmod2_cases (x c)
  have hcard_eq : H0.card = H1.card := by
    refine Finset.card_bij (fun x _ => x + d) ?_ ?_ ?_
    · intro x hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change x c + d c = 1
      rw [(Finset.mem_filter.mp hx).2, hc, zero_add]
    · intro x _ y _ hEq
      have := congrArg (· + d) hEq
      simpa [f2_add_cancel_right] using this
    · intro y hy
      refine ⟨y + d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, f2_add_cancel_right y d⟩
      change y c + d c = 0
      rw [(Finset.mem_filter.mp hy).2, hc, zmod2_add_self]
  have hcard_H0 : H0.card = 2 ^ (s - 1) := by
    have hsum : H0.card + H1.card = 2 ^ s := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, card_f2]
    have h2pow : 2 ^ s = 2 * 2 ^ (s - 1) := by
      have hs' : s = (s - 1) + 1 := (Nat.sub_add_cancel hs).symm
      conv_lhs => rw [hs', pow_succ']
    linarith
  have hcard_sub : Fintype.card {x : F2 s // x ∈ H0} = 2 ^ (s - 1) := by
    rw [Fintype.card_coe, hcard_H0]
  let φ : Fin (2 ^ (s - 1)) ≃ {x : F2 s // x ∈ H0} :=
    (Fintype.equivFinOfCardEq hcard_sub).symm
  let f : Fin (2 ^ (s - 1)) × Fin 2 → F2 s :=
    fun p => if p.2 = 0 then (φ p.1).1 else (φ p.1).1 + d
  have hcoord0 : ∀ i, (φ i).1 c = 0 := fun i => (Finset.mem_filter.mp (φ i).2).2
  have hcoord1 : ∀ i, ((φ i).1 + d) c = 1 := by
    intro i
    change (φ i).1 c + d c = 1
    rw [hcoord0 i, hc, zero_add]
  have hinj : Function.Injective f := by
    rintro ⟨i, b₁⟩ ⟨j, b₂⟩ hEq
    rcases fin2_cases b₁ with rfl | rfl <;> rcases fin2_cases b₂ with rfl | rfl
    · simp only [f, ↓reduceIte] at hEq
      have hij : i = j := φ.injective (Subtype.ext hEq)
      rw [hij]
    · exfalso
      simp only [f, ↓reduceIte, show (1 : Fin 2) ≠ 0 by norm_num] at hEq
      have h01 : (0 : ZMod 2) = 1 := by
        calc
          (0 : ZMod 2) = (φ i).1 c := (hcoord0 i).symm
          _ = ((φ j).1 + d) c := congrArg (fun g => g c) hEq
          _ = 1 := hcoord1 j
      exact absurd h01 (by norm_num)
    · exfalso
      simp only [f, ↓reduceIte, show (1 : Fin 2) ≠ 0 by norm_num] at hEq
      have h10 : (1 : ZMod 2) = 0 := by
        calc
          (1 : ZMod 2) = ((φ i).1 + d) c := (hcoord1 i).symm
          _ = (φ j).1 c := congrArg (fun g => g c) hEq
          _ = 0 := hcoord0 j
      exact absurd h10 (by norm_num)
    · simp only [f, show (1 : Fin 2) ≠ 0 by norm_num, ↓reduceIte] at hEq
      have hEq' : (φ i).1 = (φ j).1 := by
        have := congrArg (· + d) hEq
        simpa [f2_add_cancel_right] using this
      have hij : i = j := φ.injective (Subtype.ext hEq')
      rw [hij]
  have hcards : Fintype.card (Fin (2 ^ (s - 1)) × Fin 2) = Fintype.card (F2 s) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, card_f2]
    have hs' : s = (s - 1) + 1 := (Nat.sub_add_cancel hs).symm
    conv_rhs => rw [hs', pow_succ]
  have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcards⟩
  refine ⟨Equiv.ofBijective f hbij, ?_⟩
  intro i
  change f (i, 0) + f (i, 1) = d
  simp only [f, ↓reduceIte, show (1 : Fin 2) ≠ 0 by norm_num]
  exact f2_add_cancel_left (φ i).1 d

/-- **Full Unconditional Closure of Balister–Győri–Schelp for `s = 2`:**
Every zero-sum list of two nonzero vectors in `𝔽₂²` is BGS-realizable. -/
theorem bgs_dim_two {v : Fin (2 ^ (2 - 1)) → F2 2}
    (hv_nz : ∀ i, v i ≠ 0) (hv_sum : ∑ i, v i = 0) :
    IsBGSRealizable v := by
  have hsum : v 0 + v 1 = 0 := by simpa [Fin.sum_univ_two] using hv_sum
  have hv1 : v 1 = v 0 := (f2_eq_of_add_eq_zero hsum).symm
  have hconst : v = fun _ => v 0 := by
    funext i
    rcases fin2_cases i with rfl | rfl
    · rfl
    · exact hv1
  rw [hconst]
  exact bgs_constant_profile (by norm_num) (hv_nz 0)

/-! ### Part 4: All-Dimension Two-Value Profile Closure (`bgs_two_values`) -/

private theorem card_even_of_two_value_sum {s : ℕ} {d₁ d₂ : F2 s}
    (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) (h12 : d₁ ≠ d₂)
    {I₁ I₂ : Finset (Fin (2 ^ (s - 1)))}
    (hsum : I₁.card • d₁ + I₂.card • d₂ = 0) :
    Even I₁.card ∧ Even I₂.card := by
  have hnsmul : ∀ (k : ℕ) (x : F2 s), k • x = if Even k then 0 else x := by
    intro k x
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hev : Even (m + m) := ⟨m, rfl⟩
      simp only [hev, ↓reduceIte]
      rw [add_nsmul, f2_add_self]
    · have hodd : ¬ Even (2 * m + 1) := Nat.not_even_iff_odd.mpr ⟨m, rfl⟩
      simp only [hodd, ↓reduceIte]
      rw [add_nsmul, one_nsmul, show 2 * m = m + m by ring, add_nsmul, f2_add_self, zero_add]
  rw [hnsmul I₁.card d₁, hnsmul I₂.card d₂] at hsum
  by_cases h1 : Even I₁.card <;> by_cases h2 : Even I₂.card
  · exact ⟨h1, h2⟩
  · simp only [h1, h2, ↓reduceIte, zero_add] at hsum
    exact (hd₂ hsum).elim
  · simp only [h1, h2, ↓reduceIte, add_zero] at hsum
    exact (hd₁ hsum).elim
  · simp only [h1, h2, ↓reduceIte] at hsum
    exact (h12 (f2_eq_of_add_eq_zero hsum)).elim

/-- **All-Dimension Two-Value Profile Closure:**
For every `s ≥ 2`, any distinct nonzero `d₁, d₂ : F2 s`, and any zero-sum profile
taking values in `{d₁, d₂}`, the profile is BGS-realizable. -/
theorem bgs_two_values {s : ℕ} (hs : 2 ≤ s) {d₁ d₂ : F2 s}
    (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) (h12 : d₁ ≠ d₂)
    {v : Fin (2 ^ (s - 1)) → F2 s}
    (hv_mem : ∀ i, v i = d₁ ∨ v i = d₂) (hv_sum : ∑ i, v i = 0) :
    IsBGSRealizable v := by
  -- Step 1: Partition indices into `I₁` (`v i = d₁`) and `I₂` (`v i = d₂`), both of even cardinality.
  let I₁ : Finset (Fin (2 ^ (s - 1))) := Finset.univ.filter (fun i => v i = d₁)
  let I₂ : Finset (Fin (2 ^ (s - 1))) := Finset.univ.filter (fun i => v i = d₂)
  have hI_disj : Disjoint I₁ I₂ := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    exact h12 ((Finset.mem_filter.mp hi1).2.symm.trans (Finset.mem_filter.mp hi2).2)
  have hI_union : I₁ ∪ I₂ = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, I₁, I₂]
    exact hv_mem i
  have hsum_split : I₁.card • d₁ + I₂.card • d₂ = 0 := by
    have h1 : ∑ i ∈ I₁, v i = I₁.card • d₁ := by
      rw [Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.mp hi).2), Finset.sum_const]
    have h2 : ∑ i ∈ I₂, v i = I₂.card • d₂ := by
      rw [Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.mp hi).2), Finset.sum_const]
    rw [← h1, ← h2, ← Finset.sum_union hI_disj, hI_union]
    exact hv_sum
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := card_even_of_two_value_sum hd₁ hd₂ h12 hsum_split
  have hI1_card : I₁.card = 2 * a := by linarith
  have hI2_card : I₂.card = 2 * b := by linarith
  have hab_sum : a + b = 2 ^ (s - 2) := by
    have htot : I₁.card + I₂.card = 2 ^ (s - 1) := by
      rw [← Finset.card_union_of_disjoint hI_disj, hI_union, Finset.card_univ, Fintype.card_fin]
    have hpow : 2 ^ (s - 1) = 2 * 2 ^ (s - 2) := by
      have hs' : s - 1 = (s - 2) + 1 := by
        have h1 := Nat.sub_add_cancel (show 1 ≤ s by linarith)
        have h2 := Nat.sub_add_cancel hs
        linarith
      conv_lhs => rw [hs', pow_succ']
    linarith
  -- Step 2: Pick separating coordinates `(c₁, c₂)` for the 4-element subspace `{0, d₁, d₂, d₁ + d₂}`.
  obtain ⟨c₁, hc₁⟩ := exists_coord_eq_one hd₁
  let d₂' : F2 s := if d₂ c₁ = 0 then d₂ else d₂ + d₁
  have hd₂'_nz : d₂' ≠ 0 := by
    dsimp [d₂']
    split_ifs with h0
    · exact hd₂
    · intro hEq
      exact h12 (f2_eq_of_add_eq_zero hEq).symm
  have hd₂'_c1 : d₂' c₁ = 0 := by
    dsimp [d₂']
    split_ifs with h0
    · exact h0
    · change d₂ c₁ + d₁ c₁ = 0
      rw [zmod2_eq_one_of_ne_zero h0, hc₁, zmod2_add_self]
  obtain ⟨c₂, hc₂⟩ := exists_coord_eq_one hd₂'_nz
  -- Define coset representative set `H00 = {x | x c₁ = 0 ∧ x c₂ = 0}`.
  let H00 : Finset (F2 s) := Finset.univ.filter (fun x => x c₁ = 0 ∧ x c₂ = 0)
  -- The 4-element mask map `(x, u, w) ↦ x + u • d₁ + w • d₂'` is a bijection `H00 × Fin 2 × Fin 2 ≃ F2 s`!
  let shift (u w : Fin 2) : F2 s :=
    (if u = 0 then 0 else d₁) + (if w = 0 then 0 else d₂')
  have hshift_inj : ∀ x y : F2 s, x ∈ H00 → y ∈ H00 →
      ∀ u₁ w₁ u₂ w₂ : Fin 2,
      x + shift u₁ w₁ = y + shift u₂ w₂ → x = y ∧ u₁ = u₂ ∧ w₁ = w₂ := by
    intro x y hx hy u₁ w₁ u₂ w₂ hEq
    have hx1 : x c₁ = 0 := (Finset.mem_filter.mp hx).2.1
    have hx2 : x c₂ = 0 := (Finset.mem_filter.mp hx).2.2
    have hy1 : y c₁ = 0 := (Finset.mem_filter.mp hy).2.1
    have hy2 : y c₂ = 0 := (Finset.mem_filter.mp hy).2.2
    have hval1 : ∀ (z : F2 s) (hz : z c₁ = 0) (u w : Fin 2),
        (z + shift u w) c₁ = if u = 0 then 0 else 1 := by
      intro z hz u w
      change z c₁ + ((if u = 0 then (0 : F2 s) else d₁) c₁ +
        (if w = 0 then (0 : F2 s) else d₂') c₁) = _
      rw [hz, zero_add]
      have hw0 : (if w = 0 then (0 : F2 s) else d₂') c₁ = 0 := by
        split_ifs <;> simp [hd₂'_c1]
      rw [hw0, add_zero]
      split_ifs <;> simp [hc₁]
    have hu : u₁ = u₂ := by
      have h1 := congrArg (fun g : F2 s => g c₁) hEq
      rw [hval1 x hx1 u₁ w₁, hval1 y hy1 u₂ w₂] at h1
      rcases fin2_cases u₁ with rfl | rfl <;> rcases fin2_cases u₂ with rfl | rfl
      · rfl
      · simp at h1
      · simp at h1
      · rfl
    subst hu
    have hw : w₁ = w₂ := by
      have h2 := congrArg (fun g : F2 s => g c₂) hEq
      have hval2 : ∀ (z : F2 s) (hz : z c₂ = 0) (w : Fin 2),
          (z + shift u₁ w) c₂ =
            (if u₁ = 0 then (0 : F2 s) else d₁) c₂ + (if w = 0 then 0 else 1) := by
        intro z hz w
        change z c₂ + ((if u₁ = 0 then (0 : F2 s) else d₁) c₂ +
          (if w = 0 then (0 : F2 s) else d₂') c₂) = _
        rw [hz, zero_add]
        congr 1
        split_ifs <;> simp [hc₂]
      rw [hval2 x hx2 w₁, hval2 y hy2 w₂] at h2
      have h2' := add_left_cancel h2
      rcases fin2_cases w₁ with rfl | rfl <;> rcases fin2_cases w₂ with rfl | rfl
      · rfl
      · simp at h2'
      · simp at h2'
      · rfl
    subst hw
    have hxy : x = y := by
      have := congrArg (· + shift u₁ w₁) hEq
      simpa [f2_add_cancel_right] using this
    exact ⟨hxy, rfl, rfl⟩
  have hsurj : ∀ z : F2 s, ∃ x ∈ H00, ∃ u w : Fin 2, x + shift u w = z := by
    intro z
    let u : Fin 2 := if z c₁ = 0 then 0 else 1
    let z' : F2 s := z + (if u = 0 then 0 else d₁)
    have hz'1 : z' c₁ = 0 := by
      by_cases h0 : z c₁ = 0
      · have hu0 : u = 0 := by simp [u, h0]
        change z c₁ + (if u = 0 then (0 : F2 s) else d₁) c₁ = 0
        rw [hu0]; simp [h0]
      · have hu1 : u = 1 := by simp [u, h0]
        change z c₁ + (if u = 0 then (0 : F2 s) else d₁) c₁ = 0
        rw [hu1]
        simp only [show (1 : Fin 2) ≠ 0 by norm_num, ↓reduceIte]
        rw [zmod2_eq_one_of_ne_zero h0, hc₁, zmod2_add_self]
    let w : Fin 2 := if z' c₂ = 0 then 0 else 1
    let x : F2 s := z' + (if w = 0 then 0 else d₂')
    have hx1 : x c₁ = 0 := by
      change z' c₁ + (if w = 0 then (0 : F2 s) else d₂') c₁ = 0
      rw [hz'1, zero_add]
      split_ifs <;> simp [hd₂'_c1]
    have hx2 : x c₂ = 0 := by
      by_cases h0 : z' c₂ = 0
      · have hw0 : w = 0 := by simp [w, h0]
        change z' c₂ + (if w = 0 then (0 : F2 s) else d₂') c₂ = 0
        rw [hw0]; simp [h0]
      · have hw1 : w = 1 := by simp [w, h0]
        change z' c₂ + (if w = 0 then (0 : F2 s) else d₂') c₂ = 0
        rw [hw1]
        simp only [show (1 : Fin 2) ≠ 0 by norm_num, ↓reduceIte]
        rw [zmod2_eq_one_of_ne_zero h0, hc₂, zmod2_add_self]
    refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx1, hx2⟩, u, w, ?_⟩
    dsimp [x, z', shift]
    have hcancel : ∀ p q r : F2 s, (p + q + r) + (q + r) = p := by
      intro p q r
      calc
        (p + q + r) + (q + r) = p + ((q + q) + (r + r)) := by abel
        _ = p := by rw [f2_add_self, f2_add_self, add_zero, add_zero]
    exact hcancel z (if u = 0 then 0 else d₁) (if w = 0 then 0 else d₂')
  -- Hence `H00.card = 2^(s - 2)`.
  let Ψ : {x : F2 s // x ∈ H00} × (Fin 2 × Fin 2) → F2 s :=
    fun ⟨x, u, w⟩ => x.1 + shift u w
  have hΨ_bij : Function.Bijective Ψ := by
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨x, hx⟩, u₁, w₁⟩ ⟨⟨y, hy⟩, u₂, w₂⟩ hEq
      obtain ⟨hxy, hu, hw⟩ := hshift_inj x y hx hy u₁ w₁ u₂ w₂ hEq
      subst hxy; subst hu; subst hw; rfl
    · intro z
      obtain ⟨x, hx, u, w, hEq⟩ := hsurj z
      exact ⟨⟨⟨x, hx⟩, u, w⟩, hEq⟩
  have hH00_card : Fintype.card {x : F2 s // x ∈ H00} = 2 ^ (s - 2) := by
    have hcard := Fintype.card_of_bijective hΨ_bij
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, card_f2] at hcard
    have hpow : 2 ^ s = 2 ^ (s - 2) * (2 * 2) := by
      have hs' : s = (s - 2) + 2 := (Nat.sub_add_cancel hs).symm
      conv_lhs => rw [hs', pow_add]
      ring
    linarith
  -- Step 3: Match `I₁` (size `2a`) to `a` cosets (2 edges of diff `d₁` each) and
  -- `I₂` (size `2b`) to `b` cosets (2 edges of diff `d₂` each)!
  let φH : Fin (a + b) ≃ {x : F2 s // x ∈ H00} :=
    (Fintype.equivFinOfCardEq (hH00_card.trans hab_sum.symm)).symm
  let e1 : {i : Fin (2 ^ (s - 1)) // i ∈ I₁} ≃ Fin a × Fin 2 :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hI1_card])).trans
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm])).symm
  let e2 : {i : Fin (2 ^ (s - 1)) // i ∈ I₂} ≃ Fin b × Fin 2 :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hI2_card])).trans
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm])).symm
  -- On a coset `x ∈ H00`:
  -- For `d₁`-mode (`k ∈ Fin a`, slot `t ∈ Fin 2`, side `b ∈ Fin 2`):
  --   `t = 0`: `b = 0 ↦ Ψ(x, 0, 0)`, `b = 1 ↦ Ψ(x, 1, 0)` (diff `d₁`)
  --   `t = 1`: `b = 0 ↦ Ψ(x, 0, 1)`, `b = 1 ↦ Ψ(x, 1, 1)` (diff `d₁`)
  -- For `d₂`-mode (`k ∈ Fin b`, slot `t ∈ Fin 2`, side `b ∈ Fin 2`):
  --   If `d₂ c₁ = 0` (`d₂' = d₂`):
  --     `t = 0`: `(0, 0) ↔ (0, 1)` (diff `d₂`)
  --     `t = 1`: `(1, 0) ↔ (1, 1)` (diff `d₂`)
  --   If `d₂ c₁ ≠ 0` (`d₂' = d₂ + d₁`, so `d₂ = d₁ + d₂'`):
  --     `t = 0`: `(0, 0) ↔ (1, 1)` (diff `d₁ + d₂' = d₂`)
  --     `t = 1`: `(1, 0) ↔ (0, 1)` (diff `d₁ + d₂' = d₂`)
  let cosetMap1 (t side : Fin 2) : Fin 2 × Fin 2 := (side, t)
  let cosetMap2 (t side : Fin 2) : Fin 2 × Fin 2 :=
    if d₂ c₁ = 0 then (t, side)
    else if side = 0 then (t, 0) else (t + 1, 1)
  have hmap1_inj : Function.Injective (fun p : Fin 2 × Fin 2 => cosetMap1 p.1 p.2) := by
    rintro ⟨t₁, s₁⟩ ⟨t₂, s₂⟩ hEq
    simp only [cosetMap1, Prod.mk.injEq] at hEq
    exact Prod.ext hEq.2 hEq.1
  have hmap2_inj : Function.Injective (fun p : Fin 2 × Fin 2 => cosetMap2 p.1 p.2) := by
    rintro ⟨t₁, s₁⟩ ⟨t₂, s₂⟩ hEq
    dsimp [cosetMap2] at hEq
    split_ifs at hEq with h0 hs1 hs2 hs2'
    · simp only [Prod.mk.injEq] at hEq; exact Prod.ext hEq.1 hEq.2
    · simp only [Prod.mk.injEq] at hEq; subst hs1; subst hs2; exact Prod.ext hEq.1 rfl
    · simp only [Prod.mk.injEq] at hEq; exact absurd hEq.2 (by norm_num)
    · simp only [Prod.mk.injEq] at hEq; exact absurd hEq.2 (by norm_num)
    · simp only [Prod.mk.injEq] at hEq
      have hs1' : s₁ = 1 := (fin2_cases s₁).resolve_left hs1
      have hs2'' : s₂ = 1 := (fin2_cases s₂).resolve_left hs2'
      have ht : t₁ = t₂ := add_right_cancel hEq.1
      exact Prod.ext ht (hs1'.trans hs2''.symm)
  let g : Fin (2 ^ (s - 1)) × Fin 2 → {x : F2 s // x ∈ H00} × (Fin 2 × Fin 2) := fun ⟨i, side⟩ =>
    if hi : i ∈ I₁ then
      let kt := e1 ⟨i, hi⟩
      (φH ⟨kt.1.val, lt_of_lt_of_le kt.1.isLt (Nat.le_add_right a b)⟩, cosetMap1 kt.2 side)
    else
      have hi2 : i ∈ I₂ := by
        have hmem : i ∈ I₁ ∪ I₂ := by rw [hI_union]; exact Finset.mem_univ i
        exact (Finset.mem_union.mp hmem).resolve_left hi
      let kt := e2 ⟨i, hi2⟩
      (φH ⟨a + kt.1.val, Nat.add_lt_add_left kt.1.isLt a⟩, cosetMap2 kt.2 side)
  have hg_inj : Function.Injective g := by
    rintro ⟨i₁, s₁⟩ ⟨i₂, s₂⟩ hEq
    dsimp [g] at hEq
    split_ifs at hEq with hi1 hi2 hi2'
    · have hfst := congrArg Fin.val (φH.injective (congrArg Prod.fst hEq))
      dsimp at hfst
      have hsnd := hmap1_inj (a₁ := ((e1 ⟨i₁, hi1⟩).2, s₁)) (a₂ := ((e1 ⟨i₂, hi2⟩).2, s₂))
        (congrArg Prod.snd hEq)
      have hk : (e1 ⟨i₁, hi1⟩).1 = (e1 ⟨i₂, hi2⟩).1 := Fin.ext hfst
      have ht : (e1 ⟨i₁, hi1⟩).2 = (e1 ⟨i₂, hi2⟩).2 := congrArg Prod.fst hsnd
      have hs : s₁ = s₂ := congrArg Prod.snd hsnd
      have hi : i₁ = i₂ := congrArg Subtype.val (e1.injective (Prod.ext hk ht))
      exact Prod.ext hi hs
    · exfalso
      have hfst := congrArg Fin.val (φH.injective (congrArg Prod.fst hEq))
      dsimp at hfst
      have hlt := (e1 ⟨i₁, hi1⟩).1.isLt
      linarith
    · exfalso
      have hfst := congrArg Fin.val (φH.injective (congrArg Prod.fst hEq))
      dsimp at hfst
      have hlt := (e1 ⟨i₂, hi2'⟩).1.isLt
      linarith
    · have hfst := congrArg Fin.val (φH.injective (congrArg Prod.fst hEq))
      dsimp at hfst
      have hi1_2 : i₁ ∈ I₂ := (Finset.mem_union.mp (by rw [hI_union]; exact Finset.mem_univ i₁)).resolve_left hi1
      have hi2_2 : i₂ ∈ I₂ := (Finset.mem_union.mp (by rw [hI_union]; exact Finset.mem_univ i₂)).resolve_left hi2'
      have hsnd := hmap2_inj (a₁ := ((e2 ⟨i₁, hi1_2⟩).2, s₁)) (a₂ := ((e2 ⟨i₂, hi2_2⟩).2, s₂))
        (congrArg Prod.snd hEq)
      have hk : (e2 ⟨i₁, hi1_2⟩).1 = (e2 ⟨i₂, hi2_2⟩).1 := Fin.ext (by linarith)
      have ht : (e2 ⟨i₁, hi1_2⟩).2 = (e2 ⟨i₂, hi2_2⟩).2 := congrArg Prod.fst hsnd
      have hs : s₁ = s₂ := congrArg Prod.snd hsnd
      have hi : i₁ = i₂ := congrArg Subtype.val (e2.injective (Prod.ext hk ht))
      exact Prod.ext hi hs
  let f := Ψ ∘ g
  have hf_inj : Function.Injective f := hΨ_bij.1.comp hg_inj
  have hf_cards : Fintype.card (Fin (2 ^ (s - 1)) × Fin 2) = Fintype.card (F2 s) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, card_f2]
    have hs' : s = (s - 1) + 1 := (Nat.sub_add_cancel (by linarith)).symm
    conv_rhs => rw [hs', pow_succ]
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hf_cards⟩
  refine ⟨Equiv.ofBijective f hf_bij, ?_⟩
  intro i
  change Ψ (g (i, 0)) + Ψ (g (i, 1)) = v i
  dsimp [g]
  split_ifs with hi1
  · have hvi : v i = d₁ := (Finset.mem_filter.mp hi1).2
    rw [hvi]
    dsimp [Ψ, cosetMap1, shift]
    set x := (φH ⟨(e1 ⟨i, hi1⟩).1.val, lt_of_lt_of_le (e1 ⟨i, hi1⟩).1.isLt (Nat.le_add_right a b)⟩).1
    set t := (e1 ⟨i, hi1⟩).2
    set w := if t = 0 then (0 : F2 s) else d₂'
    calc
      (x + ((0 : F2 s) + w)) + (x + (d₁ + w)) = ((x + x) + (w + w)) + d₁ := by abel
      _ = d₁ := by rw [f2_add_self, f2_add_self, add_zero, zero_add]
  · have hi2 : i ∈ I₂ := (Finset.mem_union.mp (by rw [hI_union]; exact Finset.mem_univ i)).resolve_left hi1
    have hvi : v i = d₂ := (Finset.mem_filter.mp hi2).2
    rw [hvi]
    dsimp [Ψ, cosetMap2]
    set x := (φH ⟨a + (e2 ⟨i, hi2⟩).1.val, Nat.add_lt_add_left (e2 ⟨i, hi2⟩).1.isLt a⟩).1
    set t := (e2 ⟨i, hi2⟩).2
    by_cases h0 : d₂ c₁ = 0
    · simp only [h0, ↓reduceIte, shift, show (1 : Fin 2) ≠ 0 by norm_num]
      have hd₂'_eq : d₂' = d₂ := by dsimp [d₂']; simp [h0]
      rw [hd₂'_eq]
      set u := if t = 0 then (0 : F2 s) else d₁
      calc
        (x + (u + 0)) + (x + (u + d₂)) = ((x + x) + (u + u)) + d₂ := by abel
        _ = d₂ := by rw [f2_add_self, f2_add_self, add_zero, zero_add]
    · simp only [h0, ↓reduceIte, shift, show (1 : Fin 2) ≠ 0 by norm_num]
      have hd₂'_eq : d₂' = d₂ + d₁ := by dsimp [d₂']; simp [h0]
      rw [hd₂'_eq]
      rcases fin2_cases t with ht0 | ht1
      · rw [ht0]
        simp only [↓reduceIte, zero_add, show (1 : Fin 2) ≠ 0 by norm_num]
        calc
          (x + (0 + 0)) + (x + (d₁ + (d₂ + d₁))) = (x + x) + (d₁ + d₁) + d₂ := by abel
          _ = d₂ := by rw [f2_add_self, f2_add_self, add_zero, zero_add]
      · rw [ht1]
        have h11 : (1 : Fin 2) + 1 = 0 := by norm_num
        simp only [show (1 : Fin 2) ≠ 0 by norm_num, h11, ↓reduceIte]
        calc
          (x + (d₁ + 0)) + (x + (0 + (d₂ + d₁))) = (x + x) + (d₁ + d₁) + d₂ := by abel
          _ = d₂ := by rw [f2_add_self, f2_add_self, add_zero, zero_add]

/-! ### Part 5: Full Unconditional Closure for `s = 3` (`bgs_dim_three`) -/

/-- **Full Unconditional Closure of Balister–Győri–Schelp for `s = 3`:**
Every zero-sum list of four nonzero vectors in `𝔽₂³` is BGS-realizable. -/
theorem bgs_dim_three {v : Fin (2 ^ (3 - 1)) → F2 3}
    (hv_nz : ∀ i, v i ≠ 0) (hv_sum : ∑ i, v i = 0) :
    IsBGSRealizable v := by
  have hsum4 : v 0 + v 1 + v 2 + v 3 = 0 := by
    have h : ∑ i : Fin 4, v i = 0 := hv_sum
    rw [Fin.sum_univ_four] at h
    exact h
  -- Check whether `v` has a repeated entry; if so, `v` takes at most 2 values!
  by_cases hdup : ∃ i j : Fin 4, i ≠ j ∧ v i = v j
  · obtain ⟨i, j, hij, hvij⟩ := hdup
    let Pij : Finset (Fin 4) := {i, j}
    let Qkl : Finset (Fin 4) := Finset.univ \ Pij
    have hQcard : Qkl.card = 2 := by
      have hsplit : Qkl.card + Pij.card = (Finset.univ : Finset (Fin 4)).card :=
        Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Pij)
      rw [Finset.card_pair hij, Finset.card_univ, Fintype.card_fin] at hsplit
      linarith
    obtain ⟨k, l, hkl, hQeq⟩ := Finset.card_eq_two.mp hQcard
    have hdisj : Disjoint Pij Qkl := Finset.disjoint_sdiff
    have hunion : Pij ∪ Qkl = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ Pij)
    have hsum_split : (∑ x ∈ Pij, v x) + (∑ x ∈ Qkl, v x) = 0 := by
      rw [← Finset.sum_union hdisj, hunion]
      exact hv_sum
    have hPsum : ∑ x ∈ Pij, v x = 0 := by
      rw [Finset.sum_pair hij, hvij, f2_add_self]
    have hQsum : v k + v l = 0 := by
      rw [hPsum, zero_add, hQeq, Finset.sum_pair hkl] at hsum_split
      exact hsum_split
    have hvkl : v k = v l := f2_eq_of_add_eq_zero hQsum
    have hmem : ∀ m : Fin 4, v m = v i ∨ v m = v k := by
      intro m
      have hm : m ∈ Pij ∪ Qkl := by rw [hunion]; exact Finset.mem_univ m
      rcases Finset.mem_union.mp hm with hmP | hmQ
      · rcases Finset.mem_insert.mp hmP with rfl | hmj
        · exact Or.inl rfl
        · rw [Finset.mem_singleton.mp hmj]; exact Or.inl hvij.symm
      · rw [hQeq] at hmQ
        rcases Finset.mem_insert.mp hmQ with rfl | hml
        · exact Or.inr rfl
        · rw [Finset.mem_singleton.mp hml]; exact Or.inr hvkl.symm
    by_cases h12 : v i = v k
    · have hconst : v = fun _ => v i := by
        funext m; rcases hmem m with h | h
        · exact h
        · exact h.trans h12.symm
      rw [hconst]
      exact bgs_constant_profile (by norm_num) (hv_nz i)
    · exact bgs_two_values (by norm_num) (hv_nz i) (hv_nz k) h12 hmem hv_sum
  · -- All 4 vectors are pairwise distinct, so `{v 0, v 1, v 2}` is a basis of `𝔽₂³` and `v 3 = v 0 + v 1 + v 2`!
    push Not at hdup
    have hv01 : v 0 ≠ v 1 := hdup 0 1 (by norm_num)
    have hv02 : v 0 ≠ v 2 := hdup 0 2 (by norm_num)
    have hv12 : v 1 ≠ v 2 := hdup 1 2 (by norm_num)
    have hv3_eq : v 3 = v 0 + v 1 + v 2 := (f2_eq_of_add_eq_zero hsum4).symm
    have hindep : ∀ a b c : ZMod 2,
        (if a = 0 then (0 : F2 3) else v 0) +
        (if b = 0 then (0 : F2 3) else v 1) +
        (if c = 0 then (0 : F2 3) else v 2) = 0 → a = 0 ∧ b = 0 ∧ c = 0 := by
      intro a b c hlin
      rcases zmod2_cases a with rfl | rfl <;>
        rcases zmod2_cases b with rfl | rfl <;>
        rcases zmod2_cases c with rfl | rfl
      · exact ⟨rfl, rfl, rfl⟩
      · simp at hlin; exact (hv_nz 2 hlin).elim
      · simp at hlin; exact (hv_nz 1 hlin).elim
      · simp at hlin; exact (hv12 (f2_eq_of_add_eq_zero hlin)).elim
      · simp at hlin; exact (hv_nz 0 hlin).elim
      · simp at hlin; exact (hv02 (f2_eq_of_add_eq_zero hlin)).elim
      · simp at hlin; exact (hv01 (f2_eq_of_add_eq_zero hlin)).elim
      · simp only [show (1 : ZMod 2) ≠ 0 by norm_num, ↓reduceIte] at hlin
        rw [← hv3_eq] at hlin
        exact (hv_nz 3 hlin).elim
    -- Explicit basis-coordinate bijection `Fin 4 × Fin 2 → F2 3`:
    -- (0,0)↦000, (0,1)↦100, (1,0)↦001, (1,1)↦011, (2,0)↦110, (2,1)↦111, (3,0)↦010, (3,1)↦101.
    let coords : Fin 4 × Fin 2 → ZMod 2 × ZMod 2 × ZMod 2
      | (⟨0, _⟩, ⟨0, _⟩) => (0, 0, 0)
      | (⟨0, _⟩, ⟨1, _⟩) => (1, 0, 0)
      | (⟨1, _⟩, ⟨0, _⟩) => (0, 0, 1)
      | (⟨1, _⟩, ⟨1, _⟩) => (0, 1, 1)
      | (⟨2, _⟩, ⟨0, _⟩) => (1, 1, 0)
      | (⟨2, _⟩, ⟨1, _⟩) => (1, 1, 1)
      | (⟨3, _⟩, ⟨0, _⟩) => (0, 1, 0)
      | (⟨3, _⟩, ⟨1, _⟩) => (1, 0, 1)
    let eval (t : ZMod 2 × ZMod 2 × ZMod 2) : F2 3 :=
      (if t.1 = 0 then 0 else v 0) + (if t.2.1 = 0 then 0 else v 1) +
        (if t.2.2 = 0 then 0 else v 2)
    have heval_inj : Function.Injective eval := by
      rintro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ hEq
      have hterm : ∀ x y : ZMod 2, ∀ w : F2 3,
          (if x = 0 then (0 : F2 3) else w) + (if y = 0 then (0 : F2 3) else w) =
            if x + y = 0 then (0 : F2 3) else w := by
        intro x y w
        rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases y with rfl | rfl
        · simp
        · simp
        · simp
        · simp [zmod2_add_self, f2_add_self]
      have hzero : eval (a₁, b₁, c₁) + eval (a₂, b₂, c₂) = 0 := by rw [hEq, f2_add_self]
      have hcomb : eval (a₁ + a₂, b₁ + b₂, c₁ + c₂) = 0 := by
        rw [← hzero]
        dsimp [eval]
        rw [← hterm a₁ a₂ (v 0), ← hterm b₁ b₂ (v 1), ← hterm c₁ c₂ (v 2)]
        abel
      obtain ⟨ha, hb, hc⟩ := hindep (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) hcomb
      have heqZ : ∀ x y : ZMod 2, x + y = 0 → x = y := fun x y hxy => by
        calc
          x = x + 0 := (add_zero x).symm
          _ = x + (x + y) := by rw [hxy]
          _ = (x + x) + y := (add_assoc x x y).symm
          _ = y := by rw [zmod2_add_self, zero_add]
      exact Prod.ext (heqZ a₁ a₂ ha) (Prod.ext (heqZ b₁ b₂ hb) (heqZ c₁ c₂ hc))
    let coordsInv (t : ZMod 2 × ZMod 2 × ZMod 2) : Fin 4 × Fin 2 :=
      if t.1 = 0 then
        if t.2.1 = 0 then
          if t.2.2 = 0 then (0, 0) else (1, 0)
        else
          if t.2.2 = 0 then (3, 0) else (1, 1)
      else
        if t.2.1 = 0 then
          if t.2.2 = 0 then (0, 1) else (3, 1)
        else
          if t.2.2 = 0 then (2, 0) else (2, 1)
    have hcoords_leftInv : ∀ p : Fin 4 × Fin 2, coordsInv (coords p) = p := by
      rintro ⟨i, b⟩
      rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
        rcases fin2_cases b with rfl | rfl <;>
        simp [coords, coordsInv]
    have hcoords_inj : Function.Injective coords :=
      Function.LeftInverse.injective hcoords_leftInv
    let f : Fin (2 ^ (3 - 1)) × Fin 2 → F2 3 := fun p => eval (coords p)
    have hf_inj : Function.Injective f := heval_inj.comp hcoords_inj
    have hf_cards : Fintype.card (Fin (2 ^ (3 - 1)) × Fin 2) = Fintype.card (F2 3) := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, card_f2]
      norm_num
    refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hf_cards⟩), ?_⟩
    intro i
    change eval (coords (i, 0)) + eval (coords (i, 1)) = v i
    rcases fin4_cases i with rfl | rfl | rfl | rfl
    · simp [coords, eval]
    · simp only [coords, eval, show (1 : ZMod 2) ≠ 0 by norm_num, ↓reduceIte, zero_add]
      calc
        v 2 + (v 1 + v 2) = (v 2 + v 2) + v 1 := by abel
        _ = v 1 := by rw [f2_add_self, zero_add]
    · simp only [coords, eval, show (1 : ZMod 2) ≠ 0 by norm_num, ↓reduceIte, add_zero]
      calc
        (v 0 + v 1) + (v 0 + v 1 + v 2) = ((v 0 + v 0) + (v 1 + v 1)) + v 2 := by abel
        _ = v 2 := by rw [f2_add_self, f2_add_self, add_zero, zero_add]
    · simp only [coords, eval, show (1 : ZMod 2) ≠ 0 by norm_num, ↓reduceIte, zero_add, add_zero]
      rw [hv3_eq]
      abel

/-! ### Part 6: Inductive Hyperplane Dimension-Lifting Theorem (`bgs_hyperplane_lift`) -/

/-- Zero-extension of `x ∈ 𝔽₂^s` into the hyperplane `last = b` of `𝔽₂^(s+1)`. -/
def snocF2 {s : ℕ} (x : F2 s) (b : ZMod 2) : F2 (s + 1) :=
  Fin.snoc x b

/-- **Inductive Dimension-Lifting Theorem:**
If `v₀, v₁ : Fin (2^(s - 1)) → F2 s` are both BGS-realizable (`s ≥ 1`), then their
combined zero-extended profile in `𝔽₂^(s + 1)` is BGS-realizable. -/
theorem bgs_hyperplane_lift {s : ℕ} (hs : 1 ≤ s)
    {v₀ v₁ : Fin (2 ^ (s - 1)) → F2 s}
    (h₀ : IsBGSRealizable v₀) (h₁ : IsBGSRealizable v₁) :
    ∃ (e : (Fin (2 ^ (s - 1)) ⊕ Fin (2 ^ (s - 1))) × Fin 2 ≃ F2 (s + 1)),
      (∀ i, e (Sum.inl i, 0) + e (Sum.inl i, 1) = snocF2 (v₀ i) 0) ∧
      (∀ i, e (Sum.inr i, 0) + e (Sum.inr i, 1) = snocF2 (v₁ i) 0) := by
  obtain ⟨e₀, he₀⟩ := h₀
  obtain ⟨e₁, he₁⟩ := h₁
  let f : (Fin (2 ^ (s - 1)) ⊕ Fin (2 ^ (s - 1))) × Fin 2 → F2 (s + 1)
    | (Sum.inl i, side) => snocF2 (e₀ (i, side)) 0
    | (Sum.inr i, side) => snocF2 (e₁ (i, side)) 1
  have hsnoc_last : ∀ (x : F2 s) (b : ZMod 2), snocF2 x b (Fin.last s) = b := fun x b =>
    Fin.snoc_last (α := fun _ => ZMod 2) b x
  have hsnoc_init : ∀ (x : F2 s) (b : ZMod 2), Fin.init (snocF2 x b) = x := fun x b =>
    Fin.init_snoc (α := fun _ => ZMod 2) b x
  have hinj : Function.Injective f := by
    rintro ⟨i₁ | i₁, s₁⟩ ⟨i₂ | i₂, s₂⟩ hEq
    · dsimp [f] at hEq
      have hinit := congrArg Fin.init hEq
      rw [hsnoc_init, hsnoc_init] at hinit
      have hp := e₀.injective hinit
      rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
      rfl
    · exfalso
      dsimp [f] at hEq
      have hlast := congrArg (fun g : F2 (s + 1) => g (Fin.last s)) hEq
      rw [hsnoc_last, hsnoc_last] at hlast
      exact absurd hlast (by norm_num)
    · exfalso
      dsimp [f] at hEq
      have hlast := congrArg (fun g : F2 (s + 1) => g (Fin.last s)) hEq
      rw [hsnoc_last, hsnoc_last] at hlast
      exact absurd hlast (by norm_num)
    · dsimp [f] at hEq
      have hinit := congrArg Fin.init hEq
      rw [hsnoc_init, hsnoc_init] at hinit
      have hp := e₁.injective hinit
      rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
      rfl
  have hcards :
      Fintype.card ((Fin (2 ^ (s - 1)) ⊕ Fin (2 ^ (s - 1))) × Fin 2) = Fintype.card (F2 (s + 1)) := by
    rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, card_f2]
    have hs' : s = (s - 1) + 1 := (Nat.sub_add_cancel hs).symm
    conv_rhs => rw [pow_succ, hs', pow_succ]
    ring
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcards⟩), ?_, ?_⟩
  · intro i
    change snocF2 (e₀ (i, 0)) 0 + snocF2 (e₀ (i, 1)) 0 = snocF2 (v₀ i) 0
    funext j
    refine Fin.lastCases ?_ ?_ j
    · simp [snocF2]
    · intro k
      simp only [Pi.add_apply, snocF2, Fin.snoc_castSucc]
      exact congrArg (fun g : F2 s => g k) (he₀ i)
  · intro i
    change snocF2 (e₁ (i, 0)) 1 + snocF2 (e₁ (i, 1)) 1 = snocF2 (v₁ i) 0
    funext j
    refine Fin.lastCases ?_ ?_ j
    · simp [snocF2, zmod2_add_self]
    · intro k
      simp only [Pi.add_apply, snocF2, Fin.snoc_castSucc]
      exact congrArg (fun g : F2 s => g k) (he₁ i)

end PegBoard105BalisterGyoriSchelp

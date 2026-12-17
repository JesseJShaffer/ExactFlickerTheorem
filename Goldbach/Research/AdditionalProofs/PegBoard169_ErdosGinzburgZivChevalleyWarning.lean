import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Peg Board #169 — Chevalley–Warning's Theorem (1935) & the Erdős–Ginzburg–Ziv Theorem (1961)

Pure discrete (`ℕ` / `ℤ` / `ZMod p` / `MvPolynomial`, zero `ℝ` / `ℂ`) formalization of:
1. **Exact `ZMod p` Power-Sum Vanishing (`zmod_sum_pow_eq_zero`):**
   For prime `p` and `k < p - 1`, `∑ x : ZMod p, x ^ k = 0`.
2. **Multivariate Polynomial Sum Vanishing (`mvPoly_sum_eq_zero_of_totalDegree_lt`):**
   Every `f : MvPolynomial σ (ZMod p)` with `f.totalDegree < Fintype.card σ * (p - 1)`
   satisfies `∑ x : σ → ZMod p, MvPolynomial.eval x f = 0`.
3. **Chevalley–Warning Theorem (`chevalley_warning_sum_zero`, `chevalley_warning_dvd_card`,
   `chevalley_warning_exists_nonzero`):**
   If `∑ j : ι, (f j).totalDegree < Fintype.card σ`, then `p` divides the number of common
   zeros of `(f j)_{j : ι}` in `σ → ZMod p`; in particular, if `0` is a common zero, there
   exists a nonzero common zero `x ≠ 0`.
4. **Prime Case (`egz_prime`) & Full Erdős–Ginzburg–Ziv Theorem (`erdos_ginzburg_ziv`):**
   For every `n ≥ 1` and every `a : Fin (2 * n - 1) → ℤ`, there exists an `n`-element subset
   `S : Finset (Fin (2 * n - 1))` with `(n : ℤ) ∣ ∑ i ∈ S, a i`.
5. **Exact Sharpness (`egz_sharp_two_n_sub_two`):**
   For every `n ≥ 1`, `n - 1` zeros and `n - 1` ones on `Fin (2 * n - 2)` contain NO `n`-subset
   with sum divisible by `n`.
-/

namespace ExactFlickerTheorem.Research.PegBoardSprint34

open Finset

section ChevalleyWarning

variable {p : ℕ} [hp : Fact p.Prime]

/-- Exact `ZMod p` power-sum vanishing: for prime `p` and `k < p - 1`,
`∑ x : ZMod p, x ^ k = 0`. -/
theorem zmod_sum_pow_eq_zero {k : ℕ} (hk : k < p - 1) :
    ∑ x : ZMod p, x ^ k = 0 := by
  by_cases hk0 : k = 0
  · subst hk0
    simp only [pow_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      ZMod.card, ZMod.natCast_self]
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    have hord : orderOf g = p - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
    have hgk_ne : g ^ k ≠ 1 := by
      intro h1
      have hle : orderOf g ≤ k := orderOf_le_of_pow_eq_one hkpos h1
      linarith
    set a : ZMod p := (g : ZMod p)
    have ha0 : a ≠ 0 := Units.ne_zero g
    have hak_ne : a ^ k ≠ 1 := by
      intro h1
      apply hgk_ne
      apply Units.ext
      simpa [a] using h1
    have hreindex : ∑ x : ZMod p, (a * x) ^ k = ∑ x : ZMod p, x ^ k :=
      Equiv.sum_comp (Equiv.mulLeft₀ a ha0) (fun x : ZMod p => x ^ k)
    have hmul : a ^ k * ∑ x : ZMod p, x ^ k = ∑ x : ZMod p, x ^ k := by
      rw [Finset.mul_sum]
      calc
        ∑ x : ZMod p, a ^ k * x ^ k = ∑ x : ZMod p, (a * x) ^ k := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [mul_pow]
        _ = ∑ x : ZMod p, x ^ k := hreindex
    have hdiff : (a ^ k - 1) * ∑ x : ZMod p, x ^ k = 0 := by
      rw [sub_mul, one_mul, hmul, sub_self]
    have hsub_ne : a ^ k - 1 ≠ 0 := sub_ne_zero.mpr hak_ne
    exact (mul_eq_zero.mp hdiff).resolve_left hsub_ne

/-- Sum of a multivariate monomial over `σ → ZMod p` vanishes whenever the total degree
is strictly less than `|σ| * (p - 1)`. -/
theorem zmod_sum_monomial_eq_zero {σ : Type*} [Fintype σ] [DecidableEq σ]
    (d : σ → ℕ) (hd : ∑ i : σ, d i < Fintype.card σ * (p - 1)) :
    ∑ x : σ → ZMod p, ∏ i : σ, (x i) ^ (d i) = 0 := by
  have hex : ∃ i : σ, d i < p - 1 := by
    by_contra hall
    push Not at hall
    have hge : Fintype.card σ * (p - 1) ≤ ∑ i : σ, d i := by
      calc
        Fintype.card σ * (p - 1) = ∑ _i : σ, (p - 1) := by
          simp [Finset.sum_const, Finset.card_univ]
        _ ≤ ∑ i : σ, d i := Finset.sum_le_sum fun i _ => hall i
    linarith
  obtain ⟨i₀, hi₀⟩ := hex
  have hprod :
      (∏ i : σ, ∑ y : ZMod p, y ^ (d i)) = ∑ x : σ → ZMod p, ∏ i : σ, (x i) ^ (d i) :=
    Fintype.prod_sum (fun i (y : ZMod p) => y ^ (d i))
  rw [← hprod]
  exact Finset.prod_eq_zero (Finset.mem_univ i₀) (zmod_sum_pow_eq_zero hi₀)

/-- Every multivariate polynomial `f : MvPolynomial σ (ZMod p)` with
`f.totalDegree < Fintype.card σ * (p - 1)` has zero evaluation sum over `σ → ZMod p`. -/
theorem mvPoly_sum_eq_zero_of_totalDegree_lt {σ : Type*} [Fintype σ] [DecidableEq σ]
    (f : MvPolynomial σ (ZMod p)) (hf : f.totalDegree < Fintype.card σ * (p - 1)) :
    ∑ x : σ → ZMod p, MvPolynomial.eval x f = 0 := by
  have hrewrite :
      ∑ x : σ → ZMod p, MvPolynomial.eval x f =
        ∑ d ∈ f.support, f.coeff d * ∑ x : σ → ZMod p, ∏ i : σ, (x i) ^ (d i) := by
    calc
      ∑ x : σ → ZMod p, MvPolynomial.eval x f
          = ∑ x : σ → ZMod p, ∑ d ∈ f.support, f.coeff d * ∏ i : σ, (x i) ^ (d i) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [MvPolynomial.eval_eq']
      _ = ∑ d ∈ f.support, ∑ x : σ → ZMod p, f.coeff d * ∏ i : σ, (x i) ^ (d i) :=
            Finset.sum_comm
      _ = ∑ d ∈ f.support, f.coeff d * ∑ x : σ → ZMod p, ∏ i : σ, (x i) ^ (d i) := by
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [← Finset.mul_sum]
  rw [hrewrite]
  refine Finset.sum_eq_zero fun d hd => ?_
  have hd_le : ∑ i : σ, d i ≤ f.totalDegree := by
    have hsup : d.sum (fun _ k => k) ≤ f.totalDegree :=
      Finset.le_sup (f := fun s : σ →₀ ℕ => s.sum (fun _ k => k)) hd
    have hsum_eq : d.sum (fun _ k => k) = ∑ i : σ, d i :=
      Finsupp.sum_fintype d (fun _ k => k) (fun _ => rfl)
    simpa [hsum_eq] using hsup
  have hlt : ∑ i : σ, d i < Fintype.card σ * (p - 1) := lt_of_le_of_lt hd_le hf
  rw [zmod_sum_monomial_eq_zero (fun i => d i) hlt, mul_zero]

private lemma totalDegree_one_sub_pow_le {σ : Type*} (g : MvPolynomial σ (ZMod p)) (m : ℕ) :
    (1 - g ^ m).totalDegree ≤ m * g.totalDegree := by
  have hsub : (1 - g ^ m : MvPolynomial σ (ZMod p)) = 1 + (-1 : ZMod p) • (g ^ m) := by
    simp [sub_eq_add_neg]
  rw [hsub]
  refine le_trans (MvPolynomial.totalDegree_add _ _) ?_
  rw [MvPolynomial.totalDegree_one, max_eq_right (Nat.zero_le _)]
  exact le_trans (MvPolynomial.totalDegree_smul_le _ _) (MvPolynomial.totalDegree_pow g m)

/-- **Chevalley–Warning Theorem (Indicator Sum Form):**
If `∑ j : ι, (f j).totalDegree < Fintype.card σ`, then the indicator polynomial
`∏ j, (1 - (f j)^(p - 1))` sums to `0` over all `x : σ → ZMod p`. -/
theorem chevalley_warning_sum_zero {ι σ : Type*} [Fintype ι] [Fintype σ] [DecidableEq σ]
    (f : ι → MvPolynomial σ (ZMod p))
    (hdeg : ∑ j : ι, (f j).totalDegree < Fintype.card σ) :
    ∑ x : σ → ZMod p, ∏ j : ι, (1 - (MvPolynomial.eval x (f j)) ^ (p - 1)) = 0 := by
  let P : MvPolynomial σ (ZMod p) := ∏ j : ι, (1 - (f j) ^ (p - 1))
  have hPdeg : P.totalDegree < Fintype.card σ * (p - 1) := by
    have hle1 : P.totalDegree ≤ ∑ j : ι, (1 - (f j) ^ (p - 1)).totalDegree :=
      MvPolynomial.totalDegree_finsetProd Finset.univ (fun j => 1 - (f j) ^ (p - 1))
    have hle2 : ∑ j : ι, (1 - (f j) ^ (p - 1)).totalDegree ≤
        ∑ j : ι, (p - 1) * (f j).totalDegree :=
      Finset.sum_le_sum fun j _ => totalDegree_one_sub_pow_le (f j) (p - 1)
    have hmul : ∑ j : ι, (p - 1) * (f j).totalDegree = (p - 1) * ∑ j : ι, (f j).totalDegree := by
      rw [← Finset.mul_sum]
    have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.out.one_lt
    have hlt : (p - 1) * ∑ j : ι, (f j).totalDegree < (p - 1) * Fintype.card σ :=
      Nat.mul_lt_mul_of_pos_left hdeg hp1
    calc
      P.totalDegree ≤ (p - 1) * ∑ j : ι, (f j).totalDegree := by linarith
      _ < (p - 1) * Fintype.card σ := hlt
      _ = Fintype.card σ * (p - 1) := Nat.mul_comm _ _
  have hzero := mvPoly_sum_eq_zero_of_totalDegree_lt P hPdeg
  convert hzero using 1
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [P, map_prod]

/-- **Chevalley–Warning Theorem (1935, Divisibility Form):**
If `∑ j : ι, (f j).totalDegree < Fintype.card σ`, then `p` divides the number of
common zeros of the polynomial system `(f j)_{j : ι}` over `ZMod p`. -/
theorem chevalley_warning_dvd_card {ι σ : Type*} [Fintype ι] [Fintype σ] [DecidableEq σ]
    (f : ι → MvPolynomial σ (ZMod p))
    (hdeg : ∑ j : ι, (f j).totalDegree < Fintype.card σ) :
    p ∣ (Finset.univ.filter (fun x : σ → ZMod p => ∀ j : ι, MvPolynomial.eval x (f j) = 0)).card := by
  have hp1_ne : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hp.out.one_lt
  set Z : Finset (σ → ZMod p) :=
    Finset.univ.filter (fun x : σ → ZMod p => ∀ j : ι, MvPolynomial.eval x (f j) = 0)
  have hind : ∀ x : σ → ZMod p,
      (∏ j : ι, (1 - (MvPolynomial.eval x (f j)) ^ (p - 1))) = if x ∈ Z then 1 else 0 := by
    intro x
    split_ifs with hx
    · have hall : ∀ j : ι, MvPolynomial.eval x (f j) = 0 := (Finset.mem_filter.mp hx).2
      refine Finset.prod_eq_one fun j _ => ?_
      rw [hall j, zero_pow hp1_ne, sub_zero]
    · have hnot : ¬ ∀ j : ι, MvPolynomial.eval x (f j) = 0 := fun h =>
        hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩)
      push Not at hnot
      obtain ⟨j₀, hj₀⟩ := hnot
      refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
      rw [ZMod.pow_card_sub_one_eq_one hj₀, sub_self]
  have hcast : (Z.card : ZMod p) = 0 := by
    calc
      (Z.card : ZMod p) = ∑ _x ∈ Z, (1 : ZMod p) := by simp
      _ = ∑ x : σ → ZMod p, (if x ∈ Z then (1 : ZMod p) else 0) := by
            rw [Finset.sum_ite_mem, Finset.univ_inter]
      _ = ∑ x : σ → ZMod p, ∏ j : ι, (1 - (MvPolynomial.eval x (f j)) ^ (p - 1)) := by
            refine Finset.sum_congr rfl fun x _ => (hind x).symm
      _ = 0 := chevalley_warning_sum_zero f hdeg
  exact (ZMod.natCast_eq_zero_iff Z.card p).mp hcast

/-- **Chevalley–Warning Theorem (1935, Nonzero Solution Form):**
If `∑ j : ι, (f j).totalDegree < Fintype.card σ` and `0` is a common zero of `(f j)`,
then there exists a nonzero common zero `x ≠ 0` in `σ → ZMod p`. -/
theorem chevalley_warning_exists_nonzero {ι σ : Type*} [Fintype ι] [Fintype σ] [DecidableEq σ]
    (f : ι → MvPolynomial σ (ZMod p))
    (hdeg : ∑ j : ι, (f j).totalDegree < Fintype.card σ)
    (hzero : ∀ j : ι, MvPolynomial.eval (0 : σ → ZMod p) (f j) = 0) :
    ∃ x : σ → ZMod p, x ≠ 0 ∧ ∀ j : ι, MvPolynomial.eval x (f j) = 0 := by
  set Z : Finset (σ → ZMod p) :=
    Finset.univ.filter (fun x : σ → ZMod p => ∀ j : ι, MvPolynomial.eval x (f j) = 0)
  have h0Z : (0 : σ → ZMod p) ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_univ 0, hzero⟩
  have hpos : 0 < Z.card := Finset.card_pos.mpr ⟨0, h0Z⟩
  have hdvd : p ∣ Z.card := chevalley_warning_dvd_card f hdeg
  have hge : p ≤ Z.card := Nat.le_of_dvd hpos hdvd
  have hlt1 : 1 < Z.card := lt_of_lt_of_le hp.out.one_lt hge
  obtain ⟨x, hxZ, y, hyZ, hxy⟩ := Finset.one_lt_card.mp hlt1
  by_cases hx0 : x = 0
  · refine ⟨y, ?_, (Finset.mem_filter.mp hyZ).2⟩
    intro hy0
    exact hxy (hx0.trans hy0.symm)
  · exact ⟨x, hx0, (Finset.mem_filter.mp hxZ).2⟩

end ChevalleyWarning

section ErdosGinzburgZiv

/-- **Prime Case of the Erdős–Ginzburg–Ziv Theorem:**
Among any `2 * p - 1` integers (for prime `p`), some `p` of them have sum divisible by `p`. -/
theorem egz_prime (p : ℕ) [hp : Fact p.Prime] (a : Fin (2 * p - 1) → ℤ) :
    ∃ S : Finset (Fin (2 * p - 1)), S.card = p ∧ (p : ℤ) ∣ ∑ i ∈ S, a i := by
  have hp2 : 2 ≤ p := hp.out.two_le
  have hp1_ne : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hp.out.one_lt
  let f : Fin 2 → MvPolynomial (Fin (2 * p - 1)) (ZMod p) := fun j =>
    if j.val = 0 then
      ∑ i : Fin (2 * p - 1), MvPolynomial.C (a i : ZMod p) * (MvPolynomial.X i) ^ (p - 1)
    else
      ∑ i : Fin (2 * p - 1), (MvPolynomial.X i) ^ (p - 1)
  have hf0_deg : (f 0).totalDegree ≤ p - 1 := by
    have hf0 : f 0 =
        ∑ i : Fin (2 * p - 1), MvPolynomial.C (a i : ZMod p) * (MvPolynomial.X i) ^ (p - 1) := rfl
    rw [hf0]
    refine MvPolynomial.totalDegree_finsetSum_le fun i _ => ?_
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    rw [MvPolynomial.totalDegree_C, zero_add, MvPolynomial.totalDegree_X_pow]
  have hf1_deg : (f 1).totalDegree ≤ p - 1 := by
    have hf1 : f 1 = ∑ i : Fin (2 * p - 1), (MvPolynomial.X i) ^ (p - 1) := rfl
    rw [hf1]
    refine MvPolynomial.totalDegree_finsetSum_le fun i _ => ?_
    rw [MvPolynomial.totalDegree_X_pow]
  have hdeg : ∑ j : Fin 2, (f j).totalDegree < Fintype.card (Fin (2 * p - 1)) := by
    rw [Fin.sum_univ_two, Fintype.card_fin]
    have h2p : 2 * (p - 1) + 1 = 2 * p - 1 := by
      have h1 : 1 ≤ p := Nat.le_of_lt hp.out.one_lt
      have h2 : 1 ≤ 2 * p := by linarith
      zify [h1, h2]
      ring
    linarith
  have hzero : ∀ j : Fin 2, MvPolynomial.eval (0 : Fin (2 * p - 1) → ZMod p) (f j) = 0 := by
    intro j
    fin_cases j
    · change MvPolynomial.eval 0
        (∑ i : Fin (2 * p - 1), MvPolynomial.C (a i : ZMod p) * (MvPolynomial.X i) ^ (p - 1)) = 0
      simp [map_sum, zero_pow hp1_ne]
    · change MvPolynomial.eval 0
        (∑ i : Fin (2 * p - 1), (MvPolynomial.X i) ^ (p - 1)) = 0
      simp [map_sum, zero_pow hp1_ne]
  obtain ⟨x, hx_ne, hfx⟩ := chevalley_warning_exists_nonzero f hdeg hzero
  set S : Finset (Fin (2 * p - 1)) := Finset.univ.filter (fun i => x i ≠ 0)
  have hpow : ∀ i : Fin (2 * p - 1), (x i) ^ (p - 1) = if i ∈ S then 1 else 0 := by
    intro i
    split_ifs with hmi
    · exact ZMod.pow_card_sub_one_eq_one (Finset.mem_filter.mp hmi).2
    · have hi : x i = 0 := by
        by_contra hne
        exact hmi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
      rw [hi, zero_pow hp1_ne]
  have hS_dvd : p ∣ S.card := by
    have h1 := hfx 1
    have h1' : ∑ i : Fin (2 * p - 1), (x i) ^ (p - 1) = 0 := by
      simpa [f, map_sum] using h1
    have hcast : (S.card : ZMod p) = 0 := by
      calc
        (S.card : ZMod p) = ∑ _i ∈ S, (1 : ZMod p) := by simp
        _ = ∑ i : Fin (2 * p - 1), (if i ∈ S then (1 : ZMod p) else 0) := by
              rw [Finset.sum_ite_mem, Finset.univ_inter]
        _ = ∑ i : Fin (2 * p - 1), (x i) ^ (p - 1) := by
              refine Finset.sum_congr rfl fun i _ => (hpow i).symm
        _ = 0 := h1'
    exact (ZMod.natCast_eq_zero_iff S.card p).mp hcast
  have hS_pos : 0 < S.card := by
    have hex : ∃ i : Fin (2 * p - 1), x i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hx_ne (funext hall)
    obtain ⟨i, hi⟩ := hex
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  have hS_le : S.card ≤ 2 * p - 1 := by
    simpa [Fintype.card_fin] using Finset.card_le_univ S
  have hS_card : S.card = p := by
    obtain ⟨q, hq⟩ := hS_dvd
    have hq_pos : 1 ≤ q := by
      by_contra hq0
      push Not at hq0
      have : q = 0 := Nat.lt_one_iff.mp hq0
      rw [this, mul_zero] at hq
      linarith
    have hq_lt : q < 2 := by
      by_contra hq2
      push Not at hq2
      have hge : 2 * p ≤ p * q := by
        calc
          2 * p = p * 2 := Nat.mul_comm 2 p
          _ ≤ p * q := Nat.mul_le_mul_left p hq2
      have hlt : 2 * p - 1 < 2 * p := Nat.sub_lt (by linarith) Nat.one_pos
      linarith
    have hq1 : q = 1 := le_antisymm (Nat.lt_succ_iff.mp hq_lt) hq_pos
    rw [hq, hq1, mul_one]
  have hS_sum : (p : ℤ) ∣ ∑ i ∈ S, a i := by
    have h0 := hfx 0
    have h0' : ∑ i : Fin (2 * p - 1), (a i : ZMod p) * (x i) ^ (p - 1) = 0 := by
      simpa [f, map_sum] using h0
    have hcast : ((∑ i ∈ S, a i : ℤ) : ZMod p) = 0 := by
      calc
        ((∑ i ∈ S, a i : ℤ) : ZMod p) = ∑ i ∈ S, (a i : ZMod p) := by push_cast; rfl
        _ = ∑ i : Fin (2 * p - 1), (if i ∈ S then (a i : ZMod p) else 0) := by
              rw [Finset.sum_ite_mem, Finset.univ_inter]
        _ = ∑ i : Fin (2 * p - 1), (a i : ZMod p) * (x i) ^ (p - 1) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [hpow i]
              split_ifs <;> simp
        _ = 0 := h0'
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (∑ i ∈ S, a i) p).mp hcast
  exact ⟨S, hS_card, hS_sum⟩

/-- Index-free Erdős–Ginzburg–Ziv property for `k : ℕ`: every finite set `U` of size
at least `2 * k - 1` contains a `k`-subset with sum divisible by `k`. -/
def HasEGZ (k : ℕ) : Prop :=
  ∀ {α : Type} [DecidableEq α] (U : Finset α) (a : α → ℤ),
    2 * k - 1 ≤ U.card →
    ∃ S ⊆ U, S.card = k ∧ (k : ℤ) ∣ ∑ i ∈ S, a i

theorem hasEGZ_one : HasEGZ 1 := by
  intro α _ U a hU
  have hne : U.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le Nat.one_pos hU)
  obtain ⟨u, hu⟩ := hne
  refine ⟨{u}, Finset.singleton_subset_iff.mpr hu, Finset.card_singleton u, ?_⟩
  simp

theorem hasEGZ_prime (p : ℕ) (hp : p.Prime) : HasEGZ p := by
  have : Fact p.Prime := ⟨hp⟩
  intro α _ U a hU
  obtain ⟨U', hU'sub, hU'card⟩ := Finset.exists_subset_card_eq hU
  let e : ↥U' ≃ Fin (2 * p - 1) := Finset.equivFinOfCardEq hU'card
  let a' : Fin (2 * p - 1) → ℤ := fun i => a (e.symm i).1
  obtain ⟨S', hS'card, hS'dvd⟩ := egz_prime p a'
  let S : Finset α := S'.image (fun i => (e.symm i).1)
  have hinj : Set.InjOn (fun i : Fin (2 * p - 1) => (e.symm i).1) (↑S') := by
    intro i _ j _ hij
    exact e.symm.injective (Subtype.ext hij)
  have hSsub : S ⊆ U := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact hU'sub (e.symm i).2
  have hScard : S.card = p := by
    rw [Finset.card_image_of_injOn hinj, hS'card]
  have hSsum : ∑ x ∈ S, a x = ∑ i ∈ S', a' i := by
    rw [Finset.sum_image (fun i hi j hj hij => hinj hi hj hij)]
  exact ⟨S, hSsub, hScard, by rw [hSsum]; exact hS'dvd⟩

/-- Peeling `r ≤ 2 * n - 1` pairwise disjoint `m`-subsets each with sum divisible by `m`
from a universe `U` of size at least `2 * (m * n) - 1`. -/
private lemma egz_peel_blocks {α : Type} [DecidableEq α] {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hEGZm : HasEGZ m)
    (U : Finset α) (a : α → ℤ) (hU : 2 * (m * n) - 1 ≤ U.card) :
    ∀ r : ℕ, r ≤ 2 * n - 1 →
      ∃ B : Fin r → Finset α,
        (∀ j, B j ⊆ U) ∧
        (∀ j, (B j).card = m) ∧
        (∀ j, (m : ℤ) ∣ ∑ i ∈ B j, a i) ∧
        Pairwise (fun j₁ j₂ => Disjoint (B j₁) (B j₂)) := by
  intro r
  induction r with
  | zero =>
      intro _
      exact ⟨Fin.elim0, fun j => Fin.elim0 j, fun j => Fin.elim0 j,
        fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
  | succ r ih =>
      intro hr
      have hr_le : r ≤ 2 * n - 1 := Nat.le_of_succ_le hr
      obtain ⟨B, hBsub, hBcard, hBdvd, hBdisj⟩ := ih hr_le
      set Used : Finset α := Finset.univ.biUnion B
      have hUsed_sub : Used ⊆ U := by
        intro x hx
        obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp hx
        exact hBsub j hxj
      have hUsed_card : Used.card = r * m := by
        rw [Finset.card_biUnion (fun j₁ _ j₂ _ hne => hBdisj hne)]
        simp [hBcard]
      set Rem : Finset α := U \ Used
      have hRem_card : 2 * m - 1 ≤ Rem.card := by
        have hdiff : Rem.card = U.card - Used.card := Finset.card_sdiff_of_subset hUsed_sub
        rw [hdiff, hUsed_card]
        have hr2 : r + 2 ≤ 2 * n := by
          have h2n : 1 ≤ 2 * n := by linarith
          zify [h2n] at hr
          zify
          linarith
        have hrm : (r + 2) * m ≤ 2 * (m * n) := by
          calc
            (r + 2) * m ≤ (2 * n) * m := Nat.mul_le_mul_right m hr2
            _ = 2 * (m * n) := by ring
        have h1 : 1 ≤ 2 * m := by linarith
        have h2 : 1 ≤ 2 * (m * n) := by
          have : 1 ≤ m * n := Nat.mul_pos hm hn
          linarith
        have hle_used : r * m ≤ U.card := by
          have : r * m + 2 * m ≤ 2 * (m * n) := by linarith
          zify [h2] at hU
          zify
          linarith
        zify [h1, h2, hle_used] at hU ⊢
        linarith
      obtain ⟨Snew, hSnew_sub, hSnew_card, hSnew_dvd⟩ := hEGZm Rem a hRem_card
      have hSnew_U : Snew ⊆ U := Subset.trans hSnew_sub Finset.sdiff_subset
      have hSnew_disj : ∀ j : Fin r, Disjoint (B j) Snew := by
        intro j
        rw [Finset.disjoint_left]
        intro x hxBj hxS
        have hxUsed : x ∈ Used := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hxBj⟩
        exact (Finset.mem_sdiff.mp (hSnew_sub hxS)).2 hxUsed
      let B' : Fin (r + 1) → Finset α := Fin.snoc B Snew
      refine ⟨B', ?_, ?_, ?_, ?_⟩
      · intro j
        refine Fin.lastCases ?_ (fun k => ?_) j
        · simpa [B'] using hSnew_U
        · simpa [B'] using hBsub k
      · intro j
        refine Fin.lastCases ?_ (fun k => ?_) j
        · simpa [B'] using hSnew_card
        · simpa [B'] using hBcard k
      · intro j
        refine Fin.lastCases ?_ (fun k => ?_) j
        · simpa [B'] using hSnew_dvd
        · simpa [B'] using hBdvd k
      · intro j₁ j₂
        refine Fin.lastCases ?_ (fun k₁ => ?_) j₁
        · refine Fin.lastCases ?_ (fun k₂ => ?_) j₂
          · intro hne
            exact False.elim (hne rfl)
          · intro _
            simpa [B'] using (hSnew_disj k₂).symm
        · refine Fin.lastCases ?_ (fun k₂ => ?_) j₂
          · intro _
            simpa [B'] using hSnew_disj k₁
          · intro hne
            have hk : k₁ ≠ k₂ := fun h => hne (congrArg Fin.castSucc h)
            simpa [B'] using hBdisj hk

/-- **Multiplicative Lift Lemma:** If EGZ holds for `m ≥ 1` and `n ≥ 1`, then EGZ holds for `m * n`. -/
theorem hasEGZ_mul {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hEGZm : HasEGZ m) (hEGZn : HasEGZ n) : HasEGZ (m * n) := by
  intro α _ U a hU
  obtain ⟨B, hBsub, hBcard, hBdvd, hBdisj⟩ :=
    egz_peel_blocks hm hn hEGZm U a hU (2 * n - 1) le_rfl
  let b : Fin (2 * n - 1) → ℤ := fun j => (∑ i ∈ B j, a i) / (m : ℤ)
  have hb_mul : ∀ j : Fin (2 * n - 1), (m : ℤ) * b j = ∑ i ∈ B j, a i := fun j =>
    Int.mul_ediv_cancel' (hBdvd j)
  have huniv : 2 * n - 1 ≤ (Finset.univ : Finset (Fin (2 * n - 1))).card := by
    simp
  obtain ⟨J, _, hJcard, hJdvd⟩ := hEGZn Finset.univ b huniv
  set S : Finset α := J.biUnion B
  have hSsub : S ⊆ U := by
    intro x hx
    obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp hx
    exact hBsub j hxj
  have hScard : S.card = m * n := by
    rw [Finset.card_biUnion (fun j₁ _ j₂ _ hne => hBdisj hne)]
    simp [hBcard, hJcard, Nat.mul_comm]
  have hSsum : ∑ i ∈ S, a i = (m : ℤ) * ∑ j ∈ J, b j := by
    rw [Finset.sum_biUnion (fun j₁ _ j₂ _ hne => hBdisj hne), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => (hb_mul j).symm
  have hSdvd : ((m * n : ℕ) : ℤ) ∣ ∑ i ∈ S, a i := by
    obtain ⟨t, ht⟩ := hJdvd
    refine ⟨t, ?_⟩
    rw [hSsum, ht]
    push_cast
    ring
  exact ⟨S, hSsub, hScard, hSdvd⟩

/-- Strong induction over prime factorization: `HasEGZ n` holds for all `n ≥ 1`. -/
theorem hasEGZ_all : ∀ n : ℕ, 1 ≤ n → HasEGZ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro hn
      by_cases hn1 : n = 1
      · subst hn1
        exact hasEGZ_one
      · have hn2 : 2 ≤ n := by
          rcases Nat.lt_or_eq_of_le hn with hlt | heq
          · exact hlt
          · exact False.elim (hn1 heq.symm)
        set p := n.minFac
        have hp : p.Prime := Nat.minFac_prime hn1
        have hpdvd : p ∣ n := Nat.minFac_dvd n
        set k := n / p
        have hpk : p * k = n := Nat.mul_div_cancel' hpdvd
        have hp1 : 1 ≤ p := Nat.le_of_lt hp.one_lt
        have hk1 : 1 ≤ k := by
          by_contra hk0
          push Not at hk0
          have : k = 0 := Nat.lt_one_iff.mp hk0
          rw [this, mul_zero] at hpk
          linarith
        have hklt : k < n := by
          have : 1 * k < p * k := Nat.mul_lt_mul_of_pos_right hp.one_lt hk1
          linarith
        rw [← hpk]
        exact hasEGZ_mul hp1 hk1 (hasEGZ_prime p hp) (ih k hklt hk1)

/-- **Erdős–Ginzburg–Ziv Theorem (1961):**
For every `n ≥ 1` and every sequence `a : Fin (2 * n - 1) → ℤ`, there exists an `n`-element
subset `S : Finset (Fin (2 * n - 1))` whose sum is divisible by `n`. -/
theorem erdos_ginzburg_ziv (n : ℕ) (hn : 1 ≤ n) (a : Fin (2 * n - 1) → ℤ) :
    ∃ S : Finset (Fin (2 * n - 1)), S.card = n ∧ (n : ℤ) ∣ ∑ i ∈ S, a i := by
  have huniv : 2 * n - 1 ≤ (Finset.univ : Finset (Fin (2 * n - 1))).card := by
    simp
  obtain ⟨S, _, hScard, hSdvd⟩ := hasEGZ_all n hn Finset.univ a huniv
  exact ⟨S, hScard, hSdvd⟩

/-- Sharp extremal sequence on `2 * n - 2` terms: `n - 1` zeros followed by `n - 1` ones. -/
def egzSharpSeq (n : ℕ) (i : Fin (2 * n - 2)) : ℤ :=
  if i.val < n - 1 then 0 else 1

/-- **Exact Sharpness of `2 * n - 1` (`egz_sharp_two_n_sub_two`):**
For every `n ≥ 1`, the sequence of `n - 1` zeros and `n - 1` ones on `Fin (2 * n - 2)`
contains NO `n`-element subset with sum divisible by `n`. -/
theorem egz_sharp_two_n_sub_two (n : ℕ) (hn : 1 ≤ n) :
    ¬ ∃ S : Finset (Fin (2 * n - 2)), S.card = n ∧ (n : ℤ) ∣ ∑ i ∈ S, egzSharpSeq n i := by
  rintro ⟨S, hScard, hSdvd⟩
  by_cases hn1 : n = 1
  · subst hn1
    have hle : S.card ≤ 0 := by simpa using Finset.card_le_univ S
    linarith
  · have hn2 : 2 ≤ n := by
      rcases Nat.lt_or_eq_of_le hn with hlt | heq
      · exact hlt
      · exact False.elim (hn1 heq.symm)
    set Z : Finset (Fin (2 * n - 2)) := Finset.univ.filter (fun i => i.val < n - 1)
    set O : Finset (Fin (2 * n - 2)) := Finset.univ.filter (fun i => ¬ i.val < n - 1)
    have hZcard : Z.card = n - 1 := by
      have hbij : Z.card = (Finset.range (n - 1)).card := by
        refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
        · intro i hi
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
        · intro i₁ _ i₂ _ h
          exact Fin.ext h
        · intro k hk
          have hk' : k < n - 1 := Finset.mem_range.mp hk
          have hk_lt : k < 2 * n - 2 := by
            have h1 : 1 ≤ n := hn
            have h2 : 2 ≤ 2 * n := by linarith
            zify [h1, h2] at hk' ⊢
            linarith
          exact ⟨⟨k, hk_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk'⟩, rfl⟩
      rw [hbij, Finset.card_range]
    have hOcard : O.card = n - 1 := by
      have hdisj : Disjoint Z O := by
        rw [Finset.disjoint_left]
        intro i hiZ hiO
        exact (Finset.mem_filter.mp hiO).2 (Finset.mem_filter.mp hiZ).2
      have hunion : Z ∪ O = Finset.univ := by
        ext i
        simp only [Z, O, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact em _
      have htot : Z.card + O.card = 2 * n - 2 := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
      have h1 : 1 ≤ n := hn
      have h2 : 2 ≤ 2 * n := by linarith
      zify [h1, h2] at htot hZcard ⊢
      linarith
    have hsum : ∑ i ∈ S, egzSharpSeq n i = ((S ∩ O).card : ℤ) := by
      have h1 : ∑ i ∈ S, egzSharpSeq n i = ∑ i ∈ S, (if i ∈ O then (1 : ℤ) else 0) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        unfold egzSharpSeq
        split_ifs with hlt hmi hmi
        · exact False.elim ((Finset.mem_filter.mp hmi).2 hlt)
        · rfl
        · rfl
        · exact False.elim (hmi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩))
      rw [h1, Finset.sum_ite_mem]
      simp
    have hO_le : (S ∩ O).card ≤ n - 1 := by
      calc
        (S ∩ O).card ≤ O.card := Finset.card_le_card Finset.inter_subset_right
        _ = n - 1 := hOcard
    have hO_pos : 1 ≤ (S ∩ O).card := by
      have hSsub : S ⊆ (S ∩ Z) ∪ (S ∩ O) := by
        intro i hi
        by_cases hlt : i.val < n - 1
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hi,
            Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩⟩)
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hi,
            Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩⟩)
      have hle : S.card ≤ (S ∩ Z).card + (S ∩ O).card :=
        le_trans (Finset.card_le_card hSsub) (Finset.card_union_le _ _)
      have hZ_le : (S ∩ Z).card ≤ n - 1 := by
        calc
          (S ∩ Z).card ≤ Z.card := Finset.card_le_card Finset.inter_subset_right
          _ = n - 1 := hZcard
      have h1 : 1 ≤ n := hn
      zify [h1] at hle hZ_le hScard ⊢
      linarith
    rw [hsum] at hSdvd
    obtain ⟨q, hq⟩ := hSdvd
    have hpos_int : (0 : ℤ) < ((S ∩ O).card : ℤ) := by
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hO_pos)
    have hlt_int : ((S ∩ O).card : ℤ) < (n : ℤ) := by
      have hlt_nat : (S ∩ O).card < n := by
        have h1 : 1 ≤ n := hn
        zify [h1] at hO_le ⊢
        linarith
      exact_mod_cast hlt_nat
    have hn_pos : (0 : ℤ) < (n : ℤ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
    have hq_pos : 0 < q := by
      by_contra hq0
      push Not at hq0
      have : (n : ℤ) * q ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hn_pos) hq0
      linarith
    have hq_ge : 1 ≤ q := hq_pos
    have hmul_ge : (n : ℤ) ≤ (n : ℤ) * q := by nlinarith
    linarith

end ErdosGinzburgZiv

end ExactFlickerTheorem.Research.PegBoardSprint34

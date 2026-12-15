import Mathlib.Data.Nat.Prime.Nth
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.Wilson

/-!
# Peg Board Point #42 — OEIS A226163 (Zhi-Wei Sun's Legendre Matrix Determinant)

Unconditional Lean 4.36 proof matching upstream:
- `FormalConjectures/OEIS/226163.lean`
  - `OeisA226163.legendreMatrix`
  - `OeisA226163.a`
  - `OeisA226163.conjecture` (Point #42)

Proof overview (completely algebraic over `ℤ`, `ZMod p`, and `ℤ[X]`; zero Gauss sums or characters
are invoked in the proof itself; `Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol` is imported
solely for the verbatim upstream `jacobiSym` constant in `legendreMatrix`):
1. For `n ≥ 2`, `p = Nat.nth Nat.Prime (n - 1)` is an odd prime with `m = (p - 1) / 2 ≥ 1` and
   `p % 4 = 1 ∨ p % 4 = 3`.
2. **Case `p % 4 = 3` (`det = 0`):**
   - Folding squares `k ↦ ±(k + 1)^2` into `{1, ..., m}` gives a bijection `φ : Perm (Fin m)`
     yielding Mordell's congruence `(m! : ZMod p) = ∏ r, legendreSym p (r + 1) = ε ∈ {±1}`.
   - Column-permuting `legendreMatrix p` by `φ` gives a column-wise hybrid of skew-symmetric
     `A i k = legendreSym p ((i+1)^2 - (k+1)^2)` on an odd-sized column set `P` and symmetric
     `B i k = legendreSym p ((i+1)^2 + (k+1)^2)` on `Pᶜ`, with `A * B = B * A` via the
     involution `k ↦ ±(i+1)(j+1)(k+1)⁻¹`.
   - Over `ℤ[X]`, `B_t = B.map C + X • 1` has `B_t.det.coeff m = 1 ≠ 0`, `K_t = B_t.adjugate * A_t`
     is skew-symmetric, `B_t * N_t = B_t.det • M_t`, `twoBlockTriangular_det'` gives `N_t.det = 0`,
     hence `M_t.det = 0`, and evaluation at `X = 0` gives `(legendreMatrix p).det = 0`.
3. **Case `p % 4 = 1` (`det ≠ 0`):**
   - Modulo `p`, Euler's criterion factors `M_p = V_row * D * V_col`, where `V_row` is a
     column-permuted Vandermonde matrix on distinct squares, `D` is invertible diagonal, and
     `V_col.det = U.det * (1 - c^(m + 1))`. By Wilson's theorem `c^2 = -1` and `m` is even,
     so `c^(m + 1) = ±c ≠ 1`, giving `M_p.det ≠ 0` and `(legendreMatrix p).det ≠ 0`.
-/

namespace OeisA226163

open Matrix Polynomial

/-- The $(p-1)/2$-by-$(p-1)/2$ matrix with $(i,j)$-entry being the Jacobi symbol
$\left(\frac{i^2 - \left(\frac{p-1}{2}\right)! j}{p}\right)$ for $1 \le i, j \le (p-1)/2$. -/
def legendreMatrix (p : ℕ) : Matrix (Fin ((p - 1) / 2)) (Fin ((p - 1) / 2)) ℤ :=
  let m : ℕ := (p - 1) / 2
  let C : ℤ := m.factorial
  fun i j =>
    let i' : ℤ := i.val + 1
    let j' : ℤ := j.val + 1
    jacobiSym (i' * i' - C * j') p

/-- Determinant of `legendreMatrix` for the $n$-th prime $p_n$. -/
noncomputable def a (n : ℕ) : ℤ :=
  (legendreMatrix (Nat.nth Nat.Prime (n - 1))).det

private lemma odd_prime_arith {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) :
    p = 2 * ((p - 1) / 2) + 1 ∧ p / 2 = (p - 1) / 2 ∧ 0 < (p - 1) / 2 ∧
      (p % 4 = 1 ∨ p % 4 = 3) := by
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hodd
  have hp3 : 3 ≤ p := Nat.succ_le_of_lt (lt_of_le_of_ne hp.two_le hodd.symm)
  have hdiv : p = 2 * (p / 2) + 1 := by
    have h := Nat.div_add_mod p 2; rw [hp_odd] at h; exact h.symm
  have hhalf : p / 2 = (p - 1) / 2 := by
    have h1 : p - 1 = 2 * (p / 2) := by conv_lhs => rw [hdiv]; exact Nat.add_sub_cancel _ _
    rw [h1, Nat.mul_div_right _ (by norm_num : 0 < 2)]
  have hpos : 0 < (p - 1) / 2 := by
    rw [← hhalf]; exact Nat.div_pos (by linarith) (by norm_num : 0 < 2)
  have hmod4 : p % 4 = 1 ∨ p % 4 = 3 := by
    have h24 : (p % 4) % 2 = 1 := by
      have h := Nat.mod_mod_of_dvd p (by norm_num : 2 ∣ 4); rwa [hp_odd] at h
    have : p % 4 < 4 := Nat.mod_lt p (by norm_num : 0 < 4)
    interval_cases h : p % 4
    · norm_num at h24
    · exact Or.inl rfl
    · norm_num at h24
    · exact Or.inr rfl
  exact ⟨by rw [← hhalf]; exact hdiv, hhalf, hpos, hmod4⟩

private lemma prod_fin_succ_eq_factorial :
    ∀ m : ℕ, ∏ i : Fin m, (i.val + 1) = m.factorial
  | 0 => by simp
  | m + 1 => by
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [prod_fin_succ_eq_factorial m, Nat.factorial_succ, mul_comm]

private lemma natCast_ne_zero_zmod {p a : ℕ} (ha0 : 0 < a) (hap : a < p) :
    (a : ZMod p) ≠ 0 := fun h0 =>
  Nat.not_lt_of_ge (Nat.le_of_dvd ha0 ((ZMod.natCast_eq_zero_iff a p).mp h0)) hap

private lemma sq_inj_fin {p : ℕ} [Fact p.Prime] (hodd : p ≠ 2) :
    Function.Injective (fun i : Fin ((p - 1) / 2) => ((i.val + 1 : ℕ) : ZMod p) ^ 2) := by
  obtain ⟨hp_eq, _, _, _⟩ := odd_prime_arith (Fact.out : p.Prime) hodd
  intro i j hij
  dsimp only at hij
  have hmul : (((i.val + 1 : ℕ) : ZMod p) - ((j.val + 1 : ℕ) : ZMod p)) *
      (((i.val + 1 : ℕ) : ZMod p) + ((j.val + 1 : ℕ) : ZMod p)) = 0 := by
    rw [show (((i.val + 1 : ℕ) : ZMod p) - ((j.val + 1 : ℕ) : ZMod p)) *
        (((i.val + 1 : ℕ) : ZMod p) + ((j.val + 1 : ℕ) : ZMod p)) =
        ((i.val + 1 : ℕ) : ZMod p) ^ 2 - ((j.val + 1 : ℕ) : ZMod p) ^ 2 by ring, hij, sub_self]
  rcases mul_eq_zero.mp hmul with hsub | hadd
  · have hv := congrArg ZMod.val (sub_eq_zero.mp hsub)
    rw [ZMod.val_natCast_of_lt (by have := i.isLt; linarith),
      ZMod.val_natCast_of_lt (by have := j.isLt; linarith)] at hv
    exact Fin.ext (Nat.add_right_cancel hv)
  · have hsum0 : (((i.val + 1) + (j.val + 1) : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_add]; exact hadd
    exact absurd hsum0 (natCast_ne_zero_zmod (Nat.succ_pos _) (by
      have := i.isLt; have := j.isLt; linarith))

private lemma factorial_ne_zero_zmod {p : ℕ} [Fact p.Prime] {m : ℕ} (hm : m < p) :
    (m.factorial : ZMod p) ≠ 0 := by
  rw [← prod_fin_succ_eq_factorial m, Nat.cast_prod]
  exact Finset.prod_ne_zero_iff.mpr fun i _ =>
    natCast_ne_zero_zmod (Nat.succ_pos _) (Nat.lt_of_le_of_lt i.isLt hm)

private lemma foldFin_exists {p : ℕ} [Fact p.Prime] (hodd : p ≠ 2) {u : ZMod p} (hu : u ≠ 0) :
    ∃ r : Fin ((p - 1) / 2),
      (((r.val + 1 : ℕ) : ZMod p) = u ∨ ((r.val + 1 : ℕ) : ZMod p) = -u) := by
  obtain ⟨hp_eq, _, _, _⟩ := odd_prime_arith (Fact.out : p.Prime) hodd
  set m : ℕ := (p - 1) / 2
  have huv_pos : 0 < u.val := Nat.pos_of_ne_zero (fun h0 => hu ((ZMod.val_eq_zero u).mp h0))
  have huv_lt : u.val < p := ZMod.val_lt u
  by_cases hle : u.val ≤ m
  · refine ⟨⟨u.val - 1, Nat.sub_lt_left_of_lt_add huv_pos (by linarith)⟩, Or.inl ?_⟩
    rw [Nat.sub_add_cancel huv_pos, ZMod.natCast_zmod_val]
  · have hpos : 1 ≤ p - u.val := Nat.sub_pos_of_lt huv_lt
    have hsub_le : p - u.val ≤ m := by
      have hgt : m + 1 ≤ u.val := Nat.lt_of_not_ge hle
      have hpm : p - (m + 1) = m := by
        have : p = m + (m + 1) := by linarith
        rw [this, Nat.add_sub_cancel]
      exact (Nat.sub_le_sub_left hgt p).trans_eq hpm
    refine ⟨⟨p - u.val - 1, Nat.sub_lt_left_of_lt_add hpos (by linarith)⟩, Or.inr ?_⟩
    rw [Nat.sub_add_cancel hpos]
    have h0 : (((p - u.val) + u.val : ℕ) : ZMod p) = 0 := by
      rw [Nat.sub_add_cancel (Nat.le_of_lt huv_lt), ZMod.natCast_self]
    rw [Nat.cast_add, ZMod.natCast_zmod_val] at h0
    exact eq_neg_of_add_eq_zero_left h0

private lemma odd_half_of_mod_four_eq_three {p : ℕ} (h3 : p % 4 = 3) : Odd ((p - 1) / 2) := by
  have hdiv := Nat.div_add_mod p 4; rw [h3] at hdiv
  refine ⟨p / 4, ?_⟩
  have h1 : p - 1 = 2 * (2 * (p / 4) + 1) := by
    have hp_eq : p = 2 * (2 * (p / 4) + 1) + 1 := by linarith
    conv_lhs => rw [hp_eq]
    exact Nat.add_sub_cancel _ _
  rw [h1, Nat.mul_div_right _ (by norm_num : 0 < 2)]

private lemma even_half_of_mod_four_eq_one {p : ℕ} (h1 : p % 4 = 1) : Even ((p - 1) / 2) := by
  have hdiv := Nat.div_add_mod p 4; rw [h1] at hdiv
  refine ⟨p / 4, ?_⟩
  have h2 : p - 1 = 2 * (p / 4 + p / 4) := by
    have hp_eq : p = 2 * (p / 4 + p / 4) + 1 := by linarith
    conv_lhs => rw [hp_eq]
    exact Nat.add_sub_cancel _ _
  rw [h2, Nat.mul_div_right _ (by norm_num : 0 < 2)]

/-! ### Direction 1: `p % 4 = 3 → (legendreMatrix p).det = 0` -/

private lemma det_eq_zero_of_skew_odd {α : Type*} [Fintype α] [DecidableEq α]
    (S : Matrix α α ℤ[X]) (hskew : Sᵀ = -S) (hodd : Odd (Fintype.card α)) :
    S.det = 0 := by
  have h1 : S.det = -S.det := by
    calc
      S.det = Sᵀ.det := (Matrix.det_transpose S).symm
      _ = (-S).det := by rw [hskew]
      _ = (-1 : ℤ[X]) ^ Fintype.card α * S.det := Matrix.det_neg S
      _ = -S.det := by rw [hodd.neg_one_pow, neg_one_mul]
  have h2 : (2 : ℤ[X]) * S.det = 0 := by
    calc
      (2 : ℤ[X]) * S.det = S.det + S.det := two_mul S.det
      _ = S.det + (-S.det) := by conv_rhs => rw [← h1]
      _ = 0 := add_neg_cancel _
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma natDegree_prod_le_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ[X]) :
    (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, (f i).natDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact le_trans Polynomial.natDegree_mul_le (Nat.add_le_add_left ih _)

private lemma det_add_X_smul_one_ne_zero {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ) :
    (B.map Polynomial.C + (Polynomial.X : ℤ[X]) • (1 : Matrix (Fin m) (Fin m) ℤ[X])).det ≠ 0 := by
  set B_t : Matrix (Fin m) (Fin m) ℤ[X] :=
    B.map Polynomial.C + (Polynomial.X : ℤ[X]) • (1 : Matrix (Fin m) (Fin m) ℤ[X])
  have hdiag : ∀ i : Fin m, B_t i i = Polynomial.X + Polynomial.C (B i i) := fun i => by
    simp only [B_t, Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one, add_comm]
  have hoff : ∀ i j : Fin m, i ≠ j → B_t i j = Polynomial.C (B i j) := fun i j hij => by
    simp only [B_t, Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply,
      Matrix.one_apply_ne hij, smul_eq_mul, mul_zero, add_zero]
  have hdeg_le_one : ∀ i j : Fin m, (B_t i j).natDegree ≤ 1 := fun i j => by
    by_cases h : i = j
    · subst h; rw [hdiag i]; exact le_trans (Polynomial.natDegree_add_le _ _) (by simp)
    · rw [hoff i j h, Polynomial.natDegree_C]; exact Nat.zero_le 1
  have hcoeff : B_t.det.coeff m = 1 := by
    change (Polynomial.lcoeff ℤ m) B_t.det = 1
    rw [Matrix.det_apply', map_sum]
    simp only [Polynomial.lcoeff_apply]
    have hsingle :
        (∑ σ : Equiv.Perm (Fin m),
          ((Equiv.Perm.sign σ : ℤ[X]) * ∏ i : Fin m, B_t (σ i) i).coeff m) =
        ((Equiv.Perm.sign (1 : Equiv.Perm (Fin m)) : ℤ[X]) *
          ∏ i : Fin m, B_t ((1 : Equiv.Perm (Fin m)) i) i).coeff m := by
      refine Finset.sum_eq_single (1 : Equiv.Perm (Fin m)) ?_
        (fun h => absurd (Finset.mem_univ _) h)
      intro σ _ hσ
      have hex : ∃ i₀ : Fin m, σ i₀ ≠ i₀ := by
        by_contra hall; push Not at hall; exact hσ (Equiv.ext hall)
      obtain ⟨i₀, hi₀⟩ := hex
      have hdeg_lt : (∏ i : Fin m, B_t (σ i) i).natDegree < m := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
        have hdeg_i₀ : (B_t (σ i₀) i₀).natDegree = 0 := by
          rw [hoff (σ i₀) i₀ hi₀, Polynomial.natDegree_C]
        have hdeg_rest :
            (∏ i ∈ Finset.univ.erase i₀, B_t (σ i) i).natDegree ≤
              (Finset.univ.erase i₀).card :=
          le_trans (natDegree_prod_le_sum _ _)
            (le_trans (Finset.sum_le_sum fun i _ => hdeg_le_one (σ i) i) (by simp))
        have hcard : (Finset.univ.erase i₀).card < m := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]
          exact Nat.sub_lt (Nat.pos_of_ne_zero (fun h0 => by subst h0; exact Fin.elim0 i₀))
            Nat.one_pos
        calc
          (B_t (σ i₀) i₀ * ∏ i ∈ Finset.univ.erase i₀, B_t (σ i) i).natDegree
              ≤ (B_t (σ i₀) i₀).natDegree +
                  (∏ i ∈ Finset.univ.erase i₀, B_t (σ i) i).natDegree := Polynomial.natDegree_mul_le
          _ < m := by rw [hdeg_i₀, zero_add]; exact lt_of_le_of_lt hdeg_rest hcard
      have hsign_deg : ((Equiv.Perm.sign σ : ℤ[X])).natDegree = 0 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt Polynomial.natDegree_mul_le (by rw [hsign_deg, zero_add]; exact hdeg_lt))
    rw [hsingle]
    simp only [map_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.coe_one, id_eq]
    have hmonic_each : ∀ i : Fin m, (B_t i i).Monic := fun i => by
      rw [hdiag i]; exact Polynomial.monic_X_add_C (B i i)
    have hmonic : (∏ i : Fin m, B_t i i).Monic :=
      Polynomial.monic_prod_of_monic Finset.univ _ (fun i _ => hmonic_each i)
    have hdeg_each : ∀ i : Fin m, (B_t i i).natDegree = 1 := fun i => by
      rw [hdiag i]; exact Polynomial.natDegree_X_add_C (B i i)
    have hdeg : (∏ i : Fin m, B_t i i).natDegree = m := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => hmonic_each i)]
      simp [hdeg_each]
    exact (congrArg (fun d => (∏ i : Fin m, B_t i i).coeff d) hdeg).symm.trans
      hmonic.coeff_natDegree
  intro h0; rw [h0, Polynomial.coeff_zero] at hcoeff; exact zero_ne_one hcoeff

private lemma det_legendreMatrix_eq_zero_of_mod_four_eq_three {p : ℕ}
    (hp : p.Prime) (h3 : p % 4 = 3) :
    (legendreMatrix p).det = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hodd : p ≠ 2 := by intro h2; subst h2; norm_num at h3
  obtain ⟨hp_eq, _, _, _⟩ := odd_prime_arith hp hodd
  set m : ℕ := (p - 1) / 2
  have hm_odd : Odd m := odd_half_of_mod_four_eq_three h3
  have hm_lt : m < p := by linarith
  have hneg1_qc : quadraticChar (ZMod p) (-1 : ZMod p) = -1 := by
    have h := legendreSym.at_neg_one (p := p) hodd
    rw [ZMod.χ₄_nat_three_mod_four h3] at h
    simpa [legendreSym] using h
  have hnot_sq_neg1 : ¬ IsSquare (-1 : ZMod p) := by
    rw [ZMod.exists_sq_eq_neg_one_iff]; exact not_not.mpr h3
  let qval : Fin m → ZMod p := fun k => ((k.val + 1 : ℕ) : ZMod p) ^ 2
  have hqval_ne : ∀ k : Fin m, qval k ≠ 0 := fun k =>
    pow_ne_zero 2 (natCast_ne_zero_zmod (Nat.succ_pos _) (by have := k.isLt; linarith))
  have hqc_qval : ∀ k : Fin m, quadraticChar (ZMod p) (qval k) = 1 := fun k => by
    have h := legendreSym.sq_one' (p := p) (a := ((k.val + 1 : ℕ) : ℤ)) (by
      norm_cast; exact natCast_ne_zero_zmod (Nat.succ_pos _) (by have := k.isLt; linarith))
    simpa [legendreSym, qval] using h
  have hqc_qval_inv : ∀ k : Fin m, quadraticChar (ZMod p) (qval k)⁻¹ = 1 := fun k => by
    have hmul : quadraticChar (ZMod p) (qval k)⁻¹ * quadraticChar (ZMod p) (qval k) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ (hqval_ne k), map_one]
    rw [hqc_qval k, mul_one] at hmul
    exact hmul
  -- Build bijection phi : Perm (Fin m) with (phi k + 1 : ZMod p) = ± qval k
  have hphi_ex : ∀ k : Fin m, ∃ r : Fin m,
      (((r.val + 1 : ℕ) : ZMod p) = qval k ∨ ((r.val + 1 : ℕ) : ZMod p) = -qval k) :=
    fun k => foldFin_exists hodd (hqval_ne k)
  let phiFun : Fin m → Fin m := fun k => (hphi_ex k).choose
  have hphi_pm : ∀ k : Fin m,
      (((phiFun k).val + 1 : ℕ) : ZMod p) = qval k ∨
      (((phiFun k).val + 1 : ℕ) : ZMod p) = -qval k := fun k => (hphi_ex k).choose_spec
  have hphi_zmod : ∀ k : Fin m,
      (((phiFun k).val + 1 : ℕ) : ZMod p) =
        ((quadraticChar (ZMod p) (((phiFun k).val + 1 : ℕ) : ZMod p) : ℤ) : ZMod p) * qval k := by
    intro k
    rcases hphi_pm k with hpos | hneg
    · rw [hpos, hqc_qval k, Int.cast_one, one_mul]
    · rw [hneg, show -qval k = (-1 : ZMod p) * qval k by ring, map_mul, hneg1_qc, hqc_qval k]
      simp
  have hphi_inj : Function.Injective phiFun := by
    intro k₁ k₂ h12
    have hv : (((phiFun k₁).val + 1 : ℕ) : ZMod p) = (((phiFun k₂).val + 1 : ℕ) : ZMod p) := by
      rw [h12]
    rcases hphi_pm k₁ with h1 | h1 <;> rcases hphi_pm k₂ with h2 | h2
    · exact sq_inj_fin hodd (h1.symm.trans (hv.trans h2))
    · have hq : qval k₁ = -qval k₂ := h1.symm.trans (hv.trans h2)
      refine absurd ⟨((k₁.val + 1 : ℕ) : ZMod p) * (((k₂.val + 1 : ℕ) : ZMod p))⁻¹, ?_⟩ hnot_sq_neg1
      calc
        -1 = -(qval k₂) * (qval k₂)⁻¹ := by rw [neg_mul, mul_inv_cancel₀ (hqval_ne k₂)]
        _ = qval k₁ * (qval k₂)⁻¹ := by rw [← hq]
        _ = _ := by dsimp only [qval]; rw [sq, sq, mul_inv]; ring
    · have hq : qval k₂ = -qval k₁ := (h1.symm.trans (hv.trans h2)).symm
      refine absurd ⟨((k₂.val + 1 : ℕ) : ZMod p) * (((k₁.val + 1 : ℕ) : ZMod p))⁻¹, ?_⟩ hnot_sq_neg1
      calc
        -1 = -(qval k₁) * (qval k₁)⁻¹ := by rw [neg_mul, mul_inv_cancel₀ (hqval_ne k₁)]
        _ = qval k₂ * (qval k₁)⁻¹ := by rw [← hq]
        _ = _ := by dsimp only [qval]; rw [sq, sq, mul_inv]; ring
    · exact sq_inj_fin hodd (neg_inj.mp (h1.symm.trans (hv.trans h2)))
  let phi : Equiv.Perm (Fin m) :=
    Equiv.ofBijective phiFun ((Fintype.bijective_iff_injective_and_card phiFun).mpr ⟨hphi_inj, rfl⟩)
  -- Mordell's congruence: (m! : ZMod p) = (eps : ZMod p)
  let qcFin : Fin m → ℤ := fun r => quadraticChar (ZMod p) ((r.val + 1 : ℕ) : ZMod p)
  have hqcFin_pm : ∀ r : Fin m, qcFin r = 1 ∨ qcFin r = -1 := fun r => by
    have h := legendreSym.eq_one_or_neg_one (p := p) (a := ((r.val + 1 : ℕ) : ℤ)) (by
      norm_cast; exact natCast_ne_zero_zmod (Nat.succ_pos _) (by have := r.isLt; linarith))
    simpa [legendreSym, qcFin] using h
  set eps : ℤ := ∏ r : Fin m, qcFin r
  have heps_sq : eps ^ 2 = 1 := by
    dsimp only [eps]
    rw [← Finset.prod_pow]
    exact Finset.prod_eq_one fun r _ => by rcases hqcFin_pm r with h | h <;> simp [h]
  have hmordell : (m.factorial : ZMod p) = (eps : ZMod p) := by
    have hprod_eq :
        ∏ k : Fin m, (((phi k).val + 1 : ℕ) : ZMod p) =
        ∏ k : Fin m, ((qcFin (phi k) : ZMod p) * qval k) :=
      Finset.prod_congr rfl fun k _ => hphi_zmod k
    have hlhs : ∏ k : Fin m, (((phi k).val + 1 : ℕ) : ZMod p) = (m.factorial : ZMod p) := by
      rw [Fintype.prod_equiv phi _ (fun r => ((r.val + 1 : ℕ) : ZMod p)) (fun _ => rfl),
        ← Nat.cast_prod, prod_fin_succ_eq_factorial]
    have hrhs1 : ∏ k : Fin m, (qcFin (phi k) : ZMod p) = (eps : ZMod p) := by
      rw [Fintype.prod_equiv phi _ (fun r => (qcFin r : ZMod p)) (fun _ => rfl), ← Int.cast_prod]
    have hrhs2 : ∏ k : Fin m, qval k = (m.factorial : ZMod p) ^ 2 := by
      dsimp only [qval]; rw [Finset.prod_pow, ← Nat.cast_prod, prod_fin_succ_eq_factorial]
    rw [hlhs, Finset.prod_mul_distrib, hrhs1, hrhs2] at hprod_eq
    have h1 : (eps : ZMod p) * (m.factorial : ZMod p) = 1 := by
      have hmul : (m.factorial : ZMod p) * ((eps : ZMod p) * (m.factorial : ZMod p) - 1) = 0 := by
        calc
          _ = (eps : ZMod p) * (m.factorial : ZMod p) ^ 2 - (m.factorial : ZMod p) := by ring
          _ = 0 := sub_eq_zero.mpr hprod_eq.symm
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (factorial_ne_zero_zmod hm_lt))
    have heps_sq_z : (eps : ZMod p) * (eps : ZMod p) = 1 := by
      rw [← Int.cast_mul, ← sq, heps_sq, Int.cast_one]
    calc
      (m.factorial : ZMod p) = ((eps : ZMod p) * (eps : ZMod p)) * (m.factorial : ZMod p) := by
        rw [heps_sq_z, one_mul]
      _ = (eps : ZMod p) * ((eps : ZMod p) * (m.factorial : ZMod p)) := by ring
      _ = (eps : ZMod p) := by rw [h1, mul_one]
  -- Column signs s k = eps * qcFin (phi k), prove |{k | s k = 1}| is odd
  let s : Fin m → ℤ := fun k => eps * qcFin (phi k)
  have hs_pm : ∀ k : Fin m, s k = 1 ∨ s k = -1 := fun k => by
    rcases sq_eq_one_iff.mp heps_sq with h1 | h1 <;> rcases hqcFin_pm (phi k) with h2 | h2 <;>
      simp [s, h1, h2]
  have hs_prod : ∏ k : Fin m, s k = 1 := by
    dsimp only [s]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Fintype.prod_equiv phi _ qcFin (fun _ => rfl), ← pow_succ]
    obtain ⟨t, ht⟩ := hm_odd
    rw [ht, show 2 * t + 1 + 1 = 2 * (t + 1) by ring, pow_mul, heps_sq, one_pow]
  let P : Fin m → Prop := fun k => s k = 1
  have hP_odd : Odd (Fintype.card { k : Fin m // P k }) := by
    have hcard_sum :
        (Finset.univ.filter P).card + (Finset.univ.filter (fun k => ¬ P k)).card = m := by
      simpa [Fintype.card_fin] using Finset.card_filter_add_card_filter_not (s := Finset.univ) P
    have hprod_neg : ∏ k : Fin m, s k = (-1 : ℤ) ^ (Finset.univ.filter (fun k => ¬ P k)).card := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ P s]
      rw [Finset.prod_eq_one (fun k hk => (Finset.mem_filter.mp hk).2), one_mul, ← Finset.prod_const]
      exact Finset.prod_congr rfl fun k hk => (hs_pm k).resolve_left (Finset.mem_filter.mp hk).2
    have hneg_even : Even (Finset.univ.filter (fun k => ¬ P k)).card := by
      rw [hs_prod] at hprod_neg
      exact (neg_one_pow_eq_one_iff_even (by norm_num)).mp hprod_neg.symm
    obtain ⟨u, hu⟩ := hm_odd
    obtain ⟨v, hv⟩ := hneg_even
    have hP_filter_odd : Odd (Finset.univ.filter P).card := by
      refine ⟨u - v, ?_⟩
      have h2 : 2 * (u - v) + 2 * v = 2 * u := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (by linarith)]
      linarith
    simpa [Fintype.card_subtype] using hP_filter_odd
  -- Define A (skew-symmetric) and B (symmetric) directly via quadraticChar, prove A * B = B * A
  let A : Matrix (Fin m) (Fin m) ℤ := fun i k => quadraticChar (ZMod p) (qval i - qval k)
  let B : Matrix (Fin m) (Fin m) ℤ := fun i k => quadraticChar (ZMod p) (qval i + qval k)
  have hA_skew : Aᵀ = -A := by
    ext i k
    rw [Matrix.transpose_apply, Matrix.neg_apply]
    dsimp only [A]
    rw [show qval k - qval i = (-1 : ZMod p) * (qval i - qval k) by ring, map_mul, hneg1_qc,
      neg_one_mul]
  have hB_symm : Bᵀ = B := by
    ext i k; rw [Matrix.transpose_apply]; dsimp only [B]; rw [add_comm]
  have hAB_comm : A * B = B * A := by
    ext i j
    simp only [Matrix.mul_apply]
    let u : Fin m → ZMod p := fun k =>
      ((i.val + 1 : ℕ) : ZMod p) * ((j.val + 1 : ℕ) : ZMod p) * (((k.val + 1 : ℕ) : ZMod p))⁻¹
    have hu_ne : ∀ k : Fin m, u k ≠ 0 := fun k =>
      mul_ne_zero (mul_ne_zero
        (natCast_ne_zero_zmod (Nat.succ_pos _) (by have := i.isLt; linarith))
        (natCast_ne_zero_zmod (Nat.succ_pos _) (by have := j.isLt; linarith)))
        (inv_ne_zero (natCast_ne_zero_zmod (Nat.succ_pos _) (by have := k.isLt; linarith)))
    have htau_ex : ∀ k : Fin m, ∃ r : Fin m,
        (((r.val + 1 : ℕ) : ZMod p) = u k ∨ ((r.val + 1 : ℕ) : ZMod p) = -u k) :=
      fun k => foldFin_exists hodd (hu_ne k)
    let tau : Fin m → Fin m := fun k => (htau_ex k).choose
    have htau_sq : ∀ k : Fin m, qval (tau k) = qval i * qval j * (qval k)⁻¹ := fun k => by
      dsimp only [qval]
      have hsq : (((tau k).val + 1 : ℕ) : ZMod p) ^ 2 = (u k) ^ 2 := by
        rcases (htau_ex k).choose_spec with h | h <;> rw [h]
        rw [neg_sq]
      rw [hsq]; dsimp only [u]; rw [mul_pow, mul_pow, inv_pow]
    have htau_inv : Function.Involutive tau := fun k => by
      apply sq_inj_fin hodd
      change qval (tau (tau k)) = qval k
      rw [htau_sq (tau k), htau_sq k, mul_inv, inv_inv]
      have hij_ne : qval i * qval j ≠ 0 := mul_ne_zero (hqval_ne i) (hqval_ne j)
      calc
        qval i * qval j * ((qval i * qval j)⁻¹ * qval k)
            = (qval i * qval j * (qval i * qval j)⁻¹) * qval k := by ring
        _ = qval k := by rw [mul_inv_cancel₀ hij_ne, one_mul]
    symm
    refine Fintype.sum_bijective tau htau_inv.bijective _ _ fun k => ?_
    have hA_eq : A i (tau k) = A k j := by
      dsimp only [A]
      have hsub : qval i - qval (tau k) = (qval i * (qval k)⁻¹) * (qval k - qval j) := by
        rw [htau_sq k]
        calc
          qval i - qval i * qval j * (qval k)⁻¹
              = qval i * ((qval k)⁻¹ * qval k) - qval i * (qval k)⁻¹ * qval j := by
                rw [inv_mul_cancel₀ (hqval_ne k), mul_one]; ring
          _ = qval i * (qval k)⁻¹ * (qval k - qval j) := by ring
      rw [hsub, map_mul, map_mul, hqc_qval i, hqc_qval_inv k, mul_one, one_mul]
    have hB_eq : B (tau k) j = B i k := by
      dsimp only [B]
      have hadd : qval (tau k) + qval j = (qval j * (qval k)⁻¹) * (qval i + qval k) := by
        rw [htau_sq k]
        calc
          qval i * qval j * (qval k)⁻¹ + qval j
              = qval j * (qval k)⁻¹ * qval i + qval j * ((qval k)⁻¹ * qval k) := by
                rw [inv_mul_cancel₀ (hqval_ne k), mul_one]; ring
          _ = qval j * (qval k)⁻¹ * (qval i + qval k) := by ring
      rw [hadd, map_mul, map_mul, hqc_qval j, hqc_qval_inv k, mul_one, one_mul]
    rw [hA_eq, hB_eq, mul_comm]
  -- Polynomial lift over ℤ[X]
  let A_t : Matrix (Fin m) (Fin m) ℤ[X] := A.map Polynomial.C
  let B_t : Matrix (Fin m) (Fin m) ℤ[X] :=
    B.map Polynomial.C + (Polynomial.X : ℤ[X]) • (1 : Matrix (Fin m) (Fin m) ℤ[X])
  have hBt_det_ne : B_t.det ≠ 0 := det_add_X_smul_one_ne_zero B
  have hAt_skew : A_tᵀ = -A_t := by
    ext i k
    rw [Matrix.transpose_apply, Matrix.neg_apply]; dsimp only [A_t]
    rw [Matrix.map_apply, Matrix.map_apply]
    have h := congrFun (congrFun hA_skew i) k
    rw [Matrix.transpose_apply, Matrix.neg_apply] at h; rw [h, map_neg]
  have hBt_symm : B_tᵀ = B_t := by
    ext i k
    rw [Matrix.transpose_apply]; dsimp only [B_t]
    simp only [Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have h := congrFun (congrFun hB_symm i) k
    rw [Matrix.transpose_apply] at h
    by_cases hik : i = k <;> simp [hik, eq_comm, h]
  have hABt_comm : A_t * B_t = B_t * A_t := by
    have hC : A.map Polynomial.C * B.map Polynomial.C = B.map Polynomial.C * A.map Polynomial.C := by
      change (Polynomial.C.mapMatrix A) * (Polynomial.C.mapMatrix B) =
        (Polynomial.C.mapMatrix B) * (Polynomial.C.mapMatrix A)
      rw [← map_mul, ← map_mul, hAB_comm]
    dsimp only [A_t, B_t]
    rw [Matrix.mul_add, Matrix.add_mul, hC, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul]
  have hAdj_comm : A_t * B_t.adjugate = B_t.adjugate * A_t := by
    have h1 : B_t.det • (A_t * B_t.adjugate) = B_t.det • (B_t.adjugate * A_t) := by
      calc
        B_t.det • (A_t * B_t.adjugate)
            = (B_t.det • (1 : Matrix (Fin m) (Fin m) ℤ[X])) * (A_t * B_t.adjugate) := by
              rw [Matrix.smul_mul, Matrix.one_mul]
        _ = (B_t.adjugate * B_t) * (A_t * B_t.adjugate) := by rw [Matrix.adjugate_mul]
        _ = B_t.adjugate * (B_t * A_t) * B_t.adjugate := by simp only [Matrix.mul_assoc]
        _ = B_t.adjugate * (A_t * B_t) * B_t.adjugate := by rw [hABt_comm]
        _ = (B_t.adjugate * A_t) * (B_t * B_t.adjugate) := by simp only [Matrix.mul_assoc]
        _ = B_t.det • (B_t.adjugate * A_t) := by
              rw [Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
    refine Matrix.ext fun i j => ?_
    have hij := congrFun (congrFun h1 i) j
    rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul] at hij
    exact mul_left_cancel₀ hBt_det_ne hij
  let K_t : Matrix (Fin m) (Fin m) ℤ[X] := B_t.adjugate * A_t
  have hKt_skew : K_tᵀ = -K_t := by
    dsimp only [K_t]
    rw [Matrix.transpose_mul, Matrix.adjugate_transpose, hBt_symm, hAt_skew,
      Matrix.neg_mul, hAdj_comm]
  let M_t : Matrix (Fin m) (Fin m) ℤ[X] := fun i k => if P k then A_t i k else B_t i k
  let N_t : Matrix (Fin m) (Fin m) ℤ[X] := fun i k =>
    if P k then K_t i k else if i = k then B_t.det else 0
  have hBN : B_t * N_t = B_t.det • M_t := by
    refine Matrix.ext fun i k => ?_
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
    dsimp only [M_t, N_t]
    by_cases hk : P k
    · simp only [hk, ite_true]
      have hmul : (B_t * K_t) i k = (B_t.det • A_t) i k := by
        dsimp only [K_t]
        rw [← Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.smul_mul, Matrix.one_mul]
      simpa only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] using hmul
    · simp only [hk, ite_false, mul_ite, mul_zero]
      rw [Finset.sum_ite_eq' Finset.univ k (fun x => B_t i x * B_t.det)]
      simp only [Finset.mem_univ, ite_true]
      exact mul_comm _ _
  have hNt_det : N_t.det = 0 := by
    have htri : ∀ i : Fin m, P i → ∀ k : Fin m, ¬ P k → N_t i k = 0 := fun i hi k hk => by
      have hik : i ≠ k := fun h => hk (h ▸ hi)
      simp only [N_t, hk, hik, ite_false]
    rw [Matrix.twoBlockTriangular_det' N_t P htri]
    have hsub_skew : (N_t.toSquareBlockProp P)ᵀ = -(N_t.toSquareBlockProp P) := by
      refine Matrix.ext fun i k => ?_
      rw [Matrix.transpose_apply, Matrix.neg_apply, Matrix.toSquareBlockProp_def]
      simp only [Matrix.of_apply, N_t, i.2, k.2, ite_true]
      have h := congrFun (congrFun hKt_skew i.1) k.1
      rwa [Matrix.transpose_apply, Matrix.neg_apply] at h
    rw [det_eq_zero_of_skew_odd _ hsub_skew hP_odd, zero_mul]
  have hMt_det : M_t.det = 0 := by
    have hdet_eq : B_t.det ^ m * M_t.det = 0 := by
      calc
        B_t.det ^ m * M_t.det = (B_t.det • M_t).det := by rw [Matrix.det_smul, Fintype.card_fin]
        _ = (B_t * N_t).det := by rw [← hBN]
        _ = 0 := by rw [Matrix.det_mul, hNt_det, mul_zero]
    exact (mul_eq_zero.mp hdet_eq).resolve_left (pow_ne_zero m hBt_det_ne)
  -- Evaluate at X = 0 and identify M_0 with column-permuted legendreMatrix p
  have hM0_det : (M_t.map (Polynomial.evalRingHom 0)).det = 0 := by
    have h1 := RingHom.map_det (Polynomial.evalRingHom (0 : ℤ)) M_t
    rw [hMt_det, map_zero] at h1; exact h1.symm
  have hM0_eq : M_t.map (Polynomial.evalRingHom 0) = (legendreMatrix p).submatrix id phi := by
    ext i k
    rw [Matrix.map_apply, Matrix.submatrix_apply, id_eq]
    dsimp only [legendreMatrix, M_t]
    rw [← jacobiSym.legendreSym.to_jacobiSym]
    dsimp only [legendreSym]
    have hphi_cast : (((phi k).val : ZMod p) + 1) = (qcFin (phi k) : ZMod p) * qval k := by
      simpa [phi, qcFin] using hphi_zmod k
    have hC_phi :
        (((m.factorial : ℤ) * ((phi k).val + 1 : ℤ) : ℤ) : ZMod p) = (s k : ZMod p) * qval k := by
      push_cast; rw [hmordell, hphi_cast]; dsimp only [s]; push_cast; ring
    have hentry :
        ((((i.val + 1 : ℤ) * (i.val + 1 : ℤ) - (m.factorial : ℤ) * ((phi k).val + 1 : ℤ)) : ℤ) :
          ZMod p) = qval i - (s k : ZMod p) * qval k := by
      have h1 : (((i.val + 1 : ℤ) * (i.val + 1 : ℤ) : ℤ) : ZMod p) = qval i := by
        dsimp only [qval]; push_cast; ring
      rw [Int.cast_sub, h1, hC_phi]
    rw [hentry]
    by_cases hk : P k
    · have hsk : s k = 1 := hk
      simp only [hk, ite_true, hsk, Int.cast_one, one_mul]
      dsimp only [A_t]
      rw [Matrix.map_apply, Polynomial.coe_evalRingHom, Polynomial.eval_C]
    · have hsk : s k = -1 := (hs_pm k).resolve_left hk
      simp only [hk, ite_false, hsk, Int.cast_neg, Int.cast_one, neg_one_mul, sub_neg_eq_add]
      dsimp only [B_t]
      rw [Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
        Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
        Polynomial.eval_X, zero_mul, add_zero]
  rw [hM0_eq, Matrix.det_permute'] at hM0_det
  have hsign_ne : ((Equiv.Perm.sign phi : ℤ)) ≠ 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign phi) with h1 | h1 <;> simp [h1]
  exact (mul_eq_zero.mp hM0_det).resolve_left hsign_ne

/-! ### Direction 2: `p % 4 = 1 → (legendreMatrix p).det ≠ 0` -/

private lemma finRotate_symm_val :
    ∀ (m : ℕ), 0 < m → ∀ r : Fin m,
      ((finRotate m).symm r).val = if r.val = 0 then m - 1 else r.val - 1
  | 0, hm, _ => absurd hm (lt_irrefl 0)
  | k + 1, _, r => by
    by_cases hr : r.val = 0
    · have hr0 : r = 0 := Fin.ext hr
      have h1 : finRotate (k + 1) (Fin.last k) = r := by rw [hr0]; exact finRotate_last
      have h2 := (Equiv.symm_apply_eq (finRotate (k + 1))).mpr h1.symm
      rw [h2]
      simp only [hr, ite_true, Fin.val_last, Nat.add_sub_cancel]
    · have hr_pos : 0 < r.val := Nat.pos_of_ne_zero hr
      have hlt_k : r.val - 1 < k :=
        Nat.sub_lt_right_of_lt_add hr_pos (Nat.lt_succ_of_le (Nat.le_of_lt_succ r.isLt))
      have hne_last : Fin.castSucc (⟨r.val - 1, hlt_k⟩ : Fin k) ≠ Fin.last k :=
        Fin.castSucc_ne_last _
      have h1 : finRotate (k + 1) (Fin.castSucc ⟨r.val - 1, hlt_k⟩) = r := by
        apply Fin.ext
        rw [coe_finRotate_of_ne_last hne_last, Fin.val_castSucc]
        exact Nat.sub_add_cancel hr_pos
      have h2 := (Equiv.symm_apply_eq (finRotate (k + 1))).mpr h1.symm
      rw [h2]
      simp only [hr, ite_false, Fin.val_castSucc]

private lemma det_legendreMatrix_ne_zero_of_mod_four_eq_one {p : ℕ}
    (hp : p.Prime) (h1 : p % 4 = 1) :
    (legendreMatrix p).det ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hodd : p ≠ 2 := by intro h2; subst h2; norm_num at h1
  obtain ⟨hp_eq, hp_half, hm_pos, _⟩ := odd_prime_arith hp hodd
  set m : ℕ := (p - 1) / 2
  have hm_even : Even m := even_half_of_mod_four_eq_one h1
  have hm_lt : m < p := by linarith
  set c : ZMod p := (m.factorial : ZMod p)
  have hc_sq : c ^ 2 = -1 := ZMod.half_factorial_sq_eq_neg_one (by rw [h1]; norm_num)
  have hc_ne : c ≠ 0 := factorial_ne_zero_zmod hm_lt
  intro hdet0
  let f : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  have hMp0 : ((legendreMatrix p).map f).det = 0 := by
    have h := RingHom.map_det f (legendreMatrix p); rw [hdet0, map_zero] at h; exact h.symm
  let x : Fin m → ZMod p := fun i => ((i.val + 1 : ℕ) : ZMod p) ^ 2
  let y : Fin m → ZMod p := fun j => ((j.val + 1 : ℕ) : ZMod p)
  have hx_pow_m : ∀ i : Fin m, (x i) ^ m = 1 := fun i => by
    dsimp only [x]; rw [← pow_mul]
    have h2m : 2 * m = p - 1 := by rw [hp_eq, Nat.add_sub_cancel]
    rw [h2m]
    exact ZMod.pow_card_sub_one_eq_one
      (natCast_ne_zero_zmod (Nat.succ_pos _) (by have := i.isLt; linarith))
  let sigmaFun : Fin m → Fin m := fun r =>
    if hr : r.val = 0 then ⟨0, hm_pos⟩ else ⟨m - r.val, Nat.sub_lt hm_pos (Nat.pos_of_ne_zero hr)⟩
  have hsigma_inv : Function.Involutive sigmaFun := fun r => by
    dsimp only [sigmaFun]
    by_cases hr : r.val = 0
    · simp only [hr, dite_true]; exact Fin.ext hr.symm
    · have hne : m - r.val ≠ 0 := Nat.sub_ne_zero_of_lt r.isLt
      simp only [hr, hne, dite_false]; exact Fin.ext (Nat.sub_sub_self (Nat.le_of_lt r.isLt))
  let sigma : Equiv.Perm (Fin m) := Equiv.ofBijective sigmaFun hsigma_inv.bijective
  let V_row : Matrix (Fin m) (Fin m) (ZMod p) := (Matrix.vandermonde x).submatrix id sigma
  let d : Fin m → ZMod p := fun r =>
    if r.val = 0 then 1 else (m.choose r.val : ZMod p) * (-c) ^ r.val
  let D : Matrix (Fin m) (Fin m) (ZMod p) := Matrix.diagonal d
  let U : Matrix (Fin m) (Fin m) (ZMod p) := (Matrix.vandermonde y)ᵀ
  let V_col : Matrix (Fin m) (Fin m) (ZMod p) :=
    U.updateRow ⟨0, hm_pos⟩ (U ⟨0, hm_pos⟩ + fun j => (-c) ^ m * (y j) ^ m)
  have hMp_eq : (legendreMatrix p).map f = V_row * D * V_col := by
    ext i j
    rw [Matrix.map_apply]
    change ((jacobiSym (((i.val + 1 : ℤ) * (i.val + 1 : ℤ)) - (m.factorial : ℤ) * (j.val + 1 : ℤ)) p : ℤ) :
      ZMod p) = (V_row * D * V_col) i j
    rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_pow, hp_half]
    have hbase :
        ((((i.val + 1 : ℤ) * (i.val + 1 : ℤ) - (m.factorial : ℤ) * (j.val + 1 : ℤ)) : ℤ) :
          ZMod p) = (-c * y j) + x i := by
      dsimp only [x, y, c]; push_cast; ring
    rw [hbase, add_pow, Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range]
    have hr0_mem : (⟨0, hm_pos⟩ : Fin m) ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ _
    rw [← Finset.add_sum_erase Finset.univ _ hr0_mem]
    have hmul_entry : (V_row * D * V_col) i j = ∑ r : Fin m, V_row i r * d r * V_col r j := by
      rw [Matrix.mul_apply]; simp only [D, Matrix.mul_diagonal]
    rw [hmul_entry, ← Finset.add_sum_erase Finset.univ _ hr0_mem]
    have hterm0 :
        ((-c * y j) ^ 0 * (x i) ^ (m - 0) * (m.choose 0 : ZMod p) +
          (-c * y j) ^ m * (x i) ^ (m - m) * (m.choose m : ZMod p)) =
        V_row i ⟨0, hm_pos⟩ * d ⟨0, hm_pos⟩ * V_col ⟨0, hm_pos⟩ j := by
      have hVrow0 : V_row i ⟨0, hm_pos⟩ = 1 := by
        simp [V_row, sigma, sigmaFun, Matrix.vandermonde_apply]
      have hd0 : d ⟨0, hm_pos⟩ = 1 := by simp [d]
      have hVcol0 : V_col ⟨0, hm_pos⟩ j = 1 + (-c) ^ m * (y j) ^ m := by
        simp [V_col, U, Matrix.vandermonde_apply]
      rw [hVrow0, hd0, hVcol0, Nat.sub_zero, Nat.sub_self, hx_pow_m i, pow_zero, pow_zero,
        Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, mul_pow]; ring
    have hrest :
        ∑ r ∈ (Finset.univ : Finset (Fin m)).erase ⟨0, hm_pos⟩,
          (-c * y j) ^ r.val * (x i) ^ (m - r.val) * (m.choose r.val : ZMod p) =
        ∑ r ∈ (Finset.univ : Finset (Fin m)).erase ⟨0, hm_pos⟩, V_row i r * d r * V_col r j := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrne : r ≠ ⟨0, hm_pos⟩ := Finset.ne_of_mem_erase hr
      have hrval : r.val ≠ 0 := fun h0 => hrne (Fin.ext h0)
      have hVrow_r : V_row i r = (x i) ^ (m - r.val) := by
        simp [V_row, sigma, sigmaFun, hrval, Matrix.vandermonde_apply]
      have hd_r : d r = (m.choose r.val : ZMod p) * (-c) ^ r.val := by simp [d, hrval]
      have hVcol_r : V_col r j = (y j) ^ r.val := by
        simp [V_col, Matrix.updateRow_ne hrne, U, Matrix.vandermonde_apply]
      rw [hVrow_r, hd_r, hVcol_r, mul_pow]; ring
    rw [← hterm0, ← hrest]; ring
  have hVrow_ne : V_row.det ≠ 0 := by
    dsimp only [V_row]; rw [Matrix.det_permute']
    refine mul_ne_zero ?_ (Matrix.det_vandermonde_ne_zero_iff.mpr (sq_inj_fin hodd))
    rcases Int.units_eq_one_or (Equiv.Perm.sign sigma) with h | h <;> simp [h]
  have hD_ne : D.det ≠ 0 := by
    rw [Matrix.det_diagonal]
    refine Finset.prod_ne_zero_iff.mpr fun r _ => ?_
    dsimp only [d]
    split_ifs with hr0
    · exact one_ne_zero
    · refine mul_ne_zero ?_ (pow_ne_zero r.val (neg_ne_zero.mpr hc_ne))
      intro hch0
      have hcast := congrArg (fun t : ℕ => (t : ZMod p))
        (Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt r.isLt))
      simp only [Nat.cast_mul, hch0, zero_mul] at hcast
      exact hc_ne hcast.symm
  have hU_ne : U.det ≠ 0 := by
    dsimp only [U]; rw [Matrix.det_transpose, Matrix.det_vandermonde_ne_zero_iff]
    intro j₁ j₂ hj
    have hv := congrArg ZMod.val hj
    rw [ZMod.val_natCast_of_lt (by have := j₁.isLt; linarith),
      ZMod.val_natCast_of_lt (by have := j₂.isLt; linarith)] at hv
    exact Fin.ext (Nat.add_right_cancel hv)
  have hVcol_det : V_col.det = U.det * (1 - c ^ (m + 1)) := by
    dsimp only [V_col]
    rw [Matrix.det_updateRow_add, Matrix.updateRow_eq_self]
    have hsmul_row : (fun j => (-c) ^ m * (y j) ^ m) = (-c) ^ m • (fun j => (y j) ^ m) := rfl
    rw [hsmul_row, Matrix.det_updateRow_smul]
    have hW_eq :
        U.updateRow ⟨0, hm_pos⟩ (fun j => (y j) ^ m) =
        U.submatrix (finRotate m).symm id * Matrix.diagonal y := by
      ext r j
      rw [Matrix.mul_diagonal, Matrix.submatrix_apply, id_eq]
      have hrot := finRotate_symm_val m hm_pos r
      by_cases hr : r = ⟨0, hm_pos⟩
      · subst hr
        rw [Matrix.updateRow_self]
        change (y j) ^ m = (Matrix.vandermonde y) j ((finRotate m).symm ⟨0, hm_pos⟩) * y j
        rw [Matrix.vandermonde_apply, hrot]
        simp only [ite_true]
        rw [← pow_succ, Nat.sub_add_cancel hm_pos]
      · have hrval : r.val ≠ 0 := fun h0 => hr (Fin.ext h0)
        rw [Matrix.updateRow_ne hr]
        change (y j) ^ r.val = (Matrix.vandermonde y) j ((finRotate m).symm r) * y j
        rw [Matrix.vandermonde_apply, hrot]
        simp only [hrval, ite_false]
        rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hrval)]
    rw [hW_eq, Matrix.det_mul, Matrix.det_permute, Matrix.det_diagonal]
    have hsign_symm : Equiv.Perm.sign (finRotate m).symm = (-1 : ℤˣ) ^ (m - 1) := by
      change Equiv.Perm.sign (finRotate m)⁻¹ = _
      rw [Equiv.Perm.sign_inv, sign_finRotate]
    have hprod_y : ∏ j : Fin m, y j = c := by
      dsimp only [y, c]; rw [← Nat.cast_prod, prod_fin_succ_eq_factorial]
    have hsign_m : (((-1 : ℤˣ) ^ (m - 1) : ℤˣ) : ZMod p) = -1 := by
      obtain ⟨t, ht⟩ := hm_even
      have ht_pos : 1 ≤ t := by linarith
      have hm1_odd : Odd (m - 1) := by
        refine ⟨t - 1, ?_⟩
        have h1 : m = 2 * (t - 1) + 1 + 1 := by
          have := Nat.sub_add_cancel ht_pos; linarith
        rw [h1, Nat.add_sub_cancel]
      rw [hm1_odd.neg_one_pow]; simp
    rw [hsign_symm, hprod_y, hsign_m, hm_even.neg_pow, pow_succ]; ring
  have hfac_ne : (1 : ZMod p) - c ^ (m + 1) ≠ 0 := by
    intro h0
    have hcm1 : c ^ (m + 1) = 1 := (sub_eq_zero.mp h0).symm
    obtain ⟨t, ht⟩ := hm_even
    rw [ht, show t + t + 1 = 2 * t + 1 by ring, pow_succ, pow_mul, hc_sq] at hcm1
    have hsq1 : ((-1 : ZMod p) ^ t * c) ^ 2 = 1 := by rw [hcm1, one_pow]
    have hsq2 : ((-1 : ZMod p) ^ t * c) ^ 2 = -1 := by
      rw [mul_pow, ← pow_mul, mul_comm t 2, pow_mul, neg_one_sq, one_pow, one_mul, hc_sq]
    have h20 : (2 : ZMod p) = 0 := by
      have : (1 : ZMod p) = -1 := hsq1.symm.trans hsq2
      calc (2 : ZMod p) = 1 + 1 := by ring
        _ = 1 + (-1) := by conv_lhs => arg 2; rw [this]
        _ = 0 := add_neg_cancel _
    exact hodd (le_antisymm (Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 p).mp h20))
      hp.two_le)
  rw [hMp_eq, Matrix.det_mul, Matrix.det_mul, hVcol_det] at hMp0
  exact mul_ne_zero (mul_ne_zero hVrow_ne hD_ne) (mul_ne_zero hU_ne hfac_ne) hMp0

/--
Conjecture: $a(n) = 0$ if and only if $p_n \equiv 3 \pmod 4$.
- _Zhi-Wei Sun_, Aug 13 2013

Proved in the OEIS Open project, see T. Adamczewski, OEIS Open: How many conjectures can
language models turn into theorems?, [arXiv:2608.11941](https://arxiv.org/abs/2608.11941).
-/
theorem conjecture (n : ℕ) (hn : 2 ≤ n) :
    a n = 0 ↔ Nat.nth Nat.Prime (n - 1) % 4 = 3 := by
  set p : ℕ := Nat.nth Nat.Prime (n - 1)
  have hp : p.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (n - 1)
  have hodd : p ≠ 2 := by
    have h2lt : Nat.nth Nat.Prime 0 < Nat.nth Nat.Prime (n - 1) :=
      Nat.nth_strictMono Nat.infinite_setOfPred_prime
        (Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le Nat.one_lt_two hn))
    rw [Nat.nth_prime_zero_eq_two] at h2lt
    exact (ne_of_lt h2lt).symm
  obtain ⟨_, _, _, hmod4⟩ := odd_prime_arith hp hodd
  constructor
  · intro ha0
    rcases hmod4 with h1 | h3
    · exact absurd ha0 (det_legendreMatrix_ne_zero_of_mod_four_eq_one hp h1)
    · exact h3
  · exact det_legendreMatrix_eq_zero_of_mod_four_eq_three hp

end OeisA226163

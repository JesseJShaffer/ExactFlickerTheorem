import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Peg Board Point #15 — Eswarathasan–Levine Inclusion Theorem via Wave-`t` Pairing

Clean-room Lean 4.36 formalization matching upstream:
- `FormalConjectures/Wikipedia/EswarathasanLevineConjecture.lean`
  (`EswarathasanLevineConjecture.harmonicNumDivisibleSet`,
   `EswarathasanLevineConjecture.eswarathasan_levine_three_elements_subset`)

Pure discrete `ℕ / ℤ / ℚ / ZMod p` proof using:
1. A clean `p`-adic numerator divisibility witness `pDivisibleRat p k q` closed under `0`,
   addition, `Finset.sum`, and division by `p` (from `k = 2` to `k = 1`).
2. Wolstenholme's theorem `pDivisibleRat p 2 (harmonic (p - 1))` for prime `p ≥ 5` via symmetric
   pairing `k ↔ p - k` and vanishing of `∑ x : ZMod p, x ^ 2 = 0` (`p - 1 ≥ 4 ∤ 2`).
3. EFT `#010` Wave-`t` grid pairing: each non-multiple wave sum
   `waveSum p t = ∑ r ∈ Ico 1 p, (t * p + r)⁻¹` satisfies `pDivisibleRat p 1 (waveSum p t)`
   via `1/(t*p + r) + 1/(t*p + (p - r)) = (2*t + 1)*p / ((t*p + r)*(t*p + p - r))`.
4. Exact decomposition `harmonic (m * p) = (1 / p) * harmonic m + ∑ t ∈ range m, waveSum p t`,
   yielding `{p - 1, p ^ 2 - p, p ^ 2 - 1} ⊆ harmonicNumDivisibleSet p`.
-/

namespace EswarathasanLevineConjecture

/-- Verbatim upstream definition from `FormalConjectures/Wikipedia/EswarathasanLevineConjecture.lean`. -/
def harmonicNumDivisibleSet (p : ℕ) : Set ℕ :=
  {n : ℕ | 1 ≤ n ∧ (p : ℤ) ∣ (harmonic n).num}

/-- Elementary witness that `q : ℚ` can be written as `a / b` with `p ^ k ∣ a` and `gcd(p, b) = 1`. -/
private def pDivisibleRat (p k : ℕ) (q : ℚ) : Prop :=
  ∃ (a : ℤ) (b : ℕ), b ≠ 0 ∧ Nat.Coprime p b ∧ q = (a : ℚ) / (b : ℚ) ∧ ((p ^ k : ℕ) : ℤ) ∣ a

private theorem pDivisibleRat_zero (p k : ℕ) : pDivisibleRat p k 0 := by
  refine ⟨0, 1, by norm_num, Nat.coprime_one_right p, by simp, dvd_zero _⟩

private theorem pDivisibleRat_add {p k : ℕ} {q₁ q₂ : ℚ}
    (h₁ : pDivisibleRat p k q₁) (h₂ : pDivisibleRat p k q₂) :
    pDivisibleRat p k (q₁ + q₂) := by
  obtain ⟨a₁, b₁, hb₁, hcop₁, hq₁, hd₁⟩ := h₁
  obtain ⟨a₂, b₂, hb₂, hcop₂, hq₂, hd₂⟩ := h₂
  refine ⟨a₁ * (b₂ : ℤ) + a₂ * (b₁ : ℤ), b₁ * b₂, mul_ne_zero hb₁ hb₂,
    hcop₁.mul_right hcop₂, ?_, dvd_add (dvd_mul_of_dvd_left hd₁ _) (dvd_mul_of_dvd_left hd₂ _)⟩
  have hb₁q : (b₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb₁
  have hb₂q : (b₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb₂
  rw [hq₁, hq₂, div_add_div _ _ hb₁q hb₂q]
  push_cast
  ring

private theorem pDivisibleRat_sum {ι : Type*} {p k : ℕ} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, pDivisibleRat p k (f i)) :
    pDivisibleRat p k (∑ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty =>
    simpa using pDivisibleRat_zero p k
  | cons x s hx ih =>
    rw [Finset.sum_cons]
    exact pDivisibleRat_add (hf x (Finset.mem_cons_self x s))
      (ih fun i hi => hf i (Finset.mem_cons_of_mem hi))

private theorem pDivisibleRat_div_p {p : ℕ} {q : ℚ} (hp : p ≠ 0)
    (hq : pDivisibleRat p 2 q) : pDivisibleRat p 1 ((p : ℚ)⁻¹ * q) := by
  obtain ⟨a, b, hb, hcop, hq_eq, hd⟩ := hq
  obtain ⟨c, hc⟩ := hd
  refine ⟨(p : ℤ) * c, b, hb, hcop, ?_, ?_⟩
  · have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp
    rw [hq_eq, hc]
    push_cast
    field_simp [hpq]
  · rw [pow_one]
    exact dvd_mul_right (p : ℤ) c

private theorem pDivisibleRat_mono_one {p : ℕ} {q : ℚ}
    (hq : pDivisibleRat p 2 q) : pDivisibleRat p 1 q := by
  obtain ⟨a, b, hb, hcop, hq_eq, hd⟩ := hq
  refine ⟨a, b, hb, hcop, hq_eq, ?_⟩
  have h1 : ((p ^ 1 : ℕ) : ℤ) ∣ ((p ^ 2 : ℕ) : ℤ) := by
    rw [pow_one, sq, Nat.cast_mul]
    exact dvd_mul_right _ _
  exact h1.trans hd

private theorem pDivisibleRat_dvd_num {p k : ℕ} {q : ℚ}
    (hq : pDivisibleRat p k q) : ((p ^ k : ℕ) : ℤ) ∣ q.num := by
  obtain ⟨a, b, hb, hcop, hq_eq, hd⟩ := hq
  have hq_rat : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
  have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hb_ne : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb
  have hcross_q : (q.num : ℚ) * (b : ℚ) = (a : ℚ) * (q.den : ℚ) := by
    have hEq : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / (b : ℚ) := hq_rat.symm.trans hq_eq
    exact (div_eq_div_iff hden_ne hb_ne).mp hEq
  have hcross : q.num * (b : ℤ) = a * (q.den : ℤ) := by
    exact_mod_cast hcross_q
  have hdvd_mul : ((p ^ k : ℕ) : ℤ) ∣ q.num * (b : ℤ) := by
    rw [hcross]
    exact dvd_mul_of_dvd_left hd (q.den : ℤ)
  have hcop_pow : Nat.Coprime (p ^ k) b := hcop.pow_left k
  have hiscop : IsCoprime ((p ^ k : ℕ) : ℤ) (b : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop_pow
  exact hiscop.dvd_of_dvd_mul_right hdvd_mul

private theorem sum_range_eq_sum_univ_zmod {p : ℕ} [NeZero p] (f : ZMod p → ZMod p) :
    ∑ r ∈ Finset.range p, f (r : ZMod p) = ∑ x : ZMod p, f x := by
  rw [← Fin.sum_univ_eq_sum_range (fun r => f (r : ZMod p)) p]
  refine Fintype.sum_equiv (ZMod.finEquiv p).toEquiv _ _ fun i => ?_
  have hval : ((ZMod.finEquiv p) i).val = i.val := by
    cases p with
    | zero => exact absurd rfl (NeZero.ne 0)
    | succ n => rfl
  have hcast : ((i.val : ℕ) : ZMod p) = ZMod.finEquiv p i := by
    rw [← hval, ZMod.natCast_zmod_val]
  exact congrArg f hcast

private theorem sum_sq_zmod_eq_zero {p : ℕ} [NeZero p] (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∑ x : ZMod p, x ^ 2 = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime hp]
  have hndvd : ¬ (p - 1 ∣ 2) := by
    intro hdvd
    have hle : p - 1 ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    have hsub : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_le
    linarith
  have hg2_ne_one : ((g : ZMod p) ^ 2) ≠ 1 := by
    intro h1
    apply hndvd
    rw [← hord]
    refine orderOf_dvd_of_pow_eq_one ?_
    ext
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using h1
  have hmul : (g : ZMod p) ^ 2 * ∑ x : ZMod p, x ^ 2 = ∑ x : ZMod p, x ^ 2 := by
    rw [Finset.mul_sum]
    have h1 : ∑ x : ZMod p, (g : ZMod p) ^ 2 * x ^ 2 =
        ∑ x : ZMod p, ((g : ZMod p) * x) ^ 2 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [mul_pow]
    rw [h1]
    exact Fintype.sum_equiv (Units.mulLeft g) _ _ (fun _ => rfl)
  have hdiff : ((g : ZMod p) ^ 2 - 1) * ∑ x : ZMod p, x ^ 2 = 0 := by
    rw [sub_mul, one_mul, hmul, sub_self]
  exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hg2_ne_one)

private theorem harmonic_eq_sum_Ico (n : ℕ) :
    harmonic n = ∑ k ∈ Finset.Ico 1 (n + 1), (k : ℚ)⁻¹ := by
  unfold harmonic
  refine Finset.sum_nbij (· + 1) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_range] at hi
    simp only [Finset.mem_Ico]
    exact ⟨Nat.succ_pos i, Nat.succ_lt_succ hi⟩
  · intro a _ b _ hab
    exact Nat.succ.inj hab
  · intro y hy
    simp only [Finset.mem_coe, Finset.mem_Ico] at hy
    refine ⟨y - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr ?_), Nat.sub_add_cancel hy.1⟩
    have h1 : y - 1 + 1 = y := Nat.sub_add_cancel hy.1
    linarith [hy.2]
  · intro i _
    rfl

private theorem sum_Ico_reflect {α : Type*} [AddCommMonoid α] (p : ℕ) (f : ℕ → α) :
    ∑ k ∈ Finset.Ico 1 p, f (p - k) = ∑ k ∈ Finset.Ico 1 p, f k := by
  refine Finset.sum_nbij (fun k => p - k) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro k hk
    simp only [Finset.mem_Ico] at hk ⊢
    have h1 : p - k + k = p := Nat.sub_add_cancel (le_of_lt hk.2)
    exact ⟨by linarith, by linarith⟩
  · intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_Ico] at ha hb
    have h1 : p - a + a = p := Nat.sub_add_cancel (le_of_lt ha.2)
    have h2 : p - b + b = p := Nat.sub_add_cancel (le_of_lt hb.2)
    linarith
  · intro y hy
    simp only [Finset.mem_coe, Finset.mem_Ico] at hy
    have h1 : p - y + y = p := Nat.sub_add_cancel (le_of_lt hy.2)
    refine ⟨p - y, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by linarith, by linarith⟩), ?_⟩
    have h2 : p - (p - y) + (p - y) = p := Nat.sub_add_cancel (by linarith)
    linarith

private theorem coprime_factorial_of_lt {p : ℕ} (hp : p.Prime) :
    ∀ n : ℕ, n < p → Nat.Coprime p (Nat.factorial n)
  | 0, _ => Nat.coprime_one_right p
  | n + 1, hn => by
    rw [Nat.factorial_succ]
    have hcop_succ : Nat.Coprime p (n + 1) :=
      hp.coprime_iff_not_dvd.mpr fun hd => by linarith [Nat.le_of_dvd (Nat.succ_pos n) hd]
    exact hcop_succ.mul_right (coprime_factorial_of_lt hp n (lt_trans (Nat.lt_succ_self n) hn))

/-- Wolstenholme's theorem: for any prime `p ≥ 5`, `H_{p - 1}` has numerator divisible by `p ^ 2`
with denominator coprime to `p`. -/
theorem wolstenholme_pDivisibleRat {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    pDivisibleRat p 2 (harmonic (p - 1)) := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  set F := Nat.factorial (p - 1)
  have hF_pos : 0 < F := Nat.factorial_pos (p - 1)
  have hF_ne0 : F ≠ 0 := ne_of_gt hF_pos
  have hcop_p_F : Nat.Coprime p F :=
    coprime_factorial_of_lt hp (p - 1) (Nat.sub_lt hp.pos zero_lt_one)
  have hcop_p_2 : Nat.Coprime p 2 := by
    rw [Nat.coprime_comm]
    exact (Nat.coprime_primes Nat.prime_two hp).mpr (by linarith)
  have hcop_den : Nat.Coprime p (2 * F ^ 2) := hcop_p_2.mul_right (hcop_p_F.pow_right 2)
  have hden_ne0 : 2 * F ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hF_ne0)
  have hH_eq : harmonic (p - 1) = ∑ k ∈ Finset.Ico 1 p, (k : ℚ)⁻¹ := by
    rw [harmonic_eq_sum_Ico, Nat.sub_add_cancel hp.one_le]
  have h2H : 2 * harmonic (p - 1) =
      (p : ℚ) * ∑ k ∈ Finset.Ico 1 p, ((k : ℚ) * ((p - k : ℕ) : ℚ))⁻¹ := by
    have hrefl : harmonic (p - 1) = ∑ k ∈ Finset.Ico 1 p, ((p - k : ℕ) : ℚ)⁻¹ := by
      rw [hH_eq, sum_Ico_reflect p (fun k => (k : ℚ)⁻¹)]
    calc
      2 * harmonic (p - 1) = harmonic (p - 1) + harmonic (p - 1) := by ring
      _ = ∑ k ∈ Finset.Ico 1 p, (k : ℚ)⁻¹ + ∑ k ∈ Finset.Ico 1 p, ((p - k : ℕ) : ℚ)⁻¹ :=
            congrArg₂ (· + ·) hH_eq hrefl
      _ = ∑ k ∈ Finset.Ico 1 p, ((k : ℚ)⁻¹ + ((p - k : ℕ) : ℚ)⁻¹) :=
            (Finset.sum_add_distrib).symm
      _ = ∑ k ∈ Finset.Ico 1 p, (p : ℚ) * ((k : ℚ) * ((p - k : ℕ) : ℚ))⁻¹ := by
            refine Finset.sum_congr rfl fun k hk => ?_
            simp only [Finset.mem_Ico] at hk
            have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith)
            have hpk_pos : 0 < p - k := Nat.sub_pos_of_lt hk.2
            have hpk_ne : ((p - k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hpk_pos)
            have hadd : (k : ℚ) + ((p - k : ℕ) : ℚ) = (p : ℚ) := by
              exact_mod_cast (Nat.add_sub_of_le (le_of_lt hk.2))
            field_simp [hk_ne, hpk_ne]
            linarith
      _ = (p : ℚ) * ∑ k ∈ Finset.Ico 1 p, ((k : ℚ) * ((p - k : ℕ) : ℚ))⁻¹ := by
            rw [Finset.mul_sum]
  set A : ℕ := ∑ k ∈ Finset.Ico 1 p, (F / k) * (F / (p - k))
  have hA_rat : (A : ℚ) = (F : ℚ) ^ 2 * ∑ k ∈ Finset.Ico 1 p, ((k : ℚ) * ((p - k : ℕ) : ℚ))⁻¹ := by
    rw [Finset.mul_sum]
    push_cast [A]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_Ico] at hk
    have hk_le : k ≤ p - 1 := by
      have h1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_le
      linarith
    have hpk_le : p - k ≤ p - 1 := by
      have h1 : p - k + k = p := Nat.sub_add_cancel (le_of_lt hk.2)
      have h2 : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_le
      linarith
    have hk_dvd : k ∣ F := Nat.dvd_factorial hk.1 hk_le
    have hpk_dvd : p - k ∣ F := Nat.dvd_factorial (Nat.sub_pos_of_lt hk.2) hpk_le
    have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith)
    have hpk_ne : ((p - k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (Nat.sub_pos_of_lt hk.2))
    rw [Nat.cast_div hk_dvd hk_ne, Nat.cast_div hpk_dvd hpk_ne]
    field_simp [hk_ne, hpk_ne]
  have hH_frac : harmonic (p - 1) = (((p * A : ℕ) : ℤ) : ℚ) / ((2 * F ^ 2 : ℕ) : ℚ) := by
    have hFq : (F : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hF_ne0
    have h1 : ((2 * F ^ 2 : ℕ) : ℚ) * harmonic (p - 1) = (p : ℚ) * (A : ℚ) := by
      calc
        ((2 * F ^ 2 : ℕ) : ℚ) * harmonic (p - 1)
            = (F : ℚ) ^ 2 * (2 * harmonic (p - 1)) := by push_cast; ring
        _ = (p : ℚ) * ((F : ℚ) ^ 2 * ∑ k ∈ Finset.Ico 1 p, ((k : ℚ) * ((p - k : ℕ) : ℚ))⁻¹) := by
              rw [h2H]; ring
        _ = (p : ℚ) * (A : ℚ) := by rw [← hA_rat]
    have hden_q : ((2 * F ^ 2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hden_ne0
    rw [eq_div_iff hden_q]
    push_cast at h1 ⊢
    linarith
  have hp_dvd_A : p ∣ A := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast [A]
    have hterm : ∀ k ∈ Finset.Ico 1 p,
        ((F / k : ℕ) : ZMod p) * ((F / (p - k) : ℕ) : ZMod p) =
          -(F : ZMod p) ^ 2 * ((k : ZMod p)⁻¹) ^ 2 := by
      intro k hk
      simp only [Finset.mem_Ico] at hk
      have hk_le : k ≤ p - 1 := by
        have h1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_le
        linarith
      have hpk_le : p - k ≤ p - 1 := by
        have h1 : p - k + k = p := Nat.sub_add_cancel (le_of_lt hk.2)
        have h2 : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_le
        linarith
      have hk_dvd : k ∣ F := Nat.dvd_factorial hk.1 hk_le
      have hpk_dvd : p - k ∣ F := Nat.dvd_factorial (Nat.sub_pos_of_lt hk.2) hpk_le
      have hk_nz : (k : ZMod p) ≠ 0 := by
        intro h0
        have hd : p ∣ k := (ZMod.natCast_eq_zero_iff k p).1 h0
        have hle : p ≤ k := Nat.le_of_dvd (by linarith) hd
        linarith
      have hpk_cast : ((p - k : ℕ) : ZMod p) = -(k : ZMod p) := by
        rw [Nat.cast_sub (le_of_lt hk.2), ZMod.natCast_self, zero_sub]
      have hFk : ((F / k : ℕ) : ZMod p) = (F : ZMod p) * (k : ZMod p)⁻¹ := by
        have hmul : ((F / k : ℕ) : ZMod p) * (k : ZMod p) = (F : ZMod p) := by
          have := congrArg (Nat.cast : ℕ → ZMod p) (Nat.div_mul_cancel hk_dvd)
          simpa only [Nat.cast_mul] using this
        calc
          ((F / k : ℕ) : ZMod p) = ((F / k : ℕ) : ZMod p) * (k : ZMod p) * (k : ZMod p)⁻¹ := by
            rw [mul_assoc, mul_inv_cancel₀ hk_nz, mul_one]
          _ = (F : ZMod p) * (k : ZMod p)⁻¹ := by rw [hmul]
      have hFpk : ((F / (p - k) : ℕ) : ZMod p) = -(F : ZMod p) * (k : ZMod p)⁻¹ := by
        have hpk_nz : ((p - k : ℕ) : ZMod p) ≠ 0 := by
          rw [hpk_cast]
          exact neg_ne_zero.mpr hk_nz
        have hmul : ((F / (p - k) : ℕ) : ZMod p) * ((p - k : ℕ) : ZMod p) = (F : ZMod p) := by
          have := congrArg (Nat.cast : ℕ → ZMod p) (Nat.div_mul_cancel hpk_dvd)
          simpa only [Nat.cast_mul] using this
        calc
          ((F / (p - k) : ℕ) : ZMod p)
              = ((F / (p - k) : ℕ) : ZMod p) * ((p - k : ℕ) : ZMod p) * ((p - k : ℕ) : ZMod p)⁻¹ := by
                rw [mul_assoc, mul_inv_cancel₀ hpk_nz, mul_one]
          _ = (F : ZMod p) * (-(k : ZMod p))⁻¹ := by rw [hmul, hpk_cast]
          _ = -(F : ZMod p) * (k : ZMod p)⁻¹ := by rw [inv_neg]; ring
      rw [hFk, hFpk]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hsum_inv_sq : ∑ k ∈ Finset.Ico 1 p, ((k : ZMod p)⁻¹) ^ 2 = ∑ x : ZMod p, x ^ 2 := by
      have h1 : ∑ k ∈ Finset.Ico 1 p, ((k : ZMod p)⁻¹) ^ 2 =
          ∑ k ∈ Finset.range p, ((k : ZMod p)⁻¹) ^ 2 := by
        have hsplit : Finset.range p = insert 0 (Finset.Ico 1 p) := by
          ext x
          simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
          constructor
          · intro hx
            cases x with
            | zero => exact Or.inl rfl
            | succ m => exact Or.inr ⟨Nat.succ_pos m, hx⟩
          · rintro (rfl | ⟨_, hx⟩)
            · exact hp.pos
            · exact hx
        have h0_not : (0 : ℕ) ∉ Finset.Ico 1 p := by simp
        rw [hsplit, Finset.sum_insert h0_not, Nat.cast_zero, inv_zero, zero_pow (by norm_num),
          zero_add]
      rw [h1, sum_range_eq_sum_univ_zmod (fun x : ZMod p => (x⁻¹) ^ 2)]
      exact Fintype.sum_equiv (Equiv.inv (ZMod p)) _ _ (fun _ => rfl)
    rw [hsum_inv_sq, sum_sq_zmod_eq_zero hp hp5, mul_zero]
  refine ⟨((p * A : ℕ) : ℤ), 2 * F ^ 2, hden_ne0, hcop_den, hH_frac, ?_⟩
  obtain ⟨B, hB⟩ := hp_dvd_A
  refine ⟨(B : ℤ), ?_⟩
  rw [hB]
  push_cast
  ring

/-- The EFT `#010` Wave-`t` non-multiple harmonic slice `∑_{r=1}^{p-1} 1 / (t * p + r)`. -/
private def waveSum (p t : ℕ) : ℚ :=
  ∑ r ∈ Finset.Ico 1 p, ((t * p + r : ℕ) : ℚ)⁻¹

/-- Every wave slice `waveSum p t` has `p`-divisible numerator and `p`-coprime denominator via
symmetric pairing `r ↔ p - r`. -/
private theorem waveSum_pDivisibleRat {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (t : ℕ) :
    pDivisibleRat p 1 (waveSum p t) := by
  have hcop_p_2 : Nat.Coprime p 2 := by
    rw [Nat.coprime_comm]
    exact (Nat.coprime_primes Nat.prime_two hp).mpr (by linarith)
  have h2W : 2 * waveSum p t =
      ∑ r ∈ Finset.Ico 1 p,
        (((2 * t + 1) * p : ℕ) : ℚ) / (((t * p + r) * (t * p + (p - r)) : ℕ) : ℚ) := by
    have hrefl : waveSum p t = ∑ r ∈ Finset.Ico 1 p, ((t * p + (p - r) : ℕ) : ℚ)⁻¹ := by
      unfold waveSum
      exact (sum_Ico_reflect p (fun r => ((t * p + r : ℕ) : ℚ)⁻¹)).symm
    calc
      2 * waveSum p t = waveSum p t + waveSum p t := by ring
      _ = ∑ r ∈ Finset.Ico 1 p, ((t * p + r : ℕ) : ℚ)⁻¹ +
            ∑ r ∈ Finset.Ico 1 p, ((t * p + (p - r) : ℕ) : ℚ)⁻¹ :=
            congrArg₂ (· + ·) rfl hrefl
      _ = ∑ r ∈ Finset.Ico 1 p, (((t * p + r : ℕ) : ℚ)⁻¹ + ((t * p + (p - r) : ℕ) : ℚ)⁻¹) :=
            (Finset.sum_add_distrib).symm
      _ = ∑ r ∈ Finset.Ico 1 p,
            (((2 * t + 1) * p : ℕ) : ℚ) / (((t * p + r) * (t * p + (p - r)) : ℕ) : ℚ) := by
            refine Finset.sum_congr rfl fun r hr => ?_
            simp only [Finset.mem_Ico] at hr
            have ha_ne : ((t * p + r : ℕ) : ℚ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (ne_of_gt (Nat.add_pos_right (t * p) hr.1))
            have hpr_pos : 0 < p - r := Nat.sub_pos_of_lt hr.2
            have hb_ne : ((t * p + (p - r) : ℕ) : ℚ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (ne_of_gt (Nat.add_pos_right (t * p) hpr_pos))
            have hsum_nat : (t * p + r) + (t * p + (p - r)) = (2 * t + 1) * p := by
              have h1 : p - r + r = p := Nat.sub_add_cancel (le_of_lt hr.2)
              linarith
            have hsum_q : ((t * p + r : ℕ) : ℚ) + ((t * p + (p - r) : ℕ) : ℚ) =
                (((2 * t + 1) * p : ℕ) : ℚ) := by
              exact_mod_cast hsum_nat
            rw [← one_div, ← one_div, div_add_div _ _ ha_ne hb_ne, one_mul, mul_one, add_comm,
              hsum_q]
            congr 1
            exact (Nat.cast_mul _ _).symm
  have hW_eq : waveSum p t =
      ∑ r ∈ Finset.Ico 1 p,
        ((((2 * t + 1) * p : ℕ) : ℤ) : ℚ) / ((2 * (t * p + r) * (t * p + (p - r)) : ℕ) : ℚ) := by
    have hmul : (2 : ℚ) * waveSum p t =
        (2 : ℚ) * ∑ r ∈ Finset.Ico 1 p,
          ((((2 * t + 1) * p : ℕ) : ℤ) : ℚ) / ((2 * (t * p + r) * (t * p + (p - r)) : ℕ) : ℚ) := by
      rw [h2W, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      have h2_ne : (2 : ℚ) ≠ 0 := by norm_num
      have hcast_den : ((2 * (t * p + r) * (t * p + (p - r)) : ℕ) : ℚ) =
          2 * (((t * p + r) * (t * p + (p - r)) : ℕ) : ℚ) := by
        rw [mul_assoc, Nat.cast_mul, Nat.cast_ofNat]
      rw [hcast_den, Int.cast_natCast, ← mul_div_assoc, mul_div_mul_left _ _ h2_ne]
    linarith
  rw [hW_eq]
  refine pDivisibleRat_sum (Finset.Ico 1 p) _ fun r hr => ?_
  simp only [Finset.mem_Ico] at hr
  have hpr_pos : 0 < p - r := Nat.sub_pos_of_lt hr.2
  have hpr_lt : p - r < p := by
    have h1 : p - r + r = p := Nat.sub_add_cancel (le_of_lt hr.2)
    linarith
  have hcop_r : Nat.Coprime p r :=
    hp.coprime_iff_not_dvd.mpr fun hd => by linarith [Nat.le_of_dvd (by linarith) hd]
  have hcop_pr : Nat.Coprime p (p - r) :=
    hp.coprime_iff_not_dvd.mpr fun hd => by linarith [Nat.le_of_dvd hpr_pos hd]
  have hcop_left : Nat.Coprime p (t * p + r) := by
    rw [add_comm, mul_comm, Nat.coprime_add_mul_left_right]
    exact hcop_r
  have hcop_right : Nat.Coprime p (t * p + (p - r)) := by
    rw [add_comm, mul_comm, Nat.coprime_add_mul_left_right]
    exact hcop_pr
  have hcop_b : Nat.Coprime p (2 * (t * p + r) * (t * p + (p - r))) :=
    (hcop_p_2.mul_right hcop_left).mul_right hcop_right
  have hb_ne0 : 2 * (t * p + r) * (t * p + (p - r)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (ne_of_gt (Nat.add_pos_right (t * p) hr.1)))
      (ne_of_gt (Nat.add_pos_right (t * p) hpr_pos))
  refine ⟨(((2 * t + 1) * p : ℕ) : ℤ), 2 * (t * p + r) * (t * p + (p - r)), hb_ne0, hcop_b,
    rfl, ?_⟩
  rw [pow_one, Nat.cast_mul]
  exact dvd_mul_left (p : ℤ) ((2 * t + 1 : ℕ) : ℤ)

private theorem harmonic_add_wave {p m : ℕ} (hp : 1 ≤ p) :
    harmonic (m * p + (p - 1)) = harmonic (m * p) + waveSum p m := by
  unfold harmonic waveSum
  rw [Finset.sum_range_add]
  congr 1
  refine Finset.sum_nbij (· + 1) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_range] at hi
    simp only [Finset.mem_Ico]
    have h1 : p - 1 + 1 = p := Nat.sub_add_cancel hp
    exact ⟨Nat.succ_pos i, by linarith⟩
  · intro a _ b _ hab
    exact Nat.succ.inj hab
  · intro r hr
    simp only [Finset.mem_coe, Finset.mem_Ico] at hr
    have h1 : r - 1 + 1 = r := Nat.sub_add_cancel hr.1
    have h2 : p - 1 + 1 = p := Nat.sub_add_cancel hp
    exact ⟨r - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by linarith)), h1⟩
  · intro i _
    rw [add_assoc]

/-- Exact `#010` Wave-`t` decomposition of `harmonic (m * p)`. -/
private theorem harmonic_mul_eq (p : ℕ) (hp : 1 ≤ p) :
    ∀ m : ℕ, harmonic (m * p) = (p : ℚ)⁻¹ * harmonic m + ∑ t ∈ Finset.range m, waveSum p t
  | 0 => by simp [harmonic]
  | m + 1 => by
    have hmp : (m + 1) * p = (m * p + (p - 1)) + 1 := by
      have h1 : p - 1 + 1 = p := Nat.sub_add_cancel hp
      linarith
    have hstep : harmonic ((m + 1) * p) =
        harmonic (m * p + (p - 1)) + (((m + 1) * p : ℕ) : ℚ)⁻¹ := by
      conv_lhs => rw [hmp]
      unfold harmonic
      rw [Finset.sum_range_succ, ← hmp]
    rw [hstep, harmonic_add_wave hp, harmonic_mul_eq p hp m, Finset.sum_range_succ]
    have hhm : harmonic (m + 1) = harmonic m + ((m + 1 : ℕ) : ℚ)⁻¹ := by
      unfold harmonic
      rw [Finset.sum_range_succ]
    rw [hhm, Nat.cast_mul, mul_inv]
    ring

/--
Eswarathasan–Levine inclusion theorem (1991): every prime `p ≥ 5` satisfies
`{p - 1, p^2 - p, p^2 - 1} ⊆ harmonicNumDivisibleSet p`.
-/
theorem eswarathasan_levine_three_elements_subset {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ({p - 1, p ^ 2 - p, p ^ 2 - 1} : Set ℕ) ⊆ harmonicNumDivisibleSet p := by
  have hw2 : pDivisibleRat p 2 (harmonic (p - 1)) := wolstenholme_pDivisibleRat hp hp5
  have h1 : pDivisibleRat p 1 (harmonic (p - 1)) := pDivisibleRat_mono_one hw2
  have h2 : pDivisibleRat p 1 (harmonic (p ^ 2 - p)) := by
    have hidx : p ^ 2 - p = (p - 1) * p := by
      have h1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_le
      have h2 : p ≤ p ^ 2 := by nlinarith
      have h3 : p ^ 2 - p + p = p ^ 2 := Nat.sub_add_cancel h2
      nlinarith
    rw [hidx, harmonic_mul_eq p hp.one_le (p - 1)]
    exact pDivisibleRat_add (pDivisibleRat_div_p hp.ne_zero hw2)
      (pDivisibleRat_sum (Finset.range (p - 1)) (waveSum p) fun t _ =>
        waveSum_pDivisibleRat hp hp5 t)
  have h3 : pDivisibleRat p 1 (harmonic (p ^ 2 - 1)) := by
    have hidx : p ^ 2 - 1 = (p - 1) * p + (p - 1) := by
      have h1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_le
      have h2 : 1 ≤ p ^ 2 := by nlinarith
      have h3 : p ^ 2 - 1 + 1 = p ^ 2 := Nat.sub_add_cancel h2
      nlinarith
    have hidx2 : p ^ 2 - p = (p - 1) * p := by
      have h1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_le
      have h2 : p ≤ p ^ 2 := by nlinarith
      have h3 : p ^ 2 - p + p = p ^ 2 := Nat.sub_add_cancel h2
      nlinarith
    rw [hidx, harmonic_add_wave hp.one_le, ← hidx2]
    exact pDivisibleRat_add h2 (waveSum_pDivisibleRat hp hp5 (p - 1))
  intro n hn
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
  rcases hn with rfl | rfl | rfl
  · refine ⟨?_, ?_⟩
    · have hsub : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_le
      linarith
    · simpa only [pow_one] using pDivisibleRat_dvd_num h1
  · refine ⟨?_, ?_⟩
    · have hsub : p ^ 2 - p + p = p ^ 2 := Nat.sub_add_cancel (by nlinarith)
      nlinarith
    · simpa only [pow_one] using pDivisibleRat_dvd_num h2
  · refine ⟨?_, ?_⟩
    · have hsub : p ^ 2 - 1 + 1 = p ^ 2 := Nat.sub_add_cancel (by nlinarith)
      nlinarith
    · simpa only [pow_one] using pDivisibleRat_dvd_num h3

end EswarathasanLevineConjecture

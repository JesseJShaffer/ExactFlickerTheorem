import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

set_option autoImplicit false

/-!
# Peg Board Points #72–#73 — Erdős Problem 436 (Consecutive Power Residues)

Unconditional Lean 4.36 proofs of two unclaimed variants from
`FormalConjectures/ErdosProblems/436.lean`:

1. `Erdos436.erdos_436.variants.two_two : Λ 2 2 = 9` (Lehmer–Lehmer 1962)
2. `Erdos436.erdos_436.variants.even_three : ∀ k ≥ 2, Even k → Λ k 3 = ⊤` (Lehmer–Lehmer 1962)

Definitions (`IsPowerResidue`, `r`, `runLimsup`, `Λ`) match `ErdosProblems/436.lean` verbatim.
-/

open Filter

namespace Erdos436

/-- `IsPowerResidue k p a` means that $a$ is a $k$th power residue modulo $p$, that is,
$p \nmid a$ and $a \equiv x^k \pmod{p}$ for some $x$. -/
def IsPowerResidue (k p a : ℕ) : Prop :=
  (a : ZMod p) ≠ 0 ∧ ∃ x : ZMod p, x ^ k = a

/-- `r k m p` is the least $r \geq 1$ such that $r, r + 1, \ldots, r + m - 1$ are all $k$th
power residues modulo $p$, or `⊤` if there is no such $r$. -/
noncomputable def r (k m p : ℕ) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : 1 ≤ n ∧ ∀ i < m, IsPowerResidue k p (n + i)), (n : ℕ∞)

/-- $\Lambda(k, m) = \limsup_{p \to \infty} r(k, m, p)$, where $p$ runs over the primes. -/
noncomputable def runLimsup (k m : ℕ) : ℕ∞ :=
  limsup (r k m) (atTop ⊓ 𝓟 {p | p.Prime})

@[inherit_doc] local notation "Λ" => runLimsup

private lemma primeFilter_neBot : (atTop ⊓ 𝓟 {p : ℕ | p.Prime}).NeBot := by
  rw [Filter.inf_principal_neBot_iff]
  intro s hs
  rw [Filter.mem_atTop_sets] at hs
  rcases hs with ⟨N, hN⟩
  obtain ⟨p, hpN, hpPrime⟩ := Nat.exists_infinite_primes N
  exact ⟨p, hN p hpN, hpPrime⟩

private lemma prime_seven : Nat.Prime 7 := by
  rw [Nat.prime_def_lt']
  refine ⟨by norm_num, fun m hm2 hm7 hd => ?_⟩
  have hle : m ≤ 6 := Nat.lt_succ_iff.mp hm7
  interval_cases m <;> rcases hd with ⟨k, hk⟩
  · have : k ≤ 3 := by linarith
    interval_cases k <;> norm_num at hk
  · have : k ≤ 2 := by linarith
    interval_cases k <;> norm_num at hk
  · have : k ≤ 1 := by linarith
    interval_cases k <;> norm_num at hk
  · have : k ≤ 1 := by linarith
    interval_cases k <;> norm_num at hk
  · have : k ≤ 1 := by linarith
    interval_cases k <;> norm_num at hk

private lemma natCast_zmod_ne_zero_of_lt {p a : ℕ} (ha0 : 0 < a) (hap : a < p) :
    (a : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ a := (ZMod.natCast_eq_zero_iff a p).mp h
  exact absurd (Nat.le_of_dvd ha0 hdvd) (not_le.mpr hap)

private lemma isPowerResidue_two_of_legendre_one {p a : ℕ} [Fact p.Prime]
    (ha0 : (a : ZMod p) ≠ 0) (hleg : legendreSym p (a : ℤ) = 1) :
    IsPowerResidue 2 p a := by
  refine ⟨ha0, ?_⟩
  have hcast : ((a : ℤ) : ZMod p) ≠ 0 := by simpa using ha0
  have hsq : IsSquare ((a : ℤ) : ZMod p) := (legendreSym.eq_one_iff p hcast).mp hleg
  rcases hsq with ⟨x, hx⟩
  refine ⟨x, ?_⟩
  simpa [sq] using hx.symm

private lemma not_isPowerResidue_two_of_legendre_neg_one {p a : ℕ} [Fact p.Prime]
    (hleg : legendreSym p (a : ℤ) = -1) :
    ¬ IsPowerResidue 2 p a := by
  intro h
  rcases h with ⟨_, x, hx⟩
  have hsq : IsSquare ((a : ℤ) : ZMod p) := ⟨x, by simpa [sq] using hx.symm⟩
  exact ((legendreSym.eq_neg_one_iff p).mp hleg) hsq

private lemma isPowerResidue_two_sq {p m : ℕ} (hm0 : 0 < m * m) (hmp : m * m < p) :
    IsPowerResidue 2 p (m * m) := by
  refine ⟨natCast_zmod_ne_zero_of_lt hm0 hmp, (m : ZMod p), ?_⟩
  push_cast
  ring

private lemma r_two_two_le_nine {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p) :
    r 2 2 p ≤ 9 := by
  have : Fact p.Prime := ⟨hp⟩
  have h1 : IsPowerResidue 2 p 1 := by
    have := isPowerResidue_two_sq (p := p) (m := 1) (by norm_num) (by linarith)
    simpa using this
  have h4 : IsPowerResidue 2 p 4 := by
    have := isPowerResidue_two_sq (p := p) (m := 2) (by norm_num) (by linarith)
    simpa using this
  have h9 : IsPowerResidue 2 p 9 := by
    have := isPowerResidue_two_sq (p := p) (m := 3) (by norm_num) (by linarith)
    simpa using this
  have h2nz : ((2 : ℕ) : ZMod p) ≠ 0 := natCast_zmod_ne_zero_of_lt (by norm_num) (by linarith)
  have h5nz : ((5 : ℕ) : ZMod p) ≠ 0 := natCast_zmod_ne_zero_of_lt (by norm_num) (by linarith)
  have h10nz : ((10 : ℕ) : ZMod p) ≠ 0 := natCast_zmod_ne_zero_of_lt (by norm_num) (by linarith)
  have h2case : legendreSym p (2 : ℤ) = 1 ∨ legendreSym p (2 : ℤ) = -1 :=
    legendreSym.eq_one_or_neg_one p (by simpa using h2nz)
  have h5case : legendreSym p (5 : ℤ) = 1 ∨ legendreSym p (5 : ℤ) = -1 :=
    legendreSym.eq_one_or_neg_one p (by simpa using h5nz)
  rcases h2case with h2one | h2neg
  · have h2 : IsPowerResidue 2 p 2 := isPowerResidue_two_of_legendre_one h2nz h2one
    have hr1 : r 2 2 p ≤ (1 : ℕ) := by
      refine iInf₂_le 1 ⟨le_rfl, ?_⟩
      intro i hi
      interval_cases i
      · simpa using h1
      · simpa using h2
    exact hr1.trans (by norm_num)
  · rcases h5case with h5one | h5neg
    · have h5 : IsPowerResidue 2 p 5 := isPowerResidue_two_of_legendre_one h5nz h5one
      have hr4 : r 2 2 p ≤ (4 : ℕ) := by
        refine iInf₂_le 4 ⟨by norm_num, ?_⟩
        intro i hi
        interval_cases i
        · simpa using h4
        · simpa using h5
      exact hr4.trans (by norm_num)
    · have h10one : legendreSym p (10 : ℤ) = 1 := by
        have hm : (10 : ℤ) = 2 * 5 := by norm_num
        rw [hm, legendreSym.mul, h2neg, h5neg]
        norm_num
      have h10 : IsPowerResidue 2 p 10 := isPowerResidue_two_of_legendre_one h10nz h10one
      refine iInf₂_le 9 ⟨by norm_num, ?_⟩
      intro i hi
      interval_cases i
      · simpa using h9
      · simpa using h10

private lemma legendreSym_three_two :
    @legendreSym 3 ⟨Nat.prime_three⟩ 2 = -1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [legendreSym.eq_neg_one_iff]
  rintro ⟨x, hx⟩
  fin_cases x <;> cases hx

private lemma legendreSym_five_three :
    @legendreSym 5 ⟨Nat.prime_five⟩ 3 = -1 := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  rw [legendreSym.eq_neg_one_iff]
  rintro ⟨x, hx⟩
  fin_cases x <;> cases hx

private lemma legendreSym_seven_five :
    @legendreSym 7 ⟨prime_seven⟩ 5 = -1 := by
  have : Fact (Nat.Prime 7) := ⟨prime_seven⟩
  rw [legendreSym.eq_neg_one_iff]
  rintro ⟨x, hx⟩
  fin_cases x <;> cases hx

private lemma chi8_five : ZMod.χ₈ (5 : ZMod 8) = -1 := rfl

private lemma legendreSym_at_two_of_mod_eight {p : ℕ} [Fact p.Prime] (hp8 : p % 8 = 5) :
    legendreSym p 2 = -1 := by
  have hp2 : p ≠ 2 := by
    intro h
    subst h
    norm_num at hp8
  rw [legendreSym.at_two hp2, ZMod.χ₈_nat_mod_eight, hp8]
  exact chi8_five

private lemma modEq_of_dvd_modEq {a b m d : ℕ} (hd : d ∣ m) (h : a ≡ b [MOD m]) :
    a ≡ b [MOD d] :=
  Nat.ModEq.of_dvd hd h

private lemma coprime_of_modEq {a b m : ℕ} (h : a ≡ b [MOD m]) (hb : b.Coprime m) :
    a.Coprime m := by
  rw [Nat.coprime_iff_gcd_eq_one] at hb ⊢
  rw [Nat.gcd_comm, Nat.gcd_rec, show a % m = b % m from h, ← Nat.gcd_rec, Nat.gcd_comm]
  exact hb

private lemma legendreSym_of_modEq {q p a : ℕ} [Fact q.Prime] (h : p ≡ a [MOD q]) :
    legendreSym q (p : ℤ) = legendreSym q (a : ℤ) := by
  rw [legendreSym.mod q (p : ℤ), legendreSym.mod q (a : ℤ)]
  have hmod : p % q = a % q := h
  have hz : (p : ℤ) % (q : ℤ) = (a : ℤ) % (q : ℤ) := by
    exact_mod_cast hmod
  rw [hz]

private lemma nine_le_r_two_two_of_mod_840 {p : ℕ} (hp : p.Prime)
    (hmod : p ≡ 173 [MOD 840]) : (9 : ℕ∞) ≤ r 2 2 p := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have : Fact (Nat.Prime 7) := ⟨prime_seven⟩
  have hp8 : p % 8 = 5 := by
    have h8 : p ≡ 173 [MOD 8] := modEq_of_dvd_modEq (by norm_num) hmod
    have h8' : p % 8 = 173 % 8 := h8
    simpa using h8'
  have hp4 : p % 4 = 1 := by
    have h4 : p ≡ 173 [MOD 4] := modEq_of_dvd_modEq (by norm_num) hmod
    have h4' : p % 4 = 173 % 4 := h4
    simpa using h4'
  have hleg2 : legendreSym p 2 = -1 := legendreSym_at_two_of_mod_eight hp8
  have hleg3 : legendreSym p 3 = -1 := by
    have hqr := legendreSym.quadratic_reciprocity_one_mod_four (p := p) (q := 3) hp4 (by norm_num)
    have h3 : p ≡ 2 [MOD 3] := (modEq_of_dvd_modEq (by norm_num) hmod).trans (by norm_num [Nat.ModEq])
    calc
      legendreSym p (3 : ℤ) = legendreSym 3 (p : ℤ) := by simpa using hqr.symm
      _ = legendreSym 3 (2 : ℤ) := legendreSym_of_modEq h3
      _ = -1 := legendreSym_three_two
  have hleg5 : legendreSym p 5 = -1 := by
    have hqr := legendreSym.quadratic_reciprocity_one_mod_four (p := p) (q := 5) hp4 (by norm_num)
    have h5 : p ≡ 3 [MOD 5] := (modEq_of_dvd_modEq (by norm_num) hmod).trans (by norm_num [Nat.ModEq])
    calc
      legendreSym p (5 : ℤ) = legendreSym 5 (p : ℤ) := by simpa using hqr.symm
      _ = legendreSym 5 (3 : ℤ) := legendreSym_of_modEq h5
      _ = -1 := legendreSym_five_three
  have hleg7 : legendreSym p 7 = -1 := by
    have hqr := legendreSym.quadratic_reciprocity_one_mod_four (p := p) (q := 7) hp4 (by norm_num)
    have h7 : p ≡ 5 [MOD 7] := (modEq_of_dvd_modEq (by norm_num) hmod).trans (by norm_num [Nat.ModEq])
    calc
      legendreSym p (7 : ℤ) = legendreSym 7 (p : ℤ) := by simpa using hqr.symm
      _ = legendreSym 7 (5 : ℤ) := legendreSym_of_modEq h7
      _ = -1 := legendreSym_seven_five
  have hleg8 : legendreSym p 8 = -1 := by
    have h8eq : (8 : ℤ) = 2 * (2 * 2) := by norm_num
    rw [h8eq, legendreSym.mul, legendreSym.mul, hleg2]
    norm_num
  have hnr2 : ¬ IsPowerResidue 2 p 2 := not_isPowerResidue_two_of_legendre_neg_one hleg2
  have hnr3 : ¬ IsPowerResidue 2 p 3 := not_isPowerResidue_two_of_legendre_neg_one hleg3
  have hnr5 : ¬ IsPowerResidue 2 p 5 := not_isPowerResidue_two_of_legendre_neg_one hleg5
  have hnr7 : ¬ IsPowerResidue 2 p 7 := not_isPowerResidue_two_of_legendre_neg_one hleg7
  have hnr8 : ¬ IsPowerResidue 2 p 8 := not_isPowerResidue_two_of_legendre_neg_one hleg8
  refine le_iInf₂ ?_
  rintro n ⟨hn1, hrun⟩
  have h9le : 9 ≤ n := by
    by_contra hlt
    push Not at hlt
    interval_cases n
    · exact hnr2 (hrun 1 (by norm_num))
    · exact hnr2 (hrun 0 (by norm_num))
    · exact hnr3 (hrun 0 (by norm_num))
    · exact hnr5 (hrun 1 (by norm_num))
    · exact hnr5 (hrun 0 (by norm_num))
    · exact hnr7 (hrun 1 (by norm_num))
    · exact hnr7 (hrun 0 (by norm_num))
    · exact hnr8 (hrun 0 (by norm_num))
  exact_mod_cast h9le

/-- Lehmer and Lehmer [LeLe62] proved $\Lambda(2, 2) = 9$. -/
theorem erdos_436.variants.two_two : Λ 2 2 = 9 := by
  have : (atTop ⊓ 𝓟 {p : ℕ | p.Prime}).NeBot := primeFilter_neBot
  apply le_antisymm
  · refine Filter.limsup_le_of_le (Filter.isCoboundedUnder_le_of_le _ fun _ => bot_le) ?_
    rw [Filter.eventually_inf_principal, Filter.eventually_atTop]
    exact ⟨11, fun p hp11 hp => r_two_two_le_nine hp hp11⟩
  · refine Filter.le_limsup_of_frequently_le ?_ (Filter.isBoundedUnder_of ⟨⊤, fun _ => le_top⟩)
    rw [Filter.frequently_inf_principal, Filter.frequently_atTop]
    intro N
    have hcop : Nat.Coprime 173 840 := by norm_num
    obtain ⟨p, hpN, hpPrime, hpMod⟩ :=
      Nat.forall_exists_prime_gt_and_modEq N (q := 840) (a := 173) (by norm_num) hcop
    exact ⟨p, le_of_lt hpN, hpPrime, nine_le_r_two_two_of_mod_840 hpPrime hpMod⟩

/-! ### Part 2: `Λ k 3 = ⊤` for all even `k ≥ 2` -/

private lemma isPowerResidue_two_of_even {k p a : ℕ} (hk : Even k)
    (h : IsPowerResidue k p a) : IsPowerResidue 2 p a := by
  rcases hk with ⟨m, rfl⟩
  rcases h with ⟨ha0, x, hx⟩
  refine ⟨ha0, x ^ m, ?_⟩
  rw [← pow_mul, mul_comm, two_mul]
  exact hx

private lemma r_two_le_r_of_even {k m p : ℕ} (hk : Even k) :
    r 2 m p ≤ r k m p := by
  refine le_iInf₂ ?_
  rintro n ⟨hn1, hrun⟩
  exact iInf₂_le n ⟨hn1, fun i hi => isPowerResidue_two_of_even hk (hrun i hi)⟩

private lemma exists_target_residue (q : ℕ) (hq : q.Prime) (hq2 : 2 < q) :
    ∃ a : ℕ, a.Coprime q ∧
      @legendreSym q ⟨hq⟩ (a : ℤ) = if q % 3 = 1 then 1 else -1 := by
  have : Fact q.Prime := ⟨hq⟩
  by_cases hq3 : q % 3 = 1
  · refine ⟨1, Nat.coprime_one_left q, ?_⟩
    simp [hq3]
  · have hchar : ringChar (ZMod q) ≠ 2 := by
      rw [ZMod.ringChar_zmod_n]
      exact ne_of_gt hq2
    obtain ⟨z, hz⟩ := FiniteField.exists_nonsquare hchar
    have hz0 : z ≠ 0 := fun h => hz ⟨0, by simp [h]⟩
    have hval0 : 0 < z.val := Nat.pos_of_ne_zero (fun h => hz0 ((ZMod.val_eq_zero z).mp h))
    have hval_lt : z.val < q := ZMod.val_lt z
    have hcop : z.val.Coprime q :=
      (hq.coprime_iff_not_dvd.mpr fun hd =>
        absurd (Nat.le_of_dvd hval0 hd) (not_le.mpr hval_lt)).symm
    refine ⟨z.val, hcop, ?_⟩
    simp only [hq3, ↓reduceIte, legendreSym.eq_neg_one_iff]
    simpa [ZMod.natCast_zmod_val] using hz

private lemma crt_odd_primes (T : Finset ℕ) (hT : ∀ q ∈ T, q.Prime ∧ 2 < q)
    (f : ℕ → ℕ) (hf : ∀ q ∈ T, (f q).Coprime q) :
    ∃ A : ℕ, A.Coprime (8 * ∏ q ∈ T, q) ∧ A ≡ 5 [MOD 8] ∧
      ∀ q ∈ T, A ≡ f q [MOD q] := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨5, by norm_num, rfl, fun q hq => by simp at hq⟩
  | @insert q S hqS ih =>
    have hS : ∀ r ∈ S, r.Prime ∧ 2 < r := fun r hr => hT r (Finset.mem_insert_of_mem hr)
    have hfS : ∀ r ∈ S, (f r).Coprime r := fun r hr => hf r (Finset.mem_insert_of_mem hr)
    obtain ⟨A, hAcop, hA8, hAS⟩ := ih hS hfS
    have hqP : q.Prime := (hT q (Finset.mem_insert_self q S)).1
    have hq2 : 2 < q := (hT q (Finset.mem_insert_self q S)).2
    have hq_not_dvd_8 : ¬ q ∣ 8 := by
      intro hd
      have h8 : 8 = 2 ^ 3 := by norm_num
      rw [h8] at hd
      have hq2' : q ∣ 2 := hqP.dvd_of_dvd_pow hd
      exact absurd (Nat.le_of_dvd (by norm_num) hq2') (not_le.mpr hq2)
    have hcop8 : (8 : ℕ).Coprime q := (hqP.coprime_iff_not_dvd.mpr hq_not_dvd_8).symm
    have hcopProd : (∏ r ∈ S, r).Coprime q := by
      refine Nat.Coprime.prod_left fun r hr => ?_
      have hrP : r.Prime := (hS r hr).1
      have hne : r ≠ q := fun h => hqS (h ▸ hr)
      exact (Nat.coprime_primes hrP hqP).mpr hne
    have hcopQ : (8 * ∏ r ∈ S, r).Coprime q := hcop8.mul_left hcopProd
    let c := Nat.chineseRemainder hcopQ A (f q)
    have hcQ : c.val ≡ A [MOD (8 * ∏ r ∈ S, r)] := c.property.1
    have hcq : c.val ≡ f q [MOD q] := c.property.2
    have hccopQ : c.val.Coprime (8 * ∏ r ∈ S, r) := coprime_of_modEq hcQ hAcop
    have hccopq : c.val.Coprime q :=
      coprime_of_modEq hcq (hf q (Finset.mem_insert_self q S))
    have hprod_eq : 8 * ∏ r ∈ insert q S, r = (8 * ∏ r ∈ S, r) * q := by
      rw [Finset.prod_insert hqS]
      ring
    refine ⟨c.val, ?_, ?_, ?_⟩
    · rw [hprod_eq]
      exact hccopQ.mul_right hccopq
    · exact (modEq_of_dvd_modEq (dvd_mul_right 8 _) hcQ).trans hA8
    · intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hrS
      · exact hcq
      · have hdvd : r ∣ 8 * ∏ s ∈ S, s :=
          dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hrS) 8
        exact (modEq_of_dvd_modEq hdvd hcQ).trans (hAS r hrS)

private lemma legendreSym_mod_three_of_primes {p B : ℕ} [Fact p.Prime]
    (hprime : ∀ q : ℕ, q.Prime → q ≤ B → q ≠ 3 →
      legendreSym p (q : ℤ) = if q % 3 = 1 then 1 else -1) :
    ∀ m : ℕ, 1 ≤ m → m ≤ B → ¬ 3 ∣ m →
      legendreSym p (m : ℤ) = if m % 3 = 1 then 1 else -1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm1 hmB hm3
    by_cases h1 : m = 1
    · subst h1
      simp
    · have hmgt1 : 1 < m := lt_of_le_of_ne hm1 (Ne.symm h1)
      let q := m.minFac
      have hqP : q.Prime := Nat.minFac_prime (ne_of_gt hmgt1)
      have hqdvd : q ∣ m := Nat.minFac_dvd m
      have hqle : q ≤ B := (Nat.le_of_dvd hm1 hqdvd).trans hmB
      have hqne3 : q ≠ 3 := fun h => hm3 (h ▸ hqdvd)
      obtain ⟨k, hk⟩ := hqdvd
      have hkpos : 1 ≤ k := by
        by_contra hk0
        push Not at hk0
        have hkzero : k = 0 := Nat.lt_one_iff.mp hk0
        rw [hkzero, mul_zero] at hk
        exact absurd hk (ne_of_gt hm1)
      have hklt : k < m := by
        have hqgt1 : 1 < q := hqP.one_lt
        have := Nat.mul_lt_mul_of_pos_right hqgt1 hkpos
        simpa [one_mul, ← hk] using this
      have hkB : k ≤ B := le_trans (le_of_lt hklt) hmB
      have hk3 : ¬ 3 ∣ k := fun hd => hm3 (hk ▸ dvd_mul_of_dvd_right hd q)
      have hqleg := hprime q hqP hqle hqne3
      have hkleg := ih k hklt hkpos hkB hk3
      have hm_cast : (m : ℤ) = (q : ℤ) * (k : ℤ) := by exact_mod_cast hk
      rw [hm_cast, legendreSym.mul, hqleg, hkleg]
      have hq_mod : q % 3 = 1 ∨ q % 3 = 2 := by
        have hlt3 : q % 3 < 3 := Nat.mod_lt q (by norm_num)
        have hne0 : q % 3 ≠ 0 := fun h =>
          hqne3 ((hqP.dvd_iff_eq (by norm_num)).mp (Nat.dvd_of_mod_eq_zero h))
        interval_cases h : q % 3
        · exact absurd rfl hne0
        · exact Or.inl rfl
        · exact Or.inr rfl
      have hk_mod : k % 3 = 1 ∨ k % 3 = 2 := by
        have hlt3 : k % 3 < 3 := Nat.mod_lt k (by norm_num)
        have hne0 : k % 3 ≠ 0 := fun h => hk3 (Nat.dvd_of_mod_eq_zero h)
        interval_cases h : k % 3
        · exact absurd rfl hne0
        · exact Or.inl rfl
        · exact Or.inr rfl
      have hmul_mod : m % 3 = (q % 3 * (k % 3)) % 3 := by
        rw [hk, Nat.mul_mod]
      rcases hq_mod with hq1 | hq2
      · rcases hk_mod with hk1 | hk2
        · simp [hmul_mod, hq1, hk1]
        · simp [hmul_mod, hq1, hk2]
      · rcases hk_mod with hk1 | hk2
        · simp [hmul_mod, hq2, hk1]
        · simp [hmul_mod, hq2, hk2]

private lemma exists_prime_r_two_three_ge (M N : ℕ) :
    ∃ p ≥ N, p.Prime ∧ (M : ℕ∞) ≤ r 2 3 p := by
  classical
  let S : Finset ℕ := (Finset.Icc 5 (M + 3)).filter Nat.Prime
  have hS : ∀ q ∈ S, q.Prime ∧ 2 < q := by
    intro q hq
    have hmem := Finset.mem_filter.mp hq
    have h5 : 5 ≤ q := (Finset.mem_Icc.mp hmem.1).1
    exact ⟨hmem.2, by linarith⟩
  let f : ℕ → ℕ := fun q =>
    if h : q.Prime ∧ 2 < q then (exists_target_residue q h.1 h.2).choose else 1
  have hf_cop : ∀ q ∈ S, (f q).Coprime q := by
    intro q hq
    have h := hS q hq
    simp only [f, h]
    exact (exists_target_residue q h.1 h.2).choose_spec.1
  have hf_leg : ∀ q ∈ S, ∀ (hq : q.Prime),
      @legendreSym q ⟨hq⟩ (f q : ℤ) = if q % 3 = 1 then 1 else -1 := by
    intro q hq hqP
    have h := hS q hq
    simp only [f, h]
    exact (exists_target_residue q h.1 h.2).choose_spec.2
  obtain ⟨A, hAcop, hA8, hAS⟩ := crt_odd_primes S hS f hf_cop
  let Q := 8 * ∏ q ∈ S, q
  have hQpos : Q ≠ 0 := by
    have hprod_pos : 0 < ∏ q ∈ S, q :=
      Finset.prod_pos fun q hq => (hS q hq).1.pos
    exact Nat.ne_of_gt (Nat.mul_pos (by norm_num) hprod_pos)
  obtain ⟨p, hpGt, hpPrime, hpMod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (max N (M + 3)) (q := Q) (a := A) hQpos hAcop
  have : Fact p.Prime := ⟨hpPrime⟩
  have hp8 : p % 8 = 5 := by
    have h8 : p ≡ 5 [MOD 8] := (modEq_of_dvd_modEq (dvd_mul_right 8 _) hpMod).trans hA8
    have h8' : p % 8 = 5 % 8 := h8
    simpa using h8'
  have hp4 : p % 4 = 1 := by
    have h4 : p ≡ 5 [MOD 4] :=
      modEq_of_dvd_modEq (by norm_num) ((modEq_of_dvd_modEq (dvd_mul_right 8 _) hpMod).trans hA8)
    have h4' : p % 4 = 5 % 4 := h4
    simpa using h4'
  have hprime_leg : ∀ q : ℕ, q.Prime → q ≤ M + 3 → q ≠ 3 →
      legendreSym p (q : ℤ) = if q % 3 = 1 then 1 else -1 := by
    intro q hqP hqB hq3
    by_cases hq2 : q = 2
    · subst hq2
      simpa using legendreSym_at_two_of_mod_eight hp8
    · have hq5 : 5 ≤ q := by
        have hge2 : 2 ≤ q := hqP.two_le
        by_contra hlt5
        push Not at hlt5
        interval_cases q
        · exact hq2 rfl
        · exact hq3 rfl
        · have h4eq2 : (4 : ℕ) = 2 := (hqP.dvd_iff_eq (by norm_num)).mp (show 2 ∣ 4 from ⟨2, rfl⟩)
          norm_num at h4eq2
      have hqmem : q ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq5, hqB⟩, hqP⟩
      have : Fact q.Prime := ⟨hqP⟩
      have hdvdQ : q ∣ Q := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hqmem) 8
      have hpq : p ≡ f q [MOD q] := (modEq_of_dvd_modEq hdvdQ hpMod).trans (hAS q hqmem)
      rw [← legendreSym.quadratic_reciprocity_one_mod_four hp4 hq2,
        legendreSym_of_modEq hpq]
      exact hf_leg q hqmem hqP
  have hm_leg := legendreSym_mod_three_of_primes hprime_leg
  refine ⟨p, le_trans (le_max_left N (M + 3)) (le_of_lt hpGt), hpPrime, ?_⟩
  refine le_iInf₂ ?_
  rintro n ⟨hn1, hrun⟩
  have hMn : M ≤ n := by
    by_contra hlt
    push Not at hlt
    have hmod3 : n % 3 < 3 := Nat.mod_lt n (by norm_num)
    interval_cases h : n % 3
    · have h2 : (n + 2) % 3 = 2 := by rw [Nat.add_mod, h]
      have hndvd : ¬ 3 ∣ n + 2 := fun hd => by
        have := Nat.mod_eq_zero_of_dvd hd
        rw [h2] at this
        norm_num at this
      have hleg := hm_leg (n + 2) (by linarith) (by linarith) hndvd
      rw [h2] at hleg
      norm_num at hleg
      exact not_isPowerResidue_two_of_legendre_neg_one hleg (hrun 2 (by norm_num))
    · have h2 : (n + 1) % 3 = 2 := by rw [Nat.add_mod, h]
      have hndvd : ¬ 3 ∣ n + 1 := fun hd => by
        have := Nat.mod_eq_zero_of_dvd hd
        rw [h2] at this
        norm_num at this
      have hleg := hm_leg (n + 1) (by linarith) (by linarith) hndvd
      rw [h2] at hleg
      norm_num at hleg
      exact not_isPowerResidue_two_of_legendre_neg_one hleg (hrun 1 (by norm_num))
    · have hndvd : ¬ 3 ∣ n := fun hd => by
        have := Nat.mod_eq_zero_of_dvd hd
        rw [h] at this
        norm_num at this
      have hleg := hm_leg n hn1 (by linarith) hndvd
      rw [h] at hleg
      norm_num at hleg
      exact not_isPowerResidue_two_of_legendre_neg_one hleg (hrun 0 (by norm_num))
  exact_mod_cast hMn

private lemma runLimsup_two_three_eq_top : Λ 2 3 = ⊤ := by
  have : (atTop ⊓ 𝓟 {p : ℕ | p.Prime}).NeBot := primeFilter_neBot
  rw [eq_top_iff]
  refine le_of_forall_lt fun a ha => ?_
  lift a to ℕ using ne_top_of_lt ha
  have hle : ((a + 1 : ℕ) : ℕ∞) ≤ Λ 2 3 := by
    refine Filter.le_limsup_of_frequently_le ?_ (Filter.isBoundedUnder_of ⟨⊤, fun _ => le_top⟩)
    rw [Filter.frequently_inf_principal, Filter.frequently_atTop]
    exact fun N => exists_prime_r_two_three_ge (a + 1) N
  exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self a) hle

/-- Lehmer and Lehmer [LeLe62] proved $\Lambda(k, 3) = \infty$ for all even $k$. -/
theorem erdos_436.variants.even_three : ∀ k ≥ 2, Even k → Λ k 3 = ⊤ := by
  have : (atTop ⊓ 𝓟 {p : ℕ | p.Prime}).NeBot := primeFilter_neBot
  intro k _ hk
  have hle : Λ 2 3 ≤ Λ k 3 :=
    Filter.limsup_le_limsup (Filter.Eventually.of_forall fun p => r_two_le_r_of_even hk)
      (Filter.isCoboundedUnder_le_of_le _ fun _ => bot_le)
      (Filter.isBoundedUnder_of ⟨⊤, fun _ => le_top⟩)
  rw [runLimsup_two_three_eq_top, top_le_iff] at hle
  exact hle

end Erdos436

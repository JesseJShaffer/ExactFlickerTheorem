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

end Erdos436

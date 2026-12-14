module

public import Topologies.Domains.ExactExponentDomains_PrimeEx

set_option autoImplicit false

namespace ExactFlickerTheorem.Topologies.AbsorbersNeutralElementsAndExclusions

@[expose] public section

/-!
Preserves baseline stub notes (`18` bytes: `0`, `1`, `2`, `X^2`, `X^3`, `0!`) and formalizes the
`(0, 1)` absorber/monad exclusions together with the disjoint 7-class composite factor taxonomy
and orthogonal perfect-square predicate (`2026-10-05` §6).
-/

/-- Disjoint canonical classification of `ℕ` combining `(0, 1)` absorber/monad exclusions
    with the 7-class factor-state taxonomy of `2026-10-05` §6: -/
inductive CanonicalFactorTaxonomy where
  | ZeroAbsorber          -- n = 0: universal zero-phase sink
  | UnitMonad             -- n = 1: neutral monad (1, 1, 1) plotting convention, excluded from primes
  | Prime                 -- Ω = 1, ω = 1
  | DistinctSemiprime     -- n = p * q (p ≠ q): (Ω, ω) = (2, 2)
  | PrimeSquare           -- n = p^2: (Ω, ω) = (2, 1)
  | SimpleComposite       -- n = p * q * r distinct: (Ω, ω, Δ) = (3, 3, 0)
  | HigherPrimePower      -- n = p^k (k ≥ 3): ω = 1, Ω ≥ 3
  | MixedSquareLike       -- ω ≥ 2, Ω > ω (e.g. p^2 q, p^3 q, p^2 q^2, p^2 q r)
  | HigherSquarefree      -- Ω = ω ≥ 4 (e.g. p q r s)
  deriving DecidableEq, Repr

/-- Orthogonal perfect-square flag `isqrtExec n * isqrtExec n = n` (`2026-10-05` §6.8). -/
def IsPerfectSquareNat (n : ℕ) : Prop :=
  Domains.NaturalNumbers.isqrtExec n * Domains.NaturalNumbers.isqrtExec n = n

def ActiveWaveDomain : Set ℕ := {n : ℕ | 2 ≤ n}

def classifyFactorTaxonomy (n : ℕ) : CanonicalFactorTaxonomy :=
  if n == 0 then .ZeroAbsorber
  else if n == 1 then .UnitMonad
  else
    let Ω := Domains.ExactExponentDomains_PrimeEx.bigOmega n
    let ω := Domains.ExactExponentDomains_PrimeEx.smallOmega n
    if Ω == 1 then .Prime
    else if Ω == 2 then (if ω == 2 then .DistinctSemiprime else .PrimeSquare)
    else if ω == 1 then .HigherPrimePower
    else if Ω == ω then (if Ω == 3 then .SimpleComposite else .HigherSquarefree)
    else .MixedSquareLike

theorem activeWaveDomain_iff_ne_zero_ne_one (n : ℕ) :
    n ∈ ActiveWaveDomain ↔ n ≠ 0 ∧ n ≠ 1 := by
  change 2 ≤ n ↔ n ≠ 0 ∧ n ≠ 1
  constructor
  · intro h
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h0, h1⟩
    rcases n with _ | _ | k
    · exact absurd rfl h0
    · exact absurd rfl h1
    · linarith

theorem classifyFactorTaxonomy_semiprime_union {n : ℕ} (hn : 2 ≤ n) :
    (classifyFactorTaxonomy n = .DistinctSemiprime ∨ classifyFactorTaxonomy n = .PrimeSquare) ↔
      Domains.ExactExponentDomains_PrimeEx.bigOmega n = 2 := by
  unfold classifyFactorTaxonomy
  have hn0 : (n == 0) = false := beq_false_of_ne (by linarith)
  have hn1 : (n == 1) = false := beq_false_of_ne (by linarith)
  rw [hn0, hn1]
  simp only [Bool.false_eq_true, ↓reduceIte]
  set Ω := Domains.ExactExponentDomains_PrimeEx.bigOmega n
  set ω := Domains.ExactExponentDomains_PrimeEx.smallOmega n
  by_cases h2 : Ω = 2
  · have hnot1 : (Ω == 1) = false := beq_false_of_ne (by linarith)
    have hbeq2 : (Ω == 2) = true := beq_iff_eq.mpr h2
    rw [hnot1, hbeq2]
    simp only [Bool.false_eq_true, ↓reduceIte, h2, iff_true]
    by_cases hw : ω == 2 <;> simp [hw]
  · simp only [h2, iff_false]
    have hnot2 : (Ω == 2) = false := beq_false_of_ne h2
    rw [hnot2]
    by_cases h1 : Ω == 1
    · simp [h1]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases hw1 : ω == 1
      · simp [hw1]
      · simp only [hw1, Bool.false_eq_true, ↓reduceIte]
        by_cases hEq : Ω == ω
        · simp only [hEq, ↓reduceIte]
          by_cases h3 : Ω == 3 <;> simp [h3]
        · simp [hEq]

private theorem eDepthExec_prime_pow_other {p q k : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hne : q ≠ p) :
    Domains.ExactExponentDomains_PrimeEx.eDepthExec (p ^ k) q = 0 := by
  induction k with
  | zero =>
    have hspec := Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec (n := 1) (p := q)
      (by norm_num) hq.two_le
    by_contra hpos
    exact hq.not_dvd_one (dvd_trans (dvd_pow_self q hpos) hspec.1)
  | succ k ih =>
    rw [pow_succ',
      Domains.ExactExponentDomains_PrimeEx.eDepthExec_mul hp.pos (Nat.one_le_pow k p hp.pos) hq, ih]
    have hspec := Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec (n := p) (p := q)
      hp.pos hq.two_le
    have he0 : Domains.ExactExponentDomains_PrimeEx.eDepthExec p q = 0 := by
      by_contra hpos
      have hqp : q ∣ p := dvd_trans (dvd_pow_self q hpos) hspec.1
      exact hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp hqp)
    rw [he0]

private theorem exists_sq_of_all_even_exponents :
    ∀ m : ℕ, 1 ≤ m →
      (∀ p ∈ Domains.ExactExponentDomains_PrimeEx.primeDivisorSupport m,
        Domains.ExactExponentDomains_PrimeEx.eDepthExec m p % 2 = 0) →
      ∃ t : ℕ, t * t = m := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm1 heven
    rcases eq_or_lt_of_le hm1 with rfl | hm_gt1
    · exact ⟨1, by norm_num⟩
    · set p := m.minFac
      have hp : Nat.Prime p := Nat.minFac_prime (by linarith)
      have hp_mem : p ∈ Domains.ExactExponentDomains_PrimeEx.primeDivisorSupport m :=
        (Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hm1).mpr
          ⟨hp, Nat.minFac_dvd m⟩
      set e := Domains.ExactExponentDomains_PrimeEx.eDepthExec m p
      obtain ⟨hpe_dvd, hpe_not⟩ :=
        Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec hm1 hp.two_le
      change p ^ e ∣ m at hpe_dvd
      change ¬ (p ^ (e + 1) ∣ m) at hpe_not
      have he_pos : 1 ≤ e := by
        by_contra h0
        have he0 : e = 0 := Nat.eq_zero_of_not_pos h0
        rw [he0, zero_add, pow_one] at hpe_not
        exact hpe_not (Nat.minFac_dvd m)
      have he_mod : e % 2 = 0 := heven p hp_mem
      set a := e / 2
      have he_eq : e = 2 * a := by
        have hdm : 2 * a + e % 2 = e := Nat.div_add_mod e 2
        rw [he_mod, add_zero] at hdm
        exact hdm.symm
      set u := m / p ^ e
      have hmul : p ^ e * u = m := Nat.mul_div_cancel' hpe_dvd
      have hu1 : 1 ≤ u := by
        by_contra hu0
        have hu_eq : u = 0 := Nat.eq_zero_of_not_pos hu0
        rw [hu_eq, mul_zero] at hmul
        linarith
      have hpe_ge2 : 2 ≤ p ^ e := by
        calc
          2 ≤ p ^ 1 := by simp [hp.two_le]
          _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he_pos
      have hu_lt : u < m := by
        have h2u : 2 * u ≤ p ^ e * u := Nat.mul_le_mul_right u hpe_ge2
        exact Nat.lt_of_succ_le (by linarith)
      have hp_not_dvd_u : ¬ (p ∣ u) := by
        intro hpu
        apply hpe_not
        rw [pow_succ]
        conv_rhs => rw [← hmul]
        exact mul_dvd_mul_left (p ^ e) hpu
      have hu_even :
          ∀ q ∈ Domains.ExactExponentDomains_PrimeEx.primeDivisorSupport u,
            Domains.ExactExponentDomains_PrimeEx.eDepthExec u q % 2 = 0 := by
        intro q hq_mem
        obtain ⟨hq, hqu⟩ :=
          (Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hu1).mp hq_mem
        have hqp : q ≠ p := fun h => hp_not_dvd_u (h ▸ hqu)
        have hqm_mem : q ∈ Domains.ExactExponentDomains_PrimeEx.primeDivisorSupport m :=
          (Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hm1).mpr
            ⟨hq, dvd_trans hqu ⟨p ^ e, by linarith⟩⟩
        have heq_m :
            Domains.ExactExponentDomains_PrimeEx.eDepthExec m q =
              Domains.ExactExponentDomains_PrimeEx.eDepthExec u q := by
          have hm_rw :
              Domains.ExactExponentDomains_PrimeEx.eDepthExec m q =
                Domains.ExactExponentDomains_PrimeEx.eDepthExec (p ^ e * u) q :=
            congrArg (fun z => Domains.ExactExponentDomains_PrimeEx.eDepthExec z q) hmul.symm
          rw [hm_rw,
            Domains.ExactExponentDomains_PrimeEx.eDepthExec_mul
              (Nat.one_le_pow e p hp.pos) hu1 hq,
            eDepthExec_prime_pow_other hp hq hqp, zero_add]
        rw [← heq_m]
        exact heven q hqm_mem
      obtain ⟨tu, htu⟩ := ih u hu_lt hu1 hu_even
      refine ⟨p ^ a * tu, ?_⟩
      calc
        (p ^ a * tu) * (p ^ a * tu) = (p ^ a * p ^ a) * (tu * tu) := by ring
        _ = p ^ (2 * a) * u := by rw [← pow_add, ← two_mul, htu]
        _ = p ^ e * u := by rw [he_eq]
        _ = m := hmul

theorem isPerfectSquareNat_iff_all_even_exponents {n : ℕ} (hn : 1 ≤ n) :
    IsPerfectSquareNat n ↔
      ∀ p ∈ Domains.ExactExponentDomains_PrimeEx.primeDivisorSupport n,
        Domains.ExactExponentDomains_PrimeEx.eDepthExec n p % 2 = 0 := by
  constructor
  · intro hsq p hp_mem
    unfold IsPerfectSquareNat at hsq
    set k := Domains.NaturalNumbers.isqrtExec n
    have hk1 : 1 ≤ k := by
      by_contra hk0
      have hk_eq : k = 0 := Nat.eq_zero_of_not_pos hk0
      rw [hk_eq, mul_zero] at hsq
      linarith
    obtain ⟨hp, _⟩ :=
      (Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hn).mp hp_mem
    rw [← hsq, Domains.ExactExponentDomains_PrimeEx.eDepthExec_mul hk1 hk1 hp]
    have h2 :
        Domains.ExactExponentDomains_PrimeEx.eDepthExec k p +
          Domains.ExactExponentDomains_PrimeEx.eDepthExec k p =
          2 * Domains.ExactExponentDomains_PrimeEx.eDepthExec k p := by ring
    rw [h2, Nat.mul_mod_right]
  · intro heven
    obtain ⟨t, ht⟩ := exists_sq_of_all_even_exponents n hn heven
    unfold IsPerfectSquareNat
    obtain ⟨hlo, hhi⟩ := Domains.NaturalNumbers.isqrtExec_spec n
    have h_eq : Domains.NaturalNumbers.isqrtExec n = t := by
      apply le_antisymm
      · by_contra hgt
        have hle : t + 1 ≤ Domains.NaturalNumbers.isqrtExec n :=
          Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
        have hmul : (t + 1) * (t + 1) ≤ n := (Nat.mul_le_mul hle hle).trans hlo
        rw [← ht] at hmul
        have hexp : (t + 1) * (t + 1) = t * t + 2 * t + 1 := by ring
        rw [hexp] at hmul
        linarith
      · by_contra hgt
        have hle : Domains.NaturalNumbers.isqrtExec n + 1 ≤ t :=
          Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
        have hmul : (Domains.NaturalNumbers.isqrtExec n + 1) *
            (Domains.NaturalNumbers.isqrtExec n + 1) ≤ n := by
          conv_rhs => rw [← ht]
          exact Nat.mul_le_mul hle hle
        exact (Nat.not_lt_of_ge hmul) hhi
    rw [h_eq, ht]

end

end ExactFlickerTheorem.Topologies.AbsorbersNeutralElementsAndExclusions

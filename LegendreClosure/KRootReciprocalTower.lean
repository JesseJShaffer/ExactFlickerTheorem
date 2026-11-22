module

public import Topologies.Domains.NaturalNumbers
public import Topologies.Domains.PvenDomains
public import Topologies.Domains.ExactExponentDomains_PrimeEx
public import Topologies.GeometricTopologies
public import ExactSpecies.RSC_canonicalDefinitions
public import LimitsAndBounds.CompositeKnowledgeRules
public import LimitsAndBounds.LPFownershipRules
public import LimitsAndBounds.GPFownershipRules
public import Operations.ReciprocityRules.ReciprocityRules
public import Operations.ReciprocityRules.ReciprocalRules
public import RiemannHypothesis.SingleSourceFlickerAndGaussBurau

set_option autoImplicit false

namespace ExactFlickerTheorem.LegendreClosure.KRootReciprocalTower

open scoped BigOperators
open ExactFlickerTheorem.Topologies.Domains.ExactExponentDomains_PrimeEx
open ExactFlickerTheorem.RiemannHypothesis.SingleSourceFlickerAndGaussBurau

@[expose] public section

attribute [local instance 10] Classical.propDecidable

-- ============================================================================
-- SECTION 1: PURE-ℕ k-ROOT, ITERATED PEEL TOWER, DUAL LATTICE & FIBER TYPES
-- ============================================================================

/-- Pure-`ℕ` exact integer `k`-th root bracket `z^k ≤ N < (z + 1)^k` (`LEG-GUARD-05`, zero `ℝ`). -/
def IsExactKRoot (k N z : ℕ) : Prop :=
  z ^ k ≤ N ∧ N < (z + 1) ^ k

/-- Iterated LPF reciprocal cofactor at peel depth `i`: `C_0 = N`, `C_{i+1} = C_i / C_i.minFac`. -/
def peelCofactor : ℕ → ℕ → ℕ
  | N, 0     => N
  | N, i + 1 =>
      let c := peelCofactor N i
      if c ≤ 1 then 1 else c / c.minFac

/-- `i`-th peeled minimal prime factor `(peelCofactor N i).minFac`. -/
def peelPrime (N i : ℕ) : ℕ := (peelCofactor N i).minFac

/-- List of the first `m` peeled primes `[p_0, ..., p_{m-1}]`. -/
def peelPrimeList (N m : ℕ) : List ℕ := (List.range m).map (peelPrime N)

/-- Product of the first `m` peeled primes. -/
def peelPrefixProd (N m : ℕ) : ℕ := (peelPrimeList N m).prod

/-- Pure-`ℕ` `k`-like composite predicate (`Ω(N) = k` with `N ≥ 1`). -/
def IsKLike (k N : ℕ) : Prop :=
  1 ≤ N ∧ bigOmega N = k

/-- Dual `(k - 1)`-like reciprocal `D_j = N / p_j`. -/
def dualReciprocal (N j : ℕ) : ℕ := N / peelPrime N j

/-- Complete list of `k` dual reciprocals `[D_0, ..., D_{k-1}]`. -/
def dualReciprocalList (N k : ℕ) : List ℕ := (List.range k).map (dualReciprocal N)

/-- Radical `rad(N) = ∏_{p ∈ N.primeFactors} p`. -/
def natRadical (N : ℕ) : ℕ := ∏ p ∈ N.primeFactors, p

/-- Prime-power surplus core `N / rad(N)`. -/
def powerCorePart (N : ℕ) : ℕ := N / natRadical N

/-- Subset product of peeled primes indexed by `I ⊆ range k`. -/
def subsetPrimeProd (N : ℕ) (I : Finset ℕ) : ℕ := ∏ i ∈ I, peelPrime N i

/-- Complementary subset reciprocal `N / subsetPrimeProd N I`. -/
def subsetReciprocal (N : ℕ) (I : Finset ℕ) : ℕ := N / subsetPrimeProd N I

/-- Single `k`-th power shell `M^k < A ≤ B < (M + 1)^k` (specializes to `SingleSquareShell` at `k = 2`). -/
def SingleKPowerShell (k M A B : ℕ) : Prop :=
  M ^ k < A ∧ A ≤ B ∧ B < (M + 1) ^ k

/-- `z`-rough integers `n ∈ [A, B]` (`n ≥ 2`, free of primes `≤ z`). -/
noncomputable def zRoughSlice (z A B : ℕ) : Finset ℕ :=
  (Finset.Icc A B).filter (fun n => 2 ≤ n ∧ ∀ p, Nat.Prime p → p ≤ z → ¬ (p ∣ n))

/-- Multiplicity count of prime factors of `n` inside the half-open band `(lo, hi]`. -/
def bandPrimeMultCount (lo hi n : ℕ) : ℕ :=
  (n.primeFactorsList.filter (fun p => Nat.blt lo p && Nat.ble p hi)).length

/-- Odd `r`-like composite in `[A, B]` factored at its `(r - 2)`-prefix `P` (`last prime = pLast`)
    with 2-like odd reciprocal cofactor `C = pMid * pTop`. -/
structure RLikeFiberMember (A B P pLast : ℕ) where
  n : ℕ
  pMid : ℕ
  pTop : ℕ
  hIn : A ≤ n ∧ n ≤ B
  hOddMid : pMid % 2 = 1
  hOddTop : pTop % 2 = 1
  hOrder : pLast ≤ pMid ∧ pMid ≤ pTop
  hProd : P * (pMid * pTop) = n

-- ============================================================================
-- SECTION 2: INTERNAL `bigOmega` ↔ `primeFactorsList.length` BRIDGE
-- ============================================================================

private theorem eDepthExec_zero_of_not_dvd {n p : ℕ} (hn : 1 ≤ n) (hp : 2 ≤ p) (hnd : ¬ (p ∣ n)) :
    eDepthExec n p = 0 := by
  obtain ⟨hdvd, _⟩ := eDepthExec_spec hn hp
  by_contra hne
  have hpos : 1 ≤ eDepthExec n p := Nat.pos_of_ne_zero hne
  exact hnd (dvd_trans (by simpa [pow_one] using pow_dvd_pow p hpos) hdvd)

private theorem eDepthExec_prime_self {p : ℕ} (hp : Nat.Prime p) : eDepthExec p p = 1 := by
  obtain ⟨hd, hnd⟩ := eDepthExec_spec hp.pos hp.two_le
  have hge1 : 1 ≤ eDepthExec p p := by
    by_contra h0
    have he0 : eDepthExec p p = 0 := Nat.eq_zero_of_not_pos h0
    rw [he0, zero_add, pow_one] at hnd
    exact hnd (dvd_refl p)
  have hle1 : eDepthExec p p ≤ 1 := by
    by_contra hgt
    have h2 : 2 ≤ eDepthExec p p := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
    have hp2 : p ^ 2 ∣ p := dvd_trans (pow_dvd_pow p h2) hd
    have hle := Nat.le_of_dvd hp.pos hp2
    nlinarith [hp.two_le]
  exact le_antisymm hle1 hge1

private theorem bigOmega_one_eq : bigOmega 1 = 0 := by
  unfold bigOmega
  have h : primeDivisorSupport 1 = ∅ := by
    ext p
    rw [mem_primeDivisorSupport_iff le_rfl]
    simp only [Finset.notMem_empty, iff_false, not_and]
    intro hp h1; exact hp.not_dvd_one h1
  rw [h, Finset.sum_empty]

private theorem bigOmega_prime_eq {p : ℕ} (hp : Nat.Prime p) : bigOmega p = 1 := by
  have hsupp : primeDivisorSupport p = {p} := by
    ext q
    rw [mem_primeDivisorSupport_iff hp.pos, Finset.mem_singleton]
    exact ⟨fun ⟨hq, hd⟩ => (Nat.prime_dvd_prime_iff_eq hq hp).mp hd,
      fun e => by rw [e]; exact ⟨hp, dvd_refl p⟩⟩
  unfold bigOmega
  rw [hsupp, Finset.sum_singleton, eDepthExec_prime_self hp]

private theorem bigOmega_mul_eq {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    bigOmega (x * y) = bigOmega x + bigOmega y := by
  have hxy : 1 ≤ x * y := Nat.mul_pos hx hy
  have hunion : primeDivisorSupport (x * y) = primeDivisorSupport x ∪ primeDivisorSupport y := by
    ext p
    rw [Finset.mem_union, mem_primeDivisorSupport_iff hxy,
      mem_primeDivisorSupport_iff hx, mem_primeDivisorSupport_iff hy]
    constructor
    · intro ⟨hp, hd⟩
      rcases hp.dvd_mul.mp hd with h1 | h2
      · exact Or.inl ⟨hp, h1⟩
      · exact Or.inr ⟨hp, h2⟩
    · rintro (⟨hp, h1⟩ | ⟨hp, h2⟩)
      · exact ⟨hp, dvd_mul_of_dvd_left h1 y⟩
      · exact ⟨hp, dvd_mul_of_dvd_right h2 x⟩
  have hsum_ext : ∀ (a : ℕ) (ha : 1 ≤ a) (S : Finset ℕ),
      primeDivisorSupport a ⊆ S → (∀ p ∈ S, Nat.Prime p) →
      ∑ p ∈ S, eDepthExec a p = bigOmega a := fun a ha S hsub hpr => by
    unfold bigOmega
    symm
    refine Finset.sum_subset hsub fun p hpS hpnot => ?_
    have hnd : ¬ (p ∣ a) := fun hd => hpnot ((mem_primeDivisorSupport_iff ha).mpr ⟨hpr p hpS, hd⟩)
    exact eDepthExec_zero_of_not_dvd ha (hpr p hpS).two_le hnd
  have hall_pr : ∀ p ∈ primeDivisorSupport x ∪ primeDivisorSupport y, Nat.Prime p := fun p hp => by
    rw [← hunion, mem_primeDivisorSupport_iff hxy] at hp; exact hp.1
  conv_lhs => unfold bigOmega
  rw [hunion]
  have hterm : ∑ p ∈ primeDivisorSupport x ∪ primeDivisorSupport y, eDepthExec (x * y) p =
      ∑ p ∈ primeDivisorSupport x ∪ primeDivisorSupport y, (eDepthExec x p + eDepthExec y p) :=
    Finset.sum_congr rfl fun p hp => eDepthExec_mul hx hy (hall_pr p hp)
  rw [hterm, Finset.sum_add_distrib,
    hsum_ext x hx _ Finset.subset_union_left hall_pr,
    hsum_ext y hy _ Finset.subset_union_right hall_pr]

private theorem bigOmega_eq_primeFactorsList_length : ∀ {n : ℕ}, 1 ≤ n →
    bigOmega n = n.primeFactorsList.length := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    rcases eq_or_lt_of_le hn with rfl | hgt1
    · rw [bigOmega_one_eq]; simp
    · set p := n.minFac
      have hp : Nat.Prime p := Nat.minFac_prime (by linarith)
      have hpm : p * (n / p) = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
      have hdiv_pos : 1 ≤ n / p := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hpm; linarith
      have hdiv_lt : n / p < n := Nat.div_lt_self (by linarith) hp.one_lt
      have hbo : bigOmega n = 1 + bigOmega (n / p) := by
        conv_lhs => rw [← hpm]
        rw [bigOmega_mul_eq hp.pos hdiv_pos, bigOmega_prime_eq hp]
      have hlen : n.primeFactorsList.length = 1 + (n / p).primeFactorsList.length := by
        have hperm := Nat.perm_primeFactorsList_mul hp.ne_zero (Nat.ne_of_gt hdiv_pos)
        rw [hpm, Nat.primeFactorsList_prime hp] at hperm
        simpa [List.length_cons, add_comm] using hperm.length_eq
      rw [hbo, hlen, ih (n / p) hdiv_lt hdiv_pos]

private theorem prime_of_bigOmega_eq_one {n : ℕ} (hn : 1 ≤ n) (hbo : bigOmega n = 1) :
    Nat.Prime n := by
  rw [bigOmega_eq_primeFactorsList_length hn] at hbo
  rcases List.length_eq_one_iff.mp hbo with ⟨p, hp⟩
  have hmem : p ∈ n.primeFactorsList := by rw [hp]; simp
  have hpr : Nat.Prime p := Nat.prime_of_mem_primeFactorsList hmem
  have hprod : n.primeFactorsList.prod = n := Nat.prod_primeFactorsList (by linarith)
  rw [hp, List.prod_singleton] at hprod
  rwa [← hprod]

private theorem eq_one_of_bigOmega_eq_zero {n : ℕ} (hn : 1 ≤ n) (hbo : bigOmega n = 0) : n = 1 := by
  rw [bigOmega_eq_primeFactorsList_length hn] at hbo
  have hnil : n.primeFactorsList = [] := List.eq_nil_of_length_eq_zero hbo
  have hprod : n.primeFactorsList.prod = n := Nat.prod_primeFactorsList (by linarith)
  rw [hnil, List.prod_nil] at hprod
  exact hprod.symm

-- ============================================================================
-- SECTION 3: k-ROOT UNIQUENESS & ITERATED PEEL TOWER (`#126.1`–`#126.6`)
-- ============================================================================

/-- **`#126.1` (Pure-`ℕ` `k`-th Root Uniqueness):** -/
theorem isExactKRoot_unique {k N z₁ z₂ : ℕ} (_hk : 1 ≤ k)
    (h1 : IsExactKRoot k N z₁) (h2 : IsExactKRoot k N z₂) : z₁ = z₂ := by
  rcases lt_trichotomy z₁ z₂ with hlt | heq | hgt
  · exfalso
    have hpow : (z₁ + 1) ^ k ≤ z₂ ^ k := Nat.pow_le_pow_left hlt k
    linarith [h1.2, h2.1]
  · exact heq
  · exfalso
    have hpow : (z₂ + 1) ^ k ≤ z₁ ^ k := Nat.pow_le_pow_left hgt k
    linarith [h2.2, h1.1]

/-- **`#126.2` (Exact Single Peel Step):** -/
theorem peelCofactor_step_exact {N i : ℕ} (hc : 2 ≤ peelCofactor N i) :
    Nat.Prime (peelPrime N i) ∧
    peelPrime N i * peelCofactor N (i + 1) = peelCofactor N i ∧
    peelCofactor N (i + 1) < peelCofactor N i := by
  have hp : Nat.Prime (peelPrime N i) := Nat.minFac_prime (by linarith)
  have hnot1 : ¬ (peelCofactor N i ≤ 1) := by linarith
  have hnext : peelCofactor N (i + 1) = peelCofactor N i / peelPrime N i := by
    dsimp only [peelCofactor, peelPrime]
    simp only [hnot1, ↓reduceIte]
  rw [hnext]
  exact ⟨hp, Nat.mul_div_cancel' (Nat.minFac_dvd _), Nat.div_lt_self (by linarith) hp.one_lt⟩

/-- **`#126.3` (Peel Cofactor `bigOmega` Descent & Prefix Factorization):** -/
theorem peelCofactor_bigOmega_sub {k N i : ℕ} (hK : IsKLike k N) (hi : i ≤ k) :
    1 ≤ peelCofactor N i ∧
    bigOmega (peelCofactor N i) = k - i ∧
    peelPrefixProd N i * peelCofactor N i = N := by
  induction i with
  | zero =>
    exact ⟨hK.1, by simpa [peelCofactor] using hK.2, by simp [peelCofactor, peelPrefixProd, peelPrimeList]⟩
  | succ m ih =>
    have hm : m ≤ k := Nat.le_of_succ_le hi
    obtain ⟨hcm1, hbo_m, hprod_m⟩ := ih hm
    have hcm2 : 2 ≤ peelCofactor N m := by
      rcases eq_or_lt_of_le hcm1 with h1 | hgt
      · rw [← h1, bigOmega_one_eq] at hbo_m
        have hsub := Nat.sub_add_cancel hm; linarith
      · exact hgt
    obtain ⟨hp, hmul, _⟩ := peelCofactor_step_exact hcm2
    have hcm1_pos : 1 ≤ peelCofactor N (m + 1) := Nat.pos_of_ne_zero fun h0 => by
      rw [h0, mul_zero] at hmul; linarith
    have hbo_step : bigOmega (peelCofactor N m) = 1 + bigOmega (peelCofactor N (m + 1)) := by
      conv_lhs => rw [← hmul]
      rw [bigOmega_mul_eq hp.pos hcm1_pos, bigOmega_prime_eq hp]
    have hbo_next : bigOmega (peelCofactor N (m + 1)) = k - (m + 1) := by
      have h1 := Nat.sub_add_cancel hm
      have h2 := Nat.sub_add_cancel hi
      linarith
    have hpref : peelPrefixProd N (m + 1) = peelPrefixProd N m * peelPrime N m := by
      unfold peelPrefixProd peelPrimeList
      rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
    refine ⟨hcm1_pos, hbo_next, ?_⟩
    rw [hpref, mul_assoc, hmul, hprod_m]

/-- **`#126.4` (Monotonicity of Peeled Primes):** -/
theorem peelPrime_monotone {k N i : ℕ} (hK : IsKLike k N) (hi : i + 1 < k) :
    peelPrime N i ≤ peelPrime N (i + 1) := by
  have h1 := peelCofactor_bigOmega_sub hK (by linarith : i ≤ k)
  have h2 := peelCofactor_bigOmega_sub hK (by linarith : i + 1 ≤ k)
  have hc1 : 2 ≤ peelCofactor N i := by
    by_contra hlt; have h1' : peelCofactor N i = 1 := le_antisymm (Nat.le_of_not_lt hlt) h1.1
    rw [h1', bigOmega_one_eq] at h1; have := Nat.sub_add_cancel (by linarith : i ≤ k); linarith
  have hc2 : 2 ≤ peelCofactor N (i + 1) := by
    by_contra hlt; have h1' : peelCofactor N (i + 1) = 1 := le_antisymm (Nat.le_of_not_lt hlt) h2.1
    rw [h1', bigOmega_one_eq] at h2; have := Nat.sub_add_cancel (by linarith : i + 1 ≤ k); linarith
  obtain ⟨_, hmul, _⟩ := peelCofactor_step_exact hc1
  obtain ⟨hp2, _, _⟩ := peelCofactor_step_exact hc2
  have hdvd : peelPrime N (i + 1) ∣ peelCofactor N i :=
    dvd_trans (Nat.minFac_dvd (peelCofactor N (i + 1))) ⟨peelPrime N i, by rw [mul_comm, hmul]⟩
  exact Nat.minFac_le_of_dvd hp2.two_le hdvd

private theorem peelPrime_le_of_le {k N i j : ℕ} (hK : IsKLike k N) (hij : i ≤ j) (hj : j < k) :
    peelPrime N i ≤ peelPrime N j := by
  induction j with
  | zero =>
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero hij
    subst hi0; exact le_rfl
  | succ m ih =>
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact le_trans (ih (Nat.lt_succ_iff.mp hlt) (by linarith)) (peelPrime_monotone hK hj)

private theorem minFac_pow_bigOmega_le {n : ℕ} (hn : 1 ≤ n) :
    n.minFac ^ bigOmega n ≤ n := by
  rw [bigOmega_eq_primeFactorsList_length hn]
  have hprod : n.primeFactorsList.prod = n := Nat.prod_primeFactorsList (by linarith)
  have hle : ∀ l : List ℕ, (∀ q ∈ l, n.minFac ≤ q) → n.minFac ^ l.length ≤ l.prod := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons q qs ih =>
      intro hall
      simp only [List.length_cons, List.prod_cons, pow_succ']
      exact Nat.mul_le_mul (hall q List.mem_cons_self)
        (ih fun r hr => hall r (List.mem_cons_of_mem q hr))
  conv_rhs => rw [← hprod]
  refine hle _ fun q hq => ?_
  have hpr := Nat.prime_of_mem_primeFactorsList hq
  have hdvd := Nat.dvd_of_mem_primeFactorsList hq
  exact Nat.minFac_le_of_dvd hpr.two_le hdvd

/-- **`#126.5` (Universal `k`-Root Peel Step Bounds):** -/
theorem kRoot_peel_step_bounds {k N i : ℕ} (hK : IsKLike k N) (hi : i < k) :
    let r := k - i
    peelPrime N i ^ r ≤ peelCofactor N i ∧
    peelPrime N i ^ (r - 1) ≤ peelCofactor N (i + 1) ∧
    peelCofactor N i ^ (r - 1) ≤ peelCofactor N (i + 1) ^ r := by
  dsimp only
  obtain ⟨hcm1, hbo_m, _⟩ := peelCofactor_bigOmega_sub hK hi.le
  have hr1 : 1 ≤ k - i := by have := Nat.sub_add_cancel hi.le; linarith
  have hcm2 : 2 ≤ peelCofactor N i := by
    by_contra hlt; have h1' : peelCofactor N i = 1 := le_antisymm (Nat.le_of_not_lt hlt) hcm1
    rw [h1', bigOmega_one_eq] at hbo_m; linarith
  obtain ⟨hp, hmul, _⟩ := peelCofactor_step_exact hcm2
  have h1 : peelPrime N i ^ (k - i) ≤ peelCofactor N i := by
    rw [← hbo_m]; exact minFac_pow_bigOmega_le hcm1
  have hr_eq : (k - i - 1) + 1 = k - i := Nat.sub_add_cancel hr1
  have h2 : peelPrime N i ^ (k - i - 1) ≤ peelCofactor N (i + 1) := by
    have hmul_le : peelPrime N i * peelPrime N i ^ (k - i - 1) ≤ peelPrime N i * peelCofactor N (i + 1) := by
      rw [← pow_succ', hr_eq, hmul]; exact h1
    exact Nat.le_of_mul_le_mul_left hmul_le hp.pos
  have h3 : peelCofactor N i ^ (k - i - 1) ≤ peelCofactor N (i + 1) ^ (k - i) := by
    rw [← hmul, mul_pow, ← hr_eq, pow_succ']
    exact Nat.mul_le_mul_right _ h2
  exact ⟨h1, h2, h3⟩

/-- **`#126.6` (Terminal Top Prime & `k`-Root Peel Ceiling):** -/
theorem peelTower_terminal_top_prime_and_le_kRoot {k N : ℕ} (hK : IsKLike k N) (hk : 1 ≤ k) :
    peelCofactor N k = 1 ∧
    Nat.Prime (peelCofactor N (k - 1)) ∧
    N ≤ peelPrime N (k - 1) ^ k ∧
    (∀ i z : ℕ, i < k → IsExactKRoot (k - i) (peelCofactor N i) z → peelPrime N i ≤ z) := by
  have hk_end := peelCofactor_bigOmega_sub hK le_rfl
  have hCk1 : peelCofactor N k = 1 := eq_one_of_bigOmega_eq_zero hk_end.1 (by simpa using hk_end.2.1)
  have hkm1 := peelCofactor_bigOmega_sub hK (Nat.sub_le k 1)
  have hsub1 : k - (k - 1) = 1 := Nat.sub_sub_self hk
  have htop_pr : Nat.Prime (peelCofactor N (k - 1)) :=
    prime_of_bigOmega_eq_one hkm1.1 (by rw [hkm1.2.1, hsub1])
  have hN_eq : peelPrefixProd N k = N := by
    have h := hk_end.2.2; rw [hCk1, mul_one] at h; exact h
  have hN_le : N ≤ peelPrime N (k - 1) ^ k := by
    conv_lhs => rw [← hN_eq]
    unfold peelPrefixProd peelPrimeList
    have hprod_le : ∀ m : ℕ, m ≤ k → ((List.range m).map (peelPrime N)).prod ≤ peelPrime N (k - 1) ^ m := by
      intro m hm
      induction m with
      | zero => simp
      | succ j ih =>
        rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, pow_succ]
        exact Nat.mul_le_mul (ih (by linarith))
          (peelPrime_le_of_le hK (by have := Nat.sub_add_cancel hk; linarith) (by have := Nat.sub_add_cancel hk; linarith))
    exact hprod_le k le_rfl
  refine ⟨hCk1, htop_pr, hN_le, fun i z hi hroot => ?_⟩
  have hstep := (kRoot_peel_step_bounds hK hi).1
  by_contra hgt
  have hlt : z + 1 ≤ peelPrime N i := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
  have hpow : (z + 1) ^ (k - i) ≤ peelPrime N i ^ (k - i) := Nat.pow_le_pow_left hlt (k - i)
  linarith [hroot.2]

-- ============================================================================
-- SECTION 4: k-DUAL RECIPROCAL LATTICE, GCD RECOVERY & BOOLEAN HYPERCUBE
-- ============================================================================

private theorem peelPrime_dvd_and_prime {k N j : ℕ} (hK : IsKLike k N) (hj : j < k) :
    Nat.Prime (peelPrime N j) ∧ peelPrime N j ∣ N := by
  have hsub := peelCofactor_bigOmega_sub hK hj.le
  have hc2 : 2 ≤ peelCofactor N j := by
    by_contra hlt; have h1 : peelCofactor N j = 1 := le_antisymm (Nat.le_of_not_lt hlt) hsub.1
    rw [h1, bigOmega_one_eq] at hsub; have := Nat.sub_add_cancel hj.le; linarith
  obtain ⟨hp, _, _⟩ := peelCofactor_step_exact hc2
  exact ⟨hp, dvd_trans (Nat.minFac_dvd (peelCofactor N j)) ⟨peelPrefixProd N j, by rw [mul_comm, hsub.2.2]⟩⟩

/-- **`#126.7` (Dual Reciprocal Antitonicity & `(k - 1)`-Like Factorization):** -/
theorem dualReciprocal_order_and_kMinusOneLike {k N j₁ j₂ : ℕ} (hK : IsKLike k N)
    (h12 : j₁ ≤ j₂) (hj₂ : j₂ < k) :
    dualReciprocal N j₂ ≤ dualReciprocal N j₁ ∧
    IsKLike (k - 1) (dualReciprocal N j₁) ∧
    peelPrime N j₁ * dualReciprocal N j₁ = N := by
  have hj₁ : j₁ < k := lt_of_le_of_lt h12 hj₂
  obtain ⟨hp1, hd1⟩ := peelPrime_dvd_and_prime hK hj₁
  obtain ⟨hp2, _⟩ := peelPrime_dvd_and_prime hK hj₂
  have hle : peelPrime N j₁ ≤ peelPrime N j₂ := peelPrime_le_of_le hK h12 hj₂
  have hmul : peelPrime N j₁ * dualReciprocal N j₁ = N := Nat.mul_div_cancel' hd1
  have hD1_pos : 1 ≤ dualReciprocal N j₁ := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, mul_zero] at hmul; linarith [hK.1]
  have hbo : bigOmega (dualReciprocal N j₁) = k - 1 := by
    have h1 : bigOmega N = 1 + bigOmega (dualReciprocal N j₁) := by
      conv_lhs => rw [← hmul]
      rw [bigOmega_mul_eq hp1.pos hD1_pos, bigOmega_prime_eq hp1]
    have hsub := Nat.sub_add_cancel (by linarith : 1 ≤ k)
    rw [hK.2] at h1; linarith
  exact ⟨Nat.div_le_div_left hle hp1.pos, ⟨hD1_pos, hbo⟩, hmul⟩

/-- **`#126.8` (Complete `k`-Dual Reciprocal Product Law `∏ D_j = N^(k - 1)`):** -/
theorem dualReciprocal_prod_eq_pow {k N : ℕ} (hK : IsKLike k N) (hk : 1 ≤ k) :
    (dualReciprocalList N k).prod = N ^ (k - 1) := by
  have hterm : ∀ m : ℕ, m ≤ k →
      ((List.range m).map (dualReciprocal N)).prod * ((List.range m).map (peelPrime N)).prod = N ^ m := by
    intro m hm
    induction m with
    | zero => simp
    | succ j ih =>
      rw [List.range_succ, List.map_append, List.map_append, List.prod_append, List.prod_append,
        List.map_singleton, List.map_singleton, List.prod_singleton, List.prod_singleton, pow_succ]
      have hmul := (dualReciprocal_order_and_kMinusOneLike hK le_rfl hm).2.2
      calc (((List.range j).map (dualReciprocal N)).prod * dualReciprocal N j) *
            (((List.range j).map (peelPrime N)).prod * peelPrime N j)
          = (((List.range j).map (dualReciprocal N)).prod * ((List.range j).map (peelPrime N)).prod) *
              (peelPrime N j * dualReciprocal N j) := by ring
        _ = N ^ j * N := by rw [ih (by linarith), hmul]
  have hk_end := peelCofactor_bigOmega_sub hK le_rfl
  have hCk1 := (peelTower_terminal_top_prime_and_le_kRoot hK hk).1
  have hprefN : ((List.range k).map (peelPrime N)).prod = N := by
    change peelPrefixProd N k = N
    have h := hk_end.2.2; rw [hCk1, mul_one] at h; exact h
  have hfull := hterm k le_rfl
  rw [hprefN] at hfull
  have hpow : N ^ k = N ^ (k - 1) * N := by rw [← pow_succ, Nat.sub_add_cancel hk]
  rw [hpow] at hfull
  exact Nat.eq_of_mul_eq_mul_right hK.1 hfull

private theorem natRadical_dvd_self {N : ℕ} (_hN : 1 ≤ N) : natRadical N ∣ N := by
  unfold natRadical
  have hcop : ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p ∧ p ∣ N) → (∏ p ∈ S, p) ∣ N := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simp
    | @insert p s hps ih =>
      intro hall
      rw [Finset.prod_insert hps]
      have hp := hall p (Finset.mem_insert_self p s)
      have hs := ih fun q hq => hall q (Finset.mem_insert_of_mem hq)
      have hc : Nat.Coprime p (∏ q ∈ s, q) :=
        Nat.Coprime.prod_right fun q hq =>
          (Nat.coprime_primes hp.1 (hall q (Finset.mem_insert_of_mem hq)).1).mpr (fun he => hps (he ▸ hq))
      exact hc.mul_dvd_of_dvd_of_dvd hp.2 hs
  exact hcop N.primeFactors fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors hp, Nat.dvd_of_mem_primeFactors hp⟩

private theorem prime_dvd_finset_prod_id {r : ℕ} (hr : Nat.Prime r) (s : Finset ℕ)
    (hd : r ∣ ∏ x ∈ s, x) : ∃ x ∈ s, r ∣ x := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at hd
    exact absurd hd hr.not_dvd_one
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat] at hd
    rcases hr.dvd_mul.mp hd with ha | ht
    · exact ⟨a, Finset.mem_insert_self a t, ha⟩
    · rcases ih ht with ⟨x, hx, hrx⟩
      exact ⟨x, Finset.mem_insert_of_mem hx, hrx⟩

/-- **`#126.9` (General Distinct-Support & Pure `P-k` Squarefree Dual-Reciprocal GCD Recovery):** -/
theorem distinctSupport_dualReciprocal_gcd {N p : ℕ} (hN : 1 ≤ N)
    (hcard : 2 ≤ N.primeFactors.card) (hp : p ∈ N.primeFactors) :
    (N.primeFactors.erase p).gcd (fun q => N / q) = powerCorePart N * p ∧
    (Squarefree N → (N.primeFactors.erase p).gcd (fun q => N / q) = p) := by
  set S := N.primeFactors
  set R := natRadical N
  set C := powerCorePart N
  have hRN : R ∣ N := natRadical_dvd_self hN
  have hCR : C * R = N := Nat.div_mul_cancel hRN
  have hCpos : 1 ≤ C := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hCR; linarith
  have hRpos : 1 ≤ R := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hCR; linarith
  have hNq : ∀ q ∈ S, N / q = C * (∏ s ∈ S.erase q, s) := fun q hq => by
    have hq_pr := Nat.prime_of_mem_primeFactors hq
    have hR_split : R = q * (∏ s ∈ S.erase q, s) := (Finset.mul_prod_erase S id hq).symm
    have hmul : q * (C * (∏ s ∈ S.erase q, s)) = N := by
      rw [← hCR, hR_split]; ring
    exact Nat.eq_of_mul_eq_mul_left hq_pr.pos (by rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hq), hmul])
  have hCp_dvd : C * p ∣ (S.erase p).gcd (fun q => N / q) := by
    refine Finset.dvd_gcd fun q hq => ?_
    have hqS := (Finset.mem_erase.mp hq).2
    have hqp := (Finset.mem_erase.mp hq).1
    rw [hNq q hqS]
    have hp_in : p ∈ S.erase q := Finset.mem_erase.mpr ⟨Ne.symm hqp, hp⟩
    exact mul_dvd_mul_left C (Finset.dvd_prod_of_mem id hp_in)
  obtain ⟨m, hm⟩ := hCp_dvd
  have hne_er : (S.erase p).Nonempty := by
    have hcard_er : 1 ≤ (S.erase p).card := by
      rw [Finset.card_erase_of_mem hp]; have := Nat.sub_add_cancel (by linarith : 1 ≤ S.card); linarith
    exact Finset.card_pos.mp hcard_er
  obtain ⟨q₀, hq₀⟩ := hne_er
  have hg_dvd_q0 : C * p * m ∣ C * (∏ s ∈ S.erase q₀, s) := by
    rw [← hm, ← hNq q₀ (Finset.mem_erase.mp hq₀).2]
    exact Finset.gcd_dvd hq₀
  have hpm_dvd_R : p * m ∣ R := by
    have h1 : p * m ∣ ∏ s ∈ S.erase q₀, s :=
      (mul_dvd_mul_iff_left (Nat.ne_of_gt hCpos)).mp (by rwa [mul_assoc] at hg_dvd_q0)
    have hR_split : R = q₀ * (∏ s ∈ S.erase q₀, s) :=
      (Finset.mul_prod_erase S id (Finset.mem_erase.mp hq₀).2).symm
    rw [hR_split]; exact dvd_mul_of_dvd_right h1 q₀
  have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, mul_zero] at hpm_dvd_R; exact (Nat.ne_of_gt hRpos) (zero_dvd_iff.mp hpm_dvd_R)
  have hm_eq1 : m = 1 := by
    by_contra hne1
    set r := m.minFac
    have hr_pr : Nat.Prime r := Nat.minFac_prime hne1
    have hrm : r ∣ m := Nat.minFac_dvd m
    have hpr_dvd_R : p * r ∣ R := dvd_trans (mul_dvd_mul_left p hrm) hpm_dvd_R
    have hr_dvd_R : r ∣ R := dvd_trans (dvd_mul_left r p) hpr_dvd_R
    have hrS : r ∈ S := by
      rcases prime_dvd_finset_prod_id hr_pr S hr_dvd_R with ⟨s, hsS, hrs⟩
      have heq := (Nat.prime_dvd_prime_iff_eq hr_pr (Nat.prime_of_mem_primeFactors hsS)).mp hrs
      rwa [heq]
    have hr_ne_p : r ≠ p := by
      intro hrp; subst hrp
      have hR_sp : R = r * (∏ s ∈ S.erase r, s) := (Finset.mul_prod_erase S id hrS).symm
      rw [hR_sp] at hpr_dvd_R
      have hr_er : r ∣ ∏ s ∈ S.erase r, s := (mul_dvd_mul_iff_left hr_pr.ne_zero).mp hpr_dvd_R
      rcases prime_dvd_finset_prod_id hr_pr (S.erase r) hr_er with ⟨s, hs, hrs⟩
      have heq := (Nat.prime_dvd_prime_iff_eq hr_pr (Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hs).2)).mp hrs
      exact (Finset.mem_erase.mp hs).1 heq.symm
    have hr_mem_er : r ∈ S.erase p := Finset.mem_erase.mpr ⟨hr_ne_p, hrS⟩
    have hg_dvd_r : C * p * m ∣ C * (∏ s ∈ S.erase r, s) := by
      rw [← hm, ← hNq r hrS]; exact Finset.gcd_dvd hr_mem_er
    have hpm_er : p * m ∣ ∏ s ∈ S.erase r, s :=
      (mul_dvd_mul_iff_left (Nat.ne_of_gt hCpos)).mp (by rwa [mul_assoc] at hg_dvd_r)
    have hr_er : r ∣ ∏ s ∈ S.erase r, s := dvd_trans (dvd_trans hrm (dvd_mul_left m p)) hpm_er
    rcases prime_dvd_finset_prod_id hr_pr (S.erase r) hr_er with ⟨s, hs, hrs⟩
    have heq := (Nat.prime_dvd_prime_iff_eq hr_pr (Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hs).2)).mp hrs
    exact (Finset.mem_erase.mp hs).1 heq.symm
  have hmain : (S.erase p).gcd (fun q => N / q) = C * p := by rw [hm, hm_eq1, mul_one]
  refine ⟨hmain, fun hsqf => ?_⟩
  rw [hmain]
  have hC1 : C = 1 := by
    by_contra hCne1
    set r := C.minFac
    have hr_pr : Nat.Prime r := Nat.minFac_prime hCne1
    have hrC : r ∣ C := Nat.minFac_dvd C
    have hrN : r ∣ N := hCR ▸ dvd_mul_of_dvd_left hrC R
    have hrS : r ∈ S := Nat.mem_primeFactors.mpr ⟨hr_pr, hrN, Nat.ne_of_gt hN⟩
    have hrR : r ∣ R := Finset.dvd_prod_of_mem id hrS
    have hrr : r * r ∣ N := hCR ▸ mul_dvd_mul hrC hrR
    exact hr_pr.ne_one (Nat.isUnit_iff.mp (hsqf r hrr))
  rw [hC1, one_mul]

/-- **`#126.10` (Boolean `2^k` Reciprocal Hypercube Involution & Sphenic `k = 3` Triangle):** -/
theorem subsetReciprocal_involution_and_sphenic_triangle {k N : ℕ} (hK : IsKLike k N) (hk : 1 ≤ k)
    (I : Finset ℕ) (hI : I ⊆ Finset.range k) :
    subsetReciprocal N I = subsetPrimeProd N (Finset.range k \ I) ∧
    subsetReciprocal N (Finset.range k \ I) = subsetPrimeProd N I ∧
    bigOmega (subsetPrimeProd N I) + bigOmega (subsetReciprocal N I) = k := by
  have hk_end := peelCofactor_bigOmega_sub hK le_rfl
  have hCk1 := (peelTower_terminal_top_prime_and_le_kRoot hK hk).1
  have hfull_prod : subsetPrimeProd N (Finset.range k) = N := by
    have hlist : ((List.range k).map (peelPrime N)).prod = ∏ i ∈ Finset.range k, peelPrime N i := by
      clear hk_end hCk1 hI I hK hk
      induction k with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
          Finset.prod_range_succ, ih]
    unfold subsetPrimeProd; rw [← hlist]
    change peelPrefixProd N k = N
    have h := hk_end.2.2; rw [hCk1, mul_one] at h; exact h
  have hsplit : subsetPrimeProd N I * subsetPrimeProd N (Finset.range k \ I) = N := by
    unfold subsetPrimeProd
    rw [mul_comm, Finset.prod_sdiff hI]
    exact hfull_prod
  have hpos1 : 1 ≤ subsetPrimeProd N I := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, zero_mul] at hsplit; linarith [hK.1]
  have hpos2 : 1 ≤ subsetPrimeProd N (Finset.range k \ I) := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, mul_zero] at hsplit; linarith [hK.1]
  have hrec1 : subsetReciprocal N I = subsetPrimeProd N (Finset.range k \ I) := by
    unfold subsetReciprocal
    exact Nat.eq_of_mul_eq_mul_left hpos1 (by rw [Nat.mul_div_cancel' ⟨_, hsplit.symm⟩, hsplit])
  have hrec2 : subsetReciprocal N (Finset.range k \ I) = subsetPrimeProd N I := by
    unfold subsetReciprocal
    exact Nat.eq_of_mul_eq_mul_left hpos2
      (by rw [Nat.mul_div_cancel' ⟨_, by rw [mul_comm, hsplit]⟩, mul_comm, hsplit])
  refine ⟨hrec1, hrec2, ?_⟩
  rw [hrec1, ← bigOmega_mul_eq hpos1 hpos2, hsplit, hK.2]

-- ============================================================================
-- SECTION 5: SINGLE k-TH POWER SHELL (k-1)-HIT CAP & LEGENDRE BP_r CASCADE
-- ============================================================================

/-- **`#126.11` (Post-`k`-Root `bigOmega < k` Ceiling):** -/
theorem post_kRoot_omega_lt {k z B n : ℕ} (_hk : 1 ≤ k) (hn2 : 2 ≤ n) (hnB : n ≤ B)
    (hB : B < (z + 1) ^ k) (hrough : ∀ p : ℕ, Nat.Prime p → p ≤ z → ¬ (p ∣ n)) :
    bigOmega n < k := by
  have hz1 : 1 ≤ z := by
    by_contra h0; have hz0 : z = 0 := Nat.eq_zero_of_not_pos h0
    rw [hz0, zero_add, one_pow] at hB; linarith
  have hpow : (z + 1) ^ bigOmega n ≤ n := by
    rw [bigOmega_eq_primeFactorsList_length (by linarith)]
    have hprod : n.primeFactorsList.prod = n := Nat.prod_primeFactorsList (by linarith)
    have hle : ∀ l : List ℕ, (∀ q ∈ l, z + 1 ≤ q) → (z + 1) ^ l.length ≤ l.prod := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons q qs ih =>
        intro hall
        simp only [List.length_cons, List.prod_cons, pow_succ']
        exact Nat.mul_le_mul (hall q List.mem_cons_self) (ih fun r hr => hall r (List.mem_cons_of_mem q hr))
    conv_rhs => rw [← hprod]
    refine hle _ fun q hq => ?_
    have hpr := Nat.prime_of_mem_primeFactorsList hq
    have hd := Nat.dvd_of_mem_primeFactorsList hq
    exact Nat.lt_of_not_ge fun hle' => hrough q hpr hle' hd
  have hlt : (z + 1) ^ bigOmega n < (z + 1) ^ k := lt_of_le_of_lt (hpow.trans hnB) hB
  exact (Nat.pow_lt_pow_iff_right (by linarith : 1 < z + 1)).mp hlt

/-- **`#126.12` (No `k`-th Powers in a Single `k`-th Power Shell):** -/
theorem singleKPowerShell_no_kth_powers {k M A B n : ℕ}
    (hshell : SingleKPowerShell k M A B) (hn : n ∈ Finset.Icc A B) (r : ℕ) :
    r ^ k ≠ n := by
  intro heq
  simp only [Finset.mem_Icc] at hn
  rcases le_or_gt r M with hle | hgt
  · have := Nat.pow_le_pow_left hle k; linarith [hshell.1]
  · have := Nat.pow_le_pow_left hgt k; linarith [hshell.2.2]

/-- **`#126.13` (Single `k`-th Power Shell `(k - 1)`-Hit Cap & Top Cofactor Primality):** -/
theorem singleKPowerShell_band_hit_cap_and_top_prime {k M z A B n : ℕ}
    (hk : 2 ≤ k) (hshell : SingleKPowerShell k M A B) (hB : B < (z + 1) ^ (k + 1))
    (hn : n ∈ zRoughSlice z A B) :
    bandPrimeMultCount z M n ≤ k - 1 ∧
    (bandPrimeMultCount z M n = k - 1 →
      let Q := (n.primeFactorsList.filter (fun p => Nat.blt z p && Nat.ble p M)).prod
      Q ∣ n ∧ M < n / Q ∧ Nat.Prime (n / Q)) := by
  simp only [zRoughSlice, Finset.mem_filter, Finset.mem_Icc] at hn
  rcases hn with ⟨⟨hAn, hnB⟩, hn2, hrough⟩
  have hbo_lt : bigOmega n < k + 1 := post_kRoot_omega_lt (by linarith) hn2 hnB hB hrough
  have hbo_le : bigOmega n ≤ k := Nat.lt_succ_iff.mp hbo_lt
  have hlen_le : n.primeFactorsList.length ≤ k := by
    rwa [← bigOmega_eq_primeFactorsList_length (by linarith)]
  have hfilt_le : bandPrimeMultCount z M n ≤ n.primeFactorsList.length := List.length_filter_le _ _
  have hcap : bandPrimeMultCount z M n ≤ k - 1 := by
    by_contra hgt
    have hge_k : k ≤ bandPrimeMultCount z M n := by
      have := Nat.sub_add_cancel (by linarith : 1 ≤ k); linarith
    have heq_len : (n.primeFactorsList.filter (fun p => Nat.blt z p && Nat.ble p M)).length = n.primeFactorsList.length :=
      le_antisymm hfilt_le (le_trans hlen_le hge_k)
    have hall_le_M : ∀ p ∈ n.primeFactorsList, p ≤ M := by
      have hsub := List.filter_sublist (l := n.primeFactorsList) (p := fun p => Nat.blt z p && Nat.ble p M)
      have heq_l : n.primeFactorsList.filter (fun p => Nat.blt z p && Nat.ble p M) = n.primeFactorsList :=
        hsub.eq_of_length heq_len
      intro p hp
      rw [← heq_l, List.mem_filter] at hp
      exact Nat.ble_eq.mp (Bool.and_eq_true_iff.mp hp.2).2
    have hprod_le : ∀ l : List ℕ, (∀ p ∈ l, p ≤ M) → l.prod ≤ M ^ l.length := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons q qs ih =>
        intro hall
        simp only [List.length_cons, List.prod_cons, pow_succ']
        exact Nat.mul_le_mul (hall q List.mem_cons_self) (ih fun r hr => hall r (List.mem_cons_of_mem q hr))
    have hn_le : n ≤ M ^ k := by
      have hlen_k : n.primeFactorsList.length = k := le_antisymm hlen_le (le_trans hge_k hfilt_le)
      rw [← Nat.prod_primeFactorsList (by linarith : n ≠ 0), ← hlen_k]
      exact hprod_le _ hall_le_M
    linarith [hshell.1]
  refine ⟨hcap, fun heq => ?_⟩
  dsimp only
  set fl := n.primeFactorsList.filter (fun p => Nat.blt z p && Nat.ble p M)
  set Q := fl.prod
  have hsub_fl : fl.Sublist n.primeFactorsList := List.filter_sublist
  have hQ_dvd : Q ∣ n := by
    rw [← Nat.prod_primeFactorsList (by linarith : n ≠ 0)]
    exact hsub_fl.prod_dvd_prod
  have hQ_le : Q ≤ M ^ (k - 1) := by
    have hprod_le : ∀ l : List ℕ, (∀ p ∈ l, p ≤ M) → l.prod ≤ M ^ l.length := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons q qs ih =>
        intro hall
        simp only [List.length_cons, List.prod_cons, pow_succ']
        exact Nat.mul_le_mul (hall q List.mem_cons_self) (ih fun r hr => hall r (List.mem_cons_of_mem q hr))
    rw [← heq]
    exact hprod_le fl fun p hp => Nat.ble_eq.mp (Bool.and_eq_true_iff.mp (List.mem_filter.mp hp).2).2
  have hQ_pos : 1 ≤ Q := Nat.pos_of_ne_zero fun h0 => by
    rw [h0] at hQ_dvd; linarith [zero_dvd_iff.mp hQ_dvd]
  have hQZ : Q * (n / Q) = n := Nat.mul_div_cancel' hQ_dvd
  have hM_lt_Z : M < n / Q := by
    by_contra hle
    have hZM : n / Q ≤ M := Nat.le_of_not_lt hle
    have hn_le : n ≤ M ^ k := by
      rw [← hQZ, show M ^ k = M ^ (k - 1) * M by rw [← pow_succ, Nat.sub_add_cancel (by linarith)]]
      exact Nat.mul_le_mul hQ_le hZM
    linarith [hshell.1]
  have hQ_bo : bigOmega Q = k - 1 := by
    have hbo_list : ∀ l : List ℕ, (∀ p ∈ l, Nat.Prime p) → 1 ≤ l.prod ∧ bigOmega l.prod = l.length := by
      intro l
      induction l with
      | nil => intro _; exact ⟨le_rfl, by simp [bigOmega_one_eq]⟩
      | cons q qs ih =>
        intro hall
        have hq := hall q List.mem_cons_self
        obtain ⟨hqs_pos, hqs_bo⟩ := ih fun r hr => hall r (List.mem_cons_of_mem q hr)
        refine ⟨Nat.mul_pos hq.pos hqs_pos, ?_⟩
        rw [List.prod_cons, List.length_cons, bigOmega_mul_eq hq.pos hqs_pos, bigOmega_prime_eq hq, hqs_bo, add_comm]
    rw [← heq]
    exact (hbo_list fl fun p hp => Nat.prime_of_mem_primeFactorsList (hsub_fl.subset hp)).2
  have hZ_pos : 1 ≤ n / Q := by
    have hM1 : 0 ≤ M := Nat.zero_le M; linarith
  have hbo_sum : bigOmega Q + bigOmega (n / Q) = bigOmega n := by
    rw [← bigOmega_mul_eq hQ_pos hZ_pos, hQZ]
  have hZ_ne1 : n / Q ≠ 1 := by
    intro h1
    have hM0 : M = 0 := by linarith
    rw [h1, mul_one] at hQZ
    have hQ0 : Q = 0 := Nat.eq_zero_of_le_zero (by rw [hM0, zero_pow (by have := Nat.sub_add_cancel (by linarith : 1 ≤ k); linarith)] at hQ_le; exact hQ_le)
    linarith
  have hZ_bo_pos : 1 ≤ bigOmega (n / Q) := by
    by_contra h0
    exact hZ_ne1 (eq_one_of_bigOmega_eq_zero hZ_pos (Nat.eq_zero_of_not_pos h0))
  have hZ_bo1 : bigOmega (n / Q) = 1 := by
    have := Nat.sub_add_cancel (by linarith : 1 ≤ k); linarith
  exact ⟨hQ_dvd, hM_lt_Z, prime_of_bigOmega_eq_one hZ_pos hZ_bo1⟩

/-- **`#126.14` (Short-Cell Fiber `pMid`-Injectivity & Strict `pTop`-Antitonicity — `LEG-GUARD-06`):** -/
theorem shortCellFiber_pMid_injective_and_pTop_antitone {A B P pLast : ℕ}
    (hshort : B < A + 2 * P * pLast)
    (x y : RLikeFiberMember A B P pLast) :
    (x.n ≠ y.n → x.pMid ≠ y.pMid) ∧
    (x.pMid < y.pMid → y.pTop + 2 ≤ x.pTop) := by
  have hodd_step : ∀ {a b : ℕ}, a % 2 = 1 → b % 2 = 1 → a < b → a + 2 ≤ b := fun {a b} ha hb hab => by
    have ha_dm := Nat.div_add_mod a 2
    have hb_dm := Nat.div_add_mod b 2
    rw [ha] at ha_dm; rw [hb] at hb_dm
    have hdiv : a / 2 < b / 2 := by linarith
    linarith
  refine ⟨fun hne hmid => ?_, fun hlt => ?_⟩
  · have htop_ne : x.pTop ≠ y.pTop := fun htop => hne (by rw [← x.hProd, ← y.hProd, hmid, htop])
    rcases lt_or_gt_of_ne htop_ne with hxy | hyx
    · have h2 : x.pTop + 2 ≤ y.pTop := hodd_step x.hOddTop y.hOddTop hxy
      have hstep : x.n + 2 * P * pLast ≤ y.n := by
        rw [← x.hProd, ← y.hProd, hmid]
        have h1 : P * y.pMid * (x.pTop + 2) ≤ P * y.pMid * y.pTop := Nat.mul_le_mul_left _ h2
        have h2' : 2 * P * pLast ≤ 2 * P * y.pMid := Nat.mul_le_mul_left _ y.hOrder.1
        nlinarith
      linarith [x.hIn.1, y.hIn.2]
    · have h2 : y.pTop + 2 ≤ x.pTop := hodd_step y.hOddTop x.hOddTop hyx
      have hstep : y.n + 2 * P * pLast ≤ x.n := by
        rw [← x.hProd, ← y.hProd, hmid]
        have h1 : P * y.pMid * (y.pTop + 2) ≤ P * y.pMid * x.pTop := Nat.mul_le_mul_left _ h2
        have h2' : 2 * P * pLast ≤ 2 * P * y.pMid := Nat.mul_le_mul_left _ y.hOrder.1
        nlinarith
      linarith [y.hIn.1, x.hIn.2]
  · have hm2 : x.pMid + 2 ≤ y.pMid := hodd_step x.hOddMid y.hOddMid hlt
    have htop_lt : y.pTop < x.pTop := by
      by_contra hge
      have hle : x.pTop ≤ y.pTop := Nat.le_of_not_lt hge
      have hstep : x.n + 2 * P * pLast ≤ y.n := by
        rw [← x.hProd, ← y.hProd]
        have h1 : P * ((x.pMid + 2) * x.pTop) ≤ P * (y.pMid * y.pTop) :=
          Nat.mul_le_mul_left P (Nat.mul_le_mul hm2 hle)
        have h2' : 2 * P * pLast ≤ 2 * P * x.pTop :=
          Nat.mul_le_mul_left _ (le_trans x.hOrder.1 x.hOrder.2)
        nlinarith
      linarith [x.hIn.1, y.hIn.2]
    exact hodd_step y.hOddTop x.hOddTop htop_lt

/-- **`#126.15` (Universal Legendre `BP_r` Prefix Exceeds Half-Width for ALL `r ≥ 3`):** -/
theorem legendre_bp_r_prefix_exceeds_half_width {r S z A B p₁ pLast P : ℕ}
    (hr : 3 ≤ r) (hshell : SingleKPowerShell 2 S A B) (hB : B < (z + 1) ^ (r + 1))
    (hzp : z < p₁) (hp1_last : p₁ ≤ pLast) (hP : p₁ ^ (r - 2) ≤ P) :
    B < A + 2 * P * pLast := by
  have hp1_ge1 : 1 ≤ p₁ := by linarith
  have hexp_le : r + 1 ≤ 2 * (r - 1) := by have := Nat.sub_add_cancel (by linarith : 1 ≤ r); linarith
  have hS2_lt : S ^ 2 < (p₁ ^ (r - 1)) ^ 2 := by
    calc S ^ 2 < A := hshell.1
      _ ≤ B := hshell.2.1
      _ < (z + 1) ^ (r + 1) := hB
      _ ≤ p₁ ^ (r + 1) := Nat.pow_le_pow_left hzp (r + 1)
      _ ≤ p₁ ^ (2 * (r - 1)) := Nat.pow_le_pow_right hp1_ge1 hexp_le
      _ = (p₁ ^ (r - 1)) ^ 2 := by rw [mul_comm, pow_mul]
  have hS_lt : S < p₁ ^ (r - 1) := by
    by_contra hge
    have := Nat.pow_le_pow_left (Nat.le_of_not_lt hge) 2
    linarith
  have hpow_split : p₁ ^ (r - 1) = p₁ ^ (r - 2) * p₁ := by
    have : (r - 2) + 1 = r - 1 := by
      have h1 := Nat.sub_add_cancel (by linarith : 2 ≤ r)
      have h2 := Nat.sub_add_cancel (by linarith : 1 ≤ r)
      linarith
    rw [← this, pow_succ]
  have hS1_le : S + 1 ≤ P * pLast := by
    have h1 : S + 1 ≤ p₁ ^ (r - 1) := hS_lt
    have h2 : p₁ ^ (r - 1) ≤ P * pLast := by rw [hpow_split]; exact Nat.mul_le_mul hP hp1_last
    linarith
  have hBA : B < A + 2 * S + 1 := by
    have h1 : S ^ 2 + 1 ≤ A := hshell.1
    have h2 : B < S ^ 2 + 2 * S + 1 := by
      have : (S + 1) ^ 2 = S ^ 2 + 2 * S + 1 := by ring
      linarith [hshell.2.2]
    linarith
  nlinarith

/-- **`#126.16` (Universal Legendre `BP_r` Antitone Cascade for ALL `r ≥ 3`):** -/
theorem legendre_universal_bp_r_cascade_injective_and_antitone {r S z A B p₁ pLast P : ℕ}
    (hr : 3 ≤ r) (hshell : SingleKPowerShell 2 S A B) (hB : B < (z + 1) ^ (r + 1))
    (hzp : z < p₁) (hp1_last : p₁ ≤ pLast) (hP : p₁ ^ (r - 2) ≤ P)
    (x y : RLikeFiberMember A B P pLast) :
    (x.n ≠ y.n → x.pMid ≠ y.pMid) ∧
    (x.pMid < y.pMid → y.pTop + 2 ≤ x.pTop) :=
  shortCellFiber_pMid_injective_and_pTop_antitone
    (legendre_bp_r_prefix_exceeds_half_width hr hshell hB hzp hp1_last hP) x y

-- ============================================================================
-- SECTION 6: LIOUVILLE PEEL FLIP (`#119` BRIDGE) & QUOTIENT-SCALE SEPARATION
-- ============================================================================

/-- **`#126.17` (`#119` Liouville Parity Flip at Every Peel Depth `i < k`):** -/
theorem kRoot_peel_liouville_flip {k N i : ℕ} (hK : IsKLike k N) (hi : i < k) :
    liouvilleParityZ (peelCofactor N (i + 1)) = -liouvilleParityZ (peelCofactor N i) := by
  have h1 := peelCofactor_bigOmega_sub hK hi.le
  have h2 := peelCofactor_bigOmega_sub hK hi
  have hl1 := (liouvilleParityZ_eq_neg_one_pow_bigOmega_and_mul h1.1 h1.1).1
  have hl2 := (liouvilleParityZ_eq_neg_one_pow_bigOmega_and_mul h2.1 h2.1).1
  have hsub : k - i = (k - (i + 1)) + 1 := by
    have a1 := Nat.sub_add_cancel hi.le
    have a2 := Nat.sub_add_cancel hi
    linarith
  rw [hl1, hl2, h1.2.1, h2.2.1, hsub, pow_succ]
  ring

/-- **`#126.18` (Quotient-Scale Parity Separation Across `k = 1`, `k = 2`, and `k ≥ 3`):** -/
theorem kRoot_quotient_scale_parity_separation {k N : ℕ} (hK : IsKLike k N) :
    (k = 1 → peelCofactor N 1 = 1 ∧ Nat.Prime N) ∧
    (k = 2 → Nat.Prime (peelCofactor N 1) ∧ peelPrime N 0 * peelCofactor N 1 = N) ∧
    (3 ≤ k → 2 ≤ bigOmega (peelCofactor N 1) ∧ peelPrime N 0 ^ (k - 1) ≤ peelCofactor N 1) := by
  refine ⟨fun hk1 => ?_, fun hk2 => ?_, fun hk3 => ?_⟩
  · subst hk1
    exact ⟨(peelTower_terminal_top_prime_and_le_kRoot hK le_rfl).1,
      prime_of_bigOmega_eq_one hK.1 hK.2⟩
  · subst hk2
    have htop := (peelTower_terminal_top_prime_and_le_kRoot hK (by norm_num)).2.1
    have h0 := peelCofactor_bigOmega_sub hK (by norm_num : 0 ≤ 2)
    have hc2 : 2 ≤ peelCofactor N 0 := by
      by_contra hlt; have h1 : peelCofactor N 0 = 1 := le_antisymm (Nat.le_of_not_lt hlt) h0.1
      rw [h1, bigOmega_one_eq] at h0; norm_num at h0
    exact ⟨htop, (peelCofactor_step_exact hc2).2.1⟩
  · have h1 := peelCofactor_bigOmega_sub hK (by linarith : 1 ≤ k)
    have hstep := (kRoot_peel_step_bounds hK (by linarith : 0 < k)).2.1
    exact ⟨by rw [h1.2.1]; have := Nat.sub_add_cancel (by linarith : 1 ≤ k); linarith,
      by simpa using hstep⟩

end

#print axioms isExactKRoot_unique
#print axioms peelCofactor_step_exact
#print axioms peelCofactor_bigOmega_sub
#print axioms peelPrime_monotone
#print axioms kRoot_peel_step_bounds
#print axioms peelTower_terminal_top_prime_and_le_kRoot
#print axioms dualReciprocal_order_and_kMinusOneLike
#print axioms dualReciprocal_prod_eq_pow
#print axioms distinctSupport_dualReciprocal_gcd
#print axioms subsetReciprocal_involution_and_sphenic_triangle
#print axioms post_kRoot_omega_lt
#print axioms singleKPowerShell_no_kth_powers
#print axioms singleKPowerShell_band_hit_cap_and_top_prime
#print axioms shortCellFiber_pMid_injective_and_pTop_antitone
#print axioms legendre_bp_r_prefix_exceeds_half_width
#print axioms legendre_universal_bp_r_cascade_injective_and_antitone
#print axioms kRoot_peel_liouville_flip
#print axioms kRoot_quotient_scale_parity_separation

end ExactFlickerTheorem.LegendreClosure.KRootReciprocalTower

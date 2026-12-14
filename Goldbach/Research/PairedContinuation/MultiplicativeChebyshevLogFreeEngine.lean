module

public import Topologies.Domains.NaturalNumbers
public import Topologies.EuclideanFractionSignatures
public import FlickerWaveform.EuclideanAnchorBridge
public import ExactSpecies.ExactSpecies_canonicalDefinitions
public import RiemannHypothesis.SingleSourceFlickerAndGaussBurau
public import Mathlib.Data.Nat.Factorization.LCM
public import Mathlib.Data.Nat.Log

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.MultiplicativeChebyshevLogFreeEngine

@[expose] public section

open scoped BigOperators
open ExactFlickerTheorem.Topologies.EuclideanFractionSignatures
open ExactFlickerTheorem.FlickerWaveform.EuclideanAnchorBridge
open ExactFlickerTheorem.ExactSpecies.ExactSpecies_canonicalDefinitions
open ExactFlickerTheorem.RiemannHypothesis.SingleSourceFlickerAndGaussBurau

/-!
# `G2.66` — Pure-`ℕ` Multiplicative Chebyshev Anchors, 5-Species Excess, `W`-Rough LCM & Euler Pincer

Pure discrete (`ℕ / ℤ`, `LAW-4` and `LAW-5` clean) multiplicative Chebyshev engine:
1. Section A: `primorialUpTo`, `lcmAnchorUpTo`, `primePowerExcessQuotient`, `multVonMangoldtStep`,
   exact `Nat.factorization` formulas, and direct weld to `#151` & `#119`.
2. Section B: Disjoint 5-channel single-source composite Exact Species factorization of `Q_m = L_m / P_m#`
   (`SQ_A`, `C_A`, `SQ_B`, `SQ_A_C_A`, `SQ_B_C_A`) and exact step classification on `#027`.
3. Section C: Arbitrary-wheel `W`-rough / `W`-smooth coprime factorization (`L_m = L_m^(W-rough) * L_m^(W-smooth)`)
   and prime-support invariance (`5# = 30`, `5! = 120`, `6! = 720`).
4. Section D: Pure-`ℕ` cleared-denominator Euler factorial pincer algebra (`LogFreeLowerBound`,
   `LogFreeUpperBound`, `LogFreeBracket`), strict monotonic nesting, multiplicative-to-additive
   transport, and weld to `#150`'s `eulerTailPincer`.
5. Section E: Pure-`ℕ` Multiplicative Chebyshev, PNT, and non-vacuous (`R ≥ 3`) RH contracts.
-/

-- ============================================================================
-- SHARED FACTORIZATION & LCM HELPERS (ZERO DUPLICATION)
-- ============================================================================

private theorem finset_lcm_ne_zero (S : Finset ℕ) (hS : ∀ x ∈ S, x ≠ 0) : S.lcm id ≠ 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a t _ ih =>
    rw [Finset.lcm_insert]
    exact Nat.lcm_ne_zero (hS a (Finset.mem_insert_self a t))
      (ih fun x hx => hS x (Finset.mem_insert_of_mem hx))

private theorem eq_of_prime_factorization_eq {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ p : ℕ, Nat.Prime p → a.factorization p = b.factorization p) : a = b := by
  refine Nat.eq_of_factorization_eq ha hb fun p => ?_
  by_cases hp : Nat.Prime p
  · exact h p hp
  · rw [Nat.factorization_eq_zero_of_not_prime a hp, Nat.factorization_eq_zero_of_not_prime b hp]

private theorem factorization_finset_lcm (S : Finset ℕ) (hS : ∀ x ∈ S, x ≠ 0)
    (p : ℕ) : (S.lcm id).factorization p = S.sup (fun x => x.factorization p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a t _ ih =>
    have ha0 : a ≠ 0 := hS a (Finset.mem_insert_self a t)
    have ht0 : t.lcm id ≠ 0 := finset_lcm_ne_zero t fun x hx => hS x (Finset.mem_insert_of_mem hx)
    have hinv := ih fun x hx => hS x (Finset.mem_insert_of_mem hx)
    rw [Finset.lcm_insert, Finset.sup_insert]
    change (Nat.lcm a (t.lcm id)).factorization p = a.factorization p ⊔ t.sup (fun x => x.factorization p)
    rw [Nat.factorization_lcm ha0 ht0, Finsupp.sup_apply, hinv]

private theorem factorization_finset_prod_prime_pow (S : Finset ℕ) (f : ℕ → ℕ)
    (hS : ∀ q ∈ S, Nat.Prime q) (p : ℕ) :
    (∏ q ∈ S, q ^ (f q)).factorization p = if p ∈ S then f p else 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have ha_pr : Nat.Prime a := hS a (Finset.mem_insert_self a t)
    have ht_pr : ∀ q ∈ t, Nat.Prime q := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have ha_ne : a ^ (f a) ≠ 0 := pow_ne_zero _ ha_pr.ne_zero
    have ht_ne : (∏ q ∈ t, q ^ (f q)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun q hq => pow_ne_zero _ (ht_pr q hq).ne_zero
    rw [Finset.prod_insert ha, Nat.factorization_mul ha_ne ht_ne, Finsupp.add_apply,
        ih ht_pr, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, ha_pr.factorization]
    by_cases hpa : p = a
    · subst hpa
      simp only [Finset.mem_insert, true_or, ↓reduceIte, Finsupp.single_eq_same, mul_one, ha, add_zero]
    · simp only [Finset.mem_insert, hpa, false_or, Finsupp.single_apply, Ne.symm hpa,
        ↓reduceIte, mul_zero, zero_add]

private theorem prod_primes_pow_filter_factorization (m : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (k : ℕ → ℕ) (p : ℕ) (hp : Nat.Prime p) :
    (∏ q ∈ (Finset.Icc 2 m).filter (fun q => Nat.Prime q ∧ P q), q ^ k q).factorization p =
      if p ≤ m ∧ P p then k p else 0 := by
  rw [factorization_finset_prod_prime_pow _ k fun q hq => (Finset.mem_filter.mp hq).2.1]
  simp only [Finset.mem_filter, Finset.mem_Icc]
  split_ifs with hmem hcond hcond
  · rfl
  · exfalso; exact hcond ⟨hmem.1.2, hmem.2.2⟩
  · exfalso; exact hmem ⟨⟨hp.two_le, hcond.1⟩, hp, hcond.2⟩
  · rfl

private theorem prod_primes_filter_factorization (m : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (p : ℕ) (hp : Nat.Prime p) :
    (∏ q ∈ (Finset.Icc 2 m).filter (fun q => Nat.Prime q ∧ P q), q).factorization p =
      if p ≤ m ∧ P p then 1 else 0 := by
  have hpow : (∏ q ∈ (Finset.Icc 2 m).filter (fun q => Nat.Prime q ∧ P q), q) =
      ∏ q ∈ (Finset.Icc 2 m).filter (fun q => Nat.Prime q ∧ P q), q ^ 1 :=
    Finset.prod_congr rfl fun q _ => (pow_one q).symm
  rw [hpow]
  exact prod_primes_pow_filter_factorization m P (fun _ => 1) p hp

-- ============================================================================
-- SECTION A: MULTIPLICATIVE CHEBYSHEV ANCHORS (`P_m#`, `L_m`, `Q_m`, `Λ_mult`)
-- ============================================================================

/-- Primorial up to cutoff `m`: `P_≤m# = ∏_{p ≤ m, p prime} p` (multiplicative `ϑ(m)`). -/
def primorialUpTo (m : ℕ) : ℕ :=
  ((Finset.Icc 2 m).filter Nat.Prime).prod id

/-- LCM anchor up to `m`: `L_m = lcm(1, 2, ..., m)` (multiplicative `ψ(m)`). -/
def lcmAnchorUpTo (m : ℕ) : ℕ :=
  (Finset.Icc 1 m).lcm id

/-- `W`-rough LCM anchor: `L_m^(W-rough) = lcm { n ∈ [1, m] : Nat.Coprime n W }`. -/
def lcmAnchorRough (W m : ℕ) : ℕ :=
  ((Finset.Icc 1 m).filter (fun n => Nat.Coprime n W)).lcm id

/-- `W`-smooth LCM anchor: `L_m^(W-smooth) = ∏_{p ≤ m, p prime, p ∣ W} p^(Nat.log p m)`. -/
def lcmAnchorSmooth (W m : ℕ) : ℕ :=
  ∏ p ∈ (Finset.Icc 2 m).filter (fun p => Nat.Prime p ∧ p ∣ W), p ^ (Nat.log p m)

/-- `W`-rough primorial: `P_≤m#^(W-rough) = ∏_{p ≤ m, p prime, ¬(p ∣ W)} p`. -/
def primorialRough (W m : ℕ) : ℕ :=
  ((Finset.Icc 2 m).filter (fun p => Nat.Prime p ∧ ¬ (p ∣ W))).prod id

/-- Exact single-prime-power excess quotient `Q_m = L_m / P_≤m#` (multiplicative `ψ(m) - ϑ(m)`). -/
def primePowerExcessQuotient (m : ℕ) : ℕ :=
  lcmAnchorUpTo m / primorialUpTo m

/-- Discrete von Mangoldt multiplicative step `Λ_mult(n)`: `p` if `n = p^k` (`k ≥ 1`), else `1`. -/
def multVonMangoldtStep (n : ℕ) : ℕ :=
  if IsPrimePow n then Nat.minFac n else 1

theorem primorialUpTo_pos (m : ℕ) : 0 < primorialUpTo m := by
  unfold primorialUpTo
  exact Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos

theorem lcmAnchorUpTo_pos (m : ℕ) : 0 < lcmAnchorUpTo m := by
  unfold lcmAnchorUpTo
  exact Nat.pos_of_ne_zero (finset_lcm_ne_zero _ fun x hx =>
    Nat.ne_of_gt (Finset.mem_Icc.mp hx).1)

theorem lcmAnchorRough_pos (W m : ℕ) : 0 < lcmAnchorRough W m := by
  unfold lcmAnchorRough
  exact Nat.pos_of_ne_zero (finset_lcm_ne_zero _ fun x hx =>
    Nat.ne_of_gt (Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).1)

theorem lcmAnchorSmooth_pos (W m : ℕ) : 0 < lcmAnchorSmooth W m := by
  unfold lcmAnchorSmooth
  exact Finset.prod_pos fun p hp => pow_pos (Finset.mem_filter.mp hp).2.1.pos _

/-- Exact weld tying `lcmAnchorUpTo m` directly to `#151` `lcmAnchorNat` & `lcmAnchorSeq`. -/
theorem lcmAnchorUpTo_eq_lcmAnchorNat_and_seq (m : ℕ) :
    lcmAnchorUpTo m = lcmAnchorNat m ∧ lcmAnchorUpTo m = lcmAnchorSeq.prod m := by
  have h := lcm_ef01_prod_eq_lcmAnchorNat_and_finset_lcm m
  unfold lcmAnchorUpTo
  exact ⟨h.2.symm, h.2.symm.trans h.1.symm⟩

private theorem lcmAnchorUpTo_eq_lcmAnchorRough_one (m : ℕ) :
    lcmAnchorUpTo m = lcmAnchorRough 1 m := by
  unfold lcmAnchorUpTo lcmAnchorRough
  congr 1; ext n; simp

theorem lcmAnchorRough_factorization (W m p : ℕ) (hp : Nat.Prime p) :
    (lcmAnchorRough W m).factorization p = if p ∣ W then 0 else Nat.log p m := by
  unfold lcmAnchorRough
  rw [factorization_finset_lcm _ fun x hx =>
    Nat.ne_of_gt (Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).1]
  by_cases hdvd : p ∣ W
  · simp only [hdvd, ↓reduceIte]
    apply le_antisymm _ (Nat.zero_le _)
    refine Finset.sup_le fun n hn => ?_
    have hndvd : ¬ p ∣ n := fun hpn => hp.not_dvd_one ((Finset.mem_filter.mp hn).2 ▸ Nat.dvd_gcd hpn hdvd)
    rw [Nat.factorization_eq_zero_of_not_dvd hndvd]
  · simp only [hdvd, ↓reduceIte]
    apply le_antisymm
    · refine Finset.sup_le fun n hn => ?_
      have hm := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
      exact Nat.le_log_of_pow_le hp.one_lt (le_trans (Nat.le_of_dvd hm.1 (Nat.ordProj_dvd n p)) hm.2)
    · by_cases hpm : p ≤ m
      · have hpow_le : p ^ (Nat.log p m) ≤ m :=
          Nat.pow_log_le_self p (Nat.ne_of_gt (le_trans hp.one_le hpm))
        have hmem : p ^ (Nat.log p m) ∈ (Finset.Icc 1 m).filter (fun n => Nat.Coprime n W) :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.one_le_pow _ _ hp.pos, hpow_le⟩,
            (hp.coprime_iff_not_dvd.mpr hdvd).pow_left _⟩
        have hval : (p ^ (Nat.log p m)).factorization p = Nat.log p m := by
          rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hp.factorization_self, mul_one]
        calc Nat.log p m = (p ^ (Nat.log p m)).factorization p := hval.symm
          _ ≤ ((Finset.Icc 1 m).filter (fun n => Nat.Coprime n W)).sup
                (fun x => x.factorization p) := Finset.le_sup (f := fun x => x.factorization p) hmem
      · rw [Nat.log_of_lt (lt_of_not_ge hpm)]; exact Nat.zero_le _

/-- Exact `p`-adic valuation of `lcmAnchorUpTo m` (zero `Real.log`): `v_p(L_m) = Nat.log p m`. -/
theorem lcmAnchorUpTo_factorization (m p : ℕ) (hp : Nat.Prime p) :
    (lcmAnchorUpTo m).factorization p = Nat.log p m := by
  rw [lcmAnchorUpTo_eq_lcmAnchorRough_one, lcmAnchorRough_factorization 1 m p hp]
  simp only [hp.not_dvd_one, ↓reduceIte]

/-- Exact prime-power product formula for `lcmAnchorUpTo m`. -/
theorem lcmAnchorUpTo_eq_prod_prime_pow_natLog (m : ℕ) :
    lcmAnchorUpTo m = ∏ p ∈ (Finset.Icc 2 m).filter Nat.Prime, p ^ (Nat.log p m) := by
  have hposR : 0 < ∏ p ∈ (Finset.Icc 2 m).filter Nat.Prime, p ^ (Nat.log p m) :=
    Finset.prod_pos fun p hp => pow_pos (Finset.mem_filter.mp hp).2.pos _
  refine eq_of_prime_factorization_eq (lcmAnchorUpTo_pos m).ne' hposR.ne' fun p hp => ?_
  rw [lcmAnchorUpTo_factorization m p hp,
      factorization_finset_prod_prime_pow _ (fun q => Nat.log q m) fun q hq => (Finset.mem_filter.mp hq).2]
  simp only [Finset.mem_filter, Finset.mem_Icc]
  split_ifs with hmem
  · rfl
  · exact Nat.log_of_lt (lt_of_not_ge fun hpm => hmem ⟨⟨hp.two_le, hpm⟩, hp⟩)

private theorem primorialUpTo_factorization (m p : ℕ) (hp : Nat.Prime p) :
    (primorialUpTo m).factorization p = if p ≤ m then 1 else 0 := by
  have heq : primorialUpTo m = ∏ q ∈ (Finset.Icc 2 m).filter (fun q => Nat.Prime q ∧ True), q := by
    unfold primorialUpTo; simp [id_eq]
  rw [heq, prod_primes_filter_factorization m (fun _ => True) p hp]
  simp

theorem primorialUpTo_dvd_lcmAnchorUpTo (m : ℕ) : primorialUpTo m ∣ lcmAnchorUpTo m := by
  rw [(Nat.factorization_le_iff_dvd (primorialUpTo_pos m).ne' (lcmAnchorUpTo_pos m).ne').symm]
  intro p
  by_cases hp : Nat.Prime p
  · rw [primorialUpTo_factorization m p hp, lcmAnchorUpTo_factorization m p hp]
    split_ifs with hpm
    · exact Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt (Nat.log_pos hp.one_lt hpm))
    · exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]; exact Nat.zero_le _

/-- Exact multiplicative form of `ψ(m) = ϑ(m) + (ψ(m) - ϑ(m))`: `L_m = P_m# * Q_m`. -/
theorem lcmAnchorUpTo_eq_primorial_mul_excess (m : ℕ) :
    lcmAnchorUpTo m = primorialUpTo m * primePowerExcessQuotient m := by
  unfold primePowerExcessQuotient
  exact (Nat.mul_div_cancel' (primorialUpTo_dvd_lcmAnchorUpTo m)).symm

private theorem primePowerExcessQuotient_pos (m : ℕ) : 0 < primePowerExcessQuotient m := by
  have hmul := lcmAnchorUpTo_eq_primorial_mul_excess m
  by_contra h0
  have hq0 : primePowerExcessQuotient m = 0 := Nat.eq_zero_of_not_pos h0
  rw [hq0, mul_zero] at hmul
  exact (lcmAnchorUpTo_pos m).ne' hmul

private theorem factorization_primePowerExcessQuotient (m p : ℕ) (hp : Nat.Prime p) :
    (primePowerExcessQuotient m).factorization p = Nat.log p m - 1 := by
  have hfac := congrArg (fun n => n.factorization p) (lcmAnchorUpTo_eq_primorial_mul_excess m)
  rw [Nat.factorization_mul (primorialUpTo_pos m).ne' (primePowerExcessQuotient_pos m).ne',
      Finsupp.add_apply, lcmAnchorUpTo_factorization m p hp, primorialUpTo_factorization m p hp] at hfac
  by_cases hpm : p ≤ m
  · simp only [hpm, ↓reduceIte] at hfac
    have hge1 : 1 ≤ Nat.log p m := Nat.log_pos hp.one_lt hpm
    exact (Nat.sub_eq_of_eq_add (by linarith)).symm
  · simp only [hpm, ↓reduceIte, zero_add] at hfac
    rw [Nat.log_of_lt (lt_of_not_ge hpm)] at hfac ⊢
    exact hfac.symm

/-- Exact prime-power product formula for `Q_m = L_m / P_≤m#`. -/
theorem primePowerExcessQuotient_eq_prod (m : ℕ) :
    primePowerExcessQuotient m =
      ∏ p ∈ (Finset.Icc 2 m).filter Nat.Prime, p ^ (Nat.log p m - 1) := by
  have hRpos : 0 < ∏ p ∈ (Finset.Icc 2 m).filter Nat.Prime, p ^ (Nat.log p m - 1) :=
    Finset.prod_pos fun p hp => pow_pos (Finset.mem_filter.mp hp).2.pos _
  refine eq_of_prime_factorization_eq (primePowerExcessQuotient_pos m).ne' hRpos.ne' fun p hp => ?_
  rw [factorization_primePowerExcessQuotient m p hp,
      factorization_finset_prod_prime_pow _ (fun q => Nat.log q m - 1) fun q hq => (Finset.mem_filter.mp hq).2]
  simp only [Finset.mem_filter, Finset.mem_Icc]
  split_ifs with hmem
  · rfl
  · rw [Nat.log_of_lt (lt_of_not_ge fun hpm => hmem ⟨⟨hp.two_le, hpm⟩, hp⟩)]

private theorem nat_log_succ_eq_self_of_not_primePow {m p : ℕ} (hp : Nat.Prime p)
    (hnp : ¬ IsPrimePow (m + 1)) : Nat.log p (m + 1) = Nat.log p m := by
  apply le_antisymm
  · by_contra hgt
    have hle : Nat.log p m + 1 ≤ Nat.log p (m + 1) := Nat.lt_of_not_ge hgt
    have hm1 : p ^ (Nat.log p (m + 1)) ≤ m + 1 := Nat.pow_log_le_self p (Nat.succ_ne_zero m)
    have hm_lt : m < p ^ (Nat.log p (m + 1)) := by
      by_contra hlem
      have := Nat.le_log_of_pow_le hp.one_lt (Nat.le_of_not_lt hlem)
      linarith
    have heq : p ^ (Nat.log p (m + 1)) = m + 1 := by linarith
    exact hnp (heq ▸ hp.isPrimePow.pow (by linarith))
  · exact Nat.log_mono_right (Nat.le_succ m)

/-- Single-step Chebyshev multiplicative recurrence: `L_{m+1} = L_m * Λ_mult(m + 1)`. -/
theorem lcmAnchorUpTo_succ_eq_mul_multVonMangoldtStep (m : ℕ) :
    lcmAnchorUpTo (m + 1) = lcmAnchorUpTo m * multVonMangoldtStep (m + 1) := by
  have hstep_pos : 0 < multVonMangoldtStep (m + 1) := by
    unfold multVonMangoldtStep
    by_cases h : IsPrimePow (m + 1)
    · simp only [h, ↓reduceIte]; exact (Nat.minFac_prime (by linarith [h.one_lt])).pos
    · simp only [h, ↓reduceIte]; exact Nat.zero_lt_one
  refine eq_of_prime_factorization_eq (lcmAnchorUpTo_pos (m + 1)).ne'
      (Nat.mul_pos (lcmAnchorUpTo_pos m) hstep_pos).ne' fun p hp => ?_
  rw [Nat.factorization_mul (lcmAnchorUpTo_pos m).ne' hstep_pos.ne', Finsupp.add_apply,
      lcmAnchorUpTo_factorization (m + 1) p hp, lcmAnchorUpTo_factorization m p hp]
  by_cases hpp : IsPrimePow (m + 1)
  · obtain ⟨p₀, k, hp₀, hk_pos, hpow⟩ := (isPrimePow_nat_iff _).mp hpp
    have hmin : (m + 1).minFac = p₀ := by
      have hne1 : p₀ ^ k ≠ 1 := by
        have : 2 ≤ p₀ ^ k := le_trans hp₀.two_le (Nat.le_self_pow (Nat.ne_of_gt hk_pos) p₀)
        linarith
      have hmp : (p₀ ^ k).minFac.Prime := Nat.minFac_prime hne1
      rw [← hpow]
      exact (Nat.prime_dvd_prime_iff_eq hmp hp₀).mp (hmp.dvd_of_dvd_pow (Nat.minFac_dvd _))
    have hstep : multVonMangoldtStep (m + 1) = p₀ := by
      unfold multVonMangoldtStep; simp only [hpp, ↓reduceIte, hmin]
    rw [hstep]
    by_cases hpp₀ : p = p₀
    · subst hpp₀
      rw [hp.factorization_self]
      have hlog1 : Nat.log p (m + 1) = k := by rw [← hpow, Nat.log_pow hp.one_lt]
      have hlog0 : Nat.log p m = k - 1 := by
        apply le_antisymm
        · by_contra hgt
          have hlt_log : k - 1 < Nat.log p m := Nat.lt_of_not_ge hgt
          have hge : k ≤ Nat.log p m := by have := Nat.sub_add_cancel hk_pos; linarith
          have hpk_le : p ^ k ≤ m := le_trans (Nat.pow_le_pow_right hp.pos hge)
            (Nat.pow_log_le_self p (by
              have : 1 < p ^ k := lt_of_lt_of_le hp.one_lt (Nat.le_self_pow (Nat.ne_of_gt hk_pos) p)
              rw [hpow] at this; linarith))
          linarith
        · refine Nat.le_log_of_pow_le hp.one_lt ?_
          have hpow_lt : p ^ (k - 1) < p ^ k :=
            Nat.pow_lt_pow_right hp.one_lt (Nat.sub_lt hk_pos Nat.zero_lt_one)
          linarith
      rw [hlog1, hlog0, Nat.sub_add_cancel hk_pos]
    · simp only [hp₀.factorization, Finsupp.single_apply, Ne.symm hpp₀, ↓reduceIte, add_zero]
      apply le_antisymm
      · by_contra hgt
        have hle : Nat.log p m + 1 ≤ Nat.log p (m + 1) := Nat.lt_of_not_ge hgt
        have hm1 : p ^ (Nat.log p (m + 1)) ≤ m + 1 := Nat.pow_log_le_self p (Nat.succ_ne_zero m)
        have hm_lt : m < p ^ (Nat.log p (m + 1)) := by
          by_contra hlem
          have := Nat.le_log_of_pow_le hp.one_lt (Nat.le_of_not_lt hlem)
          linarith
        have heq : p ^ (Nat.log p (m + 1)) = p₀ ^ k := by linarith
        exact hpp₀ ((Nat.prime_dvd_prime_iff_eq hp hp₀).mp
          (hp.dvd_of_dvd_pow (heq ▸ dvd_pow_self p (by linarith))))
      · exact Nat.log_mono_right (Nat.le_succ m)
  · have hstep : multVonMangoldtStep (m + 1) = 1 := by
      unfold multVonMangoldtStep; simp only [hpp, ↓reduceIte]
    rw [hstep, Nat.factorization_one, Finsupp.zero_apply, add_zero]
    exact nat_log_succ_eq_self_of_not_primePow hp hpp

/-- Exact weld between `multVonMangoldtStep` and `#119` `isSingleSourceFlicker`. -/
theorem multVonMangoldtStep_ne_one_iff_singleSourceFlicker (n : ℕ) :
    multVonMangoldtStep n ≠ 1 ↔ isSingleSourceFlicker n = true := by
  by_cases hn0 : n = 0
  · subst hn0
    have hlhs : ¬ (multVonMangoldtStep 0 ≠ 1) := by
      unfold multVonMangoldtStep; simp only [not_isPrimePow_zero, ↓reduceIte]; simp
    have h0_supp : ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset 0 = ∅ := by
      unfold ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset
        Topologies.Domains.ExactExponentDomains_PrimeEx.primeDivisorSupport
      simp
    have hrhs : ¬ (isSingleSourceFlicker 0 = true) := by
      unfold isSingleSourceFlicker exactSpeciesOf ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of
      rw [h0_supp]
      simp [ExactSpecies.ExactSpecies_canonicalDefinitions.classify5Tuple, isSingleSourceSpecies14]
    exact iff_of_false hlhs hrhs
  · rw [isSingleSourceFlicker_iff_primePow (Nat.pos_of_ne_zero hn0)]
    constructor
    · intro hne
      unfold multVonMangoldtStep at hne
      by_cases hpp : IsPrimePow n
      · obtain ⟨p, e, hp, he0, hpe⟩ := (isPrimePow_nat_iff n).mp hpp
        exact ⟨p, e, hp, he0, hpe.symm⟩
      · simp only [hpp, ↓reduceIte] at hne; exact False.elim (hne rfl)
    · rintro ⟨p, e, hp, he1, rfl⟩
      unfold multVonMangoldtStep
      simp only [hp.isPrimePow.pow (Nat.ne_of_gt he1), ↓reduceIte]
      have hgt1 : 1 < p ^ e := lt_of_lt_of_le hp.one_lt (Nat.le_self_pow (Nat.ne_of_gt he1) p)
      exact (Nat.minFac_prime (Nat.ne_of_gt hgt1)).ne_one

-- ============================================================================
-- SECTION B: EXACT 5-CHANNEL SINGLE-SOURCE COMPOSITE SPECIES SPLIT OF `Q_m`
-- ============================================================================

def speciesProdSQA (m : ℕ) : ℕ :=
  ∏ p ∈ (Finset.Icc 2 m).filter (fun p => Nat.Prime p ∧ p ^ 2 ≤ m), p

def speciesProdCA (m : ℕ) : ℕ :=
  ∏ p ∈ (Finset.Icc 2 m).filter (fun p => Nat.Prime p ∧ p ^ 3 ≤ m), p

def speciesProdSQACA (m : ℕ) : ℕ :=
  ∏ p ∈ (Finset.Icc 2 m).filter (fun p => Nat.Prime p ∧ p ^ 5 ≤ m), p

def sqBExpCount (e : ℕ) : ℕ := (e / 2) - 1

def sqBCAExpCount (e : ℕ) : ℕ := ((e - 1) / 2) - 2

def speciesProdSQB (m : ℕ) : ℕ :=
  ∏ p ∈ (Finset.Icc 2 m).filter Nat.Prime, p ^ (sqBExpCount (Nat.log p m))

def speciesProdSQBCA (m : ℕ) : ℕ :=
  ∏ p ∈ (Finset.Icc 2 m).filter Nat.Prime, p ^ (sqBCAExpCount (Nat.log p m))

/-- Exact integer exponent partition across the 5 composite single-source Exact Species channels. -/
theorem exponent_partition_ge_two (e : ℕ) (he : 1 ≤ e) :
    e - 1 = (if 2 ≤ e then 1 else 0) + (if 3 ≤ e then 1 else 0) +
      sqBExpCount e + (if 5 ≤ e then 1 else 0) + sqBCAExpCount e := by
  unfold sqBExpCount sqBCAExpCount
  set q := e / 2
  rcases Nat.mod_two_eq_zero_or_one e with h0 | h1
  · have he_eq : e = 2 * q := by
      change e = 2 * (e / 2); have := Nat.div_add_mod e 2; linarith
    rw [he_eq]
    rcases Nat.lt_or_ge q 3 with hlt | hge
    · rcases q with _ | _ | _ | k <;> try (exfalso; linarith)
      · norm_num
      · norm_num
    · obtain ⟨k, hk⟩ : ∃ k, q = k + 3 := ⟨q - 3, (Nat.sub_add_cancel hge).symm⟩
      rw [hk]
      have hd1 : (2 * (k + 3) - 1) / 2 = k + 2 := by
        have hrew : 2 * (k + 3) - 1 = 2 * (k + 2) + 1 := by
          have : 2 * (k + 3) = (2 * (k + 2) + 1) + 1 := by ring
          rw [this, Nat.add_sub_cancel]
        rw [hrew, add_comm _ 1, Nat.add_mul_div_left 1 (k + 2) (by norm_num)]; norm_num
      rw [hd1]; split_ifs <;> try linarith
      have hm : 2 * (k + 3) - 1 = 2 * k + 5 := by
        have : 2 * (k + 3) = (2 * k + 5) + 1 := by ring
        rw [this, Nat.add_sub_cancel]
      have hc1 : k + 3 - 1 = k + 2 := rfl
      have hc2 : k + 2 - 2 = k := rfl
      change 2 * (k + 3) - 1 = 1 + 1 + (k + 3 - 1) + 1 + (k + 2 - 2)
      rw [hm, hc1, hc2]; ring
  · have he_eq : e = 2 * q + 1 := by
      change e = 2 * (e / 2) + 1; have := Nat.div_add_mod e 2; linarith
    rw [he_eq]
    rcases Nat.lt_or_ge q 3 with hlt | hge
    · rcases q with _ | _ | _ | k <;> [norm_num; norm_num; norm_num; (exfalso; linarith)]
    · obtain ⟨k, hk⟩ : ∃ k, q = k + 3 := ⟨q - 3, (Nat.sub_add_cancel hge).symm⟩
      rw [hk]
      have hd1 : (2 * (k + 3) + 1 - 1) / 2 = k + 3 := by
        rw [Nat.add_sub_cancel, Nat.mul_div_right (k + 3) (by norm_num)]
      rw [hd1]; split_ifs <;> try linarith
      have hc0 : 2 * (k + 3) + 1 - 1 = 2 * k + 6 := rfl
      have hc1 : k + 3 - 1 = k + 2 := rfl
      have hc2 : k + 3 - 2 = k + 1 := rfl
      change 2 * (k + 3) + 1 - 1 = 1 + 1 + (k + 3 - 1) + 1 + (k + 3 - 2)
      rw [hc0, hc1, hc2]; ring

private theorem five_species_filter_factorization (m k : ℕ) (hk : 1 ≤ k) (p : ℕ) (hp : Nat.Prime p) :
    (∏ q ∈ (Finset.Icc 2 m).filter (fun q => Nat.Prime q ∧ q ^ k ≤ m), q).factorization p =
      if k ≤ Nat.log p m then 1 else 0 := by
  rw [prod_primes_filter_factorization m (fun q => q ^ k ≤ m) p hp]
  split_ifs with h1 h2 h2
  · rfl
  · exfalso; exact h2 (Nat.le_log_of_pow_le hp.one_lt h1.2)
  · exfalso
    have hpm : p ≤ m := by
      by_contra hlt; rw [Nat.log_of_lt (lt_of_not_ge hlt)] at h2; linarith
    have hpk : p ^ k ≤ m := by
      by_cases hm0 : m = 0
      · subst hm0; linarith [hp.two_le]
      · exact le_trans (Nat.pow_le_pow_right hp.pos h2) (Nat.pow_log_le_self p hm0)
    exact h1 ⟨hpm, hpk⟩
  · rfl

/-- **Exact 5-Channel Composite Species Factorization of `Q_m = L_m / P_≤m#`. -/
theorem primePowerExcessQuotient_eq_five_species_prod (m : ℕ) :
    primePowerExcessQuotient m =
      speciesProdSQA m * speciesProdCA m * speciesProdSQB m *
        speciesProdSQACA m * speciesProdSQBCA m := by
  have hpos1 : 0 < speciesProdSQA m := Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.1.pos
  have hpos2 : 0 < speciesProdCA m := Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.1.pos
  have hpos3 : 0 < speciesProdSQB m :=
    Finset.prod_pos fun p hp => pow_pos (Finset.mem_filter.mp hp).2.pos _
  have hpos4 : 0 < speciesProdSQACA m := Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.1.pos
  have hpos5 : 0 < speciesProdSQBCA m :=
    Finset.prod_pos fun p hp => pow_pos (Finset.mem_filter.mp hp).2.pos _
  refine eq_of_prime_factorization_eq (primePowerExcessQuotient_pos m).ne' (by positivity) fun p hp => ?_
  rw [factorization_primePowerExcessQuotient m p hp]
  repeat rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply]
  unfold speciesProdSQA speciesProdCA speciesProdSQACA speciesProdSQB speciesProdSQBCA
  rw [five_species_filter_factorization m 2 (by norm_num) p hp,
      five_species_filter_factorization m 3 (by norm_num) p hp,
      five_species_filter_factorization m 5 (by norm_num) p hp,
      factorization_finset_prod_prime_pow _ (fun q => sqBExpCount (Nat.log q m))
        fun q hq => (Finset.mem_filter.mp hq).2,
      factorization_finset_prod_prime_pow _ (fun q => sqBCAExpCount (Nat.log q m))
        fun q hq => (Finset.mem_filter.mp hq).2]
  simp only [Finset.mem_filter, Finset.mem_Icc]
  by_cases hpm : p ≤ m
  · have hm : (2 ≤ p ∧ p ≤ m) ∧ Nat.Prime p := ⟨⟨hp.two_le, hpm⟩, hp⟩
    simp [hm, exponent_partition_ge_two (Nat.log p m) (Nat.log_pos hp.one_lt hpm)]
  · have hnot : ¬ ((2 ≤ p ∧ p ≤ m) ∧ Nat.Prime p) := fun h => hpm h.1.2
    simp [hnot, Nat.log_of_lt (lt_of_not_ge hpm)]

/-- **Exact 6-Channel Single-Source Exact Species Factorization of `L_m`. -/
theorem lcmAnchorUpTo_eq_six_singleSource_species_prod (m : ℕ) :
    lcmAnchorUpTo m =
      primorialUpTo m * speciesProdSQA m * speciesProdCA m *
        speciesProdSQB m * speciesProdSQACA m * speciesProdSQBCA m := by
  rw [lcmAnchorUpTo_eq_primorial_mul_excess m, primePowerExcessQuotient_eq_five_species_prod m]
  ring

private theorem primeSupportFinset_primePow {p e : ℕ} (hp : Nat.Prime p) (he : 1 ≤ e) :
    ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset (p ^ e) = {p} := by
  have hn : 1 ≤ p ^ e := Nat.one_le_pow e p hp.pos
  ext q
  simp only [Finset.mem_singleton]
  change q ∈ Topologies.Domains.ExactExponentDomains_PrimeEx.primeDivisorSupport (p ^ e) ↔ q = p
  rw [Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hn]
  constructor
  · rintro ⟨hq, hd⟩; exact (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hd)
  · intro hqp; rw [hqp]; exact ⟨hp, by simpa [pow_one] using Nat.pow_dvd_pow p he⟩

private theorem eDepthExec_primePow_local {p e : ℕ} (hp : Nat.Prime p) :
    Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec (p ^ e) p = e := by
  have hn : 1 ≤ p ^ e := Nat.one_le_pow e p hp.pos
  obtain ⟨hd, hnot⟩ := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec hn hp.two_le
  apply le_antisymm
  · by_contra hgt
    have hdiv : p ^ (e + 1) ∣ p ^ e := (Nat.pow_dvd_pow p (Nat.lt_of_not_ge hgt)).trans hd
    have hlt2 : p ^ e < p ^ (e + 1) := by
      rw [pow_succ]; nlinarith [Nat.one_le_pow e p hp.pos, hp.two_le]
    linarith [Nat.le_of_dvd hn hdiv]
  · by_contra hlt; exact hnot (Nat.pow_dvd_pow p (Nat.lt_of_not_ge hlt))

private theorem local_linExp_eq_one_iff (e : ℕ) (he : 1 ≤ e) :
    ExactSpecies.PrimeEX.PrimeExDefinitions.linExp e = 1 ↔ e = 1 := by
  have _ := he
  unfold ExactSpecies.PrimeEX.PrimeExDefinitions.linExp
    ExactSpecies.PrimeEX.PrimeExDefinitions.cbExp Topologies.Domains.NaturalNumbers.natMin
  set q := e / 2
  rcases Nat.mod_two_eq_zero_or_one e with h0 | h1
  · rw [h0]
    simp only [Nat.zero_sub]
    constructor
    · intro h; norm_num at h
    · intro he1; subst he1; norm_num at h0
  · have he_eq : e = 2 * q + 1 := by
      change e = 2 * (e / 2) + 1; have := Nat.div_add_mod e 2; linarith
    rcases q with _ | k
    · have : e = 1 := by linarith
      subst this; norm_num
    · have hmin : 1 - (k + 1) = 0 := Nat.sub_eq_zero_of_le (Nat.succ_pos k)
      rw [h1, hmin]
      simp only [Nat.sub_zero]
      constructor
      · intro h; norm_num at h
      · intro he1; exfalso; linarith

private theorem classify5Tuple_eq_PA_implies_k_eq_one (I : ExactSpecies.RSC_canonicalDefinitions.IndexedRSC5Tuple)
    (h : ExactSpecies.ExactSpecies_canonicalDefinitions.classify5Tuple I = .P_A) : I.k = 1 := by
  unfold ExactSpecies.ExactSpecies_canonicalDefinitions.classify5Tuple at h
  split_ifs at h with h0 h1 h2
  · exact beq_iff_eq.mp h2

private theorem indexedRSC5Of_prime {p : ℕ} (hp : Nat.Prime p) :
    (ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of p).k = 1 ∧
    (ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of p).j = 0 ∧
    (ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of p).ell = 0 := by
  have hpow : p = p ^ 1 := (pow_one p).symm
  have hsupp : ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset p = {p} := by
    conv_lhs => rw [hpow]
    exact primeSupportFinset_primePow hp (le_refl 1)
  have hdep : Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec p p = 1 := by
    simpa [pow_one] using eDepthExec_primePow_local hp (e := 1)
  unfold ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of
  dsimp only
  rw [hsupp, Finset.sum_singleton, Finset.sum_singleton, Finset.sum_singleton, hdep]
  simp [ExactSpecies.PrimeEX.PrimeExDefinitions.linExp, ExactSpecies.PrimeEX.PrimeExDefinitions.sqInd,
    ExactSpecies.PrimeEX.PrimeExDefinitions.sqExp, ExactSpecies.PrimeEX.PrimeExDefinitions.cbExp,
    Topologies.Domains.NaturalNumbers.natMin]

/-- **Exact `#027`/`#119` Step Classification.** -/
theorem species_step_classification (n : ℕ) (hn : 2 ≤ n) :
    (exactSpeciesOf n = .P_A ↔ Nat.Prime n) ∧
    ((exactSpeciesOf n = .SQ_A ∨ exactSpeciesOf n = .C_A ∨ exactSpeciesOf n = .SQ_B ∨
      exactSpeciesOf n = .SQ_A_C_A ∨ exactSpeciesOf n = .SQ_B_C_A) ↔
        IsPrimePow n ∧ ¬ Nat.Prime n) ∧
    ((exactSpeciesOf n ≠ .P_A ∧ exactSpeciesOf n ≠ .SQ_A ∧ exactSpeciesOf n ≠ .C_A ∧
      exactSpeciesOf n ≠ .SQ_B ∧ exactSpeciesOf n ≠ .SQ_A_C_A ∧ exactSpeciesOf n ≠ .SQ_B_C_A) →
        multVonMangoldtStep n = 1) := by
  have hn1 : 1 ≤ n := by linarith
  have hPA : exactSpeciesOf n = .P_A ↔ Nat.Prime n := by
    constructor
    · intro hsp
      have hss : isSingleSourceFlicker n = true := by unfold isSingleSourceFlicker; rw [hsp]; rfl
      obtain ⟨p, e, hp, he1, hpe⟩ := (isSingleSourceFlicker_iff_primePow hn1).mp hss
      subst hpe
      have hk1 : ExactSpecies.PrimeEX.PrimeExDefinitions.linExp e = 1 := by
        have hk_eq : (ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of (p ^ e)).k =
            ExactSpecies.PrimeEX.PrimeExDefinitions.linExp e := by
          unfold ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of; dsimp only
          rw [primeSupportFinset_primePow hp he1, Finset.sum_singleton, eDepthExec_primePow_local hp]
        rw [← hk_eq]; exact classify5Tuple_eq_PA_implies_k_eq_one _ hsp
      have he_eq : e = 1 := (local_linExp_eq_one_iff e he1).mp hk1
      subst he_eq; simpa using hp
    · intro hp
      obtain ⟨hk, hj, hell⟩ := indexedRSC5Of_prime hp
      unfold exactSpeciesOf ExactSpecies.ExactSpecies_canonicalDefinitions.classify5Tuple
      simp [hk, hj, hell]
  have hcomp : (exactSpeciesOf n = .SQ_A ∨ exactSpeciesOf n = .C_A ∨ exactSpeciesOf n = .SQ_B ∨
      exactSpeciesOf n = .SQ_A_C_A ∨ exactSpeciesOf n = .SQ_B_C_A) ↔ IsPrimePow n ∧ ¬ Nat.Prime n := by
    have hss_iff : isSingleSourceFlicker n = true ↔ IsPrimePow n := by
      rw [isSingleSourceFlicker_iff_primePow hn1, isPrimePow_nat_iff]
      exact ⟨fun ⟨p, e, hp, he, h⟩ => ⟨p, e, hp, he, h.symm⟩, fun ⟨p, e, hp, he, h⟩ => ⟨p, e, hp, he, h.symm⟩⟩
    constructor
    · intro hdisj
      have hss : isSingleSourceFlicker n = true := by
        unfold isSingleSourceFlicker; rcases hdisj with h | h | h | h | h <;> simp [h, isSingleSourceSpecies14]
      have hnePA : exactSpeciesOf n ≠ .P_A := by rcases hdisj with h | h | h | h | h <;> simp [h]
      exact ⟨hss_iff.mp hss, fun hp => hnePA (hPA.mpr hp)⟩
    · rintro ⟨hpp, hnp⟩
      have hss := hss_iff.mpr hpp
      have hnePA : exactSpeciesOf n ≠ .P_A := fun h => hnp (hPA.mp h)
      unfold isSingleSourceFlicker at hss
      cases hval : exactSpeciesOf n <;> rw [hval] at hss hnePA <;>
        simp [isSingleSourceSpecies14] at hss ⊢
      · exact False.elim (hnePA rfl)
  have hother : (exactSpeciesOf n ≠ .P_A ∧ exactSpeciesOf n ≠ .SQ_A ∧ exactSpeciesOf n ≠ .C_A ∧
      exactSpeciesOf n ≠ .SQ_B ∧ exactSpeciesOf n ≠ .SQ_A_C_A ∧ exactSpeciesOf n ≠ .SQ_B_C_A) →
      multVonMangoldtStep n = 1 := by
    intro hno
    have hnot_ss : isSingleSourceFlicker n ≠ true := by
      unfold isSingleSourceFlicker
      cases hval : exactSpeciesOf n <;> simp [isSingleSourceSpecies14]
      · exact hno.1 hval
      · exact hno.2.1 hval
      · exact hno.2.2.2.1 hval
      · exact hno.2.2.1 hval
      · exact hno.2.2.2.2.1 hval
      · exact hno.2.2.2.2.2 hval
    exact not_not.mp fun h => hnot_ss ((multVonMangoldtStep_ne_one_iff_singleSourceFlicker n).mp h)
  exact ⟨hPA, hcomp, hother⟩

-- ============================================================================
-- SECTION C: ARBITRARY-WHEEL `W`-ROUGH / `W`-SMOOTH COPRIME FACTORIZATION
-- ============================================================================

theorem lcmAnchorSmooth_factorization (W m p : ℕ) (hp : Nat.Prime p) :
    (lcmAnchorSmooth W m).factorization p = if p ∣ W then Nat.log p m else 0 := by
  unfold lcmAnchorSmooth
  rw [prod_primes_pow_filter_factorization m (fun q => q ∣ W) (fun q => Nat.log q m) p hp]
  split_ifs with h1 h2 h2
  · rfl
  · exfalso; exact h2 h1.2
  · exact (Nat.log_of_lt (lt_of_not_ge fun hpm => h1 ⟨hpm, h2⟩)).symm
  · rfl

/-- `lcmAnchorRough W m` and `lcmAnchorSmooth W m` are always coprime. -/
theorem lcmAnchorRough_coprime_smooth (W m : ℕ) :
    Nat.Coprime (lcmAnchorRough W m) (lcmAnchorSmooth W m) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  refine eq_of_prime_factorization_eq
    (Nat.gcd_ne_zero_left (lcmAnchorRough_pos W m).ne') Nat.one_ne_zero fun p hp => ?_
  rw [Nat.factorization_gcd (lcmAnchorRough_pos W m).ne' (lcmAnchorSmooth_pos W m).ne',
      Finsupp.inf_apply, lcmAnchorRough_factorization W m p hp,
      lcmAnchorSmooth_factorization W m p hp, Nat.factorization_one, Finsupp.zero_apply]
  split_ifs <;> simp

/-- **Exact Arbitrary-Wheel Coprime Factorization:** `L_m = L_m^(W-rough) * L_m^(W-smooth)`. -/
theorem lcmAnchor_rough_factorization (W m : ℕ) :
    lcmAnchorUpTo m = lcmAnchorRough W m * lcmAnchorSmooth W m := by
  refine eq_of_prime_factorization_eq (lcmAnchorUpTo_pos m).ne'
      (Nat.mul_pos (lcmAnchorRough_pos W m) (lcmAnchorSmooth_pos W m)).ne' fun p hp => ?_
  rw [Nat.factorization_mul (lcmAnchorRough_pos W m).ne' (lcmAnchorSmooth_pos W m).ne',
      Finsupp.add_apply, lcmAnchorUpTo_factorization m p hp,
      lcmAnchorRough_factorization W m p hp, lcmAnchorSmooth_factorization W m p hp]
  split_ifs <;> simp

/-- `primorialRough W m ∣ lcmAnchorRough W m` for all `W, m`. -/
theorem primorialRough_dvd_lcmAnchorRough (W m : ℕ) :
    primorialRough W m ∣ lcmAnchorRough W m := by
  have hpos : 0 < primorialRough W m := by
    unfold primorialRough; exact Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.1.pos
  rw [← Nat.factorization_le_iff_dvd hpos.ne' (lcmAnchorRough_pos W m).ne']
  intro p
  by_cases hp : Nat.Prime p
  · have hpr : primorialRough W m =
        ∏ q ∈ (Finset.Icc 2 m).filter (fun q => Nat.Prime q ∧ ¬ (q ∣ W)), q := by
      unfold primorialRough; simp [id_eq]
    rw [hpr, prod_primes_filter_factorization m (fun q => ¬ (q ∣ W)) p hp,
        lcmAnchorRough_factorization W m p hp]
    split_ifs with h1 h2 h2
    · exfalso; exact h1.2 h2
    · exact Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt (Nat.log_pos hp.one_lt h1.1))
    · exact Nat.zero_le _
    · exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]; exact Nat.zero_le _

/-- **Prime-Support Invariance (`5# = 30`, `5! = 120`, `6! = 720`).** -/
theorem lcmAnchorRough_eq_of_same_primeSupport (W₁ W₂ m : ℕ)
    (h : ∀ p : ℕ, Nat.Prime p → (p ∣ W₁ ↔ p ∣ W₂)) :
    lcmAnchorRough W₁ m = lcmAnchorRough W₂ m := by
  refine eq_of_prime_factorization_eq (lcmAnchorRough_pos W₁ m).ne'
      (lcmAnchorRough_pos W₂ m).ne' fun p hp => ?_
  rw [lcmAnchorRough_factorization W₁ m p hp, lcmAnchorRough_factorization W₂ m p hp]
  by_cases hw1 : p ∣ W₁
  · simp [hw1, (h p hp).mp hw1]
  · have hw2 : ¬ p ∣ W₂ := fun h2 => hw1 ((h p hp).mpr h2); simp [hw1, hw2]

theorem lcmAnchorSmooth_eq_of_same_primeSupport (W₁ W₂ m : ℕ)
    (h : ∀ p : ℕ, Nat.Prime p → (p ∣ W₁ ↔ p ∣ W₂)) :
    lcmAnchorSmooth W₁ m = lcmAnchorSmooth W₂ m := by
  refine eq_of_prime_factorization_eq (lcmAnchorSmooth_pos W₁ m).ne'
      (lcmAnchorSmooth_pos W₂ m).ne' fun p hp => ?_
  rw [lcmAnchorSmooth_factorization W₁ m p hp, lcmAnchorSmooth_factorization W₂ m p hp]
  by_cases hw1 : p ∣ W₁
  · simp [hw1, (h p hp).mp hw1]
  · have hw2 : ¬ p ∣ W₂ := fun h2 => hw1 ((h p hp).mpr h2); simp [hw1, hw2]

-- SECTION D: PURE-`ℕ` CLEARED-DENOMINATOR EULER FACTORIAL PINCER (`#150`)
def eulerPincerNum (d : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (d + 1), Nat.factorial d / Nat.factorial j
def eulerLoDen (d : ℕ) : ℕ := Nat.factorial d
def eulerHiNum (d : ℕ) : ℕ := d * eulerPincerNum d + 1
def eulerHiDen (d : ℕ) : ℕ := d * Nat.factorial d
def LogFreeLowerBound (d a b X : ℕ) : Prop := (eulerHiNum d) ^ a < X ^ b * (eulerHiDen d) ^ a
def LogFreeUpperBound (d a b X : ℕ) : Prop := X ^ b * (eulerLoDen d) ^ a < (eulerPincerNum d) ^ a
def LogFreeBracket (d a_lo a_hi b X : ℕ) : Prop :=
  LogFreeLowerBound d a_lo b X ∧ LogFreeUpperBound d a_hi b X

theorem eulerPincerNum_succ (d : ℕ) :
    eulerPincerNum (d + 1) = (d + 1) * eulerPincerNum d + 1 := by
  unfold eulerPincerNum
  rw [Finset.sum_range_succ, Nat.div_self (Nat.factorial_pos (d + 1)), Finset.mul_sum]
  refine congrArg (· + 1) (Finset.sum_congr rfl fun j hj => ?_)
  rw [Nat.factorial_succ, Nat.mul_div_assoc _
    (Nat.factorial_dvd_factorial (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))]

theorem eulerPincerNum_pos (d : ℕ) : 0 < eulerPincerNum d := by
  cases d with
  | zero => simp [eulerPincerNum]
  | succ k => rw [eulerPincerNum_succ]; exact Nat.succ_pos _

theorem eulerPincer_strict_sandwich_nat (d : ℕ) (hd : 1 ≤ d) :
    eulerPincerNum d * eulerHiDen d < eulerHiNum d * eulerLoDen d := by
  have _ := hd; unfold eulerHiDen eulerHiNum eulerLoDen; nlinarith [Nat.factorial_pos d]

theorem eulerPincer_lo_strictMono (d : ℕ) (hd : 1 ≤ d) :
    eulerPincerNum d * eulerLoDen (d + 1) < eulerPincerNum (d + 1) * eulerLoDen d := by
  have _ := hd; unfold eulerLoDen; rw [eulerPincerNum_succ, Nat.factorial_succ]; nlinarith [Nat.factorial_pos d]

theorem eulerPincer_hi_strictAnti (d : ℕ) (hd : 1 ≤ d) :
    eulerHiNum (d + 1) * eulerHiDen d < eulerHiNum d * eulerHiDen (d + 1) := by
  have _ := hd; unfold eulerHiNum eulerHiDen; rw [eulerPincerNum_succ, Nat.factorial_succ]
  have hfac : 0 < Nat.factorial d := Nat.factorial_pos d
  have hdiff : ((d + 1) * ((d + 1) * eulerPincerNum d + 1) + 1) * (d * Nat.factorial d) +
      Nat.factorial d = (d * eulerPincerNum d + 1) * ((d + 1) * ((d + 1) * Nat.factorial d)) := by ring
  linarith

theorem eulerTailPincer_weld (d : ℕ) (hd : 0 < d) :
    let P := eulerTailPincer (eulerPincerNum d : ℤ) d hd
    P.loNum = (eulerPincerNum d : ℤ) ∧ P.loDen = eulerLoDen d ∧
    P.hiNum = (eulerHiNum d : ℤ) ∧ P.hiDen = eulerHiDen d := by
  unfold eulerTailPincer eulerLoDen eulerHiNum eulerHiDen; dsimp only; refine ⟨rfl, rfl, ?_, rfl⟩; push_cast; rfl

theorem logFreeLowerBound_mul {d a₁ a₂ b X₁ X₂ : ℕ}
    (h1 : LogFreeLowerBound d a₁ b X₁) (h2 : LogFreeLowerBound d a₂ b X₂) :
    LogFreeLowerBound d (a₁ + a₂) b (X₁ * X₂) := by
  unfold LogFreeLowerBound at h1 h2 ⊢; rw [pow_add, mul_pow, pow_add]
  have hl := mul_lt_mul'' h1 h2 (Nat.zero_le _) (Nat.zero_le _)
  have heq : (X₁ ^ b * eulerHiDen d ^ a₁) * (X₂ ^ b * eulerHiDen d ^ a₂) =
      (X₁ * X₂) ^ b * (eulerHiDen d ^ a₁ * eulerHiDen d ^ a₂) := by ring
  linarith

theorem logFreeUpperBound_mul {d a₁ a₂ b X₁ X₂ : ℕ}
    (h1 : LogFreeUpperBound d a₁ b X₁) (h2 : LogFreeUpperBound d a₂ b X₂) :
    LogFreeUpperBound d (a₁ + a₂) b (X₁ * X₂) := by
  unfold LogFreeUpperBound at h1 h2 ⊢; rw [pow_add, mul_pow, pow_add]
  have hl := mul_lt_mul'' h1 h2 (Nat.zero_le _) (Nat.zero_le _)
  have heq : (X₁ * X₂) ^ b * (eulerLoDen d ^ a₁ * eulerLoDen d ^ a₂) =
      (X₁ ^ b * eulerLoDen d ^ a₁) * (X₂ ^ b * eulerLoDen d ^ a₂) := by ring
  linarith

theorem logFreeBracket_mul {d a_lo₁ a_hi₁ a_lo₂ a_hi₂ b X₁ X₂ : ℕ}
    (h1 : LogFreeBracket d a_lo₁ a_hi₁ b X₁) (h2 : LogFreeBracket d a_lo₂ a_hi₂ b X₂) :
    LogFreeBracket d (a_lo₁ + a_lo₂) (a_hi₁ + a_hi₂) b (X₁ * X₂) :=
  ⟨logFreeLowerBound_mul h1.1 h2.1, logFreeUpperBound_mul h1.2 h2.2⟩

private theorem euler_ratio_chain (num den : ℕ → ℕ)
    (hden : ∀ k, 1 ≤ k → 0 < den k)
    (hstep : ∀ k, 1 ≤ k → num (k + 1) * den k ≤ num k * den (k + 1)) :
    ∀ d₁ d₂, 1 ≤ d₁ → d₁ ≤ d₂ → num d₂ * den d₁ ≤ num d₁ * den d₂ := by
  intro d₁ d₂ h1 hle
  induction d₂ with
  | zero => exfalso; linarith
  | succ k ih =>
    by_cases hkeq : d₁ = k + 1
    · subst hkeq; exact le_refl _
    · have hle_k : d₁ ≤ k := Nat.le_of_lt_succ (lt_of_le_of_ne hle hkeq)
      have hk1 : 1 ≤ k := le_trans h1 hle_k
      have hmul : (num (k + 1) * den d₁) * den k ≤ (num d₁ * den (k + 1)) * den k :=
        calc (num (k + 1) * den d₁) * den k = (num (k + 1) * den k) * den d₁ := by ring
          _ ≤ (num k * den (k + 1)) * den d₁ := Nat.mul_le_mul_right _ (hstep k hk1)
          _ = (num k * den d₁) * den (k + 1) := by ring
          _ ≤ (num d₁ * den k) * den (k + 1) := Nat.mul_le_mul_right _ (ih hle_k)
          _ = (num d₁ * den (k + 1)) * den k := by ring
      exact Nat.le_of_mul_le_mul_right hmul (hden k hk1)

theorem logFreeBracket_lift_depth (d₁ d₂ a_lo a_hi b X : ℕ) (h1 : 1 ≤ d₁) (hle : d₁ ≤ d₂)
    (h : LogFreeBracket d₁ a_lo a_hi b X) : LogFreeBracket d₂ a_lo a_hi b X := by
  rcases h with ⟨hlo, hhi⟩; unfold LogFreeLowerBound LogFreeUpperBound at *
  have hhi_mono := euler_ratio_chain eulerHiNum eulerHiDen
    (fun k hk => Nat.mul_pos hk (Nat.factorial_pos k))
    (fun k hk => (eulerPincer_hi_strictAnti k hk).le) d₁ d₂ h1 hle
  have hratio_hi := Nat.pow_le_pow_left hhi_mono a_lo
  rw [mul_pow, mul_pow] at hratio_hi
  have hlift_lo : (eulerHiNum d₂) ^ a_lo < X ^ b * (eulerHiDen d₂) ^ a_lo := by
    have hmul : (eulerHiNum d₂) ^ a_lo * (eulerHiDen d₁) ^ a_lo <
        (X ^ b * (eulerHiDen d₂) ^ a_lo) * (eulerHiDen d₁) ^ a_lo := by
      calc (eulerHiNum d₂) ^ a_lo * (eulerHiDen d₁) ^ a_lo
          ≤ (eulerHiNum d₁) ^ a_lo * (eulerHiDen d₂) ^ a_lo := hratio_hi
        _ < (X ^ b * (eulerHiDen d₁) ^ a_lo) * (eulerHiDen d₂) ^ a_lo :=
            Nat.mul_lt_mul_of_pos_right hlo
              (pow_pos (Nat.mul_pos (le_trans h1 hle) (Nat.factorial_pos d₂)) a_lo)
        _ = (X ^ b * (eulerHiDen d₂) ^ a_lo) * (eulerHiDen d₁) ^ a_lo := by ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hlo_mono := euler_ratio_chain eulerLoDen eulerPincerNum
    (fun k _ => eulerPincerNum_pos k)
    (fun k hk => by rw [mul_comm (eulerLoDen (k + 1)), mul_comm (eulerLoDen k)]; exact (eulerPincer_lo_strictMono k hk).le)
    d₁ d₂ h1 hle
  have hratio_lo := Nat.pow_le_pow_left hlo_mono a_hi
  rw [mul_pow, mul_pow] at hratio_lo
  have hlift_hi : X ^ b * (eulerLoDen d₂) ^ a_hi < (eulerPincerNum d₂) ^ a_hi := by
    have hmul : (X ^ b * (eulerLoDen d₂) ^ a_hi) * (eulerLoDen d₁) ^ a_hi <
        (eulerPincerNum d₂) ^ a_hi * (eulerLoDen d₁) ^ a_hi := by
      calc (X ^ b * (eulerLoDen d₂) ^ a_hi) * (eulerLoDen d₁) ^ a_hi
          = (X ^ b * (eulerLoDen d₁) ^ a_hi) * (eulerLoDen d₂) ^ a_hi := by ring
        _ < (eulerPincerNum d₁) ^ a_hi * (eulerLoDen d₂) ^ a_hi :=
            Nat.mul_lt_mul_of_pos_right hhi (pow_pos (Nat.factorial_pos d₂) a_hi)
        _ ≤ (eulerPincerNum d₂) ^ a_hi * (eulerLoDen d₁) ^ a_hi := by
            nlinarith [hratio_lo]
    exact Nat.lt_of_mul_lt_mul_right hmul
  exact ⟨hlift_lo, hlift_hi⟩

-- ============================================================================
-- SECTION E: PURE-`ℕ` MULTIPLICATIVE CHEBYSHEV, PNT & RH CONTRACTS (`R ≥ 3`)
-- ============================================================================

def MultiplicativeChebyshevEnvelope (d c_lo c_hi q m₀ : ℕ) : Prop :=
  ∀ m : ℕ, m₀ ≤ m → LogFreeBracket d (c_lo * m) (c_hi * m) q (lcmAnchorUpTo m)

def MultiplicativePNTContract : Prop :=
  ∀ K : ℕ, 2 ≤ K → ∃ d m₀ : ℕ, 1 ≤ d ∧
    MultiplicativeChebyshevEnvelope d (K - 1) (K + 1) K m₀

def MultiplicativeRHContract : Prop :=
  ∀ R : ℕ, 3 ≤ R → ∃ d C_num C_den m₀ : ℕ, 1 ≤ d ∧ 1 ≤ C_den ∧
    ∀ m E_m : ℕ, m₀ ≤ m → m ^ (R + 2) ≤ E_m ^ (2 * R) → C_num * E_m ≤ C_den * m →
      LogFreeBracket d (C_den * m - C_num * E_m) (C_den * m + C_num * E_m) C_den (lcmAnchorUpTo m)

end


end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.MultiplicativeChebyshevLogFreeEngine

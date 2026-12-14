module

public import Goldbach.Research.PairedContinuation.LegendrePhaseTwoSpeciesAndUnitaryMomentBridge
public import Goldbach.Research.PairedContinuation.NativeERHEightOctantExtinctionAndSplitUnitaryBridge
public import LimitsAndBounds.PrimeProgressionPnPlusOneRules

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.PrimePronicAndCubicPronicExactSpeciesCutoffBridge

open scoped BigOperators
open LegendreHeadAlignedPulseAndPhaseFreeWideBridge (shellIoc)
open NativeERHEightOctantExtinctionAndSplitUnitaryBridge (pureDiscretePrimeExEpstein)
open LimitsAndBounds.PrimeProgressionPnPlusOneRules (kummer_centralBinomial_bertrand_witness)
open LimitsAndBounds.GPFownershipRules (bigOmega_prime_eq_one bigOmega_mul_prime_gpf)
open Topologies.Domains.ExactExponentDomains_PrimeEx (bigOmega primeDivisorSupport mem_primeDivisorSupport_iff)
open ExactSpecies.NativeOmegaV4_QuarterTurnRotor (omega5UP)

@[expose] public section

/-!
# `27-M3a` — Prime-Pronic & Cubic-Pronic Exact Species Cutoff Bridge (`Saito v5`)
Pure discrete `ℕ / ℤ` bridge (`LAW-4` / `LAW-5`, zero analytic imports):
1. Pure-`ℕ` Bertrand gap bounds (`q < 2p`, `q < p^2`, `3 ≤ p → q^2 < p^3`) & `p`-rough onsets (`p^k`, `p^(k-1) * q`, `k`-distinct);
2. Prime-pronic cutoff `(1, p * q) \ {p^2}` & single-owner band `[p * q, q^2)` (`3 ≤ p`, sharp at `2^3 = 8`);
3. Cubic-pronic classification (`B < p^2 * q`) & exact recovery `R_p(B) = π_rough(B) + S_p(B) + [p^3 ≤ B]`;
4. Exact Legendre shell-skip (`Nat.sqrt (p * q) - p`, even-gap bound, twin-prime `0`-skip & `(7, 11)` `1`-skip);
5. Fourth-root `b < P^2` mixed-triprime saturation (`GAP-L1`) & split-prime `s * t - 1` `PrimeEX` prefix cutoff.
-/

/-- A `p`-rough integer: `n ≥ 2` and every prime factor `r ∣ n` satisfies `p ≤ r`. -/
def roughFrom (p n : ℕ) : Prop := 2 ≤ n ∧ ∀ r : ℕ, r.Prime → r ∣ n → p ≤ r
/-- Constructive decidability of `roughFrom` via `Nat.minFac`. -/
instance decRoughFrom (p n : ℕ) : Decidable (roughFrom p n) :=
  decidable_of_iff (2 ≤ n ∧ p ≤ n.minFac)
    ⟨fun ⟨h2, hm⟩ => ⟨h2, fun r hr hd => hm.trans (Nat.minFac_le_of_dvd hr.two_le hd)⟩,
     fun ⟨h2, hr⟩ => ⟨h2, hr n.minFac (Nat.minFac_prime (by linarith)) (Nat.minFac_dvd n)⟩⟩
/-- Consecutive primes `p < q` with no prime strictly between `p` and `q`. -/
def ConsecutivePrimes (p q : ℕ) : Prop := p.Prime ∧ q.Prime ∧ p < q ∧ ∀ r : ℕ, r.Prime → p < r → q ≤ r
/-- `p`-rough survivors in `[2, B]`. -/
def roughSurvivors (p B : ℕ) : Finset ℕ := (Finset.Icc 2 B).filter (roughFrom p)
/-- `p`-rough primes in `[p, B]`. -/
def roughPrimes (p B : ℕ) : Finset ℕ := (Finset.Icc p B).filter Nat.Prime
/-- Semiprime first-owners `u` in `[p, ⌊√B⌋]`. -/
def semiprimeOwners (p B : ℕ) : Finset ℕ := (Finset.Icc p (Nat.sqrt B)).filter Nat.Prime
/-- Prime cofactors `v ∈ [u, ⌊B / u⌋]` owned by `u`. -/
def ownerSemiprimeCofactors (B u : ℕ) : Finset ℕ := (Finset.Icc u (B / u)).filter Nat.Prime
/-- Complete disjoint semiprime debit `S_p(B) = ∑_{p ≤ u ≤ √B} #{v prime | u ≤ v ≤ ⌊B / u⌋}`. -/
def semiprimeDebit (p B : ℕ) : ℕ := ∑ u ∈ semiprimeOwners p B, (ownerSemiprimeCofactors B u).card
/-- Consecutive split primes `s < t` for a character `χ : ℕ → ℤ`. -/
def ConsecutiveSplitPrimes (χ : ℕ → ℤ) (s t : ℕ) : Prop :=
  s.Prime ∧ t.Prime ∧ s < t ∧ χ s = 1 ∧ χ t = 1 ∧ ∀ r : ℕ, r.Prime → χ r = 1 → s < r → t ≤ r

private theorem list_pow_length_le_prod {p : ℕ} : ∀ l : List ℕ, (∀ x ∈ l, p ≤ x) → p ^ l.length ≤ l.prod
  | [], _ => by simp
  | a :: t, h => by
      simp only [List.length_cons, List.prod_cons, pow_succ']
      exact Nat.mul_le_mul (h a (by simp)) (list_pow_length_le_prod t fun x hx => h x (by simp [hx]))
private theorem list_prod_eq_pow_of_all_eq {s : ℕ} : ∀ l : List ℕ, (∀ x ∈ l, x = s) → l.prod = s ^ l.length
  | [], _ => by simp
  | a :: t, h => by
      simp only [List.length_cons, List.prod_cons, pow_succ', h a (by simp)]
      rw [list_prod_eq_pow_of_all_eq t fun x hx => h x (by simp [hx])]
private theorem list_prod_ge_next_of_ne_pow {p q : ℕ} (hpq : p ≤ q) :
    ∀ l : List ℕ, (∀ x ∈ l, x = p ∨ q ≤ x) → l.prod ≠ p ^ l.length → p ^ (l.length - 1) * q ≤ l.prod
  | [], _, hne => False.elim (hne (by simp))
  | a :: t, hall, hne => by
      simp only [List.length_cons, List.prod_cons, Nat.add_sub_cancel]
      rcases hall a (by simp) with ha | hqa
      · subst ha
        have htne : t.prod ≠ a ^ t.length := fun e => hne (by simp only [List.length_cons, List.prod_cons, pow_succ', e])
        have htlen : 1 ≤ t.length := by cases t with | nil => exact False.elim (htne (by simp)) | cons _ _ => exact Nat.succ_le_succ (Nat.zero_le _)
        have hih := list_prod_ge_next_of_ne_pow hpq t (fun x hx => hall x (by simp [hx])) htne
        rw [show a ^ t.length * q = a * (a ^ (t.length - 1) * q) by rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel htlen]]
        exact Nat.mul_le_mul_left a hih
      · rw [mul_comm]
        exact Nat.mul_le_mul hqa (list_pow_length_le_prod t fun x hx =>
          (hall x (by simp [hx])).elim (fun e => e ▸ le_rfl) hpq.trans)
private theorem primeFactorsList_length_ge_two {n : ℕ} (hn2 : 2 ≤ n) (hcomp : ¬ n.Prime) : 2 ≤ n.primeFactorsList.length := by
  have h0 : n ≠ 0 := by linarith
  have hne0 : n.primeFactorsList.length ≠ 0 := fun hz => by
    have : n = 1 := by rw [← Nat.prod_primeFactorsList h0, List.eq_nil_of_length_eq_zero hz, List.prod_nil]
    linarith
  have hne1 : n.primeFactorsList.length ≠ 1 := fun h1 => by
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp h1
    have hna : a = n := by rw [← Nat.prod_primeFactorsList h0, ha, List.prod_singleton]
    exact hcomp (hna ▸ Nat.prime_of_mem_primeFactorsList (by rw [ha]; simp))
  exact Nat.succ_le_of_lt (lt_of_le_of_ne (Nat.pos_of_ne_zero hne0) hne1.symm)
private theorem finset_prime_prod_dvd {S : Finset ℕ} {n : ℕ} (h : ∀ r ∈ S, r.Prime ∧ r ∣ n) : (∏ r ∈ S, r) ∣ n := by
  induction S using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact (Nat.Coprime.prod_right fun r hr => (Nat.coprime_primes (h a (by simp)).1 (h r (by simp [hr])).1).mpr
        fun e => ha (e ▸ hr)).mul_dvd_of_dvd_of_dvd (h a (by simp)).2 (ih fun r hr => h r (by simp [hr]))
private theorem finset_prod_le_prod_of_card_eq_le {A B : Finset ℕ} (hcard : A.card = B.card)
    (hle : ∀ a ∈ A, ∀ b ∈ B, a ≤ b) : ∏ a ∈ A, a ≤ ∏ b ∈ B, b := by
  by_cases hA : A.Nonempty
  · set m := A.max' hA; have hmA : m ∈ A := Finset.max'_mem A hA
    calc ∏ a ∈ A, a ≤ ∏ _ ∈ A, m := Finset.prod_le_prod fun a ha => Finset.le_max' A a ha
      _ = ∏ _ ∈ B, m := by rw [Finset.prod_const, hcard, Finset.prod_const]
      _ ≤ ∏ b ∈ B, b := Finset.prod_le_prod fun b hb => hle m hmA b hb
  · have hA0 : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    have hB0 : B = ∅ := Finset.card_eq_zero.mp (by rw [← hcard, hA0, Finset.card_empty]); rw [hA0, hB0]
private theorem semiprime_minFac {u v : ℕ} (hu : u.Prime) (hv : v.Prime) (huv : u ≤ v) : (u * v).minFac = u := by
  have hm := Nat.minFac_prime (show u * v ≠ 1 by nlinarith [hu.two_le, hv.two_le])
  exact le_antisymm (Nat.minFac_le_of_dvd hu.two_le (dvd_mul_right u v)) ((hm.dvd_mul.mp (Nat.minFac_dvd (u * v))).elim
    (fun h => ((Nat.prime_dvd_prime_iff_eq hm hu).mp h).ge)
    (fun h => by rw [(Nat.prime_dvd_prime_iff_eq hm hv).mp h]; exact huv))
private theorem primeFactorsList_length_two_factors {n : ℕ} (hn2 : 2 ≤ n) (hlen : n.primeFactorsList.length = 2) :
    n.minFac.Prime ∧ (n / n.minFac).Prime ∧ n.minFac ≤ n / n.minFac ∧ n = n.minFac * (n / n.minFac) := by
  have hm := Nat.minFac_prime (show n ≠ 1 by linarith); have hdvd := Nat.minFac_dvd n
  have hrec : n = n.minFac * (n / n.minFac) := (Nat.mul_div_cancel' hdvd).symm
  have hqpos : 0 < n / n.minFac := Nat.div_pos (Nat.le_of_dvd (by linarith) hdvd) hm.pos
  have hperm := (Nat.perm_primeFactorsList_mul hm.ne_zero (Nat.ne_of_gt hqpos)).length_eq
  rw [← hrec, hlen, List.length_append, Nat.primeFactorsList_prime hm, List.length_singleton] at hperm
  obtain ⟨v, hv⟩ := List.length_eq_one_iff.mp (show (n / n.minFac).primeFactorsList.length = 1 by linarith)
  have hveq : v = n / n.minFac := by rw [← Nat.prod_primeFactorsList (Nat.ne_of_gt hqpos), hv, List.prod_singleton]
  have hqp : (n / n.minFac).Prime := hveq ▸ Nat.prime_of_mem_primeFactorsList (by rw [hv]; simp)
  exact ⟨hm, hqp, Nat.minFac_le_of_dvd hqp.two_le ⟨n.minFac, by rw [mul_comm]; exact hrec⟩, hrec⟩
private theorem primeDivisorSupport_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) : primeDivisorSupport (p ^ k) = {p} := by
  ext r; rw [mem_primeDivisorSupport_iff (Nat.one_le_pow k p hp.pos), Finset.mem_singleton]
  exact ⟨fun ⟨hr, hd⟩ => (Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow hd),
    by rintro rfl; exact ⟨hp, dvd_pow_self r (by linarith)⟩⟩

/-- **1. Pure-`ℕ` Consecutive-Prime Bertrand Gap Bounds:** `q < 2p`, `q < p^2`, and `q^2 < p^3` for `3 ≤ p`. -/
theorem consecutivePrimes_bertrand_bounds {p q : ℕ} (hc : ConsecutivePrimes p q) :
    q < 2 * p ∧ q < p ^ 2 ∧ (3 ≤ p → q ^ 2 < p ^ 3) := by
  obtain ⟨hp, hq, hpq, hnext⟩ := hc
  obtain ⟨r, hr, hpr, hr2p⟩ := (kummer_centralBinomial_bertrand_witness (q := 2) hp.pos).2
  have hq2p : q < 2 * p := lt_of_le_of_ne ((hnext r hr hpr).trans hr2p) fun heq =>
    Nat.not_prime_mul (by norm_num : (2 : ℕ) ≠ 1) hp.ne_one (heq ▸ hq)
  refine ⟨hq2p, by nlinarith [hp.two_le], fun hp3 => ?_⟩
  rcases eq_or_lt_of_le hp3 with rfl | hp4
  · have hq4 : q ≠ 4 := fun h => by rw [h] at hq; norm_num at hq
    have := Nat.succ_le_of_lt (lt_of_le_of_ne (Nat.succ_le_of_lt hpq) hq4.symm); rw [show q = 5 by linarith]; norm_num
  · calc q ^ 2 < (2 * p) ^ 2 := Nat.pow_lt_pow_left hq2p (by norm_num)
      _ = 4 * p ^ 2 := by ring
      _ ≤ p * p ^ 2 := Nat.mul_le_mul_right (p ^ 2) (Nat.succ_le_of_lt hp4)
      _ = p ^ 3 := by ring

/-- **2. Minimum `k`-Factor `p`-Rough Onset (`Saito v5` Step 1):** `p^k ≤ n` whenever `n.primeFactorsList.length ≥ k`. -/
theorem rough_pow_le_of_length_ge {p n k : ℕ} (hp : 1 ≤ p) (hr : roughFrom p n) (hk : k ≤ n.primeFactorsList.length) :
    p ^ k ≤ n :=
  (Nat.pow_le_pow_right hp hk).trans ((list_pow_length_le_prod n.primeFactorsList fun r hrm =>
    hr.2 r (Nat.prime_of_mem_primeFactorsList hrm) (Nat.dvd_of_mem_primeFactorsList hrm)).trans_eq
    (Nat.prod_primeFactorsList (by linarith [hr.1])))

/-- **3. Unique Next Distinct `k`-Factor `p`-Rough Onset (`Saito v5` Step 1–2):** `p^(k - 1) * q ≤ n` for `n ≠ p^k`. -/
theorem rough_next_distinct_onset {p q n k : ℕ} (hc : ConsecutivePrimes p q) (hr : roughFrom p n)
    (hk1 : 1 ≤ k) (hk : k ≤ n.primeFactorsList.length) (hne : n ≠ p ^ k) : p ^ (k - 1) * q ≤ n := by
  rcases eq_or_lt_of_le hk with heq | hlt
  · have hprod : n.primeFactorsList.prod = n := Nat.prod_primeFactorsList (by linarith [hr.1])
    have hall : ∀ r ∈ n.primeFactorsList, r = p ∨ q ≤ r := fun r hrm => by
      have hpr := Nat.prime_of_mem_primeFactorsList hrm
      exact (eq_or_lt_of_le (hr.2 r hpr (Nat.dvd_of_mem_primeFactorsList hrm))).elim (fun e => Or.inl e.symm) (fun h => Or.inr (hc.2.2.2 r hpr h))
    simpa only [← heq, hprod] using list_prod_ge_next_of_ne_pow hc.2.2.1.le n.primeFactorsList hall (by rw [hprod, ← heq]; exact hne)
  · calc p ^ (k - 1) * q ≤ p ^ (k - 1) * p ^ 2 := Nat.mul_le_mul_left _ (consecutivePrimes_bertrand_bounds hc).2.1.le
      _ = p ^ (k + 1) := by rw [← pow_add, show k - 1 + 2 = k + 1 by linarith [Nat.sub_add_cancel hk1]]
      _ ≤ n := rough_pow_le_of_length_ge hc.1.pos hr (Nat.succ_le_of_lt hlt)

/-- **4. First `k`-Distinct Prime-Factor Rough Product Lower Bound (`Saito v5` Step 1):** `∏_{r ∈ P} r ≤ n`. -/
theorem rough_distinct_primes_prod_le {p n k : ℕ} {P : Finset ℕ} (hr : roughFrom p n)
    (hPcard : P.card = k) (hPinit : ∀ a ∈ P, ∀ b : ℕ, b.Prime → p ≤ b → b ∉ P → a < b)
    (hk : k ≤ n.primeFactors.card) : (∏ r ∈ P, r) ≤ n := by
  obtain ⟨Q, hQsub, hQcard⟩ := Finset.exists_subset_card_eq hk
  have hQle : (∏ r ∈ Q, r) ≤ n := Nat.le_of_dvd (by linarith [hr.1])
    (finset_prime_prod_dvd fun r hrQ => let h := Nat.mem_primeFactors.mp (hQsub hrQ); ⟨h.1, h.2.1⟩)
  have hPd := Finset.disjoint_sdiff_inter P Q; have hQd := Finset.disjoint_sdiff_inter Q P
  have hPc : (P \ Q).card + (P ∩ Q).card = P.card := by rw [← Finset.card_union_of_disjoint hPd, Finset.sdiff_union_inter]
  have hQc : (Q \ P).card + (Q ∩ P).card = Q.card := by rw [← Finset.card_union_of_disjoint hQd, Finset.sdiff_union_inter]
  have hsdiff : (P \ Q).card = (Q \ P).card := by rw [Finset.inter_comm] at hQc; linarith
  have hdiff := finset_prod_le_prod_of_card_eq_le hsdiff fun a ha b hb => by
    have hbQ := Nat.mem_primeFactors.mp (hQsub (Finset.mem_sdiff.mp hb).1)
    exact (hPinit a (Finset.mem_sdiff.mp ha).1 b hbQ.1 (hr.2 b hbQ.1 hbQ.2.1) (Finset.mem_sdiff.mp hb).2).le
  calc (∏ r ∈ P, r) = (∏ a ∈ P \ Q, a) * (∏ x ∈ P ∩ Q, x) := by rw [← Finset.prod_union hPd, Finset.sdiff_union_inter]
    _ ≤ (∏ b ∈ Q \ P, b) * (∏ x ∈ P ∩ Q, x) := Nat.mul_le_mul_right _ hdiff
    _ = (∏ r ∈ Q, r) := by rw [Finset.inter_comm P Q, ← Finset.prod_union hQd, Finset.sdiff_union_inter]
    _ ≤ n := hQle

/-- **5. Prime-Pronic Exact Cutoff (`Saito v5` Step 3):** every `p`-rough `n ∈ [2, p * q) \ {p^2}` is prime. -/
theorem prime_pronic_exact_cutoff {p q n : ℕ} (hc : ConsecutivePrimes p q) (hr : roughFrom p n)
    (hlt : n < p * q) (hne : n ≠ p ^ 2) : n.Prime := by
  by_contra hcomp
  have hge := rough_next_distinct_onset hc hr (by norm_num : 1 ≤ 2) (primeFactorsList_length_ge_two hr.1 hcomp) hne
  simp only [Nat.reduceSub, pow_one] at hge; linarith

/-- **6. Single-Owner Semiprime Band `[p * q, q^2)` with Explicit `3 ≤ p` Guard (`Saito v5` Step 3–4):**
    every `p`-rough composite `n ∈ [p * q, q^2)` has the unique prime-cofactor form `n = p * b`. -/
theorem singleOwner_semiprime_band_exact {p q n : ℕ} (hc : ConsecutivePrimes p q) (hp3 : 3 ≤ p)
    (hr : roughFrom p n) (hcomp : ¬ n.Prime) (hlo : p * q ≤ n) (hhi : n < q ^ 2) :
    ∃! b : ℕ, b.Prime ∧ q ≤ b ∧ b ≤ (q ^ 2 - 1) / p ∧ n = p * b := by
  have hmp := Nat.minFac_prime (show n ≠ 1 by linarith [hr.1])
  have hmin : n.minFac = p := (eq_or_lt_of_le (hr.2 n.minFac hmp (Nat.minFac_dvd n))).elim Eq.symm fun hgt =>
    False.elim (not_le_of_gt hhi ((Nat.pow_le_pow_left (hc.2.2.2 n.minFac hmp hgt) 2).trans
      (by simpa only [pow_two] using Nat.minFac_sq_le_self (by linarith [hr.1]) hcomp)))
  set b := n / p; have hrec : n = p * b := (Nat.mul_div_cancel' (hmin ▸ Nat.minFac_dvd n)).symm
  have hqb : q ≤ b := Nat.le_of_mul_le_mul_left (hrec ▸ hlo) hc.1.pos
  have htop : b ≤ (q ^ 2 - 1) / p :=
    (Nat.le_div_iff_mul_le hc.1.pos).mpr (by rw [mul_comm, ← hrec]; exact Nat.le_sub_one_of_lt hhi)
  have hbr : roughFrom p b := ⟨hc.2.1.two_le.trans hqb, fun r hpr hd => hr.2 r hpr (dvd_trans hd ⟨p, by rw [mul_comm]; exact hrec⟩)⟩
  have hbpr : b.Prime := by
    by_contra hbc
    have hpsq := rough_pow_le_of_length_ge hc.1.pos hbr (primeFactorsList_length_ge_two hbr.1 hbc)
    have hp3_le : p ^ 3 ≤ n := by rw [show p ^ 3 = p * p ^ 2 by ring, hrec]; exact Nat.mul_le_mul_left p hpsq
    exact not_lt_of_ge hp3_le (hhi.trans ((consecutivePrimes_bertrand_bounds hc).2.2 hp3))
  exact ⟨b, ⟨hbpr, hqb, htop, hrec⟩, fun _ hb' => Nat.eq_of_mul_eq_mul_left hc.1.pos (hb'.2.2.2.symm.trans hrec)⟩

/-- **7. Sharpness Counterexample for `3 ≤ p`:** `2^3 = 8 ∈ [2 * 3, 3^2) = [6, 9)` is not `2 * b` with `b` prime. -/
theorem singleOwner_band_p2_counterexample :
    ConsecutivePrimes 2 3 ∧ roughFrom 2 (2 ^ 3) ∧ ¬ (2 ^ 3).Prime ∧
      2 * 3 ≤ 2 ^ 3 ∧ 2 ^ 3 < 3 ^ 2 ∧ ¬ ∃ b : ℕ, b.Prime ∧ 2 ^ 3 = 2 * b := by
  refine ⟨⟨Nat.prime_two, Nat.prime_three, by norm_num, fun _ _ h => Nat.succ_le_of_lt h⟩,
    ⟨by norm_num, fun _ hr _ => hr.two_le⟩, by norm_num, by norm_num, by norm_num, fun ⟨b, hb, heq⟩ => ?_⟩
  rw [show b = 4 by linarith] at hb; norm_num at hb

/-- **8. Cubic-Pronic Rough Composite Classification (`Saito v5` Step 4):**
    on `B < p^2 * q`, every `p`-rough composite `n ≤ B` is `p^3` or a semiprime `u * v` (`p ≤ u ≤ v`, `u ≤ √B`, `v ≤ B / u`). -/
theorem cubic_pronic_rough_composite_classification {p q B n : ℕ} (hc : ConsecutivePrimes p q)
    (hB : B < p ^ 2 * q) (hr : roughFrom p n) (hnB : n ≤ B) (hcomp : ¬ n.Prime) :
    n = p ^ 3 ∨ ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ p ≤ u ∧ u ≤ v ∧ u ≤ Nat.sqrt B ∧ v ≤ B / u ∧ n = u * v := by
  rcases eq_or_lt_of_le (primeFactorsList_length_ge_two hr.1 hcomp) with h2 | hgt2
  · obtain ⟨hu, hv, huv, hrec⟩ := primeFactorsList_length_two_factors hr.1 h2.symm
    exact Or.inr ⟨n.minFac, n / n.minFac, hu, hv, hr.2 n.minFac hu (Nat.minFac_dvd n), huv,
      Nat.le_sqrt.mpr ((Nat.mul_le_mul_left n.minFac huv).trans (hrec ▸ hnB)),
      (Nat.le_div_iff_mul_le hu.pos).mpr (by rw [mul_comm, ← hrec]; exact hnB), hrec⟩
  · by_cases hcube : n = p ^ 3
    · exact Or.inl hcube
    · have hge := rough_next_distinct_onset hc hr (by norm_num : 1 ≤ 3) (Nat.succ_le_of_lt hgt2) hcube
      simp only [Nat.reduceSub] at hge; exact False.elim (not_lt_of_ge (hge.trans hnB) hB)

/-- **9. Complete Disjoint Semiprime Debit `S_p(B)` & Exact Prime Recovery on `2 ≤ B < p^2 * q` (`Saito v5` Step 4):**
    `R_p(B) = π_rough(B) + S_p(B) + [p^3 ≤ B]`, proved via `minFac`-disjoint owner fibers. -/
theorem cubic_pronic_exact_prime_recovery {p q B : ℕ} (hc : ConsecutivePrimes p q)
    (_hB2 : 2 ≤ B) (hB : B < p ^ 2 * q) :
    (roughSurvivors p B).card = (roughPrimes p B).card + semiprimeDebit p B + (if p ^ 3 ≤ B then 1 else 0) ∧
    (roughSurvivors p B).card - semiprimeDebit p B - (if p ^ 3 ≤ B then 1 else 0) = (roughPrimes p B).card := by
  set S := roughSurvivors p B; set P := roughPrimes p B
  set M := (semiprimeOwners p B).biUnion fun u => (ownerSemiprimeCofactors B u).image (fun v => u * v)
  set C : Finset ℕ := if p ^ 3 ≤ B then {p ^ 3} else ∅
  have hfib : (semiprimeOwners p B : Set ℕ).PairwiseDisjoint
      (fun u => (ownerSemiprimeCofactors B u).image (fun v => u * v)) := fun u₁ hu₁ u₂ hu₂ hne =>
    Finset.disjoint_left.mpr fun _ hx₁ hx₂ => by
      obtain ⟨v₁, hv₁, rfl⟩ := Finset.mem_image.mp hx₁; obtain ⟨v₂, hv₂, heq⟩ := Finset.mem_image.mp hx₂
      have hm₁ := semiprime_minFac (Finset.mem_filter.mp hu₁).2 (Finset.mem_filter.mp hv₁).2 (Finset.mem_Icc.mp (Finset.mem_filter.mp hv₁).1).1
      have hm₂ := semiprime_minFac (Finset.mem_filter.mp hu₂).2 (Finset.mem_filter.mp hv₂).2 (Finset.mem_Icc.mp (Finset.mem_filter.mp hv₂).1).1
      exact hne (by rw [← hm₁, ← heq, hm₂])
  have hM : M.card = semiprimeDebit p B := by
    rw [Finset.card_biUnion hfib]; exact Finset.sum_congr rfl fun u hu =>
      Finset.card_image_of_injective _ fun _ _ h => Nat.eq_of_mul_eq_mul_left (Finset.mem_filter.mp hu).2.pos h
  have hC : C.card = if p ^ 3 ≤ B then 1 else 0 := by by_cases h : p ^ 3 ≤ B <;> simp [C, h]
  have hS : S = (P ∪ M) ∪ C := by
    ext n; simp only [S, P, M, roughSurvivors, roughPrimes, Finset.mem_union, Finset.mem_filter,
      Finset.mem_Icc, Finset.mem_biUnion, Finset.mem_image, semiprimeOwners, ownerSemiprimeCofactors]
    constructor
    · rintro ⟨⟨_, hnB⟩, hr⟩
      by_cases hpr : n.Prime
      · exact Or.inl (Or.inl ⟨⟨hr.2 n hpr (dvd_refl n), hnB⟩, hpr⟩)
      · rcases cubic_pronic_rough_composite_classification hc hB hr hnB hpr with rfl | ⟨u, v, hu, hv, hpu, huv, husq, hvB, rfl⟩
        · exact Or.inr (by simp [C, hnB])
        · exact Or.inl (Or.inr ⟨u, ⟨⟨hpu, husq⟩, hu⟩, v, ⟨⟨huv, hvB⟩, hv⟩, rfl⟩)
    · rintro ((⟨⟨hpn, hnB⟩, hpr⟩ | ⟨u, ⟨⟨hpu, _⟩, hu⟩, v, ⟨⟨huv, hvB⟩, hv⟩, rfl⟩) | hCn)
      · exact ⟨⟨hc.1.two_le.trans hpn, hnB⟩, hc.1.two_le.trans hpn, fun r hr hd => (Nat.prime_dvd_prime_iff_eq hr hpr).mp hd ▸ hpn⟩
      · exact ⟨⟨by nlinarith [hu.two_le, hv.two_le], (Nat.mul_le_mul_left u hvB).trans (Nat.mul_div_le B u)⟩,
          by nlinarith [hu.two_le, hv.two_le], fun r hr hd => (hr.dvd_mul.mp hd).elim
            (fun h => ((Nat.prime_dvd_prime_iff_eq hr hu).mp h) ▸ hpu)
            (fun h => ((Nat.prime_dvd_prime_iff_eq hr hv).mp h) ▸ hpu.trans huv)⟩
      · by_cases hp3B : p ^ 3 ≤ B
        · simp only [C, hp3B, ↓reduceIte, Finset.mem_singleton] at hCn; rw [hCn]
          exact ⟨⟨by nlinarith [hc.1.two_le], hp3B⟩, by nlinarith [hc.1.two_le], fun r hr hd =>
            ((Nat.prime_dvd_prime_iff_eq hr hc.1).mp (hr.dvd_of_dvd_pow hd)).ge⟩
        · simp [C, hp3B] at hCn
  have hPM : Disjoint P M := Finset.disjoint_left.mpr fun _ hnP hnM => by
    obtain ⟨u, hu, hm⟩ := Finset.mem_biUnion.mp hnM; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hm
    exact Nat.not_prime_mul (Finset.mem_filter.mp hu).2.ne_one (Finset.mem_filter.mp hv).2.ne_one (Finset.mem_filter.mp hnP).2
  have hPMC : Disjoint (P ∪ M) C := Finset.disjoint_right.mpr fun _ hnC hnPM => by
    by_cases hp3B : p ^ 3 ≤ B
    · simp only [C, hp3B, ↓reduceIte, Finset.mem_singleton] at hnC; subst hnC
      rcases Finset.mem_union.mp hnPM with hP | hM
      · exact Nat.not_prime_mul hc.1.ne_one (show p * p ≠ 1 by nlinarith [hc.1.two_le])
          (by simpa only [show p ^ 3 = p * (p * p) by ring] using (Finset.mem_filter.mp hP).2)
      · obtain ⟨u, hu, hm⟩ := Finset.mem_biUnion.mp hM; obtain ⟨v, hv, heq⟩ := Finset.mem_image.mp hm
        have hup := (Finset.mem_filter.mp hu).2; have hvp := (Finset.mem_filter.mp hv).2
        have hueq : u = p := (Nat.prime_dvd_prime_iff_eq hup hc.1).mp (hup.dvd_of_dvd_pow (heq ▸ dvd_mul_right u v))
        have hveq : v = p := (Nat.prime_dvd_prime_iff_eq hvp hc.1).mp (hvp.dvd_of_dvd_pow (heq ▸ dvd_mul_left v u))
        rw [hueq, hveq] at heq; nlinarith [hc.1.two_le]
    · simp [C, hp3B] at hnC
  have hadd : S.card = P.card + semiprimeDebit p B + (if p ^ 3 ≤ B then 1 else 0) := by
    rw [hS, Finset.card_union_of_disjoint hPMC, Finset.card_union_of_disjoint hPM, hM, hC]
  exact ⟨hadd, by rw [hadd, Nat.add_right_comm, Nat.add_sub_cancel, Nat.add_sub_cancel]⟩

/-- **10. Exact Legendre Shell-Skip Law (`⌊√(pq)⌋ - p`, Corrected per `Saito v5`).** -/
theorem legendre_shell_skip_exact {p q : ℕ} (hc : ConsecutivePrimes p q) :
    (Even (q - p) → p * (p + (q - p)) = (p + (q - p) / 2) ^ 2 - ((q - p) / 2) ^ 2 ∧ p * q < (p + (q - p) / 2) ^ 2) ∧
    p ≤ Nat.sqrt (p * q) ∧ (Nat.sqrt (p * q)) ^ 2 < p * q ∧ p * q < (Nat.sqrt (p * q) + 1) ^ 2 ∧
    p * q ∈ shellIoc (Nat.sqrt (p * q)) ∧ (Finset.Ico p (Nat.sqrt (p * q))).card = Nat.sqrt (p * q) - p ∧
    (∀ k ∈ Finset.Ico p (Nat.sqrt (p * q)), ∀ x ∈ shellIoc k, roughFrom p x → x.Prime) := by
  set m := Nat.sqrt (p * q)
  have hnsq : m * m ≠ p * q := fun heq => by
    obtain ⟨t, ht⟩ := (hc.1.dvd_mul.mp (heq ▸ dvd_mul_right p q)).elim id id; rw [ht] at heq
    have hqeq : p * (t * t) = q := Nat.eq_of_mul_eq_mul_left hc.1.pos (by linear_combination heq)
    exact hc.2.2.1.ne ((Nat.prime_dvd_prime_iff_eq hc.1 hc.2.1).mp (hqeq ▸ dvd_mul_right p (t * t)))
  have hmlt : m ^ 2 < p * q := by simpa only [pow_two] using lt_of_le_of_ne (Nat.sqrt_le (p * q)) hnsq
  have hmhi : p * q < (m + 1) ^ 2 := by simpa only [pow_two] using Nat.lt_succ_sqrt (p * q)
  refine ⟨fun ⟨h, hh⟩ => ?_, Nat.le_sqrt.mpr (Nat.mul_le_mul_left p hc.2.2.1.le), hmlt, hmhi,
    Finset.mem_Ioc.mpr ⟨by simpa only [pow_two] using hmlt, Nat.le_sub_one_of_lt (by simpa only [pow_two] using hmhi)⟩,
    Nat.card_Ico p m, fun k hk x hx hr => ?_⟩
  · have hdiv : (q - p) / 2 = h := by rw [hh, show h + h = 2 * h by ring, Nat.mul_div_cancel_left h (by norm_num)]
    have hqeq : p + (q - p) = q := Nat.add_sub_cancel' hc.2.2.1.le
    have hhpos : 1 ≤ h := by have := Nat.sub_pos_of_lt hc.2.2.1; linarith
    have hadd : p * q + h ^ 2 = (p + h) ^ 2 := by rw [show q = p + 2 * h by linarith]; ring
    rw [hdiv]; exact ⟨by rw [hqeq]; exact Nat.eq_sub_of_add_eq hadd, by nlinarith⟩
  · obtain ⟨hpk, hkm⟩ := Finset.mem_Ico.mp hk; obtain ⟨hxlo, hxhi⟩ := Finset.mem_Ioc.mp hx
    have hxlt : x < p * q := lt_of_lt_of_le (lt_of_le_of_lt hxhi
      (Nat.sub_lt (Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos k)) Nat.one_pos))
      ((Nat.mul_le_mul (Nat.succ_le_of_lt hkm) (Nat.succ_le_of_lt hkm)).trans (by simpa only [pow_two] using hmlt.le))
    exact prime_pronic_exact_cutoff hc hr hxlt (ne_of_gt
      ((by simpa only [pow_two] using Nat.mul_le_mul hpk hpk : p ^ 2 ≤ k * k).trans_lt hxlo))
/-- **11. Verified Shell-Skip Witnesses:** `0`-skip for twin primes `q = p + 2`, & `1`-skip for `(7, 11)`. -/
theorem legendre_shell_skip_witnesses :
    (∀ p : ℕ, 2 ≤ p → p * (p + 2) = (p + 1) ^ 2 - 1 ∧ Nat.sqrt (p * (p + 2)) = p ∧ Nat.sqrt (p * (p + 2)) - p = 0) ∧
    (ConsecutivePrimes 7 11 ∧ Nat.sqrt (7 * 11) = 8 ∧ Nat.sqrt (7 * 11) - 7 = 1 ∧ 7 * 11 ∈ shellIoc 8) := by
  have h8 : Nat.sqrt (7 * 11) = 8 := le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))
  refine ⟨fun p _ => ?_, ?_, h8, by rw [h8], Finset.mem_Ioc.mpr (by norm_num)⟩
  · have hs : Nat.sqrt (p * (p + 2)) = p := le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr (by nlinarith))) (Nat.le_sqrt.mpr (by nlinarith))
    exact ⟨Nat.eq_sub_of_add_eq (by ring), hs, by rw [hs, Nat.sub_self]⟩
  · refine ⟨by norm_num, by norm_num, by norm_num, fun r hr h7 => ?_⟩
    by_contra hlt; have hr10 : r ≤ 10 := Nat.le_of_lt_succ (lt_of_not_ge hlt)
    have h8r : r ≠ 8 := fun h => by rw [h] at hr; norm_num at hr
    have h9r : r ≠ 9 := fun h => by rw [h] at hr; norm_num at hr
    have h10r : r ≠ 10 := fun h => by rw [h] at hr; norm_num at hr
    exact h10r (le_antisymm hr10 (Nat.succ_le_of_lt (lt_of_le_of_ne (Nat.succ_le_of_lt
      (lt_of_le_of_ne (Nat.succ_le_of_lt h7) h8r.symm)) h9r.symm)))
/-- **12. Fourth-Root `b < P^2` Cofactor Saturation Lemma (`Saito v5` `GAP-L1`).** -/
theorem fourthRoot_sqCofactor_lt_sq (V P u b : ℕ) (hV : V < P ^ 4) (hPu : P ≤ u) (hle : u ^ 2 * b ≤ V) : b < P ^ 2 :=
  Nat.lt_of_mul_lt_mul_left (show P ^ 2 * b < P ^ 2 * P ^ 2 from
    ((Nat.mul_le_mul_right b (Nat.pow_le_pow_left hPu 2)).trans hle).trans_lt (by simpa only [show P ^ 4 = P ^ 2 * P ^ 2 by ring] using hV))
/-- **13. Fourth-Root Exact Mixed-Triprime Head-Clear Readout (`Saito v5` `GAP-L1`).** -/
theorem fourthRoot_mixedTriprime_headClear_iff_prime {V P u b : ℕ}
    (hV : V < P ^ 4) (hu : u.Prime) (hPu : P ≤ u) (hle : u ^ 2 * b ≤ V) (hb2 : 2 ≤ b) (hne : b ≠ u) :
    (∀ P' x : ℕ, roughFrom P' x → x < P' ^ 2 → x.Prime) ∧
    (roughFrom P b ↔ b.Prime ∧ P ≤ b ∧ bigOmega (u ^ 2 * b) = 3 ∧ omega5UP (u ^ 2 * b) = 2) := by
  have hpr : ∀ P' x : ℕ, roughFrom P' x → x < P' ^ 2 → x.Prime := fun P' x hrx hxlt => by
    by_contra hcomp
    exact not_le_of_gt hxlt ((Nat.pow_le_pow_left (hrx.2 x.minFac (Nat.minFac_prime (by linarith [hrx.1])) (Nat.minFac_dvd x)) 2).trans
      (by simpa only [pow_two] using Nat.minFac_sq_le_self (by linarith [hrx.1]) hcomp))
  refine ⟨hpr, fun hrb => ?_, fun ⟨hb_pr, hPb, _, _⟩ => ⟨hb2, fun r hr hd => (Nat.prime_dvd_prime_iff_eq hr hb_pr).mp hd ▸ hPb⟩⟩
  have hb_pr : b.Prime := hpr P b hrb (fourthRoot_sqCofactor_lt_sq V P u b hV hPu hle)
  have hΩ : bigOmega (u ^ 2 * b) = 3 := by
    rw [show u ^ 2 * b = u * (u * b) by ring, bigOmega_mul_prime_gpf hu (Nat.mul_pos hu.pos hb_pr.pos),
      bigOmega_mul_prime_gpf hu hb_pr.pos, bigOmega_prime_eq_one hb_pr]
  have hsupp : primeDivisorSupport (u ^ 2 * b) = {u, b} := by
    ext r; rw [mem_primeDivisorSupport_iff (by nlinarith [hu.pos, hb_pr.pos]), Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hr, hd⟩ => (hr.dvd_mul.mp hd).elim
        (fun h => Or.inl ((Nat.prime_dvd_prime_iff_eq hr hu).mp (hr.dvd_of_dvd_pow h)))
        (fun h => Or.inr ((Nat.prime_dvd_prime_iff_eq hr hb_pr).mp h)),
      fun h => h.elim (by rintro rfl; exact ⟨hu, dvd_mul_of_dvd_left (dvd_pow_self r (by norm_num)) b⟩)
        (by rintro rfl; exact ⟨hb_pr, dvd_mul_left r (u ^ 2)⟩)⟩
  exact ⟨hb_pr, hrb.2 b hb_pr (dvd_refl b), hΩ, by change (primeDivisorSupport (u ^ 2 * b)).card = 2; rw [hsupp, Finset.card_pair hne.symm]⟩
/-- **14. Split-Prime `s * t - 1` `PrimeEX` Prefix Cutoff Theorem (`Saito v5`).** -/
theorem splitPrimeEx_prefix_exact_cutoff {χ : ℕ → ℤ} {s t n : ℕ}
    (hs : ConsecutiveSplitPrimes χ s t) (hn2 : 2 ≤ n) (hlt : n < s * t)
    (hsplit : ∀ r : ℕ, r.Prime → r ∣ n → s ≤ r ∧ χ r = 1) :
    (((n.Prime ∧ χ n = 1) ∨ ∃ k : ℕ, 2 ≤ k ∧ n = s ^ k) ∧ omega5UP n = 1 ∧ pureDiscretePrimeExEpstein χ n = 2) ∧
    (n < s ^ 3 → n ≠ s ^ 2 → n.Prime ∧ χ n = 1) ∧ (t ≤ s ^ 2 → n ≠ s ^ 2 → n.Prime ∧ χ n = 1) := by
  have hdich : (n.Prime ∧ χ n = 1) ∨ ∃ k : ℕ, 2 ≤ k ∧ n = s ^ k := by
    by_cases hpr : n.Prime
    · exact Or.inl ⟨hpr, (hsplit n hpr (dvd_refl n)).2⟩
    · have hall : ∀ r ∈ n.primeFactorsList, r = s := fun r hrm => by
        have hpr_r := Nat.prime_of_mem_primeFactorsList hrm; have hdvd_r := Nat.dvd_of_mem_primeFactorsList hrm
        obtain ⟨hsr, hχr⟩ := hsplit r hpr_r hdvd_r
        rcases eq_or_lt_of_le hsr with rfl | hgt
        · rfl
        · obtain ⟨m, rfl⟩ := hdvd_r
          have hm2 : 2 ≤ m := Nat.succ_le_of_lt (lt_of_le_of_ne (Nat.pos_of_ne_zero fun z => by rw [z, mul_zero] at hn2; linarith)
            fun h1 : 1 = m => hpr (by rw [← h1, mul_one]; exact hpr_r))
          have hsm : s ≤ m := (hsplit m.minFac (Nat.minFac_prime (by linarith))
            (dvd_trans (Nat.minFac_dvd m) (dvd_mul_left m r))).1.trans (Nat.minFac_le (by linarith))
          exact False.elim (not_le_of_gt hlt ((Nat.mul_le_mul hsm (hs.2.2.2.2.2 r hpr_r hχr hgt)).trans_eq (mul_comm m r)))
      refine Or.inr ⟨n.primeFactorsList.length, primeFactorsList_length_ge_two hn2 hpr, ?_⟩
      rw [← list_prod_eq_pow_of_all_eq _ hall, Nat.prod_primeFactorsList (by linarith)]
  have hunit : omega5UP n = 1 ∧ pureDiscretePrimeExEpstein χ n = 2 := by
    rcases hdich with ⟨hpr, hχn⟩ | ⟨k, hk2, rfl⟩
    · have hs1 : primeDivisorSupport n = {n} := by simpa only [pow_one] using primeDivisorSupport_prime_pow hpr le_rfl
      exact ⟨by change (primeDivisorSupport n).card = 1; rw [hs1, Finset.card_singleton],
        by unfold pureDiscretePrimeExEpstein; rw [hs1, Finset.prod_singleton, hχn]; norm_num⟩
    · have hsk := primeDivisorSupport_prime_pow hs.1 (by linarith : 1 ≤ k)
      exact ⟨by change (primeDivisorSupport (s ^ k)).card = 1; rw [hsk, Finset.card_singleton],
        by unfold pureDiscretePrimeExEpstein; rw [hsk, Finset.prod_singleton, hs.2.2.2.1]; norm_num⟩
  have hcube : n < s ^ 3 → n ≠ s ^ 2 → n.Prime ∧ χ n = 1 := fun hlt3 hne2 =>
    hdich.elim id fun ⟨k, hk2, heq⟩ => False.elim (not_le_of_gt hlt3 (heq ▸ Nat.pow_le_pow_right hs.1.pos
      (Nat.succ_le_of_lt (lt_of_le_of_ne hk2 fun h => hne2 (by rw [heq, h])))))
  exact ⟨⟨hdich, hunit⟩, hcube, fun htsq hne2 =>
    hcube (hlt.trans_le (by rw [show s ^ 3 = s * s ^ 2 by ring]; exact Nat.mul_le_mul_left s htsq)) hne2⟩

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.PrimePronicAndCubicPronicExactSpeciesCutoffBridge

module

public import Goldbach.Research.PairedContinuation.FourthRootGeodeFacesAndRankTwoSpeciesBridge
public import Goldbach.Research.PairedContinuation.TelescopedLegendreShellAndWallisChebyshevBridge
public import Mathlib.Data.Nat.Squarefree

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.PhaseSixUniversalOmegaIndexAndWallisLiftBridge
set_option autoImplicit false
open scoped BigOperators
open ExactFlickerTheorem.Topologies.Domains.ExactExponentDomains_PrimeEx (bigOmega smallOmega repeatIndexDelta
  primeDivisorSupport mem_primeDivisorSupport_iff eDepthExec eDepthExec_spec repeatIndexDelta_eq_zero_iff_all_exp_one)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.FourthRootGeodeFacesAndRankTwoSpeciesBridge
  (actualProperSources mem_actualProperSources_iff)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.TelescopedLegendreShellAndWallisChebyshevBridge
  (upper large_factor_cofactor_le unique_late_prime distinctPrimeCount primeMultiplicityCount primorialIdx
   primorialIdx_zero primorialIdx_values primeMultiplicityCount_eq_sum_factorization
   distinctPrimeCount_le_primeMultiplicityCount first_incidence_twoD_index_bound
   first_incidence_twoD_index_attained prod_primeFactors_le_self erdos_upper_third_zero_valuation_gap)

@[expose] public section

/-!
# `30-M1b` — Phase 6 Shell Dichotomy, Universal `(ω, Ω)` Index, `16^n` Wallis Pincer & Chebyshev Legs
Pure discrete `ℕ` bridge (`LAW-4`/`LAW-5`, zero analytic imports): shell dichotomy & `actualProperSources (d*q) = d.primeFactors`;
native `(ω, Ω)` bridge, `Ω - ω = 0 ↔ Squarefree`, universal `d_min(ω, Ω) = 2^(Ω - ω) * P_ω#` + `17*19*23*29*31 = 6,678,671`;
two-sided `16^n` Wallis pincer (`n ≥ 1`); `(n, 2n]` prime-product divisibility & `n ≥ 3` upper-third zero-valuation vs `n = 2, p = 2`.
-/

-- SECTION 1: SHELL COMPOSITE DICHOTOMY & NATIVE SQUARE-ONSET PROPER-SOURCE EQUALITY
def phaseSixShellUpper (N : ℕ) : ℕ := N * N + 2 * N
def phaseSixSmooth (N d : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ d → p ≤ N
theorem phaseSix_shell_below_next_square {N m : ℕ} (hm : m ≤ phaseSixShellUpper N) : m < (N + 1) * (N + 1) := by
  unfold phaseSixShellUpper at hm; nlinarith
theorem phaseSix_small_is_smooth {N d : ℕ} (hpos : 0 < d) (hd : d ≤ N) : phaseSixSmooth N d :=
  fun _ _ pd => (Nat.le_of_dvd hpos pd).trans hd
/-- Composite shell dichotomy on `(N^2, N^2 + 2*N]`: `N`-smooth or unique `m = d * q` (`2 ≤ d ≤ N < q` prime). -/
theorem phaseSix_composite_shell_dichotomy {N m : ℕ}
    (hlower : N * N < m) (hupper : m ≤ phaseSixShellUpper N) (notprime : ¬ m.Prime) :
    phaseSixSmooth N m ∨ ∃! pair : ℕ × ℕ, 2 ≤ pair.1 ∧ pair.1 ≤ N ∧ pair.2.Prime ∧ N < pair.2 ∧
      phaseSixSmooth N pair.1 ∧ m = pair.1 * pair.2 := by
  by_cases hex : ∃ q : ℕ, q.Prime ∧ q ∣ m ∧ N < q
  · right; obtain ⟨q, pq, ⟨d, hd⟩, hqN⟩ := hex
    have hmpos : 0 < m := lt_of_le_of_lt (Nat.zero_le _) hlower
    have hdq : d * q ≤ upper N := by change m ≤ upper N at hupper; rw [Nat.mul_comm, ← hd]; exact hupper
    have hdN : d ≤ N := large_factor_cofactor_le hqN hdq
    have hdpos : 0 < d := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hd; exact Nat.ne_of_gt hmpos hd
    have hd2 : 2 ≤ d := by
      by_contra hlt
      have hd1 : d = 1 := le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_ge hlt)) hdpos
      rw [hd1, mul_one] at hd; exact notprime (by rw [hd]; exact pq)
    refine ⟨(d, q), ⟨hd2, hdN, pq, hqN, phaseSix_small_is_smooth hdpos hdN, by rw [hd, mul_comm]⟩, ?_⟩
    rintro ⟨d', q'⟩ ⟨_, _, pq', hqN', _, hm'⟩
    have hqeq : q = q' := unique_late_prime hmpos hupper pq pq' hqN hqN' ⟨d, hd⟩ ⟨d', by rw [hm', mul_comm]⟩
    have hdeq : d = d' := Nat.eq_of_mul_eq_mul_right pq.pos (by rw [mul_comm d q, ← hd, hm', hqeq])
    exact Prod.ext hdeq.symm hqeq.symm
  · exact Or.inl fun p pp pm => Nat.le_of_not_lt fun hlt => hex ⟨p, pp, pm, hlt⟩
theorem phaseSix_composite_shell_dichotomy_disjoint {N m : ℕ} (hs : phaseSixSmooth N m) :
    ¬ ∃ d q : ℕ, q.Prime ∧ N < q ∧ m = d * q := by
  rintro ⟨d, q, pq, hqN, rfl⟩; exact Nat.not_lt_of_ge (hs q pq (dvd_mul_left q d)) hqN
/-- Native square-onset proper-source equality `actualProperSources (d * q) = d.primeFactors`. -/
theorem phaseSix_proper_sources_large_cofactor {N d q : ℕ}
    (hd : 2 ≤ d) (hdN : d ≤ N) (pq : q.Prime) (hq : N < q) (hlower : N * N < d * q) :
    actualProperSources (d * q) = d.primeFactors := by
  ext p; have hdpos : 0 < d := lt_of_lt_of_le (by norm_num) hd
  rw [mem_actualProperSources_iff (Nat.mul_pos hdpos pq.pos), Nat.mem_primeFactors]
  refine ⟨fun ⟨pp, ps, pdiv⟩ => (pp.dvd_mul.mp pdiv).elim (fun h => ⟨pp, h, Nat.ne_of_gt hdpos⟩) fun hit => ?_,
    fun ⟨pp, pd, _⟩ => let pN := (Nat.le_of_dvd hdpos pd).trans hdN
      ⟨pp, le_trans (Nat.mul_le_mul pN pN) (Nat.le_of_lt hlower), dvd_mul_of_dvd_left pd q⟩⟩
  have peq : p = q := (Nat.prime_dvd_prime_iff_eq pp pq).mp hit
  have qsq : q * q ≤ d * q := by rw [peq] at ps; exact ps
  exact False.elim (Nat.not_lt_of_ge ((Nat.le_of_mul_le_mul_right qsq pq.pos).trans hdN) hq)
theorem phaseSix_proper_sources_rank_transfer {N d q : ℕ}
    (hd : 2 ≤ d) (hdN : d ≤ N) (pq : q.Prime) (hq : N < q) (hlower : N * N < d * q) :
    (actualProperSources (d * q)).card = d.primeFactors.card := by
  rw [phaseSix_proper_sources_large_cofactor hd hdN pq hq hlower]

-- SECTION 2: NATIVE `(ω, Ω)` BRIDGE, EXCESS `= 0 ↔ Squarefree`, UNIVERSAL `d_min` & `6,678,671`
theorem phaseSix_primeDivisorSupport_eq_primeFactors {d : ℕ} (hd : 1 ≤ d) :
    primeDivisorSupport d = d.primeFactors := by
  ext p; rw [mem_primeDivisorSupport_iff hd, Nat.mem_primeFactors]
  exact ⟨fun ⟨hp, h⟩ => ⟨hp, h, Nat.ne_of_gt hd⟩, fun ⟨hp, h, _⟩ => ⟨hp, h⟩⟩
theorem phaseSix_eDepthExec_eq_factorization {d p : ℕ} (hd : 1 ≤ d) (hp : p.Prime) :
    eDepthExec d p = d.factorization p := by
  obtain ⟨hdvd, hndvd⟩ := eDepthExec_spec hd hp.two_le
  have hle := (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt hd)).mp hdvd
  have hnot : ¬ (eDepthExec d p + 1 ≤ d.factorization p) :=
    fun h => hndvd ((hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt hd)).mpr h)
  exact le_antisymm hle (Nat.le_of_lt_succ (Nat.lt_of_not_ge hnot))
theorem phaseSix_smallOmega_eq_distinctPrimeCount {d : ℕ} (hd : 1 ≤ d) : smallOmega d = distinctPrimeCount d := by
  unfold smallOmega distinctPrimeCount; rw [phaseSix_primeDivisorSupport_eq_primeFactors hd]
theorem phaseSix_bigOmega_eq_primeMultiplicityCount {d : ℕ} (hd : 1 ≤ d) : bigOmega d = primeMultiplicityCount d := by
  rw [primeMultiplicityCount_eq_sum_factorization, bigOmega, phaseSix_primeDivisorSupport_eq_primeFactors hd]
  exact Finset.sum_congr rfl fun p hp => phaseSix_eDepthExec_eq_factorization hd (Nat.prime_of_mem_primeFactors hp)
theorem phaseSix_smallOmega_le_bigOmega {d : ℕ} (hd : 1 ≤ d) :
    smallOmega d ≤ bigOmega d ∧ smallOmega d + repeatIndexDelta d = bigOmega d := by
  have hle : smallOmega d ≤ bigOmega d := by
    rw [phaseSix_smallOmega_eq_distinctPrimeCount hd, phaseSix_bigOmega_eq_primeMultiplicityCount hd]
    exact distinctPrimeCount_le_primeMultiplicityCount d
  exact ⟨hle, by rw [repeatIndexDelta, add_comm, Nat.sub_add_cancel hle]⟩
/-- Multiplicity excess `Ω(d) - ω(d)` vanishes for `d ≥ 1` iff `d` is squarefree. -/
theorem phaseSix_repeatIndexDelta_eq_zero_iff_squarefree {d : ℕ} (hd : 1 ≤ d) :
    repeatIndexDelta d = 0 ↔ Squarefree d := by
  rw [repeatIndexDelta_eq_zero_iff_all_exp_one hd, Nat.squarefree_iff_prime_squarefree]
  refine ⟨fun hall p hp hpp => ?_, fun hsq p hp_mem => ?_⟩
  · have hp_mem := (mem_primeDivisorSupport_iff hd).mpr ⟨hp, dvd_trans (dvd_mul_left p p) hpp⟩
    have hnd := (eDepthExec_spec hd hp.two_le).2; have hsq : p ^ (1 + 1) = p * p := (by ring)
    rw [hall p hp_mem, hsq] at hnd; exact hnd hpp
  · obtain ⟨hp, hpd⟩ := (mem_primeDivisorSupport_iff hd).mp hp_mem
    obtain ⟨hdvd, hndvd⟩ := eDepthExec_spec hd hp.two_le
    have hge1 : 1 ≤ eDepthExec d p := by
      by_contra h0; rw [Nat.eq_zero_of_not_pos h0, zero_add, pow_one] at hndvd; exact hndvd hpd
    have hle1 : eDepthExec d p ≤ 1 := by
      by_contra hgt; have hsqeq : p ^ 2 = p * p := (by ring)
      exact hsq p hp (by rw [← hsqeq]; exact dvd_trans (pow_dvd_pow p (Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt))) hdvd)
    exact le_antisymm hle1 hge1
/-- Universal 2D `(ω, Ω)` first-incidence minimum `d_min(ω, Ω) = 2 ^ (Ω - ω) * P_ω#`. -/
noncomputable def phaseSixFirstIncidenceMin (ω Ω : ℕ) : ℕ := 2 ^ (Ω - ω) * primorialIdx ω
theorem phaseSix_universal_first_incidence_min {d : ℕ} (hd : 1 ≤ d) :
    phaseSixFirstIncidenceMin (smallOmega d) (bigOmega d) ≤ d := by
  unfold phaseSixFirstIncidenceMin
  rw [phaseSix_smallOmega_eq_distinctPrimeCount hd, phaseSix_bigOmega_eq_primeMultiplicityCount hd]
  exact first_incidence_twoD_index_bound (Nat.ne_of_gt hd)
theorem phaseSix_universal_first_incidence_exact {ω Ω : ℕ} (hω : 1 ≤ ω) (hΩ : ω ≤ Ω) :
    let d := phaseSixFirstIncidenceMin ω Ω
    1 ≤ d ∧ smallOmega d = ω ∧ bigOmega d = Ω ∧ repeatIndexDelta d = Ω - ω ∧
      (∀ m : ℕ, 1 ≤ m → smallOmega m = ω → bigOmega m = Ω → d ≤ m) := by
  dsimp only; have hatt := first_incidence_twoD_index_attained hω hΩ; dsimp only at hatt
  have hd1 : 1 ≤ phaseSixFirstIncidenceMin ω Ω := Nat.pos_of_ne_zero hatt.1
  have hsm : smallOmega (phaseSixFirstIncidenceMin ω Ω) = ω :=
    (phaseSix_smallOmega_eq_distinctPrimeCount hd1).trans hatt.2.1
  have hbg : bigOmega (phaseSixFirstIncidenceMin ω Ω) = Ω :=
    (phaseSix_bigOmega_eq_primeMultiplicityCount hd1).trans hatt.2.2
  exact ⟨hd1, hsm, hbg, by unfold repeatIndexDelta; rw [hbg, hsm],
    fun m hm hmw hmW => by rw [← hmw, ← hmW]; exact phaseSix_universal_first_incidence_min hm⟩
private theorem first_incidence_witness {ω Ω d : ℕ} (hω : 1 ≤ ω) (hΩ : ω ≤ Ω)
    (heq : phaseSixFirstIncidenceMin ω Ω = d) :
    phaseSixFirstIncidenceMin ω Ω = d ∧ smallOmega d = ω ∧ bigOmega d = Ω := by
  have h := phaseSix_universal_first_incidence_exact hω hΩ; dsimp only at h; rw [heq] at h; exact ⟨heq, h.2.1, h.2.2.1⟩
/-- Explicit equality witnesses for `d_min(ω, Ω)` across `(0,0)` through `(4,4)`. -/
theorem phaseSix_first_incidence_explicit_witnesses :
    (phaseSixFirstIncidenceMin 0 0 = 1 ∧ smallOmega 1 = 0 ∧ bigOmega 1 = 0) ∧
    (phaseSixFirstIncidenceMin 1 1 = 2 ∧ smallOmega 2 = 1 ∧ bigOmega 2 = 1) ∧
    (phaseSixFirstIncidenceMin 1 2 = 4 ∧ smallOmega 4 = 1 ∧ bigOmega 4 = 2) ∧
    (phaseSixFirstIncidenceMin 2 2 = 6 ∧ smallOmega 6 = 2 ∧ bigOmega 6 = 2) ∧
    (phaseSixFirstIncidenceMin 2 3 = 12 ∧ smallOmega 12 = 2 ∧ bigOmega 12 = 3) ∧
    (phaseSixFirstIncidenceMin 3 3 = 30 ∧ smallOmega 30 = 3 ∧ bigOmega 30 = 3) ∧
    (phaseSixFirstIncidenceMin 3 4 = 60 ∧ smallOmega 60 = 3 ∧ bigOmega 60 = 4) ∧
    (phaseSixFirstIncidenceMin 4 4 = 210 ∧ smallOmega 210 = 4 ∧ bigOmega 210 = 4) := by
  obtain ⟨_, h1, h2, h3, h4⟩ := primorialIdx_values
  exact ⟨⟨by unfold phaseSixFirstIncidenceMin; rw [primorialIdx_zero]; norm_num,
      by rw [phaseSix_smallOmega_eq_distinctPrimeCount le_rfl]; unfold distinctPrimeCount; rw [Nat.primeFactors_one, Finset.card_empty],
      by rw [phaseSix_bigOmega_eq_primeMultiplicityCount le_rfl]; unfold primeMultiplicityCount; rw [Nat.primeFactorsList_one, List.length_nil]⟩,
    first_incidence_witness (ω := 1) (Ω := 1) (by norm_num) (by norm_num) (by unfold phaseSixFirstIncidenceMin; rw [h1]; norm_num),
    first_incidence_witness (ω := 1) (Ω := 2) (by norm_num) (by norm_num) (by unfold phaseSixFirstIncidenceMin; rw [h1]; norm_num),
    first_incidence_witness (ω := 2) (Ω := 2) (by norm_num) (by norm_num) (by unfold phaseSixFirstIncidenceMin; rw [h2]; norm_num),
    first_incidence_witness (ω := 2) (Ω := 3) (by norm_num) (by norm_num) (by unfold phaseSixFirstIncidenceMin; rw [h2]; norm_num),
    first_incidence_witness (ω := 3) (Ω := 3) (by norm_num) (by norm_num) (by unfold phaseSixFirstIncidenceMin; rw [h3]; norm_num),
    first_incidence_witness (ω := 3) (Ω := 4) (by norm_num) (by norm_num) (by unfold phaseSixFirstIncidenceMin; rw [h3]; norm_num),
    first_incidence_witness (ω := 4) (Ω := 4) (by norm_num) (by norm_num) (by unfold phaseSixFirstIncidenceMin; rw [h4]; norm_num)⟩
private theorem not_prime_gap_nil (a : ℕ) : ∀ x : ℕ, a < x → x < a + 1 → ¬ x.Prime :=
  fun _ h1 h2 => False.elim (Nat.not_lt_of_ge (Nat.succ_le_of_lt h1) h2)
private theorem not_prime_gap_cons {a b : ℕ} (hb : ¬ b.Prime)
    (h : ∀ x : ℕ, a < x → x < b → ¬ x.Prime) : ∀ x : ℕ, a < x → x < b + 1 → ¬ x.Prime :=
  fun x h1 h2 => (eq_or_lt_of_le (Nat.le_of_lt_succ h2)).elim (fun heq => by rw [heq]; exact hb) (h x h1)
private theorem next_prime_ge {a b p : ℕ} (hp : p.Prime) (ha : a < p)
    (h : ∀ x : ℕ, a < x → x < b → ¬ x.Prime) : b ≤ p := Nat.le_of_not_lt fun hlt => h p ha hlt hp
private theorem peel_min_prime {S : Finset ℕ} {k a : ℕ}
    (hcard : S.card = k + 1) (hS : ∀ p ∈ S, p.Prime ∧ a < p) :
    ∃ p : ℕ, p.Prime ∧ a < p ∧ (S.erase p).card = k ∧
      (∀ q ∈ S.erase p, q.Prime ∧ p < q) ∧ ∏ q ∈ S, q = p * ∏ q ∈ S.erase p, q := by
  have hne : S.Nonempty := Finset.card_pos.mp (by rw [hcard]; exact Nat.succ_pos k)
  set p := S.min' hne; have hp : p ∈ S := Finset.min'_mem S hne
  exact ⟨p, (hS p hp).1, (hS p hp).2, by rw [Finset.card_erase_of_mem hp, hcard, Nat.add_sub_cancel],
    fun q hq => ⟨(hS q (Finset.mem_erase.mp hq).2).1,
      lt_of_le_of_ne (Finset.min'_le S q (Finset.mem_erase.mp hq).2) (Finset.mem_erase.mp hq).1.symm⟩,
    (Finset.mul_prod_erase S (fun x => x) hp).symm⟩
/-- Exact five-prime `13#`-wheel-cleared witness `17 * 19 * 23 * 29 * 31 = 6,678,671` and minimality. -/
theorem phaseSix_five_prime_witness_6678671 :
    17 * 19 * 23 * 29 * 31 = 6678671 ∧
    (Nat.Prime 17 ∧ Nat.Prime 19 ∧ Nat.Prime 23 ∧ Nat.Prime 29 ∧ Nat.Prime 31) ∧
    smallOmega 6678671 = 5 ∧ bigOmega 6678671 = 5 ∧ repeatIndexDelta 6678671 = 0 ∧ Squarefree 6678671 ∧
    (∀ p : ℕ, p.Prime → p ∣ 6678671 → 13 < p) ∧
    (∀ d : ℕ, 1 ≤ d → (∀ p : ℕ, p.Prime → p ∣ d → 13 < p) → 5 ≤ smallOmega d → 6678671 ≤ d) := by
  have h17 : Nat.Prime 17 := (by norm_num); have h19 : Nat.Prime 19 := (by norm_num)
  have h23 : Nat.Prime 23 := (by norm_num); have h29 : Nat.Prime 29 := (by norm_num)
  have h31 : Nat.Prime 31 := (by norm_num); have heq : (6678671 : ℕ) = 17 * (19 * (23 * (29 * 31))) := (by norm_num)
  have hpf : (6678671 : ℕ).primeFactors = {17, 19, 23, 29, 31} := by
    rw [heq, Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_mul (by norm_num) (by norm_num),
      h17.primeFactors, h19.primeFactors, h23.primeFactors, h29.primeFactors, h31.primeFactors]
    ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  have hsm : smallOmega 6678671 = 5 := by
    rw [phaseSix_smallOmega_eq_distinctPrimeCount (d := 6678671) (by norm_num)]; unfold distinctPrimeCount
    rw [hpf, Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
      Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
  have hbg : bigOmega 6678671 = 5 := by
    rw [phaseSix_bigOmega_eq_primeMultiplicityCount (d := 6678671) (by norm_num)]; unfold primeMultiplicityCount
    have hmul_len : ∀ {a b : ℕ}, a ≠ 0 → b ≠ 0 → (a * b).primeFactorsList.length = a.primeFactorsList.length + b.primeFactorsList.length :=
      fun ha hb => by rw [(Nat.perm_primeFactorsList_mul ha hb).length_eq, List.length_append]
    rw [heq, hmul_len (a := 17) (b := 19 * (23 * (29 * 31))) (by norm_num) (by norm_num),
      hmul_len (a := 19) (b := 23 * (29 * 31)) (by norm_num) (by norm_num),
      hmul_len (a := 23) (b := 29 * 31) (by norm_num) (by norm_num),
      hmul_len (a := 29) (b := 31) (by norm_num) (by norm_num),
      Nat.primeFactorsList_prime h17, Nat.primeFactorsList_prime h19, Nat.primeFactorsList_prime h23,
      Nat.primeFactorsList_prime h29, Nat.primeFactorsList_prime h31]
    rfl
  have hdel : repeatIndexDelta 6678671 = 0 := by
    have hdef : ∀ n : ℕ, repeatIndexDelta n = bigOmega n - smallOmega n := fun _ => rfl
    rw [hdef 6678671, hbg, hsm]
  have hgt13 : ∀ p : ℕ, p.Prime → p ∣ 6678671 → 13 < p := fun p hp hpd => by
    have hm : p ∈ ({17, 19, 23, 29, 31} : Finset ℕ) := by rw [← hpf]; exact Nat.mem_primeFactors.mpr ⟨hp, hpd, by norm_num⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with rfl | rfl | rfl | rfl | rfl <;> norm_num
  refine ⟨by norm_num, ⟨h17, h19, h23, h29, h31⟩, hsm, hbg, hdel,
    (phaseSix_repeatIndexDelta_eq_zero_iff_squarefree (d := 6678671) (by norm_num)).mp hdel, hgt13, fun d hd hclear h5 => ?_⟩
  rw [phaseSix_smallOmega_eq_distinctPrimeCount hd] at h5; obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq h5
  obtain ⟨p1, hp1, h1gt, hc1, hT1, heq1⟩ := peel_min_prime hTcard
    (fun p hp => let hm := Nat.mem_primeFactors.mp (hTsub hp); ⟨hm.1, hclear p hm.1 hm.2.1⟩)
  have h1 : 17 ≤ p1 := next_prime_ge hp1 h1gt (not_prime_gap_cons (b := 16) (by norm_num)
    (not_prime_gap_cons (b := 15) (by norm_num) (not_prime_gap_cons (b := 14) (by norm_num) (not_prime_gap_nil 13))))
  obtain ⟨p2, hp2, h2gt, hc2, hT2, heq2⟩ := peel_min_prime hc1 hT1
  have h2 : 19 ≤ p2 := next_prime_ge hp2 (lt_of_le_of_lt h1 h2gt) (not_prime_gap_cons (b := 18) (by norm_num) (not_prime_gap_nil 17))
  obtain ⟨p3, hp3, h3gt, hc3, hT3, heq3⟩ := peel_min_prime hc2 hT2
  have h3 : 23 ≤ p3 := next_prime_ge hp3 (lt_of_le_of_lt h2 h3gt) (not_prime_gap_cons (b := 22) (by norm_num)
    (not_prime_gap_cons (b := 21) (by norm_num) (not_prime_gap_cons (b := 20) (by norm_num) (not_prime_gap_nil 19))))
  obtain ⟨p4, hp4, h4gt, hc4, hT4, heq4⟩ := peel_min_prime hc3 hT3
  have h4 : 29 ≤ p4 := next_prime_ge hp4 (lt_of_le_of_lt h3 h4gt) (not_prime_gap_cons (b := 28) (by norm_num)
    (not_prime_gap_cons (b := 27) (by norm_num) (not_prime_gap_cons (b := 26) (by norm_num)
      (not_prime_gap_cons (b := 25) (by norm_num) (not_prime_gap_cons (b := 24) (by norm_num) (not_prime_gap_nil 23))))))
  obtain ⟨p5, hp5, h5gt, hc5, _, heq5⟩ := peel_min_prime hc4 hT4
  have h5le : 31 ≤ p5 := next_prime_ge hp5 (lt_of_le_of_lt h4 h5gt) (not_prime_gap_cons (b := 30) (by norm_num) (not_prime_gap_nil 29))
  have hTprod : 6678671 ≤ ∏ p ∈ T, p := by
    rw [heq1, heq2, heq3, heq4, heq5, Finset.card_eq_zero.mp hc5, Finset.prod_empty, mul_one]
    exact le_trans (by norm_num : 6678671 ≤ 17 * (19 * (23 * (29 * 31))))
      (Nat.mul_le_mul h1 (Nat.mul_le_mul h2 (Nat.mul_le_mul h3 (Nat.mul_le_mul h4 h5le))))
  exact hTprod.trans ((Finset.prod_le_prod_of_subset_of_one_le hTsub fun _ hp _ =>
    (Nat.prime_of_mem_primeFactors hp).pos).trans (prod_primeFactors_le_self (Nat.ne_of_gt hd)))

-- SECTION 3: PURE-ℕ `16^n` WALLIS PINCER & BINARY-TICK PRODUCT ENCLOSURE
theorem phaseSix_four_pow_two_mul_eq_sixteen_pow (n : ℕ) : 4 ^ (2 * n) = 16 ^ n := by
  rw [pow_mul, show (4 : ℕ) ^ 2 = 16 by norm_num]
theorem phaseSix_wallis_upper (n : ℕ) : n.centralBinom ^ 2 * (3 * n + 1) ≤ 16 ^ n := by
  induction n with
  | zero => rw [Nat.centralBinom_zero]; norm_num
  | succ n ih =>
    have hrec := Nat.succ_mul_centralBinom_succ n
    have poly : (2 * n + 1) ^ 2 * (3 * (n + 1) + 1) ≤ 4 * (n + 1) ^ 2 * (3 * n + 1) := (by nlinarith)
    exact Nat.le_of_mul_le_mul_left (calc (n + 1) ^ 2 * ((n + 1).centralBinom ^ 2 * (3 * (n + 1) + 1))
        = ((n + 1) * (n + 1).centralBinom) ^ 2 * (3 * (n + 1) + 1) := by ring
      _ = (4 * n.centralBinom ^ 2) * ((2 * n + 1) ^ 2 * (3 * (n + 1) + 1)) := by rw [hrec]; ring
      _ ≤ (4 * n.centralBinom ^ 2) * (4 * (n + 1) ^ 2 * (3 * n + 1)) := Nat.mul_le_mul_left _ poly
      _ = (16 * (n + 1) ^ 2) * (n.centralBinom ^ 2 * (3 * n + 1)) := by ring
      _ ≤ (16 * (n + 1) ^ 2) * 16 ^ n := Nat.mul_le_mul_left _ ih
      _ = (n + 1) ^ 2 * 16 ^ (n + 1) := by rw [pow_succ]; ring) (Nat.pow_pos (Nat.succ_pos n))
theorem phaseSix_wallis_lower {n : ℕ} (hn : 1 ≤ n) : 16 ^ n ≤ n.centralBinom ^ 2 * (4 * n) := by
  induction n, hn using Nat.le_induction with
  | base => have h1 : (1 : ℕ).centralBinom = 2 := rfl; rw [h1]; norm_num
  | succ n _ ih =>
    have hrec := Nat.succ_mul_centralBinom_succ n
    have poly : 4 * n * (n + 1) ≤ (2 * n + 1) ^ 2 := (by nlinarith)
    exact Nat.le_of_mul_le_mul_left (calc (n + 1) ^ 2 * 16 ^ (n + 1)
        = (16 * (n + 1) ^ 2) * 16 ^ n := by rw [pow_succ]; ring
      _ ≤ (16 * (n + 1) ^ 2) * (n.centralBinom ^ 2 * (4 * n)) := Nat.mul_le_mul_left _ ih
      _ = (16 * n.centralBinom ^ 2 * (n + 1)) * (4 * n * (n + 1)) := by ring
      _ ≤ (16 * n.centralBinom ^ 2 * (n + 1)) * (2 * n + 1) ^ 2 := Nat.mul_le_mul_left _ poly
      _ = ((n + 1) * (n + 1).centralBinom) ^ 2 * (4 * (n + 1)) := by rw [hrec]; ring
      _ = (n + 1) ^ 2 * ((n + 1).centralBinom ^ 2 * (4 * (n + 1))) := by ring) (Nat.pow_pos (Nat.succ_pos n))
theorem phaseSix_wallis_pincer {n : ℕ} (hn : 1 ≤ n) :
    n.centralBinom ^ 2 * (3 * n + 1) ≤ 16 ^ n ∧ 16 ^ n ≤ n.centralBinom ^ 2 * (4 * n) :=
  ⟨phaseSix_wallis_upper n, phaseSix_wallis_lower hn⟩
theorem phaseSix_binary_tick_product {x y v w k : ℕ}
    (hxlo : 2 ^ v ≤ x ^ (2 ^ k)) (hxhi : x ^ (2 ^ k) < 2 ^ (v + 1))
    (hylo : 2 ^ w ≤ y ^ (2 ^ k)) (hyhi : y ^ (2 ^ k) < 2 ^ (w + 1)) :
    2 ^ (v + w) ≤ (x * y) ^ (2 ^ k) ∧ (x * y) ^ (2 ^ k) < 2 ^ (v + w + 2) :=
  ⟨by rw [mul_pow, pow_add]; exact Nat.mul_le_mul hxlo hylo,
   by rw [mul_pow, show v + w + 2 = (v + 1) + (w + 1) by ring, pow_add]
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_lt hxhi))
        (Nat.mul_lt_mul_of_pos_left hyhi (Nat.pow_pos (by norm_num : 0 < 2)))⟩

-- SECTION 4: PRIME-PRODUCT `(n, 2n]` DIVISIBILITY & CORRECTED `n ≥ 3` UPPER-THIRD ZERO-VALUATION
private theorem phaseSix_prime_dvd_factorial_iff {p m : ℕ} (hp : p.Prime) : p ∣ m.factorial ↔ p ≤ m := by
  induction m with
  | zero => rw [Nat.factorial_zero]; exact ⟨fun hd => False.elim (hp.not_dvd_one hd), fun h0 => by linarith [hp.two_le]⟩
  | succ m ih =>
    rw [Nat.factorial_succ, hp.dvd_mul, ih]
    exact ⟨fun h => h.elim (Nat.le_of_dvd (Nat.succ_pos m)) fun hm => hm.trans (Nat.le_succ m),
           fun h => (eq_or_lt_of_le h).elim (fun heq => Or.inl (heq ▸ dvd_refl _)) fun hlt => Or.inr (Nat.lt_succ_iff.mp hlt)⟩
private theorem phaseSix_coprime_finset_prod {a : ℕ} {s : Finset ℕ}
    (h : ∀ p ∈ s, Nat.Coprime a p) : Nat.Coprime a (∏ p ∈ s, p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b t hb ih =>
    rw [Finset.prod_insert hb]
    exact (h b (Finset.mem_insert_self b t)).mul_right (ih fun p hp => h p (Finset.mem_insert_of_mem hp))
private theorem phaseSix_distinct_primes_prod_dvd {S : Finset ℕ} {m : ℕ}
    (hpr : ∀ p ∈ S, p.Prime) (hdvd : ∀ p ∈ S, p ∣ m) : (∏ p ∈ S, p) ∣ m := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]; have ha_pr : a.Prime := hpr a (Finset.mem_insert_self a s)
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := phaseSix_coprime_finset_prod fun p hp =>
      ha_pr.coprime_iff_not_dvd.mpr fun had =>
        ha ((Nat.prime_dvd_prime_iff_eq ha_pr (hpr p (Finset.mem_insert_of_mem hp))).mp had ▸ hp)
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a s))
      (ih (fun p hp => hpr p (Finset.mem_insert_of_mem hp)) (fun p hp => hdvd p (Finset.mem_insert_of_mem hp)))
theorem phaseSix_prime_dvd_centralBinom_of_Ioc {n p : ℕ} (hp : p.Prime) (hlo : n < p) (hhi : p ≤ 2 * n) :
    p ∣ n.centralBinom := by
  have hfac : n.centralBinom * n.factorial * n.factorial = (2 * n).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (n := 2 * n) (k := n) (by linarith)
    rw [show 2 * n - n = n by rw [two_mul, Nat.add_sub_cancel]] at h; exact h
  have htop : p ∣ (2 * n).factorial := (phaseSix_prime_dvd_factorial_iff hp).mpr hhi
  have hnot : ¬ p ∣ n.factorial := fun hd => Nat.not_lt_of_ge ((phaseSix_prime_dvd_factorial_iff hp).mp hd) hlo
  rw [← hfac] at htop; exact (hp.dvd_mul.mp htop).elim (fun hl => (hp.dvd_mul.mp hl).resolve_right hnot) (fun hr => False.elim (hnot hr))
/-- Prime-product `(n, 2n]` divisibility leg: `∏_{p ∈ (n, 2n]} p ∣ n.centralBinom`. -/
theorem phaseSix_prod_Ioc_primes_dvd_centralBinom (n : ℕ) :
    (∏ p ∈ (Finset.Ioc n (2 * n)).filter Nat.Prime, p) ∣ n.centralBinom :=
  phaseSix_distinct_primes_prod_dvd (fun _ hp => (Finset.mem_filter.mp hp).2) fun _ hp =>
    let ⟨hIoc, hpr⟩ := Finset.mem_filter.mp hp; let ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hIoc
    phaseSix_prime_dvd_centralBinom_of_Ioc hpr hlo hhi
theorem phaseSix_prod_Ioc_primes_le_centralBinom (n : ℕ) :
    (∏ p ∈ (Finset.Ioc n (2 * n)).filter Nat.Prime, p) ≤ n.centralBinom :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.centralBinom_ne_zero n)) (phaseSix_prod_Ioc_primes_dvd_centralBinom n)
theorem phaseSix_prod_Ioc_primes_sq_mul_le_sixteen_pow (n : ℕ) :
    (∏ p ∈ (Finset.Ioc n (2 * n)).filter Nat.Prime, p) ^ 2 * (3 * n + 1) ≤ 16 ^ n :=
  (Nat.mul_le_mul_right (3 * n + 1)
    (Nat.pow_le_pow_left (phaseSix_prod_Ioc_primes_le_centralBinom n) 2)).trans (phaseSix_wallis_upper n)
theorem phaseSix_two_mul_div_three_lt_iff (n p : ℕ) : 2 * n / 3 < p ↔ 2 * n < 3 * p := by
  rw [Nat.div_lt_iff_lt_mul (by norm_num : 0 < 3), mul_comm p 3]
/-- For `n ≥ 3` and prime `p ∈ (2n/3, n]`, `2 * n < p ^ 2` (`n ≥ 5` via `nlinarith` plus `n ∈ {3, 4}`). -/
theorem phaseSix_upper_third_two_mul_lt_sq {n p : ℕ}
    (hn : 3 ≤ n) (hp : p.Prime) (hlo : 2 * n / 3 < p) (hhi : p ≤ n) : 2 * n < p ^ 2 := by
  have h3p : 2 * n < 3 * p := (phaseSix_two_mul_div_three_lt_iff n p).mp hlo
  rcases le_or_gt 5 n with hn5 | hn5
  · have hsq : 4 * (n * n) + 4 * n + 1 ≤ 9 * p ^ 2 := by
      have h := Nat.pow_le_pow_left (Nat.succ_le_of_lt h3p) 2
      have h1 : (2 * n + 1) ^ 2 = 4 * (n * n) + 4 * n + 1 := (by ring)
      have h2 : (3 * p) ^ 2 = 9 * p ^ 2 := (by ring); rw [h1, h2] at h; exact h
    nlinarith [Nat.mul_le_mul_right n hn5]
  · rcases eq_or_lt_of_le hn with rfl | hn4
    · have hp3 : 3 ≤ p := by by_contra hlt; have hle2 : p ≤ 2 := Nat.le_of_lt_succ (Nat.lt_of_not_ge hlt); linarith
      rw [le_antisymm hhi hp3]; norm_num
    · have hn_eq : n = 4 := le_antisymm (Nat.le_of_lt_succ hn5) (Nat.succ_le_of_lt hn4); subst hn_eq
      have hp3 : 3 ≤ p := by by_contra hlt; have hle2 : p ≤ 2 := Nat.le_of_lt_succ (Nat.lt_of_not_ge hlt); linarith
      rcases eq_or_lt_of_le hp3 with rfl | hp4
      · norm_num
      · have hp_eq : p = 4 := le_antisymm hhi (Nat.succ_le_of_lt hp4)
        rw [hp_eq] at hp; exact False.elim ((by norm_num : ¬ Nat.Prime 4) hp)
theorem phaseSix_upper_third_zero_valuation {n p : ℕ}
    (hn : 3 ≤ n) (hp : p.Prime) (hlo : 2 * n / 3 < p) (hhi : p ≤ n) :
    2 * n < p ^ 2 ∧ (Nat.centralBinom n).factorization p = 0 ∧ ¬ p ∣ Nat.centralBinom n ∧ eDepthExec (Nat.centralBinom n) p = 0 := by
  have hgap := erdos_upper_third_zero_valuation_gap hn hp ((phaseSix_two_mul_div_three_lt_iff n p).mp hlo) hhi
  exact ⟨phaseSix_upper_third_two_mul_lt_sq hn hp hlo hhi, hgap.1, hgap.2.1,
    by rw [phaseSix_eDepthExec_eq_factorization (Nat.pos_of_ne_zero (Nat.centralBinom_ne_zero n)) hp, hgap.1]⟩
theorem phaseSix_upper_third_n2_p2_counterexample :
    Nat.Prime 2 ∧ 2 * 2 / 3 < 2 ∧ 2 ≤ 2 ∧ Nat.choose 4 2 = 6 ∧ Nat.centralBinom 2 = 6 ∧
      2 ∣ Nat.choose 4 2 ∧ (Nat.centralBinom 2).factorization 2 = 1 ∧
      eDepthExec (Nat.centralBinom 2) 2 = 1 ∧ ¬ (2 * 2 < 2 ^ 2) := by
  have hch : Nat.choose 4 2 = 6 := rfl; have hcb : Nat.centralBinom 2 = 6 := rfl
  have hfac6 : (6 : ℕ).factorization = (2 : ℕ).factorization + (3 : ℕ).factorization :=
    Nat.factorization_mul (a := 2) (b := 3) (by norm_num) (by norm_num)
  have hv2 : (6 : ℕ).factorization 2 = 1 := by
    rw [hfac6, Finsupp.add_apply, Nat.prime_two.factorization_self, Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
  exact ⟨Nat.prime_two, by norm_num, le_rfl, hch, hcb, by rw [hch]; exact ⟨3, rfl⟩, by rw [hcb]; exact hv2,
    by rw [phaseSix_eDepthExec_eq_factorization (by rw [hcb]; norm_num) Nat.prime_two, hcb, hv2], by norm_num⟩

-- SECTION 5: COMPACT MASTER EXPORT BUNDLE FOR `30-M4` WIRING
def PhaseSixOmegaWallisLiftBundle : Prop :=
  (∀ N m : ℕ, m ≤ phaseSixShellUpper N → m < (N + 1) * (N + 1)) ∧
  (∀ N m : ℕ, N * N < m → m ≤ phaseSixShellUpper N → ¬ m.Prime → phaseSixSmooth N m ∨
    ∃! pair : ℕ × ℕ, 2 ≤ pair.1 ∧ pair.1 ≤ N ∧ pair.2.Prime ∧ N < pair.2 ∧ phaseSixSmooth N pair.1 ∧ m = pair.1 * pair.2) ∧
  (∀ N d q : ℕ, 2 ≤ d → d ≤ N → q.Prime → N < q → N * N < d * q → actualProperSources (d * q) = d.primeFactors) ∧
  (∀ d : ℕ, 1 ≤ d → smallOmega d ≤ bigOmega d ∧ smallOmega d + repeatIndexDelta d = bigOmega d) ∧
  (∀ d : ℕ, 1 ≤ d → (repeatIndexDelta d = 0 ↔ Squarefree d)) ∧
  (∀ d : ℕ, 1 ≤ d → phaseSixFirstIncidenceMin (smallOmega d) (bigOmega d) ≤ d) ∧
  (∀ ω Ω : ℕ, 1 ≤ ω → ω ≤ Ω → let d := phaseSixFirstIncidenceMin ω Ω
    1 ≤ d ∧ smallOmega d = ω ∧ bigOmega d = Ω ∧ repeatIndexDelta d = Ω - ω ∧
      (∀ m : ℕ, 1 ≤ m → smallOmega m = ω → bigOmega m = Ω → d ≤ m)) ∧
  (17 * 19 * 23 * 29 * 31 = 6678671 ∧ (Nat.Prime 17 ∧ Nat.Prime 19 ∧ Nat.Prime 23 ∧ Nat.Prime 29 ∧ Nat.Prime 31) ∧
    smallOmega 6678671 = 5 ∧ bigOmega 6678671 = 5 ∧ repeatIndexDelta 6678671 = 0 ∧ Squarefree 6678671 ∧
    (∀ p : ℕ, p.Prime → p ∣ 6678671 → 13 < p) ∧
    (∀ d : ℕ, 1 ≤ d → (∀ p : ℕ, p.Prime → p ∣ d → 13 < p) → 5 ≤ smallOmega d → 6678671 ≤ d)) ∧
  (∀ n : ℕ, 1 ≤ n → n.centralBinom ^ 2 * (3 * n + 1) ≤ 16 ^ n ∧ 16 ^ n ≤ n.centralBinom ^ 2 * (4 * n)) ∧
  (∀ n : ℕ, (∏ p ∈ (Finset.Ioc n (2 * n)).filter Nat.Prime, p) ∣ n.centralBinom) ∧
  (∀ n : ℕ, (∏ p ∈ (Finset.Ioc n (2 * n)).filter Nat.Prime, p) ^ 2 * (3 * n + 1) ≤ 16 ^ n) ∧
  (∀ n p : ℕ, 3 ≤ n → p.Prime → 2 * n / 3 < p → p ≤ n → 2 * n < p ^ 2 ∧
    (Nat.centralBinom n).factorization p = 0 ∧ ¬ p ∣ Nat.centralBinom n ∧ eDepthExec (Nat.centralBinom n) p = 0) ∧
  (Nat.Prime 2 ∧ 2 * 2 / 3 < 2 ∧ 2 ≤ 2 ∧ Nat.choose 4 2 = 6 ∧ Nat.centralBinom 2 = 6 ∧ 2 ∣ Nat.choose 4 2 ∧
    (Nat.centralBinom 2).factorization 2 = 1 ∧ eDepthExec (Nat.centralBinom 2) 2 = 1 ∧ ¬ (2 * 2 < 2 ^ 2))
theorem phase_six_omega_wallis_lift_bundle : PhaseSixOmegaWallisLiftBundle :=
  ⟨@phaseSix_shell_below_next_square, @phaseSix_composite_shell_dichotomy, @phaseSix_proper_sources_large_cofactor,
   @phaseSix_smallOmega_le_bigOmega, @phaseSix_repeatIndexDelta_eq_zero_iff_squarefree, @phaseSix_universal_first_incidence_min,
   @phaseSix_universal_first_incidence_exact, phaseSix_five_prime_witness_6678671, @phaseSix_wallis_pincer,
   phaseSix_prod_Ioc_primes_dvd_centralBinom, phaseSix_prod_Ioc_primes_sq_mul_le_sixteen_pow,
   @phaseSix_upper_third_zero_valuation, phaseSix_upper_third_n2_p2_counterexample⟩

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.PhaseSixUniversalOmegaIndexAndWallisLiftBridge

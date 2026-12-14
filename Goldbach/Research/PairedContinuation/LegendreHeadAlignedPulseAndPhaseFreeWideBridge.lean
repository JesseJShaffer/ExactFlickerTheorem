module

public import LegendreClosure.LegendreSingleSquareShellCapstone
public import Topologies.Domains.PvenDomains

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreHeadAlignedPulseAndPhaseFreeWideBridge

open scoped BigOperators
open ExactFlickerTheorem.LegendreClosure.LegendreSingleSquareShellCapstone
open ExactFlickerTheorem.Topologies.Domains.PvenDomains

@[expose] public section

/-!
# `19-M1` — Pure-`ℕ`/`ℚ` Legendre Head-Aligned Soundness, Exact `ω`-Identity & Phase-Free Wide Bridge
Pure discrete (`LAW-4`/`LAW-5`) bridge: first-owner soundness (`h ≤ z`), exact `h = z` `ω`-identity,
semiprime exactness & 4-factor extinction, `13#` cyclic wide-band receiver, pure-`ℚ` Mertens margin,
all-`N` `u < 3` impossibility, Newton-shift carry/birth, high-owner rigidity & `H`-shell telescope.
-/

-- SECTION 1: CORE DEFINITIONS & DIRECT-COVERAGE FIRST-OWNER SOUNDNESS (`h ≤ z`)
def headClearPred (h n : ℕ) : Prop := ∀ p : ℕ, Nat.Prime p → p ≤ h → ¬ (p ∣ n)
instance decHeadClearPred (h n : ℕ) : Decidable (headClearPred h n) := decRoughFree h n
def shellIoc (N : ℕ) : Finset ℕ := Finset.Ioc (N * N) ((N + 1) * (N + 1) - 1)
def headSurvivors (N z : ℕ) : Finset ℕ := (shellIoc N).filter (headClearPred z)
def shellPrimes (N : ℕ) : Finset ℕ := (shellIoc N).filter Nat.Prime
def cofactorClearSet (N h q : ℕ) : Finset ℕ :=
  (Finset.Ioc (N * N / q) (((N + 1) * (N + 1) - 1) / q)).filter (headClearPred h)
def headAlignedDebit (N z h : ℕ) : ℕ :=
  ∑ q ∈ (Finset.Ioc z N).filter Nat.Prime, (cofactorClearSet N h q).card

private theorem two_le_of_mem_shellIoc {N m : ℕ} (hm : m ∈ shellIoc N) : 2 ≤ m := by
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hm; cases N with | zero => simp at hhi; linarith | succ k => nlinarith
private theorem lt_sq_succ_of_mem_shellIoc {N m : ℕ} (hm : m ∈ shellIoc N) : m < (N + 1) * (N + 1) := by
  have := (Finset.mem_Ioc.mp hm).2; have := Nat.sub_add_cancel (by nlinarith : 1 ≤ (N + 1) * (N + 1)); linarith
private theorem minFac_isFirstOwner {m : ℕ} (hm2 : 2 ≤ m) : IsFirstOwner m m.minFac :=
  ⟨(Nat.minFac_prime (by linarith)).two_le, Nat.minFac_dvd m,
   fun _ hj2 hjlt hjdvd => Nat.not_le_of_gt hjlt (Nat.minFac_le_of_dvd hj2 hjdvd)⟩
private theorem div_mem_cofactorClearSet {N h q m : ℕ} (hq_pos : 0 < q) (hq_dvd : q ∣ m)
    (hm_shell : m ∈ shellIoc N) (hm_clr : headClearPred h m) : m / q ∈ cofactorClearSet N h q := by
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hm_shell; have hdm := Nat.div_mul_cancel hq_dvd
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
    ⟨(Nat.div_lt_iff_lt_mul hq_pos).mpr (hdm.symm ▸ hlo), (Nat.le_div_iff_mul_le hq_pos).mpr (hdm.symm ▸ hhi)⟩,
    fun p hp hph hpu => hm_clr p hp hph (dvd_trans hpu ⟨q, hdm.symm⟩)⟩

/-- Composite `m ∈ headSurvivors N z` is owned by its unique `IsFirstOwner` prime `m.minFac ∈ (z, N]`. -/
theorem composite_headSurvivor_firstOwner_mem_cofactorClearSet {N z h m : ℕ} (hhz : h ≤ z)
    (hm : m ∈ headSurvivors N z) (hcomp : ¬ Nat.Prime m) :
    IsFirstOwner m m.minFac ∧ m.minFac ∈ (Finset.Ioc z N).filter Nat.Prime ∧
    m / m.minFac ∈ cofactorClearSet N h m.minFac := by
  obtain ⟨hm_shell, hm_clr⟩ := Finset.mem_filter.mp hm
  have hm2 := two_le_of_mem_shellIoc hm_shell; have hltU := lt_sq_succ_of_mem_shellIoc hm_shell
  have hq_pr : Nat.Prime m.minFac := Nat.minFac_prime (by linarith)
  have hq_sq := (gate1_minFac_sq_le_of_composite hm2 hcomp).1
  have hq_le_N : m.minFac ≤ N := by
    by_contra hgt; have hge := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt); have := Nat.mul_le_mul hge hge; linarith
  have hz_lt_q : z < m.minFac := by
    by_contra hle; exact hm_clr m.minFac hq_pr (Nat.le_of_not_gt hle) (Nat.minFac_dvd m)
  exact ⟨minFac_isFirstOwner hm2, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hz_lt_q, hq_le_N⟩, hq_pr⟩,
    div_mem_cofactorClearSet hq_pr.pos (Nat.minFac_dvd m) hm_shell (fun p hp hph => hm_clr p hp (le_trans hph hhz))⟩

/-- **Unconditional Direct-Coverage Soundness (`h ≤ z`):** `|T(N)| ≤ |P(N)| + D_h(N; z)`. -/
theorem headSurvivors_card_le_primes_add_headAlignedDebit {N z h : ℕ} (hhz : h ≤ z) :
    (headSurvivors N z).card ≤ (shellPrimes N).card + headAlignedDebit N z h := by
  have hsplit := (Finset.card_filter_add_card_filter_not (s := headSurvivors N z) Nat.Prime).symm
  have hpr_le : ((headSurvivors N z).filter Nat.Prime).card ≤ (shellPrimes N).card :=
    Finset.card_le_card fun m hm =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1, (Finset.mem_filter.mp hm).2⟩
  let S : Finset (Σ _ : ℕ, ℕ) := ((Finset.Ioc z N).filter Nat.Prime).sigma (fun q => cofactorClearSet N h q)
  have hS_card : S.card = headAlignedDebit N z h := Finset.card_sigma _ _
  have hcomp_le : ((headSurvivors N z).filter (fun m => ¬ Nat.Prime m)).card ≤ S.card := by
    refine Finset.card_le_card_of_injOn (fun m => ⟨m.minFac, m / m.minFac⟩) ?_ ?_
    · intro m hm
      obtain ⟨_, hq_m, hu_m⟩ := composite_headSurvivor_firstOwner_mem_cofactorClearSet hhz
        (Finset.mem_filter.mp hm).1 (Finset.mem_filter.mp hm).2
      exact Finset.mem_sigma.mpr ⟨hq_m, hu_m⟩
    · intro m₁ _ m₂ _ heq
      have h1 : m₁.minFac = m₂.minFac := congrArg Sigma.fst heq
      have h2 : m₁ / m₁.minFac = m₂ / m₂.minFac := by simpa [Sigma.snd] using congrArg Sigma.snd heq
      calc m₁ = m₁.minFac * (m₁ / m₁.minFac) := (Nat.mul_div_cancel' (Nat.minFac_dvd m₁)).symm
        _ = m₂.minFac * (m₂ / m₂.minFac) := by rw [h2, h1]
        _ = m₂ := Nat.mul_div_cancel' (Nat.minFac_dvd m₂)
  linarith

/-- Direct-coverage prime-count floor `|T(N)| - D_h(N; z) ≤ |P(N)|`. -/
theorem legendre_headAligned_direct_floor {N z h : ℕ} (hhz : h ≤ z) :
    (headSurvivors N z).card - headAlignedDebit N z h ≤ (shellPrimes N).card := by
  have := headSurvivors_card_le_primes_add_headAlignedDebit (N := N) hhz; exact Nat.sub_le_of_le_add (by linarith)
/-- Strict head-aligned margin `D_h(N; z) < |T(N)|` certifies a prime in `(N^2, (N + 1)^2)`. -/
theorem prime_exists_of_headAlignedDebit_lt {N z h : ℕ} (hhz : h ≤ z)
    (hlt : headAlignedDebit N z h < (headSurvivors N z).card) : ∃ p ∈ shellIoc N, Nat.Prime p := by
  have := headSurvivors_card_le_primes_add_headAlignedDebit (N := N) hhz
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (by linarith : 0 < (shellPrimes N).card)
  exact ⟨p, (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩
/-- **Master Legendre Receiver:** wires head-aligned margin + finite prefix `1 ≤ S ≤ 32` into `LegendreConjectureTarget`. -/
theorem legendre_conjecture_of_headAligned_margin {S₀ : ℕ} (hS₀ : S₀ ≤ 33)
    (hMargin : ∀ N : ℕ, S₀ ≤ N → ∃ z h : ℕ, h ≤ z ∧ headAlignedDebit N z h < (headSurvivors N z).card) :
    LegendreConjectureTarget := by
  intro S hS1; by_cases hle : S ≤ 32
  · exact legendre_finite_prefix_verified S hS1 hle
  · obtain ⟨z, h, hhz, hlt⟩ := hMargin S (by linarith)
    obtain ⟨p, hp_Ioc, hp_pr⟩ := prime_exists_of_headAlignedDebit_lt hhz hlt
    exact ⟨p, (Finset.mem_Ioc.mp hp_Ioc).1, lt_sq_succ_of_mem_shellIoc hp_Ioc, hp_pr⟩

-- SECTION 2: EXACT FULL-HEAD-ALIGNMENT `ω`-IDENTITY, SEMIPRIMES & 4-FACTOR EXTINCTION
def omegaLe (N m : ℕ) : ℕ := ((Finset.Icc 2 N).filter (fun q => Nat.Prime q ∧ q ∣ m)).card

/-- **Zero False Head Hits at `h = z`:** every pair `(q, u)` multiplies to a composite `q * u ∈ headSurvivors N z`. -/
theorem headAligned_pair_mem_composite_headSurvivors {N z q u : ℕ}
    (hq : q ∈ (Finset.Ioc z N).filter Nat.Prime) (hu : u ∈ cofactorClearSet N z q) :
    q * u ∈ (headSurvivors N z).filter (fun m => ¬ Nat.Prime m) := by
  obtain ⟨hq_Ioc, hq_pr⟩ := Finset.mem_filter.mp hq; obtain ⟨hz_lt_q, hq_le_N⟩ := Finset.mem_Ioc.mp hq_Ioc
  obtain ⟨hu_Ioc, hu_clr⟩ := Finset.mem_filter.mp hu; obtain ⟨hu_lo, hu_hi⟩ := Finset.mem_Ioc.mp hu_Ioc
  have hlo : N * N < q * u := by rw [mul_comm q u]; exact (Nat.div_lt_iff_lt_mul hq_pr.pos).mp hu_lo
  have hhi : q * u ≤ (N + 1) * (N + 1) - 1 := by
    rw [mul_comm q u]; exact (Nat.le_div_iff_mul_le hq_pr.pos).mp hu_hi
  have hclr : headClearPred z (q * u) := fun p hp hpz hpdvd =>
    (hp.dvd_mul.mp hpdvd).elim
      (fun hpq => (hq_pr.eq_one_or_self_of_dvd p hpq).elim hp.ne_one (fun heq => by linarith))
      (hu_clr p hp hpz)
  have hcomp : ¬ Nat.Prime (q * u) := by
    have := le_trans hq_le_N (Nat.le_mul_self N)
    have hu_gt_1 : 1 < u := by by_contra hle1; have := Nat.mul_le_mul_left q (Nat.le_of_not_gt hle1); linarith
    exact Nat.not_prime_mul hq_pr.ne_one (by linarith)
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hlo, hhi⟩, hclr⟩, hcomp⟩

/-- **Exact Fiber Double-Counting:** `D_z(N; z) = ∑_{m ∈ T(N) composite} ω_{≤N}(m)`. -/
theorem headAlignedDebit_eq_sum_omegaLe (N z : ℕ) :
    headAlignedDebit N z z = ∑ m ∈ (headSurvivors N z).filter (fun m => ¬ Nat.Prime m), omegaLe N m := by
  let S : Finset (Σ _ : ℕ, ℕ) := ((Finset.Ioc z N).filter Nat.Prime).sigma (fun q => cofactorClearSet N z q)
  unfold headAlignedDebit
  rw [← Finset.card_sigma ((Finset.Ioc z N).filter Nat.Prime) (fun q => cofactorClearSet N z q)]
  have hmaps : ∀ x ∈ S, x.1 * x.2 ∈ (headSurvivors N z).filter (fun m => ¬ Nat.Prime m) := fun x hx =>
    headAligned_pair_mem_composite_headSurvivors (Finset.mem_sigma.mp hx).1 (Finset.mem_sigma.mp hx).2
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun m hm => ?_
  obtain ⟨hm_shell, hm_clr⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hm).1
  unfold omegaLe; refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
  · intro x hx; obtain ⟨hxS, hprod⟩ := Finset.mem_filter.mp hx
    obtain ⟨hq_Ioc, hq_pr⟩ := Finset.mem_filter.mp (Finset.mem_sigma.mp hxS).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq_pr.two_le, (Finset.mem_Ioc.mp hq_Ioc).2⟩, hq_pr, ⟨x.2, hprod.symm⟩⟩
  · intro x₁ hx₁ x₂ hx₂ hfst; obtain ⟨hx₁S, hprod₁⟩ := Finset.mem_filter.mp hx₁
    have hsnd : x₁.2 = x₂.2 := Nat.eq_of_mul_eq_mul_left (Finset.mem_filter.mp (Finset.mem_sigma.mp hx₁S).1).2.pos
      (by rw [hprod₁, ← (Finset.mem_filter.mp hx₂).2, hfst])
    cases x₁; cases x₂; simp only at hfst hsnd; subst hfst; subst hsnd; rfl
  · intro q hq; obtain ⟨hq_Icc, hq_pr, hq_dvd⟩ := Finset.mem_filter.mp hq
    have hz_lt_q : z < q := by by_contra hle; exact hm_clr q hq_pr (Nat.le_of_not_gt hle) hq_dvd
    exact ⟨⟨q, m / q⟩, Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hz_lt_q, (Finset.mem_Icc.mp hq_Icc).2⟩, hq_pr⟩,
       div_mem_cofactorClearSet hq_pr.pos hq_dvd hm_shell hm_clr⟩, Nat.mul_div_cancel' hq_dvd⟩, rfl⟩

/-- **Exact Full-Head-Alignment Identity (`h = z`, `z ≤ N^2`):** `|T(N)| + Excess = |P(N)| + D_z(N; z)`. -/
theorem legendre_fullHeadAligned_exact_identity {N z : ℕ} (hz : z ≤ N * N) :
    (headSurvivors N z).card +
      ∑ m ∈ (headSurvivors N z).filter (fun m => ¬ Nat.Prime m), (omegaLe N m - 1) =
    (shellPrimes N).card + headAlignedDebit N z z := by
  let C : Finset ℕ := (headSurvivors N z).filter (fun m => ¬ Nat.Prime m)
  have hpr_eq : (headSurvivors N z).filter Nat.Prime = shellPrimes N := by
    ext p; simp only [headSurvivors, shellPrimes, Finset.mem_filter]
    refine ⟨fun ⟨⟨hp_s, _⟩, hp⟩ => ⟨hp_s, hp⟩, fun ⟨hp_s, hp⟩ => ⟨⟨hp_s, fun q hq hqz hqp => ?_⟩, hp⟩⟩
    have hlo := (Finset.mem_Ioc.mp hp_s).1
    exact (hp.eq_one_or_self_of_dvd q hqp).elim hq.ne_one (fun heq => by linarith)
  have hsplit : (headSurvivors N z).card = (shellPrimes N).card + C.card := by
    rw [← hpr_eq]; exact (Finset.card_filter_add_card_filter_not (s := headSurvivors N z) Nat.Prime).symm
  have hsum_add : C.card + ∑ m ∈ C, (omegaLe N m - 1) = ∑ m ∈ C, omegaLe N m := by
    calc C.card + ∑ m ∈ C, (omegaLe N m - 1)
        = ∑ m ∈ C, (1 + (omegaLe N m - 1)) := by rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      _ = ∑ m ∈ C, omegaLe N m := Finset.sum_congr rfl fun m hm => by
          obtain ⟨_, hq_m, _⟩ := composite_headSurvivor_firstOwner_mem_cofactorClearSet (le_refl z)
            (Finset.mem_filter.mp hm).1 (Finset.mem_filter.mp hm).2
          obtain ⟨hq_Ioc, hq_pr⟩ := Finset.mem_filter.mp hq_m
          exact Nat.add_sub_of_le (Finset.card_pos.mpr ⟨m.minFac, Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨hq_pr.two_le, (Finset.mem_Ioc.mp hq_Ioc).2⟩, hq_pr, Nat.minFac_dvd m⟩⟩)
  rw [hsplit, add_assoc, hsum_add, headAlignedDebit_eq_sum_omegaLe]

/-- **Semiprime 1-to-1 Exactness:** a shell semiprime `q * r > N^2` with primes `q ≤ N` and `r` obeys `N < r` and `ω_{≤N} = 1`. -/
theorem semiprime_omegaLe_eq_one {N q r : ℕ} (hq : Nat.Prime q) (hr : Nat.Prime r)
    (hqN : q ≤ N) (hgt : N * N < q * r) : N < r ∧ omegaLe N (q * r) = 1 := by
  have hNr : N < r := by by_contra hle; have := Nat.mul_le_mul hqN (Nat.le_of_not_gt hle); linarith
  have hfilt : (Finset.Icc 2 N).filter (fun p => Nat.Prime p ∧ p ∣ q * r) = {q} := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    refine ⟨fun ⟨⟨_, hpN⟩, hp, hpdvd⟩ => (hp.dvd_mul.mp hpdvd).elim
      (fun hpq => (hq.eq_one_or_self_of_dvd p hpq).elim (fun h1 => absurd h1 hp.ne_one) id)
      (fun hpr => (hr.eq_one_or_self_of_dvd p hpr).elim (fun h1 => absurd h1 hp.ne_one) (fun heq => by linarith)),
      fun hpeq => by rw [hpeq]; exact ⟨⟨hq.two_le, hqN⟩, hq, dvd_mul_right q r⟩⟩
  exact ⟨hNr, by unfold omegaLe; rw [hfilt, Finset.card_singleton]⟩

/-- **All-`N` Fourth-Power Threshold:** `(N + 1)^2 - 1 < (⌊√N⌋ + 1)^4` for every `N : ℕ`. -/
theorem succ_sqrt_pow_four_gt_shell_upper (N : ℕ) : (N + 1) * (N + 1) - 1 < (Nat.sqrt N + 1) ^ 4 := by
  have h1 := Nat.succ_le_of_lt (Nat.lt_succ_sqrt N); have hmul := Nat.mul_le_mul h1 h1
  have hpow : (Nat.sqrt N + 1) * (Nat.sqrt N + 1) * ((Nat.sqrt N + 1) * (Nat.sqrt N + 1)) = (Nat.sqrt N + 1) ^ 4 := by ring
  exact lt_of_lt_of_le (Nat.sub_lt (by nlinarith) Nat.one_pos) (hpow ▸ hmul)
/-- No four-factor product with all factors `> ⌊√N⌋` lies in `shellIoc N`. -/
theorem four_factor_product_not_mem_shellIoc {N p₁ p₂ p₃ p₄ : ℕ}
    (h1 : Nat.sqrt N < p₁) (h2 : Nat.sqrt N < p₂) (h3 : Nat.sqrt N < p₃) (h4 : Nat.sqrt N < p₄) :
    p₁ * p₂ * p₃ * p₄ ∉ shellIoc N := fun hmem => by
  have hc := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.succ_le_of_lt h1)
    (Nat.succ_le_of_lt h2)) (Nat.succ_le_of_lt h3)) (Nat.succ_le_of_lt h4)
  have hpow : (Nat.sqrt N + 1) ^ 4 = (Nat.sqrt N + 1) * (Nat.sqrt N + 1) * (Nat.sqrt N + 1) * (Nat.sqrt N + 1) := by ring
  exact Nat.not_lt_of_ge (le_trans (hpow ▸ hc) (Finset.mem_Ioc.mp hmem).2) (succ_sqrt_pow_four_gt_shell_upper N)
private theorem prod_primes_dvd_of_dvd {S : Finset ℕ} {m : ℕ}
    (hS : ∀ q ∈ S, Nat.Prime q ∧ q ∣ m) : (∏ q ∈ S, q) ∣ m := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons]; have ha_s := hS a (Finset.mem_cons_self a s)
    exact (Nat.Coprime.prod_right fun q hq => (Nat.coprime_primes ha_s.1
      (hS q (Finset.mem_cons_of_mem hq)).1).mpr fun heq => ha (heq ▸ hq)).mul_dvd_of_dvd_of_dvd
      ha_s.2 (ih fun q hq => hS q (Finset.mem_cons_of_mem hq))

/-- **All-`N` Four-Factor Extinction (`ω_{≤N} ≤ 3`):** every `⌊√N⌋`-head-clear survivor has `ω_{≤N}(m) ≤ 3`. -/
theorem four_factor_extinction_omegaLe_le_three {N m : ℕ}
    (hm : m ∈ headSurvivors N (Nat.sqrt N)) : omegaLe N m ≤ 3 := by
  obtain ⟨hm_shell, hm_clr⟩ := Finset.mem_filter.mp hm
  have hm_pos := lt_of_le_of_lt (Nat.zero_le (N * N)) (Finset.mem_Ioc.mp hm_shell).1
  let S : Finset ℕ := (Finset.Icc 2 N).filter (fun q => Nat.Prime q ∧ q ∣ m)
  change S.card ≤ 3; by_contra hgt
  have hprod_le_m : ∏ q ∈ S, q ≤ m :=
    Nat.le_of_dvd hm_pos (prod_primes_dvd_of_dvd fun q hq => (Finset.mem_filter.mp hq).2)
  have hpow_le : (Nat.sqrt N + 1) ^ S.card ≤ ∏ q ∈ S, q := by
    rw [← Finset.prod_const]; refine Finset.prod_le_prod fun q hq => ?_
    obtain ⟨_, hq_pr, hq_dvd⟩ := Finset.mem_filter.mp hq
    by_contra hlt; exact hm_clr q hq_pr (Nat.le_of_lt_succ (Nat.lt_of_not_ge hlt)) hq_dvd
  have h4_le := Nat.pow_le_pow_right (Nat.succ_pos (Nat.sqrt N)) (Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt))
  exact Nat.not_lt_of_ge ((le_trans (le_trans h4_le hpow_le) hprod_le_m).trans (Finset.mem_Ioc.mp hm_shell).2)
    (succ_sqrt_pow_four_gt_shell_upper N)

-- SECTION 3: PHASE-FREE CYCLIC WIDE-BAND RECEIVER, PURE-`ℚ` MERTENS MARGIN & `u < 3`
def cyclicCoprimeMax (W w : ℕ) : ℕ :=
  (Finset.range W).sup (fun r => ((Finset.Icc 1 w).filter (fun j => Nat.Coprime (r + j) W)).card)

private theorem coprime_of_headClearPred {W h n : ℕ} (hW : 1 ≤ W)
    (hW_le : ∀ p : ℕ, Nat.Prime p → p ∣ W → p ≤ h) (hn : headClearPred h n) : Nat.Coprime n W := by
  by_contra hnc
  have hg2 := Nat.succ_le_of_lt (lt_of_le_of_ne (Nat.gcd_pos_of_pos_right n hW) (Ne.symm hnc))
  have hp : Nat.Prime (Nat.gcd n W).minFac := Nat.minFac_prime (by linarith)
  have hpg := Nat.minFac_dvd (Nat.gcd n W)
  exact hn _ hp (hW_le _ hp (dvd_trans hpg (Nat.gcd_dvd_right n W))) (dvd_trans hpg (Nat.gcd_dvd_left n W))

private theorem coprime_mod_add_of_coprime_add {a j W : ℕ} (h : Nat.Coprime (a + j) W) :
    Nat.Coprime (a % W + j) W := by
  have hmod : (a + j) % W = (a % W + j) % W := by
    rw [Nat.add_mod a j W, Nat.add_mod (a % W) j W, Nat.mod_mod]
  unfold Nat.Coprime at h ⊢; rw [Nat.gcd_comm, Nat.gcd_rec, ← hmod, ← Nat.gcd_rec, Nat.gcd_comm]; exact h

/-- **Phase-Free Periodic Wide-Band Upper Bound (`13#` Receiver):** bounds `h`-clear count in `(a, b]` by `cyclicCoprimeMax W (b - a)`. -/
theorem headClear_Ioc_card_le_cyclicCoprimeMax {W h a b : ℕ}
    (hW : 1 ≤ W) (hW_le : ∀ p : ℕ, Nat.Prime p → p ∣ W → p ≤ h) :
    ((Finset.Ioc a b).filter (headClearPred h)).card ≤ cyclicCoprimeMax W (b - a) := by
  have hle_rem : ((Finset.Ioc a b).filter (headClearPred h)).card ≤
      ((Finset.Icc 1 (b - a)).filter (fun j => Nat.Coprime (a % W + j) W)).card := by
    refine Finset.card_le_card_of_injOn (fun n => n - a) ?_ ?_
    · intro n hn; obtain ⟨hn_Ioc, hn_clr⟩ := Finset.mem_filter.mp hn; obtain ⟨han, hnb⟩ := Finset.mem_Ioc.mp hn_Ioc
      have hcop : Nat.Coprime (a + (n - a)) W := by
        rw [Nat.add_sub_of_le (le_of_lt han)]; exact coprime_of_headClearPred hW hW_le hn_clr
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨Nat.sub_pos_of_lt han, Nat.sub_le_sub_right hnb a⟩, coprime_mod_add_of_coprime_add hcop⟩
    · intro n₁ hn₁ n₂ hn₂ heq; dsimp only at heq
      have h1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn₁).1).1
      have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn₂).1).1
      calc n₁ = a + (n₁ - a) := (Nat.add_sub_of_le (le_of_lt h1)).symm
        _ = a + (n₂ - a) := by rw [heq]
        _ = n₂ := Nat.add_sub_of_le (le_of_lt h2)
  exact le_trans hle_rem (Finset.le_sup
    (f := fun r => ((Finset.Icc 1 (b - a)).filter (fun j => Nat.Coprime (r + j) W)).card)
    (Finset.mem_range.mpr (Nat.mod_lt a hW)))

/-- Per-owner specialization of the phase-free cyclic upper bound to `cofactorClearSet N h q`. -/
theorem cofactorClearSet_card_le_cyclicCoprimeMax {N h q W : ℕ}
    (hW : 1 ≤ W) (hW_le : ∀ p : ℕ, Nat.Prime p → p ∣ W → p ≤ h) :
    (cofactorClearSet N h q).card ≤ cyclicCoprimeMax W (((N + 1) * (N + 1) - 1) / q - N * N / q) :=
  headClear_Ioc_card_le_cyclicCoprimeMax hW hW_le
private theorem Ioc_filter_union_disjoint {P : ℕ → Prop} [DecidablePred P] {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    (Finset.Ioc a c).filter P = (Finset.Ioc a b).filter P ∪ (Finset.Ioc b c).filter P ∧
    Disjoint ((Finset.Ioc a b).filter P) ((Finset.Ioc b c).filter P) := by
  refine ⟨?_, Finset.disjoint_left.mpr fun x h1 h2 => Nat.not_lt_of_ge
    (Finset.mem_Ioc.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1⟩
  ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]
  exact ⟨fun ⟨⟨hax, hxc⟩, hPx⟩ => if hxb : x ≤ b then Or.inl ⟨⟨hax, hxb⟩, hPx⟩ else Or.inr ⟨⟨Nat.lt_of_not_ge hxb, hxc⟩, hPx⟩,
    fun h => h.elim (fun ⟨⟨hax, hxb⟩, hPx⟩ => ⟨⟨hax, le_trans hxb hbc⟩, hPx⟩)
      (fun ⟨⟨hbx, hxc⟩, hPx⟩ => ⟨⟨lt_of_le_of_lt hab hbx, hxc⟩, hPx⟩)⟩

/-- **Hybrid Cyclic-Wide + Exact-Narrow Prime-Existence Receiver (`13#` Run 21 `B2`):** -/
theorem prime_exists_of_hybrid_cyclicWide_exactNarrow {N z h Q_split W : ℕ}
    (hhz : h ≤ z) (hzQ : z ≤ Q_split) (hQN : Q_split ≤ N)
    (hW : 1 ≤ W) (hW_le : ∀ p : ℕ, Nat.Prime p → p ∣ W → p ≤ h)
    (hlt : (∑ q ∈ (Finset.Ioc z Q_split).filter Nat.Prime,
        cyclicCoprimeMax W (((N + 1) * (N + 1) - 1) / q - N * N / q)) +
      (∑ q ∈ (Finset.Ioc Q_split N).filter Nat.Prime, (cofactorClearSet N h q).card) <
      (headSurvivors N z).card) : ∃ p ∈ shellIoc N, Nat.Prime p := by
  obtain ⟨hu, hd⟩ := Ioc_filter_union_disjoint (P := Nat.Prime) hzQ hQN
  have hsplit : headAlignedDebit N z h =
      (∑ q ∈ (Finset.Ioc z Q_split).filter Nat.Prime, (cofactorClearSet N h q).card) +
      (∑ q ∈ (Finset.Ioc Q_split N).filter Nat.Prime, (cofactorClearSet N h q).card) := by
    unfold headAlignedDebit; rw [hu, Finset.sum_union hd]
  have hwide := Finset.sum_le_sum (s := (Finset.Ioc z Q_split).filter Nat.Prime) fun q _ =>
    cofactorClearSet_card_le_cyclicCoprimeMax (N := N) (h := h) (q := q) hW hW_le
  exact prime_exists_of_headAlignedDebit_lt hhz (by linarith)

def mertensProdQ (z : ℕ) : ℚ := ∏ p ∈ (Finset.Icc 2 z).filter Nat.Prime, (1 - (1 : ℚ) / (p : ℚ))
def errHeadQ (N z : ℕ) : ℚ := ((headSurvivors N z).card : ℚ) - 2 * (N : ℚ) * mertensProdQ z
def errDebitQ (N z : ℕ) : ℚ :=
  (headAlignedDebit N z z : ℚ) -
    2 * (N : ℚ) * mertensProdQ z * (∑ q ∈ (Finset.Ioc z N).filter Nat.Prime, (1 : ℚ) / (q : ℚ))

/-- **Pure-`ℚ` Exact Mertens Margin Identity (`Run 21 B2`):** -/
theorem legendre_mertens_margin_rat_identity (N z : ℕ) :
    ((headSurvivors N z).card : ℚ) - (headAlignedDebit N z z : ℚ) =
      2 * (N : ℚ) * mertensProdQ z * (1 - ∑ q ∈ (Finset.Ioc z N).filter Nat.Prime, (1 : ℚ) / (q : ℚ)) -
      (errDebitQ N z - errHeadQ N z) := by unfold errHeadQ errDebitQ; ring
/-- Prime-existence corollary of the pure-`ℚ` Mertens margin decomposition. -/
theorem prime_exists_of_mertens_margin_rat {N z : ℕ}
    (hmargin : errDebitQ N z - errHeadQ N z <
      2 * (N : ℚ) * mertensProdQ z * (1 - ∑ q ∈ (Finset.Ioc z N).filter Nat.Prime, (1 : ℚ) / (q : ℚ))) :
    ∃ p ∈ shellIoc N, Nat.Prime p := by
  have hid := legendre_mertens_margin_rat_identity N z
  exact prime_exists_of_headAlignedDebit_lt (le_refl z)
    (Nat.cast_lt.mp (by linarith : (headAlignedDebit N z z : ℚ) < ((headSurvivors N z).card : ℚ)))
/-- **All-`N` Pure-`ℕ` Linear-Sieve `u < 3` Impossibility (`Run 21 Audit`):** `N < q^2 → 4 N < h^6 → 2 N < q h^3`. -/
theorem two_mul_lt_mul_cube_of_sq_and_pow_six {N q h : ℕ} (hq : N < q ^ 2) (hh : 4 * N < h ^ 6) :
    2 * N < q * h ^ 3 := by
  have hsq : (2 * N) ^ 2 < (q * h ^ 3) ^ 2 := by
    have hmul := lt_of_le_of_lt (Nat.mul_le_mul_left N (le_of_lt hh))
      (Nat.mul_lt_mul_of_pos_right hq (lt_of_le_of_lt (Nat.zero_le _) hh))
    have hlhs : (2 * N) ^ 2 = N * (4 * N) := by ring
    have hrhs : (q * h ^ 3) ^ 2 = q ^ 2 * h ^ 6 := by ring
    rwa [hlhs, hrhs]
  by_contra hle; exact Nat.not_lt_of_ge (Nat.pow_le_pow_left (Nat.le_of_not_gt hle) 2) hsq

-- SECTION 4: NEWTON-SHIFT PHASE CARRY, HIGH-OWNER RIGIDITY & `H`-SHELL TELESCOPE
def newtonShiftPhase (N D j : ℕ) : ℕ := 1 + (j + D - (2 * N + 1) % D - 1) % D

/-- Exact modular conservation of `newtonShiftPhase` for every modulus `D ≥ 1`. -/
theorem newton_shift_phase_carry_mod {L N D j : ℕ} (hD : 1 ≤ D) :
    ((L + 2 * N + 1) + newtonShiftPhase N D j) % D = (L + j) % D := by
  unfold newtonShiftPhase; set r := (2 * N + 1) % D; set k := j + D - r - 1
  have hsub : k + r + 1 = j + D := by
    dsimp only [k]; rw [Nat.sub_sub, add_assoc, Nat.sub_add_cancel (le_trans (Nat.mod_lt (2 * N + 1) hD) (Nat.le_add_left D j))]
  have hmod1 : ∀ x y : ℕ, (x + y % D) % D = (x + y) % D := fun x y => by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  calc ((L + 2 * N + 1) + (1 + k % D)) % D = ((L + 2 * N + 1 + 1) + k % D) % D := by congr 1; ring
    _ = ((L + 2 * N + 1 + 1) + k) % D := hmod1 _ _
    _ = ((L + k + 1) + (2 * N + 1)) % D := by congr 1; ring
    _ = ((L + k + 1) + r) % D := (hmod1 _ _).symm
    _ = ((L + j) + D) % D := by congr 1; linarith
    _ = (L + j) % D := Nat.add_mod_right (L + j) D
/-- **Newton-Shift Phase Carry Equivalence (`Legendre_Prime_Newton_Shift` / Run 20 `A1`):** -/
theorem newton_shift_phase_carry_iff {L N D j : ℕ} (hD : 1 ≤ D) :
    (L + j) % D = 0 ↔ ((L + 2 * N + 1) + newtonShiftPhase N D j) % D = 0 := by rw [newton_shift_phase_carry_mod hD]
/-- **Newton-Shift Source Birth:** at `p = N + 1`, `p * (p + 2) = (p + 1)^2 - 1 ∈ shellIoc (N + 1)`. -/
theorem newton_shift_source_birth {N p : ℕ} (hp : p = N + 1) :
    p * (p + 2) = (p + 1) * (p + 1) - 1 ∧ p * (p + 2) ∈ shellIoc (N + 1) := by
  have hid : p * (p + 2) = (p + 1) * (p + 1) - 1 := Nat.eq_sub_of_add_eq (by ring)
  exact ⟨hid, Finset.mem_Ioc.mpr ⟨by subst hp; nlinarith, by subst hp; rw [hid]⟩⟩

/-- **High-Owner Semiprime Rigidity (`R20-POS-A3-HIGH`):** `q^3 > (N + 1)^2 - 1` forces `m / q` prime. -/
theorem high_owner_semiprime_rigidity {N z q m : ℕ} (hN : 2 ≤ N)
    (hq3 : (N + 1) * (N + 1) - 1 < q ^ 3)
    (hm : m ∈ headSurvivors N z) (hcomp : ¬ Nat.Prime m) (hmin : m.minFac = q) : Nat.Prime (m / q) := by
  subst hmin; obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1
  have hm2 : 2 ≤ m := by nlinarith
  have hq_pr : Nat.Prime m.minFac := Nat.minFac_prime (by linarith)
  have hmul : m.minFac * (m / m.minFac) = m := Nat.mul_div_cancel' (Nat.minFac_dvd m)
  have hu2 : 2 ≤ m / m.minFac := by
    by_contra hlt; have hu1 := Nat.le_of_lt_succ (Nat.lt_of_not_ge hlt)
    cases hdiv : m / m.minFac with
    | zero => rw [hdiv, mul_zero] at hmul; linarith
    | succ k => have hk0 : k = 0 := by linarith
                rw [hdiv, hk0, zero_add, mul_one] at hmul; exact hcomp (hmul ▸ hq_pr)
  by_contra hnp
  have hu_sq := (gate1_minFac_sq_le_of_composite hu2 hnp).1
  have hur_pr : Nat.Prime (m / m.minFac).minFac := Nat.minFac_prime (by linarith)
  have hq_le := Nat.minFac_le_of_dvd hur_pr.two_le (dvd_trans (Nat.minFac_dvd _) ⟨m.minFac, by rw [mul_comm, hmul]⟩)
  have hcube_le : m.minFac ^ 3 ≤ m := by
    calc m.minFac ^ 3 = m.minFac * (m.minFac * m.minFac) := by ring
      _ ≤ m.minFac * (m / m.minFac) := Nat.mul_le_mul_left _ (le_trans (Nat.mul_le_mul hq_le hq_le) hu_sq)
      _ = m := hmul
  exact Nat.not_lt_of_ge (le_trans hcube_le hhi) hq3

def squareSeamHit (h q M : ℕ) : ℕ := if q ∣ M * M ∧ headClearPred h (M * M / q) then 1 else 0

private theorem single_shell_cofactor_add_seam {M h q : ℕ} (hq : 1 ≤ q) :
    (cofactorClearSet M h q).card + squareSeamHit h q (M + 1) =
      ((Finset.Ioc (M * M / q) ((M + 1) * (M + 1) / q)).filter (headClearPred h)).card := by
  let X := (M + 1) * (M + 1)
  have hXpos : 1 ≤ X := by dsimp [X]; nlinarith
  have hMX : M * M ≤ X - 1 := Nat.le_sub_of_add_le (by dsimp [X]; nlinarith)
  unfold cofactorClearSet squareSeamHit
  change ((Finset.Ioc (M * M / q) ((X - 1) / q)).filter (headClearPred h)).card +
    (if q ∣ X ∧ headClearPred h (X / q) then 1 else 0) =
    ((Finset.Ioc (M * M / q) (X / q)).filter (headClearPred h)).card
  by_cases hdvd : q ∣ X
  · obtain ⟨k, hk⟩ := hdvd
    have hk_pos : 1 ≤ k := by by_contra h0; rw [Nat.eq_zero_of_not_pos h0, mul_zero] at hk; linarith
    have hdivX : X / q = k := by rw [hk, Nat.mul_div_cancel_left k hq]
    have hdivPred : (X - 1) / q = k - 1 := by
      have hrew : X - 1 = q * (k - 1) + (q - 1) := by
        have := Nat.sub_add_cancel hk_pos; have := Nat.sub_add_cancel hq; have := Nat.sub_add_cancel hXpos; nlinarith
      rw [hrew, Nat.mul_add_div hq, Nat.div_eq_of_lt (Nat.sub_lt hq Nat.one_pos), add_zero]
    have hpred_lt : (X - 1) / q < X / q := by rw [hdivX, hdivPred]; exact Nat.sub_lt hk_pos Nat.one_pos
    have hIoc_eq : Finset.Ioc (M * M / q) (X / q) = insert (X / q) (Finset.Ioc (M * M / q) ((X - 1) / q)) := by
      ext u; simp only [Finset.mem_insert, Finset.mem_Ioc]
      exact ⟨fun ⟨hlo, hhi⟩ => if hu : u = X / q then Or.inl hu else Or.inr ⟨hlo, by
          rw [hdivPred]; exact Nat.le_sub_one_of_lt (lt_of_le_of_ne (hdivX ▸ hhi) (hdivX ▸ hu))⟩,
        fun h => h.elim (fun hu => by rw [hu]; exact ⟨lt_of_le_of_lt (Nat.div_le_div_right hMX) hpred_lt, le_rfl⟩)
          (fun ⟨hlo, hhi⟩ => ⟨hlo, le_trans hhi (le_of_lt hpred_lt)⟩)⟩
    have hdvd' : q ∣ X := ⟨k, hk⟩; rw [hIoc_eq, Finset.filter_insert]
    by_cases hclr : headClearPred h (X / q)
    · have hnotf : X / q ∉ (Finset.Ioc (M * M / q) ((X - 1) / q)).filter (headClearPred h) := fun hm =>
        Nat.not_lt_of_ge (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1).2 hpred_lt
      simp only [hdvd', hclr, and_self, ↓reduceIte, Finset.card_insert_of_notMem hnotf]
    · simp only [hclr, and_false, ↓reduceIte, add_zero]
  · have hrem_pos : 1 ≤ X % q := by by_contra h0; exact hdvd (Nat.dvd_of_mod_eq_zero (Nat.eq_zero_of_not_pos h0))
    have hdiv_eq : (X - 1) / q = X / q := by
      have hrew : X - 1 = q * (X / q) + (X % q - 1) := by
        have := (Nat.div_add_mod X q).symm; have := Nat.sub_add_cancel hXpos; have := Nat.sub_add_cancel hrem_pos; linarith
      rw [hrew, Nat.mul_add_div hq, Nat.div_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt X hq)), add_zero]
    simp only [hdiv_eq, hdvd, false_and, ↓reduceIte, add_zero]

/-- **Exact `H`-Shell Cofactor-Interval Telescope (`Run 21 B3`):** telescopes `cofactorClearSet` + square-seam hits across `range H`. -/
theorem sum_range_cofactorClearSet_telescope {N H h q : ℕ} (hq : 1 ≤ q) :
    (∑ j ∈ Finset.range H, (cofactorClearSet (N + j) h q).card) +
      (∑ j ∈ Finset.range H, squareSeamHit h q (N + j + 1)) =
    ((Finset.Ioc (N * N / q) ((N + H) * (N + H) / q)).filter (headClearPred h)).card := by
  induction H with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hstep := single_shell_cofactor_add_seam (M := N + k) (h := h) hq
    obtain ⟨hu, hd⟩ := Ioc_filter_union_disjoint (P := headClearPred h)
      (Nat.div_le_div_right (Nat.mul_le_mul (Nat.le_add_right N k) (Nat.le_add_right N k)))
      (Nat.div_le_div_right (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)))
    have hcomb := congrArg Finset.card hu; rw [Finset.card_union_of_disjoint hd] at hcomb
    rw [show N + (k + 1) = N + k + 1 from (Nat.add_assoc N k 1).symm]; linarith

end

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreHeadAlignedPulseAndPhaseFreeWideBridge

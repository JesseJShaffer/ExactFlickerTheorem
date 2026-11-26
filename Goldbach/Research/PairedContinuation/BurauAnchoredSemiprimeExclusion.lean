import Goldbach.Research.PairedContinuation.FactorialCosetOMCRatchet

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.BurauAnchoredSemiprimeExclusion

open ExactFlickerTheorem.PrimePulseGenerator.FactorialPrimorialGeneratorSource
  (factorialExec)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Mod12SquareImmunityAndF37
  (HasGoldbachPair)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.FactorialCosetOMCRatchet
  (omcWitnessPA FactorialCosetSteppingSurvivalGate
   binary_goldbach_of_factorial_coset_stepping_above_fact7_sq
   binary_goldbach_of_factorial_coset_stepping_above_fact6_sq)

/-!
# Burau Anchored Max-Gap & Quadratic Energy Semiprime Exclusion (`P3-E07/E08`, `P4-E07..E09`, `P2-E07`)

Main-chain `LAW-5`-clean (`< 900` lines, pure `ℕ`/`ℤ`, zero forbidden tokens/overrides) formalization
of the spatial Burau semiprime-exclusion certificates from `ES-Calculations-Research`:
1. **Square-Root-Screened Carrier & Coarse Semiprime Catalog (`P1-E05..E08`):**
   Every screened radius `r ∈ burauScreenedRadii M` has a prime lower endpoint `M - r` and either
   a prime upper endpoint `M + r` (giving a `PA-PA` Goldbach witness) or a rough semiprime
   `M + r = p * q` (`√M < p ≤ q`, `gcd(p * q, M) = 1`) in `burauSemiprimeCatalog M`.
2. **Anchored Max-Gap Exclusion Certificate (`P3-E07`):**
   Augmenting `R` and `S` with shared physical boundary markers `0` and `H = M - 2`,
   `D_R < D_S` strictly forces a screened radius `r ∈ R \ S` — certifying `HasGoldbachPair (2 * M)`
   purely from gap geometry without comparing total populations.
3. **Quadratic Burau Gap-Energy Exclusion Certificate (`P3-E08`):**
   Because `D_R ^ 2 ≤ ℰ_R = ∑ δ_i ^ 2`, `ℰ_R < D_S ^ 2` immediately forces `HasGoldbachPair (2 * M)`.
4. **Local Burau Crossing Energy Drop (`P3-E01..E06`), Valuation-Depth Lock (`P4-E07..E09`) &
   Class-420k Activation Window (`P2-E07`, `P3-E03`):**
   Exact local Burau operator `burauLocal3`, crossing energy drop `2 * (s₂ - s₃) * (s₄ - s₁)`,
   coalescence gain `2 * a * b`, same-owner radius stride `2 * p ∣ r₂ - r₁`, square-vs-mixed
   exact `p`-adic depth `1`, and counter-moving trajectory collision `420 * k = a + p * q`.
5. **Direct Main-Chain Capstone Wiring:**
   Connects directly into `FactorialCosetOMCRatchet.FactorialCosetSteppingSurvivalGate` and the
   `(7!)^2 = 25,401,600` / `(6!)^2 = 518,400` Goldbach capstones.
-/

-- ============================================================================
-- Section 1: Square-Root-Screened Carrier & Semiprime Catalog (`P1-E05..E08`)
-- ============================================================================

/-- Proper prime divisor strike `p ∣ n ∧ p < n` (retains prime self-placements `n = p`). -/
def burauProperStrike (p n : ℕ) : Prop :=
  p.Prime ∧ p ∣ n ∧ p < n

instance (p n : ℕ) : Decidable (burauProperStrike p n) :=
  inferInstanceAs (Decidable (p.Prime ∧ p ∣ n ∧ p < n))

/-- Square-root-screened primitive physical radius carrier `R_M = concreteKb M` (`P1-E05`). -/
def burauScreenedRadii (M : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (M - 3)).filter fun r =>
    (M - r) % 2 = 1 ∧
    Nat.Coprime M r ∧
    ∀ p ∈ Finset.Icc 2 (Nat.sqrt M), p.Prime →
      ¬ burauProperStrike p (M - r) ∧ ¬ burauProperStrike p (M + r)

/-- Independent coarse rough-semiprime obstruction catalog `S_M` (`P1-E07`). -/
def burauSemiprimeCatalog (M : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (M - 3)).filter fun r =>
    ∃ p ∈ Finset.Icc (Nat.sqrt M + 1) (M + r),
      p.Prime ∧ p ∣ (M + r) ∧ p ≤ (M + r) / p ∧
      ((M + r) / p).Prime ∧ Nat.Coprime (M + r) M

/-- **`P1-E06` Screened Lower Primality & Rough Upper Semiprime Classification:**
    For every `M ≥ 4` and `r ∈ burauScreenedRadii M`:
    1. `M - r` is prime (`P-A`).
    2. If `M + r` is composite, then `r ∈ burauSemiprimeCatalog M`, i.e. `M + r = p * q` with
       primes `√M < p ≤ q` and `gcd(M + r, M) = 1`. -/
theorem burauScreened_lower_prime_and_upper_semiprime {M r : ℕ} (hM : 4 ≤ M)
    (hr : r ∈ burauScreenedRadii M) :
    (M - r).Prime ∧ (¬ (M + r).Prime → r ∈ burauSemiprimeCatalog M) := by
  obtain ⟨hrIcc, _, hcop, hscreen⟩ := Finset.mem_filter.mp hr
  obtain ⟨hr1, hrhi⟩ := Finset.mem_Icc.mp hrIcc
  have hL3 : 3 ≤ M - r := by lia
  have hU5 : 5 ≤ M + r := by lia
  have hL_prime : (M - r).Prime := by
    by_contra hnp
    set p := (M - r).minFac
    have hp_pr : p.Prime := Nat.minFac_prime (by lia)
    have hp_dvd : p ∣ M - r := Nat.minFac_dvd (M - r)
    have hp_sq : p ^ 2 ≤ M - r := Nat.minFac_sq_le_self (by lia) hnp
    have hp_le_sqrt : p ≤ Nat.sqrt M :=
      Nat.le_sqrt.mpr (by rw [← sq]; exact le_trans hp_sq (Nat.sub_le M r))
    have hp_lt : p < M - r := by nlinarith [hp_pr.two_le]
    have hmem : p ∈ Finset.Icc 2 (Nat.sqrt M) := Finset.mem_Icc.mpr ⟨hp_pr.two_le, hp_le_sqrt⟩
    exact (hscreen p hmem hp_pr).1 ⟨hp_pr, hp_dvd, hp_lt⟩
  refine ⟨hL_prime, fun hUnp => ?_⟩
  set p := (M + r).minFac
  set q := (M + r) / p
  have hp_pr : p.Prime := Nat.minFac_prime (by lia)
  have hp_dvd : p ∣ M + r := Nat.minFac_dvd (M + r)
  have hpq : p * q = M + r := Nat.mul_div_cancel' hp_dvd
  have hp_sq : p ^ 2 ≤ M + r := Nat.minFac_sq_le_self (by lia) hUnp
  have hp_lt : p < M + r := by nlinarith [hp_pr.two_le]
  have hp_gt_sqrt : Nat.sqrt M < p := by
    by_contra hle
    have hp_le : p ≤ Nat.sqrt M := Nat.le_of_not_lt hle
    have hmem : p ∈ Finset.Icc 2 (Nat.sqrt M) := Finset.mem_Icc.mpr ⟨hp_pr.two_le, hp_le⟩
    exact (hscreen p hmem hp_pr).2 ⟨hp_pr, hp_dvd, hp_lt⟩
  have hp_le_q : p ≤ q := by
    have : p * p ≤ p * q := by rw [hpq]; simpa [sq] using hp_sq
    exact le_of_mul_le_mul_left this hp_pr.pos
  have hsqrt_ge2 : 2 ≤ Nat.sqrt M := Nat.le_sqrt.mpr (by lia)
  have hM_lt_succ_sq : M < (Nat.sqrt M + 1) ^ 2 := by
    simpa [sq] using Nat.lt_succ_sqrt M
  have hq_prime : q.Prime := by
    by_contra hqnp
    have hq2 : 2 ≤ q := le_trans hp_pr.two_le hp_le_q
    set d := q.minFac
    have hd_pr : d.Prime := Nat.minFac_prime (by lia)
    have hd_dvd_q : d ∣ q := Nat.minFac_dvd q
    have hd_dvd_U : d ∣ M + r := dvd_trans hd_dvd_q ⟨p, by rw [← hpq, mul_comm]⟩
    have hp_le_d : p ≤ d := Nat.minFac_le_of_dvd hd_pr.two_le hd_dvd_U
    have hd_sq : d ^ 2 ≤ q := Nat.minFac_sq_le_self (by lia) hqnp
    have hp_sq_le_q : p ^ 2 ≤ q := le_trans (Nat.pow_le_pow_left hp_le_d 2) hd_sq
    have hp3_le_U : p ^ 3 ≤ M + r := by
      calc p ^ 3 = p * p ^ 2 := by ring
      _ ≤ p * q := Nat.mul_le_mul_left p hp_sq_le_q
      _ = M + r := hpq
    have hp_ge : Nat.sqrt M + 1 ≤ p := hp_gt_sqrt
    have hcube_gt : 2 * M < (Nat.sqrt M + 1) ^ 3 := by
      have h3 : 3 ≤ Nat.sqrt M + 1 := by lia
      have hsq_ge : M + 1 ≤ (Nat.sqrt M + 1) ^ 2 := hM_lt_succ_sq
      calc 2 * M < 3 * (M + 1) := by lia
      _ ≤ (Nat.sqrt M + 1) * (Nat.sqrt M + 1) ^ 2 := Nat.mul_le_mul h3 hsq_ge
      _ = (Nat.sqrt M + 1) ^ 3 := by ring
    have hpow : (Nat.sqrt M + 1) ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left hp_ge 3
    lia
  have hcopU : Nat.Coprime (M + r) M := by
    simpa [Nat.coprime_add_self_left] using hcop.symm
  refine Finset.mem_filter.mpr ⟨hrIcc, p, Finset.mem_Icc.mpr ⟨hp_gt_sqrt, hp_lt.le⟩,
    hp_pr, hp_dvd, hp_le_q, hq_prime, hcopU⟩

/-- **`P1-E08` Surviving Screened Radius Yields `PA-PA` Witness & `HasGoldbachPair (2 * M)`:** -/
theorem burauScreened_sdiff_yields_goldbach {M r : ℕ} (hM : 4 ≤ M)
    (hr : r ∈ burauScreenedRadii M \ burauSemiprimeCatalog M) :
    M - r ∈ omcWitnessPA (2 * M) (Finset.Icc 3 M) ∧ HasGoldbachPair (2 * M) := by
  obtain ⟨hrR, hrNotS⟩ := Finset.mem_sdiff.mp hr
  obtain ⟨hL_pr, hU_imp⟩ := burauScreened_lower_prime_and_upper_semiprime hM hrR
  have hU_pr : (M + r).Prime := by
    by_contra hnp
    exact hrNotS (hU_imp hnp)
  obtain ⟨hrIcc, _, _, _⟩ := Finset.mem_filter.mp hrR
  obtain ⟨hr1, hrhi⟩ := Finset.mem_Icc.mp hrIcc
  have hsub : 2 * M - (M - r) = M + r := by lia
  have hmem_omc : M - r ∈ omcWitnessPA (2 * M) (Finset.Icc 3 M) := by
    unfold omcWitnessPA
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by lia, by lia⟩, hL_pr, hsub ▸ hU_pr⟩
  exact ⟨hmem_omc, ⟨M - r, by lia, by lia, hL_pr, hsub ▸ hU_pr⟩⟩

-- ============================================================================
-- Section 2: Anchored Gap Lists, Max-Gap (`P3-E07`) & Quadratic Energy (`P3-E08`)
-- ============================================================================

/-- Adjacent forward differences `[b - a, ...]` of a list of natural numbers. -/
def adjSteps : List ℕ → List ℕ
  | a :: b :: rest => (b - a) :: adjSteps (b :: rest)
  | _ => []

/-- Maximum step in a list of steps (`0` on empty list). -/
def maxStep (ds : List ℕ) : ℕ :=
  ds.foldr max 0

/-- Quadratic Burau gap energy `ℰ = ∑ d_i ^ 2`. -/
def quadEnergy (ds : List ℕ) : ℕ :=
  (ds.map (fun d => d * d)).sum

/-- Sorted list of `S` augmented with shared boundary markers `0` and `H`. -/
def anchoredSorted (H : ℕ) (S : Finset ℕ) : List ℕ :=
  (insert 0 (insert H S)).sort (· ≤ ·)

theorem mem_le_maxStep {ds : List ℕ} {d : ℕ} (hd : d ∈ ds) : d ≤ maxStep ds := by
  induction ds with
  | nil => cases hd
  | cons x xs ih =>
    simp only [maxStep, List.foldr_cons]
    rcases List.mem_cons.mp hd with rfl | hmem
    · exact le_max_left _ _
    · exact le_trans (ih hmem) (le_max_right _ _)

theorem mem_sq_le_quadEnergy {ds : List ℕ} {d : ℕ} (hd : d ∈ ds) : d ^ 2 ≤ quadEnergy ds := by
  induction ds with
  | nil => cases hd
  | cons x xs ih =>
    simp only [quadEnergy, List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hd with rfl | hmem
    · rw [sq]; exact Nat.le_add_right _ _
    · exact le_trans (ih hmem) (Nat.le_add_left _ _)

theorem exists_mem_eq_maxStep {ds : List ℕ} (hpos : 0 < maxStep ds) :
    ∃ d ∈ ds, d = maxStep ds := by
  induction ds with
  | nil => simp [maxStep] at hpos
  | cons x xs ih =>
    simp only [maxStep, List.foldr_cons] at hpos ⊢
    rcases le_total x (xs.foldr max 0) with hle | hle
    · rw [max_eq_right hle] at hpos ⊢
      obtain ⟨d, hmem, heq⟩ := ih hpos
      exact ⟨d, List.mem_cons_of_mem x hmem, heq⟩
    · rw [max_eq_left hle]
      exact ⟨x, List.mem_cons_self, rfl⟩

/-- **`D_R ^ 2 ≤ ℰ_R`:** Maximum adjacent step squared never exceeds quadratic gap energy. -/
theorem maxStep_sq_le_quadEnergy (ds : List ℕ) : (maxStep ds) ^ 2 ≤ quadEnergy ds := by
  rcases Nat.eq_zero_or_pos (maxStep ds) with h0 | hpos
  · rw [h0]; exact Nat.zero_le _
  · obtain ⟨d, hmem, heq⟩ := exists_mem_eq_maxStep hpos
    rw [← heq]
    exact mem_sq_le_quadEnergy hmem

/-- Every step `d ∈ adjSteps L` comes from an actual consecutive pair `(a, c)` in `L`
    with no element of `L` strictly between `a` and `c` (when `L` is strictly increasing). -/
theorem exists_consecutive_of_mem_adjSteps {L : List ℕ} {d : ℕ}
    (hsort : L.Pairwise (· < ·)) (hd : d ∈ adjSteps L) :
    ∃ a c : ℕ, a ∈ L ∧ c ∈ L ∧ a < c ∧ c - a = d ∧
      ∀ x ∈ L, ¬ (a < x ∧ x < c) := by
  induction L with
  | nil => cases hd
  | cons u rest ih =>
    cases rest with
    | nil => cases hd
    | cons v tail =>
      simp only [adjSteps, List.mem_cons] at hd
      obtain ⟨hu_lt, hv_pw⟩ := List.pairwise_cons.mp hsort
      have huv : u < v := hu_lt v List.mem_cons_self
      rcases hd with rfl | hmem
      · refine ⟨u, v, List.mem_cons_self, List.mem_cons_of_mem u List.mem_cons_self, huv, rfl, ?_⟩
        intro x hx hbet
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact lt_irrefl _ hbet.1
        · rcases List.mem_cons.mp hx' with rfl | hx''
          · exact lt_irrefl _ hbet.2
          · have hvx : v < x := (List.pairwise_cons.mp hv_pw).1 x hx''
            lia
      · obtain ⟨a, c, ha, hc, hac, hdiff, hnone⟩ := ih hv_pw hmem
        refine ⟨a, c, List.mem_cons_of_mem u ha, List.mem_cons_of_mem u hc, hac, hdiff, ?_⟩
        intro x hx hbet
        rcases List.mem_cons.mp hx with hxu | hx'
        · rw [hxu] at hbet
          have hua : u < a := hu_lt a ha
          lia
        · exact hnone x hx' hbet

/-- **Core Open-Interval Gap Lemma:** If a strictly increasing list `L` brackets `[a, c]`
    (`∃ x ∈ L, x ≤ a` and `∃ y ∈ L, c ≤ y`) and `maxStep (adjSteps L) < c - a`, then `L`
    MUST contain a point strictly inside `(a, c)`. -/
theorem exists_mem_open_of_maxStep_lt :
    ∀ (L : List ℕ) (a c : ℕ),
      L.Pairwise (· < ·) →
      (∃ x ∈ L, x ≤ a) →
      (∃ y ∈ L, c ≤ y) →
      maxStep (adjSteps L) < c - a →
      ∃ r ∈ L, a < r ∧ r < c
  | [], _, _, _, ⟨_, hx, _⟩, _, _ => False.elim (List.not_mem_nil hx)
  | [u], a, c, _, ⟨x, hx, hxa⟩, ⟨y, hy, hcy⟩, hlt => by
    have hxu : x = u := List.mem_singleton.mp hx
    have hyu : y = u := List.mem_singleton.mp hy
    subst hxu; subst hyu
    lia
  | u :: v :: rest, a, c, hsort, ⟨x, hx, hxa⟩, ⟨y, hy, hcy⟩, hlt => by
    obtain ⟨hu_lt, hv_pw⟩ := List.pairwise_cons.mp hsort
    have huv : u < v := hu_lt v List.mem_cons_self
    have hstep_le : v - u ≤ maxStep (adjSteps (u :: v :: rest)) :=
      mem_le_maxStep (by simp [adjSteps])
    have htail_le : maxStep (adjSteps (v :: rest)) ≤ maxStep (adjSteps (u :: v :: rest)) := by
      simp only [adjSteps, maxStep, List.foldr_cons]
      exact le_max_right _ _
    rcases le_or_gt v a with hva | hav
    · have hy' : ∃ y' ∈ v :: rest, c ≤ y' := by
        rcases List.mem_cons.mp hy with rfl | hyr
        · lia
        · exact ⟨y, hyr, hcy⟩
      obtain ⟨r, hr, hbet⟩ := exists_mem_open_of_maxStep_lt (v :: rest) a c hv_pw
        ⟨v, List.mem_cons_self, hva⟩ hy' (lt_of_le_of_lt htail_le hlt)
      exact ⟨r, List.mem_cons_of_mem u hr, hbet⟩
    · rcases lt_or_ge v c with hvc | hcv
      · exact ⟨v, List.mem_cons_of_mem u List.mem_cons_self, hav, hvc⟩
      · have hxu : u ≤ a := by
          rcases List.mem_cons.mp hx with rfl | hxr
          · exact hxa
          · rcases List.mem_cons.mp hxr with rfl | hxt
            · lia
            · have hvx : v < x := (List.pairwise_cons.mp hv_pw).1 x hxt
              lia
        lia

private theorem anchoredSorted_pairwise_lt (H : ℕ) (S : Finset ℕ) :
    (anchoredSorted H S).Pairwise (· < ·) := by
  unfold anchoredSorted
  have hle : ((insert 0 (insert H S)).sort (· ≤ ·)).Pairwise (· ≤ ·) :=
    Finset.pairwise_sort (insert 0 (insert H S)) (· ≤ ·)
  have hnd : ((insert 0 (insert H S)).sort (· ≤ ·)).Nodup :=
    Finset.sort_nodup (insert 0 (insert H S)) (· ≤ ·)
  exact (hle.and hnd).imp (fun h => lt_of_le_of_ne h.1 h.2)

private theorem mem_anchoredSorted_iff {H : ℕ} {S : Finset ℕ} {x : ℕ} :
    x ∈ anchoredSorted H S ↔ x = 0 ∨ x = H ∨ x ∈ S := by
  unfold anchoredSorted
  rw [Finset.mem_sort, Finset.mem_insert, Finset.mem_insert]

/-- **General Anchored Max-Gap Exclusion (`P3-E07`, Pure Set-Theoretic Version):**
    For any finite sets `R, S ⊆ (0, H)`, if `D_R < D_S` on their `{0, H}`-anchored sorted lists,
    then `R \ S` is nonempty! -/
theorem anchored_maxGap_exclusion_general {H : ℕ} {R S : Finset ℕ}
    (hR : ∀ r ∈ R, 0 < r ∧ r < H)
    (hS : ∀ s ∈ S, 0 < s ∧ s < H)
    (hgap : maxStep (adjSteps (anchoredSorted H R)) <
            maxStep (adjSteps (anchoredSorted H S))) :
    (R \ S).Nonempty := by
  have hposS : 0 < maxStep (adjSteps (anchoredSorted H S)) := lt_of_le_of_lt (Nat.zero_le _) hgap
  obtain ⟨d, hd_mem, hd_eq⟩ := exists_mem_eq_maxStep hposS
  obtain ⟨a, c, ha, hc, hac, hdiff, hnone⟩ :=
    exists_consecutive_of_mem_adjSteps (anchoredSorted_pairwise_lt H S) hd_mem
  have hc_le_H : c ≤ H := by
    rcases mem_anchoredSorted_iff.mp hc with rfl | rfl | hcs
    · exact Nat.zero_le _
    · exact le_rfl
    · exact (hS c hcs).2.le
  have h0_memR : 0 ∈ anchoredSorted H R := mem_anchoredSorted_iff.mpr (Or.inl rfl)
  have hH_memR : H ∈ anchoredSorted H R := mem_anchoredSorted_iff.mpr (Or.inr (Or.inl rfl))
  have hlt_diff : maxStep (adjSteps (anchoredSorted H R)) < c - a := by
    rw [hdiff, hd_eq]; exact hgap
  obtain ⟨r, hrL, hbet⟩ := exists_mem_open_of_maxStep_lt (anchoredSorted H R) a c
    (anchoredSorted_pairwise_lt H R) ⟨0, h0_memR, Nat.zero_le a⟩ ⟨H, hH_memR, hc_le_H⟩ hlt_diff
  have hrR : r ∈ R := by
    rcases mem_anchoredSorted_iff.mp hrL with rfl | rfl | hrS
    · lia
    · lia
    · exact hrS
  have hrNotS : r ∉ S := fun hrS =>
    hnone r (mem_anchoredSorted_iff.mpr (Or.inr (Or.inr hrS))) hbet
  exact ⟨r, Finset.mem_sdiff.mpr ⟨hrR, hrNotS⟩⟩

/-- **`P3-E07` Main-Chain Burau Anchored Max-Gap Semiprime Exclusion Theorem:**
    For any `M ≥ 4` (`H = M - 2`), if the maximum adjacent step of the anchored coarse semiprime
    catalog strictly exceeds that of the anchored screened radius carrier (`D_R < D_S`),
    then `burauScreenedRadii M \ burauSemiprimeCatalog M` is nonempty and `HasGoldbachPair (2 * M)`! -/
theorem burau_anchored_maxGap_exclusion {M : ℕ} (hM : 4 ≤ M)
    (hgap : maxStep (adjSteps (anchoredSorted (M - 2) (burauScreenedRadii M))) <
            maxStep (adjSteps (anchoredSorted (M - 2) (burauSemiprimeCatalog M)))) :
    (burauScreenedRadii M \ burauSemiprimeCatalog M).Nonempty ∧ HasGoldbachPair (2 * M) := by
  have hR : ∀ r ∈ burauScreenedRadii M, 0 < r ∧ r < M - 2 := by
    intro r hr
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1
    lia
  have hS : ∀ s ∈ burauSemiprimeCatalog M, 0 < s ∧ s < M - 2 := by
    intro s hs
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1
    lia
  have hne := anchored_maxGap_exclusion_general hR hS hgap
  obtain ⟨r, hr⟩ := hne
  exact ⟨⟨r, hr⟩, (burauScreened_sdiff_yields_goldbach hM hr).2⟩

/-- **`P3-E08` Main-Chain Burau Quadratic Gap-Energy Semiprime Exclusion Theorem:**
    If the quadratic gap energy `ℰ_R` of the anchored screened carrier is strictly smaller than
    `D_S ^ 2` (or any proved upper bound `B_R ≥ ℰ_R` satisfies `B_R < D_S ^ 2`), then
    `HasGoldbachPair (2 * M)`! -/
theorem burau_quadratic_energy_exclusion {M : ℕ} (hM : 4 ≤ M)
    (henergy : quadEnergy (adjSteps (anchoredSorted (M - 2) (burauScreenedRadii M))) <
               (maxStep (adjSteps (anchoredSorted (M - 2) (burauSemiprimeCatalog M)))) ^ 2) :
    (burauScreenedRadii M \ burauSemiprimeCatalog M).Nonempty ∧ HasGoldbachPair (2 * M) := by
  have hsq := maxStep_sq_le_quadEnergy (adjSteps (anchoredSorted (M - 2) (burauScreenedRadii M)))
  have hlt_sq :
      (maxStep (adjSteps (anchoredSorted (M - 2) (burauScreenedRadii M)))) ^ 2 <
      (maxStep (adjSteps (anchoredSorted (M - 2) (burauSemiprimeCatalog M)))) ^ 2 :=
    lt_of_le_of_lt hsq henergy
  have hgap :
      maxStep (adjSteps (anchoredSorted (M - 2) (burauScreenedRadii M))) <
      maxStep (adjSteps (anchoredSorted (M - 2) (burauSemiprimeCatalog M))) := by
    by_contra hge
    have hle := Nat.le_of_not_lt hge
    have := Nat.pow_le_pow_left hle 2
    lia
  exact burau_anchored_maxGap_exclusion hM hgap

-- ============================================================================
-- Section 3: Local Burau Crossing Energy (`P3-E01..E06`), Valuation Locks
--            (`P4-E07..E09`) & Class-420k Activation (`P2-E07`, `P3-E03`)
-- ============================================================================

/-- Local signed 3-gap Burau operator `B(τ)(d₁, d₂, d₃) = (d₁ + d₂, -τ d₂, τ d₂ + d₃)` (`P3-E01`). -/
def burauLocal3 (τ d₁ d₂ d₃ : ℤ) : ℤ × ℤ × ℤ :=
  (d₁ + d₂, -τ * d₂, τ * d₂ + d₃)

/-- **`P3-E02` / `P3-E05` / `P3-E06` Local Burau Reconstruction, Crossing Energy Drop & Coalescence:** -/
theorem burauLocal3_crossing_energy_drop_and_coalescence (s₁ s₂ s₃ s₄ a b : ℤ) :
    burauLocal3 1 (s₂ - s₁) (s₃ - s₂) (s₄ - s₃) = (s₃ - s₁, s₂ - s₃, s₄ - s₂) ∧
    ((s₂ - s₁) ^ 2 + (s₃ - s₂) ^ 2 + (s₄ - s₃) ^ 2) -
      ((s₃ - s₁) ^ 2 + (s₂ - s₃) ^ 2 + (s₄ - s₂) ^ 2) =
      2 * (s₂ - s₃) * (s₄ - s₁) ∧
    (a + b) ^ 2 - a ^ 2 - b ^ 2 = 2 * a * b := by
  refine ⟨?_, by ring, by ring⟩
  unfold burauLocal3
  ext <;> ring

/-- **`P4-E09` Local Owner-Gap Stride Lock:**
    Two distinct odd-owner semiprimes `M + r₁ = p * q₁` and `M + r₂ = p * q₂` (`r₁ < r₂`)
    must be separated by an even multiple `2 * p ∣ r₂ - r₁`, forcing `2 * p ≤ r₂ - r₁`. -/
theorem same_owner_semiprime_radius_stride {M r₁ r₂ p q₁ q₂ : ℕ}
    (hodd_q₁ : q₁ % 2 = 1) (hodd_q₂ : q₂ % 2 = 1)
    (h1 : M + r₁ = p * q₁) (h2 : M + r₂ = p * q₂) (hlt : r₁ < r₂) :
    2 * p ∣ (r₂ - r₁) ∧ 2 * p ≤ r₂ - r₁ := by
  have hp_pos : 0 < p := by
    by_contra hp0
    have : p = 0 := by lia
    subst this
    simp at h1 h2
    lia
  have hq_lt : q₁ < q₂ := by nlinarith
  have hq_even : 2 ∣ (q₂ - q₁) := by
    have hrem : (q₂ - q₁) % 2 = 0 := by lia
    exact Nat.dvd_of_mod_eq_zero hrem
  obtain ⟨k, hk⟩ := hq_even
  have hk_pos : 0 < k := by lia
  have hdiff : r₂ - r₁ = p * (q₂ - q₁) := by
    rw [Nat.mul_sub_left_distrib, ← h1, ← h2]
    lia
  have hdvd : 2 * p ∣ (r₂ - r₁) := ⟨k, by rw [hdiff, hk]; ring⟩
  refine ⟨hdvd, ?_⟩
  rw [hdiff, hk]
  nlinarith

/-- **`P4-E08` Square-vs-Mixed Semiprime Exact `p`-adic Depth `1`:**
    For distinct odd primes `p < q`, `2 * p ∣ (p * q - p ^ 2)` and `¬ (p ^ 2 ∣ (p * q - p ^ 2))`. -/
theorem square_vs_mixed_semiprime_exact_vp1 {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hp_odd : p % 2 = 1) (hq_odd : q % 2 = 1) (hlt : p < q) :
    2 * p ∣ (p * q - p ^ 2) ∧ ¬ (p ^ 2 ∣ (p * q - p ^ 2)) := by
  have hdiff : p * q - p ^ 2 = p * (q - p) := by
    rw [Nat.mul_sub_left_distrib, sq]
  have hq_even : 2 ∣ (q - p) := Nat.dvd_of_mod_eq_zero (by lia)
  obtain ⟨k, hk⟩ := hq_even
  refine ⟨⟨k, by rw [hdiff, hk]; ring⟩, ?_⟩
  intro hdvd
  rw [hdiff, sq] at hdvd
  have hp_dvd_sub : p ∣ (q - p) := (mul_dvd_mul_iff_left hp.ne_zero).mp hdvd
  have hp_dvd_q : p ∣ q := by
    have hadd : q = (q - p) + p := by lia
    rw [hadd]
    exact dvd_add hp_dvd_sub (dvd_refl p)
  rcases hq.eq_one_or_self_of_dvd p hp_dvd_q with h1 | heq
  · exact hp.ne_one h1
  · lia

/-- **`P4-E07` Valuation-Sensitive Physical Gap Law:**
    When two positions have strictly different exact `p`-adic depths `e₁ < e₂`, their separation
    `n₂ - n₁` has exact `p`-adic depth `e₁`. -/
theorem different_valuation_gap_exact_depth {p e₁ e₂ n₁ n₂ : ℕ}
    (h1 : p ^ e₁ ∣ n₁) (h1_exact : ¬ (p ^ (e₁ + 1) ∣ n₁))
    (h2 : p ^ e₂ ∣ n₂) (he : e₁ < e₂) (hn : n₁ ≤ n₂) :
    p ^ e₁ ∣ (n₂ - n₁) ∧ ¬ (p ^ (e₁ + 1) ∣ (n₂ - n₁)) := by
  have h1_le_2 : p ^ (e₁ + 1) ∣ p ^ e₂ := Nat.pow_dvd_pow p he
  have h2_succ : p ^ (e₁ + 1) ∣ n₂ := dvd_trans h1_le_2 h2
  have h2_e1 : p ^ e₁ ∣ n₂ := dvd_trans (Nat.pow_dvd_pow p (Nat.le_succ e₁)) h2_succ
  refine ⟨Nat.dvd_sub h2_e1 h1, ?_⟩
  intro hsub_dvd
  apply h1_exact
  have hsum : n₁ + (n₂ - n₁) = n₂ := Nat.add_sub_of_le hn
  exact (Nat.dvd_add_left hsub_dvd).mp (hsum.symm ▸ h2_succ)

/-- **`P2-E07` & `P3-E03` Class-420k Semiprime Activation Interval & Trajectory Collision:**
    On `E = 420 * k`, a fixed rough semiprime `p * q` (`p ≤ q`) lies in the active coarse catalog
    (`p * q ≤ 420 * k - 3` and `210 * k < p ^ 2`) iff `⌈(p * q + 3) / 420⌉ ≤ k ≤ ⌊(p ^ 2 - 1) / 210⌋`,
    and the counter-moving candidate/catalog trajectories collide iff `420 * k = a + p * q`. -/
theorem class420k_semiprime_activation_and_collision {p q k a : ℕ}
    (hp : 2 ≤ p) (hk : 1 ≤ k) (ha : a ≤ 210 * k) (hM : 210 * k ≤ p * q) :
    ((p * q ≤ 420 * k - 3 ∧ 210 * k < p ^ 2) ↔
      ((p * q + 422) / 420 ≤ k ∧ k ≤ (p ^ 2 - 1) / 210)) ∧
    ((210 * k - a = p * q - 210 * k) ↔ 420 * k = a + p * q) := by
  constructor
  · constructor
    · rintro ⟨hlo, hhi⟩
      refine ⟨?_, ?_⟩
      · exact (Nat.div_le_iff_le_mul_add_pred (by norm_num)).mpr (by lia)
      · exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (by lia)
    · rintro ⟨hlo, hhi⟩
      have h1 := (Nat.div_le_iff_le_mul_add_pred (by norm_num)).mp hlo
      have h2 := (Nat.le_div_iff_mul_le (by norm_num)).mp hhi
      refine ⟨by lia, ?_⟩
      have hp2 : 4 ≤ p ^ 2 := by nlinarith
      lia
  · lia

-- ============================================================================
-- Section 4: Direct Main-Chain Capstone Wire into `FactorialCosetOMCRatchet`
-- ============================================================================

/-- Main-chain Burau gap/energy survival gate above factorial coset `(N₀!)^2`. -/
def BurauGapOrEnergySurvivalGate (N₀ : ℕ) : Prop :=
  ∀ M : ℕ, (factorialExec N₀) ^ 2 ≤ 2 * M →
    maxStep (adjSteps (anchoredSorted (M - 2) (burauScreenedRadii M))) <
      maxStep (adjSteps (anchoredSorted (M - 2) (burauSemiprimeCatalog M))) ∨
    quadEnergy (adjSteps (anchoredSorted (M - 2) (burauScreenedRadii M))) <
      (maxStep (adjSteps (anchoredSorted (M - 2) (burauSemiprimeCatalog M)))) ^ 2

private theorem six_le_factorialExec {N₀ : ℕ} (hN : 3 ≤ N₀) : 6 ≤ factorialExec N₀ := by
  induction N₀, hN using Nat.le_induction with
  | base => norm_num [factorialExec]
  | succ k _ ih =>
    change 6 ≤ (k + 1) * factorialExec k
    exact le_trans ih (Nat.le_mul_of_pos_left _ (Nat.succ_pos k))

theorem factorialCosetStepping_of_burauGapOrEnergy {N₀ : ℕ} (hN : 3 ≤ N₀)
    (hB : BurauGapOrEnergySurvivalGate N₀) :
    FactorialCosetSteppingSurvivalGate N₀ := by
  intro E hE hEven
  obtain ⟨M, rfl⟩ := hEven
  have hM4 : 4 ≤ M := by
    have hfac6 : 6 ≤ factorialExec N₀ := six_le_factorialExec hN
    nlinarith
  have hne : (burauScreenedRadii M \ burauSemiprimeCatalog M).Nonempty := by
    rcases hB M hE with hgap | henergy
    · exact (burau_anchored_maxGap_exclusion hM4 hgap).1
    · exact (burau_quadratic_energy_exclusion hM4 henergy).1
  obtain ⟨r, hr⟩ := hne
  have hw := (burauScreened_sdiff_yields_goldbach hM4 hr).1
  have hdiv : 2 * M / 2 = M := Nat.mul_div_right M (by norm_num)
  exact ⟨Finset.Icc 3 M, by rw [hdiv], ⟨M - r, hw⟩⟩

/-- **Main-Chain Capstone (`(7!)^2 = 25,401,600`):** Discharging `BurauGapOrEnergySurvivalGate 7`
    proves binary Goldbach for all even `E ≥ 4`. -/
theorem binary_goldbach_of_burau_gap_or_energy_above_fact7_sq
    (hB : BurauGapOrEnergySurvivalGate 7) :
    ∀ E : ℕ, 4 ≤ E → 2 ∣ E → HasGoldbachPair E :=
  binary_goldbach_of_factorial_coset_stepping_above_fact7_sq
    (factorialCosetStepping_of_burauGapOrEnergy (by norm_num) hB)

/-- **Main-Chain Capstone (`(6!)^2 = 518,400`):** Discharging `BurauGapOrEnergySurvivalGate 6`
    proves binary Goldbach for all even `E ≥ 4`. -/
theorem binary_goldbach_of_burau_gap_or_energy_above_fact6_sq
    (hB : BurauGapOrEnergySurvivalGate 6) :
    ∀ E : ℕ, 4 ≤ E → 2 ∣ E → HasGoldbachPair E :=
  binary_goldbach_of_factorial_coset_stepping_above_fact6_sq
    (factorialCosetStepping_of_burauGapOrEnergy (by norm_num) hB)

#print axioms burauScreened_lower_prime_and_upper_semiprime
#print axioms burauScreened_sdiff_yields_goldbach
#print axioms maxStep_sq_le_quadEnergy
#print axioms anchored_maxGap_exclusion_general
#print axioms burau_anchored_maxGap_exclusion
#print axioms burau_quadratic_energy_exclusion
#print axioms burauLocal3_crossing_energy_drop_and_coalescence
#print axioms same_owner_semiprime_radius_stride
#print axioms square_vs_mixed_semiprime_exact_vp1
#print axioms different_valuation_gap_exact_depth
#print axioms class420k_semiprime_activation_and_collision
#print axioms factorialCosetStepping_of_burauGapOrEnergy
#print axioms binary_goldbach_of_burau_gap_or_energy_above_fact7_sq
#print axioms binary_goldbach_of_burau_gap_or_energy_above_fact6_sq

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.BurauAnchoredSemiprimeExclusion

import Goldbach.Research.PairedContinuation.BurauAnchoredSemiprimeExclusion

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.CurvedOwnerCreditAndPincerArchiveImport

open scoped BigOperators
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Mod12SquareImmunityAndF37
  (HasGoldbachPair)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.FactorialCosetOMCRatchet
  (omcWitnessPA)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.BurauAnchoredSemiprimeExclusion
  (burauProperStrike burauScreenedRadii burauSemiprimeCatalog
   burauScreened_lower_prime_and_upper_semiprime burauScreened_sdiff_yields_goldbach)

/-!
# Package 3A Archive Import: `TrackBC` Curved Owner-Cell Credit (`EQ-0367`–`0381`), `V3` Three-Window Local Pincer & `MCE-PIN-01` Unrestricted Semiprime-or-Cube Pincer

`LAW-5`-clean (`< 900` lines, pure `ℕ`/`ℤ`, zero forbidden tactics/overrides) formalization
imported from `PartialResearchData/{TrackBC_Recon, MCE-420-210}`, directly upgrading `G2.31`'s
`BurauAnchoredSemiprimeExclusion.lean`:

1. **`TrackBC` Screened-Catalog Disjoint Curved Owner-Cell Lower Credit (`EQ-0367`–`EQ-0381`):**
   - Exact conservation `|R \ S_M| + |H_c| = |R| + |X_c|` (`R = burauScreenedRadii M`,
     `H_c = screenedCatalogRadii M c`, `X_c = {r ∈ H_c : ¬ (M - r).Prime}` for `c ≤ √M`),
     delivering the minimal screened-credit adapter: ANY certified subset `S ⊆ X_c` with
     `|H_c| < |R| + |S|` guarantees `HasGoldbachPair (2 * M)`.
   - Exact curved owner-cell geometry `q^2 + ℓ^2 ≤ 2 * M` (`EQ-0376`), automatic zero-excess
     exclusion `q^2 + s^2 > 2 * M` (`EQ-0380`), and the unbounded consecutive-prime-square
     native credit family `M = (ℓ^2 + q^2) / 2` (`EQ-0381`).
2. **`V3` Three-Window Local Bracket Pincer (`TrackBC_V3_Proof_Completion_Handoff`):**
   For the first three primes `p₁ < p₂ < p₃` above `√M`, proves `burauSemiprimeCatalog M` is
   identically empty on the three open windows `(0, s₁)`, `(s₁, s₂)`, `(s₂, s₃)`
   (`s₁ = p₁^2 - M`, `s₂ = p₁*p₂ - M`, `s₃ = min (p₂^2 - M) (p₁*p₃ - M)`), so a single screened
   radius landing in any of those three local windows certifies `HasGoldbachPair (2 * M)`.
3. **`MCE-PIN-01` Unrestricted Semiprime-or-Cube Pincer, Hypotenuse Resonance & Concrete
   `P5`/`P8` Mod-420 Covers (`MCE-420-210/`):**
   Proves `(N.minFac = a ∧ IsPoSMax N a) ↔ a.Prime ∧ (b.Prime ∨ b = a^2)` for all `1 < a < b`
   (`N = a * b`), exact hypotenuse resonance `E^2 = H + 2 * N`, universal Mod-420 cover
   `P5 = {3, 5, 7, 11, 19}` (`E ≥ 20` even), and `P8 = {3,5,7,11,13,17,19,23}` unique tail-prime
   injection (`q ≥ 11` prime divides at most one `E - a`).
-/

-- ============================================================================
-- Section 1: `TrackBC` Screened-Catalog Disjoint Curved Owner-Cell Credit
-- ============================================================================

/-- Screened rough-semiprime catalog `H_c`: coarse upper-semiprime radii in `burauSemiprimeCatalog M`
    whose lower endpoint `M - r` is odd, coprime to `M`, and cleared of proper prime divisors `≤ c`. -/
def screenedCatalogRadii (M c : ℕ) : Finset ℕ :=
  (burauSemiprimeCatalog M).filter fun r =>
    (M - r) % 2 = 1 ∧
    Nat.Coprime M r ∧
    ∀ p ∈ Finset.Icc 2 c, p.Prime → ¬ burauProperStrike p (M - r)

/-- Lower-composite excess `X_c = {r ∈ H_c : ¬ (M - r).Prime}` (certified `(C, C)` credit pool). -/
def lowerCompositeExcess (M c : ℕ) : Finset ℕ :=
  (screenedCatalogRadii M c).filter fun r => ¬ (M - r).Prime

/-- Helper: every `r ∈ burauSemiprimeCatalog M` already has `M + r` cleared of proper primes `≤ √M`. -/
theorem burauSemiprimeCatalog_upper_clear {M r : ℕ} (hr : r ∈ burauSemiprimeCatalog M) :
    ∀ p ∈ Finset.Icc 2 (Nat.sqrt M), p.Prime → ¬ burauProperStrike p (M + r) := by
  obtain ⟨_, q, hqIcc, hq_pr, hq_dvd, hq_le, ht_pr, _⟩ := Finset.mem_filter.mp hr
  have hq_gt : Nat.sqrt M < q := (Finset.mem_Icc.mp hqIcc).1
  have hqt : q * ((M + r) / q) = M + r := Nat.mul_div_cancel' hq_dvd
  intro p hpIcc hp_pr ⟨_, hp_dvd, _⟩
  have hp_le : p ≤ Nat.sqrt M := (Finset.mem_Icc.mp hpIcc).2
  have hp_dvd_mul : p ∣ q * ((M + r) / q) := by rwa [hqt]
  rcases hp_pr.dvd_mul.mp hp_dvd_mul with hpq | hpt
  · have hpeq : p = q := (hq_pr.eq_one_or_self_of_dvd p hpq).resolve_left hp_pr.ne_one
    lia
  · have hpeq : p = (M + r) / q := (ht_pr.eq_one_or_self_of_dvd p hpt).resolve_left hp_pr.ne_one
    lia

/-- Exact partition `H_c = (R ∩ S_M) ⊔ X_c` whenever `M ≥ 4` and `c ≤ Nat.sqrt M`. -/
theorem screenedCatalog_partition_eq {M c : ℕ} (hM : 4 ≤ M) (hc : c ≤ Nat.sqrt M) :
    screenedCatalogRadii M c =
      (burauScreenedRadii M ∩ burauSemiprimeCatalog M) ∪ lowerCompositeExcess M c ∧
    Disjoint (burauScreenedRadii M ∩ burauSemiprimeCatalog M) (lowerCompositeExcess M c) := by
  constructor
  · ext r
    simp only [Finset.mem_union, Finset.mem_inter, lowerCompositeExcess, Finset.mem_filter]
    constructor
    · intro hrH
      by_cases hLpr : (M - r).Prime
      · left
        obtain ⟨hrS, hodd, hcop, _⟩ := Finset.mem_filter.mp hrH
        have hrIcc : r ∈ Finset.Icc 1 (M - 3) := (Finset.mem_filter.mp hrS).1
        refine ⟨Finset.mem_filter.mpr ⟨hrIcc, hodd, hcop, fun p hpIcc hp_pr => ?_⟩, hrS⟩
        refine ⟨?_, burauSemiprimeCatalog_upper_clear hrS p hpIcc hp_pr⟩
        rintro ⟨_, hp_dvd, hp_lt⟩
        have hpeq : p = M - r := (hLpr.eq_one_or_self_of_dvd p hp_dvd).resolve_left hp_pr.ne_one
        lia
      · exact Or.inr ⟨hrH, hLpr⟩
    · rintro (⟨hrR, hrS⟩ | ⟨hrH, _⟩)
      · obtain ⟨_, hodd, hcop, hscr⟩ := Finset.mem_filter.mp hrR
        refine Finset.mem_filter.mpr ⟨hrS, hodd, hcop, fun p hpIcc hp_pr => ?_⟩
        have hpIcc' : p ∈ Finset.Icc 2 (Nat.sqrt M) :=
          Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hpIcc).1, le_trans (Finset.mem_Icc.mp hpIcc).2 hc⟩
        exact (hscr p hpIcc' hp_pr).1
      · exact hrH
  · rw [Finset.disjoint_left]
    intro r hr1 hr2
    have hLpr : (M - r).Prime :=
      (burauScreened_lower_prime_and_upper_semiprime hM (Finset.mem_inter.mp hr1).1).1
    exact (Finset.mem_filter.mp hr2).2 hLpr

/-- **`EQ-0367` Screened-Catalog Conservation Identity & Minimal Credit Adapter:**
    For `M ≥ 4` and `c ≤ √M`:
    1. Exact conservation `|R \ S_M| + |H_c| = |R| + |X_c|`.
    2. For ANY certified lower-composite subset `S ⊆ X_c` (minimal adapter `TrackBC_ESRHScreenedCreditAdapter`)
       satisfying `|H_c| < |R| + |S|`, there exists a `PA-PA` Goldbach witness and `HasGoldbachPair (2 * M)`! -/
theorem eq0367_screened_credit_conservation_and_goldbach {M c : ℕ} (hM : 4 ≤ M) (hc : c ≤ Nat.sqrt M) :
    (burauScreenedRadii M \ burauSemiprimeCatalog M).card + (screenedCatalogRadii M c).card =
      (burauScreenedRadii M).card + (lowerCompositeExcess M c).card := by
  obtain ⟨hpart, hdisj⟩ := screenedCatalog_partition_eq hM hc
  have hHcard : (screenedCatalogRadii M c).card =
      (burauScreenedRadii M ∩ burauSemiprimeCatalog M).card + (lowerCompositeExcess M c).card := by
    rw [hpart, Finset.card_union_of_disjoint hdisj]
  have hRcard : (burauScreenedRadii M \ burauSemiprimeCatalog M).card +
      (burauScreenedRadii M ∩ burauSemiprimeCatalog M).card = (burauScreenedRadii M).card :=
    Finset.card_sdiff_add_card_inter (burauScreenedRadii M) (burauSemiprimeCatalog M)
  lia

theorem eq0367_goldbach_of_screened_credit {M c : ℕ} {S : Finset ℕ}
    (hM : 4 ≤ M) (hc : c ≤ Nat.sqrt M)
    (hS : S ⊆ lowerCompositeExcess M c)
    (hstrict : (screenedCatalogRadii M c).card < (burauScreenedRadii M).card + S.card) :
    (omcWitnessPA (2 * M) (Finset.Icc 3 M)).Nonempty ∧ HasGoldbachPair (2 * M) := by
  have hcons := eq0367_screened_credit_conservation_and_goldbach hM hc
  have hSle : S.card ≤ (lowerCompositeExcess M c).card := Finset.card_le_card hS
  have hpos : 0 < (burauScreenedRadii M \ burauSemiprimeCatalog M).card := by lia
  obtain ⟨r, hr⟩ := Finset.card_pos.mp hpos
  have hw := burauScreened_sdiff_yields_goldbach hM hr
  exact ⟨⟨M - r, hw.1⟩, hw.2⟩

/-- **`EQ-0376` & `EQ-0380` Curved Owner-Cell Bound (`q^2 + ℓ^2 ≤ 2 * M`) & Automatic Zero-Excess:**
    Every excess row `r ∈ X_c` has upper least factor `q > √M` and lower least factor `ℓ > c`
    obeying `q^2 + ℓ^2 ≤ 2 * M` (so any upper owner `q` with `q^2 + s^2 > 2 * M` where `s` lower-bounds
    all primes `> c` not dividing `M` has zero excess!). -/
theorem eq0376_curved_owner_cell_bound {M c r : ℕ} (hr : r ∈ lowerCompositeExcess M c) :
    let q := (M + r).minFac
    let ell := (M - r).minFac
    q.Prime ∧ ell.Prime ∧ Nat.sqrt M < q ∧ c < ell ∧ q ^ 2 + ell ^ 2 ≤ 2 * M := by
  obtain ⟨hrH, hLnp⟩ := Finset.mem_filter.mp hr
  obtain ⟨hrS, _, _, hLscr⟩ := Finset.mem_filter.mp hrH
  obtain ⟨hrIcc, q₀, hq₀Icc, hq₀_pr, hq₀_dvd, hq₀_le, ht_pr, _⟩ := Finset.mem_filter.mp hrS
  obtain ⟨hr1, hrhi⟩ := Finset.mem_Icc.mp hrIcc
  have hL3 : 3 ≤ M - r := by lia
  have hU5 : 5 ≤ M + r := by lia
  set q := (M + r).minFac
  set ell := (M - r).minFac
  have hq_pr : q.Prime := Nat.minFac_prime (by lia)
  have hell_pr : ell.Prime := Nat.minFac_prime (by lia)
  have hq₀t : q₀ * ((M + r) / q₀) = M + r := Nat.mul_div_cancel' hq₀_dvd
  have hq_eq_q0 : q = q₀ := by
    have hq_dvd : q ∣ q₀ * ((M + r) / q₀) := by rw [hq₀t]; exact Nat.minFac_dvd (M + r)
    have hq_le_q0 : q ≤ q₀ := Nat.minFac_le_of_dvd hq₀_pr.two_le hq₀_dvd
    rcases hq_pr.dvd_mul.mp hq_dvd with h1 | h2
    · exact (hq₀_pr.eq_one_or_self_of_dvd q h1).resolve_left hq_pr.ne_one
    · have hqe : q = (M + r) / q₀ := (ht_pr.eq_one_or_self_of_dvd q h2).resolve_left hq_pr.ne_one
      lia
  have hq_gt : Nat.sqrt M < q := by rw [hq_eq_q0]; exact (Finset.mem_Icc.mp hq₀Icc).1
  have hq_sq : q ^ 2 ≤ M + r := by
    rw [hq_eq_q0, sq]
    calc q₀ * q₀ ≤ q₀ * ((M + r) / q₀) := Nat.mul_le_mul_left q₀ hq₀_le
      _ = M + r := hq₀t
  have hell_sq : ell ^ 2 ≤ M - r := Nat.minFac_sq_le_self (by lia) hLnp
  have hell_lt : ell < M - r := by nlinarith [hell_pr.two_le]
  have hell_gt : c < ell := by
    by_contra hle
    have hmem : ell ∈ Finset.Icc 2 c := Finset.mem_Icc.mpr ⟨hell_pr.two_le, Nat.le_of_not_lt hle⟩
    exact hLscr ell hmem hell_pr ⟨hell_pr, Nat.minFac_dvd (M - r), hell_lt⟩
  exact ⟨hq_pr, hell_pr, hq_gt, hell_gt, by lia⟩

/-- **`EQ-0381` Unbounded Consecutive-Prime-Square Native Excess Family (`M = (ℓ^2 + q^2) / 2`):**
    For ANY two odd primes `5 ≤ ℓ < q`, `M = (ℓ^2 + q^2) / 2` and `r = (q^2 - ℓ^2) / 2` attain
    `q^2 + ℓ^2 = 2 * M`, `M - r = ℓ^2`, `M + r = q^2`, and satisfy `r ∈ lowerCompositeExcess M (ℓ - 1)`! -/
theorem eq0381_prime_square_native_credit {ell q : ℕ}
    (hell_pr : ell.Prime) (hq_pr : q.Prime) (hell5 : 5 ≤ ell) (hlt : ell < q) :
    let M := (ell ^ 2 + q ^ 2) / 2
    let r := (q ^ 2 - ell ^ 2) / 2
    2 * M = ell ^ 2 + q ^ 2 ∧ M - r = ell ^ 2 ∧ M + r = q ^ 2 ∧
    r ∈ lowerCompositeExcess M (ell - 1) := by
  have hellOdd : ell % 2 = 1 := Nat.odd_iff.mp (Nat.Prime.odd_of_ne_two hell_pr (by lia))
  have hqOdd : q % 2 = 1 := Nat.odd_iff.mp (Nat.Prime.odd_of_ne_two hq_pr (by lia))
  have hsq_ell : ell ^ 2 % 2 = 1 := by rw [sq, Nat.mul_mod, hellOdd]
  have hsq_q : q ^ 2 % 2 = 1 := by rw [sq, Nat.mul_mod, hqOdd]
  have hsq_lt : ell ^ 2 < q ^ 2 := Nat.pow_lt_pow_left hlt (by norm_num)
  set M := (ell ^ 2 + q ^ 2) / 2
  set r := (q ^ 2 - ell ^ 2) / 2
  have h2M : 2 * M = ell ^ 2 + q ^ 2 := by lia
  have h2r : 2 * r = q ^ 2 - ell ^ 2 := by lia
  have hL : M - r = ell ^ 2 := by lia
  have hU : M + r = q ^ 2 := by lia
  have hcop_ell_q : Nat.Coprime ell q := (Nat.coprime_primes hell_pr hq_pr).mpr (ne_of_lt hlt)
  have hcop_LU : Nat.Coprime (ell ^ 2) (q ^ 2) := (hcop_ell_q.pow_left 2).pow_right 2
  have hcop_Mr : Nat.Coprime M r := by
    refine Nat.coprime_of_dvd' fun p hp hpM hpr => ?_
    have hpL : p ∣ ell ^ 2 := by rw [← hL]; exact Nat.dvd_sub hpM hpr
    have hpU : p ∣ q ^ 2 := by rw [← hU]; exact Nat.dvd_add hpM hpr
    have hp1 : p ∣ Nat.gcd (ell ^ 2) (q ^ 2) := Nat.dvd_gcd hpL hpU
    rwa [hcop_LU.gcd_eq_one] at hp1
  have hcop_UM : Nat.Coprime (M + r) M := by
    simpa [Nat.coprime_add_self_left] using hcop_Mr.symm
  have hq_gt_sqrt : Nat.sqrt M < q := by
    have : M < q ^ 2 := by lia
    exact Nat.sqrt_lt'.mpr (by simpa [sq] using this)
  have hq_le_U : q ≤ M + r := by rw [hU]; nlinarith [hq_pr.two_le]
  have hUdiv : (M + r) / q = q := by rw [hU, sq, Nat.mul_div_cancel _ hq_pr.pos]
  have hr_ge1 : 1 ≤ r := by nlinarith
  have hr_le_M3 : r ≤ M - 3 := by
    have h25 : 25 ≤ ell ^ 2 := by nlinarith
    lia
  have hrS : r ∈ burauSemiprimeCatalog M := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr_ge1, hr_le_M3⟩,
      q, Finset.mem_Icc.mpr ⟨hq_gt_sqrt, hq_le_U⟩, hq_pr, by rw [hU]; exact dvd_pow_self q (by norm_num),
      by rw [hUdiv], by rw [hUdiv]; exact hq_pr, hcop_UM⟩
  have hLscr : ∀ p ∈ Finset.Icc 2 (ell - 1), p.Prime → ¬ burauProperStrike p (M - r) := by
    intro p hpIcc hp_pr ⟨_, hp_dvd, _⟩
    rw [hL, sq] at hp_dvd
    have hp_dvd_ell : p ∣ ell := (hp_pr.dvd_mul.mp hp_dvd).elim id id
    have hpeq : p = ell := (hell_pr.eq_one_or_self_of_dvd p hp_dvd_ell).resolve_left hp_pr.ne_one
    have hp_le : p ≤ ell - 1 := (Finset.mem_Icc.mp hpIcc).2
    lia
  have hLnp : ¬ (M - r).Prime := by
    rw [hL]
    exact Nat.Prime.not_prime_pow (by norm_num : 2 ≤ 2)
  refine ⟨h2M, hL, hU, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hrS, by rw [hL]; exact hsq_ell,
    hcop_Mr, hLscr⟩, hLnp⟩⟩

-- ============================================================================
-- Section 2: `V3` Three-Window Local Bracket Pincer (Upgrading `BurauAnchored`)
-- ============================================================================

/-- **`V3` Three-Window Catalog Emptiness:**
    Let `p₁ < p₂ < p₃` be the first three primes strictly above `b = √M`. Every rough semiprime
    radius `r ∈ burauSemiprimeCatalog M` has `M + r ∈ {p₁^2, p₁*p₂}` or `min (p₂^2) (p₁*p₃) ≤ M + r`.
    Hence `burauSemiprimeCatalog M` is identically EMPTY on all three open windows
    `(0, p₁^2 - M)`, `(p₁^2 - M, p₁*p₂ - M)`, and `(p₁*p₂ - M, min (p₂^2 - M) (p₁*p₃ - M))`! -/
theorem v3_three_window_catalog_empty {M p₁ p₂ p₃ r : ℕ}
    (_hp₁_gt : Nat.sqrt M < p₁) (h12 : p₁ < p₂) (h23 : p₂ < p₃)
    (hfirst3 : ∀ p : ℕ, p.Prime → Nat.sqrt M < p → p = p₁ ∨ p = p₂ ∨ p₃ ≤ p)
    (hr : r ∈ burauSemiprimeCatalog M) :
    M + r = p₁ ^ 2 ∨ M + r = p₁ * p₂ ∨ min (p₂ ^ 2) (p₁ * p₃) ≤ M + r := by
  obtain ⟨_, q, hqIcc, hq_pr, hq_dvd, hq_le, ht_pr, _⟩ := Finset.mem_filter.mp hr
  set t := (M + r) / q
  have hqt : q * t = M + r := Nat.mul_div_cancel' hq_dvd
  have hq_gt : Nat.sqrt M < q := (Finset.mem_Icc.mp hqIcc).1
  have ht_gt : Nat.sqrt M < t := lt_of_lt_of_le hq_gt hq_le
  rcases hfirst3 q hq_pr hq_gt with hq1 | hq2 | hq3
  · rcases hfirst3 t ht_pr ht_gt with ht1 | ht2 | ht3
    · left; rw [← hqt, hq1, ht1, sq]
    · right; left; rw [← hqt, hq1, ht2]
    · right; right
      exact le_trans (min_le_right _ _) (by rw [← hqt, hq1]; exact Nat.mul_le_mul_left p₁ ht3)
  · rcases hfirst3 t ht_pr ht_gt with ht1 | ht2 | ht3
    · exfalso; exact not_lt_of_ge hq_le (by rw [hq2, ht1]; exact h12)
    · right; right
      exact le_trans (min_le_left _ _) (by rw [← hqt, hq2, ht2, sq])
    · right; right
      have hsq : p₂ ^ 2 ≤ p₂ * t := by rw [sq]; exact Nat.mul_le_mul_left p₂ (le_of_lt (lt_of_lt_of_le h23 ht3))
      exact le_trans (min_le_left _ _) (by rw [← hqt, hq2]; exact hsq)
  · right; right
    have ht_ge_p2 : p₂ ≤ t := le_trans (le_of_lt h23) (le_trans hq3 hq_le)
    have hq_ge_p2 : p₂ ≤ q := le_trans (le_of_lt h23) hq3
    have hsq : p₂ ^ 2 ≤ q * t := by rw [sq]; exact Nat.mul_le_mul hq_ge_p2 ht_ge_p2
    exact le_trans (min_le_left _ _) (by rw [← hqt]; exact hsq)

/-- **`V3` Local Three-Window Bracket Goldbach Extractor:**
    A SINGLE screened radius `r ∈ burauScreenedRadii M` strictly inside `(0, p₁^2 - M)`,
    `(p₁^2 - M, p₁*p₂ - M)`, or `(p₁*p₂ - M, min (p₂^2 - M) (p₁*p₃ - M))` immediately forces
    `HasGoldbachPair (2 * M)` — without needing any global max-gap bound `D_R < D_S`! -/
theorem v3_local_three_window_goldbach {M p₁ p₂ p₃ r : ℕ}
    (hM : 4 ≤ M) (hp₁_gt : Nat.sqrt M < p₁) (h12 : p₁ < p₂) (h23 : p₂ < p₃)
    (hfirst3 : ∀ p : ℕ, p.Prime → Nat.sqrt M < p → p = p₁ ∨ p = p₂ ∨ p₃ ≤ p)
    (hrR : r ∈ burauScreenedRadii M)
    (hwin : M + r < p₁ ^ 2 ∨ (p₁ ^ 2 < M + r ∧ M + r < p₁ * p₂) ∨
            (p₁ * p₂ < M + r ∧ M + r < min (p₂ ^ 2) (p₁ * p₃))) :
    (omcWitnessPA (2 * M) (Finset.Icc 3 M)).Nonempty ∧ HasGoldbachPair (2 * M) := by
  have hrNotS : r ∉ burauSemiprimeCatalog M := by
    intro hrS
    rcases v3_three_window_catalog_empty hp₁_gt h12 h23 hfirst3 hrS with h1 | h2 | h3
    · rcases hwin with hw1 | ⟨hw2, _⟩ | ⟨hw3, _⟩
      · lia
      · lia
      · have : p₁ ^ 2 < p₁ * p₂ := by nlinarith
        lia
    · rcases hwin with hw1 | ⟨_, hw2⟩ | ⟨hw3, _⟩
      · have : p₁ ^ 2 < p₁ * p₂ := by nlinarith
        lia
      · lia
      · lia
    · rcases hwin with hw1 | ⟨_, hw2⟩ | ⟨_, hw3⟩
      · have hle : p₁ ^ 2 ≤ min (p₂ ^ 2) (p₁ * p₃) := le_min (by nlinarith) (by nlinarith)
        lia
      · have hle : p₁ * p₂ ≤ min (p₂ ^ 2) (p₁ * p₃) := le_min (by nlinarith) (by nlinarith)
        lia
      · lia
  have hw := burauScreened_sdiff_yields_goldbach hM (Finset.mem_sdiff.mpr ⟨hrR, hrNotS⟩)
  exact ⟨⟨M - r, hw.1⟩, hw.2⟩

-- ============================================================================
-- Section 3: `MCE-PIN-01` Unrestricted Semiprime-or-Cube Pincer, Resonance & `P5`/`P8`
-- ============================================================================

/-- `IsPoSMax N a`: `a` is the greatest divisor of `N` with `a^2 ≤ N` (`V(N) = a`). -/
def IsPoSMax (N a : ℕ) : Prop :=
  a ∣ N ∧ a ^ 2 ≤ N ∧ ∀ d : ℕ, d ∣ N → d ^ 2 ≤ N → d ≤ a

/-- **`MCE-PIN-01` Unrestricted Semiprime-or-Cube Pincer Theorem:**
    For ALL `1 < a < b` and `N = a * b`:
    `((a * b).minFac = a ∧ IsPoSMax (a * b) a) ↔ a.Prime ∧ (b.Prime ∨ b = a ^ 2)`!
    The sole non-semiprime false-positive family is pure `C-A` cube `N = a^3` (`b = a^2`). -/
theorem mce_pin_01_unrestricted_pincer {a b : ℕ} (ha1 : 1 < a) (hab : a < b) :
    ((a * b).minFac = a ∧ IsPoSMax (a * b) a) ↔ a.Prime ∧ (b.Prime ∨ b = a ^ 2) := by
  have hN_gt1 : a * b ≠ 1 := by nlinarith
  constructor
  · rintro ⟨hmin, _, _, hmax⟩
    have ha_pr : a.Prime := hmin ▸ Nat.minFac_prime hN_gt1
    refine ⟨ha_pr, ?_⟩
    by_cases hb_pr : b.Prime
    · exact Or.inl hb_pr
    · right
      set d := b.minFac
      set c := b / d
      have hd_pr : d.Prime := Nat.minFac_prime (by lia)
      have hd_dvd_b : d ∣ b := Nat.minFac_dvd b
      have hdc : d * c = b := Nat.mul_div_cancel' hd_dvd_b
      have hd_sq_b : d ^ 2 ≤ b := Nat.minFac_sq_le_self (by lia) hb_pr
      have hd_dvd_N : d ∣ a * b := dvd_trans hd_dvd_b (dvd_mul_left b a)
      have ha_le_d : a ≤ d := hmin ▸ Nat.minFac_le_of_dvd hd_pr.two_le hd_dvd_N
      have hd_sq_N : d ^ 2 ≤ a * b := le_trans hd_sq_b (by nlinarith)
      have hd_le_a : d ≤ a := hmax d hd_dvd_N hd_sq_N
      have hd_eq_a : d = a := le_antisymm hd_le_a ha_le_d
      have hba : a * c = b := hd_eq_a ▸ hdc
      have hc_ge_a : a ≤ c := by
        have : a * a ≤ a * c := by rw [hba]; simpa [sq, hd_eq_a] using hd_sq_b
        exact le_of_mul_le_mul_left this ha_pr.pos
      by_cases hc_le : c ≤ a ^ 2
      · have hc_dvd_N : c ∣ a * b := dvd_trans ⟨a, by rw [← hba, mul_comm]⟩ (dvd_mul_left b a)
        have hc_sq_N : c ^ 2 ≤ a * b := by
          rw [← hba, sq]
          calc c * c ≤ a ^ 2 * c := Nat.mul_le_mul_right c hc_le
            _ = a * (a * c) := by ring
        have hc_le_a : c ≤ a := hmax c hc_dvd_N hc_sq_N
        have hc_eq_a : c = a := le_antisymm hc_le_a hc_ge_a
        rw [← hba, hc_eq_a, sq]
      · exfalso
        have ha2_lt_c : a ^ 2 < c := Nat.lt_of_not_ge hc_le
        have ha2_dvd_N : a ^ 2 ∣ a * b := by
          refine ⟨c, ?_⟩
          rw [← hba]; ring
        have ha2_sq_N : (a ^ 2) ^ 2 ≤ a * b := by
          rw [← hba]
          calc (a ^ 2) ^ 2 = a ^ 2 * a ^ 2 := by ring
            _ ≤ a ^ 2 * c := Nat.mul_le_mul_left (a ^ 2) (le_of_lt ha2_lt_c)
            _ = a * (a * c) := by ring
        have ha2_le_a : a ^ 2 ≤ a := hmax (a ^ 2) ha2_dvd_N ha2_sq_N
        nlinarith [ha_pr.two_le]
  · rintro ⟨ha_pr, hb_or⟩
    have ha_dvd_N : a ∣ a * b := dvd_mul_right a b
    have hmin_eq : (a * b).minFac = a := by
      have hle : (a * b).minFac ≤ a := Nat.minFac_le_of_dvd ha_pr.two_le ha_dvd_N
      set p := (a * b).minFac
      have hp_pr : p.Prime := Nat.minFac_prime hN_gt1
      have hp_dvd : p ∣ a * b := Nat.minFac_dvd (a * b)
      rcases hp_pr.dvd_mul.mp hp_dvd with hpa | hpb
      · exact (ha_pr.eq_one_or_self_of_dvd p hpa).resolve_left hp_pr.ne_one
      · rcases hb_or with hb_pr | rfl
        · have hpeq : p = b := (hb_pr.eq_one_or_self_of_dvd p hpb).resolve_left hp_pr.ne_one
          lia
        · have hpa : p ∣ a := (hp_pr.dvd_mul.mp (by simpa [sq] using hpb)).elim id id
          exact (ha_pr.eq_one_or_self_of_dvd p hpa).resolve_left hp_pr.ne_one
    refine ⟨hmin_eq, ha_dvd_N, by nlinarith, fun d hd_dvd hd_sq => ?_⟩
    rcases hb_or with hb_pr | rfl
    · by_contra hgt
      have ha_lt_d : a < d := Nat.lt_of_not_ge hgt
      have hd_gt1 : 1 < d := lt_trans ha1 ha_lt_d
      set p := d.minFac
      have hp_pr : p.Prime := Nat.minFac_prime (by lia)
      have hp_dvd_d : p ∣ d := Nat.minFac_dvd d
      have hp_dvd_N : p ∣ a * b := dvd_trans hp_dvd_d hd_dvd
      rcases hp_pr.dvd_mul.mp hp_dvd_N with hpa | hpb
      · have hpeq : p = a := (ha_pr.eq_one_or_self_of_dvd p hpa).resolve_left hp_pr.ne_one
        have ha_dvd_d : a ∣ d := hpeq ▸ hp_dvd_d
        obtain ⟨k, hk⟩ := ha_dvd_d
        have hk_dvd_b : k ∣ b := by
          obtain ⟨m, hm⟩ := hd_dvd
          refine ⟨m, ?_⟩
          have : a * (k * m) = a * b := by rw [← mul_assoc, ← hk, ← hm]
          exact (mul_left_cancel₀ ha_pr.ne_zero this).symm
        rcases (hb_pr.eq_one_or_self_of_dvd k hk_dvd_b) with rfl | rfl
        · rw [mul_one] at hk; lia
        · rw [hk] at hd_sq; nlinarith [ha_pr.two_le]
      · have hpeq : p = b := (hb_pr.eq_one_or_self_of_dvd p hpb).resolve_left hp_pr.ne_one
        have hb_le_d : b ≤ d := Nat.le_of_dvd (by lia) (hpeq ▸ hp_dvd_d)
        nlinarith
    · -- Case `b = a^2`, so `N = a * a^2 = a^3`
      by_contra hgt
      have ha_lt_d : a < d := Nat.lt_of_not_ge hgt
      have hN_pow : a * a ^ 2 = a ^ 3 := by ring
      rw [hN_pow] at hd_dvd hd_sq
      obtain ⟨k, hk_le, rfl⟩ := (Nat.dvd_prime_pow ha_pr).mp hd_dvd
      have hk_ge2 : 2 ≤ k := by
        by_contra hlt2
        have hk_le1 : k ≤ 1 := by lia
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk_le1 with rfl | rfl
        · simp at ha_lt_d; lia
        · simp at ha_lt_d
      have hge_a2 : a ^ 2 ≤ a ^ k := Nat.pow_le_pow_right ha_pr.pos hk_ge2
      have hsq_ge : a ^ 4 ≤ (a ^ k) ^ 2 := by
        calc a ^ 4 = (a ^ 2) ^ 2 := by ring
          _ ≤ (a ^ k) ^ 2 := Nat.pow_le_pow_left hge_a2 2
      have ha3_lt_a4 : a ^ 3 < a ^ 4 := by
        calc a ^ 3 = a ^ 3 * 1 := (mul_one _).symm
          _ < a ^ 3 * a := Nat.mul_lt_mul_of_pos_left ha1 (pow_pos ha_pr.pos 3)
          _ = a ^ 4 := by ring
      exact not_lt_of_ge (le_trans hsq_ge hd_sq) ha3_lt_a4

/-- **Hypotenuse–Semiprime Conjugate Parabola & Odd-Prime Resonance (`MCE-420-210`):**
    For `N = a * b`, `H = a^2 + b^2`, `E = a + b`: `E^2 = H + 2 * N`, `2 * H = E^2 + (b - a)^2`,
    and for any odd prime `t`, `t ∣ a * b ↔ t ∣ (E^2 - H)`. -/
theorem mce_hypotenuse_resonance {a b t : ℕ} (ht_pr : t.Prime) (htOdd : t ≠ 2) :
    (a + b) ^ 2 = (a ^ 2 + b ^ 2) + 2 * (a * b) ∧
    (a ≤ b → 2 * (a ^ 2 + b ^ 2) = (a + b) ^ 2 + (b - a) ^ 2) ∧
    (t ∣ a * b ↔ t ∣ ((a + b) ^ 2 - (a ^ 2 + b ^ 2))) := by
  have h1 : (a + b) ^ 2 = (a ^ 2 + b ^ 2) + 2 * (a * b) := by ring
  refine ⟨h1, fun hab => ?_, ?_⟩
  · zify [hab]; ring
  · have hsub : (a + b) ^ 2 - (a ^ 2 + b ^ 2) = 2 * (a * b) := by lia
    rw [hsub]
    constructor
    · exact fun h => dvd_mul_of_dvd_right h 2
    · intro h
      rcases ht_pr.dvd_mul.mp h with h2 | hab_dvd
      · exact absurd ((Nat.prime_two.eq_one_or_self_of_dvd t h2).resolve_left ht_pr.ne_one) htOdd
      · exact hab_dvd

/-- **`MCE` Concrete `P5 = {3, 5, 7, 11, 19}` Universal Mod-420 Cover (`E ≥ 20` even):**
    Pure algebraic pigeonhole proof (`0` brute-force residue splits): for EVERY even `E ≥ 20`,
    at least one `a ∈ {3, 5, 7, 11, 19}` satisfies `Nat.Coprime (E - a) 420`! -/
theorem mce_p5_universal_mod420_cover {E : ℕ} (hEven : E % 2 = 0) (hE20 : 20 ≤ E) :
    ∃ a ∈ ({3, 5, 7, 11, 19} : Finset ℕ), Nat.Coprime (E - a) 420 := by
  have hcop420 : ∀ a : ℕ, a ≤ 19 → a % 2 = 1 →
      (E - a) % 3 ≠ 0 → (E - a) % 5 ≠ 0 → (E - a) % 7 ≠ 0 → Nat.Coprime (E - a) 420 := by
    intro a ha haOdd h3 h5 h7
    have h420 : (420 : ℕ) = 2 * (2 * (3 * (5 * 7))) := by norm_num
    rw [h420]
    have h2 : Nat.Coprime (E - a) 2 :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr fun hd => by obtain ⟨k, hk⟩ := hd; lia).symm
    have h3c : Nat.Coprime (E - a) 3 :=
      ((Nat.prime_three.coprime_iff_not_dvd.mpr fun hd => h3 (Nat.mod_eq_zero_of_dvd hd))).symm
    have h5c : Nat.Coprime (E - a) 5 :=
      (((by norm_num : Nat.Prime 5).coprime_iff_not_dvd.mpr fun hd => h5 (Nat.mod_eq_zero_of_dvd hd))).symm
    have h7c : Nat.Coprime (E - a) 7 :=
      (((by norm_num : Nat.Prime 7).coprime_iff_not_dvd.mpr fun hd => h7 (Nat.mod_eq_zero_of_dvd hd))).symm
    exact h2.mul_right (h2.mul_right (h3c.mul_right (h5c.mul_right h7c)))
  -- Pure 3-way split on `E % 3`: each class leaves ≥ 3 candidates with distinct mod-5 & mod-7 residues!
  have hmod3 : E % 3 = 0 ∨ E % 3 = 1 ∨ E % 3 = 2 := by lia
  rcases hmod3 with h0 | h1 | h2
  · -- `E % 3 = 0`: candidates `{5, 7, 11, 19}` all avoid mod 3; check 5, 7, 11, 19
    by_cases c5 : (E - 5) % 5 ≠ 0 ∧ (E - 5) % 7 ≠ 0
    · exact ⟨5, by simp, hcop420 5 (by norm_num) (by norm_num) (by lia) c5.1 c5.2⟩
    · by_cases c7 : (E - 7) % 5 ≠ 0 ∧ (E - 7) % 7 ≠ 0
      · exact ⟨7, by simp, hcop420 7 (by norm_num) (by norm_num) (by lia) c7.1 c7.2⟩
      · by_cases c11 : (E - 11) % 5 ≠ 0 ∧ (E - 11) % 7 ≠ 0
        · exact ⟨11, by simp, hcop420 11 (by norm_num) (by norm_num) (by lia) c11.1 c11.2⟩
        · exact ⟨19, by simp, hcop420 19 (by norm_num) (by norm_num) (by lia) (by lia) (by lia)⟩
  · -- `E % 3 = 1`: candidates `{3, 5, 11}` are all distinct mod 5 (`3,0,1`) AND mod 7 (`3,5,4`)!
    by_cases c3 : (E - 3) % 5 ≠ 0 ∧ (E - 3) % 7 ≠ 0
    · exact ⟨3, by simp, hcop420 3 (by norm_num) (by norm_num) (by lia) c3.1 c3.2⟩
    · by_cases c5 : (E - 5) % 5 ≠ 0 ∧ (E - 5) % 7 ≠ 0
      · exact ⟨5, by simp, hcop420 5 (by norm_num) (by norm_num) (by lia) c5.1 c5.2⟩
      · exact ⟨11, by simp, hcop420 11 (by norm_num) (by norm_num) (by lia) (by lia) (by lia)⟩
  · -- `E % 3 = 2`: candidates `{3, 7, 19}` are all distinct mod 5 (`3,2,4`) AND mod 7 (`3,0,5`)!
    by_cases c3 : (E - 3) % 5 ≠ 0 ∧ (E - 3) % 7 ≠ 0
    · exact ⟨3, by simp, hcop420 3 (by norm_num) (by norm_num) (by lia) c3.1 c3.2⟩
    · by_cases c7 : (E - 7) % 5 ≠ 0 ∧ (E - 7) % 7 ≠ 0
      · exact ⟨7, by simp, hcop420 7 (by norm_num) (by norm_num) (by lia) c7.1 c7.2⟩
      · exact ⟨19, by simp, hcop420 19 (by norm_num) (by norm_num) (by lia) (by lia) (by lia)⟩

/-- **`MCE` Concrete `P8 = {3, 5, 7, 11, 13, 17, 19, 23}` Unique Tail-Prime Injection:**
    For `E ≥ 24` and ANY prime `q ≥ 11`, `q` divides **at most ONE** complement `E - a` (`a ∈ P8`),
    because pairwise differences of odd primes in `[3, 23]` are even and `≤ 20 < 2 * 11 = 22`! -/
theorem mce_p8_tail_prime_at_most_one {E q : ℕ} (hE24 : 24 ≤ E) (hq_pr : q.Prime) (hq11 : 11 ≤ q) :
    (({3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ).filter fun a => q ∣ E - a).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun a₁ ha₁ a₂ ha₂ => ?_
  obtain ⟨ha₁P, hq₁⟩ := Finset.mem_filter.mp ha₁
  obtain ⟨ha₂P, hq₂⟩ := Finset.mem_filter.mp ha₂
  have hbnd : ∀ a ∈ ({3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ), 3 ≤ a ∧ a ≤ 23 ∧ a % 2 = 1 := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  obtain ⟨h1lo, h1hi, h1odd⟩ := hbnd a₁ ha₁P
  obtain ⟨h2lo, h2hi, h2odd⟩ := hbnd a₂ ha₂P
  have hcop2q : Nat.Coprime 2 q :=
    (Nat.coprime_primes Nat.prime_two hq_pr).mpr (by lia)
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hq_diff : q ∣ a₂ - a₁ := by
      have hsub : (E - a₁) - (E - a₂) = a₂ - a₁ := by lia
      rw [← hsub]; exact Nat.dvd_sub hq₁ hq₂
    have h2_diff : 2 ∣ a₂ - a₁ := ⟨(a₂ - a₁) / 2, by lia⟩
    have h2q : 2 * q ∣ a₂ - a₁ := hcop2q.mul_dvd_of_dvd_of_dvd h2_diff hq_diff
    have hle : 2 * q ≤ a₂ - a₁ := Nat.le_of_dvd (by lia) h2q
    lia
  · have hq_diff : q ∣ a₁ - a₂ := by
      have hsub : (E - a₂) - (E - a₁) = a₁ - a₂ := by lia
      rw [← hsub]; exact Nat.dvd_sub hq₂ hq₁
    have h2_diff : 2 ∣ a₁ - a₂ := ⟨(a₁ - a₂) / 2, by lia⟩
    have h2q : 2 * q ∣ a₁ - a₂ := hcop2q.mul_dvd_of_dvd_of_dvd h2_diff hq_diff
    have hle : 2 * q ≤ a₁ - a₂ := Nat.le_of_dvd (by lia) h2q
    lia

#print axioms screenedCatalog_partition_eq
#print axioms eq0367_screened_credit_conservation_and_goldbach
#print axioms eq0367_goldbach_of_screened_credit
#print axioms eq0376_curved_owner_cell_bound
#print axioms eq0381_prime_square_native_credit
#print axioms v3_three_window_catalog_empty
#print axioms v3_local_three_window_goldbach
#print axioms mce_pin_01_unrestricted_pincer
#print axioms mce_hypotenuse_resonance
#print axioms mce_p5_universal_mod420_cover
#print axioms mce_p8_tail_prime_at_most_one

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.CurvedOwnerCreditAndPincerArchiveImport

import Goldbach.Research.LegendreFirstOwner.AnnulusSpeciesAnnihilatorAndScreenedLagBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open ExactFlickerTheorem.Research.LemniscateOuroboros
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.Klein4PrimeSubfamilyQuadraticImmunity
open Goldbach.Research.PairedContinuation.FourthRootGeodeFacesAndRankTwoSpeciesBridge
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

variable {N b p x m L W K Δ : ℕ}

/-!
# Neon Path 07 (`v3.75.0`) · Option 1 — Legendre Clear-Shell Cube-Root Extinction & Short-Progression `I_p` Sound `openBandEnergy` Bridge

Pure-discrete (`ℕ` / `ℤ` / `Finset`, zero `ℝ` / `ℂ`, zero `Classical`, zero forbidden tokens)
formalization of the discrete breakthroughs validated in `V375_LegendreClearShellAndT300AnalyticMomentLab/probe1`:

1. **Single-Shell Open `(N², (N+1)²)` Clear-Window Extinction at Cube-Root Cutoff (`N² + 2N < (b+1)³`):**
   - `legendre_openShell_not_square`: no perfect square exists anywhere inside `shellSet N = Ioc (N*N) (N*N + 2*N)`.
   - `legendre_openShell_squarefree_of_cubeRoot`: EVERY `x ∈ bundleRows N b` with `N² + 2N < (b+1)³` is
     automatically `Squarefree x`!
   - `legendre_quadCarrier_cubeRoot_zero_qpow_and_zero_triprimes`: EVERY `x ∈ quadCarrier P_acc N b` satisfies
     `Squarefree x`, `annulusPowGuard P_acc x = 0`, `x.primeFactors.card ≤ 2`, and
     `splitFullCount P_acc x = if x.Prime then 1 else 2` (`0` prime powers, `0` triprimes, `100%` pure `P-2`).
   - **`legendre_quadCarrier_cubeRoot_pure_zero_correction_identity` (HEADLINE 1):**
     `2 * M - C₁ = π_chart(N, b)` IDENTICALLY (ZERO `Q_pow`, ZERO `C₂`, ZERO `upperCredit`, ZERO triprimes!),
     with concrete specialization at `b = icbrtNat (N*N + 2*N)` and direct Legendre prime receiver.

2. **Bilateral Open Clear-Shell Extinction on `((N-1)², N²) ∪ (N², (N+1)²)` (`#150 scaleGcd = 1`):**
   - `bilateralOpenClearCarrier N b`: odd `r ∈ Ioo 0 (2*N - 1)` coprime to `N` with BOTH arms `N² - r` and `N² + r`
     `b`-rough.
   - `bilateral_clearShell_cubeRoot_arm_properties`: BOTH arms are automatically `Squarefree`, have `ω ≤ 2`,
     and (`2 ≤ b`) are pairwise coprime (`0` `#052` cross-arm collisions!).
   - **`bilateral_clearShell_cubeRoot_either_and_goldbach_join` (HEADLINE 2):**
     pure zero-correction either-arm Legendre identity `4 * M - C₁₋ - C₁₊ = π₋ + π₊` AND
     pure zero-correction simultaneous Goldbach `2N²` join `3 * M - C₁₋ - C₁₊ = π₋ + π₊ - M ≤ π_both`!

3. **Cube-Root `b`-Rough Cofactor Primality & Short-Progression `I_p` Anchored Sub-Wheel + 2-Ray Bonferroni Bounds:**
   - `cubeRoot_cofactor_bRough_prime`: for `N² + 2N < (b+1)³`, `b < p`, `1 < u`, `p * u ≤ N² + 2N`,
     `isZRough b u → u.Prime` (explaining why `b`-rough slot screening equals `E_open_actual` identically at `cbrt`!).
   - Exact `#010/#013` phase-free periodic full-block + anchored remainder bounds (`periodic_filter_card_range_le_full_add_tail`,
     `periodic_filter_card_range_ge_full`, `anchored_subwheel_telescope_le`).
   - Universal pure-`ℕ` 2-Ray Bonferroni inclusion-exclusion inequality (`bonferroni_twoRay_card_le`) and
     unified sound `screenedOpenPairs2x` receiver (`shortProg_screenedOpenPairs2x_sound_ub`).
-/

-- ============================================================================
-- Section 1: Single-Shell Open `(N², (N+1)²)` Clear-Window Extinction
-- ============================================================================

/-- No perfect square lies in the strict open Legendre shell `shellSet N = Ioc (N*N) (N*N + 2*N)`. -/
theorem legendre_openShell_not_square (hx : x ∈ shellSet N) (q : ℕ) : q * q ≠ x := by
  obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hx
  intro hsq
  by_cases hq : q ≤ N
  · have : q * q ≤ N * N := Nat.mul_le_mul hq hq
    linarith
  · have hq1 : N + 1 ≤ q := Nat.lt_of_not_ge hq
    have : (N + 1) * (N + 1) ≤ q * q := Nat.mul_le_mul hq1 hq1
    nlinarith

/-- **Open-Shell Cube-Root Automatic Squarefreeness:**
if `N² + 2N < (b + 1)³`, then EVERY `x ∈ bundleRows N b` is automatically `Squarefree x`! -/
theorem legendre_openShell_squarefree_of_cubeRoot
    (hpow : N * N + 2 * N < (b + 1) ^ 3) (hx : x ∈ bundleRows N b) :
    Squarefree x := by
  obtain ⟨hs, hrough⟩ := mem_filter.mp hx
  obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hs
  have hx_pos : 0 < x := lt_of_le_of_lt (Nat.zero_le _) hlo
  rw [Nat.squarefree_iff_prime_squarefree]
  intro q hqp hqq
  obtain ⟨m, hm⟩ := hqq
  have hm0 : m ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hm; exact hx_pos.ne' hm
  have hm1 : m ≠ 1 := by
    intro h1; rw [h1, mul_one] at hm
    exact legendre_openShell_not_square hs q hm.symm
  have hm2 : 2 ≤ m := by
    cases m with
    | zero => exact False.elim (hm0 rfl)
    | succ k =>
      cases k with
      | zero => exact False.elim (hm1 rfl)
      | succ j => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le j))
  have hrp : m.minFac.Prime := Nat.minFac_prime (by linarith)
  have hrd_m : m.minFac ∣ m := Nat.minFac_dvd m
  have hrd_x : m.minFac ∣ x := hm.symm ▸ dvd_mul_of_dvd_right hrd_m (q * q)
  have hqd_x : q ∣ x := hm.symm ▸ dvd_mul_of_dvd_left (dvd_mul_right q q) m
  have hqb : b + 1 ≤ q := above_bank_iff.mp hrough q hqp hqd_x
  have hrb : b + 1 ≤ m.minFac := above_bank_iff.mp hrough m.minFac hrp hrd_x
  have hrm : m.minFac ≤ m := Nat.le_of_dvd (by linarith) hrd_m
  have hmb : b + 1 ≤ m := hrb.trans hrm
  have hmul : (b + 1) ^ 3 ≤ q * q * m := by
    have h1 : (b + 1) * (b + 1) ≤ q * q := Nat.mul_le_mul hqb hqb
    have h2 : (b + 1) * (b + 1) * (b + 1) ≤ q * q * m := Nat.mul_le_mul h1 hmb
    have h3 : (b + 1) ^ 3 = (b + 1) * (b + 1) * (b + 1) := by ring
    linarith
  linarith

/-- **Single-Shell Clear-Window Extinction (`Q_pow = 0`, `ω ≤ 2`, `r ∈ {1, 2}` ONLY):**
at cube-root cutoff `N² + 2N < (b + 1)³`, every `x ∈ quadCarrier P_acc N b` is squarefree,
has zero prime-power guard `annulusPowGuard P_acc x = 0`, has at most `2` distinct prime factors,
and has `splitFullCount P_acc x = if x.Prime then 1 else 2`! -/
theorem legendre_quadCarrier_cubeRoot_zero_qpow_and_zero_triprimes
    (P_acc : ℕ → Prop) [DecidablePred P_acc] (hN : 1 ≤ N)
    (hpow : N * N + 2 * N < (b + 1) ^ 3) (hx : x ∈ quadCarrier P_acc N b) :
    Squarefree x ∧
    annulusPowGuard P_acc x = 0 ∧
    x.primeFactors.card ≤ 2 ∧
    splitFullCount P_acc x = if x.Prime then 1 else 2 := by
  have hbr : x ∈ bundleRows N b := (mem_filter.mp hx).1
  have hsqf : Squarefree x := legendre_openShell_squarefree_of_cubeRoot hpow hbr
  have hle2 : x.primeFactors.card ≤ 2 := bundleRows_card_primeFactors_le_of_pow_gt hpow hbr
  obtain ⟨hx1, _, hsf⟩ := splitFullCount_on_quadCarrier P_acc hN hx
  have hx_ge1 : 1 ≤ x := by linarith
  have hamp1 : x2AbsorberAmp x = 1 :=
    (x2Absorber_reconstruct_and_squarefree_iff hx_ge1).2.2.mpr hsqf
  have hguard0 : annulusPowGuard P_acc x = 0 := by
    unfold annulusPowGuard; rw [hamp1]; norm_num
  have hr_eq : splitFullCount P_acc x = if x.Prime then 1 else 2 := by
    by_cases hp : x.Prime
    · simp only [hp, ↓reduceIte]
      rw [hsf, hp.primeFactors, card_singleton]; norm_num
    · simp only [hp, ↓reduceIte]
      have hpos_pf : 1 ≤ x.primeFactors.card :=
        card_pos.mpr (Nat.nonempty_primeFactors.mpr hx1)
      have hne1 : x.primeFactors.card ≠ 1 := fun h1 =>
        hp ((prime_iff_card_primeFactors_one_and_squarefree hx1).mpr ⟨h1, hsqf⟩)
      have hcard2 : x.primeFactors.card = 2 := by
        cases hc : x.primeFactors.card with
        | zero => linarith
        | succ k =>
          cases k with
          | zero => exact False.elim (hne1 hc)
          | succ k2 =>
            cases k2 with
            | zero => rfl
            | succ k3 => linarith
      rw [hsf, hcard2]; norm_num
  exact ⟨hsqf, hguard0, hle2, hr_eq⟩

/-- **HEADLINE 1 — Pure Zero-Correction Legendre Prime-Counting Identity at Cube-Root Cutoff:**
for EVERY `1 ≤ N` and EVERY cutoff `b` with `N² + 2N < (b + 1)³` (zero `Q_pow`, zero `C₂`,
zero `upperCredit`, zero triprimes!):
`2 * M - C₁ = π_chart(N, b)` IDENTICALLY! -/
theorem legendre_quadCarrier_cubeRoot_pure_zero_correction_identity
    (P_acc : ℕ → Prop) [DecidablePred P_acc] (hN : 1 ≤ N)
    (hpow : N * N + 2 * N < (b + 1) ^ 3) :
    let S := quadCarrier P_acc N b
    2 * (S.card : ℤ) - (∑ x ∈ S, (splitFullCount P_acc x : ℤ)) =
      ((S.filter Nat.Prime).card : ℤ) := by
  intro S
  have hsum : ∑ x ∈ S, (2 - (splitFullCount P_acc x : ℤ)) =
      ∑ x ∈ S, (if x.Prime then (1 : ℤ) else 0) := by
    refine sum_congr rfl fun x hx => ?_
    have hr := (legendre_quadCarrier_cubeRoot_zero_qpow_and_zero_triprimes P_acc hN hpow hx).2.2.2
    rw [hr]
    split_ifs <;> norm_num
  have hlhs : ∑ x ∈ S, (2 - (splitFullCount P_acc x : ℤ)) =
      2 * (S.card : ℤ) - (∑ x ∈ S, (splitFullCount P_acc x : ℤ)) := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_comm (S.card : ℤ) 2]
  have hrhs : ∑ x ∈ S, (if x.Prime then (1 : ℤ) else 0) = ((S.filter Nat.Prime).card : ℤ) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  linarith

/-- Concrete cube-root specialization at `b = icbrtNat (N*N + 2*N)`: `2 * M - C₁ = π_chart`! -/
theorem legendre_quadCarrier_icbrt_pure_zero_correction_identity
    (P_acc : ℕ → Prop) [DecidablePred P_acc] (hN : 1 ≤ N) :
    let b := icbrtNat (N * N + 2 * N)
    let S := quadCarrier P_acc N b
    2 * (S.card : ℤ) - (∑ x ∈ S, (splitFullCount P_acc x : ℤ)) =
      ((S.filter Nat.Prime).card : ℤ) :=
  legendre_quadCarrier_cubeRoot_pure_zero_correction_identity P_acc hN
    (icbrtNat_spec (N * N + 2 * N)).2

/-- **Direct Pure-Headroom Legendre Prime Extractor at Cube-Root Cutoff:**
if `C₁ < 2 * M` on `quadCarrier P_acc N b` with `N² + 2N < (b + 1)³`, then `(N², (N+1)²)`
contains a prime! -/
theorem exists_prime_in_legendre_shell_of_pure_headroom
    (P_acc : ℕ → Prop) [DecidablePred P_acc] (hN : 1 ≤ N)
    (hpow : N * N + 2 * N < (b + 1) ^ 3)
    (hlt : (∑ x ∈ quadCarrier P_acc N b, (splitFullCount P_acc x : ℤ)) <
      2 * ((quadCarrier P_acc N b).card : ℤ)) :
    ∃ p ∈ shellSet N, p.Prime := by
  have hid := legendre_quadCarrier_cubeRoot_pure_zero_correction_identity P_acc hN hpow
  have hposZ : (0 : ℤ) < (((quadCarrier P_acc N b).filter Nat.Prime).card : ℤ) := by linarith
  have hpos : 0 < ((quadCarrier P_acc N b).filter Nat.Prime).card := by exact_mod_cast hposZ
  obtain ⟨p, hp⟩ := card_pos.mp hpos
  obtain ⟨hpS, hpp⟩ := mem_filter.mp hp
  exact ⟨p, (mem_filter.mp (mem_filter.mp hpS).1).1, hpp⟩

-- ============================================================================
-- Section 2: Bilateral Open Clear-Shell Extinction on `((N-1)², N²) ∪ (N², (N+1)²)`
-- ============================================================================

/-- No perfect square lies in the strict lower open shell `((N-1)², N²)` (`0 < r < 2N - 1`, `1 ≤ N`). -/
theorem bilateralLowerOpen_not_square {r : ℕ} (hN : 1 ≤ N) (hr0 : 0 < r) (hrhi : r < 2 * N - 1)
    (q : ℕ) : q * q ≠ N * N - r := by
  intro hsq
  have h1 : (N - 1) * (N - 1) + (2 * N - 1) = N * N := by
    cases N with
    | zero => linarith
    | succ k =>
      have h2k : 2 * (k + 1) - 1 = 2 * k + 1 := by
        exact Nat.sub_eq_of_eq_add (by ring)
      rw [Nat.add_sub_cancel, h2k]; ring
  have hlt_sq : r < N * N := by linarith [Nat.zero_le ((N - 1) * (N - 1))]
  have hlo : (N - 1) * (N - 1) < N * N - r := Nat.lt_sub_of_add_lt (by linarith)
  have hhi : N * N - r < N * N := Nat.sub_lt (by linarith) hr0
  by_cases hq : q ≤ N - 1
  · have : q * q ≤ (N - 1) * (N - 1) := Nat.mul_le_mul hq hq
    linarith
  · have hqN : N ≤ q := by
      have : N - 1 + 1 ≤ q := Nat.lt_of_not_ge hq
      have hsub : N - 1 + 1 = N := Nat.sub_add_cancel hN
      linarith
    have : N * N ≤ q * q := Nat.mul_le_mul hqN hqN
    linarith

/-- Helper: any `b`-rough integer `x` with `1 < x ≤ N² + 2N < (b + 1)³` and no square equality
`∀ q, q * q ≠ x` is automatically `Squarefree x` and satisfies `x.primeFactors.card ≤ 2`. -/
private theorem open_nonsquare_cubeRoot_sqfree_and_omega_le_two
    (hx1 : 1 < x) (hx_le : x ≤ N * N + 2 * N) (hpow : N * N + 2 * N < (b + 1) ^ 3)
    (hrough : isZRough b x) (hnsq : ∀ q, q * q ≠ x) :
    Squarefree x ∧ x.primeFactors.card ≤ 2 := by
  have hx_pos : 0 < x := by linarith
  have hsqf : Squarefree x := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hqp hqq
    obtain ⟨m, hm⟩ := hqq
    have hm0 : m ≠ 0 := by intro h0; rw [h0, mul_zero] at hm; exact hx_pos.ne' hm
    have hm1 : m ≠ 1 := by intro h1; rw [h1, mul_one] at hm; exact hnsq q hm.symm
    have hm2 : 2 ≤ m := by
      cases m with
      | zero => exact False.elim (hm0 rfl)
      | succ k =>
        cases k with
        | zero => exact False.elim (hm1 rfl)
        | succ j => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le j))
    have hrp : m.minFac.Prime := Nat.minFac_prime (by linarith)
    have hrd_m : m.minFac ∣ m := Nat.minFac_dvd m
    have hrd_x : m.minFac ∣ x := hm.symm ▸ dvd_mul_of_dvd_right hrd_m (q * q)
    have hqd_x : q ∣ x := hm.symm ▸ dvd_mul_of_dvd_left (dvd_mul_right q q) m
    have hqb : b + 1 ≤ q := above_bank_iff.mp hrough q hqp hqd_x
    have hrb : b + 1 ≤ m.minFac := above_bank_iff.mp hrough m.minFac hrp hrd_x
    have hmb : b + 1 ≤ m := hrb.trans (Nat.le_of_dvd (by linarith) hrd_m)
    have hmul : (b + 1) ^ 3 ≤ q * q * m := by
      have h1 : (b + 1) * (b + 1) ≤ q * q := Nat.mul_le_mul hqb hqb
      have h2 : (b + 1) * (b + 1) * (b + 1) ≤ q * q * m := Nat.mul_le_mul h1 hmb
      have h3 : (b + 1) ^ 3 = (b + 1) * (b + 1) * (b + 1) := by ring
      linarith
    linarith
  have hle2 : x.primeFactors.card ≤ 2 := by
    have hprod_le : (∏ q ∈ x.primeFactors, q) ≤ x :=
      Nat.le_of_dvd hx_pos (Nat.prod_primeFactors_dvd x)
    have hlower : (b + 1) ^ x.primeFactors.card ≤ ∏ q ∈ x.primeFactors, q := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod fun q hq => by
        obtain ⟨hqp, hqd, _⟩ := Nat.mem_primeFactors.mp hq
        exact above_bank_iff.mp hrough q hqp hqd
    by_contra hgt
    have hge : 3 ≤ x.primeFactors.card := Nat.lt_of_not_ge hgt
    have hpow_le : (b + 1) ^ 3 ≤ (b + 1) ^ x.primeFactors.card :=
      Nat.pow_le_pow_right (Nat.succ_pos b) hge
    linarith
  exact ⟨hsqf, hle2⟩

/-- Pure-`ℕ` bilateral open clear-shell carrier on `((N-1)², N²) ∪ (N², (N+1)²)`:
odd offsets `r ∈ (0, 2N - 1)` coprime to `N` (`#150 scaleGcd = 1`) with BOTH mirror arms `b`-rough. -/
noncomputable def bilateralOpenClearCarrier (N b : ℕ) : Finset ℕ :=
  (Finset.Ioo 0 (2 * N - 1)).filter fun r =>
    r % 2 = 1 ∧ Nat.Coprime r N ∧ isZRough b (N * N - r) ∧ isZRough b (N * N + r)

/-- Exact bilateral arm multiplicity `2 ^ (ω(x) - 1)`. -/
def armMultiplicity (x : ℕ) : ℕ :=
  2 ^ (x.primeFactors.card - 1)

/-- **Bilateral Clear-Shell Arm Extinction & Zero Cross-Arm Collision (`#052`):**
for `2 ≤ N`, `2 ≤ b`, `N² + 2N < (b + 1)³`, every `r ∈ bilateralOpenClearCarrier N b` has:
  1. `Squarefree (N² - r) ∧ Squarefree (N² + r)`,
  2. `(N² - r).primeFactors.card ≤ 2 ∧ (N² + r).primeFactors.card ≤ 2`,
  3. `armMultiplicity (N² - r) = if (N² - r).Prime then 1 else 2` (and same for `N² + r`),
  4. `Nat.Coprime (N² - r) (N² + r)` (ZERO `#052` cross-arm collisions!). -/
theorem bilateral_clearShell_cubeRoot_arm_properties {r : ℕ}
    (hN : 2 ≤ N) (hb : 2 ≤ b) (hpow : N * N + 2 * N < (b + 1) ^ 3)
    (hr : r ∈ bilateralOpenClearCarrier N b) :
    Squarefree (N * N - r) ∧ Squarefree (N * N + r) ∧
    (N * N - r).primeFactors.card ≤ 2 ∧ (N * N + r).primeFactors.card ≤ 2 ∧
    armMultiplicity (N * N - r) = (if (N * N - r).Prime then 1 else 2) ∧
    armMultiplicity (N * N + r) = (if (N * N + r).Prime then 1 else 2) ∧
    Nat.Coprime (N * N - r) (N * N + r) := by
  obtain ⟨hIoo, _, hcop_rN, hrm, hrp⟩ := mem_filter.mp hr
  obtain ⟨hr0, hrhi⟩ := mem_Ioo.mp hIoo
  have hr_le_2N : r ≤ 2 * N := by
    have : 2 * N - 1 ≤ 2 * N := Nat.sub_le _ _
    linarith
  have hxm1 : 1 < N * N - r := by
    have h1 : (N - 1) * (N - 1) + (2 * N - 1) = N * N := by
      cases N with
      | zero => linarith
      | succ k =>
        have h2k : 2 * (k + 1) - 1 = 2 * k + 1 := Nat.sub_eq_of_eq_add (by ring)
        rw [Nat.add_sub_cancel, h2k]; ring
    have h2 : 1 ≤ (N - 1) * (N - 1) := by
      have : 1 ≤ N - 1 := Nat.le_sub_of_add_le (by linarith)
      exact Nat.mul_le_mul this this
    have h3 : 1 + r < N * N := by linarith
    exact Nat.lt_sub_of_add_lt h3
  have hxm_le : N * N - r ≤ N * N + 2 * N := (Nat.sub_le _ _).trans (Nat.le_add_right _ _)
  have hxp_shell : N * N + r ∈ shellSet N := mem_Ioc.mpr ⟨by linarith, by linarith⟩
  have hxp1 : 1 < N * N + r := by nlinarith
  have hxp_le : N * N + r ≤ N * N + 2 * N := by linarith
  have hm_prop := open_nonsquare_cubeRoot_sqfree_and_omega_le_two hxm1 hxm_le hpow hrm
    (bilateralLowerOpen_not_square (by linarith) hr0 hrhi)
  have hp_prop := open_nonsquare_cubeRoot_sqfree_and_omega_le_two hxp1 hxp_le hpow hrp
    (legendre_openShell_not_square hxp_shell)
  have harm_eq : ∀ y : ℕ, 1 < y → Squarefree y → y.primeFactors.card ≤ 2 →
      armMultiplicity y = if y.Prime then 1 else 2 := by
    intro y hy1 hsqf hle2
    unfold armMultiplicity
    by_cases hpy : y.Prime
    · simp only [hpy, ↓reduceIte, hpy.primeFactors, card_singleton]; norm_num
    · simp only [hpy, ↓reduceIte]
      have hpos_pf : 1 ≤ y.primeFactors.card :=
        card_pos.mpr (Nat.nonempty_primeFactors.mpr hy1)
      have hne1 : y.primeFactors.card ≠ 1 := fun h1 =>
        hpy ((prime_iff_card_primeFactors_one_and_squarefree hy1).mpr ⟨h1, hsqf⟩)
      have hcard2 : y.primeFactors.card = 2 := by
        cases hc : y.primeFactors.card with
        | zero => linarith
        | succ k =>
          cases k with
          | zero => exact False.elim (hne1 hc)
          | succ k2 =>
            cases k2 with
            | zero => rfl
            | succ k3 => linarith
      rw [hcard2]; norm_num
  have hcop_arms : Nat.Coprime (N * N - r) (N * N + r) := by
    by_contra hnc
    have hgt1 : 1 < Nat.gcd (N * N - r) (N * N + r) := by
      have hne1 : Nat.gcd (N * N - r) (N * N + r) ≠ 1 := hnc
      have hpos : 0 < Nat.gcd (N * N - r) (N * N + r) :=
        Nat.gcd_pos_of_pos_left _ (by linarith)
      exact lt_of_le_of_ne hpos (Ne.symm hne1)
    set q := (Nat.gcd (N * N - r) (N * N + r)).minFac
    have hqp : q.Prime := Nat.minFac_prime hgt1.ne'
    have hqd_g : q ∣ Nat.gcd (N * N - r) (N * N + r) := Nat.minFac_dvd _
    have hqd_m : q ∣ N * N - r := hqd_g.trans (Nat.gcd_dvd_left _ _)
    have hqd_p : q ∣ N * N + r := hqd_g.trans (Nat.gcd_dvd_right _ _)
    have hq_ge3 : 3 ≤ q := by
      have := above_bank_iff.mp hrm q hqp hqd_m
      linarith
    have hq_ne2 : q ≠ 2 := by linarith
    have hr_le_NN : r ≤ N * N := by nlinarith
    have hsum_eq : (N * N - r) + (N * N + r) = 2 * (N * N) := by
      have hsub : N * N - r + r = N * N := Nat.sub_add_cancel hr_le_NN
      linarith
    have hdiff_eq : (N * N + r) - (N * N - r) = 2 * r := by
      have hsub : N * N - r + r = N * N := Nat.sub_add_cancel hr_le_NN
      exact Nat.sub_eq_of_eq_add (by linarith)
    have hqd_2NN : q ∣ 2 * (N * N) := hsum_eq ▸ dvd_add hqd_m hqd_p
    have hqd_2r : q ∣ 2 * r := hdiff_eq ▸ Nat.dvd_sub hqd_p hqd_m
    have hqd_NN : q ∣ N * N := (hqp.dvd_mul.mp hqd_2NN).resolve_left fun h2 =>
      hq_ne2 ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp h2)
    have hqd_r : q ∣ r := (hqp.dvd_mul.mp hqd_2r).resolve_left fun h2 =>
      hq_ne2 ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp h2)
    have hqd_N : q ∣ N := (hqp.dvd_mul.mp hqd_NN).elim id id
    have hqd_1 : q ∣ 1 := hcop_rN.gcd_eq_one ▸ Nat.dvd_gcd hqd_r hqd_N
    exact hqp.not_dvd_one hqd_1
  exact ⟨hm_prop.1, hp_prop.1, hm_prop.2, hp_prop.2,
    harm_eq _ hxm1 hm_prop.1 hm_prop.2, harm_eq _ hxp1 hp_prop.1 hp_prop.2, hcop_arms⟩

/-- **HEADLINE 2 — Pure Zero-Correction Bilateral Either-Arm Legendre & Goldbach `2N²` Join:**
for `2 ≤ N`, `2 ≤ b`, `N² + 2N < (b + 1)³` on `S = bilateralOpenClearCarrier N b`:
  1. `4 * M - C₁₋ - C₁₊ = π₋ + π₊` (exact either-arm bilateral Legendre prime identity, ZERO `Q_pow`, ZERO `C₂`!),
  2. `3 * M - C₁₋ - C₁₊ = π₋ + π₊ - M ≤ π_both` (exact simultaneous Goldbach `2N²` mirror join!). -/
theorem bilateral_clearShell_cubeRoot_either_and_goldbach_join
    (hN : 2 ≤ N) (hb : 2 ≤ b) (hpow : N * N + 2 * N < (b + 1) ^ 3) :
    let S := bilateralOpenClearCarrier N b
    let C1m : ℤ := ∑ r ∈ S, (armMultiplicity (N * N - r) : ℤ)
    let C1p : ℤ := ∑ r ∈ S, (armMultiplicity (N * N + r) : ℤ)
    let pim : ℤ := ((S.filter fun r => (N * N - r).Prime).card : ℤ)
    let pip : ℤ := ((S.filter fun r => (N * N + r).Prime).card : ℤ)
    let pib : ℤ := ((S.filter fun r => (N * N - r).Prime ∧ (N * N + r).Prime).card : ℤ)
    4 * (S.card : ℤ) - C1m - C1p = pim + pip ∧
    3 * (S.card : ℤ) - C1m - C1p = pim + pip - (S.card : ℤ) ∧
    3 * (S.card : ℤ) - C1m - C1p ≤ pib := by
  intro S C1m C1p pim pip pib
  have hsum_m : ∑ r ∈ S, (2 - (armMultiplicity (N * N - r) : ℤ)) = pim := by
    have h1 : ∑ r ∈ S, (2 - (armMultiplicity (N * N - r) : ℤ)) =
        ∑ r ∈ S, (if (N * N - r).Prime then (1 : ℤ) else 0) := by
      refine sum_congr rfl fun r hr => ?_
      have hm := (bilateral_clearShell_cubeRoot_arm_properties hN hb hpow hr).2.2.2.2.1
      rw [hm]; split_ifs <;> norm_num
    rw [h1, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have hsum_p : ∑ r ∈ S, (2 - (armMultiplicity (N * N + r) : ℤ)) = pip := by
    have h1 : ∑ r ∈ S, (2 - (armMultiplicity (N * N + r) : ℤ)) =
        ∑ r ∈ S, (if (N * N + r).Prime then (1 : ℤ) else 0) := by
      refine sum_congr rfl fun r hr => ?_
      have hp := (bilateral_clearShell_cubeRoot_arm_properties hN hb hpow hr).2.2.2.2.2.1
      rw [hp]; split_ifs <;> norm_num
    rw [h1, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have hlin_m : 2 * (S.card : ℤ) - C1m = pim := by
    have := hsum_m
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_comm (S.card : ℤ) 2] at this
    exact this
  have hlin_p : 2 * (S.card : ℤ) - C1p = pip := by
    have := hsum_p
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_comm (S.card : ℤ) 2] at this
    exact this
  have hjoin_le : pim + pip - (S.card : ℤ) ≤ pib := by
    have hpt : ∑ r ∈ S, ((if (N * N - r).Prime then (1 : ℤ) else 0) +
        (if (N * N + r).Prime then (1 : ℤ) else 0) - 1) ≤
        ∑ r ∈ S, (if (N * N - r).Prime ∧ (N * N + r).Prime then (1 : ℤ) else 0) := by
      refine sum_le_sum fun r _ => ?_
      by_cases h1 : (N * N - r).Prime <;> by_cases h2 : (N * N + r).Prime <;> simp [h1, h2]
    have hl : ∑ r ∈ S, ((if (N * N - r).Prime then (1 : ℤ) else 0) +
        (if (N * N + r).Prime then (1 : ℤ) else 0) - 1) = pim + pip - (S.card : ℤ) := by
      simp only [sum_sub_distrib, sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, mul_one,
        pim, pip]
    have hr_sum : ∑ r ∈ S, (if (N * N - r).Prime ∧ (N * N + r).Prime then (1 : ℤ) else 0) = pib := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    linarith
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Direct bilateral Goldbach `2N²` simultaneous prime receiver from `3 * M > C₁₋ + C₁₊`. -/
theorem exists_goldbach_2Nsq_pair_of_bilateral_pure_headroom
    (hN : 2 ≤ N) (hb : 2 ≤ b) (hpow : N * N + 2 * N < (b + 1) ^ 3)
    (hlt : (∑ r ∈ bilateralOpenClearCarrier N b, (armMultiplicity (N * N - r) : ℤ)) +
        (∑ r ∈ bilateralOpenClearCarrier N b, (armMultiplicity (N * N + r) : ℤ)) <
        3 * ((bilateralOpenClearCarrier N b).card : ℤ)) :
    ∃ r ∈ bilateralOpenClearCarrier N b,
      (N * N - r).Prime ∧ (N * N + r).Prime ∧ (N * N - r) + (N * N + r) = 2 * N * N := by
  have hle := (bilateral_clearShell_cubeRoot_either_and_goldbach_join hN hb hpow).2.2
  have hposZ : (0 : ℤ) < (((bilateralOpenClearCarrier N b).filter
      fun r => (N * N - r).Prime ∧ (N * N + r).Prime).card : ℤ) := by linarith
  have hpos : 0 < ((bilateralOpenClearCarrier N b).filter
      fun r => (N * N - r).Prime ∧ (N * N + r).Prime).card := by exact_mod_cast hposZ
  obtain ⟨r, hr⟩ := card_pos.mp hpos
  obtain ⟨hrS, hpm, hpp⟩ := mem_filter.mp hr
  have hrhi : r < 2 * N - 1 := (mem_Ioo.mp (mem_filter.mp hrS).1).2
  have hr_le_NN : r ≤ N * N := by
    have : 2 * N - 1 ≤ 2 * N := Nat.sub_le _ _
    nlinarith
  have hsum : (N * N - r) + (N * N + r) = 2 * N * N := by
    have hsub : N * N - r + r = N * N := Nat.sub_add_cancel hr_le_NN
    linarith
  exact ⟨r, hrS, hpm, hpp, hsum⟩

-- ============================================================================
-- Section 3: Cube-Root `b`-Rough Cofactor Primality & Short-Progression `I_p` Sound Bounds
-- ============================================================================

/-- **Cube-Root `b`-Rough Cofactor Automatic Primality (Why `bcut_lock == E_open_actual` at `cbrt`!):**
whenever `N² + 2N < (b + 1)³`, `b < p`, `1 < u`, `p * u ≤ N² + 2N`, and `isZRough b u`,
`u` is AUTOMATICALLY prime (`u.Prime`)! -/
theorem cubeRoot_cofactor_bRough_prime {u : ℕ}
    (hpow : N * N + 2 * N < (b + 1) ^ 3) (hp : b < p) (hu1 : 1 < u)
    (hpu : p * u ≤ N * N + 2 * N) (hrough : isZRough b u) :
    u.Prime := by
  by_contra hnp
  set q := u.minFac
  have hqp : q.Prime := Nat.minFac_prime hu1.ne'
  have hqd : q ∣ u := Nat.minFac_dvd u
  have hqb : b + 1 ≤ q := above_bank_iff.mp hrough q hqp hqd
  have hq2 : q * q ≤ u := by
    rw [← sq]
    exact Nat.minFac_sq_le_self (by linarith) hnp
  have hpb : b + 1 ≤ p := hp
  have hcube : (b + 1) ^ 3 ≤ p * u := by
    have h1 : (b + 1) * (b + 1) ≤ q * q := Nat.mul_le_mul hqb hqb
    have h2 : (b + 1) * ((b + 1) * (b + 1)) ≤ p * u := Nat.mul_le_mul hpb (h1.trans hq2)
    have h3 : (b + 1) ^ 3 = (b + 1) * ((b + 1) * (b + 1)) := by ring
    linarith
  linarith

/-- Any `W`-periodic predicate `P` has identical cardinality on EVERY shifted full `W`-block
`Ico a (a + W)` (100% phase-independent of `a`!). -/
theorem periodic_filter_card_Ico_block_eq (P : ℕ → Prop) [DecidablePred P]
    (hW : 0 < W) (hper : ∀ i, P (i + W) ↔ P i) (a : ℕ) :
    ((Finset.Ico a (a + W)).filter P).card = ((Finset.range W).filter P).card := by
  have hper_mod : ∀ i, P i ↔ P (i % W) := by
    intro i
    have hmul : ∀ k n, P (n + k * W) ↔ P n := by
      intro k
      induction k with
      | zero => intro n; simp
      | succ k ih =>
        intro n
        have heq : n + (k + 1) * W = (n + k * W) + W := by ring
        rw [heq, hper, ih]
    have hdiv : i % W + (i / W) * W = i := by
      have := Nat.div_add_mod i W
      linarith
    conv_lhs => rw [← hdiv]
    exact hmul (i / W) (i % W)
  refine Finset.card_nbij (fun i => i % W) ?_ ?_ ?_
  · intro i hi
    obtain ⟨hIco, hPi⟩ := mem_filter.mp (mem_coe.mp hi)
    exact mem_coe.mpr (mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt i hW), (hper_mod i).mp hPi⟩)
  · intro i hi j hj heq
    obtain ⟨hIco_i, _⟩ := mem_filter.mp (mem_coe.mp hi)
    obtain ⟨hIco_j, _⟩ := mem_filter.mp (mem_coe.mp hj)
    obtain ⟨hai, hbi⟩ := mem_Ico.mp hIco_i
    obtain ⟨haj, hbj⟩ := mem_Ico.mp hIco_j
    have hdi := Nat.div_add_mod i W
    have hdj := Nat.div_add_mod j W
    have hdiv_eq : i / W = j / W := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : i / W + 1 ≤ j / W := hlt
        have : W * (i / W + 1) ≤ W * (j / W) := Nat.mul_le_mul_left W hle
        nlinarith
      · have hle : j / W + 1 ≤ i / W := hgt
        have : W * (j / W + 1) ≤ W * (i / W) := Nat.mul_le_mul_left W hle
        nlinarith
    nlinarith
  · intro r hr
    obtain ⟨hrW, hPr⟩ := mem_filter.mp (mem_coe.mp hr)
    have hrlt : r < W := mem_range.mp hrW
    set am := a % W
    by_cases hle : am ≤ r
    · have hdiv : W * (a / W) + am = a := Nat.div_add_mod a W
      have hsub : am + (r - am) = r := Nat.add_sub_cancel' hle
      have h1 : a + (r - am) = W * (a / W) + r := by linarith
      have hmod : (a + (r - am)) % W = r := by
        rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hrlt]
      have hlt : a + (r - am) < a + W := by
        have : r - am < W := lt_of_le_of_lt (Nat.sub_le r am) hrlt
        linarith
      refine ⟨a + (r - am), ?_, hmod⟩
      exact mem_coe.mpr (mem_filter.mpr
        ⟨mem_Ico.mpr ⟨Nat.le_add_right _ _, hlt⟩, (hper_mod _).mpr (hmod.symm ▸ hPr)⟩)
    · have hgt : r < am := Nat.lt_of_not_ge hle
      have ham_lt : am < W := Nat.mod_lt a hW
      have hdiv : W * (a / W) + am = a := Nat.div_add_mod a W
      have hsub : am + (W - am) = W := Nat.add_sub_cancel' ham_lt.le
      have h1 : a + (W - am + r) = W * (a / W + 1) + r := by linarith
      have hmod : (a + (W - am + r)) % W = r := by
        rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hrlt]
      have hlt : a + (W - am + r) < a + W := by linarith
      refine ⟨a + (W - am + r), ?_, hmod⟩
      exact mem_coe.mpr (mem_filter.mpr
        ⟨mem_Ico.mpr ⟨Nat.le_add_right _ _, hlt⟩, (hper_mod _).mpr (hmod.symm ▸ hPr)⟩)

/-- Exact block-prefix decomposition: for any `W`-periodic predicate `P` and `q : ℕ`,
`((Finset.range (q * W)).filter P).card = q * ((Finset.range W).filter P).card`. -/
theorem periodic_filter_card_range_mul_eq (P : ℕ → Prop) [DecidablePred P]
    (hW : 0 < W) (hper : ∀ i, P (i + W) ↔ P i) (q : ℕ) :
    ((Finset.range (q * W)).filter P).card = q * ((Finset.range W).filter P).card := by
  induction q with
  | zero => simp
  | succ k ih =>
    have hunion : Finset.range ((k + 1) * W) = Finset.range (k * W) ∪ Finset.Ico (k * W) (k * W + W) := by
      ext i
      simp only [mem_range, mem_union, mem_Ico]
      have hmul : (k + 1) * W = k * W + W := by ring
      rw [hmul]
      constructor
      · intro hi
        by_cases h : i < k * W
        · exact Or.inl h
        · exact Or.inr ⟨Nat.le_of_not_lt h, hi⟩
      · rintro (h | ⟨_, h⟩)
        · exact Nat.lt_add_right W h
        · exact h
    have hdisj : Disjoint ((Finset.range (k * W)).filter P)
        ((Finset.Ico (k * W) (k * W + W)).filter P) := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      have a1 := mem_range.mp (mem_filter.mp h1).1
      have a2 := (mem_Ico.mp (mem_filter.mp h2).1).1
      linarith
    rw [hunion, filter_union, card_union_of_disjoint hdisj, ih,
      periodic_filter_card_Ico_block_eq P hW hper (k * W)]
    ring

/-- **Exact `#010/#013` Phase-Free Periodic Interval Bounds (Full-Block Lower + Anchored Tail Upper):**
for EVERY `W`-periodic `P` (`0 < W`) and EVERY length `K : ℕ`:
  `(K / W) * ρ ≤ ((Finset.range K).filter P).card ≤ (K / W) * ρ + min (K % W) ρ`! -/
theorem periodic_filter_card_range_bounds (P : ℕ → Prop) [DecidablePred P]
    (hW : 0 < W) (hper : ∀ i, P (i + W) ↔ P i) (K : ℕ) :
    let ρ := ((Finset.range W).filter P).card
    (K / W) * ρ ≤ ((Finset.range K).filter P).card ∧
    ((Finset.range K).filter P).card ≤ (K / W) * ρ + min (K % W) ρ := by
  intro ρ
  have hdiv : (K / W) * W + K % W = K := by
    have := Nat.div_add_mod K W
    linarith
  have hrem_lt : K % W < W := Nat.mod_lt K hW
  have hunion : Finset.range K = Finset.range ((K / W) * W) ∪ Finset.Ico ((K / W) * W) K := by
    ext i
    simp only [mem_range, mem_union, mem_Ico]
    constructor
    · intro hi
      by_cases h : i < (K / W) * W
      · exact Or.inl h
      · exact Or.inr ⟨Nat.le_of_not_lt h, hi⟩
    · rintro (h | ⟨_, h⟩)
      · exact lt_of_lt_of_le h (Nat.div_mul_le_self K W)
      · exact h
  have hdisj : Disjoint ((Finset.range ((K / W) * W)).filter P)
      ((Finset.Ico ((K / W) * W) K).filter P) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    have a1 := mem_range.mp (mem_filter.mp h1).1
    have a2 := (mem_Ico.mp (mem_filter.mp h2).1).1
    linarith
  have hsplit : ((Finset.range K).filter P).card =
      (K / W) * ρ + ((Finset.Ico ((K / W) * W) K).filter P).card := by
    rw [hunion, filter_union, card_union_of_disjoint hdisj,
      periodic_filter_card_range_mul_eq P hW hper (K / W)]
  have htail_le_rem : ((Finset.Ico ((K / W) * W) K).filter P).card ≤ K % W := by
    calc ((Finset.Ico ((K / W) * W) K).filter P).card
        ≤ (Finset.Ico ((K / W) * W) K).card := card_filter_le _ _
      _ = K - (K / W) * W := Nat.card_Ico _ _
      _ = K % W := Nat.sub_eq_of_eq_add (by linarith)
  have htail_le_rho : ((Finset.Ico ((K / W) * W) K).filter P).card ≤ ρ := by
    have hsub : Finset.Ico ((K / W) * W) K ⊆ Finset.Ico ((K / W) * W) ((K / W) * W + W) := by
      intro i hi
      obtain ⟨h1, h2⟩ := mem_Ico.mp hi
      exact mem_Ico.mpr ⟨h1, by linarith⟩
    calc ((Finset.Ico ((K / W) * W) K).filter P).card
        ≤ ((Finset.Ico ((K / W) * W) ((K / W) * W + W)).filter P).card :=
          card_le_card (filter_subset_filter P hsub)
      _ = ρ := periodic_filter_card_Ico_block_eq P hW hper ((K / W) * W)
  exact ⟨by linarith, by rw [hsplit]; exact Nat.add_le_add_left (le_min htail_le_rem htail_le_rho) _⟩

/-- **Anchored Sub-Wheel Telescoping Bound (Fixes `v3.70-GUARD-LEG-01` Short-Progression Saturation!):**
if `P` (`W`-periodic) implies a coarser sub-wheel predicate `P_sub` (`W_sub`-periodic), then the
remainder tail `[ (K/W)*W, K )` can be sliced further by `W_sub`, giving:
`((Finset.range K).filter P).card ≤ (K / W) * ρ + min ((K % W) / W_sub * ρ_sub + min ((K % W) % W_sub) ρ_sub) ρ`! -/
theorem anchored_subwheel_telescope_le {W_sub : ℕ}
    (P P_sub : ℕ → Prop) [DecidablePred P] [DecidablePred P_sub]
    (hW : 0 < W) (hWsub : 0 < W_sub)
    (hper : ∀ i, P (i + W) ↔ P i) (hper_sub : ∀ i, P_sub (i + W_sub) ↔ P_sub i)
    (himp : ∀ i, P i → P_sub i) (K : ℕ) :
    let ρ := ((Finset.range W).filter P).card
    let ρ_sub := ((Finset.range W_sub).filter P_sub).card
    ((Finset.range K).filter P).card ≤
      (K / W) * ρ + min (((K % W) / W_sub) * ρ_sub + min ((K % W) % W_sub) ρ_sub) ρ := by
  intro ρ ρ_sub
  have hdiv : (K / W) * W + K % W = K := by have := Nat.div_add_mod K W; linarith
  have hrem_lt : K % W < W := Nat.mod_lt K hW
  have hunion : Finset.range K = Finset.range ((K / W) * W) ∪ Finset.Ico ((K / W) * W) K := by
    ext i; simp only [mem_range, mem_union, mem_Ico]
    constructor
    · intro hi; by_cases h : i < (K / W) * W; exact Or.inl h; exact Or.inr ⟨Nat.le_of_not_lt h, hi⟩
    · rintro (h | ⟨_, h⟩)
      · exact lt_of_lt_of_le h (by linarith [Nat.zero_le (K % W)])
      · exact h
  have hdisj : Disjoint ((Finset.range ((K / W) * W)).filter P)
      ((Finset.Ico ((K / W) * W) K).filter P) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    have a1 := mem_range.mp (mem_filter.mp h1).1
    have a2 := (mem_Ico.mp (mem_filter.mp h2).1).1; linarith
  have hsplit : ((Finset.range K).filter P).card =
      (K / W) * ρ + ((Finset.Ico ((K / W) * W) K).filter P).card := by
    rw [hunion, filter_union, card_union_of_disjoint hdisj,
      periodic_filter_card_range_mul_eq P hW hper (K / W)]
  have htail_le_rho : ((Finset.Ico ((K / W) * W) K).filter P).card ≤ ρ := by
    have hsub : Finset.Ico ((K / W) * W) K ⊆ Finset.Ico ((K / W) * W) ((K / W) * W + W) := by
      intro i hi; obtain ⟨h1, h2⟩ := mem_Ico.mp hi; exact mem_Ico.mpr ⟨h1, by linarith⟩
    calc ((Finset.Ico ((K / W) * W) K).filter P).card
        ≤ ((Finset.Ico ((K / W) * W) ((K / W) * W + W)).filter P).card :=
          card_le_card (filter_subset_filter P hsub)
      _ = ρ := periodic_filter_card_Ico_block_eq P hW hper ((K / W) * W)
  -- Shift the tail `Ico ((K/W)*W) K` down to `range (K % W)` with shifted `W_sub`-periodic `P_sub`!
  set base := (K / W) * W
  set P_shift : ℕ → Prop := fun j => P_sub (base + j)
  have hper_shift : ∀ j, P_shift (j + W_sub) ↔ P_shift j := by
    intro j; dsimp only [P_shift]; rw [← Nat.add_assoc]; exact hper_sub (base + j)
  have hrho_shift : ((Finset.range W_sub).filter P_shift).card = ρ_sub := by
    have hbij : ((Finset.range W_sub).filter P_shift).card =
        ((Finset.Ico base (base + W_sub)).filter P_sub).card := by
      refine Finset.card_nbij (fun j => base + j) ?_ ?_ ?_
      · intro j hj
        obtain ⟨hjW, hPj⟩ := mem_filter.mp (mem_coe.mp hj)
        exact mem_coe.mpr (mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.le_add_right _ _, by
          have := mem_range.mp hjW; linarith⟩, hPj⟩)
      · intro j₁ _ j₂ _ heq; exact Nat.add_left_cancel heq
      · intro i hi
        obtain ⟨hIco, hPi⟩ := mem_filter.mp (mem_coe.mp hi)
        obtain ⟨h1, h2⟩ := mem_Ico.mp hIco
        refine ⟨i - base, mem_coe.mpr (mem_filter.mpr ⟨mem_range.mpr (by
          exact Nat.sub_lt_left_of_lt_add h1 (by linarith)), ?_⟩), Nat.add_sub_cancel' h1⟩
        dsimp only [P_shift]; rw [Nat.add_sub_cancel' h1]; exact hPi
    rw [hbij, periodic_filter_card_Ico_block_eq P_sub hWsub hper_sub base]
  have htail_le_shift : ((Finset.Ico base K).filter P).card ≤
      ((Finset.range (K % W)).filter P_shift).card := by
    have h1 : ((Finset.Ico base K).filter P).card ≤ ((Finset.Ico base K).filter P_sub).card :=
      card_le_card fun i hi => by
        obtain ⟨hIco, hPi⟩ := mem_filter.mp hi
        exact mem_filter.mpr ⟨hIco, himp i hPi⟩
    have h2 : ((Finset.Ico base K).filter P_sub).card =
        ((Finset.range (K % W)).filter P_shift).card := by
      refine Finset.card_nbij (fun i => i - base) ?_ ?_ ?_
      · intro i hi
        obtain ⟨hIco, hPi⟩ := mem_filter.mp (mem_coe.mp hi)
        obtain ⟨hlo, hhi⟩ := mem_Ico.mp hIco
        refine mem_coe.mpr (mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩)
        · exact Nat.sub_lt_left_of_lt_add hlo (by linarith)
        · dsimp only [P_shift]; rw [Nat.add_sub_cancel' hlo]; exact hPi
      · intro i₁ hi₁ i₂ hi₂ heq
        have h1lo := (mem_Ico.mp (mem_filter.mp (mem_coe.mp hi₁)).1).1
        have h2lo := (mem_Ico.mp (mem_filter.mp (mem_coe.mp hi₂)).1).1
        have := congrArg (base + ·) heq
        rwa [Nat.add_sub_cancel' h1lo, Nat.add_sub_cancel' h2lo] at this
      · intro j hj
        obtain ⟨hjR, hPj⟩ := mem_filter.mp (mem_coe.mp hj)
        refine ⟨base + j, mem_coe.mpr (mem_filter.mpr ⟨mem_Ico.mpr
          ⟨Nat.le_add_right _ _, by have := mem_range.mp hjR; linarith⟩, hPj⟩),
          Nat.add_sub_cancel_left base j⟩
    exact h1.trans_eq h2
  have hshift_ub := (periodic_filter_card_range_bounds P_shift hWsub hper_shift (K % W)).2
  rw [hrho_shift] at hshift_ub
  rw [hsplit]
  exact Nat.add_le_add_left (le_min (htail_le_shift.trans hshift_ub) htail_le_rho) _

/-- **Universal Pure-`ℕ` 2-Ray Bonferroni Inclusion-Exclusion Inequality (Zero Subtraction, Zero `Classical`):**
for ANY finite base set `A`, ANY finite prime/ray set `Q`, and ANY family of bad sets `B : ℕ → Finset ℕ`:
  `|(A \ ⋃_{q ∈ Q} B q)| + ∑_{q ∈ Q} |A ∩ B q| ≤ |A| + ∑_{(q₁, q₂) ∈ Q² : q₁ < q₂} |A ∩ B q₁ ∩ B q₂|`! -/
theorem bonferroni_twoRay_card_le (A Q : Finset ℕ) (B : ℕ → Finset ℕ) :
    (A.filter fun x => ∀ q ∈ Q, x ∉ B q).card +
      ∑ q ∈ Q, (A ∩ B q).card ≤
    A.card +
      ∑ pq ∈ (Q ×ˢ Q).filter (fun pq => pq.1 < pq.2), (A ∩ B pq.1 ∩ B pq.2).card := by
  -- Express every term as an exact sum over `x ∈ A`!
  have h1 : (A.filter fun x => ∀ q ∈ Q, x ∉ B q).card =
      ∑ x ∈ A, (if ∀ q ∈ Q, x ∉ B q then 1 else 0) :=
    Finset.card_filter _ _
  have h2 : ∑ q ∈ Q, (A ∩ B q).card =
      ∑ x ∈ A, (Q.filter fun q => x ∈ B q).card := by
    calc ∑ q ∈ Q, (A ∩ B q).card
        = ∑ q ∈ Q, ∑ x ∈ A, (if x ∈ B q then 1 else 0) := by
            refine sum_congr rfl fun q _ => ?_
            rw [← Finset.card_filter]
            rfl
      _ = ∑ x ∈ A, ∑ q ∈ Q, (if x ∈ B q then 1 else 0) := sum_comm
      _ = ∑ x ∈ A, (Q.filter fun q => x ∈ B q).card :=
            sum_congr rfl fun x _ => (Finset.card_filter _ _).symm
  have h3 : ∑ pq ∈ (Q ×ˢ Q).filter (fun pq => pq.1 < pq.2), (A ∩ B pq.1 ∩ B pq.2).card =
      ∑ x ∈ A, (((Q.filter fun q => x ∈ B q) ×ˢ (Q.filter fun q => x ∈ B q)).filter
        fun pq => pq.1 < pq.2).card := by
    calc ∑ pq ∈ (Q ×ˢ Q).filter (fun pq => pq.1 < pq.2), (A ∩ B pq.1 ∩ B pq.2).card
        = ∑ pq ∈ (Q ×ˢ Q).filter (fun pq => pq.1 < pq.2),
            ∑ x ∈ A, (if x ∈ B pq.1 ∧ x ∈ B pq.2 then 1 else 0) := by
            refine sum_congr rfl fun pq _ => ?_
            rw [← Finset.card_filter]
            congr 1; ext x; simp [mem_inter, mem_filter]
      _ = ∑ x ∈ A, ∑ pq ∈ (Q ×ˢ Q).filter (fun pq => pq.1 < pq.2),
            (if x ∈ B pq.1 ∧ x ∈ B pq.2 then 1 else 0) := sum_comm
      _ = ∑ x ∈ A, (((Q.filter fun q => x ∈ B q) ×ˢ (Q.filter fun q => x ∈ B q)).filter
            fun pq => pq.1 < pq.2).card := by
            refine sum_congr rfl fun x _ => ?_
            rw [← Finset.card_filter]
            congr 1; ext pq
            simp only [mem_filter, mem_product]
            tauto
  rw [h1, h2, h3, ← sum_add_distrib]
  have hA : A.card = ∑ _x ∈ A, (1 : ℕ) := by simp
  conv_rhs => rw [hA, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  set H := Q.filter fun q => x ∈ B q
  have hpair_card : 2 * ((H ×ˢ H).filter fun pq => pq.1 < pq.2).card = H.card * (H.card - 1) := by
    set S_lt := (H ×ˢ H).filter fun pq => pq.1 < pq.2
    set S_gt := (H ×ˢ H).filter fun pq => pq.2 < pq.1
    have hsym : S_gt.card = S_lt.card := by
      refine Finset.card_nbij (fun pq => (pq.2, pq.1)) ?_ ?_ ?_
      · intro pq hpq
        obtain ⟨hm, hlt⟩ := mem_filter.mp (mem_coe.mp hpq)
        obtain ⟨h1, h2⟩ := mem_product.mp hm
        exact mem_coe.mpr (mem_filter.mpr ⟨mem_product.mpr ⟨h2, h1⟩, hlt⟩)
      · intro p _ q _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro pq hpq
        obtain ⟨hm, hlt⟩ := mem_filter.mp (mem_coe.mp hpq)
        obtain ⟨h1, h2⟩ := mem_product.mp hm
        exact ⟨(pq.2, pq.1), mem_coe.mpr (mem_filter.mpr ⟨mem_product.mpr ⟨h2, h1⟩, hlt⟩), rfl⟩
    have hunion : S_lt ∪ S_gt = H.offDiag := by
      ext pq
      simp only [S_lt, S_gt, mem_union, mem_filter, mem_product, mem_offDiag]
      constructor
      · rintro (⟨⟨h1, h2⟩, hlt⟩ | ⟨⟨h1, h2⟩, hgt⟩)
        · exact ⟨h1, h2, ne_of_lt hlt⟩
        · exact ⟨h1, h2, ne_of_gt hgt⟩
      · rintro ⟨h1, h2, hne⟩
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨⟨h1, h2⟩, hlt⟩
        · exact Or.inr ⟨⟨h1, h2⟩, hgt⟩
    have hdisj : Disjoint S_lt S_gt := by
      rw [Finset.disjoint_left]; intro pq h1 h2
      have a1 := (mem_filter.mp h1).2
      have a2 := (mem_filter.mp h2).2; linarith
    have hoff : H.offDiag.card = H.card * (H.card - 1) := by
      rw [offDiag_card]
      cases h : H.card with
      | zero => simp
      | succ k => simp only [Nat.add_sub_cancel]; exact Nat.sub_eq_of_eq_add (by ring)
    have hu_card := card_union_of_disjoint hdisj
    rw [hunion, hoff, hsym, ← two_mul] at hu_card
    exact hu_card.symm
  split_ifs with hforall
  · have hH0 : H.card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact hforall
    rw [hH0, add_zero]
    exact Nat.le_add_right 1 _
  · rw [zero_add]
    set k := H.card
    have h2le : 2 * k ≤ 2 + k * (k - 1) := by
      cases k with
      | zero => simp
      | succ j =>
        simp only [Nat.add_sub_cancel]
        cases j with
        | zero => norm_num
        | succ t => nlinarith
    linarith

/-- **HEADLINE 3 — Unified Sound `screenedOpenPairs2x` Receiver (Lagwise Minimum of Anchored Sub-Wheel & 2-Ray Bonferroni):**
if for each open lag `Δ ∈ Icc (L + 1) (m - 1)` we have ANY two valid sound upper bounds `ub₁ Δ` and `ub₂ Δ`
on `lagHitCount S Δ` (e.g. `anchored_subwheel_telescope_le` and `bonferroni_twoRay_card_le`), then
`screenedOpenPairs2x L S ≤ 2 * ∑ Δ ∈ Icc (L + 1) (m - 1), min (ub₁ Δ) (ub₂ Δ)`! -/
theorem shortProg_screenedOpenPairs2x_sound_ub {S : Finset ℕ} (hsub : S ⊆ Finset.range m)
    (L : ℕ) (ub₁ ub₂ : ℕ → ℕ)
    (h1 : ∀ Δ ∈ Finset.Icc (L + 1) (m - 1), lagHitCount S Δ ≤ ub₁ Δ)
    (h2 : ∀ Δ ∈ Finset.Icc (L + 1) (m - 1), lagHitCount S Δ ≤ ub₂ Δ) :
    screenedOpenPairs2x L S ≤
      2 * ∑ Δ ∈ Finset.Icc (L + 1) (m - 1), min (ub₁ Δ) (ub₂ Δ) := by
  rw [screenedOpenPairs2x_eq_two_mul_sum_lagHits hsub L]
  exact Nat.mul_le_mul_left 2 (sum_le_sum fun Δ hΔ => le_min (h1 Δ hΔ) (h2 Δ hΔ))

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

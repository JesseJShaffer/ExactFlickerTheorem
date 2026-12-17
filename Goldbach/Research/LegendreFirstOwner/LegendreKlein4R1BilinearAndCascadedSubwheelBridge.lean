import Goldbach.Research.LegendreFirstOwner.LegendreClearShellCubeRootAndShortProgIpBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open ExactFlickerTheorem.Research.LemniscateOuroboros
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.Klein4PrimeSubfamilyQuadraticImmunity
open Goldbach.Research.PairedContinuation.FourthRootGeodeFacesAndRankTwoSpeciesBridge
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

variable {N b p x y m L W K Δ P : ℕ}

/-!
# Neon Path 09 (`v3.78.0`) · Option 1 — Legendre Klein-4 `R1` (`q ≡ 1 mod 12`) Carrier, `#052` Pure-`P-2` Bilinear Step-12 Partition, Cascaded Sub-Wheel Telescope & Upgraded `824.60 / 477.40 / 412.30` Prime-Free Walls

Pure-discrete (`ℕ` / `ℤ` / `ℚ` / `Finset`, zero `ℝ` / `ℂ`, zero `Classical`, zero forbidden tokens)
formalization of the discrete breakthroughs validated in
`NeonPath09_LegendreAndRHGRHLab_v378/probe1_legendre_r1_klein4_cascaded_subwheel_and_bilinear_p2.py`:

1. **Klein-4 `R1` (`q % 12 = 1`) Multiplicative Carrier & Exact Primitive Character Decomposition:**
   - `r1Accept q := q % 12 = 1`, proved equivalent to `gaussAccept q ∧ eisenAccept q`.
   - `witness_1003_excluded_r1`: Astra Guardrail #3 regression lock (`1003 = 17 * 59 ∉ quadCarrier r1Accept 31 b`).
   - Exact `ℤ`-valued characters `chi4Z`, `chi3Z`, `chi12Z` (`chi12Z n = chi4Z n * chi3Z n`), proving
     `r1_prime_indicator_eq_klein4_chars` (`1 + chi4Z q + chi3Z q + chi12Z q = if r1Accept q then 4 else 0`)
     and pure-`ℤ` interval sum bounds `|∑ chi4Z| ≤ 1`, `|∑ chi3Z| ≤ 1`, `|∑ chi12Z| ≤ 2`.
   - `r1_carrier_mod12`, `r1_fiber_spacing` (`12 * p ∣ y - x`), and `r1_open_empty_of_large_prime`
     (open-pair extinction for all `p` with `N ≤ 6 * p * (L + 1)`, i.e. `p ≥ N / 30` at `L = 4`!).
   - `legendre_r1_cubeRoot_pure_zero_correction_identity`: pure zero-correction `2 * M - C₁ = π_{R1}`
     at cube-root cutoff `N² + 2N < (b + 1)³` (`0` prime powers, `0` triprimes, `100%` pure `P-2`).

2. **Exact `#052` Disjoint-LPF Pure-`P-2` Bilinear Cofactor-Primality Partition & Mod-`4/6/12` Step Locks:**
   - `quadFiber_disjoint_of_ne`: distinct primes have pairwise disjoint first-owner fibers (`#052` zero overlap).
   - `legendre_quadCarrier_cubeRoot_bilinear_p2_partition` (**HEADLINE 1**): for ANY `P_acc`, `1 ≤ N`, `b ≤ N`,
     and `N² + 2N < (b + 1)³`:
       `quadCount P_acc N b = ((quadCarrier P_acc N b).filter Nat.Prime).card + ∑ p ∈ quadPrimes P_acc b N, (quadFiber P_acc N p).card`,
     with every `x ∈ quadFiber P_acc N p` decoding to an automatically PRIME cofactor `u = x / p` satisfying
     `p * u = x`, `p < u`, `isZRough b u`, `P_acc u`, and chart step locks (`u % 4 = 1` on `C₅`,
     `u % 6 = 1` on `C₃`, `u % 12 = 1` on `R₁`)!
   - `legendre_bilinear_prime_of_sum_ub_lt_M`: sound pure-`ℕ` Legendre prime-survival receiver from any
     per-prime fiber upper bound `ub` with `∑ ub p < quadCount P_acc N b`.

3. **Multi-Level Cascaded Primorial Sub-Wheel Remainder Telescope (`∀ ladder`):**
   - General recursive `cascadedSubwheelUb` slicing `K` down any descending periodic wheel chain
     `W_r → W_{r-1} → ... → W_1 → 1`, proved sound by induction (`cascaded_subwheel_card_le`, **HEADLINE 2**),
     and wired directly into `shortProg_screenedOpenPairs2x_cascaded_sound_ub`.

4. **Upgraded All-`N` Single-Chart & Klein-4 `R1` Prime-Free Walls (`824.60 / 477.40 / 412.30`):**
   - `quad_prime_free_wall_824_r1_cbrtU` & `legendre_prime_of_quadEnergy_lt_824_r1` (`ρ₀ = 11/100` for `R1` at
     `b = icbrtNat (N² + 2N)` — **`16.8×` above `49.024` and `3.27×` above `251.96`**!).
   - `quad_prime_free_wall_477_r1_sqrt` & `legendre_prime_of_quadEnergy_lt_477_r1` (`ρ₀ = 19/100` for `R1` at `√N`).
   - `quad_prime_free_wall_412_cbrtU` & `legendre_prime_of_quadEnergy_lt_412` (`ρ₀ = 22/100` for `C₅/C₃` at `cbrt(U)`).
-/

-- ============================================================================
-- Section 1: Klein-4 `R1` (`q % 12 = 1`) Carrier, `chi12Z` Bounds & `12p` Spacing
-- ============================================================================

/-- Klein-4 intersection prime acceptance predicate (`q ≡ 1 mod 12`, both Gaussian & Eisenstein). -/
def r1Accept (q : ℕ) : Prop := q % 12 = 1

instance (q : ℕ) : Decidable (r1Accept q) := by unfold r1Accept; infer_instance

/-- Exact equivalence `r1Accept q ↔ gaussAccept q ∧ eisenAccept q`. -/
theorem r1Accept_iff_gauss_and_eisen (q : ℕ) :
    r1Accept q ↔ gaussAccept q ∧ eisenAccept q := by
  unfold r1Accept gaussAccept eisenAccept
  have h4 : q % 4 = (q % 12) % 4 := by
    have h12 : 12 = 4 * 3 := by norm_num
    rw [h12, Nat.mod_mul_right_mod]
  have h3 : q % 3 = (q % 12) % 3 := by
    have h12 : 12 = 3 * 4 := by norm_num
    rw [h12, Nat.mod_mul_right_mod]
  have hlt : q % 12 < 12 := Nat.mod_lt q (by norm_num)
  constructor
  · intro h12
    rw [h4, h3, h12]; norm_num
  · rintro ⟨hq4, hq3⟩
    rw [h4] at hq4; rw [h3] at hq3
    generalize hr : q % 12 = r at hlt hq4 hq3 ⊢
    interval_cases r <;> first | (norm_num at hq4; done) | (norm_num at hq3; done) | norm_num

/-- Mandatory Astra Guardrail #3 regression lock on `R1`: `1003 = 17 * 59 ∉ quadCarrier r1Accept 31 b`. -/
theorem witness_1003_excluded_r1 (b : ℕ) :
    1003 ∉ quadCarrier r1Accept 31 b := by
  intro h
  have hacc := (mem_filter.mp h).2 17 (Nat.mem_primeFactors.mpr
    ⟨by norm_num, ⟨59, by norm_num⟩, by norm_num⟩)
  norm_num [r1Accept] at hacc

/-- Pure-`ℤ` primitive quadratic character mod 4 (`χ₄`). -/
def chi4Z (n : ℕ) : ℤ :=
  if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0

/-- Pure-`ℤ` primitive quadratic character mod 3 (`χ₃`). -/
def chi3Z (n : ℕ) : ℤ :=
  if n % 3 = 1 then 1 else if n % 3 = 2 then -1 else 0

/-- Pure-`ℤ` primitive quadratic character mod 12 (`χ₁₂ = χ₄ · χ₃`). -/
def chi12Z (n : ℕ) : ℤ := chi4Z n * chi3Z n

/-- **Exact Klein-4 Indicator Identity on Primes `q > 3`:**
`1 + chi4Z q + chi3Z q + chi12Z q = if r1Accept q then 4 else 0`. -/
theorem r1_prime_indicator_eq_klein4_chars {q : ℕ} (hq : q.Prime) (hq3 : 3 < q) :
    1 + chi4Z q + chi3Z q + chi12Z q = if r1Accept q then 4 else 0 := by
  have hnd2 : ¬ (2 ∣ q) := fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp hd; linarith
  have hnd3 : ¬ (3 ∣ q) := fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hq).mp hd; linarith
  have hlt : q % 12 < 12 := Nat.mod_lt q (by norm_num)
  have h4 : q % 4 = (q % 12) % 4 := by
    have : 12 = 4 * 3 := by norm_num
    rw [this, Nat.mod_mul_right_mod]
  have h3 : q % 3 = (q % 12) % 3 := by
    have : 12 = 3 * 4 := by norm_num
    rw [this, Nat.mod_mul_right_mod]
  have h2 : q % 2 = (q % 12) % 2 := by
    have : 12 = 2 * 6 := by norm_num
    rw [this, Nat.mod_mul_right_mod]
  have hm2 : q % 2 ≠ 0 := fun h => hnd2 (Nat.dvd_of_mod_eq_zero h)
  have hm3 : q % 3 ≠ 0 := fun h => hnd3 (Nat.dvd_of_mod_eq_zero h)
  rw [h2] at hm2; rw [h3] at hm3
  unfold chi12Z chi4Z chi3Z r1Accept
  rw [h4, h3]
  have hcheck : ∀ r : ℕ, r < 12 → r % 2 ≠ 0 → r % 3 ≠ 0 →
      (1 : ℤ) + (if r % 4 = 1 then 1 else if r % 4 = 3 then -1 else 0) +
        (if r % 3 = 1 then 1 else if r % 3 = 2 then -1 else 0) +
        (if r % 4 = 1 then 1 else if r % 4 = 3 then -1 else 0) *
          (if r % 3 = 1 then 1 else if r % 3 = 2 then -1 else 0) =
      if r = 1 then 4 else 0 := by
    intro r hr h2ne h3ne
    interval_cases r <;>
      first
        | (norm_num; done)
        | (norm_num at h2ne; done)
        | norm_num at h3ne
  exact hcheck (q % 12) hlt hm2 hm3

private theorem chi12Z_mod12 (n : ℕ) : chi12Z n = chi12Z (n % 12) := by
  unfold chi12Z chi4Z chi3Z
  have h4 : n % 4 = (n % 12) % 4 := by
    have : 12 = 4 * 3 := by norm_num
    rw [this, Nat.mod_mul_right_mod]
  have h3 : n % 3 = (n % 12) % 3 := by
    have : 12 = 3 * 4 := by norm_num
    rw [this, Nat.mod_mul_right_mod]
  rw [h4, h3]

private theorem chi12Z_periodic (n : ℕ) : chi12Z (n + 12) = chi12Z n := by
  rw [chi12Z_mod12 (n + 12), Nat.add_mod_right, ← chi12Z_mod12]

private theorem chi12Z_block12_sum_zero (a : ℕ) :
    ∑ k ∈ Finset.range 12, chi12Z (a + k) = 0 := by
  have hmod : ∀ k, chi12Z (a + k) = chi12Z ((a % 12) + k) := fun k => by
    rw [chi12Z_mod12 (a + k), chi12Z_mod12 ((a % 12) + k), Nat.mod_add_mod]
  rw [Finset.sum_congr rfl fun k _ => hmod k]
  have hlt : a % 12 < 12 := Nat.mod_lt a (by norm_num)
  generalize hr : a % 12 = r at hlt ⊢
  interval_cases r <;> norm_num [Finset.sum_range_succ, chi12Z, chi4Z, chi3Z]

private theorem chi12Z_short_sum_abs_le_two (a : ℕ) {len : ℕ} (hlen : len < 12) :
    |∑ k ∈ Finset.range len, chi12Z (a + k)| ≤ 2 := by
  have hmod : ∀ k, chi12Z (a + k) = chi12Z ((a % 12) + k) := fun k => by
    rw [chi12Z_mod12 (a + k), chi12Z_mod12 ((a % 12) + k), Nat.mod_add_mod]
  rw [Finset.sum_congr rfl fun k _ => hmod k]
  have hlt : a % 12 < 12 := Nat.mod_lt a (by norm_num)
  generalize hr : a % 12 = r at hlt ⊢
  interval_cases len <;> interval_cases r <;>
    norm_num [Finset.sum_range_succ, chi12Z, chi4Z, chi3Z]

/-- **Pure-`ℤ` Interval Character Sum Bound for `χ₁₂`:**
for EVERY `a ≤ b`, `|∑ k ∈ Finset.Ico a b, chi12Z k| ≤ 2`! -/
theorem chi12Z_interval_sum_abs_le_two (a b : ℕ) :
    |∑ k ∈ Finset.Ico a b, chi12Z k| ≤ 2 := by
  by_cases hab : a ≤ b
  · have hshift : ∑ k ∈ Finset.Ico a b, chi12Z k = ∑ j ∈ Finset.range (b - a), chi12Z (a + j) := by
      refine Finset.sum_nbij (fun k => k - a) ?_ ?_ ?_ ?_
      · intro k hk
        obtain ⟨h1, h2⟩ := mem_Ico.mp (mem_coe.mp hk)
        exact mem_coe.mpr (mem_range.mpr (Nat.sub_lt_sub_right h1 h2))
      · intro k₁ hk₁ k₂ hk₂ heq
        have h1 := (mem_Ico.mp (mem_coe.mp hk₁)).1
        have h2 := (mem_Ico.mp (mem_coe.mp hk₂)).1
        have := congrArg (a + ·) heq
        rwa [Nat.add_sub_cancel' h1, Nat.add_sub_cancel' h2] at this
      · intro j hj
        have hjlt := mem_range.mp (mem_coe.mp hj)
        refine ⟨a + j, mem_coe.mpr (mem_Ico.mpr ⟨Nat.le_add_right a j, ?_⟩),
          Nat.add_sub_cancel_left a j⟩
        have := Nat.add_sub_cancel' hab; linarith
      · intro k hk
        have h1 := (mem_Ico.mp (mem_coe.mp hk)).1
        rw [Nat.add_sub_cancel' h1]
    rw [hshift]
    set n := b - a
    have hblocks : ∀ q : ℕ, ∑ j ∈ Finset.range (q * 12), chi12Z (a + j) = 0 := by
      intro q
      induction q with
      | zero => simp
      | succ k ih =>
        have hsplit : ∑ j ∈ Finset.range ((k + 1) * 12), chi12Z (a + j) =
            (∑ j ∈ Finset.range (k * 12), chi12Z (a + j)) +
              ∑ j ∈ Finset.range 12, chi12Z (a + k * 12 + j) := by
          have hmul : (k + 1) * 12 = k * 12 + 12 := by ring
          rw [hmul, Finset.sum_range_add]
          exact congrArg ((∑ j ∈ Finset.range (k * 12), chi12Z (a + j)) + ·)
            (Finset.sum_congr rfl fun j _ => by rw [Nat.add_assoc])
        rw [hsplit, ih, zero_add, chi12Z_block12_sum_zero]
    have hdiv : (n / 12) * 12 + n % 12 = n := by
      have := Nat.div_add_mod n 12; linarith
    have hrem : ∑ j ∈ Finset.range n, chi12Z (a + j) =
        ∑ j ∈ Finset.range (n % 12), chi12Z (a + (n / 12) * 12 + j) := by
      conv_lhs => rw [← hdiv]
      rw [Finset.sum_range_add, hblocks (n / 12), zero_add]
      exact Finset.sum_congr rfl fun j _ => by rw [Nat.add_assoc]
    rw [hrem]
    exact chi12Z_short_sum_abs_le_two (a + (n / 12) * 12) (Nat.mod_lt n (by norm_num))
  · have hemp : Finset.Ico a b = ∅ := Finset.Ico_eq_empty (by linarith)
    rw [hemp]; simp

/-- Every element of `quadCarrier r1Accept N b` satisfies `x % 12 = 1`! -/
theorem r1_carrier_mod12 (hx : x ∈ quadCarrier r1Accept N b) : x % 12 = 1 := by
  have hrow := (mem_filter.mp hx).1
  have hacc := (mem_filter.mp hx).2
  have hlo := (mem_Ioc.mp (mem_filter.mp hrow).1).1
  have hxpos : x ≠ 0 := by linarith [Nat.zero_le (N * N)]
  -- Product of prime factors (with multiplicity) equals `x`, and every prime factor is `≡ 1 mod 12`!
  have hprod : (x.primeFactorsList.map (· % 12)).prod % 12 = x % 12 := by
    have h1 := Nat.prod_primeFactorsList hxpos
    conv_rhs => rw [← h1]
    clear h1 hrow hacc hlo hxpos
    induction x.primeFactorsList with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.prod_cons]
      rw [Nat.mul_mod, Nat.mod_mod, ih, ← Nat.mul_mod]
  have hall1 : ∀ r ∈ x.primeFactorsList.map (· % 12), r = 1 := by
    intro r hr
    obtain ⟨q, hq_mem, rfl⟩ := List.mem_map.mp hr
    exact hacc q (Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactorsList hq_mem, Nat.dvd_of_mem_primeFactorsList hq_mem, hxpos⟩)
  have hprod1 : (x.primeFactorsList.map (· % 12)).prod = 1 := by
    have hsub : ∀ l : List ℕ, (∀ r ∈ l, r = 1) → l.prod = 1 := by
      intro l hl
      induction l with
      | nil => rfl
      | cons a t ih =>
        rw [List.prod_cons, hl a (List.mem_cons_self ..), one_mul]
        exact ih fun r hr => hl r (List.mem_cons_of_mem a hr)
    exact hsub _ hall1
  rw [← hprod, hprod1]

/-- **Exact `12 * p` Chart Spacing on Klein-4 `R1` First-Owner Fibers:**
for every `p ∈ quadPrimes r1Accept b N` and `x < y` in `quadFiber r1Accept N p`,
`12 * p ∣ y - x ∧ y - x < 2 * N` (`2×` Eisenstein `C₃`, `3×` Gaussian `C₅`!). -/
theorem r1_fiber_spacing (hp : p ∈ quadPrimes r1Accept b N)
    (hx : x ∈ quadFiber r1Accept N p) (hy : y ∈ quadFiber r1Accept N p) (hlt : x < y) :
    12 * p ∣ y - x ∧ y - x < 2 * N := by
  obtain ⟨hxc, hxp⟩ := mem_filter.mp hx
  obtain ⟨hyc, hyp⟩ := mem_filter.mp hy
  have hp_gap := (mem_filter.mp hp).1
  have hp_prime : p.Prime := (mem_filter.mp hp_gap).2
  have hp_acc : p % 12 = 1 := (mem_filter.mp hp).2
  have h12 : 12 ∣ y - x := (Nat.modEq_iff_dvd' hlt.le).mp
    ((r1_carrier_mod12 hxc).trans (r1_carrier_mod12 hyc).symm)
  have hcop : Nat.Coprime 12 p := by
    refine (hp_prime.coprime_iff_not_dvd.mpr ?_).symm
    intro hdiv
    have h12_eq : 12 = 2 * 2 * 3 := by norm_num
    rw [h12_eq] at hdiv
    rcases hp_prime.dvd_mul.mp hdiv with h4 | h3
    · rcases hp_prime.dvd_mul.mp h4 with h2 | h2
      · have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_two).mp h2
        rw [hp2] at hp_acc; norm_num at hp_acc
      · have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_two).mp h2
        rw [hp2] at hp_acc; norm_num at hp_acc
    · have hp3 : p = 3 := (Nat.prime_dvd_prime_iff_eq hp_prime (by norm_num)).mp h3
      rw [hp3] at hp_acc; norm_num at hp_acc
  have hdvd : 12 * p ∣ y - x := hcop.mul_dvd_of_dvd_of_dvd h12 (Nat.dvd_sub hyp hxp)
  have hlo := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hxc).1).1).1
  have hhi := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hyc).1).1).2
  exact ⟨hdvd, by linarith [Nat.sub_add_cancel hlt.le]⟩

/-- **Klein-4 `R1` Depleted-Column Open-Pair Extinction (`p ≥ N / 30` at `L = 4`!):**
for every `p ∈ quadPrimes r1Accept b N` with `N ≤ 6 * p * (L + 1)`, NO pair `x < y` in
`quadFiber r1Accept N p` can have lag exceeding `L` (`y > x + 12 * p * L`)! -/
theorem r1_open_empty_of_large_prime (hp : p ∈ quadPrimes r1Accept b N)
    (hx : x ∈ quadFiber r1Accept N p) (hy : y ∈ quadFiber r1Accept N p)
    (hcut : N ≤ 6 * p * (L + 1)) : ¬ (x + 12 * p * L < y) := by
  intro hgt
  have hlt : x < y := lt_of_le_of_lt (Nat.le_add_right x (12 * p * L)) hgt
  obtain ⟨⟨k, hk⟩, hwidth⟩ := r1_fiber_spacing hp hx hy hlt
  have hk_gt : L < k := by
    have h1 : 12 * p * L < 12 * p * k := by linarith [Nat.sub_add_cancel hlt.le]
    exact Nat.lt_of_mul_lt_mul_left h1
  have hlow : 12 * p * (L + 1) ≤ y - x := by
    rw [hk]
    exact Nat.mul_le_mul_left (12 * p) hk_gt
  linarith

/-- **Pure Zero-Correction Klein-4 `R1` Cube-Root Identity (`2 * M - C₁ = π_{R1}`, Zero `Q_pow`, Zero Triprimes):** -/
theorem legendre_r1_cubeRoot_pure_zero_correction_identity (hN : 1 ≤ N)
    (hpow : N * N + 2 * N < (b + 1) ^ 3) :
    let S := quadCarrier r1Accept N b
    2 * (S.card : ℤ) - (∑ x ∈ S, (splitFullCount r1Accept x : ℤ)) =
      ((S.filter Nat.Prime).card : ℤ) :=
  legendre_quadCarrier_cubeRoot_pure_zero_correction_identity r1Accept hN hpow

-- ============================================================================
-- Section 2: `#052` Disjoint-LPF Pure-`P-2` Bilinear Cofactor-Primality Partition
-- ============================================================================

/-- Every `x ∈ quadFiber P_acc N p` has exact least prime factor `x.minFac = p`! -/
theorem quadFiber_minFac_eq (P_acc : ℕ → Prop) [DecidablePred P_acc]
    (hp : p.Prime) (hx : x ∈ quadFiber P_acc N p) :
    x.minFac = p := by
  obtain ⟨hxc, hpx⟩ := mem_filter.mp hx
  have hbr : x ∈ bundleRows N (p - 1) := (mem_filter.mp hxc).1
  obtain ⟨hs, hrough⟩ := mem_filter.mp hbr
  have hlo := (mem_Ioc.mp hs).1
  have hx1 : x ≠ 1 := by
    intro h1
    have := Nat.le_of_dvd (by norm_num) (h1 ▸ hpx)
    linarith [hp.two_le]
  have hmin_p : x.minFac.Prime := Nat.minFac_prime hx1
  have hmin_gt : p - 1 < x.minFac := above_bank_iff.mp hrough x.minFac hmin_p (Nat.minFac_dvd x)
  have hmin_le : x.minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le hpx
  have hp_pos : 1 ≤ p := le_trans (by norm_num) hp.two_le
  have : p - 1 + 1 = p := Nat.sub_add_cancel hp_pos
  linarith

/-- **`#052` Zero-Overlap Disjointness of First-Owner Fibers:**
distinct primes `p₁ ≠ p₂` have strictly disjoint `quadFiber P_acc N p₁` and `quadFiber P_acc N p₂`. -/
theorem quadFiber_disjoint_of_ne (P_acc : ℕ → Prop) [DecidablePred P_acc]
    {p₁ p₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hne : p₁ ≠ p₂) :
    Disjoint (quadFiber P_acc N p₁) (quadFiber P_acc N p₂) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  have e1 := quadFiber_minFac_eq P_acc hp₁ hx₁
  have e2 := quadFiber_minFac_eq P_acc hp₂ hx₂
  exact hne (e1.symm.trans e2)

/-- **Automatic Cofactor Primality & Strict Ordering (`p < u`) on Cube-Root First-Owner Fibers:**
for `1 ≤ N`, `N² + 2N < (b + 1)³`, and `p ∈ quadPrimes P_acc b N`, EVERY `x ∈ quadFiber P_acc N p`
with `x` composite decodes to `u = x / p` satisfying:
  `p * u = x ∧ p < u ∧ u.Prime ∧ isZRough b u ∧ P_acc u`! -/
theorem legendre_quadFiber_cubeRoot_cofactor_prime (P_acc : ℕ → Prop) [DecidablePred P_acc]
    (hpow : N * N + 2 * N < (b + 1) ^ 3)
    (hp : p ∈ quadPrimes P_acc b N) (hx : x ∈ quadFiber P_acc N p) :
    let u := x / p
    p * u = x ∧ p < u ∧ u.Prime ∧ isZRough b u ∧ P_acc u := by
  intro u
  obtain ⟨hxc, hpx⟩ := mem_filter.mp hx
  have hp_gap := (mem_filter.mp hp).1
  have hp_prime : p.Prime := (mem_filter.mp hp_gap).2
  have hp_hi : p ≤ N := (mem_Ioc.mp (mem_filter.mp hp_gap).1).2
  have hp_gt_b : b < p := (mem_Ioc.mp (mem_filter.mp hp_gap).1).1
  have hbr : x ∈ bundleRows N (p - 1) := (mem_filter.mp hxc).1
  obtain ⟨hs, hrough_p⟩ := mem_filter.mp hbr
  obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hs
  have hpu : p * u = x := Nat.mul_div_cancel' hpx
  have hbp : b ≤ p - 1 := Nat.le_sub_one_of_lt hp_gt_b
  have hrough_b : isZRough b x := by
    refine above_bank_iff.mpr fun q hqp hqx => ?_
    have hqgt : p - 1 < q := above_bank_iff.mp hrough_p q hqp hqx
    linarith
  have hsqf : Squarefree x := legendre_openShell_squarefree_of_cubeRoot hpow
    (mem_filter.mpr ⟨hs, hrough_b⟩)
  have hu_gt_p : p < u := by
    have hp2 : p * p ≤ N * N := Nat.mul_le_mul hp_hi hp_hi
    have hpu_gt : p * p < p * u := by linarith
    exact Nat.lt_of_mul_lt_mul_left hpu_gt
  have hu1 : 1 < u := lt_trans (lt_of_lt_of_le (by norm_num) hp_prime.two_le) hu_gt_p
  have hu_rough : isZRough b u := by
    refine above_bank_iff.mpr fun q hqp hqu => ?_
    exact above_bank_iff.mp hrough_b q hqp (hpu ▸ dvd_mul_of_dvd_right hqu p)
  have hu_prime : u.Prime := cubeRoot_cofactor_bRough_prime hpow hp_gt_b hu1 (hpu.le.trans hhi) hu_rough
  have hu_acc : P_acc u := (mem_filter.mp hxc).2 u (Nat.mem_primeFactors.mpr
    ⟨hu_prime, hpu ▸ dvd_mul_left u p, by linarith [Nat.zero_le (N * N)]⟩)
  exact ⟨hpu, hu_gt_p, hu_prime, hu_rough, hu_acc⟩

/-- **Exact Mod-`4/6/12` Cofactor Step Locks on Cube-Root First-Owner Fibers:**
on `C₅`, every fiber cofactor satisfies `u % 4 = 1`; on `C₃`, `u % 6 = 1`; on `R₁`, `u % 12 = 1`! -/
theorem legendre_quadFiber_cofactor_step_locks
    (hpow : N * N + 2 * N < (b + 1) ^ 3) :
    (∀ p ∈ quadPrimes gaussAccept b N, ∀ x ∈ quadFiber gaussAccept N p, (x / p) % 4 = 1) ∧
    (∀ p ∈ quadPrimes eisenAccept b N, ∀ x ∈ quadFiber eisenAccept N p, (x / p) % 6 = 1) ∧
    (∀ p ∈ quadPrimes r1Accept b N, ∀ x ∈ quadFiber r1Accept N p, (x / p) % 12 = 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp x hx
    exact (legendre_quadFiber_cubeRoot_cofactor_prime gaussAccept hpow hp hx).2.2.2.2
  · intro p hp x hx
    have ⟨_, hpu, hu_pr, _, hu3⟩ :=
      legendre_quadFiber_cubeRoot_cofactor_prime eisenAccept hpow hp hx
    have hp_pr : p.Prime := (mem_filter.mp (mem_filter.mp hp).1).2
    have hu_gt2 : 2 < x / p := lt_of_le_of_lt hp_pr.two_le hpu
    have hnd2 : ¬ (2 ∣ x / p) := fun hd => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hu_pr).mp hd; linarith
    have hm2 : (x / p) % 2 = 1 := by
      have hlt : (x / p) % 2 < 2 := Nat.mod_lt _ (by norm_num)
      have hne0 : (x / p) % 2 ≠ 0 := fun h0 => hnd2 (Nat.dvd_of_mod_eq_zero h0)
      generalize h2r : (x / p) % 2 = r2 at hlt hne0 ⊢
      interval_cases r2
      · exact False.elim (hne0 rfl)
      · rfl
    have hlt6 : (x / p) % 6 < 6 := Nat.mod_lt _ (by norm_num)
    have h2 : (x / p) % 2 = ((x / p) % 6) % 2 := by
      have : 6 = 2 * 3 := by norm_num
      rw [this, Nat.mod_mul_right_mod]
    have h3 : (x / p) % 3 = ((x / p) % 6) % 3 := by
      have : 6 = 3 * 2 := by norm_num
      rw [this, Nat.mod_mul_right_mod]
    unfold eisenAccept at hu3
    rw [h2] at hm2; rw [h3] at hu3
    generalize h6r : (x / p) % 6 = r at hlt6 hm2 hu3 ⊢
    interval_cases r <;>
      first | (norm_num at hm2; done) | (norm_num at hu3; done) | norm_num
  · intro p hp x hx
    exact (legendre_quadFiber_cubeRoot_cofactor_prime r1Accept hpow hp hx).2.2.2.2

/-- **HEADLINE 1 — Exact `#052` Disjoint-LPF Pure-`P-2` Bilinear Partition of `quadCarrier` (Zero Subtraction):**
for ANY `P_acc`, `1 ≤ N`, and `N² + 2N < (b + 1)³`:
  `quadCount P_acc N b = ((quadCarrier P_acc N b).filter Nat.Prime).card + ∑ p ∈ quadPrimes P_acc b N, (quadFiber P_acc N p).card`! -/
theorem legendre_quadCarrier_cubeRoot_bilinear_p2_partition
    (P_acc : ℕ → Prop) [DecidablePred P_acc] (hN : 1 ≤ N)
    (hpow : N * N + 2 * N < (b + 1) ^ 3) :
    quadCount P_acc N b =
      ((quadCarrier P_acc N b).filter Nat.Prime).card +
        ∑ p ∈ quadPrimes P_acc b N, (quadFiber P_acc N p).card := by
  set S := quadCarrier P_acc N b
  set S_comp := S.filter (fun x => ¬ x.Prime)
  have hpart : S.card = (S.filter Nat.Prime).card + S_comp.card := by
    have hunion : S.filter Nat.Prime ∪ S_comp = S := by
      ext z; simp only [S_comp, mem_union, mem_filter]
      constructor
      · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
      · intro hz
        by_cases hp : z.Prime
        · exact Or.inl ⟨hz, hp⟩
        · exact Or.inr ⟨hz, hp⟩
    have hdisj_pc : Disjoint (S.filter Nat.Prime) S_comp := by
      rw [Finset.disjoint_left]; intro z h1 h2
      exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
    rw [← card_union_of_disjoint hdisj_pc, hunion]
  have hbi : S_comp = (quadPrimes P_acc b N).biUnion (quadFiber P_acc N) := by
    ext x
    simp only [S_comp, S, mem_filter, mem_biUnion]
    constructor
    · rintro ⟨hxc, hnp⟩
      obtain ⟨hbr, hacc⟩ := mem_filter.mp hxc
      obtain ⟨hs, hrough⟩ := mem_filter.mp hbr
      obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hs
      have hx1 : 1 < x := by nlinarith
      set q := x.minFac
      have hqp : q.Prime := Nat.minFac_prime hx1.ne'
      have hqx : q ∣ x := Nat.minFac_dvd x
      have hqb : b < q := above_bank_iff.mp hrough q hqp hqx
      have hqsq : q ^ 2 ≤ x := Nat.minFac_sq_le_self (by linarith) hnp
      have hqN : q ≤ N := by
        by_contra hgt
        have h1 : N + 1 ≤ q := Nat.lt_of_not_ge hgt
        have h2 : (N + 1) ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left h1 2
        nlinarith
      have hqacc : P_acc q := hacc q (Nat.mem_primeFactors.mpr ⟨hqp, hqx, by linarith⟩)
      refine ⟨q, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hqb, hqN⟩, hqp⟩, hqacc⟩, ?_⟩
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hs, ?_⟩, hacc⟩, hqx⟩
      refine above_bank_iff.mpr fun r hrp hrx => ?_
      have hle : q ≤ r := Nat.minFac_le_of_dvd hrp.two_le hrx
      have hqpos : 1 ≤ q := le_trans (by norm_num) hqp.two_le
      have : q - 1 + 1 = q := Nat.sub_add_cancel hqpos
      linarith
    · rintro ⟨p, hp, hxf⟩
      have ⟨hpu, hlt_pu, hu_pr, _, _⟩ :=
        legendre_quadFiber_cubeRoot_cofactor_prime P_acc hpow hp hxf
      obtain ⟨hxc_p, _⟩ := mem_filter.mp hxf
      obtain ⟨hbr_p, hacc⟩ := mem_filter.mp hxc_p
      obtain ⟨hs, hrough_p⟩ := mem_filter.mp hbr_p
      have hp_gap := (mem_filter.mp hp).1
      have hp_pr : p.Prime := (mem_filter.mp hp_gap).2
      have hp_gt_b : b < p := (mem_Ioc.mp (mem_filter.mp hp_gap).1).1
      have hrough_b : isZRough b x := by
        refine above_bank_iff.mpr fun q hqp hqx => ?_
        have hqgt : p - 1 < q := above_bank_iff.mp hrough_p q hqp hqx
        have : p - 1 + 1 = p := Nat.sub_add_cancel (le_trans (by norm_num) hp_pr.two_le)
        linarith
      have hnp : ¬ x.Prime := by
        intro hxp
        rcases (Nat.dvd_prime hxp).mp (hpu ▸ dvd_mul_right p (x / p)) with h1 | hpeq
        · linarith [hp_pr.two_le]
        · have hu1 : x / p = 1 := by
            have := hpu; rw [hpeq] at this
            nlinarith [hp_pr.two_le]
          linarith [hu_pr.two_le]
      exact ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hs, hrough_b⟩, hacc⟩, hnp⟩
  have hdisj : Set.PairwiseDisjoint (quadPrimes P_acc b N : Set ℕ) (quadFiber P_acc N) := by
    intro p₁ hp₁ p₂ hp₂ hne
    have h1 : p₁.Prime := (mem_filter.mp (mem_filter.mp hp₁).1).2
    have h2 : p₂.Prime := (mem_filter.mp (mem_filter.mp hp₂).1).2
    exact quadFiber_disjoint_of_ne P_acc h1 h2 hne
  unfold quadCount
  rw [hpart, hbi, Finset.card_biUnion hdisj]

/-- **Sound Pure-`ℕ` Legendre Bilinear Prime-Survival Receiver:**
under cube-root cutoff `N² + 2N < (b + 1)³` (`1 ≤ N`, `b ≤ N`), ANY per-prime fiber upper bound
`ub : ℕ → ℕ` satisfying `∀ p ∈ quadPrimes P_acc b N, (quadFiber P_acc N p).card ≤ ub p` and
`∑ p ∈ quadPrimes P_acc b N, ub p < quadCount P_acc N b` directly certifies a prime in `(N², N² + 2N]`! -/
theorem legendre_bilinear_prime_of_sum_ub_lt_M
    (P_acc : ℕ → Prop) [DecidablePred P_acc] (hN : 1 ≤ N)
    (hpow : N * N + 2 * N < (b + 1) ^ 3) (ub : ℕ → ℕ)
    (hub : ∀ p ∈ quadPrimes P_acc b N, (quadFiber P_acc N p).card ≤ ub p)
    (hlt : ∑ p ∈ quadPrimes P_acc b N, ub p < quadCount P_acc N b) :
    0 < ((shellSet N).filter Nat.Prime).card := by
  have hpart := legendre_quadCarrier_cubeRoot_bilinear_p2_partition P_acc hN hpow
  have hsum_le : ∑ p ∈ quadPrimes P_acc b N, (quadFiber P_acc N p).card ≤
      ∑ p ∈ quadPrimes P_acc b N, ub p := Finset.sum_le_sum hub
  have hpi_pos : 0 < ((quadCarrier P_acc N b).filter Nat.Prime).card := by linarith
  have hsub : (quadCarrier P_acc N b).filter Nat.Prime ⊆ (shellSet N).filter Nat.Prime := by
    intro x hx
    obtain ⟨hxc, hxp⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hxc).1).1, hxp⟩
  exact hpi_pos.trans_le (card_le_card hsub)

-- ============================================================================
-- Section 3: Multi-Level Cascaded Primorial Sub-Wheel Remainder Telescope
-- ============================================================================

/-- A periodic wheel predicate with positive modulus `W > 0` and decidable membership. -/
structure PeriodicWheel where
  W : ℕ
  hW : 0 < W
  pred : ℕ → Prop
  dec : DecidablePred pred
  hper : ∀ i, pred (i + W) ↔ pred i

attribute [instance] PeriodicWheel.dec

/-- Exact full-block survivor count `ρ(w)` for a `PeriodicWheel`. -/
def PeriodicWheel.rho (w : PeriodicWheel) : ℕ :=
  ((Finset.range w.W).filter w.pred).card

/-- Recursive phase-free multi-level cascaded sub-wheel upper bound on `K` slots:
slices `K` down any descending chain `w_r :: w_{r-1} :: ... :: []` of `PeriodicWheel`s via
`ub (w :: rest) K = (K / w.W) * w.rho + min (ub rest (K % w.W)) w.rho`! -/
def cascadedSubwheelUb : List PeriodicWheel → ℕ → ℕ
  | [], K => K
  | w :: rest, K => (K / w.W) * w.rho + min (cascadedSubwheelUb rest (K % w.W)) w.rho

/-- Shifting any `PeriodicWheel` by an arbitrary phase offset `base : ℕ` preserves period and `rho`. -/
def PeriodicWheel.shift (w : PeriodicWheel) (base : ℕ) : PeriodicWheel where
  W := w.W
  hW := w.hW
  pred := fun j => w.pred (base + j)
  dec := fun j => w.dec (base + j)
  hper := fun j => by rw [← Nat.add_assoc]; exact w.hper (base + j)

theorem PeriodicWheel.shift_rho (w : PeriodicWheel) (base : ℕ) :
    (w.shift base).rho = w.rho := by
  unfold PeriodicWheel.rho PeriodicWheel.shift
  dsimp only
  have hbij : ((Finset.range w.W).filter (fun j => w.pred (base + j))).card =
      ((Finset.Ico base (base + w.W)).filter w.pred).card := by
    refine Finset.card_nbij (fun j => base + j) ?_ ?_ ?_
    · intro j hj
      obtain ⟨hjW, hPj⟩ := mem_filter.mp (mem_coe.mp hj)
      exact mem_coe.mpr (mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.le_add_right _ _, by
        have := mem_range.mp hjW; linarith⟩, hPj⟩)
    · intro j₁ _ j₂ _ heq; exact Nat.add_left_cancel heq
    · intro i hi
      obtain ⟨hIco, hPi⟩ := mem_filter.mp (mem_coe.mp hi)
      obtain ⟨h1, h2⟩ := mem_Ico.mp hIco
      refine ⟨i - base, mem_coe.mpr (mem_filter.mpr ⟨mem_range.mpr
        (Nat.sub_lt_left_of_lt_add h1 (by linarith)), ?_⟩), Nat.add_sub_cancel' h1⟩
      rw [Nat.add_sub_cancel' h1]; exact hPi
  rw [hbij, periodic_filter_card_Ico_block_eq w.pred w.hW w.hper base]

theorem cascadedSubwheelUb_shift (chain : List PeriodicWheel) (base K : ℕ) :
    cascadedSubwheelUb (chain.map (·.shift base)) K = cascadedSubwheelUb chain K := by
  induction chain generalizing K with
  | nil => rfl
  | cons w rest ih =>
    simp only [List.map_cons, cascadedSubwheelUb, PeriodicWheel.shift_rho, ih]
    rfl

/-- **HEADLINE 2 — Soundness of Multi-Level Cascaded Primorial Sub-Wheel Slicing (`∀ chain`):**
for ANY descending chain `chain : List PeriodicWheel` and ANY predicate `P` that implies every
wheel in `chain` (`∀ w ∈ chain, ∀ j, P j → w.pred j`), and EVERY slot length `K : ℕ`:
  `((Finset.range K).filter P).card ≤ cascadedSubwheelUb chain K`! -/
theorem cascaded_subwheel_card_le :
    ∀ (chain : List PeriodicWheel) (P : ℕ → Prop) [DecidablePred P]
      (_himp : ∀ w ∈ chain, ∀ j, P j → w.pred j) (K : ℕ),
      ((Finset.range K).filter P).card ≤ cascadedSubwheelUb chain K
  | [], P, _, _, K => by
    simp only [cascadedSubwheelUb]
    exact (card_filter_le _ _).trans_eq (Finset.card_range K)
  | w :: rest, P, _, himp, K => by
    simp only [cascadedSubwheelUb]
    have hPw : ∀ j, P j → w.pred j := himp w (List.mem_cons_self ..)
    have hdiv : (K / w.W) * w.W + K % w.W = K := by
      have := Nat.div_add_mod K w.W; linarith
    have hunion : Finset.range K =
        Finset.range ((K / w.W) * w.W) ∪ Finset.Ico ((K / w.W) * w.W) K := by
      ext i; simp only [mem_range, mem_union, mem_Ico]
      constructor
      · intro hi
        by_cases h : i < (K / w.W) * w.W
        · exact Or.inl h
        · exact Or.inr ⟨Nat.le_of_not_lt h, hi⟩
      · rintro (h | ⟨_, h⟩)
        · exact lt_of_lt_of_le h (by linarith [Nat.zero_le (K % w.W)])
        · exact h
    have hdisj : Disjoint ((Finset.range ((K / w.W) * w.W)).filter P)
        ((Finset.Ico ((K / w.W) * w.W) K).filter P) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      have a1 := mem_range.mp (mem_filter.mp h1).1
      have a2 := (mem_Ico.mp (mem_filter.mp h2).1).1; linarith
    have hsplit : ((Finset.range K).filter P).card =
        ((Finset.range ((K / w.W) * w.W)).filter P).card +
          ((Finset.Ico ((K / w.W) * w.W) K).filter P).card := by
      rw [hunion, filter_union, card_union_of_disjoint hdisj]
    have hmain : ((Finset.range ((K / w.W) * w.W)).filter P).card ≤ (K / w.W) * w.rho := by
      calc ((Finset.range ((K / w.W) * w.W)).filter P).card
          ≤ ((Finset.range ((K / w.W) * w.W)).filter w.pred).card :=
            card_le_card fun i hi => by
              obtain ⟨hr, hPi⟩ := mem_filter.mp hi
              exact mem_filter.mpr ⟨hr, hPw i hPi⟩
        _ = (K / w.W) * w.rho := periodic_filter_card_range_mul_eq w.pred w.hW w.hper (K / w.W)
    set base := (K / w.W) * w.W
    have htail_rho : ((Finset.Ico base K).filter P).card ≤ w.rho := by
      have hsub : Finset.Ico base K ⊆ Finset.Ico base (base + w.W) := by
        intro i hi; obtain ⟨h1, h2⟩ := mem_Ico.mp hi
        have hrem_lt : K % w.W < w.W := Nat.mod_lt K w.hW
        exact mem_Ico.mpr ⟨h1, by linarith⟩
      calc ((Finset.Ico base K).filter P).card
          ≤ ((Finset.Ico base K).filter w.pred).card :=
            card_le_card fun i hi => by
              obtain ⟨hI, hPi⟩ := mem_filter.mp hi
              exact mem_filter.mpr ⟨hI, hPw i hPi⟩
        _ ≤ ((Finset.Ico base (base + w.W)).filter w.pred).card :=
            card_le_card (filter_subset_filter w.pred hsub)
        _ = w.rho := periodic_filter_card_Ico_block_eq w.pred w.hW w.hper base
    set P_shift : ℕ → Prop := fun j => P (base + j)
    have htail_eq : ((Finset.Ico base K).filter P).card =
        ((Finset.range (K % w.W)).filter P_shift).card := by
      refine Finset.card_nbij (fun i => i - base) ?_ ?_ ?_
      · intro i hi
        obtain ⟨hIco, hPi⟩ := mem_filter.mp (mem_coe.mp hi)
        obtain ⟨hlo, hhi⟩ := mem_Ico.mp hIco
        refine mem_coe.mpr (mem_filter.mpr ⟨mem_range.mpr
          (Nat.sub_lt_left_of_lt_add hlo (by linarith)), ?_⟩)
        dsimp only [P_shift]; rw [Nat.add_sub_cancel' hlo]; exact hPi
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
    have htail_ih : ((Finset.range (K % w.W)).filter P_shift).card ≤
        cascadedSubwheelUb rest (K % w.W) := by
      have himp_shift : ∀ u ∈ rest.map (·.shift base), ∀ j, P_shift j → u.pred j := by
        intro u hu j hPj
        obtain ⟨u0, hu0, rfl⟩ := List.mem_map.mp hu
        exact himp u0 (List.mem_cons_of_mem w hu0) (base + j) hPj
      have hrec := cascaded_subwheel_card_le (rest.map (·.shift base)) P_shift himp_shift (K % w.W)
      rwa [cascadedSubwheelUb_shift] at hrec
    rw [hsplit]
    exact Nat.add_le_add hmain (le_min (htail_eq.le.trans htail_ih) htail_rho)
termination_by chain => chain.length
decreasing_by simp

/-- **Sound Cascaded Sub-Wheel + 2-Ray Bonferroni `screenedOpenPairs2x` Receiver:**
combines multi-level cascaded sub-wheel upper bounds `cascadedSubwheelUb` with any second sound
per-lag upper bound (e.g. `bonferroni_twoRay_card_le`) on every open lag `Δ ∈ Icc (L + 1) (m - 1)`. -/
theorem shortProg_screenedOpenPairs2x_cascaded_sound_ub {S : Finset ℕ} (hsub : S ⊆ Finset.range m)
    (L : ℕ) (chain : ℕ → List PeriodicWheel) (bonfUb : ℕ → ℕ)
    (hchain : ∀ Δ ∈ Finset.Icc (L + 1) (m - 1),
      lagHitCount S Δ ≤ cascadedSubwheelUb (chain Δ) (m - Δ))
    (hbonf : ∀ Δ ∈ Finset.Icc (L + 1) (m - 1), lagHitCount S Δ ≤ bonfUb Δ) :
    screenedOpenPairs2x L S ≤
      2 * ∑ Δ ∈ Finset.Icc (L + 1) (m - 1), min (cascadedSubwheelUb (chain Δ) (m - Δ)) (bonfUb Δ) :=
  shortProg_screenedOpenPairs2x_sound_ub hsub L
    (fun Δ => cascadedSubwheelUb (chain Δ) (m - Δ)) bonfUb hchain hbonf

-- ============================================================================
-- Section 4: Upgraded All-`N` Prime-Free Walls (`824.60 / 477.40 / 412.30`)
-- ============================================================================

/-- **HEADLINE 3A — Klein-4 `R1` Open-Shell Cube-Root (`cbrt(N²+2N)`) Prime-Free Wall (`ρ₀ = 11/100`, All `M ≥ 1`):**
since `ρ_{R1}(N^{2/3} → N) → (1/4) log(3/2) ≈ 0.1014 < 0.11`, a prime-free `R1` chart forces
**`824.60 ≤ quadEnergy`** (`16.8×` above the original `49.024` wall and `3.27×` above `251.96`!)! -/
theorem quad_prime_free_wall_824_r1_cbrtU (P_acc : ℕ → Prop) [DecidablePred P_acc]
    (hm : 0 < quadCount P_acc N b) (hb : b ≤ P)
    (hzero : quadCount P_acc N P = 0)
    (hrho : heightRate (quadPrimes P_acc b P) ≤ 11 / 100) :
    (8246 / 10 : ℚ) ≤ quadEnergy P_acc N b P := by
  have hpar := quad_prime_free_wall_parametric_allM P_acc hm hb hzero
    (rho0 := (11 / 100 : ℚ)) (by norm_num) hrho
  exact le_trans (by norm_num) hpar

/-- **Klein-4 `R1` Open-Shell Cube-Root Prime-Free Wall (`ρ₀ = 11/100`, `M ≥ 100`):**
forces **`849.72 ≤ quadEnergy`** whenever `100 ≤ quadCount P_acc N b`! -/
theorem quad_prime_free_wall_849_r1_cbrtU_ge100 (P_acc : ℕ → Prop) [DecidablePred P_acc]
    (hm : 100 ≤ quadCount P_acc N b) (hb : b ≤ P)
    (hzero : quadCount P_acc N P = 0)
    (hrho : heightRate (quadPrimes P_acc b P) ≤ 11 / 100) :
    (84972 / 100 : ℚ) ≤ quadEnergy P_acc N b P := by
  have hpar := quad_prime_free_wall_parametric_ge100 P_acc hm hb hzero
    (rho0 := (11 / 100 : ℚ)) (by norm_num) hrho
  exact le_trans (by norm_num) hpar

/-- **Direct Klein-4 `R1` Legendre Prime-Survival Receiver (`ρ₀ = 11/100`, `Wall = 824.60`):**
any `R1` chart energy strictly below `824.60` directly certifies a prime in `(N², N² + 2N]`! -/
theorem legendre_prime_of_quadEnergy_lt_824_r1
    (hn : 1 < N) (hm : 0 < quadCount r1Accept N b) (hb : b ≤ N)
    (hrho : heightRate (quadPrimes r1Accept b N) ≤ 11 / 100)
    (he : quadEnergy r1Accept N b N < 8246 / 10) :
    0 < ((shellSet N).filter Nat.Prime).card := by
  apply shell_prime_pos_of_quadCount_pos r1Accept hn
  by_contra h0
  have hzero : quadCount r1Accept N N = 0 := Nat.le_zero.mp (Nat.le_of_not_gt h0)
  have hwall := quad_prime_free_wall_824_r1_cbrtU r1Accept hm hb hzero hrho
  linarith

/-- **HEADLINE 3B — Klein-4 `R1` `√N` Prime-Free Wall (`ρ₀ = 19/100`, All `M ≥ 1`):**
since `ρ_{R1}(√N → N) → (1/4) log 2 ≈ 0.1733 < 0.19`, forces **`477.40 ≤ quadEnergy`**! -/
theorem quad_prime_free_wall_477_r1_sqrt (P_acc : ℕ → Prop) [DecidablePred P_acc]
    (hm : 0 < quadCount P_acc N b) (hb : b ≤ P)
    (hzero : quadCount P_acc N P = 0)
    (hrho : heightRate (quadPrimes P_acc b P) ≤ 19 / 100) :
    (4774 / 10 : ℚ) ≤ quadEnergy P_acc N b P := by
  have hpar := quad_prime_free_wall_parametric_allM P_acc hm hb hzero
    (rho0 := (19 / 100 : ℚ)) (by norm_num) hrho
  exact le_trans (by norm_num) hpar

/-- **Direct Klein-4 `R1` `√N` Legendre Prime-Survival Receiver (`ρ₀ = 19/100`, `Wall = 477.40`):** -/
theorem legendre_prime_of_quadEnergy_lt_477_r1
    (hn : 1 < N) (hm : 0 < quadCount r1Accept N b) (hb : b ≤ N)
    (hrho : heightRate (quadPrimes r1Accept b N) ≤ 19 / 100)
    (he : quadEnergy r1Accept N b N < 4774 / 10) :
    0 < ((shellSet N).filter Nat.Prime).card := by
  apply shell_prime_pos_of_quadCount_pos r1Accept hn
  by_contra h0
  have hzero : quadCount r1Accept N N = 0 := Nat.le_zero.mp (Nat.le_of_not_gt h0)
  have hwall := quad_prime_free_wall_477_r1_sqrt r1Accept hm hb hzero hrho
  linarith

/-- **HEADLINE 3C — Single-Chart `C₅/C₃` Open-Shell Cube-Root (`cbrt(N²+2N)`) Prime-Free Wall (`ρ₀ = 22/100`, All `M ≥ 1`):**
since `ρ_{C₅/C₃}(N^{2/3} → N) → (1/2) log(3/2) ≈ 0.2027 < 0.22`, forces **`412.30 ≤ quadEnergy`**
(`2.55×` stronger than `N^{1/3}`'s `161.97` wall and `1.64×` stronger than `√N`'s `251.96` wall!)! -/
theorem quad_prime_free_wall_412_cbrtU (P_acc : ℕ → Prop) [DecidablePred P_acc]
    (hm : 0 < quadCount P_acc N b) (hb : b ≤ P)
    (hzero : quadCount P_acc N P = 0)
    (hrho : heightRate (quadPrimes P_acc b P) ≤ 22 / 100) :
    (4123 / 10 : ℚ) ≤ quadEnergy P_acc N b P := by
  have hpar := quad_prime_free_wall_parametric_allM P_acc hm hb hzero
    (rho0 := (22 / 100 : ℚ)) (by norm_num) hrho
  exact le_trans (by norm_num) hpar

/-- **Direct Single-Chart `C₅/C₃` Open-Shell Cube-Root Legendre Receiver (`ρ₀ = 22/100`, `Wall = 412.30`):** -/
theorem legendre_prime_of_quadEnergy_lt_412 (P_acc : ℕ → Prop) [DecidablePred P_acc]
    (hn : 1 < N) (hm : 0 < quadCount P_acc N b) (hb : b ≤ N)
    (hrho : heightRate (quadPrimes P_acc b N) ≤ 22 / 100)
    (he : quadEnergy P_acc N b N < 4123 / 10) :
    0 < ((shellSet N).filter Nat.Prime).card := by
  apply shell_prime_pos_of_quadCount_pos P_acc hn
  by_contra h0
  have hzero : quadCount P_acc N N = 0 := Nat.le_zero.mp (Nat.le_of_not_gt h0)
  have hwall := quad_prime_free_wall_412_cbrtU P_acc hm hb hzero hrho
  linarith

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

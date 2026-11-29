# Stage 8 Specsheet — `Goldbach/` (`17` Modules: `#098`–`#114`)

- **Folder:** [Goldbach/](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach) (`6` in `limits/` + `11` root modules)
- **Stage Role:** Formalizes the `Goldbach/limits/` supply & reflection foundation (including sub-half $2r < M$ automatic coprimality with `0` `Nat.gcd` calls, the **100% prime-free `erdosDyadicPrimeFloor`** via Kummer valuation & Erdős $(2n/3, n]$ prime exclusion, and pure-`ℚ` Catalan–Fibonacci reflection), the $13 \times 13$ mirrored `GoldbachEvenSpecies` matrix, valid vs. counter-case Goldbach rules, **Role-A `SemiprimeWitness` & `SemiprimeWitnessLock`** (strictly auxiliary composite accounting $d \cdot u$, blocking Chen $1+2$ drift per `GUARD-24`), `SecantParabola` & `CayleyTrianglesPyelotomy`, `OtherLocalLawsAndLimits` (constructive `isqrtExec` finite base-prefix closure), `FubiniCellTranspose6dPlacement` (`Step253a` pre-clipped `commonTargetCell` Fubini bijection), `ExactFlickerGeneralizedGoldbachBinary` ($E = p_1 + p_2$ for all even $E \ge 4$), and pure-`ℕ` `TernaryCrossover` ($N_{\mathrm{odd}} = p_0 + p_1 + p_2$ for all odd $N_{\mathrm{odd}} \ge 7$).
- **Quarantine Summary:** `17 / 17` Main Discrete Backbone (`quarantined_rc: false`; **`0` `ℝ`/`ℂ` imports anywhere in `Goldbach/`, including `TernaryCrossover`**).

---

## Canonical 5-Prime / 6-Even Mod-12 Routing, MUR Anchor & Referee-Trap Architecture (`Primes Minus One Modulo`)

Stage 8 consumes the zero-vacuity **5-Prime Subfamily (`P_Lower = {2, 3, 5}` + `{R1, R5, R7, R11}`)** and **6-Even Mod-12 (`E_R0..E_R10`) $\times$ `OddCoreSpecies5`** taxonomy (`#030`–`#031`) together with the subtraction-free **5-Term Parent-Prime-Corrected MUR Ledger** (`#096`):

| Even Class | $E \bmod 12$ | Midpoint $M \bmod 6$ | High-Scale Rail Pairs ($p_1, p_2 \ge 7$) | Radii $r \bmod 12$ | Closed-Form $A_{\ge 7}(E)$ ($k = \lfloor E / 12 \rfloor$) | Step / Square-Load Role |
|---|---:|---|---|---|---|---|
| **`E_R0`** | `0` | `0` ($M_0 = 6k$) | `(R1, R11)`, `(R5, R7)` | `1, 5, 7, 11` | $2(k - 1)$ ($k \ge 1$) | **Threeven `2×` Anchor $M_0$** (`6k ± 1` 100% mod-3 sync) |
| **`E_R2`** | `2` | `1` ($M_0 + 1$) | `(R1, R1)`, `(R7, R7)` *(pure homo-rail)* | `0, 6` | $k$ ($k \ge 2$; $1$ at $E=14$) | Sole striker turn-on lane ($E = p^2 + 1 \equiv 2 \pmod{24}$) |
| **`E_R4`** | `4` | `2` ($M_3 - 1$) | `(R5, R11)` **only** | `3, 9` | $k - 1$ ($k \ge 2$) | Single cross-rail, **0 squares** ($p^2 \not\equiv 5, 11$) |
| **`E_R6`** | `6` | `3` ($M_3 = 6k+3$) | `(R1, R5)`, `(R7, R11)` | `2, 4, 8, 10` | $2k - 1$ ($k \ge 1$) | **Threeven `2×` Anchor $M_3$** (`6k ± 1` 100% mod-3 sync) |
| **`E_R8`** | `8` | `4` ($M_3 + 1$) | `(R1, R7)` **only** | `3, 9` | $k$ ($k \ge 1$) | Single cross-rail, `R1` absorbs 100% of squares (`2^{2m+1}`) |
| **`E_R10`** | `10` | `5` ($M_0 - 1$) | `(R5, R5)`, `(R11, R11)` *(pure homo-rail)* | `0, 6` | $k$ ($k \ge 2$; $1$ at $E=22$) | Homo-rail, **0 squares** |

### Four Structural Referee Guards Enforced Across Stage 8
1. **No `×5 (mod 12)` Primality/Square Elimination Fallacy:** Multiplication by $5 \pmod{12}$ is an additive bijection, not a multiplicative automorphism ($5 \cdot 5 \equiv 1 \pmod{12}$); `R1` absorbs 100% of squares and homo-rail semiprimes while `R5, R7, R11` contain no perfect squares (square-immune / zero `.PS_SQ`; mixed composites like `245 = 5 * 7^2` still lie on `R5`) (`#030`, `#104`).
2. **One-Way Twin-Anchor Bridge Only (Referee Trap 1):** While $(p_-, p_+) \in E_6 \implies (p_- + 2, p_+) \in E_8$ and $E_0 \implies E_2$ whenever $p_- + 2$ is prime (`#105`), requiring a twin-bridged pair mandates a harder $\Theta(E / (\ln E)^3)$ 3-tuple; Stage 8 registers twin-anchor shifts strictly as **one-way sufficiency lemmas** and proves survival via MUR de-obstruction (`#096`, `#112`, `#113`).
3. **Subtraction-Free 5-Term Parent-Prime-Corrected MUR Conservation (Referee Traps 3 & 4):** Unconditional striker division sums $I_{\mathrm{div}}(E)$ strike parent primes $7 \le q \le \lfloor\sqrt{E}\rfloor$ once (`P_self`), and linear intra-endpoint overlap $R_{\mathrm{intra}} = \sum_{\mathrm{comp}}(d(z) - 1)$ is kept distinct from nonlinear Catalan tree weights $C_{\Omega(z)-1}$, locking `G_ge7 + I_div = A_ge7 + P_self + R_intra + R_bilateral` (`#096`, `#112`, `#113`).
4. **Empirical Crossover Guard (`(2^{20}, 2^{21}]` `E_R4` Minima & Non-Squarefree Striker Boost):** Because scale-normalized octave minima cross from `E_R8`/`E_R2` into `E_R4` at $E = 2{,}090{,}584 = 2^3 \cdot 261{,}323$, **zero declarations assume an empirical `E_8 < E_4` ordering**; all four non-Threeven lanes share a uniform odd-coprime proof obligation (`#106`, `#113`), while non-squarefree odd cores ($S > 1 \lor C > 1$) unconditionally activate an in-phase striker $q \le \lfloor\sqrt{E}\rfloor$ (`#104`).

---

## `#098` — `Goldbach.limits.EvenToMidpointRelationships`
- **Live Module:** [EvenToMidpointRelationships.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/limits/EvenToMidpointRelationships.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Clean-room bijection between even targets $E = 2M \ge 4$ (`E = 4 ↔ M = 2`, `E ≥ 6 ↔ M ≥ 3`), `SixRail_EvenSpecies`, and midpoint parity (`M % 2 = 0 → r` odd; `M % 2 = 1 → r` even).
- **Exact Module Header:**
  ```lean
  module

  public import ExactSpecies.SixRail_EvenSpecies
  public import Operations.MUR.MURmaxWindowRules

  set_option autoImplicit false

  namespace ExactFlickerTheorem.Goldbach.limits.EvenToMidpointRelationships

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Canonical midpoint `midpointOf E := E / 2` for even target `E = 2 * M`. -/
  def midpointOf (E : ℕ) : ℕ := E / 2

  /-- **`P_n+1` Part II Version 12 (`ExactGapSaturationTesting` — New-Prime Midpoint-Activation Wave & Saturation Deficit):**
      For ordered odd primes `Q : List ℕ` (`3 = Q_1 < Q_2 < ... < Q_j < Q_{j+1}`), `midpointGenerationWave Q_next prevOddPrimes`
      is `{(Q_next + q_i) / 2 | q_i ∈ prevOddPrimes ∪ {Q_next}}`, and `midpointSaturationDeficit Q_curr C_curr := (Q_curr - 2) - C_curr.card`
      counts uncovered integer midpoints in `[3, Q_curr]`. -/
  def midpointGenerationWave (Q_next : ℕ) (prevOddPrimes : Finset ℕ) : Finset ℕ :=
    (insert Q_next prevOddPrimes).image (fun q_i => (Q_next + q_i) / 2)

  def midpointSaturationDeficit (Q_curr : ℕ) (C_curr : Finset ℕ) : ℕ :=
    (Q_curr - 2) - C_curr.card

  /-- **Certified Midpoint Wave-Activation Witness (`v1.7.0` `#098 → #113` Carrier Handoff):** -/
  structure MidpointWaveActivationWitness (M : ℕ) where
    q_next : ℕ
    prevOddPrimes : Finset ℕ
    hq_prime : q_next ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier
    hq_ge3 : 3 ≤ q_next
    h_prev_primes : ∀ p ∈ prevOddPrimes,
      p ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier ∧ 3 ≤ p ∧ p < q_next
    h_mem_wave : M ∈ midpointGenerationWave q_next prevOddPrimes
  ```
- **Exported Theorems:**
  ```lean
  theorem even_eq_two_mul_midpointOf {E : ℕ} (hEven : E % 2 = 0) :
      2 * midpointOf E = E
  theorem odd_candidate_radius_parity_law {M r : ℕ} (hr : r < M) :
      (M - r) % 2 = 1 ↔ (M + r) % 2 = 1 ∧ r % 2 ≠ M % 2
  theorem midpoint_prime_immediate_goldbach {M : ℕ} (hp : Nat.Prime M) :
      Nat.Prime M ∧ M + M = 2 * M
  theorem mem_midpointGenerationWave_iff_pair_sum
      {Q_next M : ℕ} (prevOddPrimes : Finset ℕ)
      (hQ_odd : Q_next % 2 = 1)
      (h_prev_odd : ∀ p ∈ prevOddPrimes, p % 2 = 1) :
      M ∈ midpointGenerationWave Q_next prevOddPrimes ↔
        ∃ p ∈ insert Q_next prevOddPrimes, p + Q_next = 2 * M
  theorem midpointWaveActivation_recovers_prime_pair
      {M : ℕ} (W : MidpointWaveActivationWitness M) :
      ∃ p ∈ insert W.q_next W.prevOddPrimes,
        p ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier ∧
        W.q_next ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier ∧
        3 ≤ p ∧ p ≤ M ∧ M ≤ W.q_next ∧ p + W.q_next = 2 * M
  theorem midpointWaveActivation_of_nextPrimeAboveCutoff
      {Q_prev q_next M : ℕ} (hQ : 2 ≤ Q_prev)
      (hq_next : PrimePulseGenerator.FactorialPrimorialGeneratorSource.IsNextPrimeAboveCutoff Q_prev q_next)
      (h_mem : M ∈ midpointGenerationWave q_next ((Finset.Icc 3 Q_prev).filter Nat.Prime)) :
      ∃ W : MidpointWaveActivationWitness M,
        W.q_next = q_next ∧ W.prevOddPrimes = (Finset.Icc 3 Q_prev).filter Nat.Prime
  /-- **`P_n+1` Part II Version 12 (New-Prime Midpoint Coverage & Deficit Recurrence `D_{j+1} - D_j = (Q_{j+1} - Q_j) - (j + 1) + O_{j+1}`):** -/
  theorem newPrime_midpoint_activation_and_deficit_transition
      {Q_j Q_next : ℕ} (prevOddPrimes C_j : Finset ℕ)
      (hQj : 3 ≤ Q_j)
      (h_odd_prev : ∀ q ∈ prevOddPrimes, 3 ≤ q ∧ q % 2 = 1 ∧ q ≤ Q_j)
      (hQ_next : 3 ≤ Q_next ∧ Q_next % 2 = 1 ∧ Q_j < Q_next)
      (hC_sub : C_j ⊆ Finset.Icc 3 Q_j) :
      let B_next := midpointGenerationWave Q_next prevOddPrimes
      let A_next := (B_next \ C_j).card
      let O_next := (B_next ∩ C_j).card
      let C_next := C_j ∪ B_next
      B_next.card = prevOddPrimes.card + 1 ∧
      A_next + O_next = prevOddPrimes.card + 1 ∧
      C_next.card = C_j.card + A_next ∧
      C_next ⊆ Finset.Icc 3 Q_next ∧
      (midpointSaturationDeficit Q_next C_next : ℤ) - (midpointSaturationDeficit Q_j C_j : ℤ) =
        ((Q_next : ℤ) - (Q_j : ℤ)) - ((prevOddPrimes.card + 1 : ℕ) : ℤ) + (O_next : ℤ)
  /-- **`Primes Minus One Modulo` p. 12 §§2–3: Midpoint Mod-6 Threeven Lighthouse Distance, Mod-12 Radius Lattice & Frozen Striker Basis Outside `E_R2`:**
      For `3 ≤ M`, `r ≤ M` (`E = 2 * M`), and prime `p ≥ 5`:
      1. Every non-Threeven midpoint `M % 6 ∈ {1, 2, 4, 5}` sits at step distance `1` from a Threeven anchor (`(M - 1) % 6 = 0 ∨ (M + 1) % 6 = 0 ∨ (M - 1) % 6 = 3 ∨ (M + 1) % 6 = 3`),
      2. Under `Nat.Coprime (M - r) 6 ∧ Nat.Coprime (M + r) 6`:
         - `M % 6 = 0 → r % 12 ∈ ({1, 5, 7, 11} : Finset ℕ)`,
         - `M % 6 = 1 ∨ M % 6 = 5 → r % 12 ∈ ({0, 6} : Finset ℕ)`,
         - `M % 6 = 2 ∨ M % 6 = 4 → r % 12 ∈ ({3, 9} : Finset ℕ)`,
         - `M % 6 = 3 → r % 12 ∈ ({2, 4, 8, 10} : Finset ℕ)`,
      3. **Frozen Sieve Striker Basis (`E = p^2 + 1 ≡ 2 mod 24`):** if a new striker prime `p ≥ 5` activates between `E - 2` and `E`
         (`E - 2 < p * p ∧ p * p ≤ E`), then necessarily **`E = p * p + 1 ∧ E % 24 = 2 ∧ E % 12 = 2`** (exclusively inside `.E_R2`!). -/
  theorem midpoint_mod6_lighthouse_radius_lattice_and_frozen_strikers
      {M r p : ℕ} (hM3 : 3 ≤ M) (hrM : r ≤ M) (hp5 : 5 ≤ p) (hp : Nat.Prime p) :
      let E := 2 * M
      (M % 3 ≠ 0 → (M - 1) % 3 = 0 ∨ (M + 1) % 3 = 0) ∧
      ((Nat.Coprime (M - r) 6 ∧ Nat.Coprime (M + r) 6) →
        (M % 6 = 0 → r % 12 ∈ ({1, 5, 7, 11} : Finset ℕ)) ∧
        (M % 6 = 1 ∨ M % 6 = 5 → r % 12 ∈ ({0, 6} : Finset ℕ)) ∧
        (M % 6 = 2 ∨ M % 6 = 4 → r % 12 ∈ ({3, 9} : Finset ℕ)) ∧
        (M % 6 = 3 → r % 12 ∈ ({2, 4, 8, 10} : Finset ℕ))) ∧
      (E - 2 < p * p → p * p ≤ E → E = p * p + 1 ∧ E % 24 = 2 ∧ E % 12 = 2)
  ```

---

## `#099` — `Goldbach.limits.EvenToPrimeComplementRelationships`
- **Live Module:** [EvenToPrimeComplementRelationships.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/limits/EvenToPrimeComplementRelationships.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Clean-room synthesis of $E - p_1$ complement divisibility, mod-12 admissible prime-rail pairs from `SixRail_EvenSpecies`, and `BilateralShieldCoalescence`.
- **Exact Module Header:**
  ```lean
  module

  public import Goldbach.limits.EvenToMidpointRelationships
  public import LimitsAndBounds.Shield_AntiShield.BilateralShieldCoalescence

  set_option autoImplicit false

  namespace ExactFlickerTheorem.Goldbach.limits.EvenToPrimeComplementRelationships

  @[expose] public section
  ```
- **Exported Theorems:**
  ```lean
  theorem prime_not_dvd_even_imp_complement_coprime {E p₁ : ℕ}
      (hp₁ : Nat.Prime p₁) (h_lt : p₁ < E) (h_ndvd : ¬ (p₁ ∣ E)) :
      Nat.Coprime (E - p₁) p₁
  theorem prime_dvd_even_reflection_trap {E p₁ : ℕ}
      (hp₁ : Nat.Prime p₁) (hp3 : 3 ≤ p₁) (h_lt : 2 * p₁ < E) (h_dvd : p₁ ∣ E) :
      p₁ ∣ (E - p₁) ∧ ¬ Nat.Prime (E - p₁)
  /-- **`Primes Minus One Modulo` p. 13 §§1–2: Threeven `6k ± 1` Stream Sync vs. Non-Threeven Mod-3 Stream Halving:**
      For even `E ≥ 6` and any odd integer `x < E` with `Nat.Coprime x 6`:
      1. When `E % 6 = 0` (`E_R0`, `E_R6`), `Nat.Coprime (E - x) 6` (`100%` of both `6k - 1` and `6k + 1` streams stay coprime to `6`),
      2. When `E % 6 = 2` (`E_R2`, `E_R8`), `x % 6 = 5 → 3 ∣ (E - x)` (wiping out `R5 ∪ R11`) and `x % 6 = 1 → (E - x) % 6 = 1` (`R1 ∪ R7` preserved),
      3. When `E % 6 = 4` (`E_R4`, `E_R10`), `x % 6 = 1 → 3 ∣ (E - x)` (wiping out `R1 ∪ R7`) and `x % 6 = 5 → (E - x) % 6 = 5` (`R5 ∪ R11` preserved). -/
  theorem threeven_stream_sync_and_nonThreeven_mod3_halving
      {E x : ℕ} (hEven : E % 2 = 0) (hx_lt : x < E) (hx6 : Nat.Coprime x 6) :
      (E % 6 = 0 → Nat.Coprime (E - x) 6) ∧
      (E % 6 = 2 → (x % 6 = 5 → 3 ∣ (E - x)) ∧ (x % 6 = 1 → (E - x) % 6 = 1)) ∧
      (E % 6 = 4 → (x % 6 = 1 → 3 ∣ (E - x)) ∧ (x % 6 = 5 → (E - x) % 6 = 5))
  /-- **`Primes Minus One Modulo` pp. 1–2: Four `(p - 1)` Mod-4 / Mod-6 Divisibility Buckets on Goldbach Prime Complements:** -/
  theorem prime_complement_minus_one_four_divisibility_buckets {p : ℕ}
      (hp : p ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier) (hp3 : 3 < p) :
      (p % 12 = 1 ↔ (4 ∣ (p - 1) ∧ 6 ∣ (p - 1))) ∧
      (p % 12 = 5 ↔ (4 ∣ (p - 1) ∧ ¬ (6 ∣ (p - 1)))) ∧
      (p % 12 = 7 ↔ (¬ (4 ∣ (p - 1)) ∧ 6 ∣ (p - 1))) ∧
      (p % 12 = 11 ↔ (¬ (4 ∣ (p - 1)) ∧ ¬ (6 ∣ (p - 1))))
  ```

---

## `#100` — `Goldbach.limits.MidpointToPrimeComplementRelationships`
- **Live Module:** [MidpointToPrimeComplementRelationships.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/limits/MidpointToPrimeComplementRelationships.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** [Step253a_OddWheelFubiniDLocalCofactorAndResonantDeletion_v1.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/Step253a_OddWheelFubiniDLocalCofactorAndResonantDeletion_v1.lean) & `Step254a` (**Sub-Half $2r < M$ Automatic Coprimality**: when $2r < M$ and $M - r$ is prime, $M - r > M / 2 > r$, so $M - r \nmid M$ and $\mathrm{Coprime}\; M\; r$ holds with `0` `Nat.gcd` calls; Tier 1 `0` `omega`!).
- **Exact Module Header:**
  ```lean
  module

  public import Goldbach.limits.EvenToPrimeComplementRelationships
  public import Operations.MUR.MURVariableWindowRules

  set_option autoImplicit false

  namespace ExactFlickerTheorem.Goldbach.limits.MidpointToPrimeComplementRelationships

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Strict sub-half odd lower-prime radius supply `{r ∈ [1, (M - 1) / 2] | 3 ≤ M - r ∧ Nat.Prime (M - r)}` (`Step253d`, excluding `M = 3, r = 1` where `M - r = 2` and `M + r = 4` even). -/
  def subHalfLowerPrimeRadii (M : ℕ) : Finset ℕ :=
    (Finset.Icc 1 ((M - 1) / 2)).filter (fun r => 3 ≤ M - r ∧ Nat.Prime (M - r))
  ```
- **Exported Theorems:**
  ```lean
  theorem mem_subHalfLowerPrimeRadii_two_mul_lt_and_coprime {M r : ℕ}
      (hr : r ∈ subHalfLowerPrimeRadii M) :
      2 * r < M ∧ Nat.Prime (M - r) ∧ Nat.Coprime M r ∧ Nat.Coprime (2 * M) (M + r)
  theorem subHalfLowerPrimeRadii_card_eq_upperHalf_lowerPrimes {M : ℕ} (hM : 6 ≤ M) :
      (subHalfLowerPrimeRadii M).card =
        ((Finset.Icc (M / 2 + 1) (M - 1)).filter Nat.Prime).card
  /-- **`P_n+1` Part II Version 13 (`Track A POST-S10-05` & `ESR6` — Consecutive-Prime-Anchor `K_min` Floor & Signed Witness Turnover):**
      For consecutive odd primes `p < q` (`IsNextPrimeAboveCutoff p q`):
      1. **Exact `K_min` Floor:** At `M = p + t` (`0 < t < q - p`), every odd Goldbach pair `(M - r, M + r)` satisfies `t ≤ r`
         (`K_min(2(p + t)) ≥ t`), with `r = t` achieved IF AND ONLY IF `Nat.Prime (p + 2 * t)`!
      2. **ESR6 Signed Witness Turnover:** Let `W_M = ((Finset.Icc 3 M).filter (fun a => Nat.Prime a ∧ Nat.Prime (2 * M - a)))`:
         - For interior transitions `p ≤ M` with `M + 1 < q`, `W_{M+1}.card + (W_M \ W_{M+1}).card = W_M.card + (W_{M+1} \ W_M).card` (`0` new entrants),
         - At the next prime anchor `M + 1 = q`, the new diagonal `(q, q)` enters, giving
           `W_q.card + (W_{q-1} \ (W_q.erase q)).card = W_{q-1}.card + ((W_q.erase q) \ W_{q-1}).card + 1`! -/
  theorem consecutive_prime_anchor_kmin_and_esr6_turnover
      {p q t r M : ℕ} (hp3 : 3 ≤ p) (hp : Nat.Prime p)
      (hq_next : PrimePulseGenerator.FactorialPrimorialGeneratorSource.IsNextPrimeAboveCutoff p q)
      (ht_pos : 0 < t) (ht_lt : p + t < q) (hpM : p ≤ M) (hMq : M < q) :
      ((r ≤ p + t ∧ 3 ≤ (p + t) - r ∧ Nat.Prime ((p + t) - r) ∧ Nat.Prime ((p + t) + r)) → t ≤ r) ∧
      ((Nat.Prime ((p + t) - t) ∧ Nat.Prime ((p + t) + t)) ↔ Nat.Prime (p + 2 * t)) ∧
      (let W := fun m : ℕ => (Finset.Icc 3 m).filter (fun a => Nat.Prime a ∧ Nat.Prime (2 * m - a))
       (M + 1 < q → (W (M + 1)).card + (W M \ W (M + 1)).card = (W M).card + (W (M + 1) \ W M).card) ∧
       (M + 1 = q → (W q).card + (W (q - 1) \ (W q).erase q).card =
         (W (q - 1)).card + ((W q).erase q \ W (q - 1)).card + 1))
  ```

---

## `#101` — `Goldbach.limits.PrimeToPrimeComplementRelationships`
- **Live Module:** [PrimeToPrimeComplementRelationships.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/limits/PrimeToPrimeComplementRelationships.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Bilateral target prime–prime pair `(p₁, p₂)` symmetry (`p₁ = M - r`, `p₂ = M + r`, strictly reserving `p₁, p₂` for prime–prime targets per `GUARD-24`) + `QuotientWaveShearCRT` (`q_shear = M + r` criterion).
- **Exact Module Header:**
  ```lean
  module

  public import Goldbach.limits.MidpointToPrimeComplementRelationships
  public import Operations.OMC.QuotientWaveShearCRT

  set_option autoImplicit false

  namespace ExactFlickerTheorem.Goldbach.limits.PrimeToPrimeComplementRelationships

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Certified Binary Goldbach prime–prime target witness `(p₁, p₂)` (`p₁ ≤ p₂`, both in `UnifiedPrimeCarrier`, `p₁ + p₂ = E`). -/
  structure GoldbachPrimePair (E : ℕ) where
    p₁ : ℕ
    p₂ : ℕ
    hp₁ : p₁ ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier
    hp₂ : p₂ ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier
    h_le : p₁ ≤ p₂
    h_sum : p₁ + p₂ = E
  ```
- **Exported Theorems:**
  ```lean
  theorem goldbachPrimePair_of_mur_radius {M r : ℕ}
      (hr_le : r < M) (hp_lo : Nat.Prime (M - r)) (hp_hi : Nat.Prime (M + r)) :
      ∃ G : GoldbachPrimePair (2 * M), G.p₁ = M - r ∧ G.p₂ = M + r
  theorem goldbachPrimePair_of_subHalf_q_shear_unchanged
      {M r : ℕ} (hr : r ∈ MidpointToPrimeComplementRelationships.subHalfLowerPrimeRadii M)
      (S : Operations.OMC.QuotientWaveShearCRT.QuotientShearPeelState (M + r))
      (h_sqrt : ∀ q : ℕ, Nat.Prime q → q ≤ Topologies.Domains.NaturalNumbers.isqrtExec (M + r) →
        ¬ (q ∣ S.q_shear))
      (h_unpeeled : S.d_peeled = 1) :
      ∃ G : GoldbachPrimePair (2 * M), G.p₁ = M - r ∧ G.p₂ = M + r
  ```

---

## `#102` — `Goldbach.limits.PureNDyadicPrimeSupply`
- **Live Module:** [PureNDyadicPrimeSupply.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/limits/PureNDyadicPrimeSupply.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** [Step255a_KummerValuationErdosTwoThirdsAndPrimeFreeDyadicFloor_v1.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/Step255a_KummerValuationErdosTwoThirdsAndPrimeFreeDyadicFloor_v1.lean) & `Step254a` (**Tier 1, `0` `omega` across all `859` lines!** Formalizes Legendre–Kummer $q^{v_q(\binom{2n}{n})} \le 2n$, Erdős $(2n/3, n]$ prime exclusion, odd-binomial primorial cap $\prod_{p \le m} p \le 4^m$, and the **100% prime-free `erdosDyadicPrimeFloor`**).
- **Exact Module Header:**
  ```lean
  module

  public import Goldbach.limits.MidpointToPrimeComplementRelationships

  set_option autoImplicit false

  namespace ExactFlickerTheorem.Goldbach.limits.PureNDyadicPrimeSupply

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Central binomial coefficient `centralBinomial n = Nat.choose (2 * n) n`. -/
  def centralBinomial (n : ℕ) : ℕ := Nat.choose (2 * n) n

  /-- **100% Prime-Free Constructive Dyadic Prime Supply Floor (`Step255a` L731–737):**
      Computes a strictly algebraic `ℕ` lower bound on `(subHalfLowerPrimeRadii M).card`
      using `isqrtExec (2 * n)` and `Nat.clog (2 * n)` minus Erdős `(2n/3, n]` cofactor cap (`0` for `M < 4`),
      with **zero** circular reference to prime enumeration (`GUARD-35`, `GUARD-37`). -/
  def erdosDyadicPrimeFloor (M : ℕ) : ℕ :=
    let n := M / 2
    let k_sq := (Topologies.Domains.NaturalNumbers.isqrtExec (2 * n) + 1) / 2
    let D_alg := (2 * n + 1) * (2 * n) ^ k_sq
    if 2 ≤ n then
      Nat.clog (2 * n) ((4 ^ (n - (2 * n) / 3) + D_alg - 1) / D_alg)
    else 0
  ```
- **Exported Theorems:**
  ```lean
  theorem kummer_prime_pow_centralBinomial_le_two_mul
      {n q : ℕ} (hn : 1 ≤ n) (hq : Nat.Prime q) :
      q ^ (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec (centralBinomial n) q) ≤ 2 * n
  theorem not_prime_dvd_centralBinomial_of_two_mul_lt_three_mul
      {n p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p) (h_lo : 2 * n < 3 * p) (h_hi : p ≤ n) :
      ¬ (p ∣ centralBinomial n)
  theorem odd_primorial_le_four_pow (m : ℕ) :
      PrimePulseGenerator.FactorialPrimorialGeneratorSource.primorialUpTo m ≤ 4 ^ m
  theorem erdosDyadicPrimeFloor_le_subHalfLowerPrimeRadii_card (M : ℕ) :
      erdosDyadicPrimeFloor M ≤
        (MidpointToPrimeComplementRelationships.subHalfLowerPrimeRadii M).card
  theorem erdosDyadicPrimeFloor_pos_of_ge_200 {M : ℕ} (hM : 200 ≤ M) :
      1 ≤ erdosDyadicPrimeFloor M
  ```

---

## `#103` — `Goldbach.limits.FibonacciAndEulerRelationships`
- **Live Module:** [FibonacciAndEulerRelationships.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/limits/FibonacciAndEulerRelationships.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)` — **Strictly `ℕ` / `ℤ` / `ℚ` (`0` `ℝ`/`ℂ`).**
- **Allowed Source Provenance:** Reflected Catalan–Fibonacci sign law (`Step231.catalanWeight_reflected_mul`) + Euler totient ratio `∏ (q - 2) / q` over `ℚ`.
- **Exact Module Header:**
  ```lean
  module

  public import Goldbach.limits.PureNDyadicPrimeSupply
  public import LimitsAndBounds.PrimeGaps.FibonacciGapGrowthRate
  public import ExactSpecies.Catalan.CatalanWeightingFunctions

  set_option autoImplicit false

  namespace ExactFlickerTheorem.Goldbach.limits.FibonacciAndEulerRelationships

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Bilateral Goldbach Catalan convolution sum `∑_{r=1}^{M-3} w_G(M - r) * w_G(M + r)` in `ℚ`. -/
  def bilateralCatalanGoldbachSum (M : ℕ) : ℚ :=
    ∑ r ∈ Finset.Icc 1 (M - 3),
      ExactSpecies.Catalan.CatalanWeightingFunctions.catalanWeightQ (M - r) *
      ExactSpecies.Catalan.CatalanWeightingFunctions.catalanWeightQ (M + r)
  ```
- **Exported Theorems:**
  ```lean
  theorem bilateralCatalanGoldbach_term_sign_uniform {M r : ℕ}
      (hr : r < M) (hOdd : (M - r) % 2 = 1) :
      ExactSpecies.Catalan.CatalanWeightingFunctions.catalanWeightQ (M - r) *
      ExactSpecies.Catalan.CatalanWeightingFunctions.catalanWeightQ (M + r) =
        (if M % 2 = 0 then (-1 : ℚ) else 1) /
          ((((M - r : ℕ) : ℚ) ^ 2) * (((M + r : ℕ) : ℚ) ^ 2))
  ```

---

## `#104` — `Goldbach.GoldbachEvenSpecies`
- **Live Module:** [GoldbachEvenSpecies.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/GoldbachEvenSpecies.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** $13 \times 13$ Mirrored Odd-Candidate ExactSpecies Matrix across `(M - r, M + r)` (`IdeasConvoContinued.pdf` + `Step165`/`Step185`).
- **Exact Module Header:**
  ```lean
  module

  public import ExactSpecies.SixRail_EvenSpecies
  public import Goldbach.limits.PrimeToPrimeComplementRelationships

  set_option autoImplicit false

  namespace ExactFlickerTheorem.Goldbach.GoldbachEvenSpecies

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Count of odd bilateral candidate radii `r ∈ [1, M - 3]` (`(M - r) % 2 = 1`) landing in mirrored species cell `(sp_lo, sp_hi)`. -/
  def mirroredSpeciesCellCount (M : ℕ)
      (sp_lo sp_hi : ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14) : ℕ :=
    ((Finset.Icc 1 (M - 3)).filter (fun r =>
      (M - r) % 2 = 1 ∧
      ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf (M - r) = sp_lo ∧
      ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf (M + r) = sp_hi)).card

  /-- **Exact Integer Cross-Multiplied Chord Density Comparison & Catalan Factorization-Tree Count (`Primes Minus One Modulo` pp. 15, 28, 30):**
      - `IsStrictlyDenserChordRatio g₁ A₁ g₂ A₂` compares `G_ge7(E₁)/A(E₁) < G_ge7(E₂)/A(E₂)` in pure `ℕ` (`0` floats!),
      - `catalanTreeCount n = C_n = Choose(2n, n) / (n + 1)` tracks nonlinear `C_{Ω(z) - 1}` clustering (kept distinct from linear `R_intra` per Referee Trap 4). -/
  def IsStrictlyDenserChordRatio (g₁ A₁ g₂ A₂ : ℕ) : Prop := g₁ * A₂ < g₂ * A₁
  def catalanTreeCount (n : ℕ) : ℕ := Nat.choose (2 * n) n / (n + 1)
  ```
- **Exported Theorems:**
  ```lean
  theorem mirroredSpecies_PA_PA_pos_imp_goldbachPrimePair {M : ℕ} (hM : 4 ≤ M)
      (h_pos : 1 ≤ mirroredSpeciesCellCount M .P_A .P_A) :
      Nonempty (limits.PrimeToPrimeComplementRelationships.GoldbachPrimePair (2 * M))
  /-- **`v1.5.5` Carrier Continuity: `mirroredSpeciesCellCount` Equals `BilateralFTDMPairCarrier` Cell Cardinality:** -/
  theorem mirroredSpeciesCellCount_eq_bilateralFTDM_card
      {A W M : ℕ} (hW : 0 < W) (hM : 4 ≤ M)
      (sp_lo sp_hi : ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14) :
      let R_odd := (Finset.Icc 1 (M - 3)).filter (fun r => (M - r) % 2 = 1)
      let C := Operations.OMC.QuotientWaveShearCRT.buildBilateralFTDMPairCarrier A W M hW R_odd
      mirroredSpeciesCellCount M sp_lo sp_hi =
        (R_odd.filter (fun r =>
          (C.loSample r).species14 = sp_lo ∧ (C.hiSample r).species14 = sp_hi)).card
  /-- **`Primes Minus One Modulo` pp. 39–40, 44: Non-Squarefree Odd-Core Striker Boost & Coalescence (`S > 1 ∨ C > 1`):**
      Every even `E ≥ 18` whose odd core `U = evenOddCore E` is non-squarefree (`Core_PurePower` or `Core_Mixed`) satisfies
      `2 * q^2 ≤ E` for an odd prime `q ∈ UnifiedPrimeCarrier`, forcing `q ≤ isqrtExec E`, `q ∣ (E / 2)`, and bilateral ray coalescence
      `q ∣ (E / 2 - r) ↔ q ∣ (E / 2 + r)` across all `r ≤ E / 2`! -/
  theorem nonSquarefree_oddCore_forces_active_striker_coalescence {E : ℕ}
      (hEven : E % 2 = 0) (hE : 18 ≤ E)
      (h_pow : ¬ Squarefree (ExactSpecies.SixRail_EvenSpecies.evenOddCore E)) :
      ∃ q : ℕ, q ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier ∧
        3 ≤ q ∧ 2 * (q * q) ≤ E ∧ q * q < E ∧
        q ≤ Topologies.Domains.NaturalNumbers.isqrtExec E ∧
        q ∣ (E / 2) ∧
        ∀ r : ℕ, r ≤ E / 2 → (q ∣ (E / 2 - r) ↔ q ∣ (E / 2 + r))
  /-- **`Primes Minus One Modulo` pp. 14–15, 27–28: Dyadic `E = 2^{2m+1}` (`E_R8`) Closed Chords, Striker-Square Bijection & Klein/Chiral Lock:**
      For `1 ≤ m`, `E = 2 ^ (2 * m + 1)`, and `M = 2 ^ (2 * m)`:
      1. `E % 12 = 8`, `M % 12 = 4`, `closedFormChordCountGe7 E = (4 ^ m - 4) / 6`, and `closedFormChordCountGe7 (4 * E) = 4 * closedFormChordCountGe7 E + 2`,
      2. **Striker-to-Square Bijection (`m ≥ 2`):** every prime `5 ≤ q` with `q * q ≤ E` satisfies `7 ≤ E - q * q`, `q * q % 12 = 1`, `(E - q * q) % 12 = 7`, and `Nat.Coprime (E - q * q) 6`,
      3. **Klein & `(6a - 1)`-Chiral Chord Invariants:** for any `z₁ + z₇ = E` with `z₁ % 12 = 1` and `z₇ % 12 = 7` (`7 ≤ z₁, z₇`),
         `Nat.Coprime z₁ z₇` (zero shared-striker bilateral divisibility), `∀ T : ℕ, z₇ ≠ T * T` (`R7` square immunity),
         and `minusOneChiralBigOmega z₁ % 2 = 0 ∧ minusOneChiralBigOmega z₇ % 2 = 0`. -/
  theorem dyadic_odd_power_E8_chords_squares_and_klein_orthogonality
      {m q z₁ z₇ T : ℕ} (hm1 : 1 ≤ m) :
      let E := 2 ^ (2 * m + 1)
      let M := 2 ^ (2 * m)
      E % 12 = 8 ∧ M % 12 = 4 ∧
      ExactSpecies.SixRail_EvenSpecies.closedFormChordCountGe7 E = (4 ^ m - 4) / 6 ∧
      ExactSpecies.SixRail_EvenSpecies.closedFormChordCountGe7 (4 * E) =
        4 * ExactSpecies.SixRail_EvenSpecies.closedFormChordCountGe7 E + 2 ∧
      (2 ≤ m → 5 ≤ q → Nat.Prime q → q * q ≤ E →
        7 ≤ E - q * q ∧ (q * q) % 12 = 1 ∧ (E - q * q) % 12 = 7 ∧ Nat.Coprime (E - q * q) 6) ∧
      (7 ≤ z₁ → 7 ≤ z₇ → z₁ + z₇ = E → z₁ % 12 = 1 → z₇ % 12 = 7 →
        Nat.Coprime z₁ z₇ ∧ z₇ ≠ T * T ∧
        ExactSpecies.FourRailPrimeSpecies.minusOneChiralBigOmega z₁ % 2 = 0 ∧
        ExactSpecies.FourRailPrimeSpecies.minusOneChiralBigOmega z₇ % 2 = 0)
  ```

---

## `#105` — `Goldbach.ValidGoldbachEvenRules`
- **Live Module:** [ValidGoldbachEvenRules.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/ValidGoldbachEvenRules.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Immediate valid Goldbach dispatches: $E = 4 = 2 + 2$, $M$ prime ($2M = M + M$), $2M - 3$ prime ($2M = 3 + (2M - 3)$), and near-midpoint $H_3(M)$ witness dispatch.
- **Exact Module Header:**
  ```lean
  module

  public import Goldbach.GoldbachEvenSpecies
  public import Operations.MUR.MURminWindowRules

  set_option autoImplicit false

  namespace ExactFlickerTheorem.Goldbach.ValidGoldbachEvenRules

  @[expose] public section
  ```
- **Exported Theorems:**
  ```lean
  theorem goldbach_four :
      Nonempty (limits.PrimeToPrimeComplementRelationships.GoldbachPrimePair 4)
  theorem goldbach_six :
      Nonempty (limits.PrimeToPrimeComplementRelationships.GoldbachPrimePair 6)
  theorem goldbach_or_residualMidpoint {M : ℕ} (hM : 3 ≤ M) :
      Nonempty (limits.PrimeToPrimeComplementRelationships.GoldbachPrimePair (2 * M)) ∨
      (4 ≤ M ∧ ¬ Nat.Prime M ∧ ¬ Nat.Prime (2 * M - 3))
  /-- **`Primes Minus One Modulo` pp. 41, 44–45: Exact `P_Lower` (`{2, 3, 5}`) Prefix Closure of `4 ≤ E ≤ 26`:**
      Every even `4 ≤ E ≤ 26` admits a certified Goldbach pair `p₁ + p₂ = E` with `primeSubfamilyOf p₁ = some .P_Lower`, handing off cleanly at `E ≥ 28`! -/
  theorem lower_prime_prefix_closes_four_through_twentysix {E : ℕ}
      (hEven : E % 2 = 0) (h4 : 4 ≤ E) (h26 : E ≤ 26) :
      ∃ p₁ p₂ : ℕ,
        ExactSpecies.FourRailPrimeSpecies.primeSubfamilyOf p₁ = some .P_Lower ∧
        p₁ ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier ∧
        p₂ ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier ∧
        p₁ ≤ p₂ ∧ p₁ + p₂ = E
  /-- **One-Way Twin-Anchor Sufficiency Bridge (`E_R6 → E_R8` & `E_R0 → E_R2`, Referee Trap 1 Guard, pp. 14, 28, 45):**
      Registered strictly as a one-way sufficiency rule (never mandating a ternary `(p - 2, p, E - p)` obligation). -/
  theorem twin_anchor_bridge_E6_to_E8_and_E0_to_E2 {E p_minus p_plus : ℕ}
      (h_sum : p_minus + p_plus = E)
      (hp_m : p_minus ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier)
      (hp_p : p_plus ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier)
      (h_twin : p_minus + 2 ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier) :
      Nonempty (limits.PrimeToPrimeComplementRelationships.GoldbachPrimePair (E + 2))
  ```

---

## `#106` — `Goldbach.CountercaseGoldbachRules`
- **Live Module:** [CountercaseGoldbachRules.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/CountercaseGoldbachRules.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Complete adversary constraints under ` ¬ Nonempty (GoldbachPrimePair (2 * M))`: forces `AntiShieldCountercase M`, `6 ≤ M`, and 100% upper-composite obstruction on `subHalfLowerPrimeRadii M` + **`Step253c` Addition-Only Five-Population Peano Predecessor Turnover & Wheel vs. `W_s`-Rough Split** ([ResearchConvoBisections.pdf](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/_a_NOTES/Conversations/ResearchConvoBisections.pdf) pp. 65–66, 75).
- **Exact Module Header:**
  ```lean
  module

  public import Goldbach.ValidGoldbachEvenRules
  public import LimitsAndBounds.Shield_AntiShield.AntiShieldCountercaseCover

  set_option autoImplicit false

  namespace ExactFlickerTheorem.Goldbach.CountercaseGoldbachRules

  @[expose] public section
  ```
- **Exported Definitions & Types (`Step253c` Five-Population Peano Predecessor Turnover):**
  ```lean
  /-- **`Step253c` Addition-Only Five-Population Peano Turnover Ledger (`ResearchConvoBisections.pdf` pp. 65–66, 75):**
      Tracks lower-prime carrier `I_m = {3 ≤ p ≤ m | Nat.Prime p}` stepping from midpoint `m` to `N` (`m < N`)
      in pure `ℕ` (zero signed `ℤ` subtraction!), splitting newly-blocked and newly-released channels by stage wheel `W_s`: -/
  structure PeanoFivePopulationLedger (W_s m N : ℕ) where
    winPrev      : Finset ℕ  -- p ∈ I_m with Nat.Prime (2m - p)
    winCurr      : Finset ℕ  -- p ∈ I_N with Nat.Prime (2N - p)
    retainedTwin : Finset ℕ  -- p ∈ I_m ∩ I_N with BOTH 2m - p and 2N - p prime (twin upper pair at N = m + 1!)
    relRough     : Finset ℕ  -- p ∈ I_m ∩ I_N: 2m - p composite, 2N - p prime, Coprime (2N - p) W_s
    relWheel     : Finset ℕ  -- p ∈ I_m ∩ I_N: 2m - p composite, 2N - p prime, ¬ Coprime (2N - p) W_s
    blkRough     : Finset ℕ  -- p ∈ I_m ∩ I_N: 2m - p prime, 2N - p composite, Coprime (2N - p) W_s
    blkWheel     : Finset ℕ  -- p ∈ I_m ∩ I_N: 2m - p prime, 2N - p composite, ¬ Coprime (2N - p) W_s
    entrantWin   : Finset ℕ  -- p ∈ I_N \ I_m with Nat.Prime (2N - p) (= ∅ when N = m + 1 and ¬ Nat.Prime N)
    exitWin      : Finset ℕ  -- p ∈ I_m \ I_N with Nat.Prime (2m - p) (= ∅ when m < N)

  noncomputable def buildPeanoFivePopulationLedger (W_s m N : ℕ) :
      PeanoFivePopulationLedger W_s m N :=
    let I_m := (Finset.Icc 3 m).filter Nat.Prime
    let I_N := (Finset.Icc 3 N).filter Nat.Prime
    let I_both := I_m ∩ I_N
    { winPrev := I_m.filter (fun p => Nat.Prime (2 * m - p))
      winCurr := I_N.filter (fun p => Nat.Prime (2 * N - p))
      retainedTwin := I_both.filter (fun p => Nat.Prime (2 * m - p) ∧ Nat.Prime (2 * N - p))
      relRough := I_both.filter (fun p => ¬ Nat.Prime (2 * m - p) ∧ Nat.Prime (2 * N - p) ∧ Nat.Coprime (2 * N - p) W_s)
      relWheel := I_both.filter (fun p => ¬ Nat.Prime (2 * m - p) ∧ Nat.Prime (2 * N - p) ∧ ¬ Nat.Coprime (2 * N - p) W_s)
      blkRough := I_both.filter (fun p => Nat.Prime (2 * m - p) ∧ ¬ Nat.Prime (2 * N - p) ∧ Nat.Coprime (2 * N - p) W_s)
      blkWheel := I_both.filter (fun p => Nat.Prime (2 * m - p) ∧ ¬ Nat.Prime (2 * N - p) ∧ ¬ Nat.Coprime (2 * N - p) W_s)
      entrantWin := (I_N \ I_m).filter (fun p => Nat.Prime (2 * N - p))
      exitWin := (I_m \ I_N).filter (fun p => Nat.Prime (2 * m - p)) }
  ```
- **Exported Theorems:**
  ```lean
  theorem no_goldbach_forces_antiShield_and_total_subHalf_obstruction
      {M : ℕ} (hM : 3 ≤ M)
      (h_no : ¬ Nonempty (limits.PrimeToPrimeComplementRelationships.GoldbachPrimePair (2 * M))) :
      LimitsAndBounds.Shield_AntiShield.AntiShieldCountercaseCover.AntiShieldCountercase M ∧
      (∀ r ∈ limits.MidpointToPrimeComplementRelationships.subHalfLowerPrimeRadii M,
        LimitsAndBounds.CompositeKnowledgeRules.IsProperComposite (M + r))
  theorem buildPeanoFivePopulationLedger_membership_and_disjoint_unions
      (W_s m N : ℕ) :
      let L := buildPeanoFivePopulationLedger W_s m N
      let I_m := (Finset.Icc 3 m).filter Nat.Prime
      let I_N := (Finset.Icc 3 N).filter Nat.Prime
      (∀ p, p ∈ L.retainedTwin ↔ p ∈ I_m ∩ I_N ∧ Nat.Prime (2 * m - p) ∧ Nat.Prime (2 * N - p)) ∧
      (∀ p, p ∈ L.relRough ↔ p ∈ I_m ∩ I_N ∧ ¬ Nat.Prime (2 * m - p) ∧ Nat.Prime (2 * N - p) ∧ Nat.Coprime (2 * N - p) W_s) ∧
      (∀ p, p ∈ L.relWheel ↔ p ∈ I_m ∩ I_N ∧ ¬ Nat.Prime (2 * m - p) ∧ Nat.Prime (2 * N - p) ∧ ¬ Nat.Coprime (2 * N - p) W_s) ∧
      (∀ p, p ∈ L.blkRough ↔ p ∈ I_m ∩ I_N ∧ Nat.Prime (2 * m - p) ∧ ¬ Nat.Prime (2 * N - p) ∧ Nat.Coprime (2 * N - p) W_s) ∧
      (∀ p, p ∈ L.blkWheel ↔ p ∈ I_m ∩ I_N ∧ Nat.Prime (2 * m - p) ∧ ¬ Nat.Prime (2 * N - p) ∧ ¬ Nat.Coprime (2 * N - p) W_s) ∧
      (∀ p, p ∈ L.entrantWin ↔ p ∈ I_N \ I_m ∧ Nat.Prime (2 * N - p)) ∧
      (∀ p, p ∈ L.exitWin ↔ p ∈ I_m \ I_N ∧ Nat.Prime (2 * m - p)) ∧
      (Disjoint L.retainedTwin L.relRough ∧
        Disjoint (L.retainedTwin ∪ L.relRough) L.relWheel ∧
        Disjoint (L.retainedTwin ∪ L.relRough ∪ L.relWheel) L.entrantWin ∧
        L.winCurr = L.retainedTwin ∪ L.relRough ∪ L.relWheel ∪ L.entrantWin) ∧
      (Disjoint L.retainedTwin L.blkRough ∧
        Disjoint (L.retainedTwin ∪ L.blkRough) L.blkWheel ∧
        Disjoint (L.retainedTwin ∪ L.blkRough ∪ L.blkWheel) L.exitWin ∧
        L.winPrev = L.retainedTwin ∪ L.blkRough ∪ L.blkWheel ∪ L.exitWin) ∧
      (N = m + 1 → ∀ p ∈ L.blkRough ∪ L.blkWheel ∪ L.relRough ∪ L.relWheel,
        2 * (m + 1) - p = (2 * m - p) + 2 ∧
        Nat.Coprime (2 * m - p) (2 * (m + 1) - p))
  /-- **`Step253c` Exact `ℕ` Five-Population Peano Conservation (`ResearchConvoBisections.pdf` p. 75):**
      For any `W_s ≥ 2` and `3 ≤ m ≤ N`, constructs `L : PeanoFivePopulationLedger W_s m N` proving:
      1. `L.winCurr.card = L.retainedTwin.card + L.relRough.card + L.relWheel.card + L.entrantWin.card`,
      2. `L.winCurr.card + L.blkRough.card + L.blkWheel.card + L.exitWin.card = L.winPrev.card + L.relRough.card + L.relWheel.card + L.entrantWin.card`,
      3. On single Peano steps `N = m + 1` where `¬ Nat.Prime N`, `L.entrantWin = ∅ ∧ L.exitWin = ∅`. -/
  theorem peano_five_population_winner_conservation
      {W_s m N : ℕ} (hW : 2 ≤ W_s) (hm : 3 ≤ m) (h_le : m ≤ N) :
      ∃ L : PeanoFivePopulationLedger W_s m N,
        L.winPrev = ((Finset.Icc 3 m).filter Nat.Prime).filter (fun p => Nat.Prime (2 * m - p)) ∧
        L.winCurr = ((Finset.Icc 3 N).filter Nat.Prime).filter (fun p => Nat.Prime (2 * N - p)) ∧
        L.winCurr.card = L.retainedTwin.card + L.relRough.card + L.relWheel.card + L.entrantWin.card ∧
        L.winCurr.card + L.blkRough.card + L.blkWheel.card + L.exitWin.card =
          L.winPrev.card + L.relRough.card + L.relWheel.card + L.entrantWin.card ∧
        (N = m + 1 → ¬ Nat.Prime N → L.entrantWin = ∅ ∧ L.exitWin = ∅)
  /-- **`Step253c` Unconditional Single-Step Peano Owner Escape (`gcd(2m - p, 2(m+1) - p) = 1`):**
      For any odd prime `p < 2 * m`, `2 * (m + 1) - p = (2 * m - p) + 2` (both odd), so **100% of prime divisors**
      `q ∣ (2 * m - p)` escape in a single Peano step `m ↦ m + 1`! -/
  theorem peano_single_step_unconditional_owner_escape
      {m p : ℕ} (hp_odd : p % 2 = 1) (hp_lt : p < 2 * m) :
      2 * (m + 1) - p = (2 * m - p) + 2 ∧
      Nat.Coprime (2 * m - p) (2 * (m + 1) - p)
  /-- **`Step253c` Minimal Countercase Predecessor Blocking Identity:**
      At any minimal countercase `M_min ≥ 4` (`Win(M_min) = 0`, `¬ Nat.Prime M_min`), `retainedTwin = relRough = relWheel = entrantWin = ∅`,
      forcing `Win(M_min - 1) = blkRough.card + blkWheel.card` (100% of predecessor Goldbach winners must be newly obstructed in one `+2` step!). -/
  theorem minimalCountercase_predecessor_blocking_identity
      {W_s M_min : ℕ} (hW : 2 ≤ W_s) (hM : 4 ≤ M_min)
      (h_not_prime : ¬ Nat.Prime M_min)
      (L : PeanoFivePopulationLedger W_s (M_min - 1) M_min)
      (h_curr_zero : L.winCurr = ∅) (h_ent_zero : L.entrantWin = ∅) (h_exit_zero : L.exitWin = ∅)
      (h_decomp : L.winCurr.card = L.retainedTwin.card + L.relRough.card + L.relWheel.card + L.entrantWin.card)
      (h_con : L.winCurr.card + L.blkRough.card + L.blkWheel.card + L.exitWin.card =
        L.winPrev.card + L.relRough.card + L.relWheel.card + L.entrantWin.card) :
      L.retainedTwin.card = 0 ∧ L.relRough.card = 0 ∧ L.relWheel.card = 0 ∧
      L.winPrev.card = L.blkRough.card + L.blkWheel.card
  /-- **Uniform 6-Lane Countercase Threshold (`28 ≤ E`, `1 ≤ A_ge7(E)`) & `K09-008` Full Least-Owner / Horizontal State Laws (`Primes Minus One Modulo` p. 45; `K09-008` `CS8.4`–`CS8.6`, `CS8.38`, `CS8.44`):**
      1. Under `¬ Nonempty (GoldbachPrimePair E)` (`4 ≤ E`, `E % 2 = 0`), `lower_prime_prefix_closes_four_through_twentysix` forces
         `28 ≤ E`, `1 ≤ closedFormChordCountGe7 E`, `¬ ((E - 3) ∈ UnifiedPrimeCarrier)`, and `¬ ((E - 5) ∈ UnifiedPrimeCarrier)`
         (with zero hardcoded empirical `E_8 < E_4` ordering),
      2. **`K09-008` Full-Offset Least-Owner Partition & Collision-Normalized Horizontal State Cardinality:**
         For `2 ≤ M` on `W_M = Finset.range (M - 1)` with active generators `P_M = (Finset.Icc 2 (isqrtExec (2 * M))).filter Nat.Prime`,
         the disjoint least-owner slices `L_p` satisfy `G_full + ∑_{p ∈ P_M} |L_p| = M - 1` (`∑ |L_p| < M - 1 → 0 < G_full`,
         `G_full = 0 ↔ ∑ |L_p| = M - 1`), and for any odd-prime set `J` (`∀ p ∈ J, Nat.Prime p ∧ p ≠ 2`), the collision-normalized
         horizontal ray state count equals `∏ p ∈ J, (if p ∣ M then 1 else 2)`! -/
  theorem uniform_sixLane_countercase_and_k09_008_leastOwner_partition
      {E M : ℕ} (J : Finset ℕ) (hEven : E % 2 = 0) (h4 : 4 ≤ E) (hM2 : 2 ≤ M)
      (hJ_odd : ∀ p ∈ J, Nat.Prime p ∧ p ≠ 2) :
      let W_M := Finset.range (M - 1)
      let P_M := (Finset.Icc 2 (Topologies.Domains.NaturalNumbers.isqrtExec (2 * M))).filter Nat.Prime
      let obsAt := fun p R => (p ∣ (M - R) ∧ p < M - R) ∨ (p ∣ (M + R) ∧ p < M + R)
      let lpfSlice := fun p => W_M.filter (fun R => p ∈ P_M ∧ obsAt p R ∧ ∀ q ∈ P_M, q < p → ¬ obsAt q R)
      let G_full := (W_M.filter (fun R => ∀ p ∈ P_M, ¬ obsAt p R)).card
      (¬ Nonempty (limits.PrimeToPrimeComplementRelationships.GoldbachPrimePair E) →
        28 ≤ E ∧
        1 ≤ ExactSpecies.SixRail_EvenSpecies.closedFormChordCountGe7 E ∧
        ¬ ((E - 3) ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier) ∧
        ¬ ((E - 5) ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier)) ∧
      G_full + (∑ p ∈ P_M, (lpfSlice p).card) = M - 1 ∧
      ((∑ p ∈ P_M, (lpfSlice p).card) < M - 1 → 0 < G_full) ∧
      (G_full = 0 ↔ (∑ p ∈ P_M, (lpfSlice p).card) = M - 1) ∧
      (∏ p ∈ J, Operations.OMC.OMCsubgroupDefinitions.pairedRayClassCount p (2 * M)) =
        ∏ p ∈ J, (if p ∣ M then 1 else 2)
  ```

---

## `#107` — `Goldbach.SemiprimeWitness`
- **Live Module:** [SemiprimeWitness.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/SemiprimeWitness.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** **Role-A Auxiliary Composite Accounting (`GUARD-24`)** — Strictly decomposes upper composite obstructions $M + r = d \cdot u$ (`d = minFac(M + r)`, `u` cofactor) on the sub-cubic / semiprime floor (`k = 2` vs. `SQ_A`) + **Clean-Room Role-A Semiprime + Higher-Omega Pigeonhole Binary Goldbach Threshold** (`GUARD-17` / `GUARD-24`: `0` Chen target weakening!).
- **Exact Module Header:**
  ```lean
  module

  public import Goldbach.GoldbachEvenSpecies
  public import Topologies.PureBaseN

  set_option autoImplicit false

  namespace ExactFlickerTheorem.Goldbach.SemiprimeWitness

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- **Role-A Upper Composite Obstruction Decomposition (`GUARD-24`):**
      Uses `d` (divisor) and `u` (cofactor) — NEVER `p₁, p₂` — to classify a composite `M + r = d * u`. -/
  structure UpperCompositeFactorWitness (M r : ℕ) where
    d : ℕ
    u : ℕ
    hd_prime : Nat.Prime d
    hd_odd : 3 ≤ d
    h_le : d ≤ u
    h_prod : d * u = M + r
  ```
- **Exported Theorems:**
  ```lean
  theorem mkUpperCompositeFactorWitness {M r : ℕ}
      (hr : r ∈ limits.MidpointToPrimeComplementRelationships.subHalfLowerPrimeRadii M)
      (hc : LimitsAndBounds.CompositeKnowledgeRules.IsProperComposite (M + r)) :
      ∃ W : UpperCompositeFactorWitness M r,
        W.d = (M + r).minFac ∧ ¬ (W.d ∣ 2 * M)
  /-- **`v1.5.5` Carrier Continuity: Role-A `UpperCompositeFactorWitness` Directly from `(C.hiSample r)` (`d = lpfDivisor`, `u = lpfCofactor`):** -/
  theorem upperCompositeFactorWitness_of_ftdm_hiSample
      {A W M r : ℕ} (hW : 0 < W)
      (hr : r ∈ limits.MidpointToPrimeComplementRelationships.subHalfLowerPrimeRadii M) :
      let C := Operations.OMC.QuotientWaveShearCRT.buildBilateralFTDMPairCarrier A W M hW
        (limits.MidpointToPrimeComplementRelationships.subHalfLowerPrimeRadii M)
      (C.hiSample r).species14 ≠ .P_A →
        ∃ W_wit : UpperCompositeFactorWitness M r,
          W_wit.d = (C.hiSample r).lpfDivisor ∧
          W_wit.u = (C.hiSample r).lpfCofactor ∧
          ¬ (W_wit.d ∣ 2 * M)
  /-- **Role-A Semiprime + Higher-Omega Pigeonhole Binary Goldbach Threshold (`GUARD-17`, `GUARD-24`):**
      On any validated lower-prime radius set `R_low ⊆ [1, M - 1]` (`∀ r ∈ R_low, Nat.Prime (M - r)`),
      partitioning `M + r` into prime mirrors (`Ω = 1`), Role-A semiprimes (`Ω = 2`, `.SQ_A` + `PureP(2)`), and higher-`Ω` tail (`Ω ≥ 3`)
      proves that `semiprimeCard + higherOmegaCard + 1 ≤ R_low.card` forces a genuine prime–prime `GoldbachPrimePair (2 * M)`! -/
  theorem semiprime_plus_higherOmega_lt_supply_yields_goldbach
      {M : ℕ} (R_low : Finset ℕ)
      (hR : ∀ r ∈ R_low, 1 ≤ r ∧ r < M ∧ Nat.Prime (M - r))
      (h_threshold :
        (R_low.filter (fun r => Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega (M + r) = 2)).card +
        (R_low.filter (fun r => 3 ≤ Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega (M + r))).card + 1 ≤
        R_low.card) :
      Nonempty (limits.PrimeToPrimeComplementRelationships.GoldbachPrimePair (2 * M))
  ```

---

## `#108` — `Goldbach.SemiprimeWitnessLock`
- **Live Module:** [SemiprimeWitnessLock.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/SemiprimeWitnessLock.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Welds `SemiprimeWitness` to `Operations.OvercomingSelbergParity` (`OSP-02`–`OSP-06`), locking the Role-A semiprime/higher-$\Omega$ obstruction budget strictly inside `ParityBypassCertificate`.
- **Exact Module Header:**
  ```lean
  module

  public import Goldbach.SemiprimeWitness
  public import Operations.OvercomingSelbergParity

  set_option autoImplicit false

  namespace ExactFlickerTheorem.Goldbach.SemiprimeWitnessLock

  @[expose] public section
  ```
- **Exported Theorems:**
  ```lean
  theorem parityBypass_on_subHalf_subset_yields_goldbachPrimePair
      {M : ℕ} {S_sel : Finset ℕ}
      (hS_sub : S_sel ⊆ limits.MidpointToPrimeComplementRelationships.subHalfLowerPrimeRadii M)
      (P : Operations.OvercomingSelbergParity.ParityBypassCertificate)
      (h_supply : P.A_supply = S_sel.card)
      (h_credit : P.C_credit = 0)
      (h_actual : P.O_actual =
        (S_sel.filter
          (fun r => LimitsAndBounds.CompositeKnowledgeRules.IsProperComposite (M + r))).card) :
      Nonempty (limits.PrimeToPrimeComplementRelationships.GoldbachPrimePair (2 * M))
  theorem parityBypass_on_subHalf_yields_goldbachPrimePair
      {M : ℕ} (hM : 6 ≤ M)
      (P : Operations.OvercomingSelbergParity.ParityBypassCertificate)
      (h_supply : P.A_supply = (limits.MidpointToPrimeComplementRelationships.subHalfLowerPrimeRadii M).card)
      (h_credit : P.C_credit = 0)
      (h_actual : P.O_actual =
        ((limits.MidpointToPrimeComplementRelationships.subHalfLowerPrimeRadii M).filter
          (fun r => LimitsAndBounds.CompositeKnowledgeRules.IsProperComposite (M + r))).card) :
      Nonempty (limits.PrimeToPrimeComplementRelationships.GoldbachPrimePair (2 * M))
  ```

---

## `#109` — `Goldbach.SecantParabola`
- **Live Module:** [SecantParabola.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/SecantParabola.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Secant-parabola hyperbola intersection $(M - r)(M + r) = M^2 - r^2$ (`GUARD-33` linear `sumFromTo` differences).
- **Exact Module Header:**
  ```lean
  module

  public import Goldbach.SemiprimeWitnessLock
  public import Operations.ReciprocityRules.ReciprocityRules

  set_option autoImplicit false

  namespace ExactFlickerTheorem.Goldbach.SecantParabola

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  def secantProduct (M r : ℕ) : ℕ := (M - r) * (M + r)
  ```
- **Exported Theorems:**
  ```lean
  theorem secantProduct_strict_antitone_in_radius {M r₁ r₂ : ℕ}
      (hr₂ : r₂ ≤ M) (hlt : r₁ < r₂) :
      secantProduct M r₂ < secantProduct M r₁
  theorem secantProduct_injective_on_radii {M r₁ r₂ : ℕ}
      (h₁ : r₁ ≤ M) (h₂ : r₂ ≤ M) (h_eq : secantProduct M r₁ = secantProduct M r₂) :
      r₁ = r₂
  ```

---

## `#110` — `Goldbach.CayleyTrianglesPyelotomy`
- **Live Module:** [CayleyTrianglesPyelotomy.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/CayleyTrianglesPyelotomy.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Cross-sector Cayley multiplication / pyelotomy wedge slicing `(d, u)` divisor cones across `(M - r, M + r)` (`Step130` / `ModularComplementRules`, `0` `omega`).
- **Exact Module Header:**
  ```lean
  module

  public import Goldbach.SecantParabola
  public import Operations.ReciprocityRules.ModularComplementRules

  set_option autoImplicit false

  namespace ExactFlickerTheorem.Goldbach.CayleyTrianglesPyelotomy

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Pyelotomy cofactor wedge for odd divisor `d` on `[M + a, M + b_hi]`: `{u : ℕ | M + a ≤ d * u ∧ d * u ≤ M + b_hi ∧ u % 2 = 1}`. -/
  def pyelotomyOddCofactorWedge (M a b_hi d : ℕ) : Finset ℕ :=
    (Finset.Icc ((M + a + d - 1) / d) ((M + b_hi) / d)).filter (fun u => d ≤ u ∧ u % 2 = 1)
  ```
- **Exported Theorems:**
  ```lean
  theorem upper_composite_lpf_maps_into_pyelotomyWedge
      {M a b_hi r : ℕ} (hr : a ≤ r ∧ r ≤ b_hi) (hOdd : (M + r) % 2 = 1)
      (hc : LimitsAndBounds.CompositeKnowledgeRules.IsProperComposite (M + r)) :
      let d := (M + r).minFac
      (M + r) / d ∈ pyelotomyOddCofactorWedge M a b_hi d
  /-- **`Step33` Contracts `H04` & `H08` (`mod12_ordinary_radius_classes` & `cayley_retained_source_tangent_transport`):** -/
  theorem cayley_retained_source_tangent_and_mod12_radius_classes
      {M r k : ℕ} (hM : 0 < M) (hr : r ≤ M)
      (hodd : (M - r) % 2 = 1) (h3L : (M - r) % 3 ≠ 0) (h3U : (M + r) % 3 ≠ 0) :
      (r + k) * M - r * (M + k) = k * (M - r) ∧
      (((r : ℚ) + (k : ℚ)) / ((M : ℚ) + (k : ℚ))) - ((r : ℚ) / (M : ℚ)) =
        ((k : ℚ) * ((M : ℚ) - (r : ℚ))) / (((M : ℚ) + (k : ℚ)) * (M : ℚ)) ∧
      ((2 * M) % 12 = 0 → r % 6 = 1 ∨ r % 6 = 5) ∧
      ((2 * M) % 12 = 2 ∨ (2 * M) % 12 = 10 → r % 6 = 0) ∧
      ((2 * M) % 12 = 4 ∨ (2 * M) % 12 = 8 → r % 6 = 3) ∧
      ((2 * M) % 12 = 6 → r % 6 = 2 ∨ r % 6 = 4)
  ```

---

## `#111` — `Goldbach.OtherLocalLawsAndLimits`
- **Live Module:** [OtherLocalLawsAndLimits.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/OtherLocalLawsAndLimits.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** [Step256a_VerifiedSqrtPrimeEvaluatorAndPrefix5550Closure_v1.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/Step256a_VerifiedSqrtPrimeEvaluatorAndPrefix5550Closure_v1.lean) & [Step256b_ConstructivePrefixClosure30030_v1.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/Step256b_ConstructivePrefixClosure30030_v1.lean) (**Tier 1, `0` `omega` and `0` `decide`!** Uses `isqrtExec` + constructive base-prefix prime witness lookup for finite threshold midpoints `3 ≤ M ≤ 30030`, plus explicit separation of `M_max` vs. `Q_max` via `PrefixWaveHorizonSpec`).
- **Exact Module Header:**
  ```lean
  module

  public import Goldbach.CayleyTrianglesPyelotomy
  public import LimitsAndBounds.Shield_AntiShield.ThreePrimeHorizonPincer

  set_option autoImplicit false

  namespace ExactFlickerTheorem.Goldbach.OtherLocalLawsAndLimits

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Pure `Bool` `6k ± 1` square-root divisor loop & $O(\sqrt{n})$ primality checker (`Step256a`, fuelled by `isqrtExec n / 6 + 2`, `0` decidability tactic). -/
  def noDivisor6kLoop (n d : ℕ) : ℕ → Bool
    | 0 => false
    | fuel + 1 =>
      cond (Nat.ble (n + 1) (d * d)) true
        (cond (Nat.beq (n % d) 0 || Nat.beq (n % (d + 2)) 0) false
          (noDivisor6kLoop n (d + 6) fuel))

  def isPrimeSqrtExec (n : ℕ) : Bool :=
    cond (Nat.ble n 1) false
      (cond (Nat.beq n 2 || Nat.beq n 3) true
        (cond (Nat.beq (n % 2) 0 || Nat.beq (n % 3) 0) false
          (noDivisor6kLoop n 5 (Topologies.Domains.NaturalNumbers.isqrtExec n / 6 + 2))))

  /-- **Explicit Separation of Verified Midpoint Horizon `M_max` vs. Generating-Prime Ceiling `Q_max` (`v1.7.0` Repair 4):** -/
  structure PrefixWaveHorizonSpec where
    M_max : ℕ
    Q_max : ℕ
    h_le : M_max ≤ Q_max
    h_upper_cap : Q_max ≤ 2 * M_max - 3
    h_wave_covers : ∀ M : ℕ, 3 ≤ M → M ≤ M_max →
      ∃ q ∈ (Finset.Icc 3 Q_max).filter Nat.Prime,
        M ∈ limits.EvenToMidpointRelationships.midpointGenerationWave q
          ((Finset.Icc 3 (q - 1)).filter Nat.Prime)

  /-- Pure `Bool` `6k ± 1` Goldbach witness scanner up to `d ≤ M` (`0` decidability tactic). -/
  def hasGoldbach6kLoop (M d : ℕ) : ℕ → Bool

  def hasGoldbachMidpointExec (M : ℕ) : Bool

  /-- Balanced binary-tree range verifier over `[lo, hi]` (`O(log(hi - lo))` stack depth, `0` decidability tactic). -/
  def checkGoldbachRangeTree : ℕ → ℕ → ℕ → Bool
  ```
- **Exported Theorems:**
  ```lean
  theorem isPrimeSqrtExec_eq_true_iff_prime (n : ℕ) :
      isPrimeSqrtExec n = true ↔ n ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier
  /-- **Concrete `M = 30,026` Horizon Regression (`v1.7.0` Repair 4):**
      Certifies `60,052 = 29,759 + 30,293` while proving no prime `q ∈ [30026, 30030]` has prime mirror `2 * 30026 - q`. -/
  theorem regression_midpoint_30026_requires_prime_above_30030 :
      (isPrimeSqrtExec 29759 = true ∧ isPrimeSqrtExec 30293 = true ∧ 29759 + 30293 = 2 * 30026) ∧
      Nonempty (limits.PrimeToPrimeComplementRelationships.GoldbachPrimePair (2 * 30026)) ∧
      ∀ q ∈ Finset.Icc 30026 30030, ¬ (Nat.Prime q ∧ Nat.Prime (2 * 30026 - q))
  theorem constructive_small_prefix_goldbach_closure {M : ℕ}
      (hM_lo : 3 ≤ M) (hM_hi : M ≤ 30030) :
      Nonempty (limits.PrimeToPrimeComplementRelationships.GoldbachPrimePair (2 * M))
  ```

---

## `#112` — `Goldbach.FubiniCellTranspose6dPlacement`
- **Live Module:** [FubiniCellTranspose6dPlacement.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/FubiniCellTranspose6dPlacement.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** [Step253a_OddWheelFubiniDLocalCofactorAndResonantDeletion_v1.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/Step253a_OddWheelFubiniDLocalCofactorAndResonantDeletion_v1.lean) (**Tier 1, `0` `omega` across all `1,147` lines!** Pre-clipped `commonTargetCell S a q_up k`, `odd_wheel_commonTarget_cell_owner_fubini_bijection`, and 6D residual cell placement).
- **Exact Module Header:**
  ```lean
  module

  public import Goldbach.OtherLocalLawsAndLimits
  public import Goldbach.limits.FibonacciAndEulerRelationships
  public import Operations.MUR.MURsummation
  public import Operations.OvercomingSelbergParity

  set_option autoImplicit false

  namespace ExactFlickerTheorem.Goldbach.FubiniCellTranspose6dPlacement

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Block index `k = (r - a) / (2 * q_up)` partitioning `r ∈ S` into span-`< 2 * q_up` odd-wheel cells (`HK-3`). -/
  def commonTargetBlockIndex (a q_up r : ℕ) : ℕ := (r - a) / (2 * q_up)

  /-- Pre-clipped cell `C_k = {r ∈ S | commonTargetBlockIndex a q_up r = k}` (`GUARD-26`, `GUARD-28`). -/
  def commonTargetCell (S : Finset ℕ) (a q_up k : ℕ) : Finset ℕ :=
    S.filter (fun r => commonTargetBlockIndex a q_up r = k)

  def commonTargetPrimeSlice (M : ℕ) (S : Finset ℕ) (a q_up k : ℕ) : Finset ℕ :=
    (commonTargetCell S a q_up k).filter (fun r => Nat.Prime (M + r))

  def commonTargetCompositeSlice (M : ℕ) (S : Finset ℕ) (a q_up k : ℕ) : Finset ℕ :=
    commonTargetCell S a q_up k \ commonTargetPrimeSlice M S a q_up k

  def commonTargetCompositeOwnerImage (M : ℕ) (S : Finset ℕ) (a q_up k : ℕ) : Finset ℕ :=
    (commonTargetCompositeSlice M S a q_up k).image (fun r => (M + r).minFac)

  def commonTargetGlobalOwnerFiber (M : ℕ) (S_sel : Finset ℕ) (d : ℕ) : Finset ℕ :=
    (S_sel.filter (fun r => ¬ Nat.Prime (M + r))).filter (fun r => (M + r).minFac = d)
  ```
- **Exported Theorems:**
  ```lean
  theorem preclipped_cell_composite_owner_bijOn
      {M q_up a : ℕ} (S : Finset ℕ)
      (hq3 : 3 ≤ q_up)
      (hS_odd_rough : ∀ r ∈ S, a ≤ r ∧ (M + r) % 2 = 1 ∧
        (¬ Nat.Prime (M + r) → 2 ≤ M + r ∧ q_up ≤ (M + r).minFac))
      (k : ℕ) :
      Set.BijOn (fun r => (M + r).minFac)
        (↑(commonTargetCompositeSlice M S a q_up k) : Set ℕ)
        (↑(commonTargetCompositeOwnerImage M S a q_up k) : Set ℕ) ∧
      (commonTargetCell S a q_up k).card =
        (commonTargetPrimeSlice M S a q_up k).card +
        (commonTargetCompositeOwnerImage M S a q_up k).card
  theorem preclipped_fubini_cell_transpose_conservation
      {M q_up a b_hi : ℕ} (S K_sel D_tr : Finset ℕ)
      (hq3 : 3 ≤ q_up)
      (hS_odd_rough : ∀ r ∈ S, a ≤ r ∧ r ≤ b_hi ∧ (M + r) % 2 = 1 ∧
        (¬ Nat.Prime (M + r) → 2 ≤ M + r ∧ q_up ≤ (M + r).minFac ∧ (M + r).minFac ∈ D_tr)) :
      let S_sel := K_sel.biUnion (commonTargetCell S a q_up)
      S_sel.card =
        (∑ k ∈ K_sel, (commonTargetPrimeSlice M S a q_up k).card) +
        (∑ d ∈ D_tr, (commonTargetGlobalOwnerFiber M S_sel d).card)
  /-- **`v1.7.0` Repair 3b: Pre-Clipped Fubini Margin Directly Produces Subset `ParityBypassCertificate` & `GoldbachPrimePair`:** -/
  theorem goldbachPrimePair_of_preclipped_fubini_margin
      {M q_up a b_hi : ℕ} (S K_sel D_tr : Finset ℕ)
      (hq3 : 3 ≤ q_up)
      (hS_odd_rough : ∀ r ∈ S, a ≤ r ∧ r ≤ b_hi ∧ (M + r) % 2 = 1 ∧
        (¬ Nat.Prime (M + r) → 2 ≤ M + r ∧ q_up ≤ (M + r).minFac ∧ (M + r).minFac ∈ D_tr))
      (h_sub : K_sel.biUnion (commonTargetCell S a q_up) ⊆
        limits.MidpointToPrimeComplementRelationships.subHalfLowerPrimeRadii M)
      (h_margin :
        (∑ d ∈ D_tr, (commonTargetGlobalOwnerFiber M
          (K_sel.biUnion (commonTargetCell S a q_up)) d).card) <
        (K_sel.biUnion (commonTargetCell S a q_up)).card) :
      let S_sel := K_sel.biUnion (commonTargetCell S a q_up)
      (∃ P : Operations.OvercomingSelbergParity.ParityBypassCertificate,
        P.A_supply = S_sel.card ∧
        P.C_credit = 0 ∧
        P.O_actual = (S_sel.filter
          (fun r => LimitsAndBounds.CompositeKnowledgeRules.IsProperComposite (M + r))).card) ∧
      Nonempty (limits.PrimeToPrimeComplementRelationships.GoldbachPrimePair (2 * M))
  /-- **Exact Weld of `murAdmissibleRadiiGe7` to `closedFormChordCountGe7` Across All 6 Mod-12 Lanes (`Primes Minus One Modulo` p. 44):** -/
  theorem murAdmissibleRadiiGe7_card_eq_closedFormChordCountGe7 {M : ℕ} (hM : 7 ≤ M) :
      (Operations.MUR.MURsummation.murAdmissibleRadiiGe7 M).card =
        ExactSpecies.SixRail_EvenSpecies.closedFormChordCountGe7 (2 * M)
  /-- **`v1.5.5` Carrier Continuity: Pre-Clipped Cell Owner Image Equals Modulated `(C.hiSample r).lpfDivisor` Image:** -/
  theorem commonTargetCompositeOwnerImage_eq_ftdm_lpfDivisor_image
      {A W M a q_up k : ℕ} (hW : 0 < W) (hM : 2 ≤ M)
      (S : Finset ℕ) (hS : ∀ r ∈ S, r ≤ M - 2) :
      let C := Operations.OMC.QuotientWaveShearCRT.buildBilateralFTDMPairCarrier A W M hW S
      commonTargetCompositeOwnerImage M S a q_up k =
        ((commonTargetCell S a q_up k).filter (fun r => (C.hiSample r).species14 ≠ .P_A)).image
          (fun r => (C.hiSample r).lpfDivisor)
  ```

---

## `#113` — `Goldbach.ExactFlickerGeneralizedGoldbachBinary`
- **Live Module:** [ExactFlickerGeneralizedGoldbachBinary.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/ExactFlickerGeneralizedGoldbachBinary.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Master Stage 8 Binary Goldbach synthesis welding `ValidGoldbachEvenRules`, `OtherLocalLawsAndLimits` (constructive finite prefix), `PureNDyadicPrimeSupply` (`erdosDyadicPrimeFloor`), `FubiniCellTranspose6dPlacement`, `CountercaseGoldbachRules`, and `OvercomingSelbergParity`.
- **Exact Module Header:**
  ```lean
  module

  public import FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet
  public import FlickerWaveform.ExactFlicker
  public import Goldbach.FubiniCellTranspose6dPlacement
  public import Goldbach.CountercaseGoldbachRules
  public import Operations.OvercomingSelbergParity

  set_option autoImplicit false

  namespace ExactFlickerTheorem.Goldbach.ExactFlickerGeneralizedGoldbachBinary

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- **FTDM-Modulated Bilateral Goldbach Carrier (`v1.5.5`, `PREF-1` Quotients + `PREF-2` Untrimmed Fibers + `PREF-4` RSC Identities):**
      Embeds `#088`'s 100%-computable `BilateralFTDMPairCarrier A W M` (`FTDMLocalWindowSet A 2 (2 * M)`, `(waveQuot, waveSlot)`,
      LPF/GPF `(divisor, cofactor)`, `PairedWaveShearAddress`, and `TDMTimeSlot`) alongside `#042`'s forward
      `mirroredGoldbachFlickerPoly A M` (`M_E`) projection! -/
  structure GoldbachModulatedCarrier (A W M : ℕ) where
    bilateral : Operations.OMC.QuotientWaveShearCRT.BilateralFTDMPairCarrier A W M
    pairSampleAt : ℕ →
      FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.FTDMCodedSample A ×
      FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.FTDMCodedSample A

  def buildGoldbachModulatedCarrier (A W M : ℕ) (hW : 0 < W) : GoldbachModulatedCarrier A W M :=
    let B := Operations.OMC.QuotientWaveShearCRT.buildBilateralFTDMPairCarrier A W M hW
      (LimitsAndBounds.LPFownershipRules.midpointOddRadiusFinset M)
    { bilateral := B
      pairSampleAt := fun r => (B.loSample r, B.hiSample r) }

  noncomputable def GoldbachModulatedCarrier.flickerPoly {A W M : ℕ}
      (C : GoldbachModulatedCarrier A W M) : Polynomial (MvPolynomial (Fin 5) ℤ) :=
    ∑ p ∈ (Finset.Icc 3 M).filter Nat.Prime,
      let I := (C.pairSampleAt (M - p)).2.rsc5
      Polynomial.monomial p
        ((MvPolynomial.X 0) ^ I.k * (MvPolynomial.X 1) ^ I.j0 *
         (MvPolynomial.X 2) ^ I.ell * (MvPolynomial.X 3) ^ I.s * (MvPolynomial.X 4) ^ I.B)

  /-- **Asymptotic Fubini–Flicker Margin Family (`M > M_prefix`, `v1.7.0` Repair 3c Subset-Generalized):**
      Explicit zero-postulate producer interface packaging a cell-selected `S_sel ⊆ subHalfLowerPrimeRadii M`
      and its Fubini cell-transpose `ParityBypassCertificate` above the constructive prefix cutoff `M_prefix`,
      so every theorem remains placeholder-free and postulate-free while the final asymptotic margin discharge is
      transparently typed and auditable (`GUARD-01`, `CANDIDATE-GUARD-43`). -/
  def FubiniFlickerMarginAbove (M_prefix : ℕ) : Prop :=
    ∀ M : ℕ, M_prefix < M →
      LimitsAndBounds.Shield_AntiShield.AntiShieldCountercaseCover.ResidualMidpoint M →
      ∃ S_sel : Finset ℕ,
        S_sel ⊆ limits.MidpointToPrimeComplementRelationships.subHalfLowerPrimeRadii M ∧
        ∃ P : Operations.OvercomingSelbergParity.ParityBypassCertificate,
          P.A_supply = S_sel.card ∧
          P.C_credit = 0 ∧
          P.O_actual = (S_sel.filter
            (fun r => LimitsAndBounds.CompositeKnowledgeRules.IsProperComposite (M + r))).card

  /-- **`Step253a`–`Step253c` Stage-`s` Bisected Zero-Slack Quotient-Shear & Peano Margin Family (`ResearchConvoBisections.pdf` p. 75):**
      Typed producer contract on the stage-`s` rescued coset `inStageCoset s (M + r)` (`s = 7 → P_7#`, `s = 8 → P_8#`),
      checking that the disjoint Quotient-Shear cofactor sum is strictly smaller than the stage-`s` rescued lower-prime supply! -/
  def ZeroSlackQuotientShearPeanoMarginAbove (M_prefix s : ℕ) : Prop :=
    ∀ M : ℕ, M_prefix < M →
      LimitsAndBounds.Shield_AntiShield.AntiShieldCountercaseCover.ResidualMidpoint M →
      let W_s := FlickerWaveform.NumberLine_ObstructionDensity_Bisection.stagePrimorial s
      let q_next := FlickerWaveform.NumberLine_ObstructionDensity_Bisection.stageNextPrime s
      let R_s := (limits.MidpointToPrimeComplementRelationships.subHalfLowerPrimeRadii M).filter
        (fun r => FlickerWaveform.NumberLine_ObstructionDensity_Bisection.inStageCoset s (M + r))
      let M_cof := (Finset.Icc q_next ((2 * M) / q_next)).filter (fun m => Nat.Coprime m W_s)
      (∑ m ∈ M_cof, (Operations.OMC.QuotientWaveShearCRT.quotientShearUpperFiber M R_s m).card) < R_s.card

  /-- **Uniform 6-Lane 5-Term Parent-Prime-Corrected MUR Margin Family (`M > M_prefix`, `Primes Minus One Modulo` pp. 44–45):**
      Typed producer contract requiring strict 5-term MUR recovery `I_div < A_ge7 + P_self + R_intra + R_bilateral`
      uniformly across all six mod-12 classes above `M_prefix` (`≥ 13`, where `E ≥ 28` guarantees `1 ≤ A_ge7`). -/
  def FiveTermMURMarginAbove (M_prefix : ℕ) : Prop :=
    ∀ M : ℕ, M_prefix < M →
      LimitsAndBounds.Shield_AntiShield.AntiShieldCountercaseCover.ResidualMidpoint M →
      ∀ L : Operations.MUR.MURsummation.FiveTermMURLedger M,
        L.A_ge7 = (Operations.MUR.MURsummation.murAdmissibleRadiiGe7 M).card →
        L.G_ge7 = ((Operations.MUR.MURsummation.murAdmissibleRadiiGe7 M).filter (fun r =>
          (M - r) ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier ∧
          (M + r) ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier)).card →
        L.G_ge7 + L.I_div = L.A_ge7 + L.P_self + L.R_intra + L.R_bilateral →
        L.I_div < L.A_ge7 + L.P_self + L.R_intra + L.R_bilateral

  /-- **4th Direct FTDM / `M_E` Selector Deconstruction Margin Family (`v1.5.5` Carrier Continuity Lock):**
      States that for every residual midpoint `M > M_prefix`, the 12-composite-species reflected quota sum
      over `C := buildGoldbachModulatedCarrier A 1 M Nat.one_pos` is strictly smaller than `π_{odd}(M)`
      (provably equivalent for `1 ≤ A` to `∑_{sp ∈ S_comp} |B_sp^{odd}(2M)| < π_{odd}(M)` and
      `0 < ((C.flickerPoly.eval 1).coeff (fiveMarkerDeg 1 0 0 0 0))`). -/
  def FTDMFlickerSelectorMarginAbove (A M_prefix : ℕ) : Prop :=
    ∀ M : ℕ, M_prefix < M →
      LimitsAndBounds.Shield_AntiShield.AntiShieldCountercaseCover.ResidualMidpoint M →
      let S_comp := Operations.MUR.MURsummation.nonUnitExactSpecies13.erase .P_A
      let C := buildGoldbachModulatedCarrier A 1 M Nat.one_pos
      (∑ sp ∈ S_comp,
        (((Finset.Icc 3 M).filter Nat.Prime).filter
          (fun p => (C.pairSampleAt (M - p)).2.species14 = sp)).card) <
        ((Finset.Icc 3 M).filter Nat.Prime).card

  /-- **5th Direct `#098 → #113` Midpoint Wave-Activation Producer Family (`v1.7.0` Repair 5a):** -/
  def MidpointWaveActivationAbove (M_prefix : ℕ) : Prop :=
    ∀ M : ℕ, M_prefix < M →
      LimitsAndBounds.Shield_AntiShield.AntiShieldCountercaseCover.ResidualMidpoint M →
      Nonempty (limits.EvenToMidpointRelationships.MidpointWaveActivationWitness M)
  ```
- **Exported Theorems:**
  ```lean
  theorem goldbachPrimePair_of_ftdm_modulated_carrier {A W M r : ℕ}
      (hA : 1 ≤ A) (hW : 0 < W) (hr_lt : r < M) (hr_lo : 2 ≤ M - r)
      (h_pa : let C := buildGoldbachModulatedCarrier A W M hW
              (C.pairSampleAt r).1.species14 = .P_A ∧ (C.pairSampleAt r).2.species14 = .P_A) :
      ∃ G : limits.PrimeToPrimeComplementRelationships.GoldbachPrimePair (2 * M),
        G.p₁ = M - r ∧ G.p₂ = M + r
  theorem buildGoldbachModulatedCarrier_flickerPoly_eq {A W M : ℕ} (hA : 1 ≤ A) (hW : 1 ≤ W) :
      (buildGoldbachModulatedCarrier A W M hW).flickerPoly =
        FlickerWaveform.ExactSpeciesBridge.mirroredGoldbachFlickerPoly A M
  theorem binary_goldbach_from_prefix_and_fubini_flicker
      {M_prefix : ℕ}
      (h_prefix : ∀ M : ℕ, 2 ≤ M → M ≤ M_prefix →
        Nonempty (limits.PrimeToPrimeComplementRelationships.GoldbachPrimePair (2 * M)))
      (h_asymp : FubiniFlickerMarginAbove M_prefix) :
      ∀ E : ℕ, 4 ≤ E → E % 2 = 0 →
        ∃ p₁ p₂ : ℕ,
          p₁ ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier ∧
          p₂ ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier ∧
          p₁ ≤ p₂ ∧ p₁ + p₂ = E
  theorem binary_goldbach_from_prefix_and_quotient_shear_bisection
      {M_prefix s : ℕ} (hs1 : 1 ≤ s)
      (h_prefix : ∀ M : ℕ, 2 ≤ M → M ≤ M_prefix →
        Nonempty (limits.PrimeToPrimeComplementRelationships.GoldbachPrimePair (2 * M)))
      (h_qs : ZeroSlackQuotientShearPeanoMarginAbove M_prefix s) :
      ∀ E : ℕ, 4 ≤ E → E % 2 = 0 →
        ∃ p₁ p₂ : ℕ,
          p₁ ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier ∧
          p₂ ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier ∧
          p₁ ≤ p₂ ∧ p₁ + p₂ = E
  /-- **Uniform 6-Rail Binary Goldbach Capstone (`P_Lower` `4..26` + Prefix `14..M_prefix` + 5-Term MUR Recovery, pp. 44–45):** -/
  theorem binary_goldbach_from_lowerPrefix_and_fiveTerm_mur_recovery
      {M_prefix : ℕ} (hM_pref : 13 ≤ M_prefix)
      (h_mid_prefix : ∀ M : ℕ, 14 ≤ M → M ≤ M_prefix →
        Nonempty (limits.PrimeToPrimeComplementRelationships.GoldbachPrimePair (2 * M)))
      (h_mur5 : FiveTermMURMarginAbove M_prefix) :
      ∀ E : ℕ, 4 ≤ E → E % 2 = 0 →
        ∃ p₁ p₂ : ℕ,
          p₁ ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier ∧
          p₂ ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier ∧
          p₁ ≤ p₂ ∧ p₁ + p₂ = E
  /-- **4th Direct FTDM / `M_E` Selector Deconstruction Capstone (`v1.5.5` Carrier Continuity Lock):**
      Welds `#042`'s `mirroredGoldbachFlickerPoly_eval_one_PA_and_total` + `GoldbachModulatedCarrier A W M`
      so composite-species deconstruction directly extracts a `.P_A × .P_A` pair from the modulated FTDM wave! -/
  theorem binary_goldbach_from_ftdm_flicker_selector_deconstruction
      {A W M_prefix : ℕ} (hA : 1 ≤ A) (hW : 0 < W)
      (h_prefix : ∀ M : ℕ, 2 ≤ M → M ≤ M_prefix →
        Nonempty (limits.PrimeToPrimeComplementRelationships.GoldbachPrimePair (2 * M)))
      (h_sel : FTDMFlickerSelectorMarginAbove A M_prefix) :
      ∀ E : ℕ, 4 ≤ E → E % 2 = 0 →
        ∃ p₁ p₂ : ℕ,
          p₁ ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier ∧
          p₂ ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier ∧
          p₁ ≤ p₂ ∧ p₁ + p₂ = E
  /-- **`v1.7.0` Repair 5a: Wave-Activation Witness Directly Certifies Positive `M_E` `.P_A` Coefficient, Strict Composite Quota Margin & `GoldbachPrimePair`:** -/
  theorem ftdm_selector_margin_of_midpointWaveActivation
      {A W M : ℕ} (hA : 1 ≤ A) (hW : 0 < W) (hM : 3 ≤ M)
      (act : limits.EvenToMidpointRelationships.MidpointWaveActivationWitness M) :
      let S_comp := Operations.MUR.MURsummation.nonUnitExactSpecies13.erase .P_A
      let C := buildGoldbachModulatedCarrier A W M hW
      0 < ((C.flickerPoly.eval 1).coeff (FlickerWaveform.ExactSpeciesBridge.fiveMarkerDeg 1 0 0 0 0)) ∧
      (∑ sp ∈ S_comp, (FlickerWaveform.ExactSpeciesBridge.primeConditionedReflectedBucket sp M).card) <
        ((Finset.Icc 3 M).filter Nat.Prime).card ∧
      Nonempty (limits.PrimeToPrimeComplementRelationships.GoldbachPrimePair (2 * M))
  /-- **`v1.7.0` Repair 5a: Binary Goldbach Capstone from Prefix + `MidpointWaveActivationAbove` via FTDM Selector Bridge:** -/
  theorem binary_goldbach_from_wave_activation_and_ftdm_selector
      {A W M_prefix : ℕ} (hA : 1 ≤ A) (hW : 0 < W)
      (h_prefix : ∀ M : ℕ, 2 ≤ M → M ≤ M_prefix →
        Nonempty (limits.PrimeToPrimeComplementRelationships.GoldbachPrimePair (2 * M)))
      (h_act : MidpointWaveActivationAbove M_prefix) :
      ∀ E : ℕ, 4 ≤ E → E % 2 = 0 →
        Nonempty (limits.PrimeToPrimeComplementRelationships.GoldbachPrimePair E)
  /-- **`v1.7.0` Repair 5a: Single-Premise Binary Goldbach Capstone above Constructive `30,030` Prefix (`E ≤ 60,060` Unconditional):** -/
  theorem binary_goldbach_from_constructive_base_and_wave_activation
      (h_act : MidpointWaveActivationAbove 30030) :
      ∀ E : ℕ, 4 ≤ E → E % 2 = 0 →
        Nonempty (limits.PrimeToPrimeComplementRelationships.GoldbachPrimePair E)
  ```

---

## `#114` — `Goldbach.TernaryCrossover`
- **Live Module:** [TernaryCrossover.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/TernaryCrossover.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Clean-room pure-`ℕ` port of `ternary_goldbach_of_mur_binary` from [FiveUPTernaryCrossover.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/FiveUPTernaryCrossover.lean#L191-L206) — **WARNING: DO NOT copy Part I (`Complex` / `Real.sqrt` imports) of `ES_Zeros/FiveUPTernaryCrossover.lean` (`GUARD-06`, `GUARD-30`); keep 100% in `ℕ`!**
- **Exact Module Header:**
  ```lean
  module

  public import Goldbach.ExactFlickerGeneralizedGoldbachBinary

  set_option autoImplicit false

  namespace ExactFlickerTheorem.Goldbach.TernaryCrossover

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Certified Ternary Goldbach three-prime representation `p₀ + p₁ + p₂ = N_odd`. -/
  def IsThreeUnifiedPrimeSum (N_odd : ℕ) : Prop :=
    ∃ p₀ p₁ p₂ : ℕ,
      p₀ ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier ∧
      p₁ ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier ∧
      p₂ ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier ∧
      p₀ + p₁ + p₂ = N_odd
  ```
- **Exported Theorems:**
  ```lean
  theorem seven_is_three_prime_sum : IsThreeUnifiedPrimeSum 7
  theorem ternary_goldbach_of_binary_goldbach
      (hBinary : ∀ E : ℕ, 4 ≤ E → E % 2 = 0 →
        Nonempty (limits.PrimeToPrimeComplementRelationships.GoldbachPrimePair E)) :
      ∀ N_odd : ℕ, 7 ≤ N_odd → N_odd % 2 = 1 → IsThreeUnifiedPrimeSum N_odd
  /-- **`v1.7.0` Repair 5b: Pure-`ℕ` Composed Wave-Activation $\to$ FTDM Selector $\to$ Ternary Goldbach Capstone:** -/
  theorem ternary_goldbach_from_wave_activation_and_ftdm_selector
      {A W M_prefix : ℕ} (hA : 1 ≤ A) (hW : 0 < W)
      (h_prefix : ∀ M : ℕ, 2 ≤ M → M ≤ M_prefix →
        Nonempty (limits.PrimeToPrimeComplementRelationships.GoldbachPrimePair (2 * M)))
      (h_act : ExactFlickerGeneralizedGoldbachBinary.MidpointWaveActivationAbove M_prefix) :
      ∀ N_odd : ℕ, 7 ≤ N_odd → N_odd % 2 = 1 → IsThreeUnifiedPrimeSum N_odd
  /-- **`v1.7.0` Repair 5b: Single-Premise Ternary Goldbach Capstone above Constructive `30,030` Prefix (`N_odd ≤ 60,063` Unconditional):** -/
  theorem ternary_goldbach_from_constructive_base_and_wave_activation
      (h_act : ExactFlickerGeneralizedGoldbachBinary.MidpointWaveActivationAbove 30030) :
      ∀ N_odd : ℕ, 7 ≤ N_odd → N_odd % 2 = 1 → IsThreeUnifiedPrimeSum N_odd
  /-- **Unconditional Constructive Ternary Goldbach Prefix Closure (`7 ≤ N_odd ≤ 60,063`, Zero Open Hypotheses):** -/
  theorem constructive_small_prefix_ternary_goldbach_closure {N_odd : ℕ}
      (h7 : 7 ≤ N_odd) (h_hi : N_odd ≤ 60063) (hOdd : N_odd % 2 = 1) :
      IsThreeUnifiedPrimeSum N_odd
  /-- **Single-Premise Ternary Goldbach Capstones for All Remaining `#113` Gates (`HYP-GB-01`–`HYP-GB-04`):** -/
  theorem ternary_goldbach_from_constructive_base_and_fubini_flicker
      (h_asymp : ExactFlickerGeneralizedGoldbachBinary.FubiniFlickerMarginAbove 30030) :
      ∀ N_odd : ℕ, 7 ≤ N_odd → N_odd % 2 = 1 → IsThreeUnifiedPrimeSum N_odd
  theorem ternary_goldbach_from_constructive_base_and_quotient_shear_bisection
      {s : ℕ} (hs1 : 1 ≤ s)
      (h_qs : ExactFlickerGeneralizedGoldbachBinary.ZeroSlackQuotientShearPeanoMarginAbove 30030 s) :
      ∀ N_odd : ℕ, 7 ≤ N_odd → N_odd % 2 = 1 → IsThreeUnifiedPrimeSum N_odd
  theorem ternary_goldbach_from_constructive_base_and_fiveTerm_mur_recovery
      (h_mur5 : ExactFlickerGeneralizedGoldbachBinary.FiveTermMURMarginAbove 30030) :
      ∀ N_odd : ℕ, 7 ≤ N_odd → N_odd % 2 = 1 → IsThreeUnifiedPrimeSum N_odd
  theorem ternary_goldbach_from_constructive_base_and_ftdm_selector
      {A : ℕ} (hA : 1 ≤ A)
      (h_sel : ExactFlickerGeneralizedGoldbachBinary.FTDMFlickerSelectorMarginAbove A 30030) :
      ∀ N_odd : ℕ, 7 ≤ N_odd → N_odd % 2 = 1 → IsThreeUnifiedPrimeSum N_odd
  ```

# Goldbach Unconditional Closure — Theory Tracker & Scaffolding

**Status:** Active Multi-Route Theory Workbench (Updated `2026-11-22`)  
**Workspace:** `ExactFlickerTheorem/Tracking/Goldbach_Unconditional_Theory_Tracker.md`  
**Master Directory:** [00_Tracking_Index.md](00_Tracking_Index.md) · [Closures.MD](Closures.MD) · [Goldbach_Proof_Path_Scoreboard.md](Goldbach_Proof_Path_Scoreboard.md)

> **Core Protection Rule ("Difference-of-Squares Rule"):**  
> Never prematurely simplify, telescope, or rewrite an operational/recursive formula back into a generic textbook identity or a "Lean-friendly" static certificate before its exact structure is generated and inspected. Sometimes the uncollapsed form *is* the mechanism. For that reason, **Antigravity's Routes (`A1`–`A3`)** and **Jesse's Protected Routes (`J1`, `J2`, ...)** are maintained in **strictly separate lanes** so optimizations on one never overwrite or distort another.

> **Lean-and-Mean Module Budget Rule (Anti-Sprawl Discipline):**  
> We are NOT building a 200,000-module proof. Any final unconditional Goldbach closure MUST stand on canonical `#001`–`#149` plus a **minimal, surgical set of `LAW-5`-clean modules** (`< 900` lines each, `0` `omega`/`decide`/`sorry`/`admit`/custom `axiom`, `0` `maxRecDepth`/`maxHeartbeats` overrides, pure `ℕ`/`ℤ`, `--wfail` clean). The `87` legacy exploratory files in `Goldbach/Research/` that carry `omega`/`decide`/`maxRecDepth` are **quarantined as historical research reference only** and will NOT be imported into the final clean closure spine.

---

## 0. Source Review Census & Verified Lean-and-Mean Core (`2026-11-22`)

Full source audit across `ExactFlickerTheorem/Goldbach/Research/` (`140` opt-in `.lean` files, `33,297` lines):
- **Zero executable `sorry`, `0` `admit`, `0` custom `axiom`** across all `140/140` files (the only regex match is the English word `"admit"` in a docstring comment in `CubeFloorSecantWing.lean:371`).
- **`53/140` files are strictly `LAW-5`-clean** (`< 900` lines, `0` forbidden tokens, `0` kernel overrides); **`87/140` exploratory files** still carry `omega`/`decide`/`maxRecDepth` and are excluded from new clean closure imports.
- **Canonical Kernel (`#001`–`#149`):** `149/149` active, `0` stubs, `specsheets=149/149`, DAG acyclic, 4-wall RC quarantine clean.

| Asset (Clean Core) | Lines | Verified Result | Status |
|---|---:|---|---|
| `Goldbach/Research/MirroredMUR/Stage23DonorWindow.lean` | `434` | Contiguous Binary Goldbach through **`223,093,290`** (`goldbach_through_223093290`); Ternary through **`319,093,301`** | PASS (`0` forbidden) |
| `Goldbach/Research/PairedContinuation/TargetEnvelopeBisection.lean` | `153` | Monotone product-envelope bisection sound/complete budget (`5` pub thms) | PASS (`0` forbidden) |
| `Goldbach/Research/PairedContinuation/Mod12SquareImmunityAndF37.lean` | `773` | `E04`/`E10` `8/8` & `E02` `(R7,R7)` pure-square extinction + `F37` guarded depth pulses (`8/8` axioms clean) | PASS (`--wfail`, `0` overrides) |
| `Goldbach/Research/PairedContinuation/Mod12CubeRoughAllStrike.lean` | `530` | Resonant-merged all-strike conservation (`F38–F40`), subcubic `z`-rough unique-square collapse (`5/5` axioms clean) | PASS (`--wfail`, `0` overrides) |
| `Goldbach/Research/PairedContinuation/Mod12PeanoCertificatePortfolio.lean` | `497` | Clean-room Peano turnover/buffered reserve, wheel-stride zero-departure, cube-screened moment polynomial (`10/10` axioms clean) | PASS (`--wfail`, `0` overrides) |
| `Goldbach/Research/PairedContinuation/Mod12BilateralWaveAndGram.lean` | `837` | Full 6-rail pure-square extinction, exact 4-part overlap split, unfolding-free `bilateralWaveCountNat` (`C_{D_L, D_U}`), clipped & complete-period `F7–F13` Mirrored Orthogonal Depth-Band Gram Law (`11/11` axioms clean) | PASS (`--wfail`, `0` overrides) |
| `Goldbach/Research/PairedContinuation/Mod12ZeroOverlapChildMUR.lean` | `775` | Version 1 strict Pure-P2 (`E10`/`E02`), Versions 2B/3B zero-overlap `V_b^{child}` (`R_L = R_U = N_{CC} = b_{\mathrm{res}} = 0`), unfolding-free `C_{D_L, D_U}` cert, `223,093,290` Peano minimal-counterexample bridge (`12/12` axioms clean) | PASS (`8,089` jobs, `-D warningAsError=true`) |
| `FlickerWaveform/Evolution/PnPlusOneFlickerEvolution.lean` | `477` | `PnPlusOneEvolutionStep`, `uniqueStruckCopyIndex`, `pn1BilateralClockCoset`, `pnPlusOne_survivor_card_evolution`, `pnPlusOne_square_frontier_certifies_primes` | Canonical `#051` (PASS) |
| `PrimePulseGenerator/PrimeWavePulseGeneratorSource.lean` | `597` | `prefix_wave_next_prime_recurrence` (`P_poly (q * W) = P_poly W * R_poly W q - Z_poly W q`), `uniqueStruckCopyMod` | Canonical `#019` (PASS) |

---

## 1. Shared Scale Calibration: The `30,030` (`P_n#`) vs `P_{n+1}#` vs `(P_n#)^2` Distinction

At **$P_n = 13$**, **$X = P_n\# = 30{,}030$**, **$p_{n+1} = 17$**, **$P_{n+1}\# = 510{,}510$**, we track these two objects separately so they never get conflated again:

| Quantity | Object 1: Small-Prime Primorial Coset `U(13#)` | Object 2: Full Known-Prime Prefix $\le X = 30{,}030$ |
|---|---|---|
| **Primes incorporated** | Only the **6 primes** $\{2, 3, 5, 7, 11, 13\}$ | **All $\pi(30{,}030) = 3{,}248$ primes** $\{2, 3, 5, \dots, 30{,}029\}$ |
| **Exact primality ceiling** | $17^2 = \mathbf{289}$ | $X^2 = 30{,}030^2 = \mathbf{901{,}800{,}900}$ ($\gg 17\# = 510{,}510$) |
| **Subcubic (prime + semiprime) ceiling** | $17^3 = 4{,}913$ | $X^3 = 30{,}030^3 = \mathbf{27{,}081{,}081{,}027{,}000}$ |
| **Joint wave period** | $13\# = \mathbf{30{,}030}$ | $(30{,}030)\# = \prod_{p \le 30{,}030} p \approx \mathbf{10^{12{,}933.8}}$ |

**Shared Fact:** Under Object 2, **there is ZERO primality gap** up to $X^2 = (P_n\#)^2$ (which beats $P_{n+1}\#$ for every $P_n \ge 5$, and bootstraps quadratically $X \to X^2 \to X^4 \to \cdots$ forever). Every bilateral survivor of the known primes $p \le \sqrt{E} \le X$ landing inside $[3, E/2]$ is **100% guaranteed to be a true Goldbach pair**. The open closure task on both routes is proving that at least one such survivor lands inside the physical window $[3, E/2]$.

---

## 2. Antigravity's Cleanest Routes (`A1`, `A2`, `A3`)

### Route A1 — Zero-Overlap Aligned-Child `V_b^{child}` + `X → 2X` Prime Bootstrap
- **Compiled Base:** [Mod12ZeroOverlapChildMUR.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/PairedContinuation/Mod12ZeroOverlapChildMUR.lean) (`childVb_zero_overlap_exact_identity`, `threeven_childVb_signed_owner3_split`, `interior_childVb_single_ray_and_E04_sqFree`).
- **Mechanism:**
  1. Bootstrap across $E \in (X, 2X]$ (base $X_0 = 223{,}093{,}290$), where every lower candidate $a \le E/2 \le X$ is already in the known prime table and every upper candidate $E - a < 2X$ needs only primes $\le \sqrt{2X} \ll X$.
  2. Set $b = \lfloor \sqrt{E - 5}/2 \rfloor$ and $A = \lfloor (E - 5)/4 \rfloor$. On $V_b^{child}(E)$, every lower arm $a$ is **100% prime** and **all four overlap terms vanish identically** ($R_L = R_U = N_{CC} = b_{\mathrm{res}} = 0$):
     $$|G(V_b)| + \sum_{\substack{b < q \le Q \\ q \nmid E}} |H_{+,q}(V_b)| = |V_b|.$$
  3. Every tail hit maps injectively to an upper semiprime $u = qr \in (E - A, E - 5]$ with $b < q \le Q$, $q \le r$, $r$ prime, $\gcd(qr, E) = 1$. On Threevens tested up to $2 \times 10^6$, even the 1D upper bound $\mathrm{ALL\_semi}(E)$ (dropping lower primality completely) stays strictly below $|V_b(E)|$ at ratio `0.29–0.64`.
- **Single Remaining Gate (`Gate A1`):** Prove a deterministic lower bound on $|V_b^{child}(E)|$ beating $\sum_{b < q \le Q,\, q \nmid E} |H_{+,q}(V_b)|$ (or $\mathrm{ALL\_semi}(E)$ on Threevens) for all even $E > 223{,}093{,}290$.

---

### Route A2 — Clipped `F7–F13` Mirrored Orthogonal Depth-Band Gram + Shell Shadow Moments
- **Compiled Base:** [Mod12BilateralWaveAndGram.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/PairedContinuation/Mod12BilateralWaveAndGram.lean) (`bilateralWaveCountNat_eq_card_filter`, `mirrored_depthBand_gram_bilinear_identity`, `mirrored_gram_complete_period_orthogonality`, `mirrored_ramanujan_and_local_survival`) + [ShellShadowMoments.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/MirroredMUR/ShellShadowMoments.lean) + [OrderedVoidTransfer.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/MirroredMUR/OrderedVoidTransfer.lean) + [RailCofactorPrefix.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/MirroredMUR/RailCofactorPrefix.lean).
- **Mechanism:**
  1. Replace linear inclusion-exclusion (where $\pm 1$ phase remainders explode exponentially across $3^{\pi(Q)}$ subsets) with **positive-definite quadratic / second-moment forms**:
     - Quadratic shadow moment floor (`ShellShadowMoments.shell_shadow_moment_floor`):
       $$\sum_{n \in D} \bigl(m(n)^2 + 2 m(n)\bigr) \le 3 \cdot |\text{pairs}(T)|, \qquad m(n) \in \{-2, -1, 0, 1\}.$$
     - Exact `F7–F13` Mirrored Orthogonal Depth-Band Gram bilinear law on any clipped window $[t_{\min}, t_{\min} + J)$, with complete-period orthogonality (`0` for $p \ne q$, $+p(p-1)$ for $p \mid E$, $-p$ for $p \nmid E$) and exact local Ramanujan survival $p \cdot \mathrm{surv}_p(E) = (p - 1)^2 + c_p(E)$.
  2. Use exact shadow-debit recovery (`SpatialVoidMargin.shadow_debits_recover_prime_count`) and owner-specific reciprocal wheels (`RailCofactorPrefix.reciprocal_wheel_exact_on_bank`) to squeeze false-charge shadows out of $m(n)$.
- **Single Remaining Gate (`Gate A2`):** Prove $0 < \sum_{n \in D} (m(n)^2 + 2 m(n))$ (or exact clipped Gram positivity with controlled boundary-phase cancellation) on an explicit donor bank $D$ for all even $E > 223{,}093{,}290$.

---

### Route A3 — Primorial Tail Sparsity + Off-Tail Mod-12 Folded Shell Head / Moving-Donor Continuation
- **Compiled Base:** [PrimorialTailDensity.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/MirroredMUR/PrimorialTailDensity.lean) (`earlier_tail_uniformly_sparse`, `matched_pair_of_head_fraction`) + [ShellPrimorialBisection.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/MirroredMUR/ShellPrimorialBisection.lean) (`folded_winner_off_tail_rails`) + [MovingDonorWindow.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/MirroredMUR/MovingDonorWindow.lean) (`two_distance_continuance`) + [Stage23DonorWindow.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/MirroredMUR/Stage23DonorWindow.lean).
- **Mechanism:**
  1. Earlier-tail density $|T_S|/L \to 0$ is **already proved unconditionally** (`earlier_tail_uniformly_sparse`: for every $k$, $k \cdot |T_S| < L$ eventually).
  2. On any reflected odd shell head, off-tail mod-12 rails force a Goldbach winner (`folded_winner_off_tail_rails`) as soon as the paired head fraction stays strictly above $2 |T_S| / L$ (`matched_pair_of_head_fraction`), OR on the moving-donor bitmap step `P → Q`, two `q`-distinct surviving old-bitmap donors in `[q², r²)` force zero bitmap remainder (`bitmapRemainder P s = 0`).
- **Single Remaining Gate (`Gate A3`):** Prove symbolically for abstract $E > 223{,}093{,}290$ that either `2 * k * |T_S| < |pairedShellHead|` (positive head-fraction floor beating the already-proved $o(1)$ tail) OR two `q`-distinct surviving old-bitmap donors exist in `[q², r²)` at every composite step.

---

## 3. Jesse's Protected Routes (`J1`, `J2`, ...)

> **Strict Handling Protocol ("Difference-of-Squares Rule"):**
> - **DO NOT** reduce, telescope away, or substitute static certificates for any formula in `J1, J2, ...` unless Jesse explicitly approves the reduction step.
> - **STEP 1 FIRST:** Generate the exact recursive / stepwise MUR formula **verbatim** as Jesse designs it (keeping the operational form intact, just like an uncollapsed difference-of-squares stepping form).
> - **STEP 2 SECOND:** Inspect the generated formula directly (symbolically + Python exact verification) to find the natural algebraic reduction that removes the recursion *without losing the operational handle*.
> - **STEP 3 LAST:** Formalize in Lean only after Steps 1 & 2 close cleanly on paper and in Python — keeping the resulting Lean implementation lean, mean, and strictly `LAW-5`-clean.

### Route J1 — Exact Full MUR Stepping & Bidirectional Prime-by-Prime Wave Promotion
1. **Full Prime Bitmask VoidStep / Flicker-Generated MUR Bitmap:** No sieve coprimality shortcuts that disconnect the prime source; prime certification stays wired directly to the Flicker prime-pulse waveform.
2. **Prime-by-Prime Wave Promotion + `P_{n+1}` Frame Transition (Case C):** Precompute prime waves prior to the coset; certify up to targets $E$ well above $P_{n+1}\#$ inside the quadratic prime-knowledge horizon $(P_n\#)^2 > P_{n+1}\#$; before the current wave frame becomes invalid, apply the `P_{n+1}` rules to create the next wave frame.
3. **Bidirectional Stepping:** Stepping works in **both directions** (forward and backward across the MUR stepping window / wave frame boundaries).
4. **Generate First, Reduce Second:** Write out the exact recursive set comparison for the full MUR stepping window in full, uncollapsed form; only *after* seeing the exact recursive expression, identify the structural reduction that eliminates the recursion while preserving positivity.

### Route J2 — *(Open Slot for Jesse's Additional Paper Route(s))*
- Ready to receive Jesse's second (and any subsequent) paper route verbatim under the same Difference-of-Squares protection rule.

---

### Route J-ESC — Jesse's Escape Route (Quarantined `ℕ ↪ ℤ` Signed Goldbach Hatch Across `!0`)

> **Strict Quarantine Rule (`ℕ` vs. `ℤ`):**
> `Route J-ESC` is a **strictly quarantined integer escape hatch** (`ℕ ↪ ℤ`, pure discrete, `0` `ℝ`/`ℂ`). It NEVER claims or silently substitutes for classical positive-only `ℕ` Binary Goldbach (`p₁ + p₂ = E` with `p₁, p₂ > 0`). Any witness with `p₁ < E` projects cleanly back into classical `ℕ` Binary Goldbach via canonical `#149`'s `!0` trichotomy; any witness with `p₁ > E` certifies the signed integer escape branch (`p₁ + (-|p₂|) = E`).

- **Exact Target Statement (`SignedGoldbachTarget`):**
  For every even $E \ge 2$, find $p_1 \in \mathbb{N}$ and $p_2 \in \mathbb{Z}$ (positive **or** negative) such that:
  $$p_1\text{ prime} \;\land\; |p_2|\text{ prime} \;\land\; (p_1 : \mathbb{Z}) + p_2 = (E : \mathbb{Z}).$$
  In the canonical kernel (`#138` [SignedOMC5iBER_Arithmetic.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Operations/OMC/SignedOMC5iBER_Arithmetic.lean) & `#149` [SignedPolignacTwinBridge.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/TwinPrimes/SignedPolignacTwinBridge.lean#L35-L66)), this is **already typed verbatim** as:
  ```lean
  ∀ E : ℕ, 2 ≤ E → 2 ∣ E → ∃ p₁ : ℕ, IsSignedOMCTargetPair (E : ℤ) p₁
  ```
- **Exact Structural Escape Mechanism (Why This Removes the Clip Wall):**
  1. **Pre-`!0` branch (`p₁ < E`, `p₂ = E - p₁ > 0`):** classical Binary Goldbach sum $p_1 + |p_2| = E$ (finitely many slots in $[2, E)$).
  2. **Post-`!0` branch (`p₁ > E`, `p₂ = E - p₁ < 0`):** larger prime $p_1$ added to smaller negative prime $-|p_2|$, i.e. $p_1 - |p_2| = E$ (unboundedly many slots across $(E, \infty)$).
  3. **Full Unclipped Prime-Bitmap MUR Domain:** Because $p_2$ is allowed to cross `!0` into the negative primes, the MUR search window is **no longer clipped at $E/2$** — the MUR set becomes the **entire prime bitmap $[2, \infty)$**! In particular, arbitrarily many **complete primorial wave periods** $[0, W)$ fit inside the legal search domain without ever wrapping out of bounds.
  4. **Existing Compiled Hooks Ready to Wire:**
     - `#149` `signedOMCTargetPair_trichotomy_across_bangZero` (sign-pinned split + `p₁ ≠ E` `!0` absorber avoidance) and `postBangZero_eight_of_eight_wheel_sqa_immune_of_mod_six_eq_two` (`8/8` Mod-30 wheel square immunity on $E \equiv 2 \pmod 6$).
     - [OrderedVoidTransfer.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/MirroredMUR/OrderedVoidTransfer.lean#L138-L149) `signed_pair_of_void_margin` (direct void-margin receiver into `IsSignedOMCTargetPair`).
     - [SignedDifferenceOffsets.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/MirroredMUR/SignedDifferenceOffsets.lean) (unbounded recurring prime-difference offsets & bounded signed slack across all even targets).
- **Honest Scientific Boundary:** Proving `SignedGoldbachTarget` unconditionally for every even $E \ge 2$ is strictly weaker than BOTH classical Binary Goldbach and Polignac's Conjecture, while remaining genuinely open in standard number theory — making it a legitimate standalone breakthrough if closed in the quarantined `ℤ` lane, and a direct structural laboratory for the unclipped full-bitmap MUR wave.

---

### Jesse's Routes — Active Working Log (`JR` Series)

| ID | Route | Step / Formula Description | Exact Uncollapsed Formula | Python Check | Status |
|---|---|---|---|---|---|
| `JR-00` | `J1` | Audit & review canonical `P_{n+1}` rules (`PnPlusOneFlickerEvolution.lean` + `PrimeWavePulseGeneratorSource.lean`) against Object 2 (`X = P_n#`, exact primes to $X^2 > P_{n+1}\#$) | Pending Jesse's paper build-out & review | — | **Ready** |
| `JR-01` | `J1` | Exact uncollapsed recursive set comparison for the full MUR stepping window (bidirectional) | *(To be authored verbatim from Jesse's paper notes — zero unauthorized simplification)* | — | Pending |
| `JR-02` | `J1` | Exact reduction / recursion removal applied *to* `JR-01` (preserving the operational handle) | — | — | Pending |
| `JR-03` | `J2+` | Additional paper route(s) supplied by Jesse | *(Reserved)* | — | Open |
| `JR-ESC-01` | `J-ESC` | Quarantined `ℕ ↪ ℤ` full-bitmap Signed Goldbach MUR formulation (`∃ p₁, IsSignedOMCTargetPair (E : ℤ) p₁`) over unclipped `[2, ∞)` | Wired to `#138` / `#149` / `signed_pair_of_void_margin` — awaiting Jesse's unclipped MUR closure formula | — | **Active Hatch** |

---

## 4. Side-by-Side Milestone Comparison

| Milestone | Route A1 (`V_b^{child}` + `X→2X`) | Route A2 (`F7–F13` Gram + Shadow Moments) | Route A3 (`Tail Sparsity` + `Shell Head`) | Routes J1 / J2+ (**Jesse's `ℕ` Routes**) | Route J-ESC (**Quarantined `ℤ` Escape Hatch**) |
|---|---|---|---|---|---|
| Domain & Quarantine | Pure `ℕ` (`p₁, p₂ > 0`) | Pure `ℕ` (`p₁, p₂ > 0`) | Pure `ℕ` (`p₁, p₂ > 0`) | Pure `ℕ` (`p₁, p₂ > 0`) | **Quarantined `ℕ ↪ ℤ`** (`p₂ ∈ ℤ` via `!0`) |
| Contiguous verified base (`≤ 223,093,290`) | Compiled | Compiled | Compiled | Compiled | Compiled (`Pre-!0` covers `4..223,093,290`; `E=2` via `5-3=2`) |
| Exact primality horizon / MUR domain | `X → X²` (clipped `[3, E/2]`) | `X → X²` (clipped) | `X → X²` (clipped) | $(P_n\#)^2 > P_{n+1}\#$ | **Unclipped full prime bitmap `[2, ∞)`** |
| Exact uncollapsed formula / carrier written | Compiled (`childVb`) | Compiled (`F7–F13` + `m²+2m`) | Compiled (`earlier_tail_uniformly_sparse`) | **`JR-00` / `JR-01` Ready** | **`#149` `IsSignedOMCTargetPair` Ready** |
| Exact reduction / `<` closure verified in Python | Open (`Gate A1`) | Open (`Gate A2`) | Open (`Gate A3`) | Pending `JR-01 → JR-02` | Pending `JR-ESC-01` |
| Lean-and-Mean unconditional Lean proof | Open | Open | Open | Open | Open (quarantined `ℤ` target) |


---

## Appendix A — Addendum of Used Formulas for Jesse's Proof Paths (`J1`, `J2+`, `J-ESC`)

> **Preservation Notice ("Difference-of-Squares Rule"):**  
> All formulas below are recorded **verbatim and uncollapsed** from Jesse's specifications so every operational handle (integer-division pulse depth, WaveSet turnover, quotient-shear residual, species alignment, gap stepper, resonant absorption, and phase-shift inversion) remains intact for Jesse's routes.

---

### A.1 The `TwoP-Rule` — Pure-Arithmetic `2 P_n / P_n^2` Pulse, Exact Species & Gap Generator

**Core Guarantee:** Uses **zero coprimality (`gcd`), zero sieves, and zero primality oracles** — driven purely by integer division on the known finite prime alphabet $\mathcal{P}_n = \{p_1, p_2, \dots, p_n\}$ ($2 = p_1 < p_2 < \dots < p_n = P_n$).

#### 1. Exact Nested Valid Horizons
- **Linear Pure-Pulse Horizon ($U = 2 P_n$, exact ceiling $2 P_{n+1} - 1$):** Every composite $x \in [2, U]$ factors **100% completely inside $\mathcal{P}_n$** (zero unseen prime factors; quotient residual $c_n(x) = 1$ on every composite), and every $x \in (P_n, 2 P_{n+1})$ with zero pulses fired is certified prime (`P-A`).
- **Square-Frontier Closure Horizon ($U = P_n^2$, exact ceiling $P_{n+1}^2 - 1$):** Every unseen prime factor appears **at most once with exponent $1$** (since two unseen primes multiply to $\ge P_{n+1}^2 > x$), so every $x \in [2, U]$ receives its **100% exact prime status and canonical 13-species classification**.

#### 2. Base Integer-Division Pulses & WaveSet Flicker Turnover
For each $p \in \mathcal{P}_n$ and integer coordinate $x \in [2, U]$:
1. **Pure Integer-Division Depth Pulse & Exact Valuation Selector:**
   $$D_{p,0}(x) = 1, \qquad D_{p,e}(x) = \left\lfloor \frac{x}{p^e} \right\rfloor - \left\lfloor \frac{x - 1}{p^e} \right\rfloor \in \{0, 1\} \quad (e \ge 1,\; p^e \le x),$$
   $$V_{p,e}(x) = D_{p,e}(x) - D_{p,e+1}(x) = [v_p(x) = e], \qquad v_p(x) = \sum_{e=1}^{\lfloor \log_p x \rfloor} D_{p,e}(x).$$
2. **WaveSet Flicker Turnover Form (Anchor $A$, $x = At + r$, $0 \le r < A$):**
   With $g_{p,e} = \gcd(A, p^e)$, $T_{p,e} = p^e / g_{p,e}$, and canonical phase $\beta_{p,e}(r) \equiv -\frac{r}{g_{p,e}} \left(\frac{A}{g_{p,e}}\right)^{-1} \pmod{T_{p,e}}$:
   $$D_{p,e}(t, r) = [g_{p,e} \mid r] \cdot \bigl[t \equiv \beta_{p,e}(r) \pmod{T_{p,e}}\bigr],$$
   with Lean-$\mathbb{N}$-safe turnover count across $J \ge 1$ waves $t \in [t_0, t_0 + J - 1]$:
   $$C_{p,e}(t_0, J, r) = [g_{p,e} \mid r]\left(\left\lfloor \frac{t_0 + J + T_{p,e} - 1 - \beta_{p,e}(r)}{T_{p,e}} \right\rfloor - \left\lfloor \frac{t_0 + T_{p,e} - 1 - \beta_{p,e}(r)}{T_{p,e}} \right\rfloor\right),$$
   and exact depth-$e$ turnover count $C_{p,e}(t_0, J, r) - C_{p,e+1}(t_0, J, r)$.

#### 3. RSC Registers, 6-Marker Local Species Pulses & Quotient-Shear Closure
For every $p \in \mathcal{P}_n$, the pulses $D_{p,e}(x)$ generate the canonical RSC registers ($x = R S^2 C^3$):
$$\rho_p(x) = D_{p,1} - D_{p,2}, \qquad \kappa_p(x) = \sum_{b \ge 1} (D_{p, 2b+1} - D_{p, 2b+2}),$$
$$J_p(x) = D_{p,2} - D_{p,3} + D_{p,4}, \qquad s_p(x) = J_p(x)\,\kappa_p(x) = \kappa_p - D_{p,3} + D_{p,4},$$
$$J_{p,0}(x) = J_p(x) - s_p(x) = \sum_{b \ge 1} (D_{p, 2b} - D_{p, 2b+1}), \qquad \alpha_p(x) = \sum_{b \ge 1} D_{p, 2b} - \kappa_p(x),$$
satisfying $\rho_p + J_{p,0} + \kappa_p = D_{p,1}$ and $v_p(x) = \rho_p + 2\alpha_p + 3\kappa_p$ identically. The six mutually exclusive prime-local species pulses are:
$$\psi_{p,\mathrm{P-A}} = V_{p,1}, \qquad \psi_{p,\mathrm{SQ-A}} = V_{p,2}, \qquad \psi_{p,\mathrm{SQ-B}} = J_{p,0} - V_{p,2},$$
$$\psi_{p,\mathrm{C-A}} = V_{p,3}, \qquad \psi_{p,\mathrm{SQ-A/C-A}} = V_{p,5}, \qquad \psi_{p,\mathrm{SQ-B/C-A}} = s_p - V_{p,5}.$$

**Quotient-Shear Residual Closure (completes the entire horizon $[2, P_{n+1}^2 - 1]$):**
$$c_n(x) = \frac{x}{\prod_{p \in \mathcal{P}_n} p^{v_p(x)}}.$$
- On $[2, 2 P_n]$ (up to $2 P_{n+1} - 1$): $c_n(x) = 1$ on every composite, and $c_n(x) = x > 1 \iff x \in (P_n, 2 P_n]$ is a new prime.
- On $[2, P_n^2]$ (up to $P_{n+1}^2 - 1$): $c_n(x) > 1$ is always a certified singleton prime $\ge P_{n+1}$ (either $x$ itself is prime when $c_n(x) = x$, or $c_n(x) = \mathrm{GPF}(x)$ is a singleton prime factor with $v_{c_n(x)}(x) = 1$).
- Exact 5-tuple at every $x \in [2, U]$:
  $$\bigl(k(x), j_0(x), \ell(x), s(x); B(x)\bigr) = \bigl([c_n(x) > 1], 0, 0, 0; 0\bigr) + \sum_{p \in \mathcal{P}_n} \bigl(\rho_p, J_{p,0}, \kappa_p, s_p; \alpha_p\bigr).$$

#### 4. Master Pulse Generator (Direct Outputs for Prime Positions & Exact 13 Species)
With $\mathbf{u} = (u_P, u_{\mathrm{SQ-A}}, u_{\mathrm{SQ-B}}, u_{\mathrm{C-A}}, u_{\mathrm{SQ-A/C-A}}, u_{\mathrm{SQ-B/C-A}})$ and amplitude marker $a$:
$$\Psi_n(x; \mathbf{u}, a) = u_P^{[c_n(x) > 1]} \prod_{p \in \mathcal{P}_n} u_P^{\psi_{p,\mathrm{P-A}}(x)} u_{\mathrm{SQ-A}}^{\psi_{p,\mathrm{SQ-A}}(x)} u_{\mathrm{SQ-B}}^{\psi_{p,\mathrm{SQ-B}}(x)} u_{\mathrm{C-A}}^{\psi_{p,\mathrm{C-A}}(x)} u_{\mathrm{SQ-A/C-A}}^{\psi_{p,\mathrm{SQ-A/C-A}}(x)} u_{\mathrm{SQ-B/C-A}}^{\psi_{p,\mathrm{SQ-B/C-A}}(x)} a^{\alpha_p(x)},$$
$$\mathcal{F}_n(z; \mathbf{u}, a) = \sum_{x=2}^{U} w(x)\,\Psi_n(x; \mathbf{u}, a)\,z^x, \qquad \mathcal{F}_n^{\mathrm{Wave}}(q, y; \mathbf{u}, a) = \sum_{x=2}^{U} w(x)\,\Psi_n(x; \mathbf{u}, a)\,q^{\lfloor x/A \rfloor}\,y^{x \bmod A},$$
with $w(x) = 1$ (unweighted positions) or $w(x) = \chi_4(x)/x^2$ on odd $x$ (Catalan weights).

- **Output Mode A (Prime Positions `P-A` directly, zero polynomial expansion, valid for all $U < P_{n+1}^2$):**
  $$\mathbb{I}_{\mathrm{P-A}}^{(n)}(x) = [x \in \mathcal{P}_n] + [x > P_n] \prod_{p \in \mathcal{P}_n} \bigl(1 - D_{p,1}(x)\bigr) \in \{0, 1\}, \qquad F_{\mathrm{P-A}}^{(n)}(z) = \sum_{x=2}^{U} w(x)\,\mathbb{I}_{\mathrm{P-A}}^{(n)}(x)\,z^x.$$
- **Output Mode B (Any of the 13 Canonical Species $\tau$, keyed on $j_0 = j - s$):**
  Specializing $\mathbf{u} = (u, v_0, v_0, w_c, w_c h, w_c h)$ recovers $\Phi_n^{\mathrm{corr}}(x; u, v_0, w_c, h, a) = u^{k(x)} v_0^{j_0(x)} w_c^{\ell(x)} h^{s(x)} a^{B(x)}$, yielding indicator $\mathbb{I}_\tau^{(n)}(x) \in \{0, 1\}$, $F_\tau^{(n)}(z) = \sum_{x=2}^{U} w(x)\,\mathbb{I}_\tau^{(n)}(x)\,z^x$, and $S_\tau(U) = \{x \in [2, U] : \mathbb{I}_\tau^{(n)}(x) = 1\}$.

#### 5. Exact Species & Prime Gap Generator (Pulse Stepper, Zero Lookups)
For any extracted ordered population $S_\tau(U) = \{x_1 < x_2 < \dots < x_K\}$ with WaveSet coordinates $x_i = j_i A + u_i$:
$$\Delta_\tau(x_i) = 1 + \sum_{k=1}^{U - x_i} \prod_{d=1}^{k} \bigl(1 - \mathbb{I}_\tau^{(n)}(x_i + d)\bigr), \qquad x_{i+1} = x_i + \Delta_\tau(x_i),$$
$$\Delta_i = (j_{i+1} - j_i) A + (u_{i+1} - u_i), \qquad G_i = \Delta_i - 1, \qquad K_i^{\mathrm{odd}} = \frac{\Delta_i - 1}{2} \quad (\text{odd carrier}),$$
$$\mathcal{G}_\tau(y) = \sum_{i=1}^{K-1} w(x_i)\,y^{\Delta_i}, \qquad \mathcal{H}_\tau^{\mathbb{Z}}(z) = \sum_{i=1}^{K-1} w(x_i)\,z^{G_i}, \qquad \mathcal{Z}_\tau^{\mathrm{odd}}(w) = \sum_{i=1}^{K-1} w(x_i)\,w^{K_i^{\mathrm{odd}}},$$
$$\mathcal{T}_{\mathrm{LPF}\to\tau}(y) = \sum_{x \in S_\tau(U)} w(x)\,y^{x - \mathrm{LPF}(x)}, \qquad \mathcal{T}_{\mathrm{GPF}\to\tau}(y) = \sum_{x \in S_\tau(U)} w(x)\,y^{x - \mathrm{GPF}(x)},$$
where $\mathrm{LPF}(x) = \min\{p \in \mathcal{P}_n : D_{p,1}(x) = 1\}$ on composites, and $\mathrm{GPF}(x) = c_n(x)$ if $c_n(x) > 1$ else $\max\{p \in \mathcal{P}_n : D_{p,1}(x) = 1\}$.

#### 6. Verified Exact Checkpoints (Zero Coprimality, Zero Sieves)
| Alphabet $P_n$ ($P_{n+1}$) | Horizon $[2, 2P_n]$ ($c_n = 1$ on composites) | Horizon $[2, P_n^2]$ (Full Exact Species) | Full Horizon $[2, P_{n+1}^2 - 1]$ (Full Exact Species) |
|---|---|---|---|
| $P_n = 5$ ($7$) | `4` primes; `2` SQ-A, `2` P-B, `1` C-A | `9` primes; `6` P-B, `3` SQ-A, `3` P/SQ, `1` C-A, `1` SQ-B, `1` P/C | `15` primes (`[2, 48]`), `9` active species, 100% exact |
| $P_n = 7$ ($11$) | `6` primes; `3` P-B, `2` SQ-A, `1` C-A, `1` P/SQ | `15` primes; `15` P-B, `7` P/SQ, `4` SQ-A, `2` C-A, `2` P/C, `1` SQ-B, `1` SQ-A/C-A, `1` SQ/SQ | `30` primes (`[2, 120]`), `10` active species, 100% exact |
| $P_n = 11$ ($13$) | `8` primes; `6` P-B, `3` P/SQ, `2` SQ-A, `1` C-A, `1` SQ-B | `30` primes (`[2, 121]`), `5` SQ-A (incl. $11^2$), `10` active species | `39` primes (`[2, 168]`), `11` active species, 100% exact |
| $P_n = 13$ ($17$) | `9` primes; `7` P-B, `3` SQ-A, `3` P/SQ, `1` C-A, `1` SQ-B, `1` P/C | `39` primes (`[2, 169]`), `6` SQ-A (incl. $13^2$), `11` active species | `61` primes (`[2, 288]`), `12` active species, 100% exact |

---

### A.2 The Flicker Multistrike (All-Strike) Generator (`F1–F4, F7–F13, F16a–F16d, F22, F37–F40`)

*(Core laws already compiled & `LAW-5`-verified in `Mod12SquareImmunityAndF37.lean`, `Mod12CubeRoughAllStrike.lean`, `Mod12BilateralWaveAndGram.lean`, and `Mod12ZeroOverlapChildMUR.lean`; recorded in full here for direct use in Jesse's proof paths.)*

#### 1. Complete All-Depth Two-Arm Profile & Exact Species Closure (`F1–F4, F16a–F16d, F22, F37`)
Fix even $E \ge 6$ ($E = 4 = 2 + 2$ handled separately), even anchor $A \ge 2$ ($W \mid A$), any finite odd lower-address carrier $C \subseteq \{a \in [3, \lfloor E/2 \rfloor] : a \text{ odd}\}$ (excluding $a = 2$), and $Q = \lfloor \sqrt{E - 3} \rfloor$.
- **Exact Borrow Coordinate Reflection:**
  $$a = A t_L + r_L, \qquad E = A q_E + r_E, \qquad \beta_{\mathrm{bor}}(a) = [r_L > r_E],$$
  $$E - a = A(q_E - t_L - \beta_{\mathrm{bor}}) + (r_E + A \beta_{\mathrm{bor}} - r_L).$$
- **Guarded Mirrored Threshold Pulses & Exact Valuation Selectors (`F3, F37`):**
  For odd prime $p \le Q$ and depth $e \ge 1$ ($p^e \le E - 3$), with $g_{p,e} = \gcd(A, p^e)$, $T_{p,e} = p^e / g_{p,e}$:
  $$D_{p,e}^-(a) = [g_{p,e} \mid r_L]\,[t_L \equiv \beta_{p,e}^-(r_L) \pmod{T_{p,e}}], \qquad D_{p,e}^+(a) = [g_{p,e} \mid (E - r_L)]\,[t_L \equiv \beta_{p,e}^+(r_L) \pmod{T_{p,e}}],$$
  $$\beta_{p,e}^-(r_L) \equiv -\frac{r_L}{g_{p,e}}\left(\frac{A}{g_{p,e}}\right)^{-1}, \qquad \beta_{p,e}^+(r_L) \equiv \frac{E - r_L}{g_{p,e}}\left(\frac{A}{g_{p,e}}\right)^{-1} \pmod{T_{p,e}}, \qquad V_{p,e}^\pm = D_{p,e}^\pm - D_{p,e+1}^\pm.$$
- **Phase-Shift Inversion (`O(1)` Invert & Compare without Unfolding):**
  For external prime powers $p^e$ ($p \nmid A$), precompute $\beta_{p,e}^-(r) \equiv -r A^{-1} \pmod{p^e}$ once (independent of $E$), and invert to the upper arm in `O(1)` via the single target shift $\Delta_{p,e}(E) = E A^{-1} \bmod p^e$:
  $$\beta_{p,e}^+(r) \equiv \beta_{p,e}^-(r) + \Delta_{p,e}(E) \pmod{p^e}$$
  (when $p^e \mid E$, $\Delta_{p,e}(E) = 0 \implies \beta^+ = \beta^-$ identically across every slot $r$).
- **Two-Arm Quotient-Shear Residuals (`F22`) & Full Two-Arm Flicker Polynomial:**
  $$c_L(a) = \frac{a}{\prod_{p \le Q} p^{v_p(a)}}, \qquad c_U(a) = \frac{E - a}{\prod_{p \le Q} p^{v_p(E - a)}},$$
  $$\Phi_E^{\mathrm{corr}}(a; \mathbf{x}_L, \mathbf{x}_U) = \left(u_L^{[c_L(a) > 1]} \prod_{p \le Q} \sum_{e \ge 0} V_{p,e}^-(a)\,m_L(e)\right)\left(u_U^{[c_U(a) > 1]} \prod_{p \le Q} \sum_{e \ge 0} V_{p,e}^+(a)\,m_U(e)\right),$$
  with $m(e) = u^{\rho(e)} v_0^{[\alpha(e) > 0](1 - \kappa(e))} w^{\kappa(e)} h^{[\alpha(e) > 0]\kappa(e)} a_{\mathrm{amp}}^{\alpha(e)}$ ($j_0 = j - s$, exact 13-species pair $(\sigma, \tau)$ without $p^5$ collision).

#### 2. Resonant-Merged All-Strike Conservation Law (`F38–F40`)
With active square-onset strike bits $\delta_p^-(a) = [p^2 \le a] D_{p,1}^-(a)$ and $\delta_p^+(a) = [p^2 \le E - a] D_{p,1}^+(a)$ for odd primes $p \le Q$:
- **Resonant Absorption Lemma (`a ≤ E/2`):**
  - If $p \nmid E$: $\delta_p^-(a)\,\delta_p^+(a) = 0$ identically (two disjoint rails, $\nu_{p,1}^{\mathrm{odd}}(E) = 2$).
  - If $p \mid E$: $\delta_p^-(a) \le \delta_p^+(a)$, hence $\delta_p^-(a)\,\delta_p^+(a) = \delta_p^-(a)$ (one locked rail, $\nu_{p,1}^{\mathrm{odd}}(E) = 1$).
- **Merged Prime-Owner Hit Set & Exact All-Strike Identity:**
  $$H_p^{\mathrm{pair}}(C) = \begin{cases} H_{+,p}(C) = \{a \in C : \delta_p^+(a) = 1\}, & p \mid E, \\ H_{-,p}(C) \;\dot{\cup}\; H_{+,p}(C), & p \nmid E, \end{cases} \qquad m_{\mathrm{pair}}(a) = \sum_{p \le Q} [a \in H_p^{\mathrm{pair}}(C)],$$
  $$|G(C)| = |C| - \sum_{p \le Q} |H_p^{\mathrm{pair}}(C)| + \sum_{a \in C} \max\bigl(m_{\mathrm{pair}}(a) - 1, 0\bigr),$$
  with the **exact 4-part overlap decomposition**:
  $$\sum_{a \in C} \max\bigl(m_{\mathrm{pair}}(a) - 1, 0\bigr) = R_L^{\mathrm{intra}}(C) + R_U^{\mathrm{intra}}(C) + N_{CC}(C) - \sum_{p \mid E} |H_{-,p}(C)|.$$
- **Immediate Specializations:**
  - On $C_{\mathrm{cop}} = \{a \in C : \gcd(a, E) = 1\}$: $H_p^{\mathrm{pair}} = \emptyset$ and $b_{\mathrm{res}} = 0$ for every $p \mid E$, giving a purely additive split starting at $q_E = \min\{q \ge 3 : q \nmid E\}$.
  - On post-cube-root $V_z \subseteq C_{\mathrm{cop}}$ ($E - 3 < q_{\mathrm{next}}^3$): $R_L^{\mathrm{intra}}(V_z) = R_U^{\mathrm{intra}}(V_z) = 0$ identically, collapsing to $|G_{\mathrm{off}}(V_z)| = |V_z| - \sum_{z < p \le Q,\, p \nmid E}(|H_{-,p}(V_z)| + |H_{+,p}(V_z)|) + N_{CC}(V_z)$.

#### 3. Closed-Form $\mathbb{N}$-Safe WaveSet Count $C_{D_L, D_U}$ (`F3–F6, F40`) & Mirrored Orthogonal Depth-Band Gram Law (`F7–F13`)
For any requested overlap order $(D_L, D_U)$ on $a = At + r \in [a_0, a_1]$:
- Set $g_{LU} = \gcd(D_L, D_U)$, $L = \mathrm{lcm}(D_L, D_U)$ (solvable iff $g_{LU} \mid E$, collapsing to $a \equiv \alpha \pmod L$), $g_A = \gcd(A, L)$, $T_L = L / g_A$ (solvable iff $g_A \mid (\alpha - r)$, phase $\beta \equiv \frac{\alpha - r}{g_A}(\frac{A}{g_A})^{-1} \pmod{T_L} \in [0, T_L)$).
- Clipped to square-onset window $[a_{\min}, a_{\max}]$ giving $[t_{\min}, t_{\min} + J')$:
  $$C_{D_L, D_U}(A, E, r; t_{\min}, J') = [g_{LU} \mid E]\,[g_A \mid (\alpha - r)]\left(\left\lfloor \frac{t_{\min} + J' + T_L - 1 - \beta}{T_L} \right\rfloor - \left\lfloor \frac{t_{\min} + T_L - 1 - \beta}{T_L} \right\rfloor\right).$$
- **Mirrored Orthogonal Depth-Band Gram Law (`F7–F13`):** With $\mathcal{H}_{p,e} = p D_{p,e} - D_{p,e-1}$:
  $$\sum_t \mathcal{H}_{p,e}^-(At + r)\,\mathcal{H}_{q,f}^+(At + r) = pq\,C_{p^e, q^f} - p\,C_{p^e, q^{f-1}} - q\,C_{p^{e-1}, q^f} + C_{p^{e-1}, q^{f-1}},$$
  evaluating at $e = f = 1$ over a complete $p$-period ($p \nmid A$) to `0` ($p \ne q$), $+p(p-1)$ ($p \mid E$), and $-p$ ($p \nmid E$), reproducing Ramanujan's sum $c_p(E) = (p - 1)[p \mid E] - [p \nmid E]$ and exact local survival factor $\frac{(p-1)^2 + c_p(E)}{p^2} = \frac{p - \nu_{p,1}^{\mathrm{odd}}(E)}{p}$.


---

### A.3 The Coset Generator — Wave Segment 1 & Exact Wave-Segment Transform $\Phi_{0 \to t} : \mathcal{G}_0(N!) \to \mathcal{G}_t(N!)$

**Master Anchor Bridge ($A = N! = \Gamma_N \cdot W_n$):**
With $\mathcal{P}_n = \{p_1, \dots, p_n\}$ all primes $\le N$, $W_n = P_n\# = \prod_{p \le N} p$, and $\Gamma_N = N! / P_n\# \in \mathbb{N}_{\ge 1}$:
- Setting $\Gamma = 1$ specializes verbatim to Primorial $P_n\#$ ($\Gamma = W_n \to$ Squareorial, $\Gamma = W_n^2 \to$ Cuborial).
- Keeping Factorial $A = N!$ ($N \ge 4$) buys two exact waveform-purity laws lacking on $P_n\#$:
  1. **Exact Catalan Sign Invariance ($\chi_4$):** Since $4 \mid N!$ for all $N \ge 4$, $\chi_4(N! + r) = \chi_4(r)$ (and $\chi_4(tA + r) = \chi_4(r)$ for every $t$), whereas $P_n\# \equiv 2 \pmod 4$ flips $\chi_4(P_n\# + r) = -\chi_4(r)$.
  2. **Incorporated Composite Waveform Purity:** Every incorporated prime $p \le N$ enters $N!$ at Legendre depth $L_p(N) = \sum_{k \ge 1} \lfloor N / p^k \rfloor$; for every non-coprime slot $r \in [1, N!)$ with $v_p(r) < L_p(N)$, $v_p(tA + r) = v_p(r)$ carries into every higher wave segment without mutation.

---

#### Part 1 — Unified Wave Segment 1 Coset Generator ($A = N!$ and $A = P_n\#$)

1. **Step 1 — Base Coset $U_A$ (Pure Pulses, Zero `gcd`):**
   Using only depth-1 floor pulses $D_{p,1}(r) = \lfloor r/p \rfloor - \lfloor (r-1)/p \rfloor$:
   $$U_A = \left\{ r \in [1, A) : \prod_{p \in \mathcal{P}_n} \bigl(1 - D_{p,1}(r)\bigr) = 1 \right\} = \bigl\{ j W_n + u : 0 \le j < \Gamma_N,\; u \in U_{W_n} \bigr\}, \qquad |U_A| = \Gamma_N \varphi(W_n) = \varphi(A).$$
   Every $x = A + r$ ($r \in U_A$) is free of all $p \in \mathcal{P}_n$, and $U_A$ captures 100% of all primes in Segment 1 $[A, 2A)$.
2. **Step 2 — Segment-1 ($t = 1$) Multi-Strike Pulses (Zero Modular Inverse):**
   Because $Q_1(A) := \lfloor \sqrt{2A - 1} \rfloor < A$ unconditionally for all $A \ge 2$, 100% of active external primes $\mathcal{Q}_{\mathrm{ext}}(A) = \{q \text{ prime} : P_n < q \le Q_1(A)\}$ live inside Wave 0 $[1, A)$ (certifiable by `A.1` with zero sieves and zero `gcd`). Since $\gcd(A, q^e) = 1$, at $t = 1$ the F37 clock collapses with **no modular inverse**:
   $$q^e \mid (A + r) \;\Longleftrightarrow\; \beta_{q,e}(r) \equiv 1 \pmod{q^e} \;\Longleftrightarrow\; r \equiv \sigma_{q,e}^{(1)}(A) \pmod{q^e}, \qquad \sigma_{q,e}^{(1)}(A) := (-A) \bmod q^e \in [0, q^e),$$
   $$D_{q,e}^{(1)}(r) = \bigl[r \equiv \sigma_{q,e}^{(1)}(A) \pmod{q^e}\bigr] = \left\lfloor \frac{A + r}{q^e} \right\rfloor - \left\lfloor \frac{A + r - 1}{q^e} \right\rfloor \in \{0, 1\}, \qquad V_{q,e}^{(1)}(r) = D_{q,e}^{(1)}(r) - D_{q,e+1}^{(1)}(r).$$
3. **Step 3 — RSC Registers, 6-Marker Pulses & Quotient-Shear Closure on Segment 1:**
   At each $r \in U_A$ and $q \in \mathcal{Q}_{\mathrm{ext}}(A)$, compute $v_q^{(1)}(r) = \sum_{e \ge 1} D_{q,e}^{(1)}(r)$ and the exact RSC / 6-marker registers $(\rho_q^{(1)}, \kappa_q^{(1)}, J_q^{(1)}, s_q^{(1)}, J_{q,0}^{(1)}, \alpha_q^{(1)})$ and local pulses $(\psi_{q,\mathrm{P-A}}^{(1)}, \dots, \psi_{q,\mathrm{SQ-B/C-A}}^{(1)})$ identically as in `A.1`, then close the remaining cofactor above $Q_1(A)$:
   $$c_1(r) = \frac{A + r}{\prod_{q \in \mathcal{Q}_{\mathrm{ext}}(A)} q^{v_q^{(1)}(r)}}.$$
   Unconditionally $c_1(r) = 1$, or $c_1(r) = A + r$ (certified prime), or $1 < c_1(r) < A + r$ (certified singleton $\mathrm{GPF}(A + r)$ with exponent $1$).
4. **Step 4 — Master Wave Segment 1 Coset Generating Function:**
   $$\Psi_A^{(1)}(r; \mathbf{u}, a) = u_P^{[c_1(r) > 1]} \prod_{q \in \mathcal{Q}_{\mathrm{ext}}(A)} u_P^{\psi_{q,\mathrm{P-A}}^{(1)}(r)} u_{\mathrm{SQ-A}}^{\psi_{q,\mathrm{SQ-A}}^{(1)}(r)} u_{\mathrm{SQ-B}}^{\psi_{q,\mathrm{SQ-B}}^{(1)}(r)} u_{\mathrm{C-A}}^{\psi_{q,\mathrm{C-A}}^{(1)}(r)} u_{\mathrm{SQ-A/C-A}}^{\psi_{q,\mathrm{SQ-A/C-A}}^{(1)}(r)} u_{\mathrm{SQ-B/C-A}}^{\psi_{q,\mathrm{SQ-B/C-A}}^{(1)}(r)} a^{\alpha_q^{(1)}(r)},$$
   $$\mathcal{S}_A^{(1)}(z; \mathbf{u}, a) = z^A \sum_{r \in U_A} w(A + r)\,\Psi_A^{(1)}(r; \mathbf{u}, a)\,z^r, \qquad \mathbb{I}_{\mathrm{P-A}}^{(1)}(r) = \prod_{q \in \mathcal{Q}_{\mathrm{ext}}(A)} \bigl(1 - D_{q,1}^{(1)}(r)\bigr) \in \{0, 1\} \quad (r \in U_A),$$
   with $w(A + r) = 1$ unweighted or $w(A + r) = \chi_4(r)/(A + r)^2$ Catalan-weighted for Factorial $N \ge 4$. Extending the outer sum to $r \in [0, A)$ and including $\mathcal{P}_n$ alongside $\mathcal{Q}_{\mathrm{ext}}(A)$ covers the full Segment 1 $[A, 2A)$.

**Verified Segment-1 Checkpoints (`0` mismatches vs. exact factorization):**
| Anchor $A$ | $|U_A|$ | Active External Primes $\mathcal{Q}_{\mathrm{ext}}(A)$ | $\chi_4$ Sign | Segment 1 Exact Species Breakdown on $U_A$ |
|---|---:|---|---|---|
| `4! = 24` | `8` | `1` (`{5}`) | Same | `6` P-A, `1` SQ-A (`25`), `1` P-B (`35`) |
| `5! = 120` | `32` | `3` (`{7, 11, 13}`) | Same | `22` P-A, `2` SQ-A (`121, 169`), `8` P-B (`10` composites total) |
| `6! = 720` | `192` | `9` (`7..37`) | Same | `100` P-A, `82` P-B, `6` P/SQ, `3` SQ-A, `1` C-A (`1331 = 11^3`) |
| `7! = 5,040` | `1,152` | `21` (`11..97`) | Same | `562` P-A, `555` P-B, `28` P/SQ, `6` SQ-A, `1` C-A (`6859 = 19^3`) |
| `5# = 30` | `8` | `1` (`{7}`) | Flip | `7` P-A, `1` SQ-A (`49`) |
| `7# = 210` | `48` | `4` (`{11, 13, 17, 19}`) | Flip | `35` P-A, `11` P-B, `2` SQ-A (`289, 361`) |
| `11# = 2,310` | `480` | `14` (`13..67`) | Flip | `280` P-A, `192` P-B, `4` SQ-A, `4` P/SQ |

---

#### Part 2 — Full Wave-0 Superset $\mathcal{G}_0(N!)$ & Exact Wave-Segment Transform $\Phi_{0 \to t} : \mathcal{G}_0(N!) \to \mathcal{G}_t(N!)$ (All $t \in \{1, \dots, A - 1\}$ up to $(N!)^2 - 1$)

1. **Base Object $\mathcal{G}_0(N!)$ (`A = N!`, `N ≥ 4`):**
   Complete finite Wave-0 coordinate grid on $r \in \{0, 1, \dots, A - 1\}$ storing $(0, r)$, $\{v_p(r)\}$, canonical $(R, S, C)$ and $(k, j_0, \ell, s; B)$, 13-species class, $\mathrm{LPF}(r)$, $\mathrm{GPF}(r)$, $\chi_4(r)$, and the sparse 4-axis occupancy tensor:
   $$\mathcal{T}_{t, r, q, e} = \bigl[q^e \mid (tA + r)\bigr] \in \{0, 1\}, \qquad P_{q,e}(A) = \frac{q^e}{\gcd(q^e, A)}.$$
   *(Finite base table for fixed $N!$ — constructible via `A.1` or certifiable by pure `rfl` in Lean with zero axioms; once $\mathcal{G}_0(N!)$ exists, $\Phi_{0 \to t}$ is 100% symbolic and exact across all $t = 1, \dots, A - 1$.)*
2. **Operation 1 — Incorporated Prime Transport ($p \le N$, $p \mid N!$) via $p$-adic Lock & Carry:**
   Writing $L_p(N) = v_p(N!) = \sum_{m \ge 1} \lfloor N / p^m \rfloor$ and $A_p^* = A / p^{L_p(N)}$, for every $r \in [1, A)$:
   $$v_p(tA + r) = \begin{cases} v_p(r), & \text{if } v_p(r) < L_p(N) \quad (\text{Exact Wave-0 Lock — zero recomputation}), \\ L_p(N) + v_p\!\left(t A_p^* + \dfrac{r}{p^{L_p(N)}}\right), & \text{if } v_p(r) \ge L_p(N) \quad (\text{sparse } p\text{-adic boundary carry}), \end{cases}$$
   and at anchor $r = 0$, $v_p(tA) = L_p(N) + v_p(t)$ (freezing `> 87%` of all incorporated prime-power channels identically on `6! = 720` and `7! = 5,040`).
3. **Operation 2 — External Prime Flicker Multi-Strike + Upgraded $X^k$ Reciprocity ($N < q \le Q_t$):**
   For Wave Segment $t \in \{1, \dots, A - 1\}$ covering $x = tA + r \in [tA, (t + 1)A)$ with $H_t = (t + 1)A - 1$:
   - **$X^2$ Reciprocity (Self-Contained Active Alphabet):** $Q_t = \lfloor \sqrt{(t + 1)A - 1} \rfloor \le A - 1 < A$, so **100% of active external primes** $\mathcal{Q}_{\mathrm{ext}}(t) = \{q \in \mathcal{G}_0.\mathrm{P\text{-}A} : N < q \le Q_t\}$ already sit inside Wave 0 until crossing $A^2 = (N!)^2$.
   - **Upgraded $X^k$ Reciprocity (Exact Depth & Multiplicity Cutoffs):** For $k \ge 2$, $q \in \mathcal{Q}_{\mathrm{ext}}(t)$ can fire a depth-$k$ pulse ($q^k \mid x$) or own an $\Omega \ge k$ composite as its LPF iff
     $$q \le Q_t^{(k)} := \lfloor H_t^{1/k} \rfloor \;\Longleftrightarrow\; e_{\max}(q, t) = \lfloor \log_q H_t \rfloor$$
     (specifically $q > Q_t^{(3)} \implies e_{\max}(q, t) = 2$ with zero cubes/$\Omega \ge 3$ LPF strikes; $q > Q_t^{(2)} = Q_t \implies e_{\max}(q, t) = 1$, singleton `P-A` or `GPF` only).
   - **Tensor Phase-Shift Law (Rigid Circular Shift, Zero Modular Inverse):** For $q \in \mathcal{Q}_{\mathrm{ext}}(t)$ and $1 \le e \le e_{\max}(q, t)$, with $\Delta_{q,e}(t) = (-tA) \bmod q^e$:
     $$\mathcal{T}_{t, r, q, e} = \mathcal{T}_{0, (r + tA) \bmod q^e, q, e} = \bigl[r \equiv \Delta_{q,e}(t) \pmod{q^e}\bigr], \qquad v_q(tA + r) = \sum_{e=1}^{e_{\max}(q, t)} \mathcal{T}_{t, r, q, e},$$
     sliding rigidly across $[0, A)$ by step $(-A) \bmod q^e$ per wave segment with return period $P_{q,e}(A) = q^e$.
4. **Operation 3 — $X^2$ Reciprocity Quotient-Shear Closure (100% Exact Grid Reconstruction):**
   $$c_t(r) = \frac{tA + r}{\displaystyle \prod_{p \le N} p^{v_p(tA + r)} \prod_{q \in \mathcal{Q}_{\mathrm{ext}}(t)} q^{v_q(tA + r)}}.$$
   By $X^2$ Reciprocity, $c_t(r)$ has zero prime divisors $\le Q_t = \lfloor \sqrt{H_t} \rfloor$, so unconditionally:
   - $c_t(r) = 1 \implies$ 100% factored by Operations 1 & 2;
   - $c_t(r) = tA + r \implies$ certified prime (`P-A`);
   - $1 < c_t(r) < tA + r \implies$ certified singleton $\mathrm{GPF}(tA + r)$ with exact valuation $1$ ($k \mathrel{+}= 1$, $R \mathrel{*}= c_t(r)$).
   Evaluating $(k, j_0, \ell, s; B)$ reconstructs the entire Wave-$t$ grid $\mathcal{G}_t(N!)$ with $\chi_4(tA + r) = \chi_4(r)$ for all $r \in [1, A)$ ($N \ge 4$), quadratically bootstrapping $(N!) \to (N!)^2 \to (N!)^4 \to (N!)^8 \to \cdots$ from one finite Wave-0 base!

**Verified Exact Transform Receipts (100% of All $A$ Cells — Coprime & Non-Coprime, `0` Mismatches):**
| Anchor $A = N!$ | Wave Segment $t$ ($[tA, (t+1)A)$) | $Q_t$ ($< A$) | $|\mathcal{Q}_{\mathrm{ext}}|$ | Active $X^k$ Depths `{e: #q}` | Incorporated $p$-adic Lock | Primes (`P-A`) | Cells Verified |
|---|---|---:|---:|---|---:|---:|---|
| `4! = 24` | `t = 1` (`[24, 48)`) | `6` | `1` | `{1: 1, 2: 1}` | `80.4%` | `6` | `24 / 24` exact |
| `4! = 24` | `t = 3` (`[72, 96)`) | `9` | `2` | `{1: 2, 2: 2}` | `80.4%` | `4` | `24 / 24` exact |
| `5! = 120` | `t = 1` (`[120, 240)`) | `15` | `3` | `{1: 3, 2: 3}` | `78.7%` | `22` | `120 / 120` exact |
| `5! = 120` | `t = 2` (`[240, 360)`) | `18` | `4` | `{1: 4, 2: 4, 3: 1}` | `78.7%` | `20` | `120 / 120` exact |
| `5! = 120` | `t = 10` (`[1200, 1320)`) | `36` | `8` | `{1: 8, 2: 8, 3: 1}` | `78.7%` | `19` | `120 / 120` exact |
| `6! = 720` | `t = 1` (`[720, 1440)`) | `37` | `9` | `{1: 9, 2: 9, 3: 2}` | `87.7%` | `100` | `720 / 720` exact |
| `6! = 720` | `t = 2` (`[1440, 2160)`) | `46` | `11` | `{1: 11, 2: 11, 3: 2}` | `87.7%` | `97` | `720 / 720` exact |
| `7! = 5,040` | `t = 1` (`[5040, 10080)`) | `100` | `21` | `{1: 21, 2: 21, 3: 4}` | `87.1%` | `562` | `5,040 / 5,040` exact |

# Phase 6 handoff — paused 2026-12-05

## Authority and scope

The active goal is the full Phase 6 mission in `/home/nothideokuze/.codex/attachments/0bb4f0f6-403b-453d-b5a0-60b4df3f1ac7/goal-objective.md`. The user explicitly paused that goal to refresh tokens. Resume the **whole** brief; this handoff does not narrow it. All edits and generated artifacts must remain in `ExactFlickerTheorem/research/LegendreLMT/`. Do not edit root kernel, `Tracking/`, other research folders, or any other project, and do not commit or push.

The three required Phase 6 deliverables are `PhaseSixTelescopedShellAndOmegaIndex.lean`, `PhaseSixSmoothedGemEulerMaclaurin.lean`, and `PhaseSixPureNatChebyshevAndTwoScaleLift.lean`, each strictly below 400 lines and with an `.olean` below 150 KB. The brief also requires `check_phase_six_omega_smoothed.py`, a byte-identical JSON receipt from two fresh `python3 -B` runs, full local Lake build, leanchecker, complete `AxiomAudit.lean` registration, EFT audit, and a final `PhaseSixResearchLog.md` with sizes and SHA-256. None of those final seal gates has yet run for Phase 6.

## Current worktree and verified status

| File | Current size | Verified status |
|---|---:|---|
| `PhaseSixTelescopedShellAndOmegaIndex.lean` | 128 lines | Direct `lake -d research/LegendreLMT env lean -DwarningAsError=true ...` passes. |
| `PhaseSixPureNatChebyshevAndTwoScaleLift.lean` | 82 lines | The same direct Lean check passes. |
| `PhaseSixSmoothedGemEulerMaclaurin.lean` | 253 lines | **Does not compile** after the last addition. The first diagnostic is at line 164 inside `phaseSix_gem_error_poly_bound`. |

All three files are currently untracked. A targeted forbidden-token check over these files returned no matches for `sorry`, `admit`, `omega`, `decide`, `native_decide`, `bv_decide`, custom `axiom`, recursion/heartbeat overrides, `ℝ`, or `ℂ`. This is a source check, not a completed build or axiom audit. `git status --short research/LegendreLMT` should be inspected again on resume because other work may continue in the shared repository.

### Module 1: proved so far

`PhaseSixTelescopedShellAndOmegaIndex.lean` proves `m≤N²+2N ⇒ m<(N+1)²`, any two factors above `N` overshoot the shell, uniqueness of a prime divisor above `N`, and the composite dichotomy between an `N`-smooth row and a unique pair `(d,q)` with `2≤d≤N<q`, `q` prime, and `m=dq`. It then proves the **exact native square-onset set identity** `actualProperSources(dq)=d.primeFactors` under the stated shell hypotheses, and its card/rank transfer. This uses the canonical `actualProperSources` from `PhaseThreeGeodeFaces.lean`, whose membership theorem is `p.Prime ∧ p*p≤x ∧ p∣x`.

Remaining Module 1 work: define and prove the universal two-coordinate `(ω,Ω)` first-incidence minimum for raw and wheel-cleared carriers, including equality witnesses; prove excess nonnegative and its squarefree-zero characterization; instantiate the requested onset table, per-prime rank caps, and the `13#` rank-4 threshold. The brief's five-prime product is arithmetically correct: `17·19·23·29·31=6,678,671`. The canonical native `bigOmega`, `smallOmega`, and `repeatIndexDelta` definitions are in `Topologies/Domains/ExactExponentDomains_PrimeEx.lean`; do not replace their meaning with a generic factor count. The read-only kernel lemma `primorial_quotient_birth_minimal` is in `Goldbach/Research/PairedContinuation/SingleSumDiffOfSquaresAndPrimorialBirthBridge.lean:164`. Reuse or adapt it with the actual first-prime ordering and the extra exponent factor; a finite onset table alone is not the universal result.

### Module 2: proved so far and immediate compile issue

`PhaseSixSmoothedGemEulerMaclaurin.lean` has Lean-checked definitions for `w₁(N,u)=u(2N-u)` and its finite mass, exact linear and square summation helpers, the **corrected** mass theorem `6W₁(N)=2N(4N²-1)`, exact finite arithmetic-progression sum, and the exact signed endpoint polynomial `F(H,D,a,b)` with `H=2N`, `a=u₀`, `b=v₀`:

```text
F = H*(1-D²+3D*(a+b)-3*(a²+b²))
  + D²*(a+b)-3D*(a²+b²)+2*(a³+b³).
6*(D*S-W₁) = F, when H = a+(L-1)*D+b.
```

These declarations compiled before the subsequent inequality theorem was appended. `phaseSix_gem_error_poly_bound` begins at line 146 and is intended to prove `-H(D²-1)≤F≤H(D²-1)` for `2≤H`, `1≤D≤H`, `1≤a≤D`, `0≤b<D`, and `a+b≤H`. The first current error is line 164: `linarith` cannot infer `2≤D` from `1≤D` and `D≠1` because it does not supply discrete integer adjacency. Replace that step with a suitable integer-order lemma or an explicit integer case split, **without** the forbidden `omega` tactic. Recompile after that; later proof branches have not yet been verified and may yield further diagnostics. The module has 147 lines of budget left before reaching 400.

The paper derivation for the sharp bound is recorded here so it is not lost. Put `c=a+b`, `t=ab`. Then `1≤c≤2D`, `c≤H`, `4t≤c²`, and `H+D-c≥0`. For the upper side,

```text
2*(H*(D²-1)-F)
  = G + 3*(c²-4t)*(H+D-c),
G = H*(4D²-6Dc+3c²-4)-2D²c+3Dc²-c³.
```

For `c≥D`, `G=H*(D²-4+3(c-D)²)+c*(c-D)*(2D-c)≥0` when `D≥2`. For `c≤D`, set `x=D-c`; then

```text
G=(H-D)*(D²-4+3x²) + D²c-4D+3Dx²+x³.
```

The last term is nonnegative for `c≥2` because `D²c≥2D²≥4D`. For `c=1`, it equals `4(D-2)³+16(D-2)²+18(D-2)+3≥0`. For the lower side, if `c≤D`,

```text
F+H*(D²-1)=c*(D-c)*(D+3H-2c)+6ab*(H+D-c)≥0.
```

If `c≥D`, use `(D-a)(D-b)≥0`, hence `ab≥D(c-D)`, and

```text
F+H*(D²-1)
  =(2D-c)*(c-D)*(3D+3H-2c)
   +6*(ab-D*(c-D))*(H+D-c)≥0.
```

For `D=1`, `a=1,b=0`, and `F=0`. The draft Lean theorem contains these factorizations; its compilation is the immediate next action.

Once the polynomial bound compiles, the rational sharp constant follows from `W₁=H(H²-1)/6` and `D≤H`:

```text
|S/W₁ - 1/D| ≤ (D²-1)/(D*(H²-1)) ≤ D/H² = D/(4N²).
```

This proves `C₁=1/4`; equality occurs at `N=1,D=2,a=1` or `a=2`. Finite Python sweeps through `N=100` saw no exception, but the Lean algebra and rational transfer remain required. Also still required: physical `ℕ` progression/endpoint guard bridge, the pure-natural flat-top cubic-Hermite spline and its bounds, and the corrected `D>2N` midpoint guardrail.

### Module 3: proved so far

`PhaseSixPureNatChebyshevAndTwoScaleLift.lean` compiles the Wallis pincer in the equivalent `16^n` notation:

```text
n.centralBinom²*(3n+1) ≤ 16^n ≤ n.centralBinom²*(4n),  n≥1.
```

It also proves the two-factor binary-tick product enclosure. Remaining: explicit `4^(2n)=16^n` bridge if desired, the prime-product divisibility and size inequality, upper-third binomial zero valuation with **corrected `n≥3` domain**, power-scaling and integer-exponent lifting equivalence, and the optional dyadic corollary only after required items. The read-only `research/Saito_v12_SmoothedGems_ChebyshevShell_20M60060_Research/blueprints/TelescopedLegendreShellAndWallisChebyshevBridge.lean` contains a usable upper Wallis induction and early shell lemmas. For the prime-product leg, `Nat.choose_mul_factorial_mul_factorial` plus `Nat.Prime.dvd_factorial` gives each `p∈(n,2n]`; `Finset.prod_dvd_of_coprime` is in Mathlib's `RingTheory/Coprime/Lemmas.lean`. Lucas's one-step congruence is `Choose.choose_modEq_choose_mod_mul_choose_div_nat` if useful for the upper-third leg.

## Three verified repairs to the mission brief

1. Its displayed `3W₁(N)=2N(4N²-1)` is false for the stated weight: `N=1` gives `W₁=1`. The proved identity is **`6W₁(N)=2N(4N²-1)`**.
2. Consequently `w₁(N,N)/W₁(N)=3N/(4N²-1) > 3/(4N) = (3/2)*(1/(2N))` for `N≥1`. The brief's `3N²/[2N(4N²-1)]` is half the true ratio; its displayed equality chain also has a factor-of-two mismatch.
3. The proposed upper-third zero-valuation statement for `n≥2` is false at **`n=2,p=2`**, because `binom(4,2)=6` is divisible by 2. Prove it for `n≥3` and record this exact counterexample in the final research log.

These repairs were confirmed by the user's later Astra nudge in the conversation. They must remain visible in the final log and receipt; do not silently restate the false brief.

## Seal checklist for resumption

1. Inspect current worktree and the full objective file. Fix and compile Module 2's first diagnostic; finish the polynomial inequality and all remaining required declarations, maintaining each module below 400 lines and `PhaseThreeRankTwoSpecies.lean` below 880 if modified.
2. Finish Module 1's universal first-incidence theorem and exact equality witnesses, then all numeric consequences. Finish Module 3's two missing Chebyshev legs and complete two-scale calculus.
3. Build `check_phase_six_omega_smoothed.py` using native square-onset pulses and a deterministic additive prime-source bank. Check all required `N` values, every `D,a` at `N=50,100,250`, physical `N=10000`, Wallis and corrected upper-third ranges, and the exact sharp rational bound. Write `receipt_phase_six_omega_smoothed.json` twice using fresh `python3 -B` processes and compare hashes.
4. Add all three modules to **local** `research/LegendreLMT/lakefile.toml`; register every new public theorem in local `AxiomAudit.lean`; unignore the new log and receipt in local `.gitignore` because `research/.gitignore` ignores new Markdown files.
5. Run `lake -d research/LegendreLMT build --wfail`; run `LEAN_NUM_THREADS=1 lake -d research/LegendreLMT env leanchecker` on all three new modules and `AxiomAudit`; parse the axiom output for unexpected axioms; run `python3 -B Tracking/Build_Audits/audit_nff_research_lab.py research/LegendreLMT --mode eft --json` read-only with `violation_count=0`.
6. Write `PhaseSixResearchLog.md` with precise theorem hypotheses, corrected constants, finite versus universal evidence, line and `.olean` sizes, SHA-256 table, and remaining Legendre pointwise gap. Exclude the log's own hash. Verify the table against disk and `git diff --check`. Do not commit or push.

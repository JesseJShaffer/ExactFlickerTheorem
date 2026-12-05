# Legendre shell margin research log

The target is a prime on every prescribed physical shell \(N^2<x<(N+1)^2\). The existing Lean receiver uses the stronger net inequality \(D_{\rm true}(N)+Q_N<T_N\). The latest asymptotic paper bounds place a shell with positive net margin in every sufficiently large \([X,\lfloor1.064X\rfloor)\), and a shell with a prime in every sufficiently large \([X,\lfloor1.034X\rfloor)\). The direct factorial projection reduces the plain single-shell target to a bound on the late signed Flicker sum. The uniform bound remains open. [Kernel receiver](../../Goldbach/Research/PairedContinuation/SelbergLambdaSquaredAndReversePlacementBridge.lean) · [Phase 2 wave and block proofs](PhaseTwoWaves.md)

## Phase 2 research log, 2026-12-04

| Track | Result | Evidence |
|---|---|---|
| Proper strike and incomplete cofactor | A square-onset Flicker pulse returns its exact FTDM cofactor. A second proper strike on the remainder, with a positive square remainder, identifies the distinct triprime case. For the ordered first two sources there is at most one odd terminal candidate. | [Lean declarations](PhaseTwoSpecies.lean) · [Pair, root and cutoff proofs](PhaseTwoSpecies.md) |
| Pair bound and cube cutoff | A cross-slice power saving holds on the sector with second source at most \(N^{11/20}\). The whole-debit cap remains \(8.70N\). The true \(U\)-based cube cutoff gives an exact survivor cardinality of prime plus semiprime rows, including both cofactor bands. | [Paper comparison and obstruction](PhaseTwoSpecies.md) · [Five-shell replay](receipt_phase_two_shells.json) |
| Divisor moment and second tail | The unitary-divisor polynomial counts exactly \(24F_N\) on the original head-clear carrier. On the late carrier the head-clear rows with nonunit cofactors are all semiprimes. The complementary head-hit tail and the Gaussian split/inert projection both recover the same signed sum when recombined. | [Moment and late factor theorems](PhaseTwoSpecies.lean) · [Signed projection](PhaseTwoWaves.md) |
| Full waves and rational geometry | Rational Abel summation controls the deterministic drift. Exact discrete fluctuations, clipping and all observed signed coordinates are carried through the rational Lemniscate and the canonical four-quadrant seam. | [Abel and geometry](PhaseTwoGeometry.lean) · [Smooth derivative](PhaseTwoSmooth.lean) |
| Crest and scale | The 128-divisor Bareiss bank gives ratios \(1.064\) for the stronger net margin and \(1.034\) for the prime count. The current 840-slot envelope has an invariant interval that blocks a \(1.05\) net certificate by further iteration. The sampled factorial and Perfect Frame normalizations give increases as well as decreases. | [Block proof, invariant and scale](PhaseTwoWaves.md) · [Rational crest receipt](receipt_bareiss_crests.json) |

The 17-primorial solve used a 12-by-12 integer system and about 11 ms in one local timing, excluding the verification raster and envelope iterations. The same exact two Phase 2 receipts were reproduced byte for byte in fresh interpreters. The five earlier receipt programs also reproduced their saved results. The hypotheses for the discrete and smooth theorems are checked by Lean. The asymptotic estimates and limitations are documented in the paper notes.

## Research log, 2026-12-04

| Question | Result | Evidence |
|---|---|---|
| What does the physical cofactor debit count? | \(T-D_{\rm true}-Q=P-R-2F-Q\). Every repeated noncube has at most two predicted addresses for its smaller prime, giving \(R\le2\lfloor\sqrt[3]U\rfloor\) pointwise for \(N\ge4\). | [ShellMargin.lean](ShellMargin.lean) |
| What changes on the inverse Flicker cardinal spine? | On a fixed address the inclusive source register only acquires \(k+1\) if it is prime and divides the address. The mark retains the prime, exponent, local species and RSC components. The binary shadow is its proper-divisor projection. On the shell with index \(M\ge3\), the previous cutoff \(M-1\) leaves exactly the primes and a single extra address \(M(M+2)\) when \(M,M+2\) are both prime. | [ShadowStep.lean](ShadowStep.lean) |
| How much of the signed cofactor wave cancels on one shell? | The difference of endpoint heights bounds every clipped source. A selected charged incidence pairs with a negative incidence at another physical address. All but \(o(N/\log N)\) charged incidences match per shell in the period-30 bank. The remaining log weight of charged marks is \(o(N)\), with a weighted version for the two wider banks. | [Discrete lemmas](CofactorPhase.lean) · [Asymptotic proof](FactorialPhase.md) |
| Can a wider balanced factorial crest improve the block guarantee? | First corrections at 6, 10 and 13 for periods 30, 210 and 2310. Signed prefix bounds give positive block margins at shell-index ratios 1.16, 1.11 and 1.09 respectively. These inequalities use the earlier factorial-derived reciprocal-prime estimate and elementary factorial prefix bounds. | [Original block proof](BlockEstimate.md) · [Wider crests](WiderCrests.md) |
| Does the arithmetic replay preserve placement? | Reconstructed native exact source depths, terminal cofactor, LPF order and RSC components. Reproduced historical \(T,D_{\rm true},Q\) at 4000, 14400 and 48925. Verified full factorial phase by positive rational products on 255 period-30 shells and four additional checks per bank in the wider comparison. Evaluated exact centered Cardano coordinates for each charged triple. | [Shell receipt](receipt_margin.json) · [Crest receipt](receipt_crests.json) |
| Can varying the anchor supply explicit witnesses? | Both positive K-orial expansions hold for arbitrary degree. The Newtonian threshold sum recovers exact depth and its K-orial segment valuation. Signed Cardano stepping locates the blocks 25 and 23 from the \(3^3\) anchor in the RSC polynomial for 575. A separate physical square-cutoff certificate gives \(541=2^9+29\) on shell 23. | [Derivation and scope](NewtonianCardano.md) · [Rung expansions](KorialRadixWitness.lean) · [Witness receipt](receipt_witness.json) |
| Does quotient shear preserve factor placement through the horizon? | The common square cutoff recovers the unit or the unique terminal prime. The all-\(k\) rule bounds residual multiplicity and every prime depth. Every sixth Newtonian pulse builds \(T\) for \(T^6D=x\), with all depths of \(D\) at most five. Below the sixth horizon the residual already has zero sixth-rung count. | [Residual and centered quotient](DoubleLargeCofactor.lean) · [Sixth-rung readout](NewtonianCardanoWitness.lean) |
| Can first strike and root incompleteness reconstruct the debit? | On a singleton first-owner row the remaining cofactor has at most two prime factors. A first strike at its own square cutoff together with incomplete square root forces distinct factors. The signed cubic band replays \(R,F,Q\) on shells 23, 394 and 1000. The factor-list identity groups all longer products into exact cubic blocks. | [Formal rules](DoubleLargeCofactor.lean) · [Reciprocal shell receipt](receipt_reciprocal_shell.json) |
| How much do two large prime factors contribute? | With the factorial cutoff \(Y\), the ordered pair count is \(O(N(1+\log h)^2/(\log N)^2+N^{99/100})=o(N/\log N)\) on each shell. The proof uses a rational block bound on exact quotient floors, followed by the kernel's two-axis squared-divisor majorant. | [Paper proof](TwoLargeSources.md) |
| What do exact variational crests and longer prefixes buy? | A rational period-30030 minimum-energy crest gives the 1.08 block bound with margin at least \(0.02551144\) in the block normalization. The replay splits signed weights physically at \(q=N\) and \(q=N^{9/8}\). The growing Dirichlet inverse has explicit absolute growth bounds. The clipped opposite-rail bound loses its slack on several shells for \(K=30,64\). | [Variational proof and growth](CrestVariation.md) · [Signed shell receipt](receipt_crest_energy.json) |
| How much of the remaining pointwise margin is bounded? | The \(2F+Q\) debit has an eventual all-shell upper coefficient below 8.70 in \(N\)-normalized log weight. A reciprocal-prime sum bound kills the medium range \(Y<q\le N^{9/8}\) after the exact factorial balance, leaving the late-source signed sum. | [Pointwise proofs and analytic input](PointwiseTail.md) |

The Lean modules cover the discrete identities, the repeated-factor bound and the clipped source bounds. The aggregate and asymptotic matching results have written proofs. The numerical enclosures and the observed shell margins have finite certificates.

## Reproduce from ExactFlickerTheorem

The workbench is a local Lake package using the kernel's pinned dependencies. Lake stores the new modules under this folder.

~~~sh
lake -d research/LegendreLMT build --no-cache --wfail
lake -d research/LegendreLMT env lean -DwarningAsError=true research/LegendreLMT/AxiomAudit.lean
ulimit -s 131072
for module in ShellMargin ShadowStep CofactorPhase NewtonianCardanoWitness KorialRadixWitness DoubleLargeCofactor PhaseTwoSpecies PhaseTwoGeometry PhaseTwoSmooth; do
  LEAN_NUM_THREADS=1 lake -d research/LegendreLMT env leanchecker "$module" || exit 1
done
python3 -B research/LegendreLMT/check_margin.py
python3 -B research/LegendreLMT/crest_comparison.py
python3 -B research/LegendreLMT/check_witness.py
python3 -B research/LegendreLMT/check_reciprocal_shell.py
python3 -B research/LegendreLMT/check_crest_energy.py
python3 -B research/LegendreLMT/check_bareiss_crests.py
python3 -B research/LegendreLMT/check_phase_two_shells.py
python3 -B Tracking/Build_Audits/audit_nff_research_lab.py research/LegendreLMT --mode eft --json
~~~

Each Python program emits its corresponding receipt. The shell verifier reads the saved Bareiss certificate. The verification uses Python's standard library and exact integer or rational arithmetic. All nine Lean modules passed the warning-as-error build and separate kernel replays. The axiom audit checks 102 public theorems and the identity with the kernel's existing inverse Flicker product by definitional equality. The EFT audit reported zero violations. [Local axiom audit](AxiomAudit.lean)

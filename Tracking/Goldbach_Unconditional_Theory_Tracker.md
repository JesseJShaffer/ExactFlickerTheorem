# Goldbach Unconditional Closure — Theory Tracker & Scaffolding

**Status:** Active Multi-Route Theory Workbench (Updated `2026-11-25`)  
**Workspace:** `ExactFlickerTheorem/Tracking/Goldbach_Unconditional_Theory_Tracker.md`  
**Master Directory:** [00_Tracking_Index.md](00_Tracking_Index.md) · [Closures.MD](Closures.MD) · [Goldbach_Proof_Path_Scoreboard.md](Goldbach_Proof_Path_Scoreboard.md) · [Legendre_Unconditional_Theory_Tracker.md](Legendre_Unconditional_Theory_Tracker.md)

> **Core Protection Rule ("Difference-of-Squares Rule"):**  
> Never prematurely simplify, telescope, or rewrite an operational/recursive formula back into a generic textbook identity or a "Lean-friendly" static certificate before its exact structure is generated and inspected. Sometimes the uncollapsed form *is* the mechanism. For that reason, **Antigravity's Routes (`A1`–`A3`)** and **Jesse's Protected Routes (`J1`, `J2`, ...)** are maintained in **strictly separate lanes** so optimizations on one never overwrite or distort another.

> **Lean-and-Mean Module Budget Rule (Anti-Sprawl Discipline):**  
> We are NOT building a 200,000-module proof. Any final unconditional Goldbach closure MUST stand on canonical `#001`–`#151` plus a **minimal, surgical set of `LAW-5`-clean modules** (`< 900` lines each, `0` `omega`/`decide`/`sorry`/`admit`/custom `axiom`, `0` `maxRecDepth`/`maxHeartbeats` overrides, pure `ℕ`/`ℤ`/`ℚ`, `--wfail` clean). The `86` legacy exploratory files in `Goldbach/Research/` that carry `omega`/`decide`/`maxRecDepth` are **quarantined as historical research reference only** and will NOT be imported into the final clean closure spine.

---

## 0. Source Review Census & Verified Lean-and-Mean Core (`2026-11-25`)

Full source audit across `ExactFlickerTheorem/Goldbach/Research/` (`182` opt-in `.lean` files, `59,464` lines):
- **Zero executable `sorry`, `0` `admit`, `0` custom `axiom`** across all `182/182` files (the only regex match is the English word `"admit"` in a docstring comment in `CubeFloorSecantWing.lean:371`).
- **`96/182` files are strictly `LAW-5`-clean** (`< 900` lines, `0` forbidden tokens even in comments, `0` kernel overrides — incl. promoted [OffsetTimingReciprocalWave.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/OffsetTimingReciprocalWave.lean) `871`L, clean-spine promoted [SignedPvenFoldLedger.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/PairedContinuation/SignedPvenFoldLedger.lean) `268`L with `0` quarantined imports, & `#150`-deduplicated [FactorialDecimalSignature.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/TernaryContinuance/FactorialDecimalSignature.lean) `331`L); **`86/182` exploratory files** still carry `omega`/`decide`/`maxRecDepth` and are excluded from new clean closure imports.
- **Canonical Kernel (`#001`–`#152`):** `152/152` active (`v1.15.2`, `100%` `< 900`L via `#123`/`#152` split; incl. `#150` [EuclideanFractionSignatures.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Topologies/EuclideanFractionSignatures.lean) `896`L & `#151` [EuclideanAnchorBridge.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FlickerWaveform/EuclideanAnchorBridge.lean) `820`L with `lcmAnchorSeq`), `0` stubs, `specsheets=152/152`, DAG acyclic, 4-wall RC quarantine clean.
- **New Lean-and-Mean Goldbach Core (`G2.27`–`G2.46`):** **`48` modules (`29,394` lines, `564/564` `#print axioms` clean, `0` forbidden tokens even in comments, `0` kernel overrides, `-D warningAsError=true` & `8,370`-job `lake build GoldbachResearch` PASS)** — `44` in the main `PairedContinuation/` proof chain + `4` staged in `PairedContinuation/Support/` awaiting selective application.

| Asset (Clean Core) | Lines | Verified Result | Status |
|---|---:|---|---|
| `Goldbach/Research/MirroredMUR/Stage23DonorWindow.lean` | `434` | Contiguous Binary Goldbach through **`223,093,290`** (`goldbach_through_223093290`); Ternary through **`319,093,301`** | PASS (`0` forbidden) |
| `Goldbach/Research/PairedContinuation/TargetEnvelopeBisection.lean` | `153` | Monotone product-envelope bisection sound/complete budget (`5` pub thms) | PASS (`0` forbidden) |
| `Goldbach/Research/PairedContinuation/Mod12SquareImmunityAndF37.lean` | `773` | `E04`/`E10` `8/8` & `E02` `(R7,R7)` pure-square extinction + `F37` guarded depth pulses (`8/8` axioms clean) | PASS (`--wfail`, `0` overrides) |
| `Goldbach/Research/PairedContinuation/Mod12CubeRoughAllStrike.lean` | `530` | Resonant-merged all-strike conservation (`F38–F40`), subcubic `z`-rough unique-square collapse (`5/5` axioms clean) | PASS (`--wfail`, `0` overrides) |
| `Goldbach/Research/PairedContinuation/Mod12PeanoCertificatePortfolio.lean` | `497` | Clean-room Peano turnover/buffered reserve, wheel-stride zero-departure, cube-screened moment polynomial (`10/10` axioms clean) | PASS (`--wfail`, `0` overrides) |
| `Goldbach/Research/PairedContinuation/Mod12BilateralWaveAndGram.lean` | `837` | Full 6-rail pure-square extinction, exact 4-part overlap split, unfolding-free `bilateralWaveCountNat` (`C_{D_L, D_U}`), clipped & complete-period `F7–F13` Mirrored Orthogonal Depth-Band Gram Law (`11/11` axioms clean) | PASS (`--wfail`, `0` overrides) |
| `Goldbach/Research/PairedContinuation/Mod12ZeroOverlapChildMUR.lean` | `775` | Version 1 strict Pure-P2 (`E10`/`E02`), Versions 2B/3B zero-overlap `V_b^{child}` (`R_L = R_U = N_{CC} = b_{\mathrm{res}} = 0`), unfolding-free `C_{D_L, D_U}` cert, `223,093,290` Peano minimal-counterexample bridge (`12/12` axioms clean) | PASS (`8,089` jobs, `-D warningAsError=true`) |
| `Goldbach/Research/PairedContinuation/FactorialCosetOMCRatchet.lean` | `818` | **Jesse `J1` Core (`A.1, A.3–A.7, A.9`):** Pure integer-division pulses, exact $\Phi_{0 \to t}^{\mathrm{PA}}$ to $(N!)^2 - 1$, `A.4` clip, `A.5` 6-cardinality conservation + disjoint LPF partition + chiral $\chi_4$, `A.6` `StepOMC` bounds, `A.7` Midpoint + Extremis One-Arm Ratchets & Reverse-Step Transpose, `A.9` `[u⁰] F_{P_E}^{OMC} = W(E)` & `#128` linear collapse, exact 3-way survival equivalence, coset-anchored capstones at `(7!)² = 25,401,600` & `(6!)² = 518,400` (`18/18` axioms clean) | PASS (`8,103` jobs, `-D warningAsError=true`) |
| `Goldbach/Research/PairedContinuation/Mod12SquareGroupExtremisCert.lean` | `679` | **Jesse `A.8` Square Group (`E02/E08`):** 3-Pair Mod-12 split, 4 unconditional ladder invariants ($N \ge 6$), progressive $M_N = 4 W_N$ exponential square extinction (`2^{π(N)}·|S_{M_N}| = |U_{M_N}|`), polymorphic `+6 / -6` ratchet, **all 4 `A.8 §4.1` features restored** (`A.5` 6-cardinality + $\chi_4$, `F37` `+6` phase tick, `isLadderSquareImmune` wired in, faithful `C_low ⊔ G_low` split), coset-anchored capstones (`14/14` axioms clean) | PASS (`8,103` jobs, `-D warningAsError=true`) |
| `Goldbach/Research/PairedContinuation/SignedGoldbachEscapeHatch.lean` | `279` | **Jesse `J-ESC` (Quarantined `ℕ ↪ ℤ`):** Canonical `#138`/`#149` `!0` trichotomy & pre-`!0` classical projection, explicit `E = 2` (`5 - 3`), unclipped complete-wave exact residue balance on `[E + 1, E + 1 + K·N!)`, `#149` `8/8` Mod-30 square immunity on `E02/E08`, coset-anchored capstones (`8/8` axioms clean) | PASS (`8,103` jobs, `-D warningAsError=true`) |
| `Goldbach/Research/PairedContinuation/ResetCircleG3Convolution.lean` | `458` | **Antigravity `A4` Synthesis:** Pure-`ℕ` `G3` zero-unfolding discrete derivative isolation, sharp uniform `N_{E-X} ≤ 320` leakage ceiling (`g3ZeroMoment > 320 ⇒ HasGoldbachPair`), exact $\mathbb{Z}/X\mathbb{Z}$ reset-circle coupling & DC mass `|C|²`, Astra `MixedOwnerRootFold` $\to$ `|CC|` credit & `TwoSourceReplay` short-clip cap, `(7!)²`-anchored `Gate A4` capstone (`8/8` axioms clean) | PASS (`8,103` jobs, `-D warningAsError=true`) |
| `Goldbach/Research/PairedContinuation/BurauAnchoredSemiprimeExclusion.lean` | `553` | **Main Chain (`G2.31` — `P3-E07/E08`, `P4-E07..E09`, `P2-E07`):** Square-root-screened `PA` carrier & rough-semiprime catalog (`P1-E05..E08`), `{0, M-2}`-anchored Max-Gap Exclusion (`D_R < D_S ⇒ HasGoldbachPair`), Burau Quadratic Gap-Energy Exclusion (`ℰ_R < D_S² ⇒ HasGoldbachPair`), local Burau crossing drop `2(s₂-s₃)(s₄-s₁)` & coalescence `+2ab`, owner stride `2p ∣ r₂-r₁`, exact `v_p(pq-p²) = 1`, Class-420k activation & collision, wired directly into `FactorialCosetOMCRatchet` capstones at `(7!)²` & `(6!)²` (`19` pub thms, `14/14` axioms clean) | PASS (`8,099` jobs, `-D warningAsError=true`) |
| `Goldbach/Research/PairedContinuation/DualCayleyEndpointDecoder.lean` | `598` | **Main Chain (`G2.31` — `T01–T04`, `G01–G03`, `F01–F03`, `B03`):** 4-triangle dual areas, quotient cells, circle power `-M²`, cyclic Ptolemy, rational Cayley slopes & quotient-sector locks, lossless reduced-denominator endpoint recovery (`w.den = p/g`, `v.den = s/g`), **unconditional opposite-leg Channel-5 endpoint decoder** (zero primitivity input incl. `5 ∣ M ∧ 5 ∣ r`), general mixed-norm GCD scaling, Step-23 triangle nonresonance, and Bilateral Boolean Radius-Mask ledger wired into `FactorialCosetOMCRatchet` capstones at `(7!)²` & `(6!)²` (`14` pub thms, `14/14` axioms clean) | PASS (`8,099` jobs, `-D warningAsError=true`) |
| `Goldbach/Research/PairedContinuation/Support/MURAndShieldArchiveBridges.lean` | `402` | **Support Subfolder (`G2.31` Staged Bridges):** Fixed-prime-leg Anti-Shield noncollision (`Step 22–23`), exact `R1–R10` four-slack species-credit decomposition (`Step 262`), same-owner factorial wave return (`q ∣ h`) & monotone square-frontier envelope (`HPC Flicker`), deterministic finite-`Q` full-period discrepancy cancellation & cyclic max-gap survival (`Deterministic MUR`), Vertical Shield period compression `T = p^(j - v_p(A))` & square-multiplier valuation parity, `P_{n+1}` V12 midpoint saturation & V17 disjoint Fibonacci locks (`17` pub thms, `12/12` axioms clean) | PASS (`8,099` jobs, `-D warningAsError=true`) |
| `Goldbach/Research/PairedContinuation/Support/SecantAndSemiprimeArchiveBridges.lean` | `575` | **Support Subfolder (`G2.31` Staged Bridges):** Secant–Parabola roots/discriminant/chords/target-advance/dilated gaps, Dual-Role Semiprime correspondence (Role 1 `Σ(pq)=p+q` & GPF shell card; Role 2 rough upper semiprime witnessing smaller even `q+t`), unrestricted OMC Pincer Mod-420 cube-exclusion (`48/210` allowed, `162/210` cube-free via depth-9 balanced tree), deterministic exact first-pair extractor (`firstLow + firstHigh = E * succFlag`), Cassini radius lock, Fibonacci-centered coordinates, & Pisano Mod-420 period `240` via `2×2` matrix squaring (`12` pub thms, `12/12` axioms clean) | PASS (`8,099` jobs, `-D warningAsError=true`) |
| `Goldbach/Research/PairedContinuation/FirstPivotMobiusEngineArchiveImport.lean` | `670` | **Main Chain (`G2.32` ArchiveImport Pkg 1A — `R025`–`R027`):** Conjecture-independent squarefree Möbius engine, `R026` exact pivot-toggle involution onto `D/r < e ≤ D`, `R027` grouped first-pivot CRT ledger, hierarchy `L25 ≤ L26 ≤ L27_site ≤ L27_grp`, & exact nonnegative gap (`17` pub thms, `11/11` axioms clean) | PASS (`-D warningAsError=true`) |
| `Goldbach/Research/PairedContinuation/FirstPivotGoldbachAndLegendreArchiveImport.lean` | `560` | **Main Chain (`G2.32` ArchiveImport Pkg 1B — `R019C`/`R020C`/`R023`/`R025`/`R027`):** Cubic cofactor = small-prime wheel, cubic signed exchange `S - U ≤ G(E)`, physical conductor frontier (`B_d = 0, A_d ≤ 1` for `d > M`), Goldbach `(7!)²`/`(6!)²` capstones, & direct Legendre `(n², (n+1)²)` single-slot conductor transfer (`19` pub thms, `13/13` axioms clean) | PASS (`-D warningAsError=true`) |
| `Goldbach/Research/PairedContinuation/OverlapFrontiersAndForestCapsArchiveImport.lean` | `661` | **Main Chain (`G2.32` ArchiveImport Pkg 2 — `G0.4`/`G0.5`/`F0196`/`F0353`/`PS08`–`PS10`):** Zero overlap below `a²b`, exact depth-3 Bonferroni below `abcd`, `F0353` stage ceiling `N_p ≤ T5 - T4`, `K09-002` Pascal triple, acyclic-forest caps & exact two-slack conservation (`F0196`/`F0232`/`F0237`/`F0265`), forced-star zero defect (`PS08`), empty temporal diagonal (`PS09`), & two-channel continuance (`PS10`) (`18` pub thms, `17/17` axioms clean) | PASS (`-D warningAsError=true`) |
| `Goldbach/Research/PairedContinuation/CurvedOwnerCreditAndPincerArchiveImport.lean` | `528` | **Main Chain (`G2.32` ArchiveImport Pkg 3A — `TrackBC`/`V3`/`MCE-PIN-01`):** Screened-catalog curved owner-cell credit (`EQ-0367/0376/0381`, native prime-square family `M = (ℓ²+q²)/2`), `V3` three-window local pincer upgrading `BurauAnchoredSemiprimeExclusion`, unrestricted `MCE-PIN-01` pincer, hypotenuse resonance, `P5` Mod-420 cover, & `P8` (`12` pub thms, `11/11` axioms clean) | PASS (`-D warningAsError=true`) |
| `Goldbach/Research/PairedContinuation/CompressedAnchorsAndReciprocityArchiveImport.lean` | `526` | **Main Chain (`G2.32` ArchiveImport Pkg 5 — `F0342`/`F0351`/`F0292`/`LIB-009`/`EQ-120`–`122`):** Minimal `L_B = lcm(1..B) = e^{ψ(B)}` anchor + prime-power jump law, `W ∣ Λ ∣ A` mixed-radix & borrow rebase, `LIB-009` §§23–24 fixed-slot factorial pairwise coprimality & deterministic prime floor across `T ≤ p_*` segments, & universal quotient reciprocity for all `1 ≤ d ≤ N` (`17` pub thms, `14/14` axioms clean) | PASS (`-D warningAsError=true`) |
| `Goldbach/Research/PairedContinuation/Support/SingularSeriesAndCoprimeCapacityArchiveImport.lean` | `625` | **Support Subfolder (`G2.32` ArchiveImport Pkg 6A — `K09-007` + `ExactGap/09, 11D, 12`):** Pure-`ℚ` ordered inverse-density telescope, unconditional `131/100 ≤ C(k)` (`∀ k ≥ 2`) & `13 L(k) ≤ 10 A(k)` (`∀ k ≥ 131`), primitive coprime radius capacity (`φ(M)-1` even / `φ(M)/2-1` odd), `105` Mod-210 CRT parity pairs, & one-sided `√E`-pivot zero self-prime exception (`9` pub thms, `9/9` axioms clean) | PASS (`-D warningAsError=true`) |
| `Goldbach/Research/PairedContinuation/Support/ProjectorsGapCellsAndTransportArchiveImport.lean` | `318` | **Support Subfolder (`G2.32` ArchiveImport Pkg 6B — `F0208`/`F0325`/`F0296`/`F0324`/`S14`):** Quadratic `Ω`-projector, Liouville four-sector balance `2(PP-SS) = -∑(λ(L)+λ(U))`, exact square-divisor signature `S_□(n)`, `F0324` square-gated composite cell cover `E_ℓ(p, H)`, Brocard/Oppermann/Grimm exact discrete bridges, & `S14` slack-adjusted signed transport telescope (`9` pub thms, `9/9` axioms clean) | PASS (`-D warningAsError=true`) |
| `Goldbach/Research/PairedContinuation/FourthRootBipartiteLegendreIdentity.lean` | `861` | **Main Chain (`G2.33` — `NSC-6`/`NSC-8`/`NSC-9`/`NSC-12`):** Static 2D triangle-free bipartite lower bound (`≤ π(T)` on any `G0.5` carrier), **exact zero-slack Fourth-Root Bipartite Legendre identity** ($\forall S \ge 1$), unit-weight edge law (`S ≥ 64`), `100%` zero-persistence consecutive-shell edge turnover ($pq > 4S + 4$), exact pure-`ℤ` Period-$p$ Quadratic Sawtooth & zero-mean cycle corollary, **3D Cubic-Shell `(C³, (C+1)³)` exact near-diagonal semiprime identity** (`C ≥ 2`, `0` 3-factor slack), & Reflected Square-Shell Goldbach Exact Bipartite Bridge (`17` pub thms, `12/12` axioms clean) | PASS (`8,111` jobs, `-D warningAsError=true`) |
| `Goldbach/Research/PairedContinuation/PythagoreanPentagonalAndCubicSpawningBridge.lean` | `659` | **Main Chain (`G2.33` — `NSC-3`/`NSC-4`/`NSC-9`/`NSC-11`/`NSC-12`):** Generalized pentagonal square-onset lattice, Euler–$\chi_{+12}$ sign law, 0-carry base-$p^{2e}$ spawning & unique-residue `iff` prime-power detector, exact-depth $U(W_p)$ wavelet lift ($V_{p,=e}$), extended lock $[p^e p_{\mathrm{next}}, p^e p_{\mathrm{next}}^2)$ & generalized Ptolemaic homophony, **5 Euclidean Solids $\Delta^3$**, exact `6k±1` `C-A` Centered-Hexagonal law, $\mathrm{Dod}_k = P_5(k)(3k-2)$ & 3D Cubic Spawning, Pythagorean `(A, G, H, C)` / *Almagest*–*Harmonics* rational bridge + epimoric gap telescope, & Centered-Block $B_i$ 4-slot pairwise coprimality & `(2u, m-2u)` return clocks (`17` pub thms, `17/17` axioms clean) | PASS (`8,111` jobs, `-D warningAsError=true`) |
| `Goldbach/Research/PairedContinuation/PtolemyPythagorasEnergyPincerAndMomentFloor.lean` | `620` | **Main Chain (`G2.33` — `NSC-7`/`NSC-10`):** Exact insertion-drop positivity for 2D Pythagorean Semicircle $Q_M$, 2D Ptolemaic Circle $C_M$, & 3D Cone Lift $F_3$; Modular Gaussian Pole Dichotomy ($z_M(r) \equiv \pm i \pmod q$, zero poles for inert $q \equiv 3 \pmod 4$ via elementary Fermat); Universal Cauchy–Schwarz Diminishing-Capacity Cardinality Producer ($\delta_F \le \sum e_j k_j/(k_j+1)$); Terminating Newton Energy Evolution ($\Delta_M^3 = \Delta_M^5 = 0$); unconditional 4-step dual-gear anchor/Lucas law & tandem 4-point exclusion (`q = 7, e = 1, 2 ∣ n`); & Pure-`ℤ` Laguerre–Samuelson 2nd/4th-Moment Positivity Floors (`12` pub thms, `12/12` axioms clean) | PASS (`8,111` jobs, `-D warningAsError=true`) |
| `Goldbach/Research/PairedContinuation/WideBandGuardedBipartiteGapCap.lean` | `571` | **Main Chain (`G2.34` `H1` — `NSC-13`/`NSC-15`):** Universal **$4 B^{2/3}$ Wide-Band Proper-Square-Onset Guarded Fourth-Root Bipartite Zero-Slack Identity** ($\forall c \ge 1$), **all-$C \ge 1$ 3D Cubic-Shell exact zero-slack** (zero near-diagonal semiprime slack), & `LAW-5`-clean Bipartite Gap-Cap / `A.7` middle-replay upgrade replacing `ForwardBitmapStepping.shift_bound_of_rq_tq` & `replayed_middle` (`14` pub thms, `14/14` axioms clean) | PASS (`8,109` jobs, `-D warningAsError=true`) |
| `Goldbach/Research/PairedContinuation/TilePlacementBurauGateAndMomentFloor.lean` | `742` | **Main Chain (`G2.34` `H2` — `NSC-14`/`NSC-15` + `#150`):** Unified 5-channel tile-level gap-placement exclusion (`oldB ∨ totB ∨ Q_M ∨ F_3 ∨ C_M`), universal $\mathbb{Q}^3$ chord embedding & sublist Cauchy–Schwarz multi-witness floor $E_\Phi(S_{\mathrm{tile}}) \le (|R_{\mathrm{tile}} \setminus S_{\mathrm{tile}}| + 1) \cdot E_\Phi(R_{\mathrm{tile}})$, `#150` reciprocal harmonic-leg bridge (`ef21`/`ef22` + `RationalPincer`), & `(7!)²`/`(6!)²` Goldbach capstones (`12` pub thms, `12/12` axioms clean) | PASS (`8,099` jobs, `-D warningAsError=true`) |
| `Goldbach/Research/PairedContinuation/OwnerPersistenceAndCenteredReplayCover.lean` | `368` | **Main Chain (`G2.34` `H3` — `NSC-14`):** Exact **`0%` external LPF-owner persistence** ($\forall q \ge 5, \Delta \in \{2,4,6,8,12\}$), exact `E ↦ E + Δ` step conservation (`W(E+Δ) - W(E) = Rel - Blk`) + disjoint LPF partition, clean-spine `SignedFold` bridge, centered 3-coupling `(W--, W-+, W++)` bit-slide & at-most-one-hit law, & `LAW-5`-clean replay-stencil cover + disjoint LPF failure partition (`12` pub thms, `12/12` axioms clean) | PASS (`8,111` jobs, `-D warningAsError=true`) |
| `Goldbach/Research/PairedContinuation/ExtremisResetGuardedMomentTransfer.lean` | `341` | **Main Chain (`G2.34` `H4` — `NSC-13`):** Pointwise guarded-bipartite prime minorant (`≤ 1_ℙ` everywhere, **exact `= 1_ℙ` across wide bands without rough pre-filtering**), strict `A.7` extremis outside-in reset clip & guarded convolution (`0` new cap bits), whole-family 2nd/4th-moment (`ls2`/`m4`) Goldbach certification, & pure-`ℤ` `D(P + B)` signed-projection transfer + partitioned reset-block cover (`8` pub thms, `8/8` axioms clean) | PASS (`8,111` jobs, `-D warningAsError=true`) |
| `Goldbach/Research/PairedContinuation/StitchedWideBandGapAndFirstIncidence.lean` | `491` | **Main Chain (`G2.35b` `H5` — `B2/B3-T2,T3`):** Ordered disjoint clip stitching with empty-clip endpoint carry-forward, exact adjacent-gap bound & attainment, full-window boundary ticks, guarded two-endpoint first-incidence elimination, `H1` wide-band clip prime-count weld, + **clip-quota commutation (`clipDistList_take_comm_of_sorted`) & minimal common span attainment** (`14` pub thms, `14/14` axioms clean) | PASS (`8,129` jobs, `-D warningAsError=true`) |
| `Goldbach/Research/PairedContinuation/SignedClippedGramPhaseReset.lean` | `679` | **Main Chain (`G2.35b` `H4b` — `B2/B3-T1,T2` + Ratchet):** Lag-free box-sum `S`/`Q` exchange, carry-free packing radix ceiling, pure-`ℤ` bilinear signed Gram algebra + pure-`ℤ` Cauchy–Schwarz, sharp signed-`ℤ` `LS2` (`Nat.sqrt`) & **`M4` (`natFourthRoot`) ceiling equivalence**, general signed `LS2`/`M4` phase-partition transfer, + **Jesse's Bijective 4-Line Anchor MUR Ratchet (one-time `+2` lead-in `0 → 2`, then repeating `(+4, -2, +4)` = `+6` per 3-step / `+12` per 6-step block; `0%` external LPF persistence `q ≥ 5`)** (`21` pub thms, `16/16` axioms clean) | PASS (`8,129` jobs, `-D warningAsError=true`) |
| `Goldbach/Research/PairedContinuation/HarmonicDepthPrimalityAndKorialSchedule.lean` | `667` | **Main Chain (`G2.35b` `#151b` — `B2/B3-T3`):** Exact 4-case reciprocal-denominator reduction law, **lossless harmonic-depth primality theorem** (`kempnerDepthExec (harmonicDen a b) = b ↔ b.Prime`), Half-Factorial K-orial `AnchorSeq` (`7!/3! = 840`), Gaussian mirror pole dichotomy, + **maximal-exponent preservation across primorial/squarorial/cuborial schedules (`harmonicDen_exp_cap_iff`)** & **joint depth-squarefree selector** (`13` pub thms, `13/13` axioms clean) | PASS (`8,129` jobs, `-D warningAsError=true`) |
| `Goldbach/Research/PairedContinuation/BitmapShearCompulsoryCrossingCredit.lean` | `893` | **Main Chain (`G2.35b` `H6` — `BS-1`–`BS-3` + `B3-T1`):** Exact opposing Mod-12 bitmap shear transport, `BS-1` ordered union telescoping & `K`-anchor pre-filter equivalence + Depth-2 Bonferroni, **`BS-2` symmetric `R`-cap pairwise credit & global Depth-3 Bonferroni**, **`BS-3` compulsory main term + desynchronization covariance**, + **nested-anchor monotonicity**, **proper-square-onset rough-cofactor sparse cutoff (`p_j^2 ≤ b ∧ p_i p_j p_* > u ⇒ C_{ij} = 0`) + unguarded bare-semiprime cap (`C_{ij} ≤ 1` universally, `= 0` in dead zones)**, **dense-only `BS-3` floor**, & **unconditional `R = 2, 3` quadratic main-term floors** (`23` pub thms, `21/21` axioms clean) | PASS (`8,101` jobs, `-D warningAsError=true`) |
| `Goldbach/Research/PairedContinuation/DiscreteAbelAndPincerCalculus.lean` | `869` | **Main Chain (`G2.36` — Tier 1 + Tier 2 Pure-Discrete Constructive Calculus, `0` `ℝ`/`ℂ` imports):** Forward/2nd differences, discrete FTC (`[0,n)` & `[a,b)`), exact finite Abel summation by parts (`ℤ`/`ℚ`) + monotone lower/upper partial-sum envelopes, discrete convexity & discrete Euler–Maclaurin trapezoidal/curvature identities; closed `#150` `RationalPincer` algebra (`+`, `-`, `*`, safe `/`, nonnegative square), fixed-scale outward `pincerRebracket P` (`width ≤ width(I) + 2/P`), & pure-`ℚ` slope-enclosure MVT (`HasSlopePincer`); plus pure-`ℚ` `artanh(1/3)` `ln 2` pincer (`[6931/10000, 6932/10000]`) certifying `R027` `1/2 < 1 - (ln 2)^2`, `exp(1)` wired to `#150` `eulerTailPincer`, Heron/Newton quadratic `√a` contraction, conductor-weighted `H6`/`BS-3` Abel floor, & `lcmAnchor` (`ψ(B)`) Chebyshev Abel envelope (`21` pub defs, `40` pub thms, `24/24` axioms clean) | PASS (`8,101` jobs, `-D warningAsError=true`) |
| `Goldbach/Research/PairedContinuation/CubicStrikeGPFPeelAndRungCover.lean` | `735` | **Main Chain (`G2.37` — Batch 4 `R = 2` Cubic Target + `v5`/`v8`/`v9`/`v11` Harvest):** Canonical GPF active-support peel `A(dg) = supp(d) ∪ ({g} if g ≤ d)`, exact `R = 2` cubic singleton active support & automatic cofactor primality `(b / p).Prime`, exact zero-overlap (`P_2 = 0`, `W + U = |F|`), pure-`ℚ` `(1 - η)` & Abel conductor-envelope `HasGoldbachPair E` transfers (`G2.36 × G2.37`), **`GB-GUARD-08`** exact multiplicity-defect identity `U - 2C = n_1 - J` & half-credit `iff Δn_1 ≤ ΔJ`, exact pure-`ℚ` bin-saturation `R_i = R_0 - D_i + G_i` & single-hit `q`-bin extinction guards (`2pq` / Mod-12 `12pq`), gap-free even `3/2`-ratio `(N!, (N+1)!]` rung cover keeping coset anchor `A = N!` fixed (`(N+1)! < (N!)^2`), & Legendre `H1` ambient dense/sparse edge split (`3` pub defs, `14` pub thms, `14/14` axioms clean) | PASS (`8,119` jobs, `-D warningAsError=true`) |
| `Goldbach/Research/PairedContinuation/BoundaryAtomAbelAndReserveEnergy.lean` | `746` | **Main Chain (`G2.38a` — Batch 5 #1 Lean Target + `v17`–`v19` Energy/Phase-Arc Harvest):** Boundary-atom monotone Abel upper envelope `A(k) ≤ b_z + B(k)` (`abel_sum_le_of_boundary_atom_upper_Q`), resonant self-header cap `p ∣ E ⇒ |F ∩ S_p| ≤ 1` & resonant/nonresonant split, normalized `R = 2` boundary-atom Abel Goldbach transfer wired to `G2.37` (`cubic_R2_goldbach_of_boundary_atom_abel_envelope`), cell-wide reserve 2nd-moment zero-avoidance escape `(J - 1) B < A² ↔ (J - 1) V < A²` (`v18 §5`), fixed-center energy floor `E_c < c²` & coupled late-energy / grouped-pivot tail domination (`v19 §§5–6`), integer-balanced 2nd-moment floor (`v18 §4`), physical-bisection variance split (`v17 §2`), discrete Newton derivative-energy bound `6(J L_t - S)² ≤ J(J-1)(2J-1) E_δ` wired directly to `H3` `E_δ = ∑(Rel_i - Blk_i)²`, & exact cyclic phase-arc residual pincer `|ε| ≤ (s(p-s)/p)(wHi - wLo)` (`v19 §3`) (`10` pub thms, `10/10` axioms clean) | PASS (`8,125` jobs, `-D warningAsError=true`) |
| `Goldbach/Research/PairedContinuation/NarrowBandClusterAndFrobeniusEscape.lean` | `623` | **Main Chain (`G2.38b` — `v13`–`v16` & `v20`–`v21` Combinatorial Harvest):** Narrow-band width `< 2z` disjoint factor supports, antitone witnessed center `p' + g' ≤ p + g`, exact displacement `x' - x = (p' - p)(g - p') - p' κ`, unique even `κ`, & constant-center `≥ (p' - p)²` (`v13/v14`); primitive donor at-most-one cap `E < 2z²` (`v16 §1`); pure-`ℚ` discrete power convexity + cluster-Jensen high-order moment escape `C < n ∧ nJ - C < 2^s(n - C) ⇒ M_{bs} < C(n, bs) ∧ ∀ t < J, D t < n` (`v16 §3`); Frobenius inherited-pair escape on `p + q < E < 2pq` (`v20 §1`); maximal-neighbor inherited strike forcing an earlier source `< z` (`v20 §2`); & tight-interval ternary inherited escape on width `< 2 min p q` (`v21 §3`) (`6` pub thms, `6/6` axioms clean) | PASS (`8,125` jobs, `-D warningAsError=true`) |
| `Goldbach/Research/PairedContinuation/OddCarrierConditioningAndBatch6Transfers.lean` | `816` | **Main Chain (`G2.39` — Batch 6 T1/T2/T3 All-Scale Transfers, `0` `ℝ`/`ℂ` imports):** (`H1` / T3) Unit square-root anchor ratio `Nat.sqrt ((s+1)^2 - 1) = s`, exact Legendre odd carrier `oddCarrier (s^2 + 1 + s % 2) s`, computable modular hit index `oddCarrierHitIdx L_o m`, exact `≤ 1` indicator equality (`odd_carrier_guarded_pair_hit_eq_indicator`), exact 3-term signed conditioning-vs-phase split `P - 2 V_z R = (P - δ N) + (δ - 2 V_z) N + 2 V_z (N - R)` transported directly into `H1`'s `general_guarded_fourthRoot_bipartite_lower_bound`, + Period-$p$ Quadratic Sawtooth × Cyclic Phase-Arc Residual Pincer (`G2.33 × G2.38a`, complete-period cancellation & `|ε| ≤ (r(p-r)/p)(2(p-1)/p)`); (T1) exact minimal nonnegative boundary atom `leastNonnegBoundaryAtom_optimal`, unconditional `R = 2` cubic resonant total cap **`U_res ≤ 2`**, & terminal-normalized (`w k / w m`) nonresonant Abel transfer wired to `G2.37`/`G2.38a` certifying `HasGoldbachPair E`; (T2) pure-`ℚ` square-free product collision pincer `S ≤ C - 1 ≤ S(1 + (C - 1)/2)` + `D₂`-scaled enclosure & odd-lattice `2q` residue-class spacing cap `≤ span / (2q)` (`4` pub defs, `17` pub thms, `17/17` axioms clean) | PASS (`8,125` jobs, `-D warningAsError=true`) |
| `Goldbach/Research/PairedContinuation/CofactorPrimalityAndBatch7Transfers.lean` | `757` | **Main Chain (`G2.40` — Batch 7 T1/T2/T3 All-Scale Transfers, `0` `ℝ`/`ℂ` imports):** (`H1` / T3) Exact 4-regime cofactor roughness/primality classification (`cofactor_regime_classification`: `isGuardedRough z (pqk) ↔ k.Prime` on `z < k < (z+1)^2`, `312,099,462/312,099,462` hits), odd-carrier link (`h1_odd_carrier_guarded_pair_hit_cofactor_prime_iff`), & exact 4-term weighted `H1` split; (T1) zero-weight-safe squared Cauchy–Schwarz `(∑(d_i)_+)^2 ≤ B V_+`, unclipped & square-guarded `HasGoldbachPair E` transfers (`42/42` wins, `290×` energy margin), exact `D_p` worst-case bound, & `⌈J/p⌉/J` distinct-phase cell average (`GB-GUARD-14`); (T2) signed 4-term `W = C_ρ - LF_ρ - LR + X`, `extremis_child_clip_mono` (`GB-GUARD-13`), associative prefix-min monoid `(S, m)`, & exact `g_u = g - 2 r_u + i_u` inclusion–exclusion (`258.28×` wide-bank contraction on `13!`) (`5` pub defs/structs, `19` pub thms, `19/19` axioms clean) | PASS (`8,127` jobs, `-D warningAsError=true`) |
| `Goldbach/Research/PairedContinuation/Batch8SparseH1SignedEnergyAndTwinTransfers.lean` | `493` | **Main Chain (`G2.41a` — Batch 8 T1/T2/T3 All-Scale Transfers, `0` `ℝ`/`ℂ` imports):** (`H1` / T1) Guarded sparse+dense Regime-3 prime-cofactor receiver (`h1_guarded_pair_hit_forces_regime3_prime_cofactor`, `h1_guarded_sparse_and_dense_regime3_receiver`) & uniform/`L^2` cofactor multiplicity cap (`cofactor_band_multiplicity_floor_and_L2_cap`); (T2) two-sided signed-tail coupled CRT energy witness floor, monotone one-sided energy `oneSidedPhi`, exact ordered valuation-increment identity `Φ(ℓ+s+e)` (`ordered_valuation_energy_increment_nonneg_Q`) wired into `G2.40` `HasGoldbachPair E` (`cubic_R2_goldbach_of_ordered_KN_energy_split_Q`), & signed class contraction (`signed_class_contraction_le_sum_abs_Q`); (T3) bilateral twin inclusion–exclusion, wide-band exact zero-slack bilateral guarded `H1` twin receiver with disjoint `J_both` credit (`bilateral_guarded_H1_twin_lower_and_exact`), & physical `6k - 1` vs. `#149` signed Mod-30 `8/8` square-immunity separation (`1` pub def, `11` pub thms, `11/11` axioms clean) | PASS (`8,135` jobs, `-D warningAsError=true`) |
| `Goldbach/Research/PairedContinuation/AllKReciprocityNewtonSpeciesAndCollapsingOnset.lean` | `560` | **Main Chain (`G2.41b` — `5UP_v26`–`v38` All-`k` $N^k$ Reciprocity, Canonical `D * T^2` Newton Species, Collapsing Wave-Onset, Factorial Promotion & Complete `FractionalCellV27` Discharge, `0` `ℝ`/`ℂ` imports):** All-`k` $N^k$ reciprocity multiplicity & depth cutoff (`all_k_reciprocity_multiplicity_and_depth_lt`), canonical `D * T^2` Newtonian decomposition & zero-overlap `PA + K + N` trichotomy + multiplicative `N` absorption (`canonical_DT2_eq_and_squarefree`, `exact_PA_K_N_disjoint_trichotomy_and_absorption`), PseudoSpecies ranks (`rhoA`, `rhoB`, Mod-12 rail/quotient transport, exact `p^2`-step), collapsing multiplicative wave-onset bounds (`c * i^e * A^(e-1) ≤ j`, LPF `i^2 * A ≤ j`, `0` external LPF on `j < A`), exact factorial wavelength promotion `lam' = lam / gcd(lam, N+1)` & native shadow lock (`r ∣ j·N! ± r`, `r^2 ∣ N!` for `2r ≤ N`), & complete unconditional discharge of `FractionalCellV27.suggestedlean_incomplete` (borrow-free offset/macro reflection, midpoint odd cap `≤ 3`, boundary migration `12`/`9`, `+6` parent-clock shift register, 3-tap coprimality, & `(p - 2)`-step prime lockout) (`12` pub defs, `9` pub thms, `9/9` axioms clean) | PASS (`8,135` jobs, `-D warningAsError=true`) |
| `Goldbach/Research/PairedContinuation/Batch9VarianceBurauAndFractionalSlideTransfers.lean` | `516` | **Main Chain (`G2.42` — Batch 9 T1/T2 + Batch 10 Twin/Legendre Burau Receiver + Jesse `Q1` Fractional Slide, `0` `ℝ`/`ℂ` imports):** (Legendre Upfront `B9-T2`) Model-free centered two-colour cofactor variance inequality `(a P - G N)^2 ≤ G (a - G) (a L - N^2)` + exact integer ceiling prime-hit floor wired directly into `G2.41a`'s guarded `H1` receiver (`centered_two_colour_cofactor_variance_ineq`, `legendre_h1_variance_cofactor_band_floor`); (Twin & Legendre Burau Upfront `B10-T1a/T2b`) Exact Burau excess coalescence energy `X(ds) = ∑ d_i(d_i - 1)`, zero-excess coverage equivalence, exact `+2 d₁ d₂` coalescence jump (`burauExcessEnergy_identities_and_coalesce_jump`), zero-coalescence absorption of redundant / `J_both` arm-2 hits (`twin_burau_zero_coalescence_redundant_and_jboth_absorption`), & direct Twin Prime + Legendre `H2` max-gap / quadratic-energy / `ℚ^3`-chord multi-witness exclusion receivers (`twin_and_legendre_burau_H2_exclusion_receivers`); (Goldbach Back-Burner `Q1` + `B9-T1`) Exact zero-reset fractional-window one-arm slide `(a + s) + (E₀ - a) = E₀ + s` holding `[E₀ - W, E₀]` frozen (`2/X ↔ (X-1)/X`), exact squarefree CRT pair-weight expansion, & exact 3-term signed Newton step allocation `(ΔW)^2 = ΔD·ΔW - ΔK·ΔW - ΔN·ΔW` (`2` pub defs, `8` pub thms, `8/8` axioms clean) | PASS (`-D warningAsError=true`) |
| `Goldbach/Research/PairedContinuation/Batch10CoalescenceTelescopeAndTrimmedH1Transfers.lean` | `864` | **Main Chain (`G2.43` — Batch 10 T1/T2 Twin/Legendre Staged Burau Coalescence Telescope, Double-Arm `J_both`, Exact Attained Cofactor Ceiling & Trimmed Variance `H1` Transfer, `0` `ℝ`/`ℂ` imports `LAW-4`):** (Twin & Legendre Burau Upfront `B10-T1/T2b`) Exact single-delete `+2 d_L d_R` coalescence step & `0` repeat cost (`anchoredTile_single_delete_step`), exact staged coalescence telescope & batch order invariance (`staged_coalescence_telescope_and_batch_order_invariance`), double-arm redundant-event & `J_both` decomposition (`double_arm_redundant_event_and_jboth_decomposition`), exact survival equivalence `X(ds) < (b - a)(b - a - 1) ↔ V ≠ ∅` (`anchoredTile_coalescence_survival_iff`), head-index chart zero-init & staged survival (`head_index_chart_zero_init_and_staged_survival_iff`), & origin-pinned Twin/Legendre survival receivers (`twin_and_legendre_origin_pinned_coalescence_survival_receivers`); (Legendre Upfront `B10-T2a`) Exact attained cofactor `q`-interval characterizing `K_max` (`exact_attained_cofactor_q_interval_iff`), zero-support trimming moments & exact concentration rescaling `κ_trim = (|B'|/|B|) κ_full` (`zero_support_trimming_moments_and_concentration_rescaling`), & trimmed variance-corrected `H1` transfer wired directly into `G2.41a`/`G2.42` (`legendre_h1_trimmed_cofactor_variance_transfer`) (`5` pub defs, `9` pub thms, `9/9` axioms clean) | PASS (`8,506` jobs, `-D warningAsError=true`) |
| `Goldbach/Research/PairedContinuation/V39SiblingSingleHitSemiprimeBandsAndPerKillCap.lean` | `735` | **Main Chain (`G2.44` — `v39` Factorial Sibling Single-Hit & Two-Seam Aperture + Exact Goldbach Semiprime-Band Zero-Slack Bridge + Batch 11 `T1a` Dyadic Per-Kill Coalescence Cap, `0` `ℝ`/`ℂ` imports `LAW-4`):** (`v39` Sibling & Aperture) `factorial_sibling_external_prime_single_hit`, `factorial_sibling_external_depth_single_hit`, `factorial_sibling_same_source_disjoint_donor_debit`, `prior_sliver_common_clip_exact`, & `prior_sliver_two_seam_aperture_and_burau_maxStep_hit`; (Goldbach Semiprime-Band Zero-Slack Bridge) `upper_semiprime_lpf_band_iff`, `upper_semiprimes_disjoint_lpf_band_card`, `dividing_prime_semiprime_band_dead_on_reflected_primes`, & **`cubic_carrier_zero_slack_chen_vs_ambient_semiprime_bridge`** (`W + U = |F|` has strictly `0` slack on the cubic carrier $F$, while ambient $S_2^{(>z)}(M, E)$ exceeds $U$ by the exact count `|S_2^{(>z)} \ (E - F)|` of reflections $E - pq$ that are composite or $\le z$); (Batch 11 `T1a` Per-Kill Cap) `staged_kill_count_and_uniform_per_kill_cap`, `staged_coalescence_dyadic_per_kill_cap`, & `staged_coalescence_per_kill_cap_survival_receivers` wired into `G2.43` (`6` pub defs, `12` pub thms, `12/12` axioms clean) | PASS (`8,522` jobs, `-D warningAsError=true`) |
| `Goldbach/Research/PairedContinuation/Batch11FullWaveObstructionAndCRTTransfers.lean` | `683` | **Main Chain (`G2.45a` — Batch 11 `T4` + MUR `v5` `FullWaveGap`, `0` `ℝ`/`ℂ` imports `LAW-4`):** Aligned full-wave tiles `fullWaveTile`, prime/nonprime balance, `fullWaveFitsOpenGap_iff` & ceiling/remainder criteria, odd reflection alignment (`odd_reflection_aligned_iff_dvd`), `nested_width_tile_partition_and_transfer`, primorial/factorial/K-orial divisibility chains, constructive `crt_aligned_fullWave_obstruction_arbitrarily_far` & `crt_both_aligned_middle_obstruction`, `native_first_length_gap_not_full_wave`, & `mur_full_wave_blockage_need_not_be_primal` (`8` pub defs, `25` pub thms, `8/8` axioms clean) | PASS (`8,366` jobs, `-D warningAsError=true`) |
| `Goldbach/Research/PairedContinuation/UpperRasterPromotionAndFrameTransport.lean` | `714` | **Main Chain (`G2.45b` — Novel Pure-Discrete MUR `v5` Promotion & Frame Transport, `0` `ℝ`/`ℂ` imports `LAW-4`):** `murUpperPrimeBank_full_lpf_balance` (`UpperRasterMUR`), `exists_square_horizon_stage` & `native_last_source_square_lt_cube` (`SquareHorizonStage`), `promotion_candidates_add_earlier_owners_eq_supply` / `last_source_failure_card_le_guarded` / `square_horizon_guarded_capacity_winner` (`LastSourceCapacity`), `rowCreditCap_insert_balance` / `creditCap_admission_path_balance` (`CreditBankGrowth`/`PromotionOwnerLedger`/`CreditAdmissionBound`), & `upperPrimeBank_frame_card_balance` / `retained_donor_transport_bundle` (`MURFrameTransport` decoupled from `ℝ`) (`5` pub defs, `25` pub thms, `8/8` axioms clean) | PASS (`8,366` jobs, `-D warningAsError=true`) |
| `Goldbach/Research/PairedContinuation/Batch11BilateralJSmallStrataAndCoupledVariance.lean` | `585` | **Main Chain (`G2.45c` — Batch 11 `T1b`/`T2a`/`T3` Constructive `J_small`, Stratified Cauchy–Schwarz `H1` Floor & Coupled Per-Hit Variance, `0` `ℝ`/`ℂ` imports `LAW-4`):** Constructive late-divisor twin credit `jSmallOfCutoff` & `twin_h1_survival_of_jSmall`, partitioned Fréchet identity (`frechet_marginal_and_partition_refinement`), pure-`ℚ` weighted Cauchy–Schwarz & disjoint-stratum Legendre `H1` variance floor (`disjoint_stratum_weighted_cs_Q`, `legendre_hybrid_stratum_prime_hit_floor`), `coupledPerHitCoeff_mono`, `coupled_budget_sum_le_greedy_sorted`, & `cross_lag_upper_semiprime_hit_conservation` (`3` pub defs, `10` pub thms, `10/10` axioms clean) | PASS (`8,366` jobs, `-D warningAsError=true`) |
| `Goldbach/Research/PairedContinuation/Batch12BlockOccupancyAndGroupedVetoTransfers.lean` | `653` | **Main Chain (`G2.46a` — Batch 12 `T1`/`T2b` Block Occupancy, Balanced First-Kill Cap, Grouped Veto & Twin Disjoint CRT Survival, `0` `ℝ`/`ℂ` imports `LAW-4`):** Dyadic head-block tiling bijection (`dyadic_head_block_index_iff`), sub-tiling coarsening (`dyadic_subtiling_coarsening_iff`), `block_occupancy_and_grouped_union_bounds`, certified max-gap ceiling (`maxStep_anchoredTile_le_blockGapCeiling`) + balanced split `two_mul_le_balanced_split` (`deleteEnergyGainNat_le_balanced_split_of_blocks`), `batch12_stagewise_block_survival_receivers` wired into `G2.44`, `groupedVeto_exact_and_sound`, `groupedVeto_mono_insert`, & `disjoint_pair_partition_groupedVeto_and_twin_floor` wired into `G2.41a`/`G2.45c` (`4` pub defs, `11` pub thms, `10/10` axioms clean) | PASS (`8,370` jobs, `-D warningAsError=true`) |
| `Goldbach/Research/PairedContinuation/Batch12PrimePeelingAndGrowingWaveTransfers.lean` | `338` | **Main Chain (`G2.46b` — Batch 12 `T2a`/`T3`/`T4` Top-`k` Prime Peeling Hybrid `H1`, Normalized Concentration `κ̃_C ≥ 1`, Growing-Wave Alignment/Radical Coprimality & `GB-GUARD-17`, `0` `ℝ`/`ℂ` imports `LAW-4`):** `peeled_carrier_moment_identities`, `legendre_peeled_plus_stratum_hybrid_floor` wired into `G2.45c`, `normalized_composite_concentration_ge_one`, `odd_width_reflection_aligned_fullWave`, `growing_width_open_gap_survival_transfer`, `shared_radical_coprime_iff`, `rough_semiprime_mod_zero_empty`, & `gb_guard17_unsplit_mod_min_zero_vs_nonresonant` (`0` pub defs, `8` pub thms, `8/8` axioms clean) | PASS (`8,370` jobs, `-D warningAsError=true`) |
| `Goldbach/Research/PairedContinuation/SignedPvenFoldLedger.lean` | `268` | **Promoted Clean-Spine (`G2.34` `H3`, `0` quarantined imports!):** Decoupled from `ForwardBitmapStepping` (imports ONLY canonical `#131` & `#140`); `8/7/6` Mod-30 square-immune lane split, `signedFrameWinners` two-band classifier, reflected prime-square gap, & same-owner sync (`10` pub thms) | PASS (`-D warningAsError=true`, `0` forbidden) |
| `Goldbach/Research/PairedContinuation/MixedOwnerRootFold.lean` | `107` | Smaller-frame Goldbach pairs $\to$ constructive off-diagonal `|CC|` double-composite credit (`mixed_credit_from_frames`, `47/47` hits at $M = 10^{10}$; `3` thms) | PASS (`0` forbidden) |
| `Goldbach/Research/PairedContinuation/TwoSourceReplay.lean` (+ `Witness.lean`) | `551` + `93` | `5`-copy two-prime clearance, exact $qh$ double-strike count, exact `p ≥ N` $\le 2$-predecessor first-incidence theorem (`exact_short_prior_cover`, `1` prior on one-sided upper tail) + trillion-scale Lucas witness (`19` thms) | PASS (`0` forbidden) |
| `Goldbach/Research/PairedContinuation/ScreenedRotorFold.lean` | `319` | Auxiliary $K_5(z)$ fifth-contributor cutoff (`323,323` at $z=5$, `6,678,671` at $z=13$; `10` thms) | PASS (`0` forbidden) |
| `Goldbach/Research/OffsetTimingReciprocalWave.lean` | `871` | **Promoted `LAW-5`-Clean (`0` `maxRecDepth` overrides!):** Exact reciprocal-wave offset-timing & 4-band split (`44` declarations preserved, balanced binary-tree `noOddDivTree` & chunked `auditScanLoop`, zero breaking changes across all downstream importers) | PASS (`-D warningAsError=true`, `0` overrides) |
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

## 2. Antigravity's Cleanest Proposed Routes (`A1`–`A4`)

### Route A4 *(New Top-Ranked Synthesis)* — Unfolding-Free `G3` Slot-Inverted `PA-PA` Convolution + Overlapping Middle Core & Reset-Circle Renewal (`H → 1.5 H`)
- **Foundation:** Directly unifies Jesse's locked 5-block pure `PA-PA` engine (**Appendix `A.1`, `A.3`, `A.4`, `A.5`, `A.6`**) + **Overlapping Middle Core & Reset-Circle Circularity (`A.7`)** with our compiled `LAW-5`-clean base (`Stage23DonorWindow.lean` through `223,093,290` + [Mod12BilateralWaveAndGram.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/PairedContinuation/Mod12BilateralWaveAndGram.lean)).
- **Why This Is Now the Cleanest Universal Route Available:**
  1. **One Universal Window for All 6 Mod-12 Rails (`E00..E10`):** Fix $X = 120\lfloor E/1200 \rfloor$, $c = E - 10X \in [0, 1200)$, and build two independent `5! = 120`-snapped pure `P-A` rasters $L^{\mathrm{PA}} = \mathcal{P}_{120}[X, 2X)$ and $U^{\mathrm{PA}} = \mathcal{P}_{120}[8X, 9X)$ — OR use the single persistent **Overlapping Middle Core** $C(H) = \mathcal{P}[H/4, 3H/4)$ (width $X = H/2$, retaining $\ge 99.99\%$ of bits across resets via [ForwardBitmapStepping.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/ForwardBitmapStepping.lean#L221-L257)). Both arms have guaranteed linear width ($\asymp E/10$ or $H/2$), so prime supply $\asymp \frac{X}{\log E}$ is unconditionally guaranteed forever with **zero prime-gap / Legendre dependence** and **zero partial-screen composite leakage**.
  2. **Exact Reset-Circle Coupling & `99.08%` Factorial-Harmonic Concentration (`A.7`):** Wrapping $C(H) = \mathcal{P}[H/4, 3H/4)$ onto the exact factorial reset circle $\mathbb{Z}/X\mathbb{Z}$ ($X = H/2$, `5! | X`) gives the exact pre-reset/post-reset coupling
     $$(C *_{\mathbb{Z}/X\mathbb{Z}} C)(c) \;=\; W_C\!\left(\tfrac{H}{2} + c\right) + W_C(H + c) \;=\; \frac{|C|^2}{X} + \frac{1}{X}\sum_{\xi=1}^{X-1} |\widehat{C}(\xi)|^2 \cos\!\left(\frac{2\pi \xi c}{X} + 2\theta(\xi)\right),$$
     whose DC term is literally $|C|^2 / X$ and where **`99.08%`** of the circular convolution energy at `H = 2,400` (`X = 1,200 = 10 × 5!`) lives strictly inside the `5! = 120` reset harmonics (`q | 120`).
  3. **Exact Zero-Unfolding Extraction + Uniform $O(1)$ Leakage Ceiling:** $\mathcal{C}_{120,E}^{\mathrm{int,PA}}(\eta) = \frac{1}{X}(z\partial_z - (E - X))\big|_{z=1} \mathcal{P}_{120,E}^{\mathrm{int,PA}}(z; \eta) = N_E^+ \eta^{+1} + N_E^- \eta^{-1}$ isolates $N_E$ identically from the paired pre-reset/post-reset term — and in `G3`, $N_{E-X} \le 320$ is uniformly $O(1)$ for all $E \to \infty$ (since $c < 1{,}200$ forever) while average $N_E \asymp \frac{X}{(\log X)^2} \to \infty$.
  4. **Self-Contained Quadratic Renewal:** Extending $H \mapsto 1.5 H$ (or $H \mapsto H + (X - 1)!$) uses $\Phi_{0 \to t}$ (`A.3`) with zero primes outside $[3, H)$ because $\sqrt{1.5 H} \ll H$, and upgrades cleanly to $\mathrm{lcm}(N!, (P_n\#)^2)$ (`#037` + `#038`) for simultaneous $\chi_4$ + Mod-30 + 2nd-timing ($p^2$) locks.
- **Single Remaining Condition (`Gate A4` — Anti-Avoidance / Non-Zero Convolution Floor):**
  Prove uniformly for every $X = 120 k \ge 22{,}309{,}320$ and every even shift $c \in [0, 1200)$ that the isolated target-$E$ `PA-PA` convolution (separated cleanly from $E - X$ / $H/2 + c$) cannot drop from its $\asymp \frac{X}{(\log X)^2}$ mean down to `0`:
  $$N_{10X+c} \;=\; \mathcal{C}_{120,\,10X+c}^{\mathrm{int,PA}}(1) \;\ge\; 1$$
  *(equivalently, prove that the exact `5!`/major-arc standing-wave main term $\asymp \mathfrak{S}(E)\frac{X}{(\log X)^2}$ strictly dominates the `< 1%`-energy minor-arc fluctuation across every individual shift $c$ — not just on average).*

---

### Route A1 — Zero-Overlap Aligned-Child `V_b^{child}` + Extremis Fractional-Wave One-Arm Ratchet (`E00/E06` & `E04/E10`)
- **Compiled Base:** [Mod12ZeroOverlapChildMUR.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/PairedContinuation/Mod12ZeroOverlapChildMUR.lean) (`childVb_zero_overlap_exact_identity`, `threeven_childVb_signed_owner3_split`, `interior_childVb_single_ray_and_E04_sqFree`).
- **Mechanism:**
  1. **3-Pair Mod-12 Split (`A.7 §2`):** Separate `3!`-Anchor (`E00/E06`, Owner-3 shadow = `0`, both Mod-6 rails open $\implies \sim 2\times$ survival), Extremis Fractional-Wave (`E04/E10`, `8/8` square-immune `R5/R11`), and Square Group (`E02/E08`, `R1` rough squares).
  2. **Outside-In Fractional-Wave Ratchet (`A.7 §2`):** Instead of materializing the full interior, pair the fixed Wave-0 sliver $F_{\mathrm{ext}} = \mathcal{P}_A[3, W_{\mathrm{ext}})$ (repeating `100%` verbatim!) against the single reflected upper sliver $R_{\mathrm{ext}}(H) = \mathcal{P}_A[H - W_{\mathrm{ext}} + 3, H - 1]$ (`90–95%+` retention per reset, zero newly appended $\Delta$-cap bits needed inside the Repeating Middle $[\Delta, W_{\mathrm{ext}} - \Delta)$, and pure `ℕ`-safe forward/reverse transpose). On `7!`, just `6! = 720` (`0.07%` of $10^6$) clears all `240,801` evens with `0` misses; on `V_b^{child}(E)` ($b = \lfloor \sqrt{E - 5}/2 \rfloor$, $A_{\mathrm{child}}(E) = 120\lfloor(E - 5)/480\rfloor$), all four overlap terms vanish identically ($R_L = R_U = N_{CC} = b_{\mathrm{res}} = 0$):
     $$|G(V_b)| + \sum_{\substack{b < q \le Q \\ q \nmid E}} |H_{+,q}(V_b)| = |V_b|.$$
  3. Every tail hit maps injectively to an upper semiprime $u = qr \in (E - A, E - 5]$ with $b < q \le Q$, $q \le r$, $r$ prime, $\gcd(qr, E) = 1$. On Threevens tested up to $2 \times 10^6$, even the 1D upper bound $\mathrm{ALL\_semi}(E)$ stays strictly below $|V_b(E)|$ at ratio `0.29–0.64`.
- **Single Remaining Condition (`Gate A1`):** Prove a deterministic lower bound on $|V_b^{child}(E)|$ beating $\sum_{b < q \le Q,\, q \nmid E} |H_{+,q}(V_b)|$ (or prove the Extremis Repeating Middle $(F_{\mathrm{ext,mid}} \land \mathrm{shift}_s(R_{\mathrm{ext,mid}})) \ne 0$ for every lag $s \in [0, k - 1]$) for all even $E > 223{,}093{,}290$.

---

### Route A2 — Clipped `F7–F13` Mirrored Orthogonal Depth-Band Gram + Shell Shadow Moments
- **Compiled Base:** [Mod12BilateralWaveAndGram.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/PairedContinuation/Mod12BilateralWaveAndGram.lean) (`bilateralWaveCountNat_eq_card_filter`, `mirrored_depthBand_gram_bilinear_identity`, `mirrored_gram_complete_period_orthogonality`, `mirrored_ramanujan_and_local_survival`) + [ShellShadowMoments.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/MirroredMUR/ShellShadowMoments.lean) + [OrderedVoidTransfer.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/MirroredMUR/OrderedVoidTransfer.lean) + [RailCofactorPrefix.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/MirroredMUR/RailCofactorPrefix.lean).
- **Mechanism:**
  1. Pair exact `6! → 1!` factorial telescoping tiles (`A.4`) with **positive-definite quadratic / second-moment forms** instead of linear inclusion-exclusion:
     - Quadratic shadow moment floor (`ShellShadowMoments.shell_shadow_moment_floor`):
       $$\sum_{n \in D} \bigl(m(n)^2 + 2 m(n)\bigr) \le 3 \cdot |\text{pairs}(T)|, \qquad m(n) \in \{-2, -1, 0, 1\}.$$
     - Exact `F7–F13` Mirrored Orthogonal Depth-Band Gram bilinear law on any clipped window $[t_{\min}, t_{\min} + J)$, with complete-period orthogonality (`0` for $p \ne q$, $+p(p-1)$ for $p \mid E$, $-p$ for $p \nmid E$) and exact local Ramanujan survival $p \cdot \mathrm{surv}_p(E) = (p - 1)^2 + c_p(E)$.
  2. Use exact shadow-debit recovery (`SpatialVoidMargin.shadow_debits_recover_prime_count`) and owner-specific reciprocal wheels (`RailCofactorPrefix.reciprocal_wheel_exact_on_bank`) to squeeze false-charge shadows out of $m(n)$.
- **Single Remaining Condition (`Gate A2`):** Prove $0 < \sum_{n \in D} (m(n)^2 + 2 m(n))$ (or exact clipped Gram positivity with controlled boundary-phase cancellation) on an explicit donor bank $D$ for all even $E > 223{,}093{,}290$.

---

### Route A3 — Primorial Tail Sparsity + Off-Tail Mod-12 Folded Shell Head / Moving-Donor Continuation
- **Compiled Base:** [PrimorialTailDensity.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/MirroredMUR/PrimorialTailDensity.lean) (`earlier_tail_uniformly_sparse`, `matched_pair_of_head_fraction`) + [ShellPrimorialBisection.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/MirroredMUR/ShellPrimorialBisection.lean) (`folded_winner_off_tail_rails`) + [MovingDonorWindow.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/MirroredMUR/MovingDonorWindow.lean) (`two_distance_continuance`) + [Stage23DonorWindow.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/MirroredMUR/Stage23DonorWindow.lean).
- **Mechanism:**
  1. Earlier-tail density $|T_S|/L \to 0$ is **already proved unconditionally** (`earlier_tail_uniformly_sparse`: for every $k$, $k \cdot |T_S| < L$ eventually).
  2. On any reflected odd shell head, off-tail mod-12 rails force a Goldbach winner (`folded_winner_off_tail_rails`) as soon as the paired head fraction stays strictly above $2 |T_S| / L$ (`matched_pair_of_head_fraction`), OR on the moving-donor bitmap step `P → Q`, two `q`-distinct surviving old-bitmap donors in `[q², r²)` force zero bitmap remainder (`bitmapRemainder P s = 0`).
- **Single Remaining Condition (`Gate A3`):** Prove symbolically for abstract $E > 223{,}093{,}290$ that either `2 * k * |T_S| < |pairedShellHead|` (positive head-fraction floor beating the already-proved $o(1)$ tail) OR two `q`-distinct surviving old-bitmap donors exist in `[q², r²)` at every composite step.

---

## 3. Jesse's Protected Routes (`J1`, `J2`, `J-ESC`)

> **Strict Handling Protocol ("Difference-of-Squares Rule"):**
> - **DO NOT** reduce, telescope away, or substitute static certificates for any formula in `J1, J2, ...` unless Jesse explicitly approves the reduction step.
> - **STEP 1 FIRST:** Generate the exact recursive / stepwise MUR formula **verbatim** as Jesse designs it (keeping the operational form intact, just like an uncollapsed difference-of-squares stepping form).
> - **STEP 2 SECOND:** Inspect the generated formula directly (symbolically + Python exact verification) to find the natural algebraic reduction that removes the recursion *without losing the operational handle*.
> - **STEP 3 LAST:** Formalize in Lean only after Steps 1 & 2 close cleanly on paper and in Python — keeping the resulting Lean implementation lean, mean, and strictly `LAW-5`-clean.

### Route J1 — 5-Block Pure `PA-PA` OMC Engine + Overlapping Middle Core & Reset-Circle Wave-Spawning (`H → 1.5 H` / `(X - 1)!`)
1. **Complete 5-Block Pure `PA-PA` Pipeline (Locked & Verified in Appendix `A.1`–`A.6`, with Full 6-Cardinality Conservation):**
   - `A.1` $P_n^2$ Pure-Arithmetic Pulse Generator (zero `gcd`, zero sieves, zero oracles)
   - `A.3` Wave-0 Superset $\mathcal{G}_0(N!) \xrightarrow{\Phi_{0 \to t}} \mathcal{G}_t(N!)$ Grid Transform (`p`-adic lock + rigid shift $\Delta_{q,e}(t) = (-tA)\bmod q^e$ + Upgraded $X^k$ Reciprocity + Quotient-Shear, quadratically self-contained up to $(N!)^2 - 1$)
   - `A.4` Exact RASTER Clipping $\mathcal{R}_A[a, b)$ & Full Factorial Telescoping (`5! = 120` minimal symmetry quantum / `6! → 1!`)
   - `A.5` **PA-PA-Only** OMC Superset (`G1` Midpoint, `G2` Extremis, `G3` Unfolding-Free Interior Convolution) + **Exact 6-Cardinality Conservation Ledger** ($|\mathcal{P}_{\mathrm{low}}| = W(E) + |A(E)|$ and $W(E) = |\mathcal{P}_{\mathrm{low}}| + |\mathcal{P}_{\mathrm{up}}| - |W_{\mathrm{win}}| + |\mathrm{CC}|$)
   - `A.6` Two-Step Variable-Window `StepOMC` ($A(E) = N(E)!$, $4 A(E) \le E$, $6 A(E) \le E$, exact intra-regime & factorial promotion laws)
2. **Unified One-Arm Ratchet & Repeating Middle Core (Both Midpoint Inside-Out AND Extremis Outside-In, `A.7`):**
   - **Midpoint (Inside-Out) One-Arm Ratchet:** Group 1 (`R`, upper bitmap reading backward from $H - 1$) stays pinned during $s = 0, \dots, k - 1$ ($E = H + 2 + 2s$) while ONLY Group 2 (`F`, lower bitmap reading forward from $3$) steps forward slot by slot (`F[s + j]`); on reset $H \mapsto H + \Delta$ ($\Delta = 2k$), `R` prepends $k$ new slots (`R_new[k + j] = R_old[j]`) and `F` resets to $s = 0$. The Repeating Middle Core $C(H) = [H/4, 3H/4]$ retains **$1 - \frac{\Delta}{2H} \to 100\%$** of bits verbatim, strictly grows by `$+\Delta/2$` every reset, and needs **zero newly appended cap bits** (verified `0` holes on `5!, 6!, 7!` with middle-core-only min `1 → 2 → 7 → 16 → 25`).
   - **Extremis (Outside-In) Fractional-Wave One-Arm Ratchet (`3!`-Anchor `E00/E06` & Extremis `E04/E10`; Square Group `E02/E08` next):** Materialize only two fractional slivers $W_{\mathrm{ext}} = f \cdot A(E)$ from the outer walls $(0, H)$: fixed Wave-0 sliver $F_{\mathrm{ext}}$ on $[3, W_{\mathrm{ext}} - 1]$ (**repeats `100.0%` verbatim forever!**) and reflected upper sliver $R_{\mathrm{ext}}(H)$ on $[H - W_{\mathrm{ext}} + 3, H - 1]$ (`retention = 1 - \Delta/W_{\mathrm{ext}}`, `90–95%+`). The Outside-In Repeating Middle $[\Delta, W_{\mathrm{ext}} - \Delta) \leftrightarrow (H - W_{\mathrm{ext}} + \Delta, H]$ uses **zero new $\Delta$-cap bits** and **zero outer primes $[3, \Delta)$**, supports a pure Lean-4 `ℕ`-safe **Reverse-Step Transpose** ($E = H - 2s$: $a = 3 + 2j, b = (H - 3) - 2(s + j)$), and cleared **all `240,801` evens in `[518,400, 1,000,000]` with `0` misses** using strictly the Repeating Middle (`0.07%–0.25%` of $10^6$ materialized!).
   - **Reset-Induced Circularity (`A.7 §3`):** Factorial resets lock backstep angles $\Delta_{q,e}(1) = (-A)\bmod q^e$ on $\mathbb{Z}/q^e\mathbb{Z}$ and couple pre-/post-reset targets on $\mathbb{Z}/X\mathbb{Z}$ via $(C *_{\mathbb{Z}/X\mathbb{Z}} C)(c) = W_C(H/2 + c) + W_C(H + c)$ (`99.08%` of energy in `5! = 120` reset harmonics at `H = 2,400`).
3. **THE SINGLE REMAINING CONDITION FOR `J1` (`Renewal Lemma(H)` — Sliding Self-Correlation Across Lags $s \in [0, k - 1]$):**
   > **Remaining Condition (`Renewal Lemma(H)` — Zero Isolated Holes):**
   > Prove uniformly for every $H \ge H_0$ (`223,093,290`) that across the One-Arm Ratchet lags $s \in [0, k - 1]$ ($\Delta = 2k$), the recycled Repeating Middle bitmaps (inside-out $C(H)$ for Midpoint, or outside-in $[\Delta, W_{\mathrm{ext}} - \Delta)$ for Extremis) leave **zero isolated even holes** inside $[H + 2, H + \Delta]$:
   > $$\forall s \in [0, k - 1], \qquad \bigl(F_{\mathrm{mid}} \land \mathrm{shift}_s(R_{\mathrm{mid}})\bigr) \;\ne\; 0 \qquad \bigl(\text{equivalently } W(H + 2 + 2s) \ge 1\bigr).$$
   > **Equivalent OMC Cardinality Form (`A.5`):** Prove $|A(E)| < |\mathcal{P}_{\mathrm{low}}|$ (equivalently $|\mathrm{CC}| > |W_{\mathrm{win}}| - |\mathcal{P}_{\mathrm{low}}| - |\mathcal{P}_{\mathrm{up}}|$) for every lag $s \in [0, k - 1]$ — remembering the airtight nuance: the underlying bitmaps $F_{\mathrm{mid}}, R_{\mathrm{mid}}$ repeat verbatim, while the relative lag $s$ advances by `+1` odd slot per $E \mapsto E + 2$.

### Route J2 — *(Active Work-in-Progress Slot for Jesse's Additional Mechanisms)*
- Reserved for Jesse's next pieces currently in development:
  - **Squarorial-Factorial Anchor Lift:** $A = (N!)^2$ or minimal combined anchor $A = \mathrm{lcm}(N!, (P_n\#)^2)$ (`1,800` at $N=5$, `3,600` at $N=6$, `176,400` at $N=7$), preserving 100% of `A.1`–`A.5` richness + $\chi_4$ lock + canonical `#037`/`#038` Squarorial 2nd-timing ($p^2$) lock.
  - **Gap Generator / Legendre Clipped Comparison:** Applying the clipped raster $\mathcal{R}_A[S^2 + 1, (S + 1)^2)$ (`A.4`) directly to the Gap Generator $\Delta_{\mathrm{P-A}}$ (`A.1 §5`) to rule out prime-free zero-runs of length $2S - 1$.
  - Any additional alignment / anti-avoidance mechanism Jesse supplies verbatim under the Difference-of-Squares Rule.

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
  3. **Full Unclipped Prime-Bitmap MUR Domain:** Because $p_2$ is allowed to cross `!0` into the negative primes, the MUR search window is **no longer clipped at $E/2$** — the MUR set becomes the **entire prime bitmap $[2, \infty)$**! Arbitrarily many **complete factorial/primorial wave periods** fit inside the legal search domain without ever wrapping out of bounds.
  4. **Existing Compiled Hooks Ready to Wire:**
     - `#149` `signedOMCTargetPair_trichotomy_across_bangZero` and `postBangZero_eight_of_eight_wheel_sqa_immune_of_mod_six_eq_two` (`8/8` Mod-30 wheel square immunity on $E \equiv 2 \pmod 6$).
     - [OrderedVoidTransfer.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/MirroredMUR/OrderedVoidTransfer.lean#L138-L149) `signed_pair_of_void_margin`.
     - [SignedDifferenceOffsets.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/MirroredMUR/SignedDifferenceOffsets.lean).
- **Single Remaining Condition (`Gate J-ESC`):** Prove for every even $E \ge 2$ that the unclipped prime bitmap $\mathcal{P}[2, \infty)$ cannot avoid its translate $\mathcal{P}[2, \infty) + E$ across an arbitrarily long window $[2, M)$ (i.e., `∃ p₁, IsSignedOMCTargetPair (E : ℤ) p₁` — strictly weaker than BOTH classical Binary Goldbach and Polignac's Conjecture, while genuinely open in standard number theory).

---

### Jesse's Routes — Active Working Log (`JR` Series)

| ID | Route | Step / Formula Description | Exact Uncollapsed Formula | Python Check | Status |
|---|---|---|---|---|---|
| `JR-00` | `J1` | 5-Block Pure `PA-PA` Engine (`A.1`–`A.6`) + `A.2` Flicker Multistrike + `A.5` 6-Cardinality Conservation + `A.7` One-Arm Ratchet & Reset Circle + `A.9` Void-Cardinality Polynomial | **Compiled in [FactorialCosetOMCRatchet.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/PairedContinuation/FactorialCosetOMCRatchet.lean)** (`818`L, `18/18` axioms clean, `-D warningAsError=true`) | `0` mismatches + `499,953/499,953` sweep + **`99.08%`** `5!`-harmonic energy | **Compiled & Verified (`LAW-5`)** |
| `JR-01` | `J1` | Overlapping Middle Core + One-Arm Ratchet Repeating Middle (`Midpoint` & `Extremis`) + Exact 3-Way Survival Equivalence & Factorial-Coset Capstones | `jesse_three_way_survival_equivalence` + `FactorialCosetSteppingSurvivalGate` anchored at `(7!)² = 25,401,600` & `(6!)² = 518,400` | `0` holes across `4!..20160`; `240,801/240,801` `7!` Extremis sweep | **Compiled; Hanging Stepping Lemma Ready for Discharge** |
| `JR-02` | `J1` | 3-Pair Mod-12 Split & Square Group (`E02/E08`) Progressive $M_N = 4 W_N$ Exponential Square Extinction (`2^{-\pi(N)}`) + Polymorphic `+6/-6` Ratchet (**All 4 `A.8 §4.1` Restorations Complete**) | **Compiled in [Mod12SquareGroupExtremisCert.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/PairedContinuation/Mod12SquareGroupExtremisCert.lean)** (`679`L, `14/14` axioms clean, `-D warningAsError=true`) | `E02/E08` sweep `0` misses through `25.4M` & `8!` | **Compiled (`LAW-5`); Hanging Ladder Gate Ready** |
| `JR-03` | `J2` | Additional work in progress (Squarorial-Factorial lift $\mathrm{lcm}(N!, (P_n\#)^2)$, Gap Generator / Legendre clipped raster $\mathcal{R}_A[S^2+1, (S+1)^2)$, K-orial band isolation, etc.) | *(Reserved — verbatim under Difference-of-Squares Rule)* | — | **In Progress** |
| `JR-04` | `J1 / Main Chain` | Burau Anchored Max-Gap (`P3-E07`) & Quadratic Gap-Energy (`P3-E08`) Semiprime Exclusion + Unconditional Opposite-Leg Dual Cayley Channel-5 Endpoint Decoder (`F01–F03`, `T01–T04`, `B03`) wired directly into `FactorialCosetOMCRatchet` capstones at `(7!)²` & `(6!)²` | **Compiled in [BurauAnchoredSemiprimeExclusion.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/PairedContinuation/BurauAnchoredSemiprimeExclusion.lean)** (`553`L, `14/14` clean) & **[DualCayleyEndpointDecoder.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/PairedContinuation/DualCayleyEndpointDecoder.lean)** (`598`L, `14/14` clean, `-D warningAsError=true`) | `ES-Calculations-Research` verified (`P3-E07/E08`, `F01–F03`) | **Compiled in Main Proof Chain (`G2.31`); Hanging Gate Open** |
| `JR-SUP-01` | `Support/` | Staged Archive Bridges (MUR Fixed-Leg Anti-Shield, `R1–R10` Four-Slack, Same-Owner Return, Deterministic MUR, Vertical Shield, `P_{n+1}` V12/V17, Secant Chords, Dual-Role Semiprime, Mod-420 Cube-Pincer `48/210`, Exact First-Pair Extractor, Cassini/Pisano-240) | **Compiled in [MURAndShieldArchiveBridges.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/PairedContinuation/Support/MURAndShieldArchiveBridges.lean)** (`402`L, `12/12` clean) & **[SecantAndSemiprimeArchiveBridges.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/PairedContinuation/Support/SecantAndSemiprimeArchiveBridges.lean)** (`575`L, `12/12` clean, `-D warningAsError=true`) | `109` unique archive docs verified | **Staged in `Support/` (`G2.31`, Ready for Selective Wiring)** |
| `JR-ESC-01` | `J-ESC` | Quarantined `ℕ ↪ ℤ` full-bitmap Signed Goldbach Escape Hatch across `!0` (`SignedGoldbachTarget`, unclipped complete-wave residue balance, `#149` `8/8` Mod-30 immunity) | **Compiled in [SignedGoldbachEscapeHatch.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/PairedContinuation/SignedGoldbachEscapeHatch.lean)** (`279`L, `8/8` axioms clean, `-D warningAsError=true`) | `E = 2` (`5 - 3`) + all even `< (7!)²` certified | **Staged & Compiled (Quarantined Hatch)** |

---

## 4. Side-by-Side Milestone & Remaining-Condition Comparison

| Milestone | Route A4 *(Top Synthesis: `G3` + `H→1.5H`)* | Route A1 (`V_b^{child}` + `G2`) | Route A2 (`F7–F13` Gram + Shadow Moments) | Route A3 (`Tail Sparsity` + `Shell Head`) | Route J1 (**Jesse's `H→1.5H` Spawning**) | Route J-ESC (**Quarantined `ℤ` Hatch**) |
|---|---|---|---|---|---|---|
| Domain & Quarantine | Pure `ℕ` (`p₁, p₂ > 0`) | Pure `ℕ` (`p₁, p₂ > 0`) | Pure `ℕ` (`p₁, p₂ > 0`) | Pure `ℕ` (`p₁, p₂ > 0`) | Pure `ℕ` (`p₁, p₂ > 0`) | **Quarantined `ℕ ↪ ℤ`** (`p₂ ∈ ℤ` via `!0`) |
| Contiguous verified base (`≤ 223,093,290`) | Compiled | Compiled | Compiled | Compiled | Compiled | Compiled (`Pre-!0` + `E=2` via `5-3`) |
| Prime supply on arms | **Solved** ($\asymp X/\log E$) | Needs $\|V_b\|$ lower bound | Needs donor bank $D$ | Tail $o(1)$ **Solved** | **Solved** ($\asymp H/\log H$) | **Unclipped** $[2, \infty)$ |
| Exact `PA-PA` generating formula | **Locked (`A.1`–`A.7`)** | Compiled (`childVb`) | Compiled (`F7–F13` + `m²+2m`) | Compiled (`earlier_tail_uniformly_sparse`) | **Locked (`A.1`–`A.7` + `JR-01`)** | **`#149` `IsSignedOMCTargetPair` Ready** |
| **Single Remaining Condition** | **`Gate A4`:** $N_{10X+c} \ge 1$ for all $c \in [0, 1200)$ (no rogue zero-shift) | **`Gate A1`:** $\|V_b^{child}\| > \sum \|H_{+,q}(V_b)\|$ | **`Gate A2`:** $\sum (m^2+2m) > 0$ or clipped Gram $> 0$ | **`Gate A3`:** head fraction $> 2\|T_S\|/L$ or 2 donors | **`Renewal Lemma(H)`:** zero isolated even holes in $\mathcal{P}[3, H)+\mathcal{P}[3, H) \cap [H, 1.5 H]$ | **`Gate J-ESC`:** $\mathcal{P}[2,\infty) \cap (\mathcal{P}[2,\infty)+E) \ne \emptyset$ |
| Lean-and-Mean unconditional closure | Open | Open | Open | Open | Open | Open (quarantined `ℤ` target) |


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


---

### A.4 The RASTER Clipping Function & Full Factorial Telescoping (`\mathcal{R}_A[a, b)`)

**Purpose:** Preserves **100% of the FTDM coordinate richness** (every coordinate $(t, r)$, valuation vector $\{v_p\}$, canonical RSC and $(k, j_0, \ell, s; B)$, 13-species class, $\mathrm{LPF}/\mathrm{GPF}$, $\chi_4$, rational Catalan weight $\chi_4(n)/n^2$, and occupancy tensor $\mathcal{T}_{t,r,q,e}$) while clipping the transformed coset grid onto any target window $[a, b)$ — enabling exact clipped comparison for both **Goldbach** (mirrored OMC rasters) and **Legendre** (clipped square shells $(S^2, (S+1)^2)$).

#### 1. Exact Prefix-Subtraction Raster $\mathcal{R}_A[a, b)$ (`100%` Richness Preserved)
Fix any factorial anchor $A = N!$ (e.g., $A = 5! = 120$) and any half-open sample interval $[a, b)$ with $0 \le a \le b$. Let $\mathcal{R}_A(x)$ be the full transformed FTDM coordinate grid on $[0, x)$ produced by $\Phi_{0 \to t}$:
$$\mathcal{R}_A[a, b) \;=\; \mathcal{R}_A(b) \setminus \mathcal{R}_A(a).$$
**Exact Additive Conservation Across Every Richness Layer:** Because FTDM coordinates are disjoint physical integers, every additive functional $\mathcal{M}$ — every 13-species count $N_\tau$, every 6-marker polynomial $\mathcal{F}_n(z; \mathbf{u}, a)$, every Catalan mass sum $\sum \chi_4(n)/n^2$, every depth-band sum $\sum \mathcal{H}_{q,e}$, and every Flicker pulse count $C_{q,e}$ — obeys exact subtraction:
$$\mathcal{M}\bigl(\mathcal{R}_A[a, b)\bigr) \;=\; \mathcal{M}\bigl(\mathcal{R}_A(b)\bigr) - \mathcal{M}\bigl(\mathcal{R}_A(a)\bigr).$$

#### 2. Zero-Unfolding Per-Slot Wave Clip (Direct Lean-$\mathbb{N}$-Safe Derivation)
Write both endpoints in exact $A$-wavelength coordinates:
$$a = t_a A + r_a \quad (0 \le r_a < A), \qquad b = t_b A + r_b \quad (0 \le r_b < A).$$
For every residue slot $r \in [0, A)$ (or every coprime coset slot $r \in U_A$), membership in $[a, b)$ reduces to one exact, Lean-$\mathbb{N}$-safe wave-index bracket with zero negative subtraction:
$$a \le tA + r < b \;\Longleftrightarrow\; t_{\min}(a, r) \le t < t_{\max}^{\mathrm{excl}}(b, r),$$
$$t_{\min}(a, r) := t_a + [r < r_a], \qquad t_{\max}^{\mathrm{excl}}(b, r) := t_b + [r < r_b], \qquad J_A(a, b; r) := t_{\max}^{\mathrm{excl}}(b, r) - t_{\min}(a, r).$$
Since $a \le b$ unconditionally implies $t_{\min}(a, r) \le t_{\max}^{\mathrm{excl}}(b, r)$ for every $r \in [0, A)$, the wave count $J_A(a, b; r) \ge 0$ never underflows in $\mathbb{N}$.
1. **Direct Clipped Grid Assembly (zero prefix scanning of $[0, a)$):**
   $$\mathcal{R}_A[a, b) \;=\; \bigsqcup_{r \in [0, A)} \bigl\{\,\Phi_{0 \to t}\bigl(\mathcal{G}_0(r)\bigr) \;:\; t_{\min}(a, r) \le t < t_{\max}^{\mathrm{excl}}(b, r)\,\bigr\}.$$
2. **Direct Clipped Flicker Pulse Count (Identical to Prefix Subtraction):** For any prime power $q^e$ (incorporated or external), $g = \gcd(A, q^e)$, $T = q^e / g$, phase $\beta \in [0, T)$:
   $$C_{q,e}[a, b; r] \;=\; C_{q,e}\bigl(0, t_{\max}^{\mathrm{excl}}(b, r); r\bigr) - C_{q,e}\bigl(0, t_{\min}(a, r); r\bigr) \;=\; [g \mid r]\left(\left\lfloor \frac{t_{\max}^{\mathrm{excl}}(b, r) + T - 1 - \beta}{T} \right\rfloor - \left\lfloor \frac{t_{\min}(a, r) + T - 1 - \beta}{T} \right\rfloor\right).$$

#### 3. Wavelength Snapping (`5! = 120`) & Full Factorial Telescoping (`6! → 5! → 4! → 3! → 2! → 1!`)

**Factorial Symmetry Quantum Table (`5! = 120` is the minimal full-symmetry quantum):**
| Factorial Wavelength $k!$ | Coprime Slots $\varphi(k!)$ | $4 \mid k!$ ($\chi_4$ Sign Lock) | $12 \mid k!$ (4-Rail Mod-12 Balance) | $30 \mid k!$ (Mod-30 Wheel `#140`) | Exact Symmetry Locked per Wave |
|---|---:|---|---|---|---|
| `3! = 6` | `2` | No | No | No | Mod-6 odd coprime pair `{1, 5}` only |
| `4! = 24` | `8` | **Yes** (`4+ / 4-`) | **Yes** (`2` per rail) | No | Exact $\chi_4$ balance + 4-rail Mod-12 symmetry |
| `5! = 120` | `32` | **Yes** (`16+ / 16-`) | **Yes** (`8` per rail) | **Yes** (`4 × U_30`) | **Minimal full-symmetry quantum (all 3 locked)** |
| `6! = 720` | `192` | **Yes** (`96+ / 96-`) | **Yes** (`48` per rail) | **Yes** (`24 × U_30`) | `6 × 5!`, plus locks $v_2 \le 3$ and $v_3 \le 1$ across waves |

- **Mode A — Pure Wavelength-Snapped Symmetric Clipping ($A = 5! = 120$, or $4! = 24$, or $6! = 720$):**
  Snap $[a, b)$ to exact $A$-boundaries so every slot $r$ has identical wave count $J$ (zero partial-wave distortion):
  - **Inscribed (Inner) Symmetric Raster:**
    $$a_+ = \bigl(t_a + [r_a > 0]\bigr)A, \qquad b_- = t_b A, \qquad \mathcal{R}_A^{\mathrm{in}}[a, b) = \bigsqcup_{t = t_a + [r_a > 0]}^{t_b - 1} \mathcal{G}_t(A).$$
  - **Circumscribed (Outer) Symmetric Raster:**
    $$a_- = t_a A, \qquad b_+ = \bigl(t_b + [r_b > 0]\bigr)A, \qquad \mathcal{R}_A^{\mathrm{out}}[a, b) = \bigsqcup_{t = t_a}^{t_b + [r_b > 0] - 1} \mathcal{G}_t(A),$$
    with exact residual edge caps $\mathcal{E}_L = [a_-, a)$ and $\mathcal{E}_R = [b, b_+)$ kept explicitly separate.
- **Mode B — Exact Factorial Telescoping (`6! → 5! → 4! → 3! → 2! → 1!`):**
  Because $1! \mid 2! \mid 3! \mid 4! \mid 5! \mid 6!$ is a strict divisibility tower (every $(k+1)!$ is exactly $(k+1)$ copies of $k!$), any interval $[a, b)$ telescopes uniquely into a minimal disjoint union of **complete, aligned factorial waves**:
  1. **Left Climb ($k = 1 \to 2 \to \dots \to K - 1$):** Starting at $\mathrm{cur} = a$, while $(k+1)! \nmid \mathrm{cur}$, emit
     $$n_k^L = \min\!\left(\frac{(k+1)! - (\mathrm{cur} \bmod (k+1)!)}{k!},\; \left\lfloor \frac{b - \mathrm{cur}}{k!} \right\rfloor\right)$$
     complete aligned $k!$-waves (at most $k$ waves at level $k!$), advancing $\mathrm{cur} \leftarrow \mathrm{cur} + n_k^L \cdot k!$.
  2. **Symmetric Core ($k = K$, e.g., $6! = 720$ or $5! = 120$):** Emit $n_K = \lfloor (b - \mathrm{cur}) / K! \rfloor$ complete aligned $K!$-waves across the interior.
  3. **Right Descent ($k = K - 1 \to \dots \to 1$):** Decompose the remaining right tail by $n_k^R = \lfloor (b - \mathrm{cur}) / k! \rfloor \le k$ complete aligned $k!$-waves at each level down to $1!$.
  Every emitted tile $[t_0 \cdot k!, (t_0 + n) \cdot k!)$ is strictly $k!$-aligned and complete ($k \ge 5 \implies$ Mod-30 + Mod-12 + $\chi_4$; $k = 4 \implies$ Mod-12 + $\chi_4$; $k = 3 \implies$ Mod-6).

#### 4. Verified Exact Checkpoints
- **Per-slot clip & pulse subtraction:** Verified `100%` exact across $A \in \{6, 24, 120, 720\}$ — `Direct scan == Prefix subtraction == Direct clipped C_{q,e}` with zero $\mathbb{N}$-underflow on both incorporated and external primes.
- **Richness conservation on `[155, 895)` at `A = 5! = 120`:** `740` cells, `P-A = 118 (= 154 - 36)`, exact species-by-species subtraction across all 13 species, and exact rational Catalan sum difference `-0.0000204546...`.
- **Factorial telescoping (`6! → 1!`) on `[155, 895)` (width `740`):** Splits into `8` complete aligned factorial tiles (`81.1%` in complete `5! = 120` waves, `97.3%` in $\chi_4$-locked $\ge 4!$ waves, `99.7%` in Mod-6-locked $\ge 3!$ waves): `[155, 156) (1×1!) ⊔ [156, 168) (2×3!) ⊔ [168, 240) (3×4!) ⊔ [240, 840) (5×5!) ⊔ [840, 888) (2×4!) ⊔ [888, 894) (1×3!) ⊔ [894, 895) (1×1!)`.
- **On `[144, 1584)` (width `1,440`, aligned to `4! = 24`):** Telescopes into `5` tiles (`4×4!, 4×5!, 1×6!, 1×5!, 1×4!`) — `100%` $\chi_4$-locked and Mod-12-balanced with zero 1-unit or 2-unit fragments.


---

### A.5 The PA-PA-Only OMC Superset & Three Certificate Complement Generators (Repaired — Zero Composites)

**Purpose & Correction:** Because the transformed, clipped RASTER $\mathcal{R}_A[a, b)$ (`A.1` + `A.3` + `A.4`) is **already 100% accurate**, Subset 3 of the OMC Superset operates **strictly on the pure `P-A` channel** — **zero `P-2`s, zero `SQ-A`s, zero partial $z$-rough / $b$-rough downgrades, and zero composites anywhere in the complement**. Every `1 & 1` hit between $\mathcal{P}_A^{\mathrm{low}}$ and $\mathcal{P}_A^{\mathrm{up}}$ is a certified `P-A / P-A` Goldbach pair.

#### 1. The PA-PA-Only OMC Superset with Full OMC Cardinality Conservation (Anchored on $A = 5! = 120$)
Extract the exact prime channel of any clipped raster $\mathcal{R}_A[a, b)$ directly from Subset 1:
$$\mathcal{P}_A[a, b) \;=\; \bigl\{\, x \in \mathcal{R}_A[a, b) \;:\; \tau(x) = \mathrm{P\text{-}A} \,\bigr\} \qquad \bigl(\Omega(x) = \omega(x) = 1,\; (k, j_0, \ell, s; B) = (1, 0, 0, 0; 0)\bigr).$$
With $E = q_E A + r_E$ ($0 \le r_E < A$), the three OMC subsets separate cleanly with zero composite leakage into `PA-PA` and **zero dropped cardinality or tensor data**:
- **Subset 1 ($\Omega$ Identities):** Pure `P-A` projection on both arms ($\Omega(x_L) = \Omega(x_U) = 1$), carrying exact $\chi_4(x_L) \in \{\pm 1\}$ and rational Catalan weight $W_E(x_L) \in \{1, x_L^{-2}, x_L^{-2}(E - x_L)^{-2}\}$, while retaining access to the full exact $\Phi_{0 \to t}$ valuation/species grid for the exact cardinality ledger below.
- **Subset 2 (Modular Signatures — Full Tensor + Borrow-Preserving Reflection):** Full $(t_L, r_L)$ grid coordinate ($x_L = t_L A + r_L$), Mod-12 rail $r_L \bmod 12$, Mod-30 wheel lane $r_L \bmod 30$, **occupancy tensor slice $\mathcal{T}_{t_L, r_L, q, e}$**, exact OMC borrow reflection
  $$\beta_{\mathrm{bor}}(r_L) = [r_L > r_E], \qquad t_U = q_E - t_L - \beta_{\mathrm{bor}}(r_L), \qquad r_U = r_E + A \beta_{\mathrm{bor}}(r_L) - r_L,$$
  **`F37` upper-arm phase shift $\Delta_{q,e}(E) = E A^{-1} \bmod q^e$**, local OMC orbit cardinality $\nu_q(E) = 1$ if $q \mid E$ else $2$ (`#068`), and exact $\chi_4$ sign lock $\chi_4(tA + r) = \chi_4(r)$ for all $A = N!$ ($N \ge 4$).
- **Subset 3 (PA-PA-Only Complement Generator + Exact OMC Cardinality Ledger):**
  1. **Pure `PA-PA` Witness Channel (`1 & 1` only — zero composites):**
     $$\mathcal{C}_{A,E}^{\mathrm{PA,pref}}(\xi;\; \eta) \;=\; \sum_{\substack{x_L \in \mathcal{P}_A[a,\; b) \\ E - x_L \in \mathcal{P}_A(E - b,\; E - a]}} \mathcal{K}_{\mathrm{pref}}(x_L, E - x_L)\,W_E(x_L)\,\eta^{\chi_4(x_L)}\,\xi^{\mathrm{coord}(x_L)}.$$
     Every surviving term is an exact Goldbach pair $(x_L, E - x_L) \in \mathrm{P\text{-}A} \times \mathrm{P\text{-}A}$; setting $\xi = 1, \eta = 1, W_E = 1$ gives the exact witness cardinality $W(E) = N_E^+ + N_E^-$, while $\eta^{+1}$ vs. $\eta^{-1}$ preserves the mod-4 Catalan sign split.
  2. **Built-In Exact OMC Cardinality Conservation Ledger (Canonical `#067`, `#068`, `#069` — 100% Exact from $\Phi_{0 \to t}$, Zero Partial Screens):**
     On any kernel-filtered bilateral slot window $W_{\mathrm{win}}(E)$ (whose coset size is governed by $\prod (q - \nu_q(E))$), maintain the **6-cardinality tuple** $\bigl(|W_{\mathrm{win}}|,\; |\mathcal{P}_{\mathrm{low}}|,\; |\mathcal{P}_{\mathrm{up}}|,\; |A(E)|,\; |\mathrm{CC}|,\; W(E)\bigr)$ obeying both exact conservation identities simultaneously:
     - **Source-vs-Obstruction Cardinality Law (`#067` `OMC5iBER_Definition.lean:117`):**
       $$|\mathcal{P}_{\mathrm{low}}| \;=\; W(E) + |A(E)| \;=\; W(E) + \sum_{q \le \sqrt{E}} |H_q(E)| \qquad \bigl(W(E) \ge 1 \;\Longleftrightarrow\; |A(E)| < |\mathcal{P}_{\mathrm{low}}|\bigr),$$
       where $A(E) = \{x_L \in \mathcal{P}_{\mathrm{low}} : \Omega(E - x_L) \ge 2\}$ is the exact `1 & 0` Miss-Channel obstruction union, partitioned disjointly by least upper owner $H_q(E)$ with exact bitwise-OR overlap credit $\sum_q |A_q(E)| - |A(E)|$.
     - **Bilateral 4-Cell & Coset Cardinality Law (`#069` `OMCBitwiseOperations.lean:34`):**
       $$W(E) \;=\; |\mathcal{P}_{\mathrm{low}}| + |\mathcal{P}_{\mathrm{up}}| - |W_{\mathrm{win}}| + |\mathrm{CC}|,$$
       where $|\mathrm{CC}| = |\{x_L \in W_{\mathrm{win}} : \Omega(x_L) \ge 2 \land \Omega(E - x_L) \ge 2\}|$ is the exact `0 & 0` composite-composite overlap cardinality.
     - **Stepping Conservation Law (`E ↦ E + Δ`, e.g. `Δ = 2` or `Δ = (X - 1)!`):**
       $$\Delta W \;=\; \Delta|\mathcal{P}_{\mathrm{low}}| - \Delta|A| \;=\; \Delta|\mathcal{P}_{\mathrm{low}}| + \Delta|\mathcal{P}_{\mathrm{up}}| - \Delta|W_{\mathrm{win}}| + \Delta|\mathrm{CC}|.$$

#### 2. The Three PA-PA-Only Certificate Complement Generators

##### Generator 1 — Midpoint PA-PA Complement (Certificate 1: `E10, E02`)
- **Clip:** Symmetric `5! = 120` wavelengths of half-width $H_{\mathrm{mid}}$ around $M = E/2$, pairing $\mathcal{P}_{120}[M - H_{\mathrm{mid}}, M + 1)$ against $\mathcal{P}_{120}[M, M + H_{\mathrm{mid}} + 1)$, indexed by radius $\rho = M - x_L$.
- **Preference Kernel:** $\mathcal{K}_{\mathrm{mid}}(x_L) = [r_L \equiv 5 \pmod 6]$ on `E10`; $\mathcal{K}_{\mathrm{mid}}(x_L) = [r_L \equiv 7 \pmod{12}]$ on `E02`.
- **Generating Function:**
  $$\mathcal{C}_{120,E}^{\mathrm{mid,PA}}(y;\; \eta) \;=\; \sum_{\substack{x_L \in \mathcal{P}_{120}[M - H_{\mathrm{mid}},\; M + 1) \\ E - x_L \in \mathcal{P}_{120}[M,\; M + H_{\mathrm{mid}} + 1)}} \mathcal{K}_{\mathrm{mid}}(x_L)\,W_E(x_L)\,\eta^{\chi_4(x_L)}\,y^{M - x_L}.$$
  The lowest exponent of $y$ is $r_{\min}(E)$ (with $y^0 =$ prime diagonal $M + M$).

##### Generator 2 — Extremis PA-PA Complement (Certificate 2: `E00, E06` Threevens)
- **Clips:**
  - **Stage 2A (Inner $q_E^2$ Shield):** $\mathcal{P}_{120}[q_E, \min(M, q_E^2))$ paired against $\mathcal{P}_{120}(E - \min(M, q_E^2), E - q_E]$ (where $q_E \ge 5$).
  - **Stage 2B (Outer `5!`-Snapped Quarter-Band Child):** $\mathcal{P}_{120}[5, A_{\mathrm{child}}(E))$ paired against $\mathcal{P}_{120}(E - A_{\mathrm{child}}(E), E - 5]$ with $A_{\mathrm{child}}(E) = 120 \lfloor (E - 5)/480 \rfloor$, indexed by lower address $z^{x_L}$.
- **Preference Kernel (Disjoint Signed Owner-3 Split):**
  $$\mathcal{K}_{\mathrm{ext}}^{(-)}(x_U) = [x_U \equiv 1 \pmod 6] \quad (u = 3k - 2), \qquad \mathcal{K}_{\mathrm{ext}}^{(+)}(x_U) = [x_U \equiv 5 \pmod 6] \quad (u = 3k + 2).$$
- **Generating Function:**
  $$\mathcal{C}_{120,E}^{\mathrm{ext,PA}}(z;\; \eta) \;=\; \sum_{\sigma \in \{-, +\}} \sum_{\substack{x_L \in \mathcal{P}_{120}[5,\; A_{\mathrm{child}}(E)) \\ E - x_L \in \mathcal{P}_{120}(E - A_{\mathrm{child}}(E),\; E - 5]}} \mathcal{K}_{\mathrm{ext}}^{(\sigma)}(E - x_L)\,W_E(x_L)\,\eta^{\chi_4(x_L)}\,z^{x_L}.$$
  The lowest exponent of $z$ is $a_{\min}(E)$, and the two rays $\sigma \in \{-, +\}$ are strictly disjoint so their `PA-PA` counts add directly.

##### Generator 3 — Interior / Square-Channel PA-PA Complement (Certificate 3: `E04, E08`)
- **Two Separate `5! = 120`-Snapped Pure `P-A` Rasters:** Set $X = 120 \lfloor E/1200 \rfloor$ and $c = E - 10X$ ($2c < X$, $120 \mid X$). Group the lower and upper pure-prime rasters independently by slot $b = x \bmod X$:
  $$L_b^{\mathrm{PA}}(z;\; \eta) = \sum_{\substack{x_L \in \mathcal{P}_{120}[X, 2X) \\ x_L \equiv b \pmod X}} \eta^{\chi_4(x_L)}\,z^{x_L}, \qquad U_{b'}^{\mathrm{PA}}(z) = \sum_{\substack{x_U \in \mathcal{P}_{120}[8X, 9X) \\ x_U \equiv b' \pmod X}} z^{x_U}.$$
- **Unfolding-Free PA-PA Convolution & Exact Differential Extraction:**
  $$\mathcal{P}_{120,E}^{\mathrm{int,PA}}(z;\; \eta) \;=\; \sum_{b=0}^{X-1} L_b^{\mathrm{PA}}(z;\; \eta)\,U_{(c-b)\bmod X}^{\mathrm{PA}}(z) \;=\; C_{E-X}^{\mathrm{PA}}(\eta)\,z^{E-X} \;+\; C_E^{\mathrm{PA}}(\eta)\,z^E,$$
  $$\mathcal{C}_{120,E}^{\mathrm{int,PA}}(\eta) \;=\; \frac{1}{X}\left(z \frac{\partial}{\partial z} - (E - X)\right)\Big|_{z=1} \mathcal{P}_{120,E}^{\mathrm{int,PA}}(z;\; \eta) \;=\; N_E^{+}\,\eta^{+1} \;+\; N_E^{-}\,\eta^{-1}.$$
  Every single count extracted — both total $N_E^+ + N_E^-$ and each signed $\eta^{\pm 1}$ component — is **strictly `P-A / P-A`** with zero unfolding and zero composites.

#### 3. Verified PA-PA-Only & 6-Cardinality OMC Checkpoints ($A = 5! = 120$, Zero Composites in `PA-PA`)
*(Every row satisfies both exact OMC conservation laws $|\mathcal{P}_{\mathrm{low}}| = W(E) + |A(E)|$ and $W(E) = |\mathcal{P}_{\mathrm{low}}| + |\mathcal{P}_{\mathrm{up}}| - |W_{\mathrm{win}}| + |\mathrm{CC}|$ with `0` mismatches.)*

| Generator & Target $E$ | Rail | Clipped Pure `P-A` Window | Verified `PA-PA` Output (`W(E)`) | Exact OMC 6-Cardinality Tuple `(|W_win|, |P_low|, |P_up|, |A(E)|, |CC|, W(E))` |
|---|---|---|---|---|
| **G1 · Midpoint** `E = 2,410` | `E10` | $M = 1{,}205$, $H = 240$ | `11` ($\eta^+ = 5, \eta^- = 6$), $r_{\min} = 12$ | `(32, 17, 17, 6, 9, 11)` *(coprime $E$; rail-only `|W_win|=41, |CC|=18`)* |
| **G1 · Midpoint** `E = 4,810` | `E10` | $M = 2{,}405$, $H = 240$ | `5` ($\eta^+ = 2, \eta^- = 3$), $r_{\min} = 6$ | `(28, 15, 15, 10, 3, 5)` *(coprime $E$; rail-only `|W_win|=41, |CC|=16`)* |
| **G1 · Midpoint** `E = 2,402` | `E02` | $M = 1{,}201$, $H = 240$ (`R7`) | `2` ($\eta^+ = 0, \eta^- = 2$), $r_{\min} = 30$ | `(20, 8, 7, 6, 7, 2)` |
| **G1 · Midpoint** `E = 4,802` | `E02` | $M = 2{,}401$, $H = 240$ (`R7`) | `1` ($\eta^+ = 0, \eta^- = 1$), $r_{\min} = 150$ | `(17, 9, 4, 8, 5, 1)` *(coprime $E$; rail-only `|W_win|=20, |CC|=8`)* |
| **G2 · Extremis** `E = 30,030` | `E06` | `2A: [17, 289)`; `2B: [5, 7440)` | `2A: 23` \| `2B: 476` (`237/239`), $a_{\min} = 17$ | `2A: (91, 55, 23, 32, 36, 23)` \| `2B: (2479, 940, 723, 464, 1292, 476)` |
| **G2 · Extremis** `E = 60,060` | `E00` | `2A: [17, 289)`; `2B: [5, 15000)` | `2A: 20` \| `2B: 837` (`423/414`), $a_{\min} = 19$ | `2A: (91, 55, 20, 35, 36, 20)` \| `2B: (4999, 1752, 1384, 915, 2700, 837)` |
| **G3 · Interior** `E = 24,004` | `E04` | $X = 2{,}400, c = 4$ | `38` ($\eta^+ = 19, \eta^- = 19$), $N_{E-X} = 0$ | `(400, 147, 122, 109, 169, 38)` *(bilateral mod-6; full `|L_PA|=289, |U_PA|=249`)* |
| **G3 · Interior** `E = 24,008` | `E08` | $X = 2{,}400, c = 8$ | `31` ($\eta^+ = 14, \eta^- = 17$), $N_{E-X} = 0$ | `(398, 142, 126, 111, 161, 31)` *(bilateral mod-6; full `|L_PA|=289, |U_PA|=249`)* |
| **G3 · Interior** `E = 60,100` | `E04` | $X = 6{,}000, c = 100$ | `106` ($\eta^+ = 54, \eta^- = 52$), $N_{E-X} = 0$ | `(984, 323, 275, 217, 492, 106)` *(bilateral mod-6; full `|L_PA|=655, |U_PA|=554`)* |
| **G3 · Interior** `E = 60,104` | `E08` | $X = 6{,}000, c = 104$ | `87` ($\eta^+ = 45, \eta^- = 42$), $N_{E-X} = 0$ | `(982, 320, 272, 233, 477, 87)` *(bilateral mod-6; full `|L_PA|=655, |U_PA|=554`)* |

**Complete 5-Block Logic Chain Now Locked (`A.1` + `A.3` + `A.4` + `A.5` + `A.6` — Pure `PA-PA` Complement & Two-Step Law):**
1. `A.1` $P_n^2$ Pure-Arithmetic Pulse Generator
2. `A.3` Wave-0 Superset $\mathcal{G}_0(N!) \xrightarrow{\Phi_{0 \to t}} \mathcal{G}_t(N!)$ Grid Transform
3. `A.4` Exact RASTER Clipping & Factorial Telescoping (`5! = 120` / `6! → 1!`)
4. `A.5` **PA-PA-Only** OMC Superset with Three Certificate Complement Generators (`G1` Midpoint, `G2` Extremis, `G3` Interior Convolution — zero composites, zero partial screens)
5. `A.6` Two-Step Variable-Window OMC PA-PA Stepping Function (`StepOMC`, $E \mapsto E + 2$ intra-regime & factorial promotion laws)


---

### A.6 The Two-Step Variable-Window OMC PA-PA Stepping Function (`StepOMC`, $E \mapsto E + 2$)

**Purpose:** Scales the OMC comparison window **relative to $E$** using the inverse factorial of the Procession-of-Squares coordinate $Y(E) = \lfloor \sqrt{E} \rfloor$, giving an exact, deterministic **two-step transition law** (`Case 1`: intra-regime shift; `Case 2`: factorial regime promotion) with zero `gcd`, zero sieves, and strictly `PA-PA` comparisons.

#### 1. $Y$-Coordinate Factorial Inversion (Exact Anchor Rule)
Define the inverse-factorial anchor enclosing $Y(E) = \lfloor \sqrt{E} \rfloor$:
$$Y(E) = \lfloor \sqrt{E} \rfloor, \qquad N(E) = \min\bigl\{\, N \ge 4 : N! > Y(E) \,\bigr\}, \qquad A(E) = N(E)!.$$
Three exact laws hold **unconditionally for every even $E \ge 96$**:
1. **Wave-0 Self-Containment ($Y(E) < A(E)$):** Because $Q_E = \lfloor \sqrt{E} \rfloor = Y(E) < A(E)$, **100% of the external primes $\mathcal{Q}_{\mathrm{ext}}$** needed by $\Phi_{0 \to t}$ already live inside Wave 0 $\mathcal{G}_0(N!)$ — zero new primes are ever needed until $E$ crosses $(N!)^2$.
2. **Guaranteed Fit of the Local Window ($4 A(E) \le E$ and $6 A(E) \le E$):**
   - At every regime jump $E = ((N - 1)!)^2$ ($N \ge 5$), $4 N! \le ((N - 1)!)^2 \iff 4N \le (N - 1)!$ (holds for all $N \ge 5$: $20 \le 24, 24 \le 120, 28 \le 720, \dots$), so together with $4 \cdot 4! = 96$, the symmetric window of width $4 A(E)$ (half-width $H(E) = 2 A(E) \le M$) fits inside $[0, E]$ for **every even $E \ge 96$**, scaling locally like $\Theta(\sqrt{E})$.
   - Similarly, $6 N \le (N - 1)!$ holds for all $N \ge 6$, so the `6 A(E)` window ($m = 3$) fits inside $[0, E]$ unconditionally for **every even $E \ge 14{,}400$**.
3. **Full Wave Symmetry Lock:** $4 \mid A(E)$ and $12 \mid A(E)$ for all $E \ge 96$ ($\chi_4$ sign invariance + Mod-12 balance), and $30 \mid A(E)$ for all $E \ge 576$ (`#140` Mod-30 wheel balance).

| Scale $E$ | $Y = \lfloor \sqrt{E} \rfloor$ | Anchor $A(E) = N(E)!$ | Local Window $4 A(E)$ | $E / A(E)$ |
|---:|---:|---|---:|---:|
| `2,400` | `48` | `5! = 120` | `480` | `20.0` |
| `30,030` | `173` | `6! = 720` | `2,880` | `41.7` |
| `1,000,000` | `1,000` | `7! = 5,040` | `20,160` | `198.4` |
| `223,092,870` | `14,936` | `8! = 40,320` | `161,280` | `5,533.1` |
| $10^{10}$ | `100,000` | `9! = 362,880` | `1,451,520` | `27,557.3` |
| $10^{18}$ | $10^9$ | `13! = 6,227,020,800` | $2.49 \times 10^{10}$ | $1.61 \times 10^8$ |

#### 2. The Variable-Window OMC PA-PA Stepping Function (`StepOMC`)
Fix integer half-width multiplier $m \ge 1$ ($m = 2 \Rightarrow H(E) = 2 A(E)$, total width $4 A(E)$; $m = 3 \Rightarrow$ total width $6 A(E)$).
- **A. State & Nearest Factorial Anchor at Even $E \ge 96$:**
  1. **Anchor & Nearest Multiple:** $Y = \lfloor \sqrt{E} \rfloor$, $N = N(E)$, $A = N!$, midpoint $M = E/2$, exact OMC quotient/residue $(q_E, r_E) = (\lfloor E/A \rfloor, E \bmod A)$, and nearest factorial multiple
     $$k_{\mathrm{near}}(E) = \left\lfloor \frac{E + A/2}{A} \right\rfloor, \qquad \delta_E = E - k_{\mathrm{near}}(E)\,A \in \left[-\frac{A}{2},\; \frac{A}{2}\right].$$
  2. **Base Coset & Wave-0 Prime Alphabet (Pure $P_n^2$ Pulse Generator, Zero `gcd`, Zero Sieves):** Generate $\mathcal{P}_0(N!) = \{p < A \text{ prime}\}$, incorporated primes $\mathcal{P}_{\mathrm{inc}} = \{p \in \mathcal{P}_0 : p \le N\}$, and base coset
     $$U_A = \left\{\, r \in [1, A) : \prod_{p \in \mathcal{P}_{\mathrm{inc}}} \bigl(1 - D_{p,1}(r)\bigr) = 1 \,\right\}.$$
  3. **Local Wave-Segment `PA`-Channel Operator ($\Phi_{0 \to t}^{\mathrm{PA}}$):** For any wave index $t \in [1, A - 1]$, set $Q_t = \lfloor \sqrt{(t + 1)A - 1} \rfloor < A$ and $\mathcal{Q}_{\mathrm{ext}}(t) = \{q \in \mathcal{P}_0(N!) : N < q \le Q_t\}$ straight from Wave 0. The **100%-accurate `P-A` channel** on Wave Segment $t = [tA, (t + 1)A)$ is:
     $$\mathcal{P}_A(t) = \bigl\{\, tA + r \;:\; r \in U_A,\; \forall q \in \mathcal{Q}_{\mathrm{ext}}(t),\; r \not\equiv (-tA) \pmod q \,\bigr\}$$
     *(no prime-self exception occurs because every $x = tA + r \ge A > Q_t \ge q$ strictly).*
- **B. Clipped Local `PA-PA` OMC Comparison at $E$:**
  Set $H(E) = m \cdot A(E)$, lower clip $[L_0, L_1] = [\max(3, M - H), M]$, upper clip $[U_0, U_1] = [M, \min(E - 3, M + H)]$. Assemble only local waves $t \in [\lfloor L_0/A \rfloor, \lfloor L_1/A \rfloor]$ and $t \in [\lfloor U_0/A \rfloor, \lfloor U_1/A \rfloor]$ via $\Phi_{0 \to t}^{\mathrm{PA}}$, clip via our $\mathbb{N}$-safe per-slot bracket (`A.4`), and evaluate the strictly `PA-PA`-only OMC complement:
  $$\mathcal{C}_{A(E), E}^{\mathrm{PA,loc}}(y;\; \eta) \;=\; \sum_{\substack{x_L \in \mathcal{P}_A^{\mathrm{loc}}[L_0, L_1] \\ E - x_L \in \mathcal{P}_A^{\mathrm{loc}}[U_0, U_1]}} \mathcal{K}_{\mathrm{rail}(E)}(x_L, E - x_L)\,W_E(x_L)\,\eta^{\chi_4(x_L)}\,y^{M - x_L}.$$
- **C. The Exact Two-Step Law ($E \longmapsto E' = E + 2$):**
  1. **Case 1 — Ordinary Intra-Regime Step ($\lfloor \sqrt{E + 2} \rfloor < N!$):**
     - Anchor $A = N!$, base coset $U_A$, and Wave-0 alphabet $\mathcal{P}_0(N!)$ stay **100% unchanged**.
     - The OMC reflection residue ticks by $+2$: $(q_{E'}, r_{E'}) = \bigl(q_E + [r_E + 2 \ge A],\; (r_E + 2) \bmod A\bigr)$, shifting the upper `PA` wave by `1` odd slot relative to the lower `PA` wave.
     - Local wave brackets $[\lfloor L_0/A \rfloor, \lfloor L_1/A \rfloor]$ and $[\lfloor U_0/A \rfloor, \lfloor U_1/A \rfloor]$ stay identical on $A - 1$ out of $A$ steps; when $M + H$ crosses a wave boundary $tA$, drop the trailing wave $t_{\min}$ and evaluate one new wave $\mathcal{P}_A(t_{\max} + 1)$.
  2. **Case 2 — Regime Promotion ($E + 2$ crosses $(N!)^2$, i.e., $Y(E + 2) = N!$):**
     - Promote $N \mapsto N + 1$ and $A \mapsto (N + 1)A = (N + 1)!$ via exact **Factorial Telescoping** (every new wave is $N + 1$ copies of the old wave).
     - Extend Wave 0 $\mathcal{P}_0(N!) \to \mathcal{P}_0((N + 1)!)$ using our $P_n^2$ Pulse Generator (`A.1`) — since $(N + 1)! \ll (N!)^2$ for all $N \ge 4$, **every external prime needed to build the new Wave 0 ALREADY exists inside the old Wave 0!**
     - Re-anchor $(q_{E'}, r_{E'})$ to $(N + 1)!$ and continue stepping without break.

#### 3. Verified Stepping Receipts & Exhaustive `499,953`-Target Sweep (`[96, 1,000,000]`)
Matched independent brute-force Goldbach counts on `100%` of tested targets (`0` `gcd`, `0` sieves, strictly `PA-PA`):
- **Across `4! → 5!` promotion boundary (`4 A(E)`):** `568 → 2`, `572 → 1`, `574 → 3`, `576 = (4!)^2` (promotes to `5! = 120`, `4A = 480`) $\to$ **`PA-PA = 21`** ($r_{\min} = 5$).
- **Across `5! → 6!` promotion boundary (`4 A(E)`):** `14,398` (`5!`) $\to$ `PA-PA = 2` ($r_{\min} = 12$); `14,400 = (5!)^2` (promotes to `6! = 720`, `4A = 2,880`) $\to$ **`PA-PA = 55`** ($r_{\min} = 7$).
- **High-scale `6!` & `7!` outliers (`4 A(E)`):** `362,534` (`E02`, `6!`) $\to$ `4` ($r_{\min}=1086$); `742,856` (`E08`, `7!`) $\to$ `72`; `969,742` (`E10`, `7!`) $\to$ `83`; `1,000,000` (`E04`, `7!`) $\to$ `116`.

| Local Window Width | Total Misses `[96, 1M]` | Failing Targets | Min `PA-PA` Hits by Regime `{4!, 5!, 6!, 7!}` | Unconditional Fit Inside $E$ |
|---|---:|---|---|---|
| `2 * A(E)` ($m = 1$) | `127` | Starts at `E = 272` | Too narrow near tail of `4!, 5!` | All $E \ge 48$ |
| `4 * A(E)` ($m = 2$) | `2` | `10,262` ($r_{\min}=300$), `14,132` ($r_{\min}=243$) — tail of `5!`; **`0` misses for all $E \ge 14{,}134$** | `{4!: 1, 5!: 0, 6!: 2, 7!: 53}` | All $E \ge 96$ ($4N \le (N-1)!$, $N \ge 5$) |
| **`6 * A(E)` ($m = 3$)** | **`0`** | **None (`100.00%` pass across all `499,953` targets)** | **`{4!: 2, 5!: 2, 6!: 4, 7!: 85}`** | **All $E \ge 14{,}400$ ($6N \le (N-1)!$, $N \ge 6$)** |


---

### A.7 One-Arm Ratchet Repeating Middle Core (Midpoint Inside-Out + Extremis Outside-In) & Reset-Circle Circularity

**Purpose:** Formalizes Jesse's **One-Arm Ratchet (Sliding-Reset) Frame** across **both** the **Midpoint** (inside-out growing middle core, matching compiled [ForwardBitmapStepping.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/ForwardBitmapStepping.lean#L221-L257)) and **Extremis** (outside-in fractional-wave slivers + Lean-4 `ℕ`-safe Reverse-Step Transpose), alongside the **Reset-Circle Circularity** harmonic analysis.

#### 1. Midpoint (Inside-Out) One-Arm Ratchet & Monotonically Growing Repeating Middle Core
Built from the exact prime bitmap $[3, H)$ (length $L = (H - 2)/2$ odd slots) using two MUR comparison groups:
- **Group 1 (`R` — Pinned/Growing Upper Bitmap):** reads backward from $H - 1$ down to $3$: $R[j] = (H - 1) - 2j$.
- **Group 2 (`F` — Stepping/Resetting Lower Bitmap):** reads forward from $3$ up to $H - 1$: $F[i] = 3 + 2i$.

Across a reset cycle of width $\Delta = 2k$ (e.g., $\Delta = 4! = 24$, $5! = 120$, $6! = 720$, or prime gap $Q - P$):
1. **During the cycle ($s = 0, 1, \dots, k - 1$, covering evens $E = H + 2 + 2s$):** ONLY Group 2 (`F`) steps forward slot by slot ($F[s + j]$), while Group 1 (`R`) stays completely pinned ($R[j]$):
   $$a = F[s + j] = 3 + 2(s + j), \qquad b = R[j] = (H - 1) - 2j, \qquad a + b = H + 2 + 2s = E.$$
2. **At the reset ($H \mapsto H + \Delta = H + 2k$, $s \mapsto 0$):**
   - `R` prepends the $k$ new odd slots $(H, H + 2k)$ at its head: $R_{\mathrm{new}}[k + j] = R_{\mathrm{old}}[j]$.
   - `F` resets back to $s = 0$, so at row $k + j$, $F_{\mathrm{new}}[k + j]$ lands one slot past the previous cycle's last step ($F_{\mathrm{old}}[(k - 1) + j + 1]$) against the exact same upper bit $R_{\mathrm{old}}[j]$.
3. **Why This Grows the Repeating Middle Core $C(H) = [H/4, 3H/4]$ (width $H/2$, `H/4` odd slots):**
   - **Zero new cap bits needed:** Every row $j \ge k$ pairs `100%` recycled old-bitmap bits from $[3, H_{\mathrm{prev}})$ (new $k$-cap sits only on edge rows $0 \le j < k$).
   - **Monotonic retention & expansion (`ForwardBitmapStepping.lean:221–257`):**
     $$C(H) \cap C(H + \Delta) \;=\; \bigl[(H + \Delta)/4,\; 3H/4\bigr], \qquad \text{retention} \;=\; 1 - \frac{\Delta}{2H} \longrightarrow 100\%,$$
     while core width strictly grows by `$+\Delta/2$` every reset ($+3\Delta/4$ at top, $-\Delta/4$ at bottom), with `100%` bitwise persistence (`middle_through_resets`: `109,068,218 / 109,068,253 = 99.99997%` across the `282`-gap at `436,273,009`).
   - **Exact Airtight Nuance & Sliding Self-Correlation Target:** The underlying bitmaps $F_{\mathrm{mid}}, R_{\mathrm{mid}}$ repeat verbatim while their relative lag shifts by `+1` odd slot per $E \mapsto E + 2$; Goldbach on $[H + 2, H + \Delta]$ reduces purely to:
     $$\forall s \in [0, k - 1], \qquad \bigl(F_{\mathrm{mid}} \land \mathrm{shift}_s(R_{\mathrm{mid}})\bigr) \;\ne\; 0.$$

**Verified Midpoint One-Arm Ratchet Checkpoints (`0` Holes Everywhere):**
| Anchor & Step $\Delta$ | Stage ($H \to E$ range) | Repeating Middle Core $[H/4, 3H/4]$ | Retained on Next Reset | `100%` Old-Bitmap Min `PA-PA` (Holes) | Middle-Core-Only Min `PA-PA` (Holes) |
|---|---|---|---|---|---|
| `H₀ = 120, Δ = 24` | Stage 0 (`120`, `[122, 144]`) | `[30, 90]` (`30` odds) | `90.0%` | — | `1` (`0` holes) |
| `H₀ = 120, Δ = 24` | Stage 4 (`216`, `[218, 240]`) | `[54, 162]` (`54` odds) | `94.4%` | `4` (`0` holes) | `2` (`0` holes) |
| `H₀ = 720, Δ = 120` | Stage 0 (`720`, `[722, 840]`) | `[180, 540]` (`180` odds) | `91.7%` | — | `2` (`0` holes) |
| `H₀ = 720, Δ = 120` | Stage 4 (`1,200`, `[1202, 1320]`) | `[300, 900]` (`300` odds) | `95.0%` | `12` (`0` holes) | `7` (`0` holes) |
| `H₀ = 720, Δ = 120` | Stage 5 (`1,320`, `[1322, 1440]`) | `[330, 990]` (`330` odds) | `95.5%` | `10` (`0` holes) | `4` (`0` holes) |
| `H₀ = 5,040, Δ = 720` | Stage 0 (`5,040`, `[5042, 5760]`) | `[1260, 3780]` (`1,260` odds) | `92.9%` | — | `16` (`0` holes) |
| `H₀ = 5,040, Δ = 720` | Stage 2 (`6,480`, `[6482, 7200]`) | `[1620, 4860]` (`1,620` odds) | `94.4%` | `36` (`0` holes) | `21` (`0` holes) |
| `H₀ = 5,040, Δ = 720` | Stage 4 (`7,920`, `[7922, 8640]`) | `[1980, 5940]` (`1,980` odds) | `95.5%` | `50` (`0` holes) | `25` (`0` holes) |

---

#### 2. Three-Pair Mod-12 Split & Extremis (Outside-In) Fractional-Wave One-Arm Ratchet
Splitting the 6 Mod-12 even families into three natural pairs:
1. **`3!`-Anchor Group (`E_06`, `E_12/E_00`):** $E \equiv 0 \pmod 6$ — sits directly on $3! = 3\# = 6$ ($\nu_3(E) = 1$, Owner-3 shadow drops to `0` on every $a > 3$, both Mod-6 rails open $\implies \sim 2\times$ `PA-PA` survival, worst required $a_{\min}(E)/A(E) \le 0.492$ across $[576, 10^6]$ and `0.0395 / 0.0379` in `7!`).
2. **Extremis Fractional-Wave Group (`E_04`, `E_10`):** $E \equiv 4 \pmod 6$ (both arms confined to $6k - 1$, i.e. `R5/R11` — `8/8` square-immune, zero `R1` rail).
3. **Square Group (`E_02`, `E_08`):** $E \equiv 2 \pmod 6$ (touches `R1`, where all rough squares $p^2 \equiv 1 \pmod{12}$ live — addressed next).

**Outside-In Fractional-Wave Ratchet (Zero Interior Materialized):**
Fix fractional extremis width $W_{\mathrm{ext}} = f \cdot A(E)$ (natural choices: $f = 1/N \implies (N - 1)!$, $f = 1/6 \implies N!/3!$, $f = 1/4$ or $1/2$ locking $12 \mid W_{\mathrm{ext}}, 4 \mid W_{\mathrm{ext}}$ for $N \ge 5$) and reset stride $\Delta = 2k < W_{\mathrm{ext}}/2$ (e.g., $\Delta = 5! = 120$, $k = 60$). Build only two tiny slivers outside $\to$ in from $(0, H)$ via `A.4` + $\Phi_{0 \to t}^{\mathrm{PA}}$ (`A.3`):
- **Lower Extremis Sliver $F_{\mathrm{ext}}$ (anchored at `0`, moving inward):** $a_i = 3 + 2i$ ($0 \le i < L = W_{\mathrm{ext}}/2 - 1$), covering $[3, W_{\mathrm{ext}} - 1]$ at peak prime density ($\sim W_{\mathrm{ext}}/\log W_{\mathrm{ext}}$) — **repeats `100.0%` verbatim forever (never moves!)**.
- **Upper Extremis Sliver $R_{\mathrm{ext}}(H)$ (anchored at `H`, moving inward):** $b_j = (H - 1) - 2j$ ($0 \le j < L$), covering $[H - W_{\mathrm{ext}} + 3, H - 1]$. On reset $H \mapsto H + 2k$:
  $$R_{\mathrm{ext}}(H + 2k)[k + j] \;=\; R_{\mathrm{ext}}(H)[j] \quad (0 \le j < L - k), \qquad \text{retention} \;=\; 1 - \frac{\Delta}{W_{\mathrm{ext}}}.$$
- **Exact Outside-In Repeating Middle Core (`[outer Δ-cap] | [Repeating Middle] | [inner Δ-tail]`):**
  $$\text{Lower Repeating Middle: } [\Delta,\; W_{\mathrm{ext}} - \Delta), \qquad \text{Upper Repeating Middle: } [H - W_{\mathrm{ext}} + \Delta,\; H - \Delta).$$
  Across the entire reset cycle $E \in [H + 2, H + \Delta]$, every $a \in [\Delta, W_{\mathrm{ext}} - \Delta)$ pairs `1-to-1` with $b = E - a \in (H - W_{\mathrm{ext}} + \Delta, H]$ — sitting `100%` inside the surviving overlap of $R_{\mathrm{ext}}$, using **zero newly appended $\Delta$-cap bits** and **zero outer bottom primes $[3, \Delta)$**.
- **Clean Reverse-Step Transpose (Pure Lean-4 `ℕ`-Safe, Zero Underflow):**
  - **Forward Step ($E = H + 2 + 2s$, upper pinned, lower steps inward):** $a = 3 + 2(s + j)$, $b = (H - 1) - 2j \implies a + b = H + 2 + 2s$.
  - **Reverse Step ($E = H - 2s$, lower pinned, upper steps inward):** $a = 3 + 2j$, $b = (H - 3) - 2(s + j) \implies a + b = H - 2s$ (indexed strictly inward from $(0, H)$ with $2(s + j) < W_{\mathrm{ext}} \ll H$ — zero `ℕ` underflow).

**Verified Live Sweeps Across All `240,801` Evens in `[518,400, 1,000,000]` (`7!` Regime, `0` Misses Everywhere):**
1. **Worst Required Extremis Wave Fraction $a_{\min}(E)/A(E)$ Shrinks Every Regime (`[576, 1M]`, `499,713` targets):**
   - `5! = 120`: `E00: 0.3917`, `E06: 0.4917`, `E04: 0.6917`, `E10: 1.4417`, `E02: 1.2583`, `E08: 1.3083`
   - `6! = 720`: `E00: 0.2764`, `E06: 0.2486`, `E04: 0.5403`, `E10: 0.5403`, `E02: 0.7264`, `E08: 0.5097`
   - `7! = 5,040`: `E00: 0.0395 (199)`, `E06: 0.0379 (191)`, `E04: 0.0700 (353)`, `E10: 0.0772 (389)`, `E02: 0.0812 (409)`, `E08: 0.0871 (439)`
2. **Full Tiny Fractional Slivers on `7!` (`[518.4k, 1M]`, `0` Misses Across All 6 Families):**
   - `1/7 · 7! = 6! = 720` (`127` Wave-0 primes = **`0.07%` of $10^6$**): **`0` misses**, min `12, 11 | 3, 3 | 2, 2`
   - `1/6 · 7! = 840 (7!/3!)` (`145` primes = `0.08%`): **`0` misses**, min `15, 14 | 3, 4 | 4, 4`
   - `1/4 · 7! = 1,260` (`204` primes = `0.13%`): **`0` misses**, min `24, 23 | 8, 8 | 7, 8`
   - `1/2 · 7! = 2,520` (`367` primes = `0.25%`): **`0` misses**, min `50, 50 | 22, 19 | 17, 20`
3. **Strict Extremis Repeating Middle Alone ($[\Delta, W_{\mathrm{ext}} - \Delta)$, Zero Outer Cap & Zero Inner Tail, `0` Misses Across All `240,801` Evens):**

| Extremis Sliver & Reset Stride | Upper Retention / Reset | Strict Repeating Middle ($|\mathcal{P}_{\mathrm{mid}}|$) | Total Misses `[518.4k, 1M]` | Min `PA-PA` (`E00, E06 | E04, E10 | E02, E08`) |
|---|---:|---|---:|---|
| `W_ext = 1,260 (1/4·7!), Δ = 120 (5!)` | `90.5%` | `[120, 1140)` (`159` primes) | **`0`** | `17, 16 \| 4, 4 \| 4, 5` |
| `W_ext = 1,260 (1/4·7!), Δ = 240 (2·5!)` | `81.0%` | `[240, 1020)` (`119` primes) | **`0`** | `11, 11 \| 3, 3 \| 2, 2` |
| `W_ext = 2,520 (1/2·7!), Δ = 120 (5!)` | `95.2%` | `[120, 2400)` (`327` primes) | **`0`** | `41, 43 \| 16, 16 \| 15, 17` |
| `W_ext = 2,520 (1/2·7!), Δ = 420 (2·7#)` | `83.3%` | `[420, 2100)` (`236` primes) | **`0`** | `29, 29 \| 11, 10 \| 9, 8` |
| `W_ext = 2,520 (1/2·7!), Δ = 720 (6!)` | `71.4%` | `[720, 1800)` (`150` primes) | **`0`** | `14, 15 \| 2, 4 \| 5, 5` |

---

#### 3. Two Exact Mathematical Circles Created by the Reset (Circularity Analysis)
1. **Prime-Channel Reset Circle ($\mathbb{Z}/q^e\mathbb{Z}$ — Instant Sawtooth / Sine-Wave Backstep):**
   - At each factorial reset $A = N!$ (or step $(X - 1)!$), subtracting $A$ snaps every external prime $q$'s phase **instantly backward** by rigid angle $\Delta_{q,e}(1) = (-A) \bmod q^e$, wrapping its rail onto a discrete circle $\mathbb{Z}/q^e\mathbb{Z}$ of period $P_{q,e}(A) = q^e$ while **freezing every incorporated prime $p \le N$ at angle `0`** (rigid Poincaré rotation on the multi-prime torus $\prod_i (\mathbb{Z}/q_i^{e_i}\mathbb{Z})$).
2. **Core Self-Convolution Circle ($\mathbb{Z}/X\mathbb{Z}$, $X = H/2$ with `5! = 120 | X`):**
   - Wrapping $C(H) = \mathcal{P}[H/4, 3H/4)$ onto $\mathbb{Z}/X\mathbb{Z}$ couples every pre-reset target $E_1 = \frac{H}{2} + c \in [H/2, H)$ directly to its reset-shifted twin $E_2 = H + c \in [H, 1.5 H)$:
     $$\bigl(C *_{\mathbb{Z}/X\mathbb{Z}} C\bigr)(c) \;=\; W_C\!\left(\frac{H}{2} + c\right) \;+\; W_C(H + c) \;=\; \frac{|C|^2}{X} \;+\; \frac{1}{X}\sum_{\xi = 1}^{X - 1} \bigl|\widehat{C}(\xi)\bigr|^2 \cos\!\left(\frac{2\pi \xi c}{X} + 2\theta(\xi)\right),$$
     with `G3`'s differential operator $\frac{1}{X}\bigl(z\partial_z - (\frac{H}{2} + c)\bigr)\big|_{z=1}$ separating $W_C(H + c)$ cleanly from $W_C(\frac{H}{2} + c)$ with zero unfolding.
   - **Verified Reset-Circle Checkpoints & Harmonic Concentration:** `H = 720 → min 8`, `H = 2,400 → min 20`, `H = 5,040 → min 39`, `H = 10,080 → min 64`; at `H = 2,400` (`X = 1,200 = 10 × 5!`, total $L^2$ energy `1,309.32`), **`99.08%`** of circular convolution energy sits strictly inside the exact `5! = 120` reset harmonics (`q=1`: `43.27%`, `q=2`: `43.27%`, `q=3,6`: `10.88%`, `q=5,10,30`: `1.53%`), leaving `< 0.92%` across all `1,184` remaining frequencies.
   - *(Honest boundary: proving $(C *_{\mathbb{Z}/X\mathbb{Z}} C)(c) \ge 1$ guarantees at least one of $H/2 + c$ or $H + c$ is hit; isolating $W_C(H + c) \ge 1$ individually — proving the `< 0.92%` minor-arc tail cannot cancel the standing wave at any single isolated $c$ — remains the exact `Renewal Lemma(H)` frontier.)*


---

### A.8 Square Group (`E02 / E08`) Draft Spec — Progressive $M_N$ Square Extinction, Infinite Coset Ladder & Audit Notes (`EFT-SPEC-GB-SQG-v1.0`)

> **Status:** Draft specification recorded verbatim alongside the 4 blueprint restoration items in §4 (in progress).

#### 1. Organic Coset-Attached Base Handshake (Zero Dependence on Arbitrary `223,092,868`)
- **Canonical Stage 8 Base (`E ≤ 60,060 = 2 · 13#`):** Already closed in canonical `#113` `ExactFlickerGeneralizedGoldbachBinary`.
- **`N = 6` Finite Coset Bridge (`60,060 < E < 518,400 = (6!)²`):** Bridged cleanly by the static `6!` Wave-0 Extremis bank `[60, 660)` (`50` pure `P-A` primes on `1 mod 6`, `min = 2`, **`0` misses** across all `76,390` `E02 + E08` targets).
- **Infinite Factorial–Primorial Coset Ladder ($N \ge 7$, $E \ge (6!)^2 = 518{,}400$):** First regime where $7 \mid N!$, locking $840 = 7!/3! = \mathrm{lcm}(24, 30, 42) \mid A(N) = N!$ forever:
  $$N(E) := \min\bigl\{N \ge 6 : N! > \lfloor \sqrt{E} \rfloor\bigr\}, \qquad A(N) := N!, \qquad W_N := P_{\max}(N)\#, \qquad M_N := 4 W_N = \mathrm{lcm}(24, W_N),$$
  $$\Delta(N) := \frac{N!}{12}, \qquad m(N) := \frac{\Delta(N)}{6} = \frac{N!}{72} \in \mathbb{N}, \qquad W_{\mathrm{ext}}(N, c) := c\,\Delta(N), \qquad W_{\mathrm{mid}}(N, c) := (c - 2)\,\Delta(N).$$
  **Four Unconditional Ladder Invariants ($\forall N \ge 6$):**
  1. **Self-Contained Wave-0 Promotion:** $\lfloor \sqrt{(N + 1)!} \rfloor < N!$ (since $N + 1 < N!$).
  2. **Exact Coset Embedding & Stride Lock:** $72 \mid N!$ and $2 W_N \mid \Delta(N)$.
  3. **Exact Coset-Tile Divisibility:** $M_N \mid W_{\mathrm{mid}}(N, c)$ for $c \in \{6, 12\}$ (exact integer tile count $J_{M_N}(N, c) = W_{\mathrm{mid}}(N, c) / M_N$, zero partial-tile error).
  4. **Strict Below-Midpoint & $\mathbb{N}$-Safe Transpose Margin:** $W_{\mathrm{ext}}(N, c) \le N! < \frac{((N-1)!)^2}{2} \le M_{\min}(N)$ (`10×` at `N=6`, `51.4×` at `N=7`, `315×` at `N=8`).

#### 2. Progressive Exponential Square-Immunity Extinction Along $M_N = 4 W_N$ (Upgrades Static Mod-30)
Inside $\mathbb{Z}/M_N\mathbb{Z}$ on the `1 mod 6` unit coset $U_{M_N} = \{r \in [0, M_N) : r \equiv 1 \pmod 6 \land \gcd(r, W_N) = 1\}$ ($|U_{M_N}| = 4 \prod_{5 \le p \le N}(p - 1)$):
$$\mathcal{S}_{M_N} = \{1\}_{24} \times \prod_{5 \le p \le N} \mathrm{QR}_p, \qquad |\mathcal{S}_{M_N}| = \prod_{5 \le p \le N} \frac{p - 1}{2}, \qquad U_{M_N}^{\mathrm{imm}} := U_{M_N} \setminus \mathcal{S}_{M_N}.$$
- **Exact Extinction ($\forall N \ge 6$):** Every $W_N$-rough perfect square $s^2$ (and every even power $s^{2k}$) lands inside $\mathcal{S}_{M_N}$, so **zero pure squares (`SQ-A, SQ-B, SQ/SQ`)** can land on either arm of `E02` or `E08` inside $U_{M_N}^{\mathrm{imm}}$.
- **Exponential Cost Decay to Zero:**
  $$\frac{|\mathcal{S}_{M_N}|}{|U_{M_N}|} \;=\; 2^{-\pi(N)} \;\longrightarrow\; 0, \qquad C_{\mathrm{imm}}^{(M_N)}(E) \;\ge\; 4\prod_{5 \le p \le N}(p - 2) - 2\prod_{5 \le p \le N}\frac{p - 1}{2} \quad (\text{retention} \to 100\%).$$
  (`N = 6`: `12.5%` / `66.67%` floor; `N = 7..10`: `6.25%` / `80.00%`; `N = 11`: `3.125%` / `88.89%`; `N = 13`: `1.562%` / `93.94%`; `N = 17`: `0.781%` / `96.77%`.)
  *(Note: Applies equally cleanly to wide linear windows like `H → 1.5 H` / `G3` `[X, 2X)`, not only narrow Extremis slivers!)*

#### 3. Polymorphic `+6` Compressed Ratchet (`c = 6` Tight $\subset$ `c = 12` Full-Anchor) & Verified Checkpoints
- **Nested Inclusion:** $[\Delta(N), 5\Delta(N)) \subset [\Delta(N), 11\Delta(N)) \subset [0, N!)$ on the same stride $\Delta(N) = N!/12$:
  - **Forward `+6` ($E_t = H + 2 + 6t$, $0 \le t < m(N)$, alternating `E02 ↔ E08`):** $a(t, j) = 7 + 6(t + j)$, $b(j) = (H - 5) - 6j$.
  - **Inverted `-6` Transpose:** $a(j) = 7 + 6j$, $b(t_{\mathrm{rev}}, j) = (H_{\mathrm{next}} - 11) - 6(t_{\mathrm{rev}} + j) \implies a + b = H_{\mathrm{next}} - 4 - 6 t_{\mathrm{rev}}$.
  - **Reset Handoff:** $R_{\mathrm{PA}}(H + \Delta)[m + j] = R_{\mathrm{PA}}(H)[j]$ (retains `5/6 = 83.33%` on `c = 6`, `11/12 = 91.67%` on `c = 12`).
- **Verified Zero-Miss Checkpoints:**
  - `N = 6` (`[14,400 .. 518,400)`): `c = 12` Full-Anchor `[60, 660)` (`50` primes) $\to$ **`0` misses** (`min = 2`).
  - `N = 7` lower (`[518,400 .. 2M]`): `c = 6` `[420, 2100)` (`116` pure `P-A` / `112` Mod-840 sq-imm) $\to$ **`0` misses** (`min = 8` pure / `5` sq-imm).
  - `N = 7` hardest top edge (`[25.28M .. 25.4016M)`): `c = 6` $\to$ **`0` misses** (`min = 6` pure / `5` sq-imm); `c = 12` `[420, 4620)` (`257` sq-imm) $\to$ **`0` misses** (`min = 21/20`, `22/26` pure).
  - `N = 8` promotion (`(7!)² = 25,401,600+`): `sub_sq_3S [840, 14280)` (`736` sq-imm) $\to$ **`0` misses** (`min = 76`, `mean = 119.03`).
  - **Bin-19 Mod-35 Worst-Case Resonance Tier (`700`-target shear audit):** Binding worst case is strictly `Non-Res (35 ∤ E)` (`17.86%` `PA-PA`/source, `C_imm^(840) ≥ 48`) vs. peak `35 | E` (`28.67%`, `84` slots).

#### 4. Audit Notes — 4 Blueprint Restoration Items (All Completed & Compiled) & Exact Disjoint LPF Survival Frontier
1. **All 4 Features Restored & Compiled in [Mod12SquareGroupExtremisCert.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/PairedContinuation/Mod12SquareGroupExtremisCert.lean) (`679`L, `14/14` axioms clean, `-D warningAsError=true`):**
   - **Restored #1:** `sqGroup_six_cardinality_and_chiral_conservation` (`A.5` 6-cardinality conservation + chiral $\eta^{\chi_4}$ `R1`/`R7` split).
   - **Restored #2:** `sqGroup_F37_plus6_phase_tick` (exact `F37` `+6` phase-tick law modulo $p^e$ without unfolding `E - a`).
   - **Restored #3:** `lowerExtremisSqImmWindow` explicitly wires `isLadderSquareImmune N` directly into the carrier definition.
   - **Restored #4:** `sqGroup_bitwise_carry_gain_split` formalizes the exact disjoint bitwise channel split $A_{t+1} = C_{\mathrm{low}} \sqcup G_{\mathrm{low}}$.
2. **Exact Disjoint LPF/GPF Survival Step & Factorial-Coset Anchors:**
   - Through the exact RASTER, LPF/GPF first-ownership gives **zero double-counting** (`disjoint_lpf_owner_partition`: $W(E) + \sum_{q \le \sqrt{E}} |H_q^{\mathrm{LPF}}(\mathcal{P}_{\mathrm{low}})| = |\mathcal{P}_{\mathrm{low}}|$ identically).
   - Finite bisection ([TargetEnvelopeBisection.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/PairedContinuation/TargetEnvelopeBisection.lean#L78-L84)) resolves any finite `[l, h)`, and exact factorial coset bases `(6!)² = 518,400` and `(7!)² = 25,401,600` (plus `23# = 223,092,870`) are unconditionally compiled.
   - Discharging `SquareGroupLadderSurvivalGate` (or `FactorialCosetSteppingSurvivalGate`) proves positive `PA-PA` survival ($W(E) \ge 1$) symbolically across all $N \ge 7$ (with Astra's [MixedOwnerRootFold.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/PairedContinuation/MixedOwnerRootFold.lean) `|CC|` credit and [TwoSourceReplay.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/PairedContinuation/TwoSourceReplay.lean) short-clip phase cap already cross-linked in [ResetCircleG3Convolution.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/PairedContinuation/ResetCircleG3Convolution.lean)).


---

### A.9 Gap-Function OMC Void-Cardinality Polynomial, 50/50 Bisected Wave Handoff & K-orial Sub-Frames *(Reconciled from `Gap-Functions-version1.pdf` & `OngiongCOnversatoin-Endgame.pdf`)*

#### 1. Unified Mirrored OMC Void-Cardinality Polynomial (`Gap-Functions-version1.pdf` pp. 21–22)
For any frontier $H \ge H_0$ and even target $E \in [H, \tfrac{3}{2} H]$, define the active lower prime bank $P_E = \{p \in \mathcal{P}[3, H) : \max(3, E - H + 1) \le p \le \min(H - 1, E - 3)\}$, upper-mirror proper-shadow multiplicity $m_E^+(p) = \sum_{q \le \lfloor\sqrt{H - 1}\rfloor} \delta_q^{\mathrm{proper}}(E - p)$, and:
$$F_{P_E}^{\mathrm{OMC}}(u, x, y;\; \eta) \;=\; \sum_{p \in P_E} \eta^{\chi_4(p)}\,u^{m_E^+(p)}\,x^{\lfloor p/A \rfloor}\,y^{p \bmod A}.$$
Because every $p \in P_E$ is already a certified prime (`P-A`) from `A.1`–`A.4`, the constant coefficient $[u^0]\,F_{P_E}^{\mathrm{OMC}}(u, 1, 1; 1)$ is identically the exact ordered `PA-PA` Goldbach count inside $[3, H)^2$ (`H=120 → min 3 at 158`, `H=720 → min 10 at 1016`, `H=5040 → min 39 at 7538`), yielding three unified forms:
1. **Full OMC Void-Cardinality Form:** $[u^0]\,F_{P_E}^{\mathrm{OMC}}(u, 1, 1; 1) \ge 1$.
2. **Gap-Interior Exclusion Form (`ExactExtractv2.md`):** An isolated hole at $E$ occurs iff $E - P_E$ embeds `100%` inside the disjoint union of composite prime-gap interiors:
   $$E - P_E \subseteq \bigsqcup_i (p_i, p_{i+1}) \;\Longleftrightarrow\; \sum_{d \ge 1} [u^d]\,F_{P_E}^{\mathrm{OMC}}(u, 1, 1; 1) = |P_E|.$$
3. **Square-Shell Linear-Collapse Form (`#128` Lifted to OMC):** Restricting $E - p$ to any single reflected square shell $J_S = [S^2 + 1, (S+1)^2 - 1] \subset [3, H)$ and cube-root screening $T_{E,S} = \{p \in P_E : E - p \in J_S,\; \forall r \le z,\; r \nmid (E - p)\}$ forces $m_E^+(p) \in \{0, 1\}$ strictly (zero two-channel collisions; verified at `H=5040, S=69, z=16`: `5040 → 19-10=9`, `6000 → 13-7=6`, `7538 → 6-3=3`), giving the purely linear sufficient condition $\exists S$ with $J_S \subset [3, H)$: $|T_{E,S}| - \sum_{z < q \le S} \mathrm{channelHitCount}(T_{E,S}, q) \ge 1$.

*(Also ties directly to the 1D Legendre Gap Final Condition `Gate G6`: on cube-root-screened $T \subseteq [S^2+1, (S+1)^2-1]$, $[u^0]\,F_T(u) = |T| - \sum_{z < q \le S} \mathrm{channelHitCount}(T, q) \ge 1$, certified early whenever monotone space-time void envelope $L_j(J) = |V_j(J)| - U_{>j}(J) \ge 1$.)*

#### 2. Factorial `0 → H → 2H` 50/50 Bisected Wave Handoff (`OngiongCOnversatoin-Endgame.pdf` pp. 9–10)
Pairing `W0 ↔ W0` on $[H, 1.5 H]$ and handing off at the exact seam $E = 1.5 H$ to `W0 ↔ W1` on $[1.5 H, 2 H]$ yields `0` holes everywhere with the `W0 ↔ W1` half maintaining $> 2\times$ the minimum floor of `W0 ↔ W0`:
- `4! = 24`: `W0↔W0` min `1` (`32`), `W0↔W1` min `1` (`38`), seam `36: (2, 2)`
- `5! = 120`: `W0↔W0` min `2` (`152`), `W0↔W1` min `4` (`182`), seam `180: (5, 9)`
- `6! = 720`: `W0↔W0` min `5` (`1,016`), `W0↔W1` min `12` (`1,096`), seam `1,080: (16, 38)`
- `7! = 5,040`: `W0↔W0` min `20` (`7,538`), `W0↔W1` min `48` (`7,712`), seam `7,560: (78, 173)`
- `4·7! = 20,160`: `W0↔W0` min `65` (`29,056`), `W0↔W1` min `151` (`30,278`)

#### 3. K-orials (`Nat.ascFactorial`) as Selective 2-and-3-Absorbed Composite-Preserving Sub-Frames (`OngiongCOnversatoin-Endgame.pdf` pp. 11–12)
A K-orial $K(a, L) = \prod_{j=0}^{L-1}(a + j) = \frac{(a + L - 1)!}{(a - 1)!}$ absorbs $L!$ automatically (so $3! = 6$ for $L \ge 3$) while preserving composite prime-power tracking:
- **Length-3 Parity Switch ($K(a, 3)$, odd $a$):** $a \equiv 1 \pmod 4 \implies v_2 = 1 \implies K \equiv 6 \pmod{12}$ (`E06`, $\chi_4$-FLIP, e.g. $K(17, 3) = 5{,}814 = 2 \cdot 3^2 \cdot 17 \cdot 19$); $a \equiv 3 \pmod 4 \implies v_2 \ge 2 \implies K \equiv 0 \pmod{12}$ (`E00`, $\chi_4$-LOCK, e.g. $K(11, 3) = 1{,}716 = 2^2 \cdot 3 \cdot 11 \cdot 13$).
- **Half-Factorial K-orials $K(\lceil P/2 \rceil, \lfloor P/2 \rfloor + 1)$:** Absorb every prime $\le P$ (`radical = P#`) with full composite-power depth while staying far smaller than $P!$: `7!/3! = 840` (`rad 210`), `11!/5! = 332,640` (`rad 2,310`), `13!/6! = 8,648,640` (`rad 30,030`).
- **Exact Channel-Isolation Switch:** Primes $p \mid K$ lock first-divisibility phase across $n_k = u + kK$; unabsorbed primes $q \nmid K$ rotate across a complete $q$-frame obeying $\sum_{k=k_0}^{k_0+q-1} w_q(n_k) w_q(E - n_k) = q(q - 1)$ if $q \mid E$ else $-q$.

---

### A.10 Combined Shadow Band, Zero-Persistence `E ↦ E + 2` Stepping Law & Carrier-Safety Cofactor-Filtering Analysis *(Reconciled from `GapStuff-ShadowBand.pdf` pp. 23–25)*

#### 1. Exact Combined Shadow Band & Uncollapsed Generating Function $\Phi_E^{\mathrm{Sh}}(u_-, u_+; z; \eta)$
Inside any physical Goldbach window $W_{\mathrm{win}}$ for even target $E$ with owner horizon $Q = \lfloor \sqrt{E} \rfloor$, define the exact lower/upper square-onset prime-divisibility channels using `#125`'s centered FTDM wave $w_{\mathrm{Orth}}(q, n)$:
$$\delta_q^-(a) \;=\; [q^2 \le a]\,\frac{w_{\mathrm{Orth}}(q, a) + 1}{q}, \qquad \delta_q^+(a) \;=\; [q^2 \le E - a]\,\frac{w_{\mathrm{Orth}}(q, E - a) + 1}{q}.$$
Sum linearly across owners $q \le Q$ (never collapsing collisions prematurely!):
$$M^\pm(a) \;=\; \sum_{q \le Q} \delta_q^\pm(a), \qquad \mathcal{O}^\pm(a) \;=\; \max\bigl(M^\pm(a) - 1,\; 0\bigr), \qquad S^\pm(a) \;=\; M^\pm(a) - \mathcal{O}^\pm(a) \;=\; 1 - P^\pm(a) \in \{0, 1\},$$
where $P^-(a) = \mathbf{1}_{\mathbb{P}}(a)$ and $P^+(a) = \mathbf{1}_{\mathbb{P}}(E - a)$. This yields two exact Shadow Band operators:
1. **Obstruction Shadow Band on Lower Primes $\mathcal{P}_{\mathrm{low}}$ (pure `P-A` carrier):**
   $$\mathfrak{S}_E^{\mathrm{obs}}(a) \;=\; P^-(a)\,S^+(a) \;=\; \sum_{q \le Q} P^-(a)\,\chi_{\mathrm{LPF}}^{\mathrm{proper}}(E - a,\, q), \qquad \sum_{a \in W_{\mathrm{win}}} \mathfrak{S}_E^{\mathrm{obs}}(a) \;=\; |A(E)| \;=\; |\mathcal{P}_{\mathrm{low}}| - W(E).$$
2. **Bilateral Shadow Band on Full Window $W_{\mathrm{win}}$:**
   $$\mathfrak{S}_E^{\mathrm{bilat}}(a) \;=\; 1 - P^-(a)P^+(a) \;=\; S^-(a) + S^+(a) - S^-(a)S^+(a), \qquad \sum_{a \in W_{\mathrm{win}}} \mathfrak{S}_E^{\mathrm{bilat}}(a) \;=\; |W_{\mathrm{win}}| - W(E) \;=\; |A(E)| + |B(E)| + |\mathrm{CC}(E)|.$$
3. **Full Uncollapsed Shadow-Band Generating Function (Preserves All 6 OMC Cardinalities + Chiral $\chi_4$):**
   $$\Phi_E^{\mathrm{Sh}}(u_-, u_+;\; z;\; \eta) \;=\; \sum_{a \in W_{\mathrm{win}}} \eta^{\chi_4(a)}\,u_-^{M^-(a)}\,u_+^{M^+(a)}\,z^a.$$
   - `[u_-^0 u_+^0]` recovers exact `PA-PA` Goldbach witnesses $W(E)$ (chiral split $W^+(E) - W^-(E)$ at $\eta = -1$);
   - `[u_-^0 u_+^{\ge 1}]` recovers upper-only misses $|A(E)|$ (identifying identically with $F_{P_E}^{\mathrm{OMC}}(u_+, x, y; \eta)$ from `A.9` on the `[u_-^0]` slice!);
   - `[u_-^{\ge 1} u_+^0]` recovers lower-only misses $|B(E)|$;
   - `[u_-^{\ge 1} u_+^{\ge 1}]` recovers double-composite collisions $|\mathrm{CC}(E)|$.

#### 2. Zero-Persistence `E ↦ E + 2` Stepping Law & Verified Checkpoints
At any fixed odd lower coordinate $a \in W_{\mathrm{win}}$, advancing the target by $+2$ moves the mirrored upper coordinate from $E - a$ to $(E + 2) - a$, two consecutive odd integers:
$$\gcd(E - a,\; E + 2 - a) \;=\; 1 \quad\Longrightarrow\quad \mathrm{Supp}_E^+(a) \cap \mathrm{Supp}_{E+2}^+(a) \;=\; \emptyset.$$
**Zero prime shadow source can ever persist at the same slot across a $+2$ step!** Every active slot $a$ executes one of strictly 4 disjoint transitions:
- **`1 → 0` (`-1`, Shadow Release `Rel`):** Previous upper composite $E - a$ becomes prime at $E + 2 - a$ (creates a new `PA-PA` survivor);
- **`0 → 1` (`+1`, New Block `Blk`):** Previous upper prime $E - a$ is struck by a fresh composite source at $E + 2 - a$;
- **`0 → 0` (Twin Persistence):** Both $E - a$ and $E + 2 - a$ are prime (exact upper twin pair!);
- **`1 → 1` (`100%` Disjoint-Source Handoff):** Both are composite, owned by strictly disjoint prime-factor sets (`0` overlapping owners).

Hence the exact window stepping balance is:
$$\Delta W(E \to E + 2) \;=\; W(E + 2) - W(E) \;=\; \bigl(\mathrm{Rel} - \mathrm{Blk}\bigr) + \bigl(\mathrm{Ent}_W - \mathrm{Ext}_W\bigr).$$
**Verified Checkpoints (`GapStuff-ShadowBand.pdf` pp. 23–25):**
- `G1 (E = 2,410)`: $|A| = \sum M^+ - \sum \mathcal{O}^+ = 6 - 0 = 6$ (zero collision excess inside small window).
- `G2A (E = 30,030)`: $|A| = 36 - 4 = 32$.
- `G2B (E = 30,030)`: $|A| = 529 - 65 = 464$.
- `G3 (E = 60,100)`: $|A| = 308 - 91 = 217$.
- `Stepping (H = 720, E = 1,016 → 1,018)`: **`66 / 66` (`100%`) disjoint handoffs**, `Rel = 15`, `Blk = 10`, `DisjointHandoffs = 41`, $\Delta W = +5$.

#### 3. Carrier-Safety & Cofactor-Filtering Verdict (OMC & Legendre Integration Audit)
Before wiring any cofactor filter into $\Phi_E^{\mathrm{Sh}}$, OMC, or a Legendre shell, classify strictly whether it **preserves** the carrier/function, **turns an exact equality into a lower bound**, or **trims the carrier**:

| Filter / Wiring Option | Carrier Preserved? | Function Preserved? | Exact Mathematical Verdict & Operational Guidance |
|---|---|---|---|
| **Option 1: `[u_-^0]` Pure `P-A` Lower-Bank Conditioning** (`A.1`/`A.3` $\Phi_{0 \to t}^{\mathrm{PA}}$) | **YES (`100%`)** | **YES (`100%` exact)** | Extracting `[u_-^0]` from $\Phi_E^{\mathrm{Sh}}$ recovers $F_{P_E}^{\mathrm{OMC}}$ (`A.9`) identically — zero composite leakage, zero `PA-PA` loss, preserves all 6 cardinalities. |
| **Option 2: Exact $z$-Rough Cofactor Filter $\mathbb{I}_{T_N}(x) = \prod_{p \le z}(1 - D_{p,1}(x))$ on Square Shell $J_S = (S^2, (S+1)^2)$** (`#128`, `A.9`, [FactorialCosetOMCRatchet.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/PairedContinuation/FactorialCosetOMCRatchet.lean)) | **YES (`100%` of primes in $J_S$)** | **YES (`100%` exact)** | For every prime owner $q \in (z, S]$ ($z = \lfloor B^{1/3} \rfloor$) and $p \le z$, $p \nmid qr \iff p \nmid r$. Late collisions vanish identically ($\mathcal{O}_{>z} \equiv 0$), collapsing $M_{>z}(n) \in \{0,1\}$ linearly with exact prime count $\pi(J_S) = |T| - \sum_{z < q \le S} \mathrm{channelHitCount}(T, q)$ (and identically on reflected Goldbach bank $T_{E,S}$ via `square_shell_linear_collapse`). **Zero carrier damage, zero function change.** |
| **Option 3: Prospective Fixed-Wheel Cofactor Upper Cap $|C_q(W, D)|$** (`OrderedVoidTransfer.lean`, `VoidCofactorRelease.lean`) | **YES** (same $T$) | **NO — changes exact equality to lower bound $L_I \le \pi(T)$** | Replacing exact $\mathrm{channelHitCount}(T, q)$ by prospective wheel capacity $|C_q(W, D)|$ is `100%` sound (`L_I ≤ π(T)`), **but** for fixed $W$ (e.g., $W = 210$) unscreened cofactor overcount grows as $c_W S \gg S/\log S$ (`S = 9,489: -70`, `S = 10^6: -62,203`). Must be paired with ordered batch release (`VoidCofactorRelease`), physical-address quadratic shadow moment $\lceil(H_2 + 2H_1)/3\rceil$ (`ShellShadowMoments`, `+51,083` at $S = 10^6$), or growing $W(S)$ — see [Legendre_Unconditional_Theory_Tracker.md](Legendre_Unconditional_Theory_Tracker.md). |
| **Option 4: `A.8` Progressive $M_N = 4 W_N$ Square-Immunity Filter $U_{M_N}^{\mathrm{imm}} = U_{M_N} \setminus \mathcal{S}_{M_N}$ on `E02/E08`** ([Mod12SquareGroupExtremisCert.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/PairedContinuation/Mod12SquareGroupExtremisCert.lean)) | **TRIMS CARRIER by $2^{-\pi(N)} \to 0$** | **SOUND SUB-CARRIER (`W_imm ≤ W`)** | Explicitly removes the tiny $2^{-\pi(N)}$ subset of primes that are quadratic residues mod $M_N$ (eliminating `100%` of $W_N$-rough squares on both arms). Preserves all 6 OMC cardinalities **inside** $U_{M_N}^{\mathrm{imm}}$ and is `100%` sound for proving $W(E) \ge W_{\mathrm{imm}}(E) \ge 1$, while trimming raw total count by $2^{-\pi(N)}$ (`6.25%` at $N=7$, `1.56%` at $N=13$, $\to 0$). Never silently equate $W_{\mathrm{imm}}(E)$ with untrimmed $W(E)$. |

---

### A.11 `PartialResearchData/ES-Calculations-Research` Archive Audit & `G2.31` Lean 4.36 Wiring — MUR, Dual Cayley Triangles, Secant–Parabola, SemiPrime Witness & Pre-Flicker Forward-Stepping Reconciliation *(Audited & Wired `2026-11-23`: `134` files, `109` unique / `25` exact duplicates → `4` `LAW-5`-clean modules, `2,128`L, `62` pub thms, `52/52` axioms clean)*

> **`G2.31` Placement Receipt (`2026-11-23`, `8,099` Lake jobs, `-D warningAsError=true`, `0` forbidden tokens, `0` overrides):**
> - **Main Proof Chain (`Goldbach/Research/PairedContinuation/`, wired directly into `FactorialCosetOMCRatchet` `(7!)²` & `(6!)²` capstones):**
>   1. [BurauAnchoredSemiprimeExclusion.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/PairedContinuation/BurauAnchoredSemiprimeExclusion.lean) (`553`L, `19` pub thms, `14/14` axioms clean) — `P1-E05..E08`, `P3-E07` Anchored Max-Gap Exclusion, `P3-E08` Burau Quadratic Gap-Energy Exclusion, `P3-E01..E06`, `P4-E07..E09`, `P2-E07`.
>   2. [DualCayleyEndpointDecoder.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/PairedContinuation/DualCayleyEndpointDecoder.lean) (`598`L, `14` pub thms, `14/14` axioms clean) — `T01–T04`, `G01–G03`, unconditional opposite-leg `F01–F03` Channel-5 Endpoint Decoder, Step-23 triangle nonresonance, and `B03` Bilateral Boolean Radius-Mask Ledger.
> - **Support Subfolder (`Goldbach/Research/PairedContinuation/Support/`, quarantined for selective future application):**
>   3. [MURAndShieldArchiveBridges.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/PairedContinuation/Support/MURAndShieldArchiveBridges.lean) (`402`L, `17` pub thms, `12/12` axioms clean) — Pillar 1 MUR / Anti-Shield / HPC Flicker / Deterministic MUR / Vertical Shield / `P_{n+1}` V12 & V17 bridges.
>   4. [SecantAndSemiprimeArchiveBridges.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/PairedContinuation/Support/SecantAndSemiprimeArchiveBridges.lean) (`575`L, `12` pub thms, `12/12` axioms clean) — Pillars 3–4 Secant–Parabola, Dual-Role Semiprime, Mod-420 Cube-Pincer (`48/210`), Exact First-Pair Extractor, and Fibonacci/Cassini/Pisano-240 bridges.

#### 1. Historical Forward-Stepping Verdict: What Was Proved Pre-Flicker vs. What Remains Open Post-Flicker
Auditing all `109` unique primary sources in `PartialResearchData/ES-Calculations-Research/` against the compiled `ExactFlickerTheorem` kernel resolves the exact question of what forward stepping was established before Flicker vs. why establishing `PA-PA` primality via Flicker/FTDM did not automatically close unbounded Goldbach continuance:

| Stepping Layer | Pre-Flicker Result (Source & Compiled EFT Anchor) | What It Actually Proved Unconditionally | Exact Remaining Boundary After Exact Flicker `PA-PA` Primality |
| :--- | :--- | :--- | :--- |
| **1. Exact Coordinate & Turnover Stepping** | Source-retaining shear $(M, r) \mapsto (M + k, r + k)$ ($L' = L$, $U' = U + 2k$, $C' = C + 2kL$); sliding-window exchange (`Window Selection Theorem.md` §7–8, `MURmaxWindowRules.lean`); ESR6 signed continuance $G_{M+1} + L_M = G_M + A_M + T_M$ (`5UP MUR Anti Shield.md` §11.7, `The P n 1 Rule Versions.md` V13, `MURTargetSums.lean`). | Exact conservation of candidates, losses, gains, entrants, and secant products across every step; zero new lower entrants between consecutive prime anchors $p < q$ until the diagonal $q + q$ enters at $M = q$. | Exact accounting identities — they receive the strict positivity margin (`L_M < G_M + A_M + T_M`, `b_W + b_R + b_E ≥ 1`, `h_producer` in Step 257–262) as an open premise. |
| **2. Fixed-Cutoff Modular / Primorial Stepping** | Fixed-cutoff primorial advance `U12` ($M \mapsto M + P_z$ adds $+|\mathcal{A}_z(2M)|$ raw bi-rough survivors); `P_{n+1}` Prefix recurrence (`The P n 1 Rule Versions.md` V2/V6); Deterministic finite-$Q$ capacity (`5UP HPC MUR Deterministic.md` §§4–8: $n\rho_Q > \prod_{q \in Q}(1 + f_q) - 1$, e.g. $n \ge 485$ for `{11,13,17,19,23}`, sharp cyclic max-gap $G_Q$); coset pairs (`CosetContinuation.lean`). | **Genuine infinite forward stepping for any fixed finite prime set $Q$** (arbitrarily distant intervals guaranteed a $Q$-safe slot; infinitely many prime pairs in every even residue class $\bmod W$). | Only certifies primality below the square barrier $p_{\mathrm{next}}^2$ (`FactorialSplitter.md` §2/8, `5UP MUR Anti Shield.md` §3–4). Once $|Q| = \pi(\sqrt{E})$ grows with $E$, the generic inclusion–exclusion allowance $U_Q = \prod(1 + f_q) - 1$ grows exponentially. |
| **3. Local Complete-Primality Shields** | Target Shield / first-missing-prime $q_E^2$ frontier (`The Shield in 5UP MUR.md` §2, `GuardedShield.lean`); sub-cubic Secant Wing $M^2 - r^2 < q^3$ / square screen $s(s+1) > 2M$ (`CubeFloorSecantWing.lean`). | Pure modular clearance **is** `100%` equivalent to `PA-PA` primality inside the guarded zone. | Infinite families have **empty** $q_E^2$-shield zones (proved in `GuardedShield.squarelike_E4_family_empty_guardedUpperShield`: $M = 30050 + 2850k$, $q_E = 3$); for any fixed $R$, `CosetContinuation.both_windows_composite_of_lcm_dvd` builds targets with both $[E-R, E]$ and $[M-R, M+R]$ completely composite. |
| **4. Post-Flicker Exact `PA-PA` Stepping** | Exact FTDM/RASTER `PA-PA` primality (`A.1`–`A.4`), One-Arm Ratchet repeating middle core (`ForwardBitmapStepping.lean`), `E ↦ E + 2` zero-persistence handoffs (`A.10`), disjoint LPF/GPF first ownership (`#067`, `A.5`). | **Completely eliminates the pre-Flicker `PA-PA` primality blind spot** on any bounded target up to $(N!)^2 - 1$ with zero double-counting and exact disjoint transitions. | Because the active composite horizon $\sqrt{E}$ advances with $E$, discharging the remaining symbolic survival inequality (`Blk < W(E) + Rel + Ent_W - Ext_W`, equivalently $W(E) \ge 1$ for all $E \ge (7!)^2$) remains the single hanging lemma. |

#### 2. Pillar 1 — MUR (Already Formalized vs. High-Value Unported Archive Gems)
- **Already Formalized in EFT Kernel:** Window Identity $K + P = I + G$, sliding boundary exchange, coverage weights $w_\ell(j)$, matched-overlap certificate $B_W(\mathcal{M}) \le G(W)$, 5-term MUR ledger, Adapters A/B/C, Signed Stage-Discrepancy Telescope $G = A_{\mathrm{phys}} - D_{\mathrm{mod}}$, V58/V59/V68 Anti-Shield, Ten-Route Shield Portfolio (`#078`–`#081`, `#086`–`#096`), `GuardedShield.lean`, `MURTargetSums.lean`, `ForwardBitmapStepping.lean`, `InwardContinuance.lean`.
- **Now Compiled in `Support/` (`G2.31` — [MURAndShieldArchiveBridges.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/PairedContinuation/Support/MURAndShieldArchiveBridges.lean), `12/12` axioms clean):**
  1. **Fixed-Prime-Leg Anti-Shield Noncollision (`5UP MUR Anti Shield.md` §§5, 10 — Step 22–23):** For any prime leg bank $A$ of diameter $\mathrm{diam}(A) < 2 q_{\min}$ (e.g., $A_8 = \{3, 5, 7, 11, 13, 17, 19, 23\}$ with $\gcd(E - a, 420) = 1$, $\mathrm{diam} = 20 < 22$), no prime $q \ge 11$ can divide two distinct complements $E - a, E - b$, yielding $\#\text{prime complements} \ge \max(0, \#\text{admissible legs} - \#\text{possible LPF owners})$ (complementary to `InwardContinuance.short_ray_operand_bound`, where each upper mixed semiprime spends 2 distinct primes on a short ray: $2|V| \le 2|V \cap W| + |D|$).
  2. **Exact R1–R10 Slack-Loss Decomposition (`5UP_Bridge_Lab_Step262_R1_R10_Mathematical_Review_2026-11-09_v4.md` L61–76):** On the square-root-screened carrier $|K| = P + S_{\mathrm{SQ1}} + S_{\mathrm{P2}}$, any species-credit lower bound splits losslessly into four nonnegative slacks:
     $$L + C_{\mathrm{SQ1}} + C_{\mathrm{P2}} - Q_{\mathrm{SQ1}} - Q_{\mathrm{P2}} \;=\; P - \left(c + \sum_{\sigma \in \{\mathrm{SQ1}, \mathrm{P2}\}} (e_\sigma + a_\sigma + b_\sigma)\right),$$
     with $c = |K| - L$ (carrier undercount), $e_\sigma = |T_\sigma| - |S_\sigma|$ (catalog excess), $a_\sigma = Q_\sigma - |H_\sigma|$ (row-cap slack), and $b_\sigma = |R_\sigma| - C_\sigma$ (uncaptured rejection credit).
  3. **Exact Same-Owner Return Divisibility & Spectrum Stability (`5UP MUR HPC Flicker.md` §§6, 8–10):** Between aligned factorial Wave segments $j$ and $j + h$, a higher prime $q > N$ keeps ownership of Prefix slot $u$ **iff $q \mid h$**; hardened $N = 11$ audit confirms `93.14%` physical owner-bitmap turnover vs. `< 0.77%` net population drift and `2.34%` $L^1$ owner-spectrum drift, with monotonically shrinking square-frontier width $\sqrt{(j+1)A} - \sqrt{jA} = \sqrt{A}/(\sqrt{j+1} + \sqrt{j})$.
  4. **Deterministic Finite-$Q$ Cyclic Max-Gap & PrefixMask Rank (`5UP HPC MUR Deterministic.md` §§5–8):** Exact shifted window count $C(s, hL + r) = hD + C(s, r)$, sharp phase-independent bound $D_Q^*$, and exact necessary-and-sufficient cyclic max-gap threshold $G_Q = \max_i g_i$ (`G_Q = 4` for `{5, 7}`).
  5. **Vertical Shield Prime-Power Period Compression (`5UP MUR Vertical Shield.md` §§11–13):** Under anchor $A$, prime-power layer $p^j$ has exact period $T_{p^j}(A) = p^{\max(0, j - v_p(A))}$ (compressed to period `1` when $v_p(A) \ge j$); affine exponent orbits $MB^e + C$ tile a 2D torus of size $p \cdot \mathrm{ord}_p(B)$, and square scaling preserves squarefree core $s(c^2 N) = s(N)$.
  6. **17-Version `P_{n+1}` Synthesis (`The P n 1 Rule Versions.md`):** Consolidates V1–V17, including V12 Midpoint-Saturation Coverage Deficit $D_{j+1} - D_j = (Q_{j+1} - Q_j) - (j+1) + O_{j+1}$ and V17 mutually exclusive Fibonacci index locks ($z(q) \mid k$ in-phase midpoint lock vs. $z(q) \mid k - 1$ temporal strike persistence).

#### 3. Pillar 2 — Dual Cayley Triangles (`5UP_Dual_Cayley_Triangles_and_Boolean_Radius_Masks_2026-11-05_v1.md`, `Oct25_Research.MD`, `Fibonacci Index.md`)
- **Already Formalized in EFT Kernel:** [CayleyTrianglesPyelotomy.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/CayleyTrianglesPyelotomy.lean) (`pyelotomyOddCofactorWedge`, `cayley_retained_source_tangent_and_mod12_radius_classes`) and [CubeFloorSecantWing.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/CubeFloorSecantWing.lean) (`quadraticDecoder ℓ M r = M^2 + (ℓ - 1)r^2`).
- **Now Compiled in Main Proof Chain (`G2.31` — [DualCayleyEndpointDecoder.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/PairedContinuation/DualCayleyEndpointDecoder.lean), `14/14` axioms clean; note: real-valued bisection defect left out by `LAW-4` pure-discrete quarantine):**
  1. **Complete 4-Triangle Coordinate System, Half-Angle Cayley Slopes & Reduced-Denominator Lock (`T01–T04`, `G01–G02`):** For $p = M + r$, $s = M - r$, $g = \gcd(M, r)$, vertices $A=(p,0)$, $B=(s,0)$, $C=(2M,p)$, $D=(M,p)$, $H=(2M,s)$, $F=(M,s)$ obey:
     - Dual areas $\mathcal{A}_+ = rp$, $\mathcal{A}_- = rs$: $s^2 + 2\mathcal{A}_- = W = M^2 - r^2 = p^2 - 2\mathcal{A}_+$, $\mathcal{A}_+ + \mathcal{A}_- = 2Mr$, $\mathcal{A}_+ - \mathcal{A}_- = 2r^2$;
     - Rational Cayley slopes & quotient sectors:
       $$t = \tan\angle BCA = \frac{r}{M}, \quad w = \tan\!\left(\frac{\angle BDA}{2}\right) = \frac{r}{p} = \frac{t}{1+t}, \quad v = \tan\!\left(\frac{\angle BFA}{2}\right) = \frac{r}{s} = \frac{w}{1-2w}, \quad \frac{s}{p} = \frac{1-t}{1+t} = 1 - 2w,$$
       $$k = \lfloor p/s \rfloor \iff \frac{k-1}{2k} \le w < \frac{k}{2(k+1)}, \qquad \mathrm{den}(w) = \frac{p}{g}, \qquad \mathrm{den}(v) = \frac{s}{g}$$
       (on primitive radii $g = 1$, reduced denominators recover the exact endpoints $p, s$ with lossless LPF/GPF/PrimeEX structure);
     - Constant circle power $\mathrm{Pow}_O(F) = \mathrm{Pow}_O(D) = -M^2$ around $O = (M, M)$ ($OA^2 = M^2 + r^2$) and cyclic Ptolemy $p^2 + s^2 = (2r)^2 + 2ps$.
  2. **Unconditional Opposite-Leg Boolean Channel-5 Endpoint Decoder (`G03`, `F01–F03`):** While `CubeFloorSecantWing.lean` encodes the combined OR-gate $[5 \mid J] \iff 5 \mid s \lor 5 \mid p$ ($J = CF^2 = M^2 + 4r^2$), the opposite legs $D_- = BF^2 = r^2 + s^2$ and $D_+ = BD^2 = r^2 + p^2$ satisfy $D_- \equiv r^2 \pmod s$, $D_- \equiv 5r^2 \pmod p$ (and symmetrically for $D_+$), **disambiguating which exact endpoint carries channel 5 without primitivity (including the shared $5 \mid M, 5 \mid r$ case)**:
     $$[5 \mid p] \iff [5 \mid J] \land [5 \mid D_-], \qquad [5 \mid s] \iff [5 \mid J] \land [5 \mid D_+],$$
     with general family $N_d = M^2 + d^2 r^2 = W + (d^2 + 1)r^2$ obeying $\gcd(N_d, W) = g^2 \gcd(d^2 + 1, W/g^2)$ (selecting every prime $\ell \mid d^2 + 1$).
  3. **Triangle Geometric Nonresonance & Bisection Defect (`5UP MUR Anti Shield.md` §11, `Oct25_Research.MD` §§1, 4):** With $H = p^2 + s^2 = 2(M^2 + r^2)$ and $E^2 - H = 2ps$, every odd prime $t < p$ obeys $H \equiv E^2 \pmod t \iff t \mid s \iff r \equiv M \pmod t$. The even-anchor ray satisfies $\theta_E < \theta_M/2$ with exact horizontal bisection defect $E - X_{\mathrm{bis}} = 2\mathcal{A}_- / (M + \sqrt{r^2 + s^2})$.

#### 4. Pillar 3 — The Secant–Parabola (`5UP_Countercase_Vol1`, `Omega Signature OMC.md`, `OMC Omega Modular Complement.md`, `Combining the procession.md`)
- **Already Formalized in EFT Kernel:** [SecantParabola.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/SecantParabola.lean) (`secantProduct`, strict antitonicity & injectivity) and [CubeFloorSecantWing.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/CubeFloorSecantWing.lean) (`product_add_radius_sq`, `cube_floor_secant_wing_zero_obstruction`, `single_square_screen_iff`).
- **Now Compiled in `Support/` (`G2.31` — [SecantAndSemiprimeArchiveBridges.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/PairedContinuation/Support/SecantAndSemiprimeArchiveBridges.lean), `12/12` axioms clean):**
  1. **Secant-Line / Parabola-Intersection Realization (`Omega Signature OMC.md` §10.2, `Ordered Coset OMC.md` §14.5):** The secant line $y = Ex - C_R$ intersects $y = x^2$ at roots $x^2 - Ex + C_R = 0 \implies \{M - R, M + R\}$ with exact discriminant $E^2 - 4C_R = 4R^2$, physical product band $6M - 9 \le C_R \le M^2$, and inverse radius $R = \sqrt{M^2 - C_R}$.
  2. **Four Exact Secant-Chord & Advance Laws (`5UP_Countercase_Vol1` Thm 1.2, `OMC Omega Modular Complement.md` §12.3):**
     - Cross-radius chord: $C_M(R_1) - C_M(R_2) = (R_2 - R_1)(R_1 + R_2)$ and $H(R_2) - H(R_1) = 2(R_2 - R_1)(R_1 + R_2)$;
     - Intra-ray cofactor secant chord ($U_{R_i} = q k_i$): $C_M(qk_1 - M) - C_M(qk_2 - M) = q(k_2 - k_1)(q(k_1 + k_2) - 2M)$;
     - Target-advance secant step ($L$ fixed): $C_{M+k}(R+k) = C_M(R) + 2k L_R$;
     - Dilated cofactor-gap law (`Combining the procession.md` §2): $G_i = B(q_{i+1}^e - q_i^e) - 1$ for fixed source $B$ (`P-B` linear in $p$, `P/SQ` quadratic in $p^2$, `P/C` cubic in $p^3$).
  3. **Secant–Parabola Boolean Predicate (`The Native Omega Function.md` §§3, 5, `04_Goldbach_Connections` §4):** Exact Boolean classifier is $\chi_E(R) := \Omega_5(M^2 - R^2) - 2 = (\Omega_5(L) - 1) + (\Omega_5(U) - 1) = 0 \iff (M-R, M+R)$ is `PA-PA` (collapsing to pure odd-divisor clearance `clearsDecoder` inside the sub-cubic wing $M^2 - r^2 < q^3$).

#### 5. Pillar 4 — The SemiPrime Witness (`04_Goldbach_Connections`, `Omega Signature OMC.md`, `stuf/Prefix-Flicker.md`, `stuf/TrackA_Burau_Gap_Exclusion_Derivation`, `stuf/TrackA_Four_Principles_420k`, `5UP_Generalized_Goldbach_Pair_Selector`)
- **Already Formalized in EFT Kernel:** [SemiprimeWitness.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/SemiprimeWitness.lean), [SemiprimeWitnessLock.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/SemiprimeWitnessLock.lean), `Operations/OMC/` (`semiprime_pincer_or_cube`), `Goldbach/Research/ProofPathChecks/{SemiprimeOwnerMatching, SemiprimeFactorTransfers, PrimorialFactorTransferBand}.lean`, `Goldbach/Research/MirroredMUR/InwardContinuance.lean`.
- **Now Compiled (`G2.31` — Item 3 in Main Proof Chain [BurauAnchoredSemiprimeExclusion.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/PairedContinuation/BurauAnchoredSemiprimeExclusion.lean) `14/14` clean; Items 1, 2, 4 in `Support/` [SecantAndSemiprimeArchiveBridges.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/PairedContinuation/Support/SecantAndSemiprimeArchiveBridges.lean) `12/12` clean):**
  1. **Dual-Role Semiprime Correspondence (Never Conflate Role 1 & Role 2!):**
     - **Role 1 (Witness Product $\Sigma : \mathcal{S}_{\mathrm{even}} \to \mathcal{E}$):** $\Sigma(pq) = p + q$ ($\Sigma(4) = 4$); $\bigcup_{E \ge 6 \text{ even}} \mathcal{W}_E^\Omega = \{C \text{ odd} : \Omega(C) = 2\}$; GPF shell image $\Sigma(\mathcal{PP}(p_n)) = \{p_n + p_i : 1 \le i \le n\}$ (`04_Goldbach_Connections` §3, `Omega Signature OMC.md` §10.3).
     - **Role 2 (Rough Upper Obstruction Semiprime $U = qt$, $b < q \le t$):** On the square-root-screened carrier $R_M = K_b(M)$, every composite upper endpoint is strictly `SQ-A` or `P-2` **and simultaneously serves as a Role-1 Goldbach witness for the smaller even target $e' = q + t \in [2B,\; B + \lfloor(2M - 3)/B\rfloor]$** ($B = \lfloor \sqrt{M} \rfloor + 1$, `stuf/Prefix-Flicker.md` §3).
  2. **Unrestricted OMC Pincer Mod-420 Cube Exclusion (`OMC Omega Modular Complement.md` §12.1):** The cube-pincer exception $(a, b) = (p, p^2)$ ($E = p(p+1)$) occupies only `48/210` even residue classes $\bmod 420$ (`24/105` $\bmod 210$), leaving `162/210` classes arithmetically cube-free.
  3. **Three Purely Spatial / Burau Semiprime-Exclusion Certificates (`stuf/TrackA_Burau_Gap_Exclusion_Derivation` §§3–7, `stuf/TrackA_Four_Principles_420k` P3–P4):**
     - *Local Owner-Gap & Valuation-Depth Lock (`P4-E07/E08/E09`):* Same-owner rough semiprimes satisfy $2p \mid |r_2 - r_1|$ ($|r_2 - r_1| \ge 2p$), and a square $p^2$ vs. mixed $pq$ obeys $v_p(|pq - p^2|) = 1$ strictly ($2p \mid$, $p^2 \nmid$).
     - *Anchored Max-Gap Exclusion (`P3-E07`):* Augmenting $R_M$ and coarse semiprime catalog $S_M$ with boundaries $\{0, M-2\}$, **$D_S > D_R \implies R_M \setminus S_M \ne \varnothing$** (independent of total population counts!).
     - *Burau Quadratic Gap-Energy Exclusion (`P3-E08`):* **$D_S^2 > \mathcal{E}_R = \sum \delta_i^2 \implies R_M \setminus S_M \ne \varnothing$**, linked to exact Burau crossing energy drop $\mathcal{E}_{\mathrm{unsorted}} - \mathcal{E}_{\mathrm{sorted}} = 2(s_2 - s_3)(s_4 - s_1) > 0$, coalescence energy gain $+2ab$, counter-moving velocities $+210$ vs. $-210$ (collision iff $420k = a + pq$), and exact semiprime activation interval $\lceil(pq+3)/420\rceil \le k \le \lfloor(p^2 - 1)/210\rfloor$ (`P2-E07`).
  4. **Deterministic RSC First-Pair Extractor, Catalan Weight & Fibonacci Gear Atlas (`5UP_Generalized_Goldbach_Pair_Selector` §§2–8, `Fibonacci Index.md` §§1–3):** Exact RSC selector $J_E(a) = [k(a)+k(E-a) + 2(B(a)+B(E-a)) + 3(\ell(a)+\ell(E-a)) = 2]$, first-pair output $p(E) + q(E) = E \cdot S(E)$, positive Catalan pair mass $K(E) = \frac{1}{2}((-1)^{M-1}[x^E]C_{P,E}(x)^2 + \Pi(M)/M^4)$, and exact arbitrary-midpoint Fibonacci coordinates $M = F_n + \delta$ ($0 \le \delta < F_{n-1}$) with 240-state Pisano wave atlas $\bmod 420$ and Cassini radius lock $r^2 \equiv (-1)^n \pmod M$.

---

### A.12 Cross-Conjecture Probe & Bridge Sync (`2026-11-23`: `R027 + G0.5` Carry-Back, `GRH14` $L_B = e^{\psi(B)}$ Shared Bridge & `OffsetTimingReciprocalWave` `LAW-5` Promotion)

1. **`R027` + `G0.5` ($abcd$) Legendre → Goldbach Carry-Back ([probe_legendre_r027_and_g05.py](file:///home/nothideokuze/NewMagik/Python/legendre_r027_g05_probe/probe_legendre_r027_and_g05.py) → [JSON](file:///home/nothideokuze/NewMagik/Python/legendre_r027_g05_probe/probe_legendre_r027_and_g05_results.json)):**
   - **Reflected Legendre-Shell Goldbach (`#128` linear collapse):** At every tested hard shell where `L26` turns negative, `R027(2S)` stays strictly positive with `G0.5 C3_exact = True` (`S = 1,000, E = 1,002,004`: `G = 28, L26 = -2 → R027(2S) = +14`; `S = 6,715, E = 45,104,658`: `G = 235, L26 = -41 → R027(2S) = +66`; `S = 9,489, E = 90,060,102`: `G = 325, L26 = -58 → R027(2S) = +71`).
   - **Full-Window `R027` Across All 6 Mod-12 Rails at `(6!)² = 518,400` (`z = 80, D = 6,400`):** Recovers **`75.1%–92.7%`** of `S - U` across every single Mod-12 rail: `E00 (518400): +4,360 / 4,708 (92.6%)`, `E02 (518402): +1,294 / 1,723 (75.1%)`, `E04 (518404): +1,627 / 1,932 (84.2%)`, `E06 (518406): +3,891 / 4,197 (92.7%)`, `E08 (518408): +1,759 / 2,011 (87.5%)`, `E10 (518410): +2,206 / 2,403 (91.8%)`.
2. **`J1` ↔ `GRH8` ↔ `GRH11` Shared $L_B = \mathrm{lcm}(1..B) = e^{\psi(B)}$ Bridge (`GRH14`):** [LcmAnchorChebyshevPsiBridge.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/RiemannHypothesis/Research/LcmAnchorChebyshevPsiBridge.lean) (`336`L, `8/8` axioms clean, `-D warningAsError=true`, `0` overrides) unconditionally welds `J1`'s compressed anchor `lcmAnchor B` to `GRH8` via the exact pure-`ℕ` multiplicative folding `lcmAnchor B = primorialAnchor B * lcmAnchor (Nat.sqrt B) * oddGeThreePowAnchor B` and `GRH11`'s Legendre open-shell cancellation.
3. **`OffsetTimingReciprocalWave.lean` `LAW-5` Hygiene Promotion:** [OffsetTimingReciprocalWave.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/OffsetTimingReciprocalWave.lean) (`871`L, `0` forbidden tokens even in comments, `0` `maxRecDepth` overrides, `-D warningAsError=true` PASS) replaced `set_option maxRecDepth 20000` with structural balanced-tree `noOddDivTree` primality witnesses and chunked `auditScanLoop` proofs, preserving all `44` declarations with zero breaking changes across all downstream importers (`69/155` `Goldbach/Research/` files now strictly `LAW-5`-clean).
4. **Newton's Shadow Clock, Fourth-Root Bipartite Buchstab Clocks, Ptolemy's *Harmonics* & Euclidean Solids Compendium (`NSC-1`–`NSC-12`, Isolated Pre-Formalization Subfolder):** [REPORT_Antigravity_NSC_Investigation.md](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/research/Antigravity_Newtons_Shadow_Clock/REPORT_Antigravity_NSC_Investigation.md) — complete **`14`-script / `14`-JSON** pre-formalization compendium (`nsc1`–`nsc12` + `nsc2b`, `nsc7b`):
   - **(a) Phase-Filtered Cross-Owner & Clipped `F7–F13` Gram (`NSC-1`, `NSC-2`, `NSC-5`):** Phase-filtered $k_p k_q \le J_{p,q}$ binds `100%` of heavy pairs (vs. `0/276` unfiltered); clipped off-diagonal Gram covariance is only `+1.1%` at `10! h = 210` (`96%` inside Large-Sieve $p \le \sqrt{L}$) and strictly negative (`-11.0%` to `-50.2%`) on every refined branch (`h = 2310, 30030`).
   - **(b) Pythagorean Generalized Pentagonal 0-Carry Spawning, `(A, G, H, C)` Triangle & Gudermannian *Almagest*–*Harmonics* Unification (`NSC-3`, `NSC-4`, `NSC-9`, `NSC-10`):** `34,546/34,546` exact checks of $\mathcal{P}(p^e m) = p^{2e}\mathcal{P}(m) + \mathcal{P}(p^e)$, `iff` prime-power depth detection, commuting CRT corners, Euler–$\chi_{+12}$ sign law $(-1)^k = \chi_{+12}(6k\pm 1)$, and exact unification $z_M(r) = \frac{H}{C} + i\frac{g}{C} = \frac{ab + i\,12\Delta\mathcal{P}}{12\Sigma\mathcal{P} + 1}$ with $\tan(\theta/2) = \frac{r}{M} = \tanh(\frac{1}{2}\ln(b/a))$ (`528/528`, err `3.91e-14`), Modular Gaussian Pole dichotomy (`0` poles for inert $q \equiv 3 \pmod 4$ vs. `2` poles for Pythagorean $q \equiv 1 \pmod 4$), and Terminating Newton Energy Evolution ($\Delta_M^3(\text{Burau}) = \Delta_M^3(Q_M^{\mathrm{int}}) = \Delta_M^5(Q_M^{\mathrm{anch}}) = 0$).
   - **(c) 2D Triangle-Free Static Bipartite Upgrade & Lag-Free Symbolic Gram Floor (`NSC-6`, `NSC-7`, `NSC-7b`):** `100.00%` exact zero-slack equality on EVERY Legendre shell $S \ge 1$ (`1..1,000` exhaustive + `1,000,000`) and `99.81%` exact Goldbach recovery at `10!` (`9,133/9,150`, only `11` uncollapsed hypercube edge cases — strictly `6` flat $A$-triangles + `5` height-2 $A$-powers, `0` in top square shell), boosting **100% lag-free** symbolic Bipartite `F7–F13` Gram + Laguerre–Samuelson floors to **`+378`** on `9! h = 210, ph = 92` (`var_r = 0.919`) and **`+5,099`** on `10! h = 2310, ph = 268` (`var_r = 0.917`), plus `+5,078` 4th-moment floor on unrefined `10! h = 210` (`1,728` lags).
   - **(d) Buchstab Quadratic Shell Clocks & Linear-vs-Quadratic Harmonic Duality (`NSC-8`, `NSC-9`):** Proves `100%` zero-persistence consecutive-shell bipartite edge turnover ($pq > S^{7/6} > 4S + 4$, `0` persisted on `12/12` transitions) and the exact pure-`ℤ` Period-$p$ Quadratic Sawtooth $p \cdot A_p(S) = 2S + (S^2 \bmod p) - (((S+1)^2 - 1) \bmod p)$ (`10,000/10,000`). At `L = 2,310 = 11#`, **Goldbach concentrates `98.06%` of AC variance in `q ≤ 15` (`52.7×` WN) and `94.36%` in Just-Intonation `5-smooth` harmonics** (`q = 3: 82.78%`, `q = 5: 10.28%`, `q = 7: 3.01%`), whereas **Legendre is flat white noise (`q ≤ 15: 1.57%`)** via quadratic Gauss sums (`T_z` CV `0.191%` at `S = 50,000`).
   - **(e) Greedy `(Q_M, C_M, F_3)` Diminishing-Capacity Pincer, Exact-Depth $U(W_p)$ Wavelets, Størmer/Mahler Ceilings & Euclidean Solids (`NSC-10`, `NSC-11`, `NSC-12`):** Greedy Cauchy–Schwarz cardinality producer lifts `(Q_M, C_M, 3D F_3)` to **`1,324 / 1,734` (`76.4%`) saturated-cell rescues** (`|S| = |R|`, `3D F_3` beats `2D Q_M` by `+15` & Burau by `+72`, `110` `Q_M/C_M` complementary cells); exact-depth $V_{p,=e}$ lifts onto $U(W_p)$ with extended `100%` pure lock to $p^e p_{\mathrm{next}}^2$; Mahler audit finds **`0` all-smooth 4-slot centered blocks** even in `11`-limit; and **5 Euclidean Solids $\Delta^3$** yield the exact `6k ± 1` Cubic-Onset (`C-A`) Centered-Hexagonal law $(6k\mp 1)^3\pm 1 = 18 k H_{2k+[+]}$, $\mathrm{Dod}_k = P_5(k)(3k-2)$, 3D Cubic Spawning, and `44×` WN log-space quasicrystalline Bragg order.
   - **(f) Formalized & Kernel-Verified (`G2.33` — `3` `LAW-5`-Clean Lean 4.36 Modules, `2,140` Lines, `46` Pub Thms, `41/41` `#print axioms` Clean, `-D warningAsError=true`, `0` Forbidden Tokens, `0` Overrides):** Crystallized unconditionally in [FourthRootBipartiteLegendreIdentity.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/PairedContinuation/FourthRootBipartiteLegendreIdentity.lean) (`861`L, `17` pub thms, `12/12` clean; note Lean also caught the genuine `C = 1` edge case where `2 ∈ B_hi`, locking `cubic_shell_fourthRoot_bipartite_exact_identity` accurately to `C ≥ 2`), [PythagoreanPentagonalAndCubicSpawningBridge.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/PairedContinuation/PythagoreanPentagonalAndCubicSpawningBridge.lean) (`659`L, `17` pub thms, `17/17` clean), and [PtolemyPythagorasEnergyPincerAndMomentFloor.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/PairedContinuation/PtolemyPythagorasEnergyPincerAndMomentFloor.lean) (`620`L, `12` pub thms, `12/12` clean).

---

### A.13 Formal Goldbach Path-Elimination Guardrails (`GB-GUARD-01`–`GB-GUARD-17`, `TP-GUARD-01`–`02`, `LEG-GUARD-03`–`04`) & Surviving-Lane Consolidation (`2026-11-25`)

Reproduced in exact zero-approximation arithmetic up to `4,000,000` ([01_path_elimination_and_ratchet_bakeoff.py](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/research/Antigravity_Path_Elimination_and_Ratchet_Probe/01_path_elimination_and_ratchet_bakeoff.py) → [JSON](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/research/Antigravity_Path_Elimination_and_Ratchet_Probe/bakeoff_and_ratchet_summary.json) & [bakeoff_audit.log](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/research/research_goldbach_path_elimination/bakeoff_audit.log)) and audited against Codex Batches 3–5 ([Batch 3](../research/Codex_GapPlacement_Batch3/REPORT_Codex_GapPlacement_Batch3.md), [Batch 5](../research/Codex_GapPlacement_Batch5/REPORT_Codex_GapPlacement_Batch5.md)) and `5UP_v5`–`v21`:

| Guardrail ID | Eliminated Bound / Shortcut | Verified Failure Mechanism & Crossover | Operational Rule |
|---|---|---|---|
| **`GB-GUARD-01`** | Fixed-wheel prospective cofactor cap (`OrderedVoidTransfer` / `A.10 Opt. 3`) | Unscreened composite overcount scales as $c_W S \gg S/\log S$ (`-70` at $S = 9{,}489$, `-62,203` at $S = 10^6$). | Never use fixed wheel $W$ as an all-scale proof bound without growing $W(S)$. |
| **`GB-GUARD-02`** | Fixed-$k$ anchor forest / union credit (`shear_explorer` / `BS-1` fixed $K$) | Any fixed finite anchor set leaves an uncredited Mertens tail $\sum_{q \ge p_{k+1}}^{\sqrt{H}} 1/q \to \infty$ (crosses `1.0` at $q = 1{,}627$ for 1-anchor, `2,999` for 2-anchor, `4,931` for 3-anchor, `7,759` for 4-anchor). | Keep strictly for finite-base audits; use **growing cutoff** $z = E^{1/(R+1)}$ (`H6` `BS-2`/`BS-3`, $R \le 6$) instead. |
| **`GB-GUARD-03`** | Pure $L^2$/Parseval Reset-Circle bound (`ResetCircleG3Convolution` on $\mathbb{Z}/X\mathbb{Z}$) | By Parseval, AC tail $|C| - |C|^2/X \sim X/\log X \gg X/(\log X)^2 \sim \mathrm{DC}$; ratio diverges as $\Theta(\log X)$ (`6.10×` at `2.4k` → `13.36×` at `10!`). | Formal circle-method minor-arc guardrail; never chase pure $L^2$ Parseval bounds on $\mathbb{Z}/X\mathbb{Z}$. |
| **`GB-GUARD-04`** | Route A1 1D `ALL_semi(E)` shortcut on Non-Threevens (`E02`/`E04`/`E08`/`E10`) | Only 2 of 4 prime rails are active on non-Threevens, so `ALL_semi / \|V_b\|` exceeds `1` (`1.29×`–`1.34×` fail at `10!`), whereas Threeven `E00`/`E06` (4/4 prime rails active!) stays `< 1` (`0.42×` at `10!`, asymp `0.9462 < 1`). | Restrict 1D `ALL_semi` shortcut strictly to Threevens (`E00`/`E06`). |
| **`GB-GUARD-05`** | Global Burau Gap-Energy (`P3-E08`: $D_S^2 > \mathcal{E}_R$) on full $K_B(M)$ | Global gap energy scales as $\mathcal{E}_R \sim M(\log M)^3$ (fails 4/5 scales through `1M`: `50.3M < 81.0M`). | Replace global `P3-E08` with local tile-level `P3-E07` Max-Gap ($D_S > D_R$, passed `6/6` through `10!`). |
| **`GB-GUARD-06`** | Fixed-$h$ full-shell Laguerre–Samuelson (`ls2`) across $D = (N-1)!$ | With $L = D/h$, $\mu/(0.92 L) \propto h/(N (\log N)^2) \to 0$ (turns negative at `26!` for `7#`, `115!` for `11#`, `697!` for `13#`, `6,140!` for `17#`). | Cap $L \ll H/(\log H)^2$ via short-lag windows OR grow $h(N)$ (e.g. Mod-35/385 phase boxes `H4b`). |
| **`GB-GUARD-07`** | `BS-2` pairwise crossing credit at $R \ge 7$ ($z \le E^{1/8}$) | Asymptotic main-term coefficient $1 - s + s^2/R$ with $s = \ln((R+1)/2)$ turns negative at $R = 7$ (`-11.17%`), whereas **$R \in \{2, 3, 4, 5, 6\}$ all stay strictly positive to $E \to \infty$** (`+67.67%` at $R=2$, `+46.70%` at $R=3$, `+29.36%` at $R=4$, `+14.28%` at $R=5$, `+0.88%` at $R=6$). | Operate growing-cutoff `BS-2`/`BS-3` strictly at $R \le 6$ (ideally $R = 2, 3$ with unconditional completing-the-square main term + Batch 3–4 rough-dense cutoff $p_i p_j \le u/p_*$). |
| **`GB-GUARD-08`** | Naive temporal half-credit rule ($\Delta C \ge \Delta U / 2$ on fixed carrier $F$) | Exact multiplicity-defect identity $U - 2C = n_1 - J$ ($J = \sum_{j \ge 3}(j-2)n_j$, formally proved in `G2.37` `half_credit_step_iff_singleton_le_excess`) shows $\Delta U \le 2\Delta C \iff \Delta n_1 \le \Delta J$; failed on `16,294 / 83,915` eligible rows (`522 / 871` binding branch minima, e.g. `full9` phase `146`: $\Delta U = 175, \Delta C = 44, \Delta n_1 = 104, \Delta J = 17$, [v5 REPORT](../research/5UP_Triangular_Shear_Recovery_v5/REPORT.md)). | Never assume half-credit on temporal excursions; bound singleton growth $\Delta n_1 - \Delta J$ explicitly or use `R = 2` (`W = |F| - U`) / `BS-2` $R$-cap crossing credit. |
| **`GB-GUARD-09`** | Dropping CRT intersections purely because conductor $pq > J$ | Counterexample at $13!$ `E08` ($E_0 = 7{,}005{,}398{,}408$, $J = 141$): `59,497` and `59,509` are simultaneously struck at `t = 0` by `21,767` and `13` despite conductor $pq = 282{,}971 > 141$ ([v16 REPORT](../research/5UP_High_Order_Cluster_Bound_v16/REPORT.md) §1). | Conductor $> J$ implies at most **one** hit (`≤ 1`), NEVER zero (`= 0`); never drop tail residuals solely on $d > J$. |
| **`GB-GUARD-10`** | Assuming Frobenius pair escape (`G2.38b`) extends to inherited 3-cycles | Explicit 3-cycle counterexample at $E = 181{,}848$, $z = 302$: `397 → 419 → 421 → 397` all divide each other's returned arms $E - p_i$ ([v20 REPORT](../research/5UP_Inherited_Source_Escape_v20/REPORT.md) §4). | Frobenius escape (`frobenius_inherited_pair_escape`) eliminates 2-cycles unconditionally on $p + q < E < 2pq$, NOT 3-cycles. |
| **`GB-GUARD-11`** | Assuming any unrestricted prime triple escapes `{p, q}` inherited strikes | Canonical CRT anchors $c_p, c_q$ produce all-3-arm failures when interval width exceeds $2\min(p, q)$ (e.g. $E = 1{,}018 = 167 + 23 \cdot 37$, triple `{167, 241, 443}`, [v21 REPORT](../research/5UP_Ternary_Inherited_Source_Escape_v21/REPORT.md) §2). | Apply `ternary_tight_interval_inherited_escape` (`G2.38b`) strictly inside width `< 2 min(p, q)`. |
| **`GB-GUARD-12`** | Running cell-wide 2nd-moment / cyclic phase-arc measurements on the starved `[z, 2z]` narrow bank | Dropping `~99.9%` of PA-PA donors onto `[z, 2z]` forces remaining-tail residuals to exceed **`8×`** the periodic main term (`68/75` records positive, `7/75` negative; [v19 REPORT](../research/5UP_Joint_Clearance_Pincer_v19/REPORT.md) §7) and squeezes $(\mu_R/\sigma_R)^2$. **Confirmed in Batches 6–7 T2 ([Batch 6](../research/Codex_GapPlacement_Batch6/REPORT_Codex_GapPlacement_Batch6.md), [Batch 7](../research/Codex_GapPlacement_Batch7/REPORT_Codex_GapPlacement_Batch7.md)):** widening to the full `A.7` donor bank cut prospective fixed-center $E_c/c^2$ in **`72/72`** historical matches (`0.0023`–`0.0066`, `150×–425×` contraction), resolved the published `13!` legacy center via exact weighted convolution (`2^{80}` + GMP) to **`|tail|/main = 0.02113210–0.02113211`** (**`258.28×`** smaller than narrow `5.458`, with strictly **negative** signed wide tail on both 13-point cells!), and passed ALL `210` stride-420 & `2,310` stride-4620 cells across `11!`–`14!`. | Run cell-wide reserve 2nd-moment (`A² > (J-1)B`), fixed-center energy (`E_c < c²`), Newton energy (`E_δ`), & cyclic phase-arc discrepancy on the **full `A.7` Repeating-Middle `R = 2` cubic carrier** (`W = |F| - U`) with phase-split stride-420 / stride-4620 cells (and `G2.39`/`G2.40`'s pure-`ℚ` CRT collision & `g_u = g - 2 r_u + i_u` identities)! |
| **`GB-GUARD-13`** | Single-lane fixed-width renewal (`Δ = 120` or `840` held fixed at `7!`) for unbounded extremis continuation | At `7!` (`W = 720, Δ = 120`), the strict physical clip `[120, 600)` hits `0` witnesses on **18** targets (e.g. `E = 4,949,968`, `E04`) and `Δ = 840` on `7!` shrinks the strict clip below `0` ([v25 REPORT](../research/5UP_Rail_Renewal_v25/REPORT.md) §§3–5). **Resolved in Batch 7 T2 ([REPORT](../research/Codex_GapPlacement_Batch7/REPORT_Codex_GapPlacement_Batch7.md)):** promoting to `8!` (`W = 5,040`, `60,000` consecutive evens below `(8!)²`) gave **`0/60,000` zeros** in BOTH `Δ = 120` (`min W = 21 / 7 / 7`) and `Δ = 840` (`min W = 11 / 3 / 3`, 1-step bisection `18 / 4 / 4`, `9!` promotion `201 / 89 / 89`), formally governed by `G2.40`'s `extremis_child_clip_mono` & `PrefixMinSummary`. | Never rely on a fixed-`N!` single-lane width `W_ext` to certify arbitrary `E → ∞`; couple `A.7` renewal strictly with growing factorial promotion `W_ext = (N-1)!` (`extremis_child_clip_mono`) and exact signed compilation `W = C_ρ - LF_ρ - LR + X`. |
| **`GB-GUARD-14`** | Worst-case single-target phase-histogram bound `V_hist = ∑ ((p-2)/n²) D_p` & distinct-phase `1/J` cell ceiling on `R = 2` cubic energy | On **all `42/42`** full-half targets `10^6`–`5×10^8`, `V_hist` crosses the failure threshold `g²/B` inside dyadic band `k = 2..3` (`5.38–11.68` vs. `0.9710`, [Batch 7 T1](../research/Codex_GapPlacement_Batch7/REPORT_Codex_GapPlacement_Batch7.md)), and even the exact `⌈J/p⌉/J` distinct-phase cell ceiling (`G2.40`) grows to `138.0–284.8` at `13!` stride-420 (`J = 12`) and `3,417.36` at stride-4620 (`J = 1, 2`), even though **actual** guarded `Ṽ_+ = 0.00290–0.00335` (`290×` below `0.9710`!) and actual fixed-bank cell energy stays `0.041–0.087`. | Never apply worst-case single-phase `((p-2)/n²) D_p` or independent-per-conductor `1/J` upper bounds as an all-scale `V_+` producer; exploit inter-conductor phase cancellation & `e = 1` vs. `e ≥ 2` structure (`Batch 8 T2`) or wide-bank signed CRT contraction (`G2.40`). |
| **`GB-GUARD-15`** | Assuming fixed-anchor factorial bridge margins grow monotonically across interior `3/2` rungs (`N! → (N+1)!`) | On **all `45`** distinct sampled checkpoints (`9,450` stride-420 cells across `10!–13!`, [Batch 9 T1](../research/Codex_GapPlacement_Batch9/REPORT_Codex_GapPlacement_Batch9.md)), margins stayed strictly positive (`min = 252` witnesses), **but decreased inside each fixed-anchor bridge** (e.g., `10!` `330 → 319 → 252`, `12!` `5,393 → 4,240`) and jumped strictly upward ONLY at factorial promotion seams (`10! → 11!`: `273 → 1,676`; `12! → 13!`: `4,240 → 32,931`). | For the **step-before-surplus-expires** rule, prove a positive floor specifically at the **first uncovered lag after each interior advance AND at the promotion seam**, never assuming monotone interior growth inside a fixed `A = N!` bridge. |
| **`GB-GUARD-16`** | Raising the anchored reciprocity cutoff from cubic `k = 3` to `k = 4` or `k = 5` on fixed-aperture factorial targets | While `k = 4` raised safety on `42/42` full halves, across `7,560` anchored factorial targets (`11!–13!`, [Batch 9 T1](../research/Codex_GapPlacement_Batch9/REPORT_Codex_GapPlacement_Batch9.md)), `k = 4` lowered safety on **`7,530 / 7,560`**, and `k = 5` lowered safety on **all `7,560 / 7,560`** with **`158` targets at `11!` and `714` at `12!` dropping to safety `≤ 1`**, whereas cubic `k = 3` certified `100%` (`7,560 / 7,560`, `min floor = 1,319 / 4,235 / 31,087`). | Keep cubic **`k = 3` (`R = 2`, exact zero overlap `W = |F| - U`)** as the primary anchored Goldbach cutoff; reserve `k = 4` strictly for wide full-half analyses and never push anchored carriers to `k ≥ 5`. |
| **`TP-GUARD-01`** | Uncredited bilateral `H1` (`m - T^- - T^+`) or whole-window Burau quadratic energy (`ℰ_R < D_S^2`) on Twin Prime windows; phase-blind survival assumptions | Across all `48` fine-grid Twin Prime windows (`10^7`–`10^{10}`, `α ∈ [0.60, 0.65]`, [Batch 10 T1](../research/Codex_GapPlacement_Batch10/REPORT_Codex_GapPlacement_Batch10.md)), bilateral `H1` alone is strictly nonpositive (`-31` to `-4,047`, `0/48`) and whole-window quadratic energy passes `0/48`, while adding `J_both` recovers the **exact** twin count on `48/48` (`min = 90`, `J_both / (T^- + T^+ - m) ≈ 2.60–4.82`) and physical max-gap passes `48/48` already at `α = 0.60`. Across `15/15` greedy phase controls, greedy shifting forces `100%` collapse (`0` twins), whereas `43/45` random phase controls retain MORE twins and `44/45` spend LESS index coalescence energy than the physical pinned origin. | Twin survival is NOT a generic clock-frequency property; keep `J_both` explicitly inside bilateral `H1` (`G2.41a`/`G2.43`) and bound the physical-phase coalescence spend `stagedCoalescenceSpend` (`G2.43`) rather than global quadratic energy. |
| **`LEG-GUARD-03`** | Assuming zero-support cofactor clipping removes the Legendre terminal dense concentration peak completely | Exact physical clipping (`G2.43` `exact_attained_cofactor_q_interval_iff`, `zero_support_trimming_moments_and_concentration_rescaling`, [Batch 10 T2](../research/Codex_GapPlacement_Batch10/REPORT_Codex_GapPlacement_Batch10.md)) cuts terminal dense `κ_comp` on shell `299,999,997` from **`57.6037 → 17.6358`** (`K_max = 11,589,145`) and lifts `128/128` variance-corrected `H1` floors (`min = 12,534,736` at `3×10^8`), **yet a genuine dense endpoint peak (`~17.64` at `3×10^8`, `26.71` at `10^4`) survives** (and whole-shell Burau quadratic energy passes `0/104` vs. `104/104` max-gap). | Uniform `O(1)` composite concentration across unbounded Legendre scales requires an explicit analytic bound on the surviving trimmed endpoint weights (not just zero-support clipping). |
| **`LEG-GUARD-04`** | Assuming empirical stratum weighting or top-`k` quantile peeling alone flattens Legendre terminal composite concentration below `2.5` | Even after 16-stratum weighting (`G2.45c`, `17.6358 → 17.2985`) and Batch 12 quantile peeling (`G2.46b`, `17.2985 → 17.26677`, lifting best-grid min `H1` floor at `S = 3×10^8` to `12,606,841`, [Batch 12 T2a](../research/Codex_GapPlacement_Batch12/REPORT_Codex_GapPlacement_Batch12.md)), tracked terminal concentration stays **`17.26677`** (`≫ 2.5`), while normalized concentration `κ̃_C ≥ 1` remains strictly bounded below by `1`. | Keep `H1` + quantile peeling + Burau block-occupancy/grouped per-kill caps (`104/104` shells, worst ratio `0.01436405 → 0.00007753`) cleanly decoupled from empirical `O(1)` flatness assumptions. |
| **`TP-GUARD-02`** | Assuming grouped twin per-kill caps shrink monotonically across every scale at a fixed power-law exponent | In Batch 12 `T1` ([Batch 12 T1](../research/Codex_GapPlacement_Batch12/REPORT_Codex_GapPlacement_Batch12.md)), constructive grouped per-kill caps stayed below collapse on `16/16` windows and grouped product-ray credit cleared `48/48` at `β = 0.41` (Fréchet fallback lifted binding `β = 0.40` from `-13` to `+9`), **but neither tested fixed exponent produced strictly decreasing caps across every scale**. | Pair constructive per-kill / block-occupancy survival receivers (`G2.46a`) with explicit Fréchet / grouped-ray slack rather than assuming monotone decay in a fixed power exponent. |
| **`GB-GUARD-17`** | Unsplit Mod-420 / wheel-level `B`-cutoff full-slide caps (`B ≤ 11, 13, 17`) on shifted-rough sets | Formalized unconditionally in `G2.46b` (`gb_guard17_unsplit_mod_min_zero_vs_nonresonant`) alongside Batch 12 `T4` ([Batch 12 T4](../research/Codex_GapPlacement_Batch12/REPORT_Codex_GapPlacement_Batch12.md)): because `E ≡ 0 (mod W)` yields `a[0] = 0`, any cross-residue unsplit cap zeroes out identically at `r = 0`, and full-slide safety bounds at `10!, 11!, 12!` stayed below `1` (`0.01526710`, `0.00386494`, `0.00128898`). | Always split the resonant `r = 0` slot (`a[0]`) from non-resonant residues `¬(W ∣ a)` (`G2.46b`), and pair with exact grouped subtraction (`B ≥ 13`) on reflected MUR sources. |

**Consolidated Active Surviving Lanes (Plus Quarantined `J-ESC`):**
1. **Lane S1 (`H6` Growing-$R$ Dense-Only `BS-3`, $R \in \{2, 3, 4\}$ & `G2.38a`–`G2.46` `R = 2` Cubic Square-Guarded / Ordered-Valuation `Φ(ℓ+s+e)` Energy, Coupled Per-Hit Variance, & Exact Semiprime-Band Zero-Slack Bridge):** Unconditional quadratic main term at $R = 2, 3$ + Batch 3 exact rough-cofactor sparse cutoff (`p_i p_j > u / p_* ⇒ C_{ij} = 0`), paired with `G2.39`'s unconditional `U_res ≤ 2` resonant cap, `G2.40`'s pure-`ℚ` square-guarded one-sided cubic energy (`42/42` wins, `290×` margin), `G2.41a`'s ordered `K`/`N` valuation-increment energy `Φ(ℓ+s+e)` + two-sided signed-tail coupled CRT energy witness floor, `G2.42`'s exact squarefree CRT expansion + 3-term signed Newton step allocation (`k = 3` anchored champion, `GB-GUARD-16`), `G2.44`'s exact `upper_semiprimes_disjoint_lpf_band_card` + `cubic_carrier_zero_slack_chen_vs_ambient_semiprime_bridge`, & `G2.45c`–`G2.46b`'s coupled per-hit monotonicity, greedy sorted capacity optimality, cross-lag conservation & `GB-GUARD-17` resonant/non-resonant `Mod 420` split.
2. **Lane S2 (Species-Split + Jesse Bijective 4-Line Anchor Ratchet + `H4b`/`G2.38a`–`G2.46` Strict Factorial Wide-Bank Signed Compilation, MUR `v5` Upper-Raster Promotion / Frame Transport, & Batch 11–12 Full-Wave / Shared-Radical CRT):** Bijective `0, +2, +4, -2, +4, +4, -2, ...` walk (`0%` external LPF persistence, `9,450/9,450` Batch 9 factorial-bridge stride-420 cells positive, plus Batch 10–12 T3/T4 `21,772,803` zero-reset frozen-upper even targets), backed in Lean (`G2.41b`–`G2.46`) by exact factorial wavelength promotion `lam' = lam / gcd(lam, N+1)`, native factorial shadow lock, zero-overlap `PA + K + N` Newtonian trichotomy, `FractionalCellV27` discharge, `Q1` zero-reset fractional slide, `v39` sibling single-hit + two-seam aperture, `G2.45a`/`G2.46b`'s CRT full-wave obstruction (`W(X)` grows with scale), growing-width transfer & shared-radical coprimality invariance (`6! = 720 ↔ 840`), and `G2.45b`'s pure-discrete MUR `v5` upper-raster promotion, last-source square-horizon capacity, credit-cap path balance & `ℝ`-decoupled retained donor transport.
3. **Lane S3 (`R025`/`R027` Universal Benchmark + `G2.40`–`G2.46` Legendre Stratified/Peeled Variance `H1` & Twin/Legendre Constructive `J_small`/Grouped Veto + Burau Block-Occupancy Per-Kill Cap):** Exact `S_z - U_z == PP - SS` converging to $1 - (\ln 2)^2 \approx 0.5195 > 0$, paired upfront on Legendre/Twin shells with `G2.40`–`G2.46`'s exact sparse+dense Regime-3 prime-cofactor equivalence, exact attained cofactor ceiling `K_max` + zero-support trimmed variance `H1` floor (`128/128` positive shells through `S = 3×10^8`), `G2.45c` + `G2.46b`'s 16-stratum weighted Cauchy–Schwarz + quantile top-`k` peeled hybrid `H1` floor (`legendre_peeled_plus_stratum_hybrid_floor`, lifting min certified floor to `12,606,841`), bilateral guarded `H1 + J_small` + disjoint-pair grouped-veto twin receiver (`disjoint_pair_partition_groupedVeto_and_twin_floor`, `48/48` positive at `β = 0.41`), and exact staged Burau block-occupancy / balanced first-kill coalescence survival receivers (`batch12_stagewise_block_survival_receivers`, `104/104` shells, worst ratio `0.00007753`).

# ExactFlickerTheorem — Verified Closure Scoreboard (`v3.59.0`)

**Updated:** `2026-12-15` · **Repository:** `https://github.com/JesseJShaffer/ExactFlickerTheorem` · **Lean Toolchain:** `leanprover/lean4:v4.36.0` *(cache built on `v4.36.0-rc1`)*  
**Compiled Kernel:** **`1,286` Lean files** (`172` canonical + `1,114` research [`971` zero-debt, `143` baselined]; `0` `sorry`/`axiom`/`omega`/`decide`/`native_decide`/`bv_decide`/`grind`/`lia`/overrides; `passed=True` under `--strict-mathlib --audit-research`)  
**Front Door:** [4_Burner_Stove_Tracker.md](4_Burner_Stove_Tracker.md) · [Master_Guardrail_Registry.md](Master_Guardrail_Registry.md) · [00_Tracking_Index.md](00_Tracking_Index.md)  
**Archived Detailed Stepping-Stone Changelogs:** [`v1.15 → v3.21`](Archive/Closures_Full_Changelog_v1.15_to_v3.21_2026-12-09.md) · [`v3.28 → v3.57`](Archive/Closures_SteppingStones_v3.28_to_v3.57_2026-12-14.md)

> **Honesty Rule:** This scoreboard lists ONLY (1) the honest status and exact compiled remaining obligation of each of the **4 open flagship conjectures**, (2) the **canonical `#001–#172` pipeline**, and (3) the **100 deduplicated verified Peg Board closures**, explicitly annotated as **Independent Lean 4 Formalizations** of previously unclaimed `FormalConjectures` `sorry` targets (known solved theorems / named solved variants — **not** claims of resolving open conjectures). None of the four global flagship conjectures is claimed closed.

---

## 1. Four Flagship Conjectures (All Four Remain OPEN Globally)

| Conjecture | Globally Closed? | Strongest Unconditional Lean Closure (`v3.59.0`) | Exact Remaining Compiled Lean Obligation |
|---|:---:|---|---|
| **Binary Goldbach** | **No** | • Verified contiguously through **`223,093,290`** (Ternary through **`319,093,301`**).<br>• Pure-`ℕ`/`ℤ`/`ℚ` OMC 6-cardinality conservation, disjoint LPF/GPF, chiral $\chi_4$, `J1` Ratchets, `#169` Weighted-Gram CS, `GoldbachCondX1RowSpaceAndBDHFano` (`signed_mass_cs`, BDH `Fano ≤ 3/4`, zero-sieve `O1`). | `∃ T, ∀ M, 223093290 < 2*M → ResidualMidpoint M → RemainingRoom T (2*M)` in `goldbach_zerosieve_o1_plus_condX1_rowspace_receiver`. |
| **Legendre** | **No** | • Verified contiguously through **`N ≤ 434`**; unconditional all-stage `scanFits n 2` (`∀ n ≥ 2`), zero-enumeration Stage-3/4/5 Tail 9.8 dispersion (`n ≥ 6`), pure-`ℚ` Row-Space Dual, Stage-3 `c = 11` exact equality.<br>• `Goldbach/Research/LegendreWaveSurvival/` (`10` pure-discrete modules, `850`L, `102` decls): unconditional all-stage `J_h(W) ≥ 4h + 1` & `J_h^□(W) ≥ 4h + 1` (`∀ n ≥ 3, h ≥ 1`), exact `W → qW` promotion drop, & cofactor rank/backfill locks.<br>• **NEW `v3.59.0` (`Goldbach/Research/LegendreReciprocalBands/`, `15` pure-discrete modules, `1,429`L, `94` decls — *discrete identities and reductions*):** exact mixed-strike & `#163` carry accounting (`reciprocal_band_exact`, `mixed_address_exact`, `crossed_wave_balance`, `sixth_wave_balance`), `#088`/`#171` full prime-power peel, exact $n$-th-root reciprocal hierarchy & two-window intersection (`order_window_common`, `composite_one_order`), short-pair credit (`short_credit_paid`), & Catalan exact cardinality bracket (`catalan_card_bracket`, `exterior_odd_once`). | • `#172` Handoff route: `∀ j, 1 ≤ j → j < q²W - 2q + 2 → ¬ waveIsDead A δ j`.<br>• Kurama route (`kurama_remaining_after_five`): `Tail99BlockPureFloor 3 ∧ StageFourFloor ∧ StageFiveFloor ∧ ∀ n ≥ 6, ASliceDispersionBudget n`.<br>• Reciprocal-bands research frontier (`research/LegendreAllNWaveExpirationAssault/ReciprocalBands/`, `85` held modules): uniform coordinated first-owner excess-loss bound (`AnalyticStrikeThreshold`) + finite prefix. |
| **Twin Primes** | **No** | • Pure-discrete `TwinPrimes/` + `63/63` zero-debt modules.<br>• Unconditional `growth` closure (`∀ p ≥ 5, l ≥ 0`), Zero-Tail 4-Channel Bypass eliminating `TailPayment` (`3 → 2` obligations), unconditional `Bulk + lag1 < 0`, & `15/15` post-17 continuous-tilt polynomial certs (`17→19..31→37` by `rfl`). | Prove the remaining **2** uniform all-stage physical obligations (`sink` + `no-tail contract` in `TwoObligationRows`) and instantiate `WakeEvolution`, `WindowReadout`, & `BasePass` in `twins_of_two_obligation_rows`. |
| **Direct RH & GRH / ERH** | **No** | • **Direct RH:** `#084+#159` unified ring, `#148` `m = 1..3` fiber peel, `w₅..w₁₃` `PoleSub` receiver (`disk_of_polesub_factored_budget_v357`), & unit-interval Euler–Maclaurin analytic continuation (`em_continuation`, `disk_of_checked`).<br>• **GRH/ERH:** No Siegel zero for `ζ` & `35+` discriminants; all-`d` `GRH19b` Jacobi/Stieltjes/cubic-Weyl (`n ≥ d³`) + `d = 5..10` zero-gap cover (`179` boxes); exact all-degree Laguerre fixed-point annihilation (`laguerre_annihilation`); `5·19#` `V_pole` Fejér `B₁` certs + `ζ` dipole negativity down to `β = 0.509`. | • **Direct RH:** Uniform packet room (`PoleSubFactoredBudget` / `FiniteEMCheck`) for all `1/2 < Re(s)`.<br>• **GRH/ERH:** Uniform Jacobi realization & Laguerre-defect envelopes for `d ≥ 11`, symbolic-`H` Weil positivity, & lone `D_exc`. |

---

## 2. Canonical ExactFlicker Pipeline (`#001–#172`)

`157` pure-discrete `ℕ`/`ℤ`/`ℤ[i]`/`ℚ` modules + `15` isolated `Compiled (ℝ/ℂ folder)` Stage-10 modules mapped to [`CurrentInstructions-FromJesse.txt`](../CurrentInstructions-FromJesse.txt):

1. **Topologies (`#001–#014`, `#129–#131`, `#135`, `#150`):** Coordinate Grid `(t_wave, r_slot, u_cof, rem)`, 14-Procession spatial registry, `!0` signed toroidal topology, & pure-integer `RationalPincer`.
2. **Prime Wave & Pulse Generators (`#015–#020`, `#039`, `#072`, `#171`):** Zero-`gcd`/zero-sieve integer-division pulse generator (`#016`), exact first-owner density telescope, 4-way locked `FTDMPrimeSourceGenerator`, pure-`ℕ` Bertrand, & unconditional Recursive Prime Wave Bank Promotion (`#171`).
3. **Exact Species & Dual LPF/GPF (`#021–#032`, `#043`, `#067–#070`, `#132–#133`, `#162`):** Reversible `PrimeEX`, 13 disjoint canonical species, Indexed RSC ($x = R S^2 C^3$), dual LPF/GPF square horizon, & `#024` `x²`-absorber.
4. **Bisected Prefix/Wave & Flicker Waveforms (`#033–#047`, `#151`, `#161`, `#163`, `#165`):** `Wave 0 = Prefix` causal cones, square-horizon `100%` `.P_A` purity, lifted quotient phase `(Q_{pd}, R_{pd})` (`#163`), & unconditional `ExactFlicker → ∞`.
5. **FTDM Timing Burau, Valuation Shells & Mirrored Gram (`#048–#064`, `#146`, `#166`, `#167`, `#170`):** Timing Burau braids (`#049`), zero-crosstalk LPF gap multiplexor (`#052`), Quarter-Turn `NativeOmegaV4`, disjoint P-ven valuation shells & Newton's Shadow Clock (`#166`), & Mirrored FAPA Gram (`#167`).
6. **Local Laws, MUR, OMC & Handoff (`#065–#114`, `#160`, `#164`, `#168`, `#169`, `#172`):** Lossless OMC 6-cardinality conservation (`#086`), MUR conservation, Overcoming Selberg Parity (`#097`), factorial-scaled Bonferroni (`#168`), & quadratic-strip wave handoff (`#172`).

---

## 3. Verified Peg Board Scoreboard — `100 / 100` Deduplicated Independent Lean 4 Formalizations

Every entry below is an **Independent Lean 4.36 Formalization** matching a previously unclaimed `FormalConjectures` `sorry` statement, passing `leanchecker` with zero forbidden tokens and axioms strictly `⊆ {propext, Classical.choice, Quot.sound}`. Three cross-sprint overlaps (`Erdos436.even_three` = `#20`, `Erdos150.seymour` = `#22`, `Erdos1084.easy_upper_d2` = `#33`) were audited and stripped prior to promotion so all `100` entries are strictly distinct. All `#12–#100` modules live cleanly in dedicated **`AdditionalProofs/`** folders (`33` pure-discrete in `Goldbach/Research/AdditionalProofs/` + `37` analytic/Euclidean in `RiemannHypothesis/Research/AdditionalProofs/`).

*Notation:* **`TL`** = Independent Lean 4 Formalization (Top-Level Solved) · **`VAR`** = Independent Lean 4 Formalization (Named Solved Variant) · `GB/AP` = `Goldbach/Research/AdditionalProofs/` · `RH/AP` = `RiemannHypothesis/Research/AdditionalProofs/`.

| Points | Upstream Target | Kind | Result Independently Formalized in Lean 4.36 | Module Location |
|---:|---|:---:|---|---|
| `#1` | Erdős `#1141` | `VAR` | Elementary zero-PNT Mertens' Third Theorem lower bound | `RH/PegBoard/Erdos1141MertensThird.lean` |
| `#2` | OEIS `A111291` | `VAR` | Asymptotic Colton's Conjecture via `#068` disjoint GPF cores | `RH/PegBoard/Oeis111291ColtonAsymptoticAndTail.lean` |
| `#3` | Erdős `#413` | `VAR` | Greatest `Ω`-barrier `< 10⁵` (`99,840`, pure `ℕ`) | `GB/PegBoard/Erdos413BigOmegaBarrier100k.lean` |
| `#4` | OEIS `A111291` | `TL` | **Colton's Conjecture `∀ n : ℕ`** (`0` PNT, Wheel-2310 + 3-channel GPF, `26` mods) | `RH/ColtonClosure/ColtonMonotonePrefixAndCapstone.lean` |
| `#5` | Erdős `#942` | `VAR` | Legendre-shell powerful-number `limsup = ⊤` (`0` PNT, `PARK-01`) | `RH/PegBoard/Erdos942LegendreShellLimsup.lean` |
| `#6–#9` | Erdős `#939` | `TL/VAR` | Infinite `r`-powerful families (`r ≥ 6, 7, 8`) & refutation of finiteness (`ℕ`) | `GB/PegBoard/Erdos939PowerfulSumsAllRGe6.lean` |
| `#10` | Erdős `#961` | `VAR` | Sylvester–Schur theorem (`∀ k > 0`, K-orial divisibility, `ℕ`) + Wheel-2310 bound | `GB/PegBoard/Erdos961SylvesterSchurKorial.lean` |
| `#11` | Erdős `#939` | `VAR` | Infinitely many cubic-powerful triples (`ℕ`) | `GB/PegBoard/Erdos939CubicPowerfulTriples.lean` |
| `#12` | Wikipedia · Mersenne | `VAR` | Rotkiewicz: infinitely many squarefree Mersenne `⇒` non-Wieferich primes (`ℕ`) | `GB/AP/PegBoard12_MersenneRotkiewicz.lean` |
| `#13` | Wikipedia · Agoh–Giuga | `VAR` | Every strong Giuga number has `≥ 9` distinct prime factors (`ℕ`) | `GB/AP/PegBoard13_AgohGiugaNinePrimes.lean` |
| `#14` | Wikipedia · Rowland | `TL` | Every Rowland step `a(n) - a(n-1)` is `1` or prime (`ℕ`) | `GB/AP/PegBoard14_RowlandPrimeDiff.lean` |
| `#15` | Wikipedia · Eswarathasan–Levine | `VAR` | `p ∣ num(H_{p-1}), num(H_{p²-p}), num(H_{p²-1})` via `#010` wave pairing (`ℕ`/`ℚ`) | `GB/AP/PegBoard15_EswarathasanLevineWavePairing.lean` |
| `#16–#18` | Erdős `#292` | `VAR` | Egyptian-fraction non-representables (`1, 12, 0` lower bounds, `ℕ`/`ℚ`) | `GB/AP/PegBoard16_17_18_Erdos292EgyptianFractions.lean` |
| `#19` | Erdős `#318` | `VAR` | Adding a single even integer to the odds breaks property `P₁` | `RH/AP/PegBoard19_Erdos318SingleEven.lean` |
| `#20` | Erdős `#436` | `VAR` | `Λ(k, 3) = ⊤` for every even `k ≥ 2` | `RH/AP/PegBoard20_Erdos436EvenThree.lean` |
| `#21` | Erdős `#1189` | `VAR` | Simpson covering-system lower bound (`ℕ`/`ℚ`) | `GB/AP/PegBoard21_Erdos1189SimpsonCovering.lean` |
| `#22` | Erdős `#150` | `VAR` | Seymour minimal-cut lower bound `3^m ≤ maxMinimalCuts(3m+2)` (`ℕ`) | `GB/AP/PegBoard22_Erdos150SeymourCuts.lean` |
| `#23` | Erdős `#554` | `VAR` | Bondy–Erdős multicolor odd-cycle Ramsey lower bound (`ℕ`) | `GB/AP/PegBoard23_Erdos554OddCycleRamsey.lean` |
| `#24` | Erdős `#602` | `VAR` | Bernstein lemma: countable infinite families admit Property B (`ℕ`) | `GB/AP/PegBoard24_Erdos602CountablePropertyB.lean` |
| `#25–#26` | Erdős `#151` | `VAR` | Clique-transversal bounds for triangle-free & general graphs (`ℕ`) | `GB/AP/PegBoard25_Erdos151CliqueTransversal.lean` |
| `#27` | Erdős `#669` | `VAR` | Orchard problem `k = 2` parabola `(i, i²)` lower bound (`ℝ`) | `RH/AP/PegBoard26_Erdos669OrchardKTwo.lean` |
| `#28` | Erdős `#291` | `VAR` | Infinitely many `n` with `gcd(a_n, b_n) > 1` for harmonic `H_n = a_n/b_n` (`ℕ`) | `GB/AP/PegBoard28_Erdos291HarmonicGcd.lean` |
| `#29` | Erdős `#1048` | `TL` | Lemniscate `{z : |zⁿ - rⁿ| < 1}` diameter bound `2` is sharp (`ℂ`) | `RH/AP/PegBoard29_Erdos1048LemniscateDiam.lean` |
| `#30–#31` | Erdős `#1182` | `VAR` | Chvátal tree-clique Ramsey `R(T_n, K_m) = (n-1)(m-1) + 1` (`ℕ`) | `GB/AP/PegBoard30_31_Erdos1182ChvatalRamsey.lean` |
| `#32` | Erdős `#23` | `VAR` | Balanced `C₅` blow-up on `5n` vertices needs `≥ n²` deletions (`ℕ`) | `GB/AP/PegBoard32_Erdos23BlowupTight.lean` |
| `#33` | Erdős `#1084` | `VAR` | 6-sector kissing upper bound `f_2(n) < 3n` for planar unit-distance graphs (`ℝ`) | `RH/AP/PegBoard33_Erdos1084UnitDistUpper.lean` |
| `#34` | Erdős `#1008` | `VAR` | Folkman `K_{n,n²}` construction & `C₄` cherry double-counting (`ℕ`) | `GB/AP/PegBoard34_Erdos1008Folkman.lean` |
| `#35, #37` | Erdős `#629` | `VAR` | ERT80 bridge `m(k) ≤ n(k) ≤ 2m(k)` & exact threshold `n(2) = 6` (`ℕ`) | `GB/AP/PegBoard35_37_Erdos629PropertyBAndNTwo.lean` |
| `#36` | Erdős `#629` | `VAR` | ERT80 `2^{k-1} < n(k) < k² 2^{k+2}` in `100%` pure `ℕ` (zero logs) | `GB/AP/PegBoard36_Erdos629ERTBounds.lean` |
| `#38` | Erdős `#318` | `VAR` | Positive-density set `{Odd} ∪ {2}` (`δ = 1/2`) fails property `P₁` (`ℝ`) | `RH/AP/PegBoard38_Erdos318PartOne.lean` |
| `#39` | Erdős `#1022` | `VAR` | 3-layer 2-degenerate `t`-uniform hypergraph proves `c_t < 2` (`ℝ`) | `RH/AP/PegBoard39_Erdos1022SparsePropertyB.lean` |
| `#40–#41` | OEIS `A228304` | `VAR` | Lucas anti-triangular Hankel determinants `det A(p), det C(p) mod p` (`ℕ`/`ℤ`) | `GB/AP/PegBoard40_41_OeisA228304HankelDet.lean` |
| `#42` | OEIS `A226163` | `TL` | Zhi-Wei Sun factorial-shift Legendre `det(M) = 0 ↔ p_n ≡ 3 (mod 4)` (`ℤ[X]`) | `RH/AP/PegBoard42_OeisA226163LegendreDet.lean` |
| `#43–#44` | OEIS `A206911` | `VAR` | Harmonic/log joint ranking steps `∈ {2, 3}` & ratio `∈ (3.5, 3.6)` (`ℝ`) | `RH/AP/PegBoard43_44_OeisA206911HarmonicRanking.lean` |
| `#45` | Erdős `#138` | `VAR` | **Van der Waerden's Theorem** (`∀ r k : ℕ`, `100%` pure `ℕ`) | `GB/AP/PegBoard45_Erdos138VanDerWaerden.lean` |
| `#46–#47` | Ramsey Numbers | `TL` | Exact classical Ramsey numbers `R(3,3) = 6` and `R(3,4) = 9` (`ℕ`) | `GB/AP/PegBoard46_47_RamseyR33R34.lean` |
| `#48–#49` | Ramsey Numbers | `TL` | Exact classical Ramsey numbers `R(3,5) = 14` & `R(4,4) = 18` via Paley `QR(17)` (`ℕ`) | `GB/AP/PegBoard48_49_RamseyR35R44.lean` |
| `#50` | Sumner Conjecture | `VAR` | Sharpness: regular tournament on `2n-3` vertices misses the `n`-star (`ℕ`) | `GB/AP/PegBoard50_SumnerSharp.lean` |
| `#51` | Seymour Conjecture | `VAR` | Fisher–Havet–Thomasse: every finite tournament has a Seymour vertex (`ℕ`) | `GB/AP/PegBoard51_SeymourTournament.lean` |
| `#52` | OEIS `A100478` | `TL` | Pentanacci Pisano-period congruence `a(n) ≡ 0 (mod 5)` classification (`ℕ`) | `GB/AP/PegBoard52_OeisA100478PentanacciPi.lean` |
| `#53–#55` | Erdős `#367` | `VAR/TL` | Powerful-part products: `k ≤ 2`, `k ≥ 3` lower bound, & Part II disproof (`ℝ`) | `RH/AP/PegBoard53_55_Erdos367PowerfulPart.lean` |
| `#56` | Erdős `#133` | `VAR` | Moore diameter-2 lower bound `f(n) ≥ √(n-1)` (`ℝ`) | `RH/AP/PegBoard56_Erdos133MooreLower.lean` |
| `#57–#58` | Erdős `#652` | `VAR` | Planar distinct-distance `k = 1` & product lower bounds (`ℝ`) | `RH/AP/PegBoard57_58_Erdos652DistinctDistances.lean` |
| `#59` | Erdős `#481` | `TL` | Klarner–Rado affine-semigroup repetition theorem (`a_1 x + b_1, ...`) | `RH/AP/PegBoard59_Erdos481AffineSemigroup.lean` |
| `#60` | Erdős `#833` | `TL` | Monochromatic hypergraph edge bound via finite-counting Lovász Local Lemma | `RH/AP/PegBoard60_Erdos833LovaszLocalLemma.lean` |
| `#61` | Erdős `#818` | `VAR` | Solymosi sum-product energy bound (`ℝ`) | `RH/AP/PegBoard61_Erdos818Solymosi.lean` |
| `#62` | Ben Green `#44` | `VAR` | Gallagher Sobolev Large Sieve `less_than_sqrt` additive-energy bound (`ℝ`) | `RH/AP/PegBoard62_Green44LargeSieve.lean` |
| `#63` | Erdős `#1201` | `VAR` | Greatest prime factor distribution (`ε = 1/2`) via Turán–Kubilius (`ℝ`) | `RH/AP/PegBoard63_Erdos1201GreatestPrimeFactor.lean` |
| `#64–#66` | Erdős `#1136` | `VAR` | Powers-of-two sum-free sets: multiples-of-3, Müller, & upper density (`ℝ`) | `RH/AP/PegBoard64_66_Erdos1136PowersOfTwo.lean` |
| `#67–#68` | Erdős `#712` | `VAR` | Mantel–Turán graph density cases (`graph_case_div_sq`, `graph_case`, `ℝ`) | `RH/AP/PegBoard67_68_Erdos712TuranGraph.lean` |
| `#69` | Erdős `#156` | `VAR` | Greedy maximal Sidon set `N^{1/3}` lower bound (`ℝ`) | `RH/AP/PegBoard69_Erdos156GreedySidon.lean` |
| `#70` | Erdős `#499` | `VAR` | Marcus–Ree `≥ 1` diagonal sum via Hall + Birkhoff–von Neumann (`ℝ`) | `RH/AP/PegBoard70_Erdos499MarcusRee.lean` |
| `#71` | Erdős `#723` | `VAR` | Desarguesian projective planes `PG(2, F_q)` for every prime power (`ℕ`) | `GB/AP/PegBoard71_Erdos723ProjPlanePrimePower.lean` |
| `#72` | Erdős `#436` | `VAR` | Lehmer–Lehmer exact quadratic power-residue threshold `Λ(2, 2) = 9` | `RH/AP/PegBoard72_Erdos436PowerResidues.lean` |
| `#73–#74` | Erdős `#787` | `VAR` | Sum-free subsets of integers & Klarner `c √n` lower bound (`ℝ`) | `RH/AP/PegBoard73_74_Erdos787SumFree.lean` |
| `#75–#76` | Erdős `#934` | `VAR` | Maximum edges with distance `> h` (`h = 1` & `h = 2` exact formulas, `ℕ`) | `GB/AP/PegBoard75_76_Erdos934FarEdges.lean` |
| `#77` | Rota Basis Conjecture | `VAR` | Chan (1995) complete proof of Rota's Basis Conjecture for rank `≤ 3` (`ℕ`) | `GB/AP/PegBoard77_RotaBasisRank3.lean` |
| `#78` | Erdős `#1084` | `VAR` | Sharpened planar unit-distance bound `f_2(n) < 3n - c √n` (`ℝ`) | `RH/AP/PegBoard78_Erdos1084UnitDist2D.lean` |
| `#79` | Erdős `#802` | `VAR` | Ajtai–Komlós–Szemerédi / Shearer triangle-free `α(G) ≥ c n log d / d` (`ℝ`) | `RH/AP/PegBoard79_Erdos802ShearerAKS.lean` |
| `#80` | Erdős `#778` | `VAR` | Maker–Breaker clique-building step `clique_succ` (`ℕ`) | `GB/AP/PegBoard80_Erdos778CliqueGame.lean` |
| `#81` | Erdős `#1198` | `VAR` | **Hindman's Finite Sums Theorem (1974)** via Galvin–Glazer ultrafilters (`ℕ`) | `GB/AP/PegBoard81_Erdos1198Hindman.lean` |
| `#82` | Erdős `#1111` | `VAR` | El-Zahar–Erdős `(3, 3)` high-chromatic bipartite partition (`ℕ`) | `GB/AP/PegBoard82_Erdos1111ElZaharErdos33.lean` |
| `#83` | Ben Green `#85` | `VAR` | Disjoint-rectangle planar area bound `green_85_loose` (`ℝ`) | `RH/AP/PegBoard83_Green85RectangleArea.lean` |
| `#84` | Erdős `#743` | `VAR` | Gyárfás–Lehel tree-packing: arbitrary stars or paths into `K_n` (`ℕ`) | `GB/AP/PegBoard84_Erdos743StarsOrPaths.lean` |
| `#85` | Erdős `#1148` | `VAR` | Weaker representation bound `n = x² + y² - z²` (`ℝ`) | `RH/AP/PegBoard85_Erdos1148WeakerBound.lean` |
| `#86` | Erdős `#1184` | `VAR` | Upper bound on greatest prime factor sum (`ℝ`) | `RH/AP/PegBoard86_Erdos1184MaxPrimeFac.lean` |
| `#87–#88` | Erdős `#1191` & `#1194` | `VAR` | Infinite Sidon `liminf ≤ 0` (Erdős 1941) & perfect-difference `limsup = ⊤` (1980) | `RH/AP/PegBoard87_88_Erdos1191SidonAnd1194PerfectDiff.lean` |
| `#89` | Cramér Conjecture | `VAR` | **Westzynthius (1931)** `limsup g_n / log p_n = ⊤` (Rankin + CRT, `0` PNT) | `RH/AP/PegBoard89_CramerWestzynthiusPrimeGaps.lean` |
| `#90` | WOWII Conj. `422c` | `TL` | Zixuan He (2026) symbolic 162-vertex `H ∨ H` refutation (constructive `ℕ`) | `GB/AP/PegBoard90_WOWIIConjecture422cCounterexample.lean` |
| `#91` | Ben Green `#22` | `VAR` | Sum-product small-set lower bound `lower_nine` (`ℕ`) | `GB/AP/PegBoard91_Green22SumProductLowerNine.lean` |
| `#92` | Erdős `#41` | `VAR` | Infinite `B_2` Sidon pairwise-sum `liminf = 0` (`ℝ`) | `RH/AP/PegBoard92_Erdos41InfiniteSidon.lean` |
| `#93` | Erdős `#150` | `VAR` | Erdős–Nešetřil strong edge-coloring bound via `C_5` blowup (`ℕ`) | `GB/AP/PegBoard93_Erdos150ErdosNesetril.lean` |
| `#94` | Erdős `#168` | `VAR` | `{2, 3}`-smooth coset asymptotic density `limit_exists` (`ℝ`) | `RH/AP/PegBoard94_Erdos168NonTernaryLimit.lean` |
| `#95` | Erdős `#173` | `VAR` | Equilateral triangle 2-coloring strip exception (`ℝ²`) | `RH/AP/PegBoard95_Erdos173EquilateralStrip.lean` |
| `#96` | Erdős `#174` | `VAR` | **EGMRSS (1973)** Euclidean-Ramsey sets must be spherical (`ℝ^d`) | `RH/AP/PegBoard96_Erdos174RamseySpherical.lean` |
| `#97` | Erdős `#232` | `VAR` | Hexagonal Moser packing lower bound `π/(8√3)` for unit-distance-free sets (`ℝ²`) | `RH/AP/PegBoard97_Erdos232HexagonalDensity.lean` |
| `#98–#99` | arXiv `1609.08688` | `VAR` | Gowers–Long (2021) polynomial-exponent tuple bounds (`pow` & `eventually`) | `RH/AP/PegBoard98_99_GowersLongTuples.lean` |
| `#100` | Erdős `#503` | `VAR` | Alweiss simplex-midpoint `binom(d+1, 2)` isosceles-set lower bound (`ℝ^d`) | `RH/AP/PegBoard100_Erdos503IsoscelesLower.lean` |

*Unscored partial kept in `research/` (NOT promoted to `AdditionalProofs/`):* Erdős `#405` (`(p-1)! + a^{p-1} = p^k`, conditional on Baker/Yu 2-adic bound).

---

## 4. Maintenance Rule (`v3.58+`)

Keep this scoreboard clean and honest (zero raw session logs). Archive detailed per-release build logs and stepping stones under `Tracking/Archive/`.

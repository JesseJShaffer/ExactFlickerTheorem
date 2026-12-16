# ExactFlickerTheorem — Verified Closure Scoreboard (`v3.61.0`)

**Updated:** `2026-12-15` · **Repository:** `https://github.com/JesseJShaffer/ExactFlickerTheorem` · **Lean Toolchain:** `leanprover/lean4:v4.36.0` *(cache built on `v4.36.0-rc1`)*  
**Compiled Kernel:** **`1,429` Lean files** (`172` canonical + `1,257` research [`1,114` zero-debt, `143` baselined]; `0` `sorry`/`axiom`/`omega`/`decide`/`native_decide`/`bv_decide`/`grind`/`lia`/overrides; `passed=True` under `--strict-mathlib --audit-research`)  
**Front Door:** [4_Burner_Stove_Tracker.md](4_Burner_Stove_Tracker.md) · [Master_Guardrail_Registry.md](Master_Guardrail_Registry.md) · [00_Tracking_Index.md](00_Tracking_Index.md)  
**Archived Detailed Stepping-Stone Changelogs:** [`v1.15 → v3.21`](Archive/Closures_Full_Changelog_v1.15_to_v3.21_2026-12-09.md) · [`v3.28 → v3.57`](Archive/Closures_SteppingStones_v3.28_to_v3.57_2026-12-14.md)

> **Honesty Rule:** This scoreboard lists ONLY (1) the honest status and exact compiled remaining obligation of each of the **4 open flagship conjectures**, (2) the **canonical `#001–#172` pipeline**, and (3) the **148 deduplicated verified Peg Board modules** (`120` Independent Lean 4 Formalizations of previously unclaimed solved `FormalConjectures` `sorry` targets + `28` explicitly separated structural-foundation modules `#101–#128` on genuinely OPEN conjectures, none claiming global resolution). None of the four global flagship conjectures is claimed closed.

---

## 1. Four Flagship Conjectures (All Four Remain OPEN Globally)

| Conjecture | Globally Closed? | Strongest Unconditional Lean Closure (`v3.61.0`) | Exact Remaining Compiled Lean Obligation |
|---|:---:|---|---|
| **Binary Goldbach** | **No** | • Verified contiguously through **`223,093,290`** (Ternary through **`319,093,301`**).<br>• Pure-`ℕ`/`ℤ`/`ℚ` OMC 6-cardinality conservation, disjoint LPF/GPF, chiral $\chi_4$, `J1` Ratchets, `#169` Weighted-Gram CS, `GoldbachCondX1RowSpaceAndBDHFano` (`signed_mass_cs`, BDH `Fano ≤ 3/4`, zero-sieve `O1`). | `∃ T, ∀ M, 223093290 < 2*M → ResidualMidpoint M → RemainingRoom T (2*M)` in `goldbach_zerosieve_o1_plus_condX1_rowspace_receiver`. |
| **Legendre** | **No** | • Verified contiguously through **`N ≤ 434`**; unconditional all-stage `scanFits n 2` (`∀ n ≥ 2`), zero-enumeration Stage-3/4/5 Tail 9.8 dispersion (`n ≥ 6`), pure-`ℚ` Row-Space Dual, Stage-3 `c = 11` exact equality.<br>• `v3.58–v3.60` (`54` mods, `4,827`L, `379` decls): `LegendreWaveSurvival/` (`4h + 1` all-stage survival), `LegendreReciprocalBands/` ($n$-th-root overlap & Catalan bracket), `LegendreReciprocalTurnover/` (`compensation_step`, `opposite_clocks`), & `LegendreBilateralRead/` (`terminal_grid`: `|A_z| = G_z(N) + P`).<br>• **NEW `v3.61.0` (`ABCLRME` Option B — `66` pure-discrete modules, `5,206`L, `256` thms, `345` decls, `403/403` used direct imports, `0` `ℝ`/`ℂ`, **`120` promoted pure-discrete Legendre modules total** [`10,033`L, `724` decls]):** `LegendreShortGrid/` (`14` mods: exact first-owner elimination & `remaining_grid_terminal`), `LegendreCubicShear/` (`10` mods: `cube_column_compensation`, `cube_owner_partition`, `entry_at_cube_head` ↔ `TwinAt N`), `LegendreKorialShear/` (`14` mods: `korial_inventory`, `short_signed_exact`, `strip_refund_tensor`), `LegendreDivisorLedger/` (`4` mods: `rectangle_clip_floor`), `LegendreWavePayment/` (`4` mods: `generated_wave_payment`, `wave_unread_zero`), `LegendreShearMates/` (`5` mods: `quotient_return_full`, `mate_encounter_iff`, `mate_negative_count`), & standalone `LegendreContactSweep/` (`15` mods, kept independently importable from `ShortGridLadder`: `axis_uniform`, `anchor_reserve` $K\tau(W)\le R$, `AxisCells`). | • `ShortGridLadder` frontier (`Goldbach/Research/LegendreShortGrid/ShortGridLadder.lean`, `grid_ladder_reduction`): `∀ N ≥ 30, remainingGrid N (icbrtNat N) < (headRows N (gridRoot N)).card` (passed `19,971/19,971` finite shells `30..20,000`, `0` zero-prime controls; uniform proof remains **OPEN**).<br>• Bilateral signed-loss frontier (`missed_grid_turns`, `N ≥ 1`): prove `10 * gridFalls N ≤ 7 * N * Λ_z` uniformly.<br>• `ReciprocalContactSweep` frontier (`research/`): `∀ t ∈ freshGaps n 2, dualTrough n t → ∃ c ∈ Icc 1 (scanY n 2), priceStrands n t c < strandRoom n t c` (large-stage obstruction `0.171 Q₀ + X + rebate ≤ Z + E`).<br>• `#172` Handoff route: `∀ j, 1 ≤ j → j < q²W - 2q + 2 → ¬ waveIsDead A δ j`. |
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

## 3. Verified Peg Board Scoreboard — `120 / 120` Deduplicated Independent Lean 4 Formalizations (`#1–#100`, `#129–#148`)

Every entry below is an **Independent Lean 4.36 Formalization** matching a previously unclaimed `FormalConjectures` `sorry` statement, passing `leanchecker` with zero forbidden tokens and axioms strictly `⊆ {propext, Classical.choice, Quot.sound}`. Three cross-sprint overlaps (`Erdos436.even_three` = `#20`, `Erdos150.seymour` = `#22`, `Erdos1084.easy_upper_d2` = `#33`) were audited and stripped prior to promotion so all `120` solved entries are strictly distinct. All `#12–#148` modules live cleanly in dedicated **`AdditionalProofs/`** folders (`81` pure-discrete in `Goldbach/Research/AdditionalProofs/` [`53` solved + `28` open-conjecture foundations] + `37` analytic/Euclidean in `RiemannHypothesis/Research/AdditionalProofs/`).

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
| `#129` | Claude's Cycles | `VAR` | Knuth directed 3-torus `m = 2` impossibility via parity-bump invariance (`ℕ`) | `GB/AP/PegBoard129_ClaudesCyclesM2Impossibility.lean` |
| `#130` | Congruent Numbers | `VAR` | Fermat infinite descent (`1, 2, k², 2k²` non-congruent) + `5, 6, 7` & Zagier's `157` (`ℕ`/`ℚ`) | `GB/AP/PegBoard130_CongruentNumberOneFermatDescent.lean` |
| `#131` | Total Coloring Conj. | `VAR` | Exact total chromatic number `χ''(K_n) = n` (odd) and `n + 1` (even) (`∀ n`, `ℕ`) | `GB/AP/PegBoard131_TotalColoringCompleteGraphs.lean` |
| `#132` | Erdős `#273` | `VAR` | Explicit 12-prime covering system of `ℤ` with moduli `p - 1 ∣ 360` (`ℕ`/`ℤ`) | `GB/AP/PegBoard132_Erdos273PrimeMinusOneCovering.lean` |
| `#133` | Leinster Groups | `VAR` | Complete Abelian (cyclic of perfect order) & Dihedral classifications + order-30 witness | `GB/AP/PegBoard133_LeinsterGroupsClassification.lean` |
| `#134` | Vizing Conjecture | `VAR` | Clark–Suen (2000) factor-2 domination bound + exact `γ = 1` closure (`ℕ`) | `GB/AP/PegBoard134_VizingClarkSuenDomination.lean` |
| `#135` | Erdős `#151` | `VAR` | Clique-transversal triangle-free & universal `√n ≤ H(n)` bounds (`ℕ`) | `GB/AP/PegBoard135_Erdos151CliqueTransversalBounds.lean` |
| `#136` | Erdős `#23` | `VAR` | Balanced `C_5` blow-up tightness & full `n = 1` closure (`ℕ`) | `GB/AP/PegBoard136_Erdos23BlowupC5AndN1Tight.lean` |
| `#137` | Alon–Saks–Seymour | `VAR` | **Graham–Pollak (1971)** `K_n` biclique partition `≥ n - 1` in pure `ℚ` (`0` `ℝ`/`ℂ`) | `GB/AP/PegBoard137_GrahamPollakBicliquePartition.lean` |
| `#138` | Hajós Conjecture | `TL` | **Catlin (1979) disproof** for all `k ≥ 7` via 13-vertex `C_5` blow-up & apex lift (`ℕ`) | `GB/AP/PegBoard138_HajosConjectureCatlinDisproof.lean` |
| `#139` | Gyárfás–Sumner | `VAR` | Full `χ`-boundedness `(k-1)^(ω-1)` for all path graphs `P_k` (`ℕ`) | `GB/AP/PegBoard139_GyarfasSumnerPathsChiBounded.lean` |
| `#140` | Ohba Conjecture | `VAR` | **Erdős–Rubin–Taylor** choosability `ch(K_{2,...,2}) = χ` via Hall's Marriage Theorem (`ℕ`) | `GB/AP/PegBoard140_OhbaErdosRubinTaylorChoosability.lean` |
| `#141` | Edge Reconstruction | `VAR` | **Lovász (1972) & Müller (1977)** bounds in unified inclusion–exclusion framework (`ℕ`) | `GB/AP/PegBoard141_EdgeReconstructionLovaszMueller.lean` |
| `#142` | Petersen Coloring | `VAR` | **Jaeger (1988)** normal 5-edge-coloring equivalence + Petersen witness (`ℕ`) | `GB/AP/PegBoard142_JaegerPetersenNormal5EdgeColoring.lean` |
| `#143` | Erdős `#345` | `VAR` | **Sprague / Birch / Kim** additive completeness of `k`-th powers via `Δ^k` (`ℕ`) | `GB/AP/PegBoard143_Erdos345KthPowersComplete.lean` |
| `#144` | Erdős `#195` | `VAR` | **Adenwalla (2022) & Geneson (2019)** avoiding monotone 5-APs in permutations of `ℤ` (`ℕ`/`ℤ`) | `GB/AP/PegBoard144_Erdos195AvoidMonotone5AP.lean` |
| `#145` | Dedekind Numbers | `TL` | **Kisielewicz (1988)** exact Dedekind formula `M n = kisielewiczFormula n` + Sperner bijection (`ℕ`) | `GB/AP/PegBoard145_DedekindKisielewiczFormula.lean` |
| `#146` | Erdős `#835` | `VAR` | Johnson bound, **Ma–Tang (2025)** composite/odd theorems & 10-coloring of `J(18, 9)` (`ℕ`) | `GB/AP/PegBoard146_Erdos835JohnsonChromatic.lean` |
| `#147` | Erdős `#939` | `TL/VAR` | **Nitaj–Cohn** triples + all 5 solved targets (`triples`, `r ≥ 6`, `finite`, `seven`, `eight`, `ℕ`) | `GB/AP/PegBoard147_Erdos939PowerfulSums.lean` |
| `#148` | OEIS `A053175` | `TL` | **Zhu–Sun (2018)** Catalan–Larcombe–French Hankel `det H_n = 2^{n(n+3)}·odd > 0` (pure `ℚ`) | `GB/AP/PegBoard148_OeisA053175CatalanLarcombeFrench.lean` |

### 3B. Open-Conjecture Structural Foundations (`#101–#128`, Promoted `v3.60–v3.61` — All 28 Global Conjectures Remain OPEN)

Twenty-eight pure-discrete (`0` `ℝ`/`ℂ`) modules (`18,107` lines, `477` public theorems, `28/28` `leanchecker`, axioms strictly `⊆ {propext, Classical.choice, Quot.sound}`) housed in `Goldbach/Research/AdditionalProofs/` (`81` total there + `37` in `RiemannHypothesis/Research/AdditionalProofs/`). **Honest Scope:** All 28 global conjectures remain **OPEN**; `#110` and `#112` additionally close previously unclaimed solved upstream sub-theorems (`BurningNumber.variants.path` and the Sauer–Spencer Theorem 1978).

| Points | Upstream Target (Global Status: **OPEN**) | Kind | Unconditionally Proved Structural Foundations & Classical Reductions | Module Location |
|---:|---|:---:|---|---|
| `#101` | arXiv `1601.03081` · Unique Crystals | `OPEN-FND` | Resolves `TODO(firsching)`: `k ≥ 3`, `n = 35` uniqueness, Vieta-jumping classification (`k ≥ 4`) | `GB/AP/PegBoard101_UniqueCrystalVietaClassification.lean` |
| `#102` | OEIS `A109671` · Angelini | `OPEN-FND` | Exact mod-3 parity `Even (a n) ↔ 3 ∣ n`, dyadic tripling propagation, Mersenne forms | `GB/AP/PegBoard102_OeisA109671DyadicTripling.lean` |
| `#103` | TxGraffiti Conjecture `3` | `OPEN-FND` | Universal `r`-regular saturation floor + full closure for all `1`- & `2`-regular graphs | `GB/AP/PegBoard103_TxGraffiti3SmallDegreesAndMatchingFloor.lean` |
| `#104` | WOWII Conjecture `#40` | `OPEN-FND` | Bipartite forest floor `b + 2 ≤ 2f`, traceable/trees closure + `K_{a,a}` exact sharpness | `GB/AP/PegBoard104_WOWII40TraceableAndBipartiteLower.lean` |
| `#105` | Balister–Győri–Schelp (`2607.08630`) | `OPEN-FND` | Zero-sum necessity in `𝔽₂^s`, `s = 2, 3` & 2-value closures + hyperplane dimension lift | `GB/AP/PegBoard105_BalisterGyoriSchelpFoundations.lean` |
| `#106` | Fonollosa MinModulus (`2607.08366`) | `OPEN-FND` | Binomial lower bound `C(|A|, k) ≤ N`, 3-AP-free obstruction, exact `n = 2, 3` closures | `GB/AP/PegBoard106_MinModulusFonollosaBounds.lean` |
| `#107` | Alon–Tarsi `7/5` Short Cycle Cover | `OPEN-FND` | **Veblen's Theorem (1912)** (all Eulerian / `2k`-regular graphs, ratio `1 ≤ 7/5`) + cubic `K_4` | `GB/AP/PegBoard107_AlonTarsiShortCycleCoverClasses.lean` |
| `#108` | WOWII Conjecture `#189` | `OPEN-FND` | **Ore's Hamiltonian Path Theorem (1960)** + all diam `≤ 2` & unbalanced bipartite closures | `GB/AP/PegBoard108_WOWII189OreAndDiamTwoClosure.lean` |
| `#109` | Barker Sequences (`2104.00502`) | `OPEN-FND` | Even `n = 4m²` theorem, **Turyn–Storer Symmetry (1961)**, exclusions & all `8` known witnesses | `GB/AP/PegBoard109_BarkerSequenceStructure.lean` |
| `#110` | Burning Number Conjecture | `VAR+FND` | Closes unclaimed **`variants.path`** (`b(P_n) = ⌈√n⌉`), `b(C_n) = ⌈√n⌉`, all traceable & diam `≤ 2` | `GB/AP/PegBoard110_BurningNumberPathsAndTraceable.lean` |
| `#111` | Černý Conjecture (1964) | `OPEN-FND` | Constructive cubic bound, all `n ≤ 3` & monotone DFAs, infinite sharpness family `C_n` (`(n-1)²`) | `GB/AP/PegBoard111_CernyAutomataAndMonotoneClosure.lean` |
| `#112` | Bollobás–Eldridge–Catlin (1978) | `VAR+FND` | Closes unclaimed **Sauer–Spencer Theorem (1978)**, `Δ ≤ 1`, cliques/stars + infinite sharpness | `GB/AP/PegBoard112_BollobasEldridgeCatlinSauerSpencer.lean` |
| `#113` | Carmichael's Totient Conjecture | `OPEN-FND` | **Carmichael 1922 Cascade** `3,261,636 ∣ n`, zero-search `n < 3,261,636`, squarefree & `p^k` | `GB/AP/PegBoard113_CarmichaelTotientCascade.lean` |
| `#114` | Kotzig & Ringel Tree Conjectures | `OPEN-FND` | **Rosa's Theorem (1967)** (`kotzig_of_graceful`, `ringel_of_graceful`): all stars, paths & `S(a,b)` | `GB/AP/PegBoard114_KotzigRingelGracefulTrees.lean` |
| `#115` | Almost Perfect Numbers | `OPEN-FND` | `∀ k, AlmostPerfect (2^k)`, `n = 2^a m²`, no `2^a p^e`, squarefree excl. & `p²q² ∣ n` (`≥ 225`) | `GB/AP/PegBoard115_AlmostPerfectNumbersStructure.lean` |
| `#116` | Conway Subprime Fibonacci (`1207.5099`) | `OPEN-FND` | Fixed pts, zero `2`- & `3`-cycles, bounded periodicity, full diagonal closure, `18`- & `19`-cycles | `GB/AP/PegBoard116_ConwaySubprimeFibonacci.lean` |
| `#117` | Erdős–Moser Equation | `OPEN-FND` | `m ≥ k + 2`, even `k`, mod 16 / mod 9 & prime-square divisibility (`v3.61.0`) | `GB/AP/PegBoard117_ErdosMoserEquationStructure.lean` |
| `#118` | Conway 99-Graph Problem | `OPEN-FND` | Forced `srg(99, 14, 1, 2)` via pure integer matrix-trace idempotence + `K_3` & Paley-9 (`v3.61.0`) | `GB/AP/PegBoard118_Conway99GraphStructure.lean` |
| `#119` | Euler Brick / Perfect Cuboid | `OPEN-FND` | Saunderson's infinite Euler-brick family + primitive divisibility `12,640,320 ∣ abc` (`v3.61.0`) | `GB/AP/PegBoard119_EulerBrickPerfectCuboid.lean` |
| `#120` | Feit–Thompson Primes | `OPEN-FND` | Full `p = 2` & reverse impossibility, `p = 3` mod-12 via elementary `ZMod` Fermat (`v3.61.0`) | `GB/AP/PegBoard120_FeitThompsonPrimesStructure.lean` |
| `#121` | Lehmer Totient Conjecture | `OPEN-FND` | Squarefree odd, no `p ∣ q - 1`, & unconditional `ω(n) ≥ 7` (`v3.61.0`) | `GB/AP/PegBoard121_LehmerTotientStructure.lean` |
| `#122` | Singmaster Conjecture | `OPEN-FND` | Box finiteness, central parity, infinite Fibonacci mult-6 family & `N(3003) ≥ 8` (`v3.61.0`) | `GB/AP/PegBoard122_SingmasterBinomialMultiplicity.lean` |
| `#123` | Quasiperfect Numbers | `OPEN-FND` | Cattaneo 1951 odd-square theorem (pure `ZMod` Fermat), mod 8, & `ω(n) ≥ 5` (`3 ∤ n`) (`v3.61.0`) | `GB/AP/PegBoard123_QuasiperfectNumbersStructure.lean` |
| `#124` | Solitary Numbers & `10` | `OPEN-FND` | `18` solitary, 3 friendly pairs `(6,28),(30,140),(80,200)`, friend of `10` odd sq w/ `5 ∣ n` (`v3.61.0`) | `GB/AP/PegBoard124_SolitaryNumbersAndTenStructure.lean` |
| `#125` | Odd Perfect Numbers | `OPEN-FND` | Euclid–Euler iff, Euler–Touchard mod 12/36, & `ω(n) ≥ 5` (`3 ∤ n`) (`v3.61.0`) | `GB/AP/PegBoard125_OddPerfectNumbersStructure.lean` |
| `#126` | Goormaghtigh Conjecture | `OPEN-FND` | Repunits `31`, `8191`, none `< 31`, `(5, 3)` uniqueness & parity constraints (`v3.61.0`) | `GB/AP/PegBoard126_GoormaghtighRepunitStructure.lean` |
| `#127` | Amicable Numbers | `OPEN-FND` | Thabit/Euler rules, 3 classic pairs & coprime parity dichotomy (`v3.61.0`) | `GB/AP/PegBoard127_AmicableNumbersStructure.lean` |
| `#128` | Diophantine Tuples | `OPEN-FND` | Fermat `{1,3,8,120}`, Euler rational 5-tuple, Gibbs 6-tuple & mod locks (`v3.61.0`) | `GB/AP/PegBoard128_DiophantineTuplesStructure.lean` |

*Unscored partial kept in `research/` (NOT promoted to `AdditionalProofs/`):* Erdős `#405` (`(p-1)! + a^{p-1} = p^k`, conditional on Baker/Yu 2-adic bound).

---

## 4. Maintenance Rule (`v3.58+`)

Keep this scoreboard clean and honest (zero raw session logs). Archive detailed per-release build logs and stepping stones under `Tracking/Archive/`.

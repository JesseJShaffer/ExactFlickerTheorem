# ExactFlickerTheorem — Centralized Peg Board Master Tracker (`v3.76.0`)

**Updated:** `2026-12-17` · **Kernel Release:** **`v3.76.0`** · **Single Source of Truth for All Peg Board Targets (`#1–#172` + `12` Circle-Back Deep Upgrades)**  
**Front Door:** [00_Tracking_Index.md](00_Tracking_Index.md) · [Closures.MD](Closures.MD) · [4_Burner_Stove_Tracker.md](4_Burner_Stove_Tracker.md)

> **Purpose:** One unified, strictly numerical (`#1 → #172`) quick-review registry consolidating every promoted Peg Board module and Circle-Back upgrade across `Goldbach/Research/AdditionalProofs/`, `Goldbach/Research/PegBoard/`, `RiemannHypothesis/Research/AdditionalProofs/`, `RiemannHypothesis/Research/PegBoard/`, and `RiemannHypothesis/Research/ColtonClosure/`. Every entry is an independent Lean `4.36.0` formalization passing `-D warningAsError=true`, `leanchecker`, and `#print axioms ⊆ {propext, Classical.choice, Quot.sound}` (`0` forbidden tokens, `0` duplicate upstream targets).

---

## 1. Quick-Review Summary (`v3.76.0`)

| Category | Count | Tiers | Spine Split | Honest Global Scope |
|---|---:|---|---|---|
| **Solved Upstream Formalizations (`#1–#100`, `#129–#172`)** | **`144`** | `TL` (Top-Level Solved/Closed), `VAR` (Solved Named Variant / Sub-Theorem) | `107` Pure `ℕ`/`ℤ`/`ℚ` · `37` `ℝ`/`ℂ` | Each Lean theorem unconditionally proves the stated `TL` or `VAR` result; parent conjectures marked `(Global OPEN)` remain open globally. |
| **Open-Conjecture Structural Foundations (`#101–#128`)** | **`28`** | `OPEN-FND` (`26`), `VAR+FND` (`2`: `#110` path burning, `#112` Sauer–Spencer 1978) | `28` Pure `ℕ`/`ℤ`/`ℚ` · `0` `ℝ`/`ℂ` | All `28` global conjectures remain **OPEN**; modules formalize classical reductions, cascades, exclusions, and exact sharpness families. |
| **Total Deduplicated Peg Board Targets (`#1–#172`)** | **`172`** | **`144` Solved/Variant + `28` Open Foundations** | **`135` Pure `ℕ`/`ℤ`/`ℚ` · `37` `ℝ`/`ℂ`** | `0` duplicate upstream IDs; `0` global overclaims; matches the `172` canonical EFT module count! |
| **Promoted Circle-Back Deep Upgrades (Rounds 1–3)** | **`+12` modules** | `UPGRADE` (`#107+`, `#111+`, `#114+`, `#128+`, `#129+`, `#131+`, `#134+`, `#139+`, `#154+`, `#155+`, `#156+`, `#164+`) | `12` Pure `ℕ`/`ℤ`/`ℚ` · `0` `ℝ`/`ℂ` | Replaces partial baselines with exact full-family theorems (`6,831` lines, `81` public theorems); global open conjectures remain **OPEN**. |

*Notation:* **`TL`** = Top-Level Solved / Closed (Proved or Disproved) · **`VAR`** = Proved Named Variant / Bound / Sub-Theorem · **`VAR+FND`** = Open Foundation + Unclaimed Solved Variant · **`OPEN-FND`** = Structural Foundation on an Open Conjecture · **`UPGRADE`** = Circle-Back Deep Upgrade Module · `GB/AP` = `Goldbach/Research/AdditionalProofs/` · `GB/PB` = `Goldbach/Research/PegBoard/` · `RH/AP` = `RiemannHypothesis/Research/AdditionalProofs/` · `RH/PB` = `RiemannHypothesis/Research/PegBoard/`.

---

## 2. Consolidated Numerical Master Board (`#1` → `#172`)

| # | Upstream Target | Conjecture Status | Tier | Formalization Summary (Unconditional Lean 4.36) | Spine | Module |
|---:|---|---|:---:|---|:---:|---|
| `#1` | Erdős `#1141` | Solved Variant *(Global OPEN)* | `VAR` | Elementary zero-PNT Mertens' Third Theorem lower bound | `ℝ/ℂ` | `RH/PB/Erdos1141MertensThird.lean` |
| `#2` | OEIS `A111291` | Solved Variant | `VAR` | Asymptotic Colton's Conjecture via `#068` disjoint GPF cores | `ℝ/ℂ` | `RH/PB/Oeis111291ColtonAsymptoticAndTail.lean` |
| `#3` | Erdős `#413` | Solved Variant *(Global OPEN)* | `VAR` | Greatest `Ω`-barrier `< 10⁵` (`99,840`) | `ℕ/ℤ/ℚ` | `GB/PB/Erdos413BigOmegaBarrier100k.lean` |
| `#4` | OEIS `A111291` | **Proven (TL)** | `TL` | **Colton's Conjecture `∀ n : ℕ`** (`0` PNT, Wheel-2310 + 3-channel GPF, `26` mods) | `ℝ/ℂ` | `RH/ColtonClosure/ColtonMonotonePrefixAndCapstone.lean` |
| `#5` | Erdős `#942` | Solved Variant *(Global OPEN)* | `VAR` | Legendre-shell powerful-number `limsup = ⊤` (`0` PNT, `PARK-01`) | `ℝ/ℂ` | `RH/PB/Erdos942LegendreShellLimsup.lean` |
| `#6–#9` | Erdős `#939` | **Proven (TL)** / Variant *(r=4,5 OPEN)* | `TL/VAR` | Infinite `r`-powerful families (`r ≥ 6, 7, 8`) & refutation of finiteness | `ℕ/ℤ/ℚ` | `GB/PB/Erdos939PowerfulSumsAllRGe6.lean` |
| `#10` | Erdős `#961` | Solved Variant *(Global OPEN)* | `VAR` | Sylvester–Schur (`∀ k > 0`, K-orial divisibility) + Wheel-2310 bound | `ℕ/ℤ/ℚ` | `GB/PB/Erdos961SylvesterSchurKorial.lean` |
| `#11` | Erdős `#939` | Solved Variant | `VAR` | Infinitely many cubic-powerful triples | `ℕ/ℤ/ℚ` | `GB/PB/Erdos939CubicPowerfulTriples.lean` |
| `#12` | Wikipedia · Mersenne | Solved Variant *(Global OPEN)* | `VAR` | Rotkiewicz: infinitely many squarefree Mersenne `⇒` non-Wieferich primes | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard12_MersenneRotkiewicz.lean` |
| `#13` | Wikipedia · Agoh–Giuga | Solved Variant *(Global OPEN)* | `VAR` | Every strong Giuga number has `≥ 9` distinct prime factors | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard13_AgohGiugaNinePrimes.lean` |
| `#14` | Wikipedia · Rowland | **Proven (TL)** | `TL` | Every Rowland step `a(n) - a(n-1)` is `1` or prime | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard14_RowlandPrimeDiff.lean` |
| `#15` | Wikipedia · Eswarathasan–Levine | Solved Variant *(Global OPEN)* | `VAR` | `p ∣ num(H_{p-1}), num(H_{p²-p}), num(H_{p²-1})` via `#010` wave pairing | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard15_EswarathasanLevineWavePairing.lean` |
| `#16–#18` | Erdős `#292` | Solved Variant *(Global OPEN)* | `VAR` | Egyptian-fraction non-representables (`1, 12, 0` lower bounds) | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard16_17_18_Erdos292EgyptianFractions.lean` |
| `#19` | Erdős `#318` | Solved Variant *(Global OPEN)* | `VAR` | Adding a single even integer to the odds breaks property `P₁` | `ℝ/ℂ` | `RH/AP/PegBoard19_Erdos318SingleEven.lean` |
| `#20` | Erdős `#436` | Solved Variant *(Global OPEN)* | `VAR` | `Λ(k, 3) = ⊤` for every even `k ≥ 2` | `ℝ/ℂ` | `RH/AP/PegBoard20_Erdos436EvenThree.lean` |
| `#21` | Erdős `#1189` | Solved Variant *(Global OPEN)* | `VAR` | Simpson covering-system lower bound | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard21_Erdos1189SimpsonCovering.lean` |
| `#22` | Erdős `#150` | Solved Variant *(Global OPEN)* | `VAR` | Seymour minimal-cut lower bound `3^m ≤ maxMinimalCuts(3m+2)` | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard22_Erdos150SeymourCuts.lean` |
| `#23` | Erdős `#554` | Solved Variant *(Global OPEN)* | `VAR` | Bondy–Erdős multicolor odd-cycle Ramsey lower bound | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard23_Erdos554OddCycleRamsey.lean` |
| `#24` | Erdős `#602` | Solved Variant *(Global OPEN)* | `VAR` | Bernstein lemma: countable infinite families admit Property B | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard24_Erdos602CountablePropertyB.lean` |
| `#25–#26` | Erdős `#151` | Solved Variant *(Global OPEN)* | `VAR` | Clique-transversal bounds for triangle-free & general graphs | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard25_Erdos151CliqueTransversal.lean` |
| `#27` | Erdős `#669` | Solved Variant *(Global OPEN)* | `VAR` | Orchard problem `k = 2` parabola `(i, i²)` lower bound | `ℝ/ℂ` | `RH/AP/PegBoard26_Erdos669OrchardKTwo.lean` |
| `#28` | Erdős `#291` | Solved Variant *(Global OPEN)* | `VAR` | Infinitely many `n` with `gcd(a_n, b_n) > 1` for harmonic `H_n = a_n/b_n` | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard28_Erdos291HarmonicGcd.lean` |
| `#29` | Erdős `#1048` | **Proven (TL)** | `TL` | Lemniscate `{z : \|zⁿ - rⁿ\| < 1}` diameter bound `2` is sharp | `ℝ/ℂ` | `RH/AP/PegBoard29_Erdos1048LemniscateDiam.lean` |
| `#30–#31` | Erdős `#1182` | Solved Variant | `VAR` | Chvátal tree-clique Ramsey `R(T_n, K_m) = (n-1)(m-1) + 1` | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard30_31_Erdos1182ChvatalRamsey.lean` |
| `#32` | Erdős `#23` | Solved Variant *(Global OPEN)* | `VAR` | Balanced `C₅` blow-up on `5n` vertices needs `≥ n²` deletions | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard32_Erdos23BlowupTight.lean` |
| `#33` | Erdős `#1084` | Solved Variant *(Global OPEN)* | `VAR` | 6-sector kissing upper bound `f_2(n) < 3n` for planar unit-distance graphs | `ℝ/ℂ` | `RH/AP/PegBoard33_Erdos1084UnitDistUpper.lean` |
| `#34` | Erdős `#1008` | Solved Variant *(Global OPEN)* | `VAR` | Folkman `K_{n,n²}` construction & `C₄` cherry double-counting | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard34_Erdos1008Folkman.lean` |
| `#35, #37` | Erdős `#629` | Solved Variant *(Global OPEN)* | `VAR` | ERT80 bridge `m(k) ≤ n(k) ≤ 2m(k)` & exact threshold `n(2) = 6` | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard35_37_Erdos629PropertyBAndNTwo.lean` |
| `#36` | Erdős `#629` | Solved Variant *(Global OPEN)* | `VAR` | ERT80 `2^{k-1} < n(k) < k² 2^{k+2}` in pure `ℕ` (zero logs) | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard36_Erdos629ERTBounds.lean` |
| `#38` | Erdős `#318` | Solved Variant *(Global OPEN)* | `VAR` | Positive-density set `{Odd} ∪ {2}` (`δ = 1/2`) fails property `P₁` | `ℝ/ℂ` | `RH/AP/PegBoard38_Erdos318PartOne.lean` |
| `#39` | Erdős `#1022` | Solved Variant *(Global OPEN)* | `VAR` | 3-layer 2-degenerate `t`-uniform hypergraph proves `c_t < 2` | `ℝ/ℂ` | `RH/AP/PegBoard39_Erdos1022SparsePropertyB.lean` |
| `#40–#41` | OEIS `A228304` | Solved Variant | `VAR` | Lucas anti-triangular Hankel determinants `det A(p), det C(p) mod p` | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard40_41_OeisA228304HankelDet.lean` |
| `#42` | OEIS `A226163` | **Proven (TL)** | `TL` | Zhi-Wei Sun factorial-shift Legendre `det(M) = 0 ↔ p_n ≡ 3 (mod 4)` | `ℝ/ℂ` | `RH/AP/PegBoard42_OeisA226163LegendreDet.lean` |
| `#43–#44` | OEIS `A206911` | Solved Variant | `VAR` | Harmonic/log joint ranking steps `∈ {2, 3}` & ratio `∈ (3.5, 3.6)` | `ℝ/ℂ` | `RH/AP/PegBoard43_44_OeisA206911HarmonicRanking.lean` |
| `#45` | Erdős `#138` | Solved Variant *(Global OPEN)* | `VAR` | **Van der Waerden's Theorem** (`∀ r k : ℕ`, pure `ℕ`) | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard45_Erdos138VanDerWaerden.lean` |
| `#46–#47` | Ramsey Numbers | **Proven (TL)** | `TL` | Exact classical Ramsey numbers `R(3,3) = 6` and `R(3,4) = 9` | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard46_47_RamseyR33R34.lean` |
| `#48–#49` | Ramsey Numbers | **Proven (TL)** | `TL` | Exact classical Ramsey numbers `R(3,5) = 14` & `R(4,4) = 18` via Paley `QR(17)` | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard48_49_RamseyR35R44.lean` |
| `#50` | Sumner Conjecture | Solved Variant *(Global OPEN)* | `VAR` | Sharpness: regular tournament on `2n-3` vertices misses the `n`-star | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard50_SumnerSharp.lean` |
| `#51` | Seymour Conjecture | Solved Variant *(Global OPEN)* | `VAR` | Fisher–Havet–Thomasse: every finite tournament has a Seymour vertex | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard51_SeymourTournament.lean` |
| `#52` | OEIS `A100478` | **Proven (TL)** | `TL` | Pentanacci Pisano-period congruence `a(n) ≡ 0 (mod 5)` classification | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard52_OeisA100478PentanacciPi.lean` |
| `#53–#55` | Erdős `#367` | **Proven (TL)** / Variant | `VAR/TL` | Powerful-part products: `k ≤ 2`, `k ≥ 3` lower bound, & Part II disproof | `ℝ/ℂ` | `RH/AP/PegBoard53_55_Erdos367PowerfulPart.lean` |
| `#56` | Erdős `#133` | Solved Variant *(Global OPEN)* | `VAR` | Moore diameter-2 lower bound `f(n) ≥ √(n-1)` | `ℝ/ℂ` | `RH/AP/PegBoard56_Erdos133MooreLower.lean` |
| `#57–#58` | Erdős `#652` | Solved Variant *(Global OPEN)* | `VAR` | Planar distinct-distance `k = 1` & product lower bounds | `ℝ/ℂ` | `RH/AP/PegBoard57_58_Erdos652DistinctDistances.lean` |
| `#59` | Erdős `#481` | **Proven (TL)** | `TL` | Klarner–Rado affine-semigroup repetition theorem | `ℝ/ℂ` | `RH/AP/PegBoard59_Erdos481AffineSemigroup.lean` |
| `#60` | Erdős `#833` | **Proven (TL)** | `TL` | Monochromatic hypergraph edge bound via finite-counting Lovász Local Lemma | `ℝ/ℂ` | `RH/AP/PegBoard60_Erdos833LovaszLocalLemma.lean` |
| `#61` | Erdős `#818` | Solved Variant *(Global OPEN)* | `VAR` | Solymosi sum-product energy bound | `ℝ/ℂ` | `RH/AP/PegBoard61_Erdos818Solymosi.lean` |
| `#62` | Ben Green `#44` | Solved Variant *(Global OPEN)* | `VAR` | Gallagher Sobolev Large Sieve `less_than_sqrt` additive-energy bound | `ℝ/ℂ` | `RH/AP/PegBoard62_Green44LargeSieve.lean` |
| `#63` | Erdős `#1201` | Solved Variant *(Global OPEN)* | `VAR` | Greatest prime factor distribution (`ε = 1/2`) via Turán–Kubilius | `ℝ/ℂ` | `RH/AP/PegBoard63_Erdos1201GreatestPrimeFactor.lean` |
| `#64–#66` | Erdős `#1136` | Solved Variant *(Global OPEN)* | `VAR` | Powers-of-two sum-free sets: multiples-of-3, Müller, & upper density | `ℝ/ℂ` | `RH/AP/PegBoard64_66_Erdos1136PowersOfTwo.lean` |
| `#67–#68` | Erdős `#712` | Solved Variant *(Global OPEN)* | `VAR` | Mantel–Turán graph density cases (`graph_case_div_sq`, `graph_case`) | `ℝ/ℂ` | `RH/AP/PegBoard67_68_Erdos712TuranGraph.lean` |
| `#69` | Erdős `#156` | Solved Variant *(Global OPEN)* | `VAR` | Greedy maximal Sidon set `N^{1/3}` lower bound | `ℝ/ℂ` | `RH/AP/PegBoard69_Erdos156GreedySidon.lean` |
| `#70` | Erdős `#499` | Solved Variant *(Global OPEN)* | `VAR` | Marcus–Ree `≥ 1` diagonal sum via Hall + Birkhoff–von Neumann | `ℝ/ℂ` | `RH/AP/PegBoard70_Erdos499MarcusRee.lean` |
| `#71` | Erdős `#723` | Solved Variant *(Global OPEN)* | `VAR` | Desarguesian projective planes `PG(2, F_q)` for every prime power | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard71_Erdos723ProjPlanePrimePower.lean` |
| `#72` | Erdős `#436` | Solved Variant *(Global OPEN)* | `VAR` | Lehmer–Lehmer exact quadratic power-residue threshold `Λ(2, 2) = 9` | `ℝ/ℂ` | `RH/AP/PegBoard72_Erdos436PowerResidues.lean` |
| `#73–#74` | Erdős `#787` | Solved Variant *(Global OPEN)* | `VAR` | Sum-free subsets of integers & Klarner `c √n` lower bound | `ℝ/ℂ` | `RH/AP/PegBoard73_74_Erdos787SumFree.lean` |
| `#75–#76` | Erdős `#934` | Solved Variant *(Global OPEN)* | `VAR` | Maximum edges with distance `> h` (`h = 1` & `h = 2` exact formulas) | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard75_76_Erdos934FarEdges.lean` |
| `#77` | Rota Basis Conjecture | Solved Variant *(Global OPEN)* | `VAR` | Chan (1995) complete proof of Rota's Basis Conjecture for rank `≤ 3` | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard77_RotaBasisRank3.lean` |
| `#78` | Erdős `#1084` | Solved Variant *(Global OPEN)* | `VAR` | Sharpened planar unit-distance bound `f_2(n) < 3n - c √n` | `ℝ/ℂ` | `RH/AP/PegBoard78_Erdos1084UnitDist2D.lean` |
| `#79` | Erdős `#802` | Solved Variant *(Global OPEN)* | `VAR` | Ajtai–Komlós–Szemerédi / Shearer triangle-free `α(G) ≥ c n log d / d` | `ℝ/ℂ` | `RH/AP/PegBoard79_Erdos802ShearerAKS.lean` |
| `#80` | Erdős `#778` | Solved Variant *(Global OPEN)* | `VAR` | Maker–Breaker clique-building step `clique_succ` | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard80_Erdos778CliqueGame.lean` |
| `#81` | Erdős `#1198` | Solved Variant *(Global OPEN)* | `VAR` | **Hindman's Finite Sums Theorem (1974)** via Galvin–Glazer ultrafilters | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard81_Erdos1198Hindman.lean` |
| `#82` | Erdős `#1111` | Solved Variant *(Global OPEN)* | `VAR` | El-Zahar–Erdős `(3, 3)` high-chromatic bipartite partition | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard82_Erdos1111ElZaharErdos33.lean` |
| `#83` | Ben Green `#85` | Solved Variant *(Global OPEN)* | `VAR` | Disjoint-rectangle planar area bound `green_85_loose` | `ℝ/ℂ` | `RH/AP/PegBoard83_Green85RectangleArea.lean` |
| `#84` | Erdős `#743` | Solved Variant *(Global OPEN)* | `VAR` | Gyárfás–Lehel tree-packing: arbitrary stars or paths into `K_n` | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard84_Erdos743StarsOrPaths.lean` |
| `#85` | Erdős `#1148` | Solved Variant *(Global OPEN)* | `VAR` | Weaker representation bound `n = x² + y² - z²` | `ℝ/ℂ` | `RH/AP/PegBoard85_Erdos1148WeakerBound.lean` |
| `#86` | Erdős `#1184` | Solved Variant *(Global OPEN)* | `VAR` | Upper bound on greatest prime factor sum | `ℝ/ℂ` | `RH/AP/PegBoard86_Erdos1184MaxPrimeFac.lean` |
| `#87–#88` | Erdős `#1191` & `#1194` | Solved Variant *(Global OPEN)* | `VAR` | Infinite Sidon `liminf ≤ 0` (Erdős 1941) & perfect-difference `limsup = ⊤` | `ℝ/ℂ` | `RH/AP/PegBoard87_88_Erdos1191SidonAnd1194PerfectDiff.lean` |
| `#89` | Cramér Conjecture | Solved Variant *(Global OPEN)* | `VAR` | **Westzynthius (1931)** `limsup g_n / log p_n = ⊤` (Rankin + CRT, `0` PNT) | `ℝ/ℂ` | `RH/AP/PegBoard89_CramerWestzynthiusPrimeGaps.lean` |
| `#90` | WOWII Conj. `422c` | **Proven (TL)** | `TL` | Zixuan He (2026) symbolic 162-vertex `H ∨ H` refutation | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard90_WOWIIConjecture422cCounterexample.lean` |
| `#91` | Ben Green `#22` | Solved Variant *(Global OPEN)* | `VAR` | Sum-product small-set lower bound `lower_nine` | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard91_Green22SumProductLowerNine.lean` |
| `#92` | Erdős `#41` | Solved Variant *(Global OPEN)* | `VAR` | Infinite `B_2` Sidon pairwise-sum `liminf = 0` | `ℝ/ℂ` | `RH/AP/PegBoard92_Erdos41InfiniteSidon.lean` |
| `#93` | Erdős `#150` | Solved Variant *(Global OPEN)* | `VAR` | Erdős–Nešetřil strong edge-coloring bound via `C_5` blowup | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard93_Erdos150ErdosNesetril.lean` |
| `#94` | Erdős `#168` | Solved Variant *(Global OPEN)* | `VAR` | `{2, 3}`-smooth coset asymptotic density `limit_exists` | `ℝ/ℂ` | `RH/AP/PegBoard94_Erdos168NonTernaryLimit.lean` |
| `#95` | Erdős `#173` | Solved Variant *(Global OPEN)* | `VAR` | Equilateral triangle 2-coloring strip exception (`ℝ²`) | `ℝ/ℂ` | `RH/AP/PegBoard95_Erdos173EquilateralStrip.lean` |
| `#96` | Erdős `#174` | Solved Variant *(Global OPEN)* | `VAR` | **EGMRSS (1973)** Euclidean-Ramsey sets must be spherical (`ℝ^d`) | `ℝ/ℂ` | `RH/AP/PegBoard96_Erdos174RamseySpherical.lean` |
| `#97` | Erdős `#232` | Solved Variant *(Global OPEN)* | `VAR` | Hexagonal Moser packing lower bound `π/(8√3)` for unit-distance-free sets | `ℝ/ℂ` | `RH/AP/PegBoard97_Erdos232HexagonalDensity.lean` |
| `#98–#99` | arXiv `1609.08688` | Solved Variant | `VAR` | Gowers–Long (2021) polynomial-exponent tuple bounds (`pow` & `eventually`) | `ℝ/ℂ` | `RH/AP/PegBoard98_99_GowersLongTuples.lean` |
| `#100` | Erdős `#503` | Solved Variant *(Global OPEN)* | `VAR` | Alweiss simplex-midpoint `C(d+1, 2)` isosceles-set lower bound (`ℝ^d`) | `ℝ/ℂ` | `RH/AP/PegBoard100_Erdos503IsoscelesLower.lean` |
| `#101` | arXiv `1601.03081` · Unique Crystals | **OPEN** *(Foundation)* | `OPEN-FND` | `TODO(firsching)`: `k ≥ 3`, `n = 35` uniqueness, Vieta-jumping classification (`k ≥ 4`) | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard101_UniqueCrystalVietaClassification.lean` |
| `#102` | OEIS `A109671` · Angelini | **OPEN** *(Foundation)* | `OPEN-FND` | Exact mod-3 parity `Even (a n) ↔ 3 ∣ n`, dyadic tripling, Mersenne forms | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard102_OeisA109671DyadicTripling.lean` |
| `#103` | TxGraffiti Conjecture `3` | **OPEN** *(Foundation)* | `OPEN-FND` | Universal `r`-regular saturation floor + full `1`- & `2`-regular closures | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard103_TxGraffiti3SmallDegreesAndMatchingFloor.lean` |
| `#104` | WOWII Conjecture `#40` | **OPEN** *(Foundation)* | `OPEN-FND` | Bipartite forest floor `b + 2 ≤ 2f`, traceable/trees closure + `K_{a,a}` sharpness | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard104_WOWII40TraceableAndBipartiteLower.lean` |
| `#105` | Balister–Győri–Schelp (`2607.08630`) | **OPEN** *(Foundation)* | `OPEN-FND` | Zero-sum necessity in `𝔽₂^s`, `s = 2, 3` & 2-value closures + hyperplane lift | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard105_BalisterGyoriSchelpFoundations.lean` |
| `#106` | Fonollosa MinModulus (`2607.08366`) | **OPEN** *(Foundation)* | `OPEN-FND` | Binomial lower bound `C(\|A\|, k) ≤ N`, 3-AP-free obstruction, `n = 2, 3` closures | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard106_MinModulusFonollosaBounds.lean` |
| `#107` | Alon–Tarsi `7/5` Short Cycle Cover | **OPEN** *(Foundation · **Upgraded `#107+`**)* | `OPEN-FND` | **Veblen's Theorem (1912)** (Eulerian / `2k`-regular, ratio `1 ≤ 7/5`) + cubic `K_4` | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard107_AlonTarsiShortCycleCoverClasses.lean` |
| `#108` | WOWII Conjecture `#189` | **OPEN** *(Foundation)* | `OPEN-FND` | **Ore's Hamiltonian Path Theorem (1960)** + diam `≤ 2` & unbalanced bipartite | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard108_WOWII189OreAndDiamTwoClosure.lean` |
| `#109` | Barker Sequences (`2104.00502`) | **OPEN** *(Foundation)* | `OPEN-FND` | Even `n = 4m²` theorem, **Turyn–Storer Symmetry (1961)** & all `8` known witnesses | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard109_BarkerSequenceStructure.lean` |
| `#110` | Burning Number Conjecture | **OPEN** *(+ Solved `VAR`)* | `VAR+FND` | Closes unclaimed **`variants.path`** (`b(P_n) = ⌈√n⌉`), `b(C_n) = ⌈√n⌉`, traceable | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard110_BurningNumberPathsAndTraceable.lean` |
| `#111` | Černý Conjecture (1964) | **OPEN** *(Foundation · **Upgraded `#111+`**)* | `OPEN-FND` | Constructive cubic bound, `n ≤ 3`, monotone DFAs, sharpness `C_n` (`(n-1)²`) | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard111_CernyAutomataAndMonotoneClosure.lean` |
| `#112` | Bollobás–Eldridge–Catlin (1978) | **OPEN** *(+ Solved `VAR`)* | `VAR+FND` | Closes unclaimed **Sauer–Spencer Theorem (1978)**, `Δ ≤ 1`, cliques/stars | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard112_BollobasEldridgeCatlinSauerSpencer.lean` |
| `#113` | Carmichael's Totient Conjecture | **OPEN** *(Foundation)* | `OPEN-FND` | **Carmichael 1922 Cascade** `3,261,636 ∣ n`, zero-search `< 3,261,636`, sqfree & `p^k` | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard113_CarmichaelTotientCascade.lean` |
| `#114` | Kotzig & Ringel Tree Conjectures | **OPEN** *(Foundation · **Upgraded `#114+`**)* | `OPEN-FND` | **Rosa's Theorem (1967)** (`kotzig_of_graceful`, `ringel_of_graceful`): stars, paths, `S(a,b)` | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard114_KotzigRingelGracefulTrees.lean` |
| `#115` | Almost Perfect Numbers | **OPEN** *(Foundation)* | `OPEN-FND` | `∀ k, AlmostPerfect (2^k)`, `n = 2^a m²`, no `2^a p^e`, sqfree excl., `p²q² ∣ n` | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard115_AlmostPerfectNumbersStructure.lean` |
| `#116` | Conway Subprime Fibonacci (`1207.5099`) | **OPEN** *(Foundation)* | `OPEN-FND` | Fixed pts, zero `2`/`3`-cycles, bounded periodicity, diagonal closure, `18`/`19`-cycles | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard116_ConwaySubprimeFibonacci.lean` |
| `#117` | Erdős–Moser Equation | **OPEN** *(Foundation)* | `OPEN-FND` | `m ≥ k + 2`, even `k`, mod 16 / mod 9 & prime-square divisibility | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard117_ErdosMoserEquationStructure.lean` |
| `#118` | Conway 99-Graph Problem | **OPEN** *(Foundation)* | `OPEN-FND` | Forced `srg(99, 14, 1, 2)` via pure integer matrix-trace idempotence + `K_3`, Paley-9 | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard118_Conway99GraphStructure.lean` |
| `#119` | Euler Brick / Perfect Cuboid | **OPEN** *(Foundation)* | `OPEN-FND` | Saunderson's infinite Euler-brick family + primitive divisibility `12,640,320 ∣ abc` | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard119_EulerBrickPerfectCuboid.lean` |
| `#120` | Feit–Thompson Primes | **OPEN** *(Foundation)* | `OPEN-FND` | Full `p = 2` & reverse impossibility, `p = 3` mod-12 via elementary `ZMod` Fermat | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard120_FeitThompsonPrimesStructure.lean` |
| `#121` | Lehmer Totient Conjecture | **OPEN** *(Foundation)* | `OPEN-FND` | Squarefree odd, no `p ∣ q - 1`, & unconditional `ω(n) ≥ 7` | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard121_LehmerTotientStructure.lean` |
| `#122` | Singmaster Conjecture | **OPEN** *(Foundation)* | `OPEN-FND` | Box finiteness, central parity, infinite Fibonacci mult-6 family & `N(3003) ≥ 8` | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard122_SingmasterBinomialMultiplicity.lean` |
| `#123` | Quasiperfect Numbers | **OPEN** *(Foundation)* | `OPEN-FND` | Cattaneo 1951 odd-square theorem (pure `ZMod` Fermat), mod 8, `ω(n) ≥ 5` (`3 ∤ n`) | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard123_QuasiperfectNumbersStructure.lean` |
| `#124` | Solitary Numbers & `10` | **OPEN** *(Foundation)* | `OPEN-FND` | `18` solitary, 3 friendly pairs, friend of `10` odd sq w/ `5 ∣ n` | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard124_SolitaryNumbersAndTenStructure.lean` |
| `#125` | Odd Perfect Numbers | **OPEN** *(Foundation)* | `OPEN-FND` | Euclid–Euler iff, Euler–Touchard mod 12/36, & `ω(n) ≥ 5` (`3 ∤ n`) | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard125_OddPerfectNumbersStructure.lean` |
| `#126` | Goormaghtigh Conjecture | **OPEN** *(Foundation)* | `OPEN-FND` | Repunits `31`, `8191`, none `< 31`, `(5, 3)` uniqueness & parity constraints | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard126_GoormaghtighRepunitStructure.lean` |
| `#127` | Amicable Numbers | **OPEN** *(Foundation)* | `OPEN-FND` | Thabit/Euler rules, 3 classic pairs & coprime parity dichotomy | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard127_AmicableNumbersStructure.lean` |
| `#128` | Diophantine Tuples | **OPEN** *(Foundation · **Upgraded `#128+`**)* | `OPEN-FND` | Fermat `{1,3,8,120}`, Euler rat-5, Gibbs 6-tuple & mod locks | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard128_DiophantineTuplesStructure.lean` |
| `#129` | Claude's Cycles | Solved Variant *(Global OPEN · **Upgraded `#129+`**)* | `VAR` | Knuth directed 3-torus `m = 2` impossibility via parity-bump invariance | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard129_ClaudesCyclesM2Impossibility.lean` |
| `#130` | Congruent Numbers | Solved Variant *(BSD OPEN)* | `VAR` | Fermat infinite descent (`1, 2, k², 2k²`) + `5, 6, 7` & Zagier's `157` | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard130_CongruentNumberOneFermatDescent.lean` |
| `#131` | Total Coloring Conj. | Solved Variant *(TCC OPEN · **Upgraded `#131+`**)* | `VAR` | Exact total chromatic number `χ''(K_n) = n` (odd) and `n + 1` (even) | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard131_TotalColoringCompleteGraphs.lean` |
| `#132` | Erdős `#273` | Solved Variant *(Global OPEN)* | `VAR` | Explicit 12-prime covering system of `ℤ` with moduli `p - 1 ∣ 360` | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard132_Erdos273PrimeMinusOneCovering.lean` |
| `#133` | Leinster Groups | Solved Variant *(Odd Perf OPEN)* | `VAR` | Complete Abelian (cyclic of perfect order) & Dihedral classifications + order-30 witness | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard133_LeinsterGroupsClassification.lean` |
| `#134` | Vizing Conjecture | Solved Variant *(Conj OPEN · **Upgraded `#134+`**)* | `VAR` | Clark–Suen (2000) factor-2 domination bound + exact `γ = 1` closure | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard134_VizingClarkSuenDomination.lean` |
| `#135` | Erdős `#151` | Solved Variant *(Global OPEN)* | `VAR` | Clique-transversal triangle-free & universal `√n ≤ H(n)` bounds | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard135_Erdos151CliqueTransversalBounds.lean` |
| `#136` | Erdős `#23` | Solved Variant *(Global OPEN)* | `VAR` | Balanced `C_5` blow-up tightness & full `n = 1` closure | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard136_Erdos23BlowupC5AndN1Tight.lean` |
| `#137` | Alon–Saks–Seymour | Solved Variant *(Global OPEN)* | `VAR` | **Graham–Pollak (1971)** `K_n` biclique partition `≥ n - 1` in pure `ℚ` | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard137_GrahamPollakBicliquePartition.lean` |
| `#138` | Hajós Conjecture | **Proven (TL · Disproved)** | `TL` | **Catlin (1979) disproof** for all `k ≥ 7` via 13-vertex `C_5` blow-up + apex lift | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard138_HajosConjectureCatlinDisproof.lean` |
| `#139` | Gyárfás–Sumner | Solved Variant *(Trees OPEN · **Upgraded `#139+`**)* | `VAR` | Full `χ`-boundedness `(k-1)^(ω-1)` for all path graphs `P_k` | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard139_GyarfasSumnerPathsChiBounded.lean` |
| `#140` | Ohba Conjecture | Solved Variant | `VAR` | **Erdős–Rubin–Taylor** choosability `ch(K_{2,...,2}) = χ` via Hall's Marriage | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard140_OhbaErdosRubinTaylorChoosability.lean` |
| `#141` | Edge Reconstruction | Solved Variant *(ERC OPEN)* | `VAR` | **Lovász (1972) & Müller (1977)** bounds in unified inclusion–exclusion framework | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard141_EdgeReconstructionLovaszMueller.lean` |
| `#142` | Petersen Coloring | Solved Variant *(Conj OPEN)* | `VAR` | **Jaeger (1988)** normal 5-edge-coloring equivalence + Petersen witness | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard142_JaegerPetersenNormal5EdgeColoring.lean` |
| `#143` | Erdős `#345` | Solved Variant *(Thresholds OPEN)* | `VAR` | **Sprague / Birch / Kim** additive completeness of `k`-th powers via `Δ^k` | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard143_Erdos345KthPowersComplete.lean` |
| `#144` | Erdős `#195` | Solved Variant *(k = 4 OPEN)* | `VAR` | **Adenwalla (2022) & Geneson (2019)** avoiding monotone 5-APs in permutations of `ℤ` | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard144_Erdos195AvoidMonotone5AP.lean` |
| `#145` | Dedekind Numbers | **Proven (TL)** | `TL` | **Kisielewicz (1988)** exact Dedekind formula `M n = kisielewiczFormula n` + Sperner | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard145_DedekindKisielewiczFormula.lean` |
| `#146` | Erdős `#835` | Solved Variant *(Prime OPEN)* | `VAR` | Johnson bound, **Ma–Tang (2025)** composite/odd theorems & 10-coloring of `J(18, 9)` | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard146_Erdos835JohnsonChromatic.lean` |
| `#147` | Erdős `#939` | **Proven (TL)** / Variant *(r=4,5 OPEN)* | `TL/VAR` | **Nitaj–Cohn** triples + all 5 solved targets (`triples`, `r ≥ 6`, `finite`, `7`, `8`) | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard147_Erdos939PowerfulSums.lean` |
| `#148` | OEIS `A053175` | **Proven (TL)** | `TL` | **Zhu–Sun (2018)** Catalan–Larcombe–French Hankel `det H_n = 2^{n(n+3)}·odd > 0` | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard148_OeisA053175CatalanLarcombeFrench.lean` |
| `#149` | Erdős `#1098` | Solved Variant *(v3.63.0)* | `VAR` | **B. H. Neumann (1976):** `(nonCommutingGraph G).CliqueFree (center.index + 1)` | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard149_Erdos1098NeumannNonCommuting.lean` |
| `#150` | Erdős `#816` | Solved Variant *(v3.63.0)* | `VAR` | **Milestone `#150`** — Erdős–Hajnal (1988): `K_{n,n+1}` has `n²+n` edges, no eq-deg `P_3` | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard150_Erdos816CompleteBipartiteExtremal.lean` |
| `#151` | Erdős `#767` | Solved Variant *(v3.63.0)* | `VAR` | **Czipszer (1963):** `g(k, n) ≤ (k + 1)n` via `(k+2)`-core peeling & chord closure | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard151_Erdos767CzipszerChordCycle.lean` |
| `#152` | Erdős `#617` | Solved Variant *(v3.63.0)* | `VAR` | **Erdős–Gyárfás (1999):** affine plane `ZMod p × ZMod p` slope `p`-coloring (`r²`) | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard152_Erdos617AffinePlaneColoring.lean` |
| `#153` | Erdős `#762` | Solved Variant *(v3.63.0)* | `VAR` | **Erdős–Gimbel (1993):** `K_n`-free `χ ≤ z + C(2n-3, n-1)` & **sharp** triangle-free `χ ≤ z + 1` | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard153_Erdos762CochromaticRamseyPeeling.lean` |
| `#154` | Erdős `#551` | Solved Variant *(Global OPEN · **Upgraded `#154+`**)* | `VAR` | **Bondy–Erdős (1973):** `R(C_k, K_n) ≥ (k-1)(n-1) + 1` + exact `R(C_k, K_2) = k` | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard154_Erdos551CycleCompleteRamseyLower.lean` |
| `#155` | Erdős `#1094` & `#387` | Solved Variant *(Global OPEN · **Upgraded `#155+`**)* | `VAR` | Erdős `#387` `n/k ≤ gcd(n, C(n,k)) ≤ n` + Erdős `#1094` composite `minFac` regime | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard155_Erdos1094BinomialLeastPrimeFactor.lean` |
| `#156` | Erdős `#812` | Solved Variant *(Global OPEN · **Upgraded `#156+`**)* | `VAR` | **Burr–Erdős–Faudree–Schelp (1989):** `R(n+1,n+1) ≥ R(n,n) + 2n - 1` & `≥ (n-1)² + 1` | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard156_Erdos812DiagonalRamseyStepLower.lean` |
| `#157` | Erdős `#7` | Solved Variant *(Global OPEN · v3.63.0)* | `VAR` | Odd coverings: `∑ 1/m_i ≥ 1`, top `p^e` mult `≥ p`, `ω(L) ≥ 3`, `3 ∤ L ⇒ ω(L) ≥ 7` | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard157_Erdos7OddCoveringSystems.lean` |
| `#158` | Erdős `#1` | Solved Variant *(Global OPEN · v3.63.0)* | `VAR` | **Erdős–Moser (1955):** exact variance identity, `4^n - 1 ≤ 3∑a² ≤ 3nN²`, Conway–Guy `{3,5,6,7}` | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard158_Erdos1DistinctSubsetSums.lean` |
| `#159` | Erdős `#30` | Solved Variant *(Global OPEN · v3.63.0)* | `VAR` | **Erdős–Turán (1941) / Lindström (1969):** `M\|A\|² ≤ (N+M-1)(\|A\|+M-1)` & `\|A\| ≤ √N + ∜N + 2` | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard159_Erdos30SidonErdosTuranLindstrom.lean` |
| `#160` | Erdős `#20` | Solved Variant *(Global OPEN · v3.63.0)* | `VAR` | **Milestone `#160`** — **Erdős–Rado (1960) Sunflower Lemma** (`k!(r-1)^k < \|F\|`) + sharp `(r-1)^k` bound | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard160_Erdos20SunflowerLemma.lean` |
| `#161` | Schur's Theorem (1916) | **Proven (TL)** *(v3.66.0)* | `TL` | **Schur (1916):** multicolor Ramsey triangle `ramseyTri r ≤ 3·r!`, monochromatic `x + y = z`, sharp `(3^r - 1)/2` sum-free partition, exact `S(1) = 1` & `S(2) = 4` | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard161_SchurMonochromaticSum.lean` |
| `#162` | Erdős–Ko–Rado (1961) | **Proven (TL)** *(v3.66.0)* | `TL` | **Erdős–Ko–Rado (1961)** via **Katona (1972)** cyclic permutation method (`≤ k` intersecting arcs) → `\|F\| ≤ C(n-1, k-1)` + sharp star family | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard162_ErdosKoRadoIntersecting.lean` |
| `#163` | Erdős–Szekeres (1935) | **Proven (TL)** *(v3.66.0)* | `TL` | **Erdős–Szekeres (1935)** monotone subsequence theorem via **Seidenberg (1959)** computable DP pigeonhole on `Fin (r·s + 1)` + sharp `r·s` block-descending grid | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard163_ErdosSzekeresMonotoneSubseq.lean` |
| `#164` | Kővári–Sós–Turán (1954) | Solved Variant *(v3.66.0 · **Upgraded `#164+`**)* | `VAR` | **Kővári–Sós–Turán (1954):** pure-`ℕ` `K_{2,t}`-free bipartite cherry double-counting `E(E-m) ≤ (t-1)mn(n-1)` + sharp `ZMod p` affine-plane `p³`-edge `K_{2,2}`-free witness | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard164_KovariSosTuranBipartite.lean` |
| `#165` | Dilworth's Theorem (1950) | **Proven (TL)** *(v3.70.0)* | `TL` | **Dilworth (1950)** via **Galvin (1994)** constructive finite-poset induction: weak duality `\|A\| ≤ \|𝒞\|`, `dilworth_theorem`, & exact min–max chain-cover = max-antichain duality | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard165_DilworthPosetChainAntichain.lean` |
| `#166` | Sauer–Shelah–Perles (1972) | **Proven (TL)** *(v3.70.0)* | `TL` | **Pajor's Shattering Theorem (1985)** (`\|ℱ\| ≤ \|shatteredSets\|`) → **Sauer–Shelah–Perles Lemma (1972)** (`\|ℱ\| ≤ ∑_{i ≤ d} C(n, i)`) + exact Hamming-ball sharpness | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard166_SauerShelahPerlesShattering.lean` |
| `#167` | Bollobás Two-Families (1965) | **Proven (TL)** *(v3.70.0)* | `TL` | **Bollobás (1965)** via **Katona (1974)** permutation-ordering fibers (`∑ 1/C(a_i+b_i, a_i) ≤ 1`), uniform `C(r+s, r)` bound, & **LYM Inequality** (`∑ 1/C(n, \|A\|) ≤ 1`) | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard167_BollobasTwoFamiliesLYM.lean` |
| `#168` | König (1931) & Hall (1935) | **Proven (TL)** *(v3.70.0)* | `TL` | **Hall's Marriage Theorem (1935)** (Halmos–Vaughan constructive induction) → **König's Min–Max Bipartite Matching–Cover Theorem (1931)** (`\|M\| = \|C_L\| + \|C_R\|`) + weak duality | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard168_KonigHallBipartiteMatchingCover.lean` |
| `#169` | Chevalley–Warning (1935) & EGZ (1961) | **Proven (TL)** *(v3.76.0)* | `TL` | **Chevalley–Warning (1935)** over `ZMod p` (`MvPolynomial` total-degree sum vanishing, `p ∣ #(zeros)`) → prime case + multiplicative prime-factorization lift to **full Erdős–Ginzburg–Ziv (1961)** (`∀ n ≥ 1`, `2n - 1` ints) + exact `2n - 2` sharpness | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard169_ErdosGinzburgZivChevalleyWarning.lean` |
| `#170` | Vizing Edge-Coloring (1964) | **Proven (TL)** *(v3.76.0)* | `TL` | **Vizing's Edge-Coloring Theorem (1964):** `χ'(G) ≤ Δ(G) + 1` for every finite simple graph via maximal Vizing fans & alternating `(c, d)`-Kempe paths + sharp odd-cycle `C_{2k+1}` witness | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard170_VizingEdgeColoringTheorem.lean` |
| `#171` | Brooks' Theorem (1941) | **Proven (TL)** *(v3.76.0)* | `TL` | **Brooks' Vertex-Coloring Theorem (1941):** `χ(G) ≤ Δ(G)` for every connected non-complete finite simple graph with `Δ ≥ 3` via Lovász cherry-tree ordering + `K_{Δ+1}` & `C_{2k+1}` sharpness | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard171_BrooksVertexColoringTheorem.lean` |
| `#172` | Friendship Theorem (1966) | **Proven (TL)** *(v3.76.0)* | `TL` | **Milestone `#172`** — **Erdős–Rényi–Sós Friendship Theorem (1966):** every finite nonempty friendship graph has a universal politician vertex (100% pure `ℚ`/`ℕ`: `n = k²-k+1`, `A² = (k-1)I + J`, positive-definite dot-product 2D zero-trace block induction + `h ∣ h²+1 ⇒ k=2`) + windmill sharpness | `ℕ/ℤ/ℚ` | `GB/AP/PegBoard172_FriendshipTheoremErdosRenyiSos.lean` |

---

## 3. Promoted Circle-Back Deep Upgrades (`12` Modules — `v3.63.0` & `v3.76.0`, All Pure `ℕ`/`ℤ`/`ℚ`)

Deep structural upgrades to twelve previously partial Peg Board entries (preserving the original modules untouched and adding full-family theorems in separate `_Upgrade_` modules):

| Upgrade ID | Original Entry | Tier | Prior Partial Baseline → New Unconditional Lean 4.36 Theorem | Global Status | Module (`GB/AP/`) |
|---|---|---:|---|---|---|
| **`#107+`** | Alon–Tarsi `7/5` & Seymour CDC | `UPGRADE` | Veblen Eulerian (`1 ≤ 7/5`) + `K_4` → **Exact Cycle Double Cover (`= 2\|E\|`)** + **Exact `(4/3)\|E\| < (7/5)\|E\|` Short Cycle Cover** for EVERY 3-edge-colorable cubic graph + infinite even-prism family `K_2 □ C_{2m}` (`m ≥ 2`) | **OPEN** *(non-3-EC snarks)* | `PegBoard107_Upgrade_Cubic3EdgeColorableShortCycleCover.lean` |
| **`#111+`** | Černý Conjecture (1964) | `UPGRADE` | `n ≤ 3` & monotone DFAs → **Kari's Theorem (2003)** `≤ (n - 2)(n - 1) + 1 ≤ (n - 1)²` for **EVERY Eulerian synchronizing DFA** (pure-`ℚ` linear algebra + automatic strong connectivity!) & **linear `≤ n - 1` closure for ALL commutative synchronizing DFAs** *(v3.76.0)* | **OPEN** *(general `n ≥ 4` DFAs)* | `PegBoard111_Upgrade_CernyEulerianAndCommutativeClosure.lean` |
| **`#114+`** | Kotzig–Ringel / Graceful Trees | `UPGRADE` | Stars & paths → **Rosa's Full Caterpillar Gracefulness Theorem (1967)** (`rosa_caterpillar_graceful`) for EVERY finite caterpillar tree `(k, rest)` | **OPEN** *(arbitrary trees)* | `PegBoard114_Upgrade_RosaCaterpillarGraceful.lean` |
| **`#128+`** | Diophantine Tuples | `UPGRADE` | Fixed Fermat `{1,3,8,120}` → **Arkin–Hoggatt–Strauss (1979)** universal triple→quadruple `d₊`, Dujella–Gibbs `S_4`-symmetric quartic law, & **Euler's universal rational quintuple** `4rstuvw/(abcd-1)²` | **OPEN** *(rational 6-tuples / bounds)* | `PegBoard128_Upgrade_ArkinHoggattStraussQuadruple.lean` |
| **`#129+`** | Claude's Cycles (Knuth 2026) | `UPGRADE` | `m = 2` impossibility only → **Knuth's Full Odd-`m` Theorem (`claudes_cycles_odd_m_decomposition`):** explicit 3-Hamiltonian-cycle arc decomposition of `(ZMod m)³` for **EVERY odd `m ≥ 3`** via exact `s = 0` fiber-odometer return maps *(v3.76.0)* | **SOLVED (odd `m`)** *(even `m ≥ 4` sep.)* | `PegBoard129_Upgrade_ClaudesCyclesOddMConstruction.lean` |
| **`#131+`** | Total Coloring Conjecture | `UPGRADE` | Complete graphs `K_n` → **Exact `χ''(K_{m,n}) = max m n + 1`** (`m ≠ n`), **Exact Type-2 `χ''(K_{n,n}) = n + 2`** (`n ≥ 1`, constructive + full impossibility), & **Exact `χ''(C_n) = 3 ↔ 3 ∣ n`, else `4`** (`n ≥ 3`) | **OPEN** *(arbitrary graphs)* | `PegBoard131_Upgrade_TotalColoringBipartiteAndCycles.lean` |
| **`#134+`** | Vizing's Domination Conjecture | `UPGRADE` | Clark–Suen factor-`1/2` bound → **Barcalkin–German (1979) Exact Theorem** `γ(G □ H) ≥ γ(G)·γ(H)` (zero factor-2 loss!) for EVERY clique-partitionable graph `θ(G) = γ(G)` + infinite corona family `G₀ ∘ K_1` | **OPEN** *(arbitrary `G, H`)* | `PegBoard134_Upgrade_VizingBarcalkinGermanExact.lean` |
| **`#139+`** | Gyárfás–Sumner Conjecture | `UPGRADE` | Exponential `(k-1)^(ω-1)` on paths `P_k` → **Seinsche's Cotree Theorem (1974)** & **Exact Perfection `χ(G[S]) = ω(G[S])`** for EVERY induced subgraph of EVERY `P_4`-free graph | **OPEN** *(general forbidden trees)* | `PegBoard139_Upgrade_SeinscheP4FreePerfect.lean` |
| **`#154+`** | Erdős `#551` (`R(C_k, K_n)`) | `UPGRADE` | Bondy–Erdős lower bound + `R(C_k, K_2) = k` → **Faudree–Schelp (1974) / Rosta (1973) Exact `R(C_k, K_3) = 2k - 1`** for ALL `k ≥ 4` (base `R(C_4, K_3) ≤ 7` + full `k → k+1` induction) | **OPEN** *(`n ≥ 4`)* | `PegBoard154_Upgrade_Erdos551CycleK3Exact.lean` |
| **`#155+`** | Erdős `#1094` & `#387` | `UPGRADE` | Composite `minFac` regime → **Legendre factorial valuation**, **Kummer–Legendre `p^{v_p(C(n,k))} ≤ n`**, mod-6 `2π(k) < k`, & **Sylvester–Schur** (`n ≥ max 2 (k²)` + `k ≤ 4, n ≥ 2k`) | **OPEN** *(prime `n` / large `k`)* | `PegBoard155_Upgrade_Erdos1094SylvesterSchur.lean` |
| **`#156+`** | Erdős `#812` & Diagonal Ramsey | `UPGRADE` | Quadratic `R(n, n) ≥ (n - 1)² + 1` → **Erdős (1947) Exponential Diagonal Ramsey Lower Bound** in pure `ℕ` (`2·C(n,k) < 2^{C(k,2)} ⇒ (K_k, I_k)`-free; `R(k,k) > 2^{k/2}` `∀ k ≥ 3`, strictly beating `(k-1)²` `∀ k ≥ 10`) *(v3.76.0)* | **OPEN** *(exact `R(k,k)` asymptotics)* | `PegBoard156_Upgrade_Erdos1947ExponentialRamseyLower.lean` |
| **`#164+`** | Kővári–Sós–Turán (1954) | `UPGRADE` | `K_{2,t}`-only cherry bound → **Full General `K_{s,t}`-Free Kővári–Sós–Turán Theorem (`∀ s, t ≥ 2`):** exact `s`-star double-count, pure-`ℕ` balanced discrete Jensen, falling-factorial power bound `(E-(s-1)m)^s ≤ (t-1)m^{s-1}·n_{(s)}`, & unipartite Zarankiewicz *(v3.76.0)* | **OPEN** *(exact Zarankiewicz `z(m,n;s,t)`)* | `PegBoard164_Upgrade_KovariSosTuranGeneralKst.lean` |

---

## 4. Verification & Maintenance Contract

- **Deduplication:** Every entry `#1–#172` is strictly unique (zero upstream `FormalConjectures` overlap); `12` circle-back upgrades carry explicit `+` tags and do not inflate the `172` target tally.
- **Unscored Conditional Archive (`research/` only, NOT in `172`):** Erdős `#405` (`(p-1)! + a^{p-1} = p^k`, conditional on Baker/Yu 2-adic bound).
- **Kernel Hygiene:** Every promoted module passes `lake build`, `leanchecker`, `-D warningAsError=true`, `0` forbidden tokens, and `#print axioms ⊆ {propext, Classical.choice, Quot.sound}`.

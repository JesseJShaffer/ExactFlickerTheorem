# ExactFlickerTheorem — Verified Closure Scoreboard (`v3.58.0`)

**Updated:** `2026-12-14` · **Repository:** `https://github.com/JesseJShaffer/ExactFlickerTheorem` · **Lean Toolchain:** `leanprover/lean4:v4.36.0` *(cache built on `v4.36.0-rc1`)*  
**Compiled Kernel:** **`1,228` Lean files** (`172` canonical + `1,056` research [`913` zero-debt, `143` baselined]; `0` `sorry`/`axiom`/`omega`/`decide`/`native_decide`/`bv_decide`/`grind`/`lia`/overrides; `passed=True` under `--strict-mathlib --audit-research`)  
**Front Door:** [4_Burner_Stove_Tracker.md](4_Burner_Stove_Tracker.md) · [Master_Guardrail_Registry.md](Master_Guardrail_Registry.md) · [00_Tracking_Index.md](00_Tracking_Index.md)  
**Archived Detailed Stepping-Stone Changelogs:** [`v1.15 → v3.21`](Archive/Closures_Full_Changelog_v1.15_to_v3.21_2026-12-09.md) · [`v3.28 → v3.57`](Archive/Closures_SteppingStones_v3.28_to_v3.57_2026-12-14.md)

> **Honesty Rule:** This 1-page scoreboard lists ONLY (1) the honest status and exact compiled remaining obligation of each of the **4 open flagship conjectures**, (2) the **canonical `#001–#172` pipeline**, and (3) the **45 verified Peg Board closures** (honestly labeled as independent zero-axiom Lean 4 formalizations of previously unclaimed `FormalConjectures` targets). None of the four global conjectures is claimed closed.

---

## 1. Four Flagship Conjectures (All Four Remain OPEN Globally)

| Conjecture | Globally Closed? | Strongest Unconditional Lean Closure (`v3.58.0`) | Exact Remaining Compiled Lean Obligation |
|---|:---:|---|---|
| **Binary Goldbach** | **No** | • Verified contiguously through **`223,093,290`** (Ternary through **`319,093,301`**).<br>• Pure-`ℕ`/`ℤ`/`ℚ` OMC 6-cardinality conservation, disjoint LPF/GPF, chiral $\chi_4$, `J1` Ratchets, `#169` Weighted-Gram CS, `GoldbachCondX1RowSpaceAndBDHFano` (`signed_mass_cs`, BDH `Fano ≤ 3/4`, zero-sieve `O1`). | `∃ T, ∀ M, 223093290 < 2*M → ResidualMidpoint M → RemainingRoom T (2*M)` in `goldbach_zerosieve_o1_plus_condX1_rowspace_receiver`. |
| **Legendre** | **No** | • Verified contiguously through **`N ≤ 434`**; unconditional all-stage `scanFits n 2` (`∀ n ≥ 2`), zero-enumeration Stage-3/4/5 Tail 9.8 dispersion (`n ≥ 6`), pure-`ℚ` Row-Space Dual, Stage-3 `c = 11` exact equality.<br>• **NEW `v3.58.0` (`Goldbach/Research/LegendreWaveSurvival/`, `10` pure-discrete modules, `850`L, `102` decls):** Unconditional all-stage **`J_h(W) ≥ 4h + 1`** & **`J_h^□(W) ≥ 4h + 1`** (`∀ n ≥ 3, h ≥ 1`, `first_four_bound`), exact `W → qW` promotion energy drop (`promoted_cost_drop`), & Exact Species cofactor rank/backfill locks (`paid_pure_two`, `paid_birth_cut`). | • `#172` Handoff route: `∀ j, 1 ≤ j → j < q²W - 2q + 2 → ¬ waveIsDead A δ j`.<br>• Kurama route (`kurama_remaining_after_five`): `Tail99BlockPureFloor 3 ∧ StageFourFloor ∧ StageFiveFloor ∧ ∀ n ≥ 6, ASliceDispersionBudget n`. |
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

## 3. Verified Peg Board Scoreboard — `45 / 45` Unclaimed `FormalConjectures` Closures

Every entry below matches its verbatim upstream `FormalConjectures` statement, compiles with `-D warningAsError=true` and `leanchecker`, and depends exclusively on `{propext, Classical.choice, Quot.sound}`. All Sprints `#1–#6` additions (`#12–#45`) live cleanly inside dedicated **`AdditionalProofs/`** subfolders so they do not clutter the core EFT kernel (`#1–#11` stay in `PegBoard/` + `ColtonClosure/` with zero broken imports).

| Points | Upstream Target | Result Formalized in Lean 4.36 | Module Location |
|---:|---|---|---|
| `#1` | Erdős `#1141` | Elementary zero-PNT Mertens' Third Theorem lower bound | `RiemannHypothesis/Research/PegBoard/Erdos1141MertensThird.lean` |
| `#2` | OEIS `A111291` | Asymptotic Colton's Conjecture via `#068` disjoint GPF cores | `RiemannHypothesis/Research/PegBoard/Oeis111291ColtonAsymptoticAndTail.lean` |
| `#3` | Erdős `#413` | Greatest `Ω`-barrier `< 10⁵` (`99,840`, pure `ℕ`) | `Goldbach/Research/PegBoard/Erdos413BigOmegaBarrier100k.lean` |
| `#4` | OEIS `A111291` | **Colton's Conjecture `∀ n : ℕ`** (`0` PNT, Wheel-2310 + 3-channel GPF, `26` mods) | `RiemannHypothesis/Research/ColtonClosure/ColtonMonotonePrefixAndCapstone.lean` |
| `#5` | Erdős `#942` | Legendre-shell powerful-number `limsup = ⊤` (`0` PNT, `PARK-01`) | `RiemannHypothesis/Research/PegBoard/Erdos942LegendreShellLimsup.lean` |
| `#6–#9` | Erdős `#939` | Infinite `r`-powerful families (`r ≥ 6`, `7`, `8`) & refutation of finiteness (`ℕ`) | `Goldbach/Research/PegBoard/Erdos939PowerfulSumsAllRGe6.lean` |
| `#10` | Erdős `#961` | Sylvester–Schur theorem for every `k > 0` (K-orial divisibility, `ℕ`) + Wheel-2310 `f(k) ≤ ⌊k/3⌋+1` | `Goldbach/Research/PegBoard/Erdos961SylvesterSchurKorial.lean` |
| `#11` | Erdős `#939` | Infinitely many cubic-powerful triples (`ℕ`) | `Goldbach/Research/PegBoard/Erdos939CubicPowerfulTriples.lean` |
| `#12` | Wikipedia · Mersenne | Rotkiewicz: infinitely many squarefree Mersenne `⇒` non-Wieferich primes (`ℕ`) | `Goldbach/Research/AdditionalProofs/PegBoard12_MersenneRotkiewicz.lean` |
| `#13` | Wikipedia · Agoh–Giuga | Every strong Giuga number has `≥ 9` distinct prime factors (`ℕ`) | `Goldbach/Research/AdditionalProofs/PegBoard13_AgohGiugaNinePrimes.lean` |
| `#14` | Wikipedia · Rowland | Every Rowland step `a(n) - a(n-1)` is `1` or prime (`ℕ`) | `Goldbach/Research/AdditionalProofs/PegBoard14_RowlandPrimeDiff.lean` |
| `#15` | Wikipedia · Eswarathasan–Levine | `p ∣ num(H_{p-1}), num(H_{p²-p}), num(H_{p²-1})` via `#010` wave pairing (`ℕ`/`ℚ`) | `Goldbach/Research/AdditionalProofs/PegBoard15_EswarathasanLevineWavePairing.lean` |
| `#16–#18` | Erdős `#292` | Egyptian-fraction non-representables (`1`, `12`, `0` lower-bound theorems, `ℕ`/`ℚ`) | `Goldbach/Research/AdditionalProofs/PegBoard16_17_18_Erdos292EgyptianFractions.lean` |
| `#19` | Erdős `#318` (single even) | Adding a single even integer to the odds breaks property `P₁` | `RiemannHypothesis/Research/AdditionalProofs/PegBoard19_Erdos318SingleEven.lean` |
| `#20` | Erdős `#436` (even-three) | `Λ(3, 2m) = 2` for every even `m` | `RiemannHypothesis/Research/AdditionalProofs/PegBoard20_Erdos436EvenThree.lean` |
| `#21` | Erdős `#1189` | Simpson covering-system lower bound (`ℕ`/`ℚ`) | `Goldbach/Research/AdditionalProofs/PegBoard21_Erdos1189SimpsonCovering.lean` |
| `#22` | Erdős `#150` | Seymour minimal-cut lower bound for graph subdivisions (`ℕ`) | `Goldbach/Research/AdditionalProofs/PegBoard22_Erdos150SeymourCuts.lean` |
| `#23` | Erdős `#554` | Bondy–Erdős multicolor odd-cycle Ramsey lower bound (`ℕ`) | `Goldbach/Research/AdditionalProofs/PegBoard23_Erdos554OddCycleRamsey.lean` |
| `#24` | Erdős `#602` | Bernstein lemma: countable infinite families admit Property B (`ℕ`) | `Goldbach/Research/AdditionalProofs/PegBoard24_Erdos602CountablePropertyB.lean` |
| `#25–#26` | Erdős `#151` | Clique-transversal bounds for triangle-free & general graphs (`ℕ`) | `Goldbach/Research/AdditionalProofs/PegBoard25_Erdos151CliqueTransversal.lean` |
| `#27` | Erdős `#669` | Orchard problem `k = 2` parabola `(i, i²)` lower bound (`ℝ`) | `RiemannHypothesis/Research/AdditionalProofs/PegBoard26_Erdos669OrchardKTwo.lean` |
| `#28` | Erdős `#291` (Part II) | Infinitely many `n` with `gcd(a_n, b_n) > 1` for harmonic `H_n = a_n/b_n` (`ℕ`) | `Goldbach/Research/AdditionalProofs/PegBoard28_Erdos291HarmonicGcd.lean` |
| `#29` | Erdős `#1048` | Lemniscate `{z : |zⁿ - rⁿ| < 1}` diameter bound `2` is sharp (`ℂ`) | `RiemannHypothesis/Research/AdditionalProofs/PegBoard29_Erdos1048LemniscateDiam.lean` |
| `#30–#31` | Erdős `#1182` | Chvátal tree-clique Ramsey `R(T_n, K_m) = (n-1)(m-1) + 1` (`ℕ`) | `Goldbach/Research/AdditionalProofs/PegBoard30_31_Erdos1182ChvatalRamsey.lean` |
| `#32` | Erdős `#23` | Balanced `C₅` blow-up on `5n` vertices needs `≥ n²` deletions for bipartiteness (`ℕ`) | `Goldbach/Research/AdditionalProofs/PegBoard32_Erdos23BlowupTight.lean` |
| `#33` | Erdős `#1084` | 6-sector kissing upper bound for planar unit-distance graphs (`ℝ`) | `RiemannHypothesis/Research/AdditionalProofs/PegBoard33_Erdos1084UnitDistUpper.lean` |
| `#34` | Erdős `#1008` | Folkman `K_{n,n²}` construction & `C₄` cherry double-counting (`ℕ`) | `Goldbach/Research/AdditionalProofs/PegBoard34_Erdos1008Folkman.lean` |
| `#35, #37` | Erdős `#629` | ERT80 bridge `m(k) ≤ n(k) ≤ 2m(k)` & exact threshold `n(2) = 6` (`ℕ`) | `Goldbach/Research/AdditionalProofs/PegBoard35_37_Erdos629PropertyBAndNTwo.lean` |
| `#36` | Erdős `#629` | ERT80 `2^{k-1} < n(k) < k² 2^{k+2}` in `100%` pure `ℕ` (zero logs) | `Goldbach/Research/AdditionalProofs/PegBoard36_Erdos629ERTBounds.lean` |
| `#38` | Erdős `#318` (Part I) | Positive-density set `{Odd} ∪ {2}` (`δ = 1/2`) fails property `P₁` (`ℝ`) | `RiemannHypothesis/Research/AdditionalProofs/PegBoard38_Erdos318PartOne.lean` |
| `#39` | Erdős `#1022` | 3-layer 2-degenerate `t`-uniform hypergraph proves `c_t < 2` (`ℝ`) | `RiemannHypothesis/Research/AdditionalProofs/PegBoard39_Erdos1022SparsePropertyB.lean` |
| `#40–#41` | OEIS `A228304` | Lucas anti-triangular Hankel determinants `det A(p), det C(p) mod p` (`ℕ`/`ℤ`) | `Goldbach/Research/AdditionalProofs/PegBoard40_41_OeisA228304HankelDet.lean` |
| `#42` | OEIS `A226163` | Zhi-Wei Sun factorial-shift Legendre `det(M) = 0 ↔ p_n ≡ 3 (mod 4)` (`ℤ[X]`) | `RiemannHypothesis/Research/AdditionalProofs/PegBoard42_OeisA226163LegendreDet.lean` |
| `#43–#44` | OEIS `A206911` | Harmonic/log joint ranking steps `∈ {2, 3}` & ratio `∈ (3.5, 3.6)` (`ℝ`) | `RiemannHypothesis/Research/AdditionalProofs/PegBoard43_44_OeisA206911HarmonicRanking.lean` |
| `#45` | Erdős `#138` | **Van der Waerden's Theorem** (`∀ r k : ℕ`, `100%` pure `ℕ`) | `Goldbach/Research/AdditionalProofs/PegBoard45_Erdos138VanDerWaerden.lean` |

*Unscored partial kept in `research/` (NOT promoted to `AdditionalProofs/`):* Erdős `#405` (`(p-1)! + a^{p-1} = p^k`, conditional on Baker/Yu 2-adic bound).

---

## 4. Maintenance Rule (`v3.58+`)

Keep this scoreboard crisp (`< 12 KB`). Archive detailed per-release build logs and stepping stones under `Tracking/Archive/`.

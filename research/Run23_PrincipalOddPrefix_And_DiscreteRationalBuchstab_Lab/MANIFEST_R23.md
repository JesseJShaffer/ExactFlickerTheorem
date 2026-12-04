# Run 23 reproduction manifest

The [probe](probe_r23_principal_odd_prefix_discrete_buchstab.py) generates the [receipt](receipt_r23_principal_odd_prefix_discrete_buchstab.json) and [findings](findings_r23_principal_odd_prefix_discrete_buchstab.md). These three artifacts and this manifest are the complete Run 23 workbench.

## Reproduction

Run from the ExactFlickerTheorem root with Python 3.12.3 and NumPy 2.5.4. The producer reuses the local read-only Run 18–22 implementations. It checks six Lean source blobs at the pinned commit `971b2f96fe67ce58cfeb149c79ec7396445279a7` and the three named sealed numerical archives.

```bash
cd /home/nothideokuze/NewMagik/ExactFlickerTheorem
lab=research/Run23_PrincipalOddPrefix_And_DiscreteRationalBuchstab_Lab
py=/home/nothideokuze/VirtualFiles/venv/bin/python3
for trial in 1 2; do
  OPENBLAS_NUM_THREADS=1 /usr/bin/time -f '%e seconds, %M KiB' "$py" -B "$lab/probe_r23_principal_odd_prefix_discrete_buchstab.py" || exit 1
  sha256sum "$lab/receipt_r23_principal_odd_prefix_discrete_buchstab.json" "$lab/findings_r23_principal_odd_prefix_discrete_buchstab.md"
done
"$py" -B Tracking/Build_Audits/audit_nff_research_lab.py "$lab/" --mode eft --json
```

## Receipt guide

The two fresh sequential runs of the final producer gave the following measurements. Each emitted an identical 1,427,671-byte numerical receipt and identical Markdown findings.

| Execution | Wall seconds | Peak resident KiB |
|---|---:|---:|
| 1 | 76.37 | 1,280,084 |
| 2 | 78.79 | 1,280,004 |

| Object | SHA-256 |
|---|---|
| Canonical results | `d5803d7919a4ed85cb28e2291f0a618e99af7471667df0611f1c76b88d48dc21` |
| Full receipt with final newline | `dafb2a62e4e2c58555bbb991df6b5f48207508c0159e094a2b13dfb473ecae21` |
| Run 23 prospective source seal | `115b7ab36ff48aea32c9eadbda2be392cc82f66fe2959d98d32d383648f12200` |
| Replayed Run 22 prospective seal | `43b4c2a628f2a7a9bdb2b4ded311b615d3f6b3002764a85981d48356d5bea16a` |
| Findings | `b0c94108fbeb4052d676e4373f2478b9343d360c4576e487e31d89c98f28c0de` |
| Original producer | `90e620d7f18cee8703e37c732965945872789c31d7e0b6abb571ba113a5fb023` |
| Producer with independent Buchstab audit and scalar prime-rank repair | `8e92cc9cc1f7569ed52fd7b773339655c1ab4747b15a5316b0bb23f964f2ca9a` |

The official EFT research audit passed with zero violations across the one Python producer and one JSON receipt.

### Table columns and arithmetic

- `A_rows` retains both absolute-prefix identities, the full and parity-split interval endpoints, all three odd partitions with two even-donor variants, and both sign-mass credit fractions. All common tails are k/(3U³). A derivative tick has value k/(2⁵⁵V³). Each cost triple is snapped weight, matched pairs, and physical events. Every comparison with 0.10 or 1 uses the exact rational upper endpoint and integer fourth powers. A signed direction reversal on the even μ branch has no effect on its standalone absolute cost.
- The macro/intra-wave rows store six integers: joint cost, gross slow cost, gross fast cost, signed slow contribution, signed fast contribution, and event count. They use the physical lower clip V and retain changes at boundaries in gaps between events. A gross upper budget with one tail is supplied separately. Chart anchors are 900, 3,600 and 5,040 for all four factors. Folded root evaluations and owner-coordinate checks are counted separately. The conductor-three even lift has its own physical row.
- The supplementary owner census exhausts all 52 partitions of five classes on each of 21 charts. The odd and full-with-joint-donor results give an exact search over this finite list of rules. The 900 and 3,600 anchors have the same locked prime alphabet, so their partitions agree. Their wave endpoints differ. `threshold_straddles` counts tick enclosures whose lower and upper ends fall on opposite sides of 0.10. The masks in `A_common_rules` describe partitions that pass every sampled chart. They keep the owner rule fixed while the arithmetic addresses change.
- `A_septics` gives original coefficient intervals and dyadic real brackets. The root columns contain left and right integer numerators over D, multiplicity, and bounds on the monic and original midpoint residuals in units of 1/R. The residual test uses R=2³⁰⁰. Each of the three Run 16B families uses the supplied moment intervals through j=17 inclusive. The earlier counts 99+132+165+198 are archived finite certificates.
- `B_pre` binds the regenerated Run 22 prospective seal, all five model tables and the direct cofactor-based overlap forecast before any W3 target replay or prior numerical receipt is opened. The two rational model centers are finite expressions in prime ranks, prime reciprocal sums and prime products. The pooled values use directed integer enclosures. Exact reduced rational source terms are recoverable with `b23_exact_R1(N,q)` and `b23_exact_rational(N,q)`. Standalone R1 can run entirely with a prime source capped at N. R2's aggregate prime ranks are obtained from earlier cofactor arguments. The global evaluation excludes the first target block from its physical prefix and obtains 274 ranks for the exclusion via distinct integer quotients. The five columns and their chiral bands are decoded in the results schema.
- The factorial control F holds the continuous model amplitude fixed and substitutes the fractional factorial-rung coordinate j+(x−j!)/(j·j!). This is j plus the kernel's factorial mantissa divided by j. Rung transitions and the early prime-rank construction use integer arithmetic. Models R1 and R2 use rational arithmetic without logarithms or Euler's constant. The 52 suggested two-step terms and exact increments are stored in `corrections`.
- `credit.rows` records the ordered cube, repeated-noncube, and distinct-triprime populations (with LPF rails) and all four credited hybrid bounds. The forecast counts the last factor r from its earlier source-rank interval. A cube, a repeated noncube, and a distinct triprime respectively supply zero, one, and two net units. `B_post` provides the independently reconstructed physical source-set multiplicities. `credit.rungs` retains absolute B counts at both endpoints, every source debit and its difference, and exact harmonic comparisons on the complete and clipped factorial intervals.
- The three-part formal polynomial identity, the odd-to-even lift, and least-source decomposition have algebraic proofs over their stated domains. The recorded inequalities and density comparisons have finite domains. Research hypotheses appear in `results.gates`. Program and certificate checks appear separately in `all_checks_ok`.

## Independent controls

1. On an extra m=11 carrier, dense physical-address iteration checked partitions and wave splits for four anchors and for thinned streams skipping multiple boundaries. All 168 checks matched the sparse evaluator. Every additive ruler weight reproduced the independent integer fourth-power floor.
2. Independent scalar ranks verified 1,740 masked queries across two artificial holes and six aggregate prime counts at production endpoints, interior queries and the largest cofactor argument. A prime generator that raises on an out-of-cap request was used to exercise R1 at two different N.
3. A separate physical factorization on the N=14,400 control found all 196 predicted triprimes, with 3 repeated noncubes and 193 squarefree triples. An independent memoized rough-prefix recursion recovered B₄₀₂(161604²)=2,424,057,693.
4. Independent rational evaluation at all 231 Jensen midpoint brackets checked the 2⁻³⁰⁰ criterion on the original polynomials. The five classical controls include sparse, integer-root, seven-irrational-real-root and repeated-root cases.


## Pinned inputs

| Project-relative source | Full input SHA-256 | Archived results SHA-256 |
|---|---|---|
| `Goldbach/Research/PairedContinuation/GCircuitDiodeAndRationalWeierstrassBridge.lean` | `bf7672d35ec70af4b68a49cd89bce79ed3d171d52e4c4acbbf5f28a49bc537e6` |  |
| `LegendreClosure/LegendreSingleSquareShellCapstone.lean` | `28a321edff2092568b0d4ab9cd83b94eaee5aa86061949dde499d9905eaef81c` |  |
| `LegendreClosure/LegendreWaveSumAndPvenFreeWindow.lean` | `d755afe67dc9cc49b3724bec8586f28045e55800e91c52cf2bc944e2591273dc` |  |
| `LimitsAndBounds/LPFownershipRules.lean` | `647ca2aa7896477ea2f86e6d1c37e27b3f9e02d7d49adf21116db45217c50caf` |  |
| `RiemannHypothesis/Research/LemniscateSpineUnificationAndPrimeOuterVoidBridge.lean` | `e528df06629fe7314de802caefedced62704b4bff40a113cda5a38d87676316b` |  |
| `Topologies/Domains/PvenDomains.lean` | `7d882195ce5149306684f750aa79c2404799015e65dbebca05a9300ce997d941` |  |
| `research/Run16B_C2Flexp_ScaleInvRMHB_DiscreteFrontier_Lab/receipt_r16b_c2flexp_scaleinv_rmhb_discrete.json` | `6e456d5222dc70a2b6c80e46ddd2434565b2099c16cb84c13080b82ceb1f8add` | `1f6a81d3559888928a8f6856a6be27afef4b0f65a37a85939e95498324fff4c0` |
| `research/Run21_RH_GRH_OptimalHorizon_And_Legendre_HeadAligned_Lab/receipt_r21_rh_horizon_legendre_head_aligned.json` | `654f4643cf4679d1fc2ba8d7929e09b3031b8879c2a491683b89660fe9e1442e` | `1c3397ce5796939a960a59b4c26cd77dc2895b9698d4b2508e9177d1e57a1eaf` |
| `research/Run22_WeightedPrefixImbalance_FullCyclotomic_Buchstab_Lab/receipt_r22_weighted_prefix_imbalance_buchstab.json` | `d1f1116f9922e1f38ccc8e6c7ca9a6315517114c55044d8f621753a89b6c2598` | `97c925df297551d4f8d6d5469b5bbe71f51cc60c6932798bd0b592ff9060d9dc` |

## Interpreting the finite partition search

In the common-mask census, 31 is the union of all five odd owner classes. It is the only common full-support rule at the 0.10 threshold when all seven frontiers and three anchors are required. Restricting to anchor 900 at all seven frontiers, or to all three anchors for m≥32, admits a second common rule: locked = 2 and the joint remainder = 29. In the exceptional m=24, A=5,040 chart, Split 1 gives 0.10181703 for the odd channel including the tail, 0.11636881 after the joint even donor, and 0.04404256 for the tail contribution itself. Pooling the five odd owners before adding the independent even donor gives 0.06786920. All 1,092 threshold classifications have unambiguous tick enclosures.

Both the locked-versus-rough split and the three-bucket prime/large-semiprime split clear the unit budget on all 21 full-support charts, including when the corresponding split is applied to the even donor. The stricter 0.10 target differentiates them. All 63 twisted character/anchor/frontier combinations clear 0.10 even after separately charging the gross macro and fast component of each layer. These comparisons identify candidates for a uniform estimate. They do not establish a rate on untested frontiers.

For the δ=0.30 Legendre certificate the proved finite implication is P(N)≥T(N)−U₁₇(N)+C(N), where U₁₇ bounds all source incidences and C(N) is the net overlap counted independently using earlier prime cofactors. At N=161,604, T=29,977, U₁₇=32,777 and C=3,770, giving a lower bound of 970 prime addresses. The subsequent physical count is 13,463. The minimum bound of 141 occurs elsewhere on the grid; the worst ratio occurs at N=161,604.

The minimum δ=0.30 credited margin of 141 occurs at N=4,055. At full alignment, the prospective credit recovers the exact prime counts in all 388 shells. The five centering models predict the labelled incidence count D rather than the cardinality of the strike union. Their whole-shell predicted centers strictly exceeded D on 330 (M), 172 (B), 388 (R1), 388 (R2) and 351 (F) shells. All 52 extra-prong candidate lists for the proposed R2 double sum were empty. At z=402 the chosen interpolated factorial ruler gives F(z²)/F(z)≈1.531262 and F(z³)/F(z)≈2.021398. The R1 endpoint u_rat(z) lies near 2.991771 at the high end. Agreement of an endpoint coordinate with 3 was insufficient for accurate incidence centering.

Independent receipt validation recomputed both SHA-256 seals, each of the 1,092 partition threshold comparisons over the 21 charts, all 231 original-box sign changes and midpoint residuals, per-shell overlap arithmetic and all 64 absolute rung endpoint identities. The producer syntax has no exponentiation operators, imaginary literals, or calls to exponentiation or complex constructors.

## Post-run audit of the reformulated Buchstab counts

Run 23 uses the two rational proposals `ratBuch_V` (R1) and `ratBuch_exactPi` (R2) to predict the number of **labelled source incidences**. Their common reference is the exact difference of rough-cofactor counts at the two physical endpoints for each source. B uses continuous Buchstab. F uses that same continuous amplitude with the interpolated factorial ruler. The absolute least-source Buchstab recurrence also ran in B2 at both endpoints of 32 shells. The scalar R1 and R2 helpers evaluate exact fractions. The published pooled R1/R2 calculations used outward integer bounds.

**Reproduced caller bug.** With `N=4000`, `q=67` and a prime list ending at 4000, the earlier standalone R2 helper silently returned 550 for the prime rank of 238805. The exact rank is 21126. This changed the individual prediction from approximately 17.519287 to 0.456102. Supplying only the primes through 67 also truncated the standalone R1 calculation. The repaired helpers complete the required short source prefix and obtain the R2 endpoint rank independently from integer quotients. An explicitly supplied inconsistent rank raises an error. The original batch passed its full short prefix and a separate endpoint rank reader.

Two fresh executions of the repaired production path took 80.37 and 78.53 seconds. Both reproduced the original receipt and findings byte for byte. A separate check using the original polynomial coefficient intervals verified all 231 negative root brackets and midpoint residuals. Recalculation of both rational threshold comparisons agreed on each of the 1,092 owner partitions. The EFT research audit passed on the revised producer and receipt.

**Exact species replay.** Let \(L=N^2\), \(U=(N+1)^2-1\), \(z=\lfloor\sqrt N\rfloor\) and let \(p\) be the first prime above \(z\). For every active prime \(z<q\le N\),

\[
N+1\le(z+1)^2\le p^2,\qquad U<p^4,\qquad \lfloor U/q\rfloor<p^3.
\]

Thus every positive head-clear cofactor in either prefix has at most two prime factors counted with multiplicity. For \(z\le t<p^3\) the exact count is

\[
B_z(t)=1+\pi(t)-\pi(z)+
\sum_{\substack{z<s\le\lfloor\sqrt t\rfloor\\s\ {\rm prime}}}
\bigl[\pi(\lfloor t/s\rfloor)-\pi(s-1)\bigr].
\]

The sum assigns each semiprime to its smaller prime and includes the equal-factor square. Taking the difference at \(t=\lfloor U/q\rfloor\) and \(t=\lfloor L/q\rfloor\) cancels the unit. The square cutoff determines the enumeration. The cubic inequality proves that the enumeration is exhaustive for these cofactors.

| Replay | Result |
|---|---:|
| Individual source rows compared with the sealed incidence values | 1,507,141 of 1,507,141 equal |
| Labelled prime, prime-square, and distinct-semiprime cofactors | 1,483,410 + 2,278 + 570,234 = 2,055,922 |
| R1/R2 band sums independently enclosed at 112 fractional bits inside the published intervals | 6,208 of 6,208 |
| Shells with R1 strictly above the exact debit | 388 of 388 |
| Shells with R2 strictly above the exact debit | 388 of 388 |

At \(N=161604\), the replay gives \(14626+6+5652=20284\) labelled incidences. The physical shell has 13463 primes after head exclusion and overlap accounting. The exact counting identity applies to every shell with the stated source conditions. A positive prime count in every shell would require a further inequality.

**Second-step positive control.** All 52 sampled rows crossing \(x>z^3\) had an empty candidate list for the proposed double harmonic. Running the same production `models23` on the additional shell \(N=10200\) gives \(z=100, q=101, x=1030099\) and upper limit 103. The eligible primes are 101 and 103, so the harmonic is \(1/10403\) and the exact R2 increment is \(1646545200/1082328109597\). This shell lies outside the 388-shell table. The positive control concerns the harmonic model, while the cofactor debit uses physical semiprime placements.

Replay the sealed-grid audit from the EFT root with the variables in the reproduction block above.

```bash
"$py" -B "$lab/probe_r23_principal_odd_prefix_discrete_buchstab.py" --audit-buchstab
```

To reproduce the separate positive control with the same batch routine, run this from the EFT root. The temporary block override exists only inside its Python process.

```python
# Run with the project Python and -B.
import runpy
from pathlib import Path
from unittest.mock import patch

module = runpy.run_path(str(next(Path("research").glob("Run23_Principal*/probe*.py"))))
r22 = module["r22"]
with patch.object(r22.r21, "_L21_B", ((10200, 10200),)):
    rows, sources, pre = r22.prospective()
models = module["models23"](rows, sources, pre)
print(next(row for row in models["corrections"] if row[:2] == [10200, 101]))
```

## Kernel review for the next run

The Run 23 receipt pins `971b2f9`. The checkout at `d7b3192` has eight further Lean bridge files in the working tree and revisions to the master capstone and axiom audit. I compiled the eight sources and the revised capstone sequentially with Lean 4.36.0 in a temporary build directory against the project's installed dependencies. All 198 added axiom queries returned successfully. I also ran the full list of 1,847 queries with the newly compiled modules on the import path. The only reported axioms were `propext`, `Classical.choice` and `Quot.sound`.

### Legendre and exact Buchstab placement

For \(N\ge2\), put \(z=\lfloor\sqrt N\rfloor\). For \(z<q\le N\), put \(l=\lfloor N^2/q\rfloor\), \(r=\lfloor ((N+1)^2-1)/q\rfloor\), and let \(\pi\) count primes through an inclusive endpoint. The following statement type-checked for all such integers, including the prime sources used by the lab.

\[
  |\mathrm{cofactorClearSet}(N,z,q)|=
  [\pi(r)-\pi(l)] + [S_z(r)-S_z(l)],\qquad
  S_z(t)=\sum_{\substack{z<a\le\lfloor\sqrt t\rfloor\\a\ \mathrm{prime}}}
           [\pi(\lfloor t/a\rfloor)-\pi(a)+1].
\]

The canonical semiprime library already supplies \(S_z(t)\). The \(+1\) includes \(a^2\) at its first address. The shell bound gives \(r<(z+1)^3\) directly, so the earlier subcubic factorization theorem is sufficient at every source. The local proof splits the actual clipped cofactor set into two disjoint sets and evaluates each by subtracting endpoint ranks. [Cutoff semiprime and LPF counts](../../LimitsAndBounds/UniversalExactSpeciesDensities.lean) · [Subcubic factorization](../../Goldbach/Research/OffsetTimingReciprocalWave.lean) · [Physical cofactor intervals, fourth-power bound, and exact debit](../../Goldbach/Research/PairedContinuation/LegendreHeadAlignedPulseAndPhaseFreeWideBridge.lean)

The credited prime-existence implication also type-checked. At full head alignment and \(z\le N^2\), let \(T\) count head survivors, let \(D\) count source incidences, and let \(X=\sum_{m\text{ surviving composite}}(\omega_{\le N}(m)-1)\). Given \(D\le U_{\rm cap}\), \(C\le X\), and \(U_{\rm cap}<T+C\), the shell contains a prime. The phase-free cyclic cofactor cap accepts any positive \(W\) whose prime divisors are at most the head cutoff, including \(17\#\) when that cutoff is at least 17. The fixed-head, fixed-source shell telescope includes the hits on intervening square endpoints. When using the older cellwise species-credit theorem, its hypothesis \(2\le h\) and its physical cutoff \(h\lfloor\sqrt S\rfloor\) matter. Run 23 uses \(\lfloor\sqrt N\rfloor\) itself. A uniform credited margin or an independent mechanism forcing a surviving address is still needed to deduce Legendre. [General cyclic cap and exact identity](../../Goldbach/Research/PairedContinuation/LegendreHeadAlignedPulseAndPhaseFreeWideBridge.lean) · [Earlier cellwise theorem](../../Goldbach/Research/PairedContinuation/Batch23LegendreConstructiveCofactorAndParityFloor.lean)

### Other updates relevant to the next run

| Kernel sources | Usable result and scope |
|---|---|
| Recursive HalfSum and higher-degree bypass | For a monic rational polynomial of degree \(d\ge2\), the constructed list has exactly \(\lfloor d/2\rfloor\) bands. This gives three for a septic and four for an octic. The ring formula uses ordinary powers internally. The recursive natural HalfSum and its cast theorem supply the additive implementation and its comparison. Degree-specific or uniform Jensen root statements need separate sign or root arguments. [HalfSum extraction](../../Goldbach/Research/PairedContinuation/HalfSumAdditiveRootAndCardanoBandBridge.lean) · [Constructed list and evaluation](../../Goldbach/Research/PairedContinuation/HigherDegreeTwoBandPolynomialBypassBridge.lean) |
| KFlexp and real Fuss–Catalan | The centered three-factor ratio is exactly \(1-1/d^2\) for \(d\ge1\), and the all-radius factorial product holds for \(r<M\). The mod-12 file also gives character-reflection identities. The real cubic solver has a convergence and tail theorem under \(27\lvert c\rvert t^2<4\), with a separate repeated-root treatment for the depressed cubic. [KFlexp and Klein four-group](../../Goldbach/Research/PairedContinuation/KFlexpCrossoversAndKlein4Mod12Bridge.lean) · [Real summation solver](../../RiemannHypothesis/Research/RealFussCatalanCubicSummationSolverBridge.lean) |
| Cyclotomic Pven matching and chiral tail reflection | The weighted absolute prefix imbalance bounds the finite signed atom sum and is a lower bound on the cost of every admissible matching. The conductor-three even lift scales the matching majorant by \(1/16\). Its budget includes one tail \(k/(3U^3)\). The actual Möbius doubling signs on odd addresses type-checked below. The full tail estimate for the reflected Catalan wave has explicit anchor, order, and starting-position hypotheses. A uniform estimate for the joint principal prefix remains a separate target. [Abel and even lift](../../RiemannHypothesis/Research/CyclotomicDisjointPvenPairingAndHorizonBridge.lean) · [Catalan tail](../../RiemannHypothesis/Research/ChiralInfiniteTailReflectionAndTailBoundBridge.lean) |
| Split-prime window | For \(D\ge8192\) with squarefree odd part, the window \((D^2,D^6)\) contains more than \(D^2/1600\) primes for which \(-D\) has a square root modulo the prime. Their reciprocal sum exceeds \(1/(18720D^3)\). The quotient-zone inequality additionally needs positivity and divisor bounds on the chosen coefficients, a split-prime doubling bound, and a square lower bound. [Conductor window and quotient hypotheses](../../RiemannHypothesis/Research/AllConductorSplitPrimeWindowAndHarmonicFloorBridge.lean) |

### Checked Lean examples

These are handoff examples. The eight kernel sources and the capstone above supply the project declarations. Each block below was compiled independently, so the Legendre example uses only the discrete imports. In the EFT root, each block may be passed directly to `lake env lean --stdin`.

<details>
<summary>Exact clipped cofactor rank and credited prime-existence implication</summary>

```lean
import Goldbach.Research.PairedContinuation.LegendreHeadAlignedPulseAndPhaseFreeWideBridge
import LimitsAndBounds.UniversalExactSpeciesDensities
import Goldbach.Research.OffsetTimingReciprocalWave

open scoped BigOperators
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreHeadAlignedPulseAndPhaseFreeWideBridge
open ExactFlickerTheorem.LimitsAndBounds.UniversalExactSpeciesDensities
open ExactFlickerTheorem.Topologies.Domains.ExactExponentDomains_PrimeEx (bigOmega)
open ExactFlickerTheorem.Topologies.Domains.NaturalNumbers (isqrtExec)

namespace Run23KernelReview

def piPrefix (H : ℕ) := ((Finset.Icc 2 H).filter Nat.Prime).card
def semiPrefix (H K : ℕ) := ∑ a ∈ (Finset.Icc (K+1) (isqrtExec H)).filter Nat.Prime,
  (piPrefix (H/a) - piPrefix a + 1)
private def counted (H K : ℕ) := (Finset.Icc 2 H).filter (fun n => bigOmega n = 2 ∧ K < n.minFac)
private theorem semiPrefix_eq {H : ℕ} (hH : 2 ≤ H) (K : ℕ) :
    (counted H K).card = semiPrefix H K :=
  (cutoff_bounded_semiprime_and_lpf_rail_counts (K := K) hH Nat.prime_two).1

private theorem clipped_count (P : ℕ → Prop) [DecidablePred P] {l r : ℕ}
    (hl : 2 ≤ l) (hlr : l ≤ r) :
    ((Finset.Ioc l r).filter P).card =
      ((Finset.Icc 2 r).filter P).card - ((Finset.Icc 2 l).filter P).card := by
  let A := fun t => (Finset.Icc 2 t).filter P
  have hsub : A l ⊆ A r := by
    intro n hn
    obtain ⟨h,hk⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp h).1, le_trans (Finset.mem_Icc.mp h).2 hlr⟩,hk⟩
  have hset : (Finset.Ioc l r).filter P =
      A r \ A l := by
    ext n
    simp only [A, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_Ioc, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨ha,hb⟩,hc⟩
      exact ⟨⟨⟨le_trans hl ha.le,hb⟩,hc⟩,fun h => (Nat.not_le_of_lt ha) h.1.2⟩
    · rintro ⟨⟨⟨h2,hb⟩,hc⟩,hn⟩
      exact ⟨⟨lt_of_not_ge (fun ha => hn ⟨⟨h2,ha⟩,hc⟩),hb⟩,hc⟩
  rw [hset, Finset.card_sdiff_of_subset hsub]

private theorem clippedSemi {l r : ℕ} (hl : 2 ≤ l) (hlr : l ≤ r) (K : ℕ) :
    ((Finset.Ioc l r).filter (fun n => bigOmega n = 2 ∧ K < n.minFac)).card =
      semiPrefix r K - semiPrefix l K := by
  rw [clipped_count _ hl hlr]
  exact congrArg₂ Nat.sub (semiPrefix_eq (hl.trans hlr) K) (semiPrefix_eq hl K)

theorem prime_of_credited_cap {N z cap credit : ℕ} (hz : z ≤ N*N) (hcap : headAlignedDebit N z z ≤ cap)
    (hcredit : credit ≤ ∑ m ∈ (headSurvivors N z).filter (fun m => ¬ Nat.Prime m), (omegaLe N m - 1))
    (hroom : cap < (headSurvivors N z).card + credit) :
    ∃ p ∈ shellIoc N, Nat.Prime p := by
  have hid := legendre_fullHeadAligned_exact_identity hz
  have h : 0 < (shellPrimes N).card := by linarith
  obtain ⟨p,hp⟩ := Finset.card_pos.mp h
  exact ⟨p, Finset.mem_filter.mp hp⟩

open ExactFlickerTheorem.LimitsAndBounds.GPFownershipRules
open ExactFlickerTheorem.Goldbach.Research.OffsetTimingReciprocalWave (subcubic_semiprime_factorization)

-- The two terms use exactly the physical endpoints read by the Run 23 producer.
private theorem fullClippedDebit {N q : ℕ} (hN : 2 ≤ N) (hq : Nat.sqrt N < q) (hqN : q ≤ N) :
    let l := N*N/q
    let r := ((N+1)*(N+1)-1)/q
    (cofactorClearSet N (Nat.sqrt N) q).card =
      ((Finset.Ioc l r).filter Nat.Prime).card + (semiPrefix r (Nat.sqrt N) - semiPrefix l (Nat.sqrt N)) := by
  let l := N*N/q
  let r := ((N+1)*(N+1)-1)/q
  let z := Nat.sqrt N
  change (cofactorClearSet N z q).card = ((Finset.Ioc l r).filter Nat.Prime).card + (semiPrefix r z - semiPrefix l z)
  have hpos : 0 < q := lt_of_le_of_lt (Nat.zero_le _) hq
  have hNl : N ≤ l := (Nat.le_div_iff_mul_le hpos).mpr (Nat.mul_le_mul_left N hqN)
  have hlr : l ≤ r := Nat.div_le_div_right (show N*N ≤ (N+1)*(N+1)-1 by
    exact Nat.le_sub_one_of_lt (by nlinarith))
  have hr : r < (z+1)^3 := (Nat.div_lt_iff_lt_mul hpos).mpr (calc
    (N+1)*(N+1)-1 < (z+1)^4 := succ_sqrt_pow_four_gt_shell_upper N
    _ = (z+1)^3*(z+1) := pow_succ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ hq)
  let A := (Finset.Ioc l r).filter Nat.Prime
  let B := (Finset.Ioc l r).filter (fun n => bigOmega n = 2 ∧ z < n.minFac)
  have hd : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro n hn hm
    have h1 := bigOmega_prime_eq_one (Finset.mem_filter.mp hn).2
    have h2 := (Finset.mem_filter.mp hm).2.1
    linarith
  have sets : cofactorClearSet N z q = A ∪ B := by
    ext n
    change n ∈ (Finset.Ioc l r).filter (headClearPred z) ↔ n ∈ A ∪ B
    constructor
    · intro hn
      obtain ⟨hwin,hclear⟩ := Finset.mem_filter.mp hn
      by_cases hpr : Nat.Prime n
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hwin,hpr⟩)
      have h2 : 2 ≤ n := le_trans (le_trans hN hNl) (Finset.mem_Ioc.mp hwin).1.le
      have hmin : z < n.minFac := lt_of_not_ge (fun hx => hclear _ (Nat.minFac_prime (by linarith)) hx (Nat.minFac_dvd n))
      obtain ⟨a,b,ha,hb,_,_,hab,_⟩ := subcubic_semiprime_factorization h2 hmin (Finset.mem_Ioc.mp hwin).2 hr hpr
      have hΩ : bigOmega n = 2 := by rw [hab,bigOmega_mul_prime_gpf ha hb.pos,bigOmega_prime_eq_one hb]
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwin,hΩ,hmin⟩)
    · intro hn
      rcases Finset.mem_union.mp hn with ha | hb
      · obtain ⟨hwin,hpr⟩ := Finset.mem_filter.mp ha
        refine Finset.mem_filter.mpr ⟨hwin, fun p hp hpz hpn => ?_⟩
        have heq := (Nat.prime_dvd_prime_iff_eq hp hpr).mp hpn
        exact (Nat.not_le_of_lt (Finset.mem_Ioc.mp hwin).1) (heq ▸ hpz.trans ((Nat.sqrt_le_self N).trans hNl))
      · obtain ⟨hwin,_,hmin⟩ := Finset.mem_filter.mp hb
        exact Finset.mem_filter.mpr ⟨hwin, fun p hp hpz hpn => (Nat.not_le_of_lt hmin) ((Nat.minFac_le_of_dvd hp.two_le hpn).trans hpz)⟩
  rw [sets, Finset.card_union_of_disjoint hd]
  exact congrArg (A.card + ·) (clippedSemi (le_trans hN hNl) hlr z)

theorem full_clipped_rank_debit {N q : ℕ} (hN : 2 ≤ N) (hq : Nat.sqrt N < q) (hqN : q ≤ N) :
    let l := N*N/q
    let r := ((N+1)*(N+1)-1)/q
    (cofactorClearSet N (Nat.sqrt N) q).card =
      (piPrefix r - piPrefix l) + (semiPrefix r (Nat.sqrt N) - semiPrefix l (Nat.sqrt N)) := by
  have hNl : N ≤ N*N/q := (Nat.le_div_iff_mul_le (lt_of_le_of_lt (Nat.zero_le _) hq)).mpr (Nat.mul_le_mul_left N hqN)
  have hlr : N*N/q ≤ ((N+1)*(N+1)-1)/q :=
    Nat.div_le_div_right (Nat.le_sub_one_of_lt (by nlinarith))
  exact (fullClippedDebit hN hq hqN).trans (congrArg (fun a => a + _) (clipped_count Nat.Prime (hN.trans hNl) hlr))

#print axioms full_clipped_rank_debit
#print axioms prime_of_credited_cap

end Run23KernelReview
```

</details>

<details>
<summary>Möbius and conductor-three doubling on odd physical addresses</summary>

```lean
import RiemannHypothesis.Research.CyclotomicDisjointPvenPairingAndHorizonBridge
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

namespace Run23KernelReview

open ArithmeticFunction
open ExactFlickerTheorem.RiemannHypothesis.Research.CyclotomicDisjointPvenPairingAndHorizonBridge
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.KFlexpCrossoversAndKlein4Mod12Bridge (chiNeg3Nat)

theorem mobius_odd_double_signs {b : ℕ} (hb : Odd b) :
    moebius (2*b) = -moebius b ∧ moebius (2*b)*chiNeg3Nat (2*b) = moebius b*chiNeg3Nat b := by
  have h : moebius (2*b) = -moebius b := by
    rw [isMultiplicative_moebius.map_mul_of_coprime hb.coprime_two_left, moebius_apply_prime Nat.prime_two, neg_one_mul]
  exact ⟨h, h.symm ▸ (mobius_mul_chiNeg3_two_mul (moebius b) b).1⟩

#print axioms mobius_odd_double_signs

end Run23KernelReview
```

</details>

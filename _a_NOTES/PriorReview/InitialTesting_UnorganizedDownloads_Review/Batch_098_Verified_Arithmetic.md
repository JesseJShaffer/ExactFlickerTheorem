# Batch 098 — Fourth-Order CRT Overlap and Bonferroni Capacity
**2026-10-15 | 5UP-MUR-Space / V69 Tracks C–BC–F | Source-preserving mathematical audit**

## Scope and evidence status
Seven previously verified original owner/cube-depth datasets were rehashed and matched; only S03 was newly checked at source-row level. This is a **fresh finite test** on **11,705 spaced and exhaustive-small even targets up to E=1,500,000**, together with an independent NumPy congruence oracle on **395 targets**. Source originals were not edited. No receiving FiberSpace Lean compilation or proof of Goldbach to infinity occurred.

## Executive result — an independent depth-three capacity certificate
For E even≥6, let z=ceil(E^(1/3)), H=floor(sqrt(E−3)), and Q={q prime:z<q≤H}. The physical **interior** survivor carrier S consists of odd a with z<a≤E/2, b=E−a, and neither endpoint divisible by a prime ≤z. Let T=|S|. For each candidate, count all *proper* divisibility events (left,q) and (right,q), q∈Q. These are **endpoint-labeled incidences**: a q dividing both endpoints contributes two separate hits even when q|E. Write h_−(a),h_+(a)≤2, h=h_−+h_+≤4 and define

\[
I_j(E)=\sum_{a\in S}\binom{h(a)}{j},\qquad j=1,2,3,4.
\]

The **universal depth-four exact identity** and its depth-three lower bound are

\[
\boxed{G(E)=T-I_1+I_2-I_3+I_4},\qquad
\boxed{G(E)\ge L_3(E):=T-I_1+I_2-I_3}.
\]

Because I₄≥0, the condition **L₃(E)>0 implies a Goldbach prime pair**. Each I₁–I₃ is a count of **physical CRT prime-endpoint intersections**, with no prime-pair G inserted into the calculation. The remaining research question is proving L₃>0 uniformly, not repeating that implication. It was positive in all 11,705 new finite targets, with smallest observed value 1.

### Complete elementary proof of the factorial-moment identity
For every candidate a, h is one of 0,1,2,3,4. Its prime-pair indicator is 1 precisely when h=0, so the binomial theorem gives

\[
\mathbf 1_{h=0}=(1-1)^h=1-h+\binom{h}{2}-\binom{h}{3}+\binom{h}{4}.
\]

Summing this equality over S yields the boxed equality. Dropping nonnegative I₄ yields the lower bound. Here I₁=B is the total proper tail incidence. Separating left and right factors gives I₂=D+K, where D=Σ[choose(h_−,2)+choose(h_+,2)] and K=Σh_−h_+. The two-sided contaminated species obey

\[
\boxed{SS=K-I_3+I_4},\qquad G=T-B+D+SS.
\]

The second equality recovers the exact V69 species/owner identity without reclassifying its four species. Both endpoints have at most two *distinct* tail factors since three primes greater than z would have product >z³≥E.

## New infinity result — fourfold correction is genuinely nonzero infinitely often
Let p≥7 be any prime and q the next prime after p. Bertrand’s postulate guarantees p<q<2p. Set E=2pq, and take a=b=pq. Since q<2p and p>4,

\[
2pq<4p^2<p^3\quad\Longrightarrow\quad z=\lceil E^{1/3}\rceil<p.
\]

Also q(2p−q)≥q>3, so q²≤2pq−3 and hence q≤H. Thus both p and q are proper tail prime factors of **each** endpoint pq; the pair survives every small-prime sieve stage. It supplies four endpoint-labeled hits and contributes one to I₄. Since infinitely many p exist, this is an **infinite family with I₄(E)≥1**. The smallest such family example is E=154=77+77, p=7, q=11. Thus the depth-three truncation **cannot be declared exact**; it is an independent lower bound only.

## Independent finite validation
| Measurement | Result |
|---|---:|
| Fresh unique even targets (all E=6..12,000, then intervals and large examples to 1.5m) | 11,705 |
| Fresh small-sieve surviving candidate-pair instances examined | 41,500,263 |
| Explicit primary algebra/inequality checks | 140,460 |
| Independent physical congruence reconstruction targets | 395 |
| Independently checked moment/phase fields | 7,175 |
| Original S03 target fields matched | 24,603 |
| Earlier Batch097 derived-ledger cells matched | 50,712 |
| Independent exact-Fraction targets | 249 |
| Tested finite p,nextprime(p) families | 92 |
| Source file SHA256 custody matches | 7 of 7 |
| Unexpected failures | **0** |

**Audit instrumentation:** 140,460+7,175+24,603+50,712 = **222,950 explicitly counted assertion comparisons**. The 41,500,263 survivor-candidate iterations are *not* added to this assertion count. This prevents conflating arithmetic work with proof independent checks.

### Selected physical interior ledger
| E | T | B | D | K | I₂ | I₃ | I₄ | G | L₃ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|154|8|5|2|4|6|4|1|6|5|
|182|9|8|2|5|7|4|1|5|4|
|99,330|4,627|3,698|822|716|1,538|322|21|2,166|2,145|
|100,000|1,714|1,363|310|252|562|111|6|808|802|
|200,000|3,177|2,634|536|545|1,081|218|11|1,417|1,406|
|500,000|6,898|5,763|1,167|1,194|2,361|470|23|3,049|3,026|
|1,000,000|12,837|11,224|2,177|2,538|4,715|974|44|5,398|5,354|
|1,500,000|35,107|29,779|5,866|6,298|12,164|2,449|116|15,159|15,043|

As the table shows, **G−L₃=I₄**, exactly, and I₄ is often nonzero. The finite inference L₃>0 never assumes a Goldbach representation; G is computed separately afterward as an independent check.

## Comparison of three capacity approaches
| Certificate requiring independent positivity | Finite passes / 11,705 | Status |
|---|---:|---|
| Third-order Bonferroni L₃=T−I₁+I₂−I₃ | 11,705 | Universal implication, finite hypothesis |
| Prime-indexed absolute-phase A+D>Σ|ε_q| | 11,705 | Universal implication, finite hypothesis |
| Prime-indexed second-moment A+D>√(mV) | 11,705 | Universal implication, finite hypothesis |
| One-sided phase A+D>Σ max(ε_q,0) | 11,705 | Universal implication, finite hypothesis |
| Candidate-index variance A+D>√(TW) | 106 | Universal implication, usually weak |

For m=|Q|, ε_q=B_q−2T/q and V=Σ ε_q², standard Cauchy–Schwarz always gives **Σ|ε_q|≤√(mV)**. Thus the prime-indexed L2 certificate is never *stronger* than the L1 certificate on measured phases; its potential advantage is only if a useful independent bound on V can be proved.

An alternative candidate-index variance sets μ=2Σ_q 1/q and h(a) as above:

\[
W=\sum_{a\in S}(h(a)-\mu)^2
=B+2(D+K)-2\mu B+\mu^2T.
\]

This uses only direct CRT intersection populations and yields a Cauchy sufficient condition A+D>√(TW), but it holds for only **106** of the 11,705 sampled targets. The data suggest not replacing prime-index variance with this particular candidate-index bound.

**Correlation warning.** The identity (Σ_q ε_q)²=V+2Σ_{q<r} ε_qε_r is exact, but ε_qε_r is a double sum over *two potentially different candidate locations*. It cannot be recovered solely from same-candidate CRT intersection counts. Any proposed covariance bound must preserve that distinction.

## Lean handoff — theorem hierarchy (schematic, uncompiled)
```lean
-- Types are illustrative. Implement in Finset ℕ, ℤ, and ℚ.
-- Tail events are tagged (endpoint side, prime): same q on both sides is two hits.
def endpointProperTailHit (E a q side : ℕ) : Prop :=
  Nat.Prime q ∧ cubeCeil E < q ∧ q ≤ Nat.sqrt (E-3) ∧
  q ∣ endpoint E a side ∧ q < endpoint E a side

def factorialMoment (E j : ℕ) : ℕ :=
  ∑ a ∈ interiorSurvivors E, Nat.choose (tailHitCount E a) j

-- In a formal proof, use signed ℤ (not truncated Nat subtraction).
theorem exact_depth_four (E : ℕ) (hE : Even E) (h6 : 6 ≤ E) :
    (goldbachInteriorCount E : ℤ) =
      (interiorSurvivors E).card - (factorialMoment E 1) +
      (factorialMoment E 2) - (factorialMoment E 3) +
      (factorialMoment E 4) := by
  ...

theorem depth_three_positive_implies_goldbach (E : ℕ)
    (hE : Even E) (h6 : 6 ≤ E)
    (hcap : 0 < (interiorSurvivors E).card -
      (factorialMoment E 1) + (factorialMoment E 2) -
      (factorialMoment E 3)) :
    0 < goldbachInteriorCount E := by
  ...
```
**Compiler status:** Illustrative theorem shapes only. `...` indicates missing implementation; no Lean compile was run. Handle ℤ casts explicitly and use correct endpoint tagging.

## Forward theorem objectives
For Track BC, seek a uniform **physical CRT prefix estimate** ensuring T−I₁+I₂−I₃>0. For Track C, formalize endpoint-tagged events and the exact depth-four species/moment bridge. For Track F, compare factorial-moment certificates with the existing phase-variance certificate without assuming stochastic independence of prime phases. Importantly, neither the finite certificate range nor this combinatorial identity resolves Goldbach to infinity.

## Original source registry — custody-verified, originals read-only
| Ref | Original Drive source | Bytes | SHA-256 | New use |
|---|---|---:|---|---|
| S01 | [crt_owner_proxy_by_owner.csv](https://drive.google.com/file/d/1HsXD3wEYRbEpjPWhkecOQXKY7_cJ7eLw/view) | 61,623,892 | `a6b163630961ba0715210b7613c300f20069f553b30c198e85ae11a736721ed8` | custody-verified; not newly row-audited |
| S02 | [crt_owner_proxy_targets.csv](https://drive.google.com/file/d/1JVYpQZS6tf5nsr1rMg2-wDM_OmNCkYPr/view) | 5,010,947 | `76d55d30c42b0ca9b997e1f9f5e53dc5e97829d160270f0cbbb2197ae313a7fa` | custody-verified; not newly row-audited |
| S03 | [cube_depth_capacity_targets.csv](https://drive.google.com/file/d/1X_lgKvaXJM5Xh6CYBgIf4v2HSPsaru7T/view) | 39,262,563 | `51f98f26d904cb91539be02700b4ddf1b8074ecc545dd8d99c3d4b24941bf740` | custody-verified; S03 compared via 24,603 source cells |
| S04 | [cube_depth_summary.csv](https://drive.google.com/file/d/1a_MTQqyKrifQlxFAHptpg-HhnDXSMdI5/view) | 3,636,183 | `82fadcd0694a24f62086448b6eaca1cbca41ea6ee6ee0b8f655bb83c37221f1f` | custody-verified; not newly row-audited |
| S05 | [cube_depth_owner_capacity.csv](https://drive.google.com/file/d/1kD80mPmkOBzbfyT0xe4oU_hBkpoIchas/view) | 39,657,363 | `247b5d4a7a1e0ccca85b0c8ee7c5541ab252f04283220eb2faa8554fb87ec788` | custody-verified; not newly row-audited |
| S06 | [cube_depth_exclusive_coverage.csv](https://drive.google.com/file/d/15WZRhzk4wu904e03xc_RnrEo2nGJ55kf/view) | 9,153,997 | `d11a74ce1938baa6936c0e46f2f62ffe7bfc16853645eaaf9649257f85f0f90e` | custody-verified; not newly row-audited |
| S07 | [cube_depth_capacity_extrema.csv](https://drive.google.com/file/d/1H8-TvOcRIy5n3klk7V445HsEABnRt9Gm/view) | 1,274 | `42f133ddc6d8fd1dc85f9c44739dbfcb2492a109f0738b428d49feaa69efc88e` | custody-verified; not newly row-audited |

## Numbered findings and evidence classifications
Evidence: **S** original source/custody; **M** universal derived lemma (elementary except where Bertrand is invoked explicitly); **F** finite check; **R** pending research or formalization recommendation.

#### PR-098-001 · S
Seven original datasets from the earlier cube-depth and owner-capacity work matched their recorded SHA-256 hashes exactly. **Basis:** S01–S07; local custody rerun.

#### PR-098-002 · S
Only the cube-depth capacity target CSV was newly reconciled at source-field level; custody confirmation alone is not numerical row validation. **Basis:** S03; independent audit.

#### PR-098-003 · S
The cube-depth source uses separate `interior` and `total` carriers; Batch 098 uses exclusively the interior odd half-carrier. **Basis:** S03; domain column.

#### PR-098-004 · S
Batch 097’s 200,000-target CSV is a derived earlier audit used for cross-checking, not an eighth original source. **Basis:** Previous derived ledger.

#### PR-098-005 · M
For even E≥6 define z=ceil(cuberoot(E)), H=floor(sqrt(E−3)), and the prime generators Q={q:z<q≤H}. **Basis:** Cutoff and horizon definitions.

#### PR-098-006 · M
The interior carrier consists of odd z<a≤E/2 and b=E−a, restricted to pairs whose endpoints have no small prime divisor ≤z. **Basis:** S_z(E) construction.

#### PR-098-007 · M
Each survivor endpoint is either prime or has a proper prime factor in Q, by the global H square-root horizon. **Basis:** Least-prime-factor argument.

#### PR-098-008 · M
A survivor endpoint has at most two distinct proper tail-prime factors because the product of three factors each >z exceeds E. **Basis:** (z+1)^3>E.

#### PR-098-009 · M
Tail obstruction events must be indexed by the endpoint as well as by the prime, retaining multiplicity when the same q divides both endpoints. **Basis:** Bilateral incidence semantics.

#### PR-098-010 · M
If h_− and h_+ count distinct proper tail-prime factors on the two endpoints, then 0≤h_−,h_+≤2 and h=h_−+h_+≤4. **Basis:** Cube-depth constraint.

#### PR-098-011 · M
The first incidence factorial moment is I₁=Σ_a h(a)=B. **Basis:** Finite double counting.

#### PR-098-012 · M
The second factorial moment is I₂=Σ_a choose(h(a),2)=D+K, where D is same-endpoint and K is across-endpoint incidence-pair overlap. **Basis:** Binomial expansion.

#### PR-098-013 · M
The third factorial moment is I₃=Σ_a choose(h(a),3). It counts distinct triples of prime-endpoint labeled events. **Basis:** Finite factorial moment.

#### PR-098-014 · M
The fourth factorial moment I₄=Σ_a choose(h(a),4) counts exactly pairs for which both endpoints have two distinct tail prime factors. **Basis:** h≤4.

#### PR-098-015 · M
No factorial intersection moments of order five or above occur on this carrier. **Basis:** Depth-four maximum.

#### PR-098-016 · M
The exact integer identity is G=T−I₁+I₂−I₃+I₄. **Basis:** Binomial alternating-sum identity at h≤4.

#### PR-098-017 · M
Consequently L₃=T−B+I₂−I₃=G−I₄ is an independent, third-order modularly computable lower bound for G. **Basis:** Nonnegative I₄.

#### PR-098-018 · M
A strict inequality L₃(E)>0 is sufficient for a Goldbach representation for the given even E. **Basis:** G≥L₃.

#### PR-098-019 · M
The bilateral species correction equals SS=K−I₃+I₄, reducing the endpoint-incidence identity to G=T−B+D+SS. **Basis:** Four allowed (h_−,h_+) cases.

#### PR-098-020 · F
The smallest tested target with nonzero I₄ is E=154: 77+77 has two tail-prime divisors 7 and 11 on each endpoint. **Basis:** Independent moment census.

#### PR-098-021 · F
At E=182 the 91+91 diagonal supplies I₄=1, while the original cube-depth interior prime-pair count G=5. **Basis:** Direct factorization; source S03.

#### PR-098-022 · M
For each prime p≥7 and the next prime q, Bertrand’s theorem gives p<q<2p and therefore E=2pq supplies an admitted pair pq+pq with four tail incidences. **Basis:** Bertrand; inequalities z<p and q≤H.

#### PR-098-023 · M
Because infinitely many primes p≥7 exist, I₄(E)>0 along infinitely many targets E=2p·nextprime(p). **Basis:** Infinite family construction.

#### PR-098-024 · R
The fourth-order correction cannot be universally set to zero or silently discarded when asserting equality; it may be omitted only from a lower bound. **Basis:** Infinite family of fourfold overlap.

#### PR-098-025 · F
All 11,705 newly sampled targets through E=1,500,000 satisfied the exact depth-four identity and third-order strict positivity. **Basis:** Primary audit.

#### PR-098-026 · F
The fresh primary audit processed 41,500,263 admitted survivor-pair instances and 140,460 labeled consistency checks. **Basis:** Primary JSON.

#### PR-098-027 · F
The minimum sampled integer third-order lower bound is 1, attained at a small target; no negative L₃ was found in this sample. **Basis:** Primary JSON.

#### PR-098-028 · F
The 395-target independent congruence audit reproduced exact moments, species, and selected phase bounds with no mismatches. **Basis:** Independent audit.

#### PR-098-029 · F
The new sampled records match 24,603 original S03 cells and 50,712 earlier derived Batch 097 cells. **Basis:** Independent audit.

#### PR-098-030 · F
Exact rational phase checks passed at 249 selected targets, including the historical small-margin cases. **Basis:** Independent Fraction audit.

#### PR-098-031 · F
The prime-family sufficient conditions were separately checked for 92 initial p,q examples with p≤500. **Basis:** Independent audit.

#### PR-098-032 · M
For q∈Q the exact phase is ε_q=B_q−2T/q, and the compensated absolute-phase bound is A+D−Σ|ε_q|. **Basis:** Batch 097 definitions.

#### PR-098-033 · M
The prime-indexed second-moment Cauchy bound is never stronger than the L1 bound on the same measured phases. **Basis:** Σ|ε|≤sqrt(mΣ ε²).

#### PR-098-034 · M
The one-sided phase certificate A+D>Σ max(ε_q,0) is sufficient because Σ ε_q≤Σ max(ε_q,0). **Basis:** Signed phase algebra.

#### PR-098-035 · F
In the tested 11,705 targets, both the one-sided and L1/L2 certificates remained positive. **Basis:** Primary CSV/JSON.

#### PR-098-036 · F
At E=99,330 all 50 per-prime phase errors are positive, so there is no cross-prime sign cancellation at that target. **Basis:** Primary CSV; Batch 096 comparison.

#### PR-098-037 · M
Let μ=2Σ_{q∈Q}1/q and H(a)=h(a)−μ. Then Σ_a H(a)=B−μT. **Basis:** Centered candidate incidence.

#### PR-098-038 · M
Candidate-side squared error W=Σ_a H(a)² has exact modular formula W=B+2(D+K)−2μB+μ²T. **Basis:** I₂=D+K and Σh²=B+2I₂.

#### PR-098-039 · M
Cauchy gives another sufficient certificate A+D>sqrt(TW), but it is generally weaker than the prime-side phase bound in these finite tests. **Basis:** Candidate-index Cauchy.

#### PR-098-040 · F
The candidate-side variance certificate passed only 106 of 11,705 targets; it is not competitive in this finite experiment. **Basis:** Primary CSV/JSON.

#### PR-098-041 · M
For prime-indexed e_q, (Σ_q e_q)²=V+2Σ_{q<r}e_q e_r, with covariance involving all pairs of physical candidate indices. **Basis:** Exact quadratic expansion.

#### PR-098-042 · M
Same-candidate CRT intersections Σ_a x_q(a)x_r(a) alone do not equal e_q e_r because the latter includes terms from distinct candidates a≠b. **Basis:** Double sum distinction.

#### PR-098-043 · R
A theorem estimating V must control the q-phase sums over a physically truncated carrier, not merely full-period joint residue densities. **Basis:** V69 placement requirement.

#### PR-098-044 · R
For the next Track BC route, bound I₃ from above and compare T−B+I₂ with it; I₄ remains as a safe nonnegative remainder. **Basis:** Bonferroni all-target task.

#### PR-098-045 · R
Alternative next work is a genuine full-prefix estimate on the prime-indexed V, including cross-candidate phase correlations; no such universal bound is provided here. **Basis:** V69 variance task.

#### PR-098-046 · R
The finite rows do not constitute a proof of L₃>0 for all even E, and a failed sufficient condition would not disprove Goldbach. **Basis:** Proof-status discipline.

#### PR-098-047 · R
The standalone C++ and NumPy/Fraction auditors constitute finite computational evidence; no Lean receiving-kernel compile was performed. **Basis:** Audit manifest.


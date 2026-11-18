# Review of the updated R1–R10 implementation through Step 262

**9 November 2026 · ES_Zeros bridge lab · Version 4**

The current lab has 85 Lean source files. The update adds Steps 253–262 and adjusts Steps 251–252. The new species partitions, square-root screening, exponent-separation proofs and block/cofactor quotas substantially implement the mathematical infrastructure in the previous recommendations.

The remaining R9 input is explicit in the source. Step 257 takes the strict species-credit inequality as h_star. Step 259 takes a function h_producer supplying that inequality and all its catalogs and bounds at every residual midpoint. Steps 261–262 similarly take h_block_star in their block receivers. Within the inspected lab, these inputs have no source-wide producer. Accordingly, the recommendation checklist has both completed mathematical components and components whose consumer has been implemented while its required construction remains a separate theorem.

**Source-level status of each recommendation**

| Recommendation | Current mathematical implementation | Further deliverable specified in the previous recommendation |
|---|---|---|
| R1 — Native screened carrier | Steps 255–256 define the square-root-screened radii and upper endpoints, then prove their image and cardinality equality. The screening has the intended mathematical meaning. | The displayed equality is between the two new lab sets. A named equality/adapter to the original Step24 concreteKb, including transport of its native bounds, still needs to be exported. |
| R2 — Exact species balance | Steps 253–256 split the tail into prime squares, distinct-prime products and higher species. The square-root cutoff proves the higher part empty. The exact prime/SQ-1/P-2 balance is present. | The inverse native raw-catalog/factor-to-radius correspondence requested for concreteHbc and the same-source BC15 adapter remain to be supplied if those existing native catalog bounds are to be consumed directly. |
| R3 — Catalog credit | Steps 255–256 prove the exact retained/rejected partition for any finite catalog H. Step 257 uses this partition correctly to cover the actual species tails. | Supply the actual raw catalogs, canonical rejection counts and any native BC16 source exchange used in their estimates. The generic split itself accepts an arbitrary H. |
| R4 — Exponent separation and localization | Both the Li–Liu and Wu exponent separations above the square-root cutoff are proved in Steps 255–256 for all $M\ge262144$. | The full D19 retained/removed localization and the diagonal/orientation normalization from the recommendation remain separate statements. A generic partition of H has not yet identified H with that literal D19 population. |
| R5 — Species and physical cells | Step 257 proves the sub-cubic square-onset strike/LPF-fiber equality. Step 261 proves each fixed LPF/cofactor P-2 cell is a subset of its unique product singleton. These are valid specialized cell caps. | Apply the cells to the selected native catalogs and credit populations when constructing the numerical bounds. |
| R6 — Multiple blocks and quotas | Steps 261–262 prove exact disjoint block sums, a total square cap, and a P-2 cap using the minimum of block count and prime-cofactor-window size. | The block-summed strict inequality is an explicit argument to the new receiver. It requires a producer using concrete bounds and credit counts. |
| R7 — Factor ordering and divisor shield | Steps 257–258 retain both source/factor ordering branches and prove the target-divisor exclusion in the appropriate branch. | Consume both branches in the chosen catalog/credit calculation. |
| R8 — M1 return map | Steps 257–258 prove a return identity and injectivity of addition with one fixed S. | A map over varying factor cells, its physical/source membership, and the progressing-return or fixed-return credit construction described in R8 remain to be proved. |
| R9 — Uniform species-credit estimate | Steps 257–258 implement a valid arithmetic pincer and its finite-set witness extractor. | Produce the actual catalogs and bounds, then prove their strict inequality uniformly on the residual family. |
| R10 — All-even assembly | Steps 259–260 prove the domain partition and unconditional witnesses for its three non-residual branches. The all-even assembly consumes h_producer. | Invoke the assembly with a proved R9 producer and export the resulting theorem with its literal all-even type. |

The review uses the actual theorem binders and bodies. For example, Step 260's master declaration returns the non-residual result plus an eventual bundle containing another implication. Step 262 carries this bundle forward and appends the new quotas. Its title refers to the complete architecture. Its residual witness clause still takes the displayed inequality. [Step 260, all-even receiver and master declaration](https://drive.google.com/file/d/14y92AEcTbgZMf1lQGtlHMk-NVZS-PwGA/view?usp=drivesdk) · [Step 262, master declaration at line 462](https://drive.google.com/file/d/1CIaRFPa3tzkdvblva9n3N-QrVq29qni7/view?usp=drivesdk).

**The species and placement mathematics added in this update**

The structural species definitions are distinct. SQ-1 has $u=\operatorname{minFac}(u)^2$. P-2 has a different second factor and a prime cofactor $u/\operatorname{minFac}(u)$. The higher class has composite cofactor. Every tail element has exactly one of these shapes. With all prime factors at least q and $u<q^3$, the higher class is empty because three prime factors would give $u\ge q^3$. At $q=\lfloor\sqrt M\rfloor+1$, the new proof establishes $2M<q^3$ and every admitted upper endpoint is below $2M$. Thus
\[
|K|=P+S_{\rm SQ1}+S_{\rm P2}
\]
on the screened carrier, where P counts prime upper endpoints. This is a uniform algebraic result. [Step 253, species definitions and partition at lines 45–128](https://drive.google.com/file/d/1T5H9juKtcYw8SradD3lZSXosKcbnXw1t/view?usp=drivesdk) · [Step 255, screened balance at line 129](https://drive.google.com/file/d/1Q424C-tEXcKw9GT-jnLb46Yj_bCv89ZV/view?usp=drivesdk).

LPF ownership then refines P-2 into disjoint rows. For each owner r, the map $u\mapsto u/r$ is injective because $r(u/r)=u$. Its image lies in the new primeCofactorWindow, with prime odd cofactor $s\ge r+2$ and $M+1\le rs\le2M-3$. Separately, the quotient-block index is injective on that owner row because two odd multiples of the same owner in a sub-$2q$ block must coincide. Therefore
\[
S_{\rm P2}\le
\sum_{r\in B_{\rm P2}}
\min\bigl(\#\text{blocks},\ \#\text{prime cofactor window for }r\bigr).
\]
The refined owner set also requires $r(r+2)+3\le2M$, correctly removing roots that can form a square but no distinct-prime product within the upper interval. Each fixed $(r,s)$ cell contains at most $rs$. Species, ownership and divisibility conditions remain separate attributes in these definitions and arguments. [Step 261, definitions at lines 166–180 and row-sum theorem at line 383](https://drive.google.com/file/d/1VBEWaBPkGfAKgE85j9Kk7ZJAyd_64d9b/view?usp=drivesdk).

These inequalities retain the earlier blocks' repeated-owner cost. A numerical comparison using their summed right-hand sides is the next mathematical calculation. In particular primeCofactorWindow includes the prime factors and the physical product interval, while the actual source carrier additionally requires the reflected lower endpoint to be prime. Removing that lower-prime condition gives a valid upper bound. Quantifying its rejected reflected endpoints gives a corresponding credit.

**The exact R9 input still visible in the proof**

Step 257 proves routeB_additive_neutral_credit_pincer by arithmetic from its assumptions. Its last assumption, at line 242, is
\[
Q_{\rm SQ1}+Q_{\rm P2}+1\le L+C_{\rm SQ1}+C_{\rm P2}.
\]
Step 259's all-even theorem, lines 106–121, takes
\[
\texttt{h\_producer}:\quad
\forall M,\ \mathrm{IsResidualMidpoint}(M)\to
\exists H_{\rm SQ1},H_{\rm P2},Q_{\rm SQ1},Q_{\rm P2},
C_{\rm SQ1},C_{\rm P2},L,\ \text{coverage, bound directions, and this inequality}.
\]
The residual branch obtains these values from h_producer at lines 135–137 and passes them to Step 257 at lines 138–140. The body therefore shows exactly where a producing proof must enter. The Li–Liu theorem in Step 260 has the same input. [Step 257, arithmetic assumptions at lines 231–244](https://drive.google.com/file/d/1c5z3XTgeEVyMjesGlxx56wy-Vs0hEwH1/view?usp=drivesdk) · [Step 259, producer input and invocation](https://drive.google.com/file/d/1gWjZNVY7pS4UkgkMO9l9XJGbI4oVPl7p/view?usp=drivesdk).

Step 261's block_summed_routeB_credit_receiver_wr2 accepts the sums of the catalog upper bounds, credit lower bounds and carrier lower bound. Its h_block_star argument at lines 480–482 is the block version of the same strict inequality. The final expression passes those assumptions directly to the earlier receiver. The new block lemmas establish valid Q bounds, while the summed receiver preserves the required comparison as an input. [Step 261, block receiver at lines 469–490](https://drive.google.com/file/d/1VBEWaBPkGfAKgE85j9Kk7ZJAyd_64d9b/view?usp=drivesdk) · [Step 262, Li–Liu block receiver at line 435](https://drive.google.com/file/d/1CIaRFPa3tzkdvblva9n3N-QrVq29qni7/view?usp=drivesdk).

There is a useful exact way to identify what a producing calculation must pay. Let $S_\sigma$ be the true species tails, $T_\sigma$ the retained part of catalog $H_\sigma$, and $R_\sigma$ its rejected part. The source proves $S_\sigma\subseteq T_\sigma$. Put
\[
e_\sigma=|T_\sigma|-|S_\sigma|,\quad
a_\sigma=Q_\sigma-|H_\sigma|,\quad
b_\sigma=|R_\sigma|-C_\sigma,\quad
c=|K|-L.
\]
All are nonnegative under the existing hypotheses. Since $|H_\sigma|=|S_\sigma|+e_\sigma+|R_\sigma|$, integer arithmetic gives
\[
L+C_{\rm SQ1}+C_{\rm P2}-Q_{\rm SQ1}-Q_{\rm P2}
=
P-\left(c+\sum_\sigma(e_\sigma+a_\sigma+b_\sigma)\right).
\]
This is a mathematical derivation from the current exact balances. It explains the role of every bound. A uniform proof of the desired inequality has to retain a positive prime-source surplus after these explicit losses. Improving a row cap reduces $a_\sigma$. Proving an additional disjoint rejection increases C and reduces $b_\sigma$. An exact carrier lower count reduces c. Matching the catalog to the carrier removes $e_\sigma$.

The statement that catalogs and bounds with all those properties exist at a fixed residual midpoint is equivalent to positivity of the screened prime remainder. One direction is the existing receiver. For the reverse direction, use the actual SQ-1 and P-2 tails as catalogs, their exact counts as Q, zero rejection credits and the exact screened carrier count as L. Their rejected lower-composite sets are empty because each actual endpoint has a prime lower partner. The strict inequality then follows from P being positive. Consequently construction of the producer is the substantive arithmetic task carried by h_producer.

**R8 still needs a map whose domain contains the credited factor cells**

The new step218_m1_translation_return_identity proves
\[
(\forall p_1,p_2,\ p_1+S=p_2+S\Rightarrow p_1=p_2)
\quad\land\quad
2M-H=(A-1)S+q_0.
\]
The first conjunct fixes S. The theorem takes the returned relation $p+S=H+q_0$ as h_trans. Its statement has no primality or physical-membership conditions on H and $q_0$, and it provides no progressing-return or fixed-return credit.

For a catalog map with varying GPF S, the source ES_Zeros Step 218 has the stronger joint translation theorem under its square-threshold and target-order guards. Transfer that actual theorem to the high-GPF cells. Retain the complementary GPF band and square diagonal in their species counts. Then construct the returned cells and prove their rejection-owner or source membership before counting them as credits. This specifies a mathematical extension of the current identity. [Step 257, return identity at lines 205–220](https://drive.google.com/file/d/1c5z3XTgeEVyMjesGlxx56wy-Vs0hEwH1/view?usp=drivesdk).

**The most direct implementation target after this review**

Define concrete raw SQ-1 and P-2 catalogs in the same physical upper interval, with factors above the square-root cutoff and the native midpoint-coprimality restriction. Partition their reflected lower partners by a canonical first proper strike. This gives disjoint rejection credits on the same catalogs. Including the native coprimality filter avoids charging extra prime-lower placements excluded from the screened source carrier. Prove the reverse catalog/radius correspondence so the retained catalog has the exact tail cardinality.

Next instantiate Q using the proven per-owner minimum quotas or sharper joint residue-window caps. Instantiate C using the disjoint first-strike counts, with both SQ-1 and P-2 retained. Supply an independent carrier lower bound L from the corresponding native source theorem. The resulting comparison is the exact argument h_producer expects. This can be developed inside the existing bound and consumer files.

The original FiberSpace BC14 family also excludes its accepted finite prefix. The new IsResidualMidpoint predicate in Step 259 retains every $M\ge4$ with composite M and composite $2M-3$. The current assembly is valid on that larger domain. Reusing the native finite-prefix theorem would let the producer concentrate on the remaining domain while a separate branch handles that prefix.

The mathematical review reads the source proofs and compares their inputs with the R1–R10 statements. Lean and Lake were unavailable here for fresh compilation. Proposed identities and the implementation target above are review derivations. Source files were left unchanged.


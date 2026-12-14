# Higher-order reciprocal placement on a Goldbach target

**21 November 2026.** The FTDM already gives the exact set of prime pairs on a prescribed even target. My previous summary carried a one-sided square-shell capacity hypothesis into the Goldbach calculation. That was too broad. Pages 29–32 of the new conversation give discrete rules for predicting *which coordinates* carry higher-order composites. Page 33 uses the same peel for Liouville parity. [New conversation](<../_a_NOTES/Conversations/Branch • PrimeGapStudyPortion.pdf#page=29>) · [One-sided certificate, p. 48](../_a_NOTES/Conversations/URGENT-K-Orial-Research.pdf#page=48) · [Exact pair set](../Goldbach/Research/FlickerFTDMTransmission.lean#L419)

## From the pulse to the mirror

At \(E=2M\) the receiver reads \(a\) and \(E-a\) by reflecting the quotient and remainder with borrow. The signed bands recover each small prime and its full exponent. After peeling those powers, the terminal quotient supplies any prime above the square root. On high-source MUR radii, the number of paired prime records equals both the five-term MUR count and the number of semiprime witnesses \(M^2-r^2\). [Factors and depths](../Goldbach/Research/FlickerFTDMTransmission.lean#L207) · [Paired address](../Goldbach/Research/FlickerFTDMTransmission.lean#L405) · [Three counts on the same radii](../Goldbach/Research/FlickerFTDMTransmission.lean#L441)

For either received endpoint \(n\ge2\), let \(p\) be its least factor and \(k=\Omega(n)\), counted with multiplicity. The Goldbach module proves \(p^k\le n\) on both records. Peeling any active prime gives \(\Omega(n/p)=k-1\). On the ordered pulse factor list \(p_1,\ldots,p_k\), the dual reciprocals \(D_j=n/p_j\) satisfy \(\prod_jD_j=n^{k-1}\), including repeats. In an actual receiver evaluation at \(E=1008,\ a=7\), the upper record gives \(1001\), least factor 7, quotient 143 and order 3. The next peel is \(143=11\cdot13\). At \(a=343\), both \(343=7^3\) and \(665=5\cdot7\cdot19\) have order 3. [Received root bound](../Goldbach/Research/KRootReciprocalPlacement.lean#L51) · [Order and reciprocal product](../Goldbach/Research/KRootReciprocalPlacement.lean#L59)

The PDF's gcd recovery for pure \(P\)-\(k\) extends to repeated factors. Let \(C=\gcd_j D_j=n/\operatorname{rad}(n)\). For every distinct prime \(p\mid n\),
\[
\gcd\bigl(\{n\}\cup\{n/q:q\mid n,\ q\text{ prime},\ q\ne p\}\bigr)=C p .
\]
Taking this gcd subtracts one copy of every other source and retains all copies of \(p\). Including \(n\) covers pure powers as well. This is a paper derivation checked by integer arithmetic for \(2\le n<20,000\). [Original squarefree identity, p. 30](<../_a_NOTES/Conversations/Branch • PrimeGapStudyPortion.pdf#page=30>)

## Predicting the physical placement

Fix a lower clip \(L\le a\le U\le M\) and a nondecreasing prime prefix \(p_1,\ldots,p_{k-1}\) of the upper endpoint, with \(k\ge2\). Put \(d=\prod_{i<k}p_i\). The final prime \(t\) satisfies
\[
\max\{p_{k-1},\lceil(E-U)/d\rceil\}\le t\le\lfloor(E-L)/d\rfloor,\qquad a=E-dt .
\]
For a lower coset \(a\equiv b\pmod W\), retain \(dt\equiv E-b\pmod W\) on that interval. With \(g=\gcd(d,W)\), the congruence has a phase exactly when \(g\mid E-b\), with period \(W/g\) in \(t\). Each sorted tuple places one obstruction. The lower-prime read at that same address decides whether it costs a candidate. [Quotient and cofactor reconstruction](../Operations/ReciprocityRules/ReciprocityRules.lean#L26) · [Paired first-owner balance](../Goldbach/Research/PairedFTDMWave.lean#L393)

In a single square shell \(S^2<A\le B<(S+1)^2\), suppose \(k\ge3\), all factors are at least \(p\), and \(B<p^{k+1}\). Now fix the first **\(k-2\)** factors with product \(d\). The remaining two odd primes satisfy \(q\le r\). Since \(d\ge p^{k-2}\), we have \((dp)^2\ge p^{2(k-1)}\ge p^{k+1}>B\). Distinct odd terminal products sharing \(q\) differ by at least \(2q\), exceeding the available quotient span. Increasing \(q\) forces \(r\) down by at least two. At \(k=4\), take \(E=14,760\) and prefix \(7,7\). The mirrors of the lower primes 11 and 109 are \(14,749=49\cdot7\cdot43\) and \(14,651=49\cdot13\cdot23\), both in the shell with \(S=121\). [Terminal-factor theorem](../Goldbach/Research/KRootReciprocalPlacement.lean#L105)

**For \(k\ge5\), each such prefix has at most one odd mirror in the shell.** Now \(2(k-2)\ge k+1\), so \(d^2>B\). Different odd multiples of \(d\) are at least \(2d\) apart, greater than the shell span. Thus two admitted lower addresses with the same prefix coincide. Split a clip that crosses a square before applying this rule. Even outside this root band, the tested condition \(d^2>B\) suffices wherever it holds. [Unique quotient](../Goldbach/Research/KRootReciprocalPlacement.lean#L148) · [Uniqueness on the reflected target](../Goldbach/Research/KRootReciprocalPlacement.lean#L170)

## Numerical checks

At \(E=4,194,316\) I repeated the earlier clip \(7\le a\le1451\), lower prime \(a\nmid M\), and \(\gcd(E-a,6)=1\). A Python replay of the positive prime-power pulses and residual quotient gave the upper orders below. Independent enumeration from sorted prefixes and final-prime intervals recovered the identical 95 composite coordinates and their factor tuples. [Earlier clip definition](Goldbach_FiberSpace_Identity_Review_2026-11-21.md#a-strict-inequality-to-try-on-the-residual-targets)

| Upper order \(\Omega(E-a)\) | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|---:|
| Physical lower coordinates | 22 | 45 | 37 | 10 | 2 | 1 |

The order-six row is \(a=191,\ E-a=5^3\cdot13\cdot29\cdot89\). Of the 95 blocked rows, 92 have an owner at most 1,448. The three tail obstructions land at \(a=227,239,449\). The earlier floor of 21 counted four potential tail coordinates before the lower-prime join. The exact count is **22 pairs** on the clip, including \(29+4,194,287\). On the full unordered carrier \(2\le a\le E/2\), the count is **16,617**. An independent Eratosthenes sieve agreed on every prime coordinate.

I reran Step 4B with the original midpoint manifest, two workers and primorial-anchor option through \(s=6\). All 24 Part A rows matched the archived fields. At \(E=2,097,144\) the script gives \(31,985-12,447=19,538\) on its own carrier. An integer replay also reproduced all three rough-shell order histograms and all four BP3 tables on p. 31. For example, the fourth-power shell with \(M=15\) has 1,351 primes, 1,633 order-two, 404 order-three and 20 order-four rough values. The four BP3 examples had zero repeated middle primes within a fixed first-owner fiber. [Step 4B code](../research/eft_stage08_all_species_closure/05_step4b_offset_timing_reciprocal_wave_audit.py#L281) · [Archived rows](../research/eft_stage08_all_species_closure/step4b_partA_offset_reciprocal.csv) · [PDF tables, p. 31](<../_a_NOTES/Conversations/Branch • PrimeGapStudyPortion.pdf#page=31>)

## Proof status

The discrete Riemann draft contains declarations for the peel with a Liouville flip and the reciprocal product. The snapshot tested with the pinned Lean 4.36.0 validation dependencies failed elaboration, including a prime-equality substitution in the peel and an unresolved `List.prod_pos` in the product. The tested Stage 10 source had SHA-256 prefix `7490ecd6254d`. The standalone Goldbach module compiled with warnings treated as errors. A second Lean file imported the compiled module and queried all seven public theorems. Their reported dependencies were contained in `propext`, `Classical.choice`, and `Quot.sound`. [Discrete Riemann draft](../RiemannHypothesis/SingleSourceFlickerAndGaussBurau.lean#L668) · [Existing prime multiplication law](../LimitsAndBounds/GPFownershipRules.lean#L164)

The all-target capstone takes an activation witness for each residual midpoint above 2,097,152. The uniqueness theorem limits each qualifying prefix throughout a shell. The inference still to verify is that, for **each** residual target, at least one received lower-prime address escapes the union of the composite mirrors across prefixes and shell pieces. That address can be anywhere on the unordered carrier. A strict estimate on one chosen clip is one sufficient route. The fixed-target FTDM count is already exact. [Capstone signature](../Goldbach/Research/SquareTailCoverage.lean#L240) · [FTDM nonemptiness equivalence](../Goldbach/Research/FlickerFTDMTransmission.lean#L435)

# Ordered void release on square shells and Goldbach donor windows

22 November 2026. The Stage 11 cofactor inequality and the ordered release law hold for arbitrary physical clips satisfying the shell hypotheses. The two new opt-in modules apply them to a Legendre shell, an ordinary Goldbach donor bank, a signed-prime donor bank, or a bank drawn from several even offsets. [Physical shell and donor transfer](../Goldbach/Research/MirroredMUR/OrderedVoidTransfer.lean) · [Advance release bound](../Goldbach/Research/MirroredMUR/VoidCofactorRelease.lean)

## General capacity and release

Take \(S^2<A\le B<(S+1)^2\) and \(B<(z+1)^3\). The full-shell choice is \(A=S^2+1\), \(B=(S+1)^2-1\), and \(z=\lfloor\sqrt[3]{B}\rfloor\). Choose a physical clip \(D\) using previously available information. Let \(T\subseteq D\) be rough through \(z\). Each remaining composite has a unique prime owner \(z<q\le S\) and prime cofactor \(r>S\). It lands at \(n=qr\), which recovers its FTDM quotient and cardinal address. For each owner use the prospective set

\[
C_q(W,D)=\{r:S<r\le\lfloor B/q\rfloor,\ A\le qr\le B,\ qr\in D,\ \gcd(r,W)=1\}.
\]

The injection \(n\mapsto n/q\) bounds the true number of lost positions by \(|C_q(W,D)|\). A wheel can vary by source. It suffices that each prime in this owner's cofactor interval is coprime to its wheel. In particular, placing every wheel prime at or below \(S\) suffices. The initial rough screen uses the cube root to identify eligible semiprimes. The upper owner list continues to \(S=\lfloor\sqrt B\rfloor\). [LPF/GPF and wave witness](../LegendreClosure/LegendreSingleSquareShellCapstone.lean#L218) · [Clipped capacity theorem](../Goldbach/Research/MirroredMUR/OrderedVoidTransfer.lean#L28)

After resolving a set \(I\) of owners, let \(V_I\) be the remaining part of \(T\) and write \(L_I=|V_I|-\sum_{q\notin I}|C_q|\), summing over active owners. This signed integer lower-bounds the number of primes in \(T\). At the next owner its increase equals the prospective count minus the newly closed positions. This proves monotonicity irrespective of the tested range or the order in which fresh owners are resolved. [Release identity and prime lower bound](../Goldbach/Research/MirroredMUR/OrderedVoidTransfer.lean#L58) · [Original generalized formulation and run](../research/5UP_Stage11_W210_ShallowRelease_Frontier_v0_1b_Package/5UP_Stage11_W210_Frontier_and_Wheel_Relaxation_Findings_v0_1b.md)

## Credit computable before testing upper endpoints

Choose an additional eligible cofactor wheel \(F_q\). Every slot of \(C_q(W,D)\) whose cofactor shares a prime with \(F_q\) is a guaranteed unused slot. Test the cofactor by gcd and count it once even when several added primes divide it. For any batch \(J\) of pending owners, Lean proves

\[
L_I+\sum_{q\in J}\#\{r\in C_q(W,D):\gcd(r,F_q)>1\}
\;\le\;L_{I\cup J}\;\le\;\#\{n\in T:n\text{ prime}\}.
\]

The displayed gcd form applies to the positive physical cofactors and positive wheels used in the experiments. The formal version tests failure of coprimality. This gives an independently calculable contribution to the requested bound on cumulative release. For a prime-sum bank, \(D\) keeps \(n\) when \(E-n\) is already certified prime. The signed variant allows \(|E-n|\) to be prime on either side. The integer-slack variant also admits \(n\) from \(E-2j\) for \(0\le j\le k\), provided the corresponding donor is known. A positive margin then gives \(X\le2k\) in the original target's bitmap. The all-target task is to choose clips and credits with enough supply to force a positive margin at each residual target. [Batch credit](../Goldbach/Research/MirroredMUR/VoidCofactorRelease.lean#L44) · [Prescribed integer slack](../Goldbach/Research/MirroredMUR/OrderedVoidTransfer.lean#L153)

## Replays and physical placement

The shell limits and owner indices in the research scripts are functions of \(S\). A fresh width-210 replay returned 4,968 initially positive shells on \(33\le S\le5000\). On \(5001\le S\le10000\), the entire 5,000-row CSV and summary JSON reproduced byte for byte. Of these shells, 4,485 were initially positive and 515 needed up to 14 exact owner stages. Extending the same rule, the first shell beyond that run to need more than 14 stages is \(S=10475\). Its initial margin is −101 and stage 16 at \(q=587\) gives +1. At \(S=100000\) the initial margin is −3670 and stage 403 at \(q=5507\) gives +3. The theorem applies at each of these sizes. [Frontier program](../research/5UP_Stage11_W210_ShallowRelease_Frontier_v0_1b_Package/5UP_Stage11_W210_ShallowRelease_Frontier_v0_1b.py) · [Replay receipt](Build_Audits/Goldbach_Ordered_Void_Replay_2026-11-22.txt)

The Goldbach test takes six even targets \(E=S(S+1)+2i\), \(0\le i\le5\), at each of 16 shell sizes from 33 through 100,000. For each known small prime \(p\), the ordinary-sum clip admits \(n=E-p\) in the square shell and the prime-difference clip admits \(n=E+p\) there. On all 96 targets, marking cofactors divisible by at least one of 11, 13, 17, 19 or 23 certified a positive count separately on both branches. The tests cover the six target rails at the selected centers. [Target list, independent sieve and assertions](Build_Audits/audit_goldbach_void_release.py)

| Target and branch | Rough donor supply | Margin using whole-shell cap | Margin using donor-clipped cap | Lower bound after all five extra sources | Actual pairs on the clip |
| --- | ---: | ---: | ---: | ---: | ---: |
| 45,097,940, ordinary sum | 149 | −1,110 | 2 | 40 | 92 |
| 109,736,100, ordinary sum | 399 | −1,565 | −8 | 127 | 253 |
| 10,000,100,000, ordinary sum | 1,366 | −16,885 | −194 | 145 | 790 |
| 10,000,100,000, prime difference | 1,376 | −16,875 | −266 | 115 | 842 |

The ordinary-sum example at 10,000,100,000 passes through a stage-11 shell well beyond the current locally proved contiguous binary prefix. The lower bound of 145 uses no primality test on an upper endpoint. The separate terminal square-root sieve gives 790 as the comparison count. These numerical counts are reproducible Python evidence. [Numerical output and formal verification scope](Build_Audits/Goldbach_Ordered_Void_Replay_2026-11-22.txt)

## Research source and verification status

The original v0.1 and v0.2 Lean snapshots each encountered a quotient-injectivity rewrite error and a missing terminator for their unnamed public section. A temporary v0.2 copy passed Lean 4.36.0 and independent kernel replay after applying the equality with `congrArg`, closing that section, and marking the unused compatibility hypothesis. The lasting Goldbach modules contain a stronger owner-dependent version and a batch inequality. The packaged v2.3, v0.1 and v0.1b Python suites all passed. [Historical shallow-void definitions](../research/5UP_ShallowVoid_Sequence_v2_3_Package/5UP_ShallowVoid_Sequence_Findings_v2_3.md) · [Build record](Build_Audits/Goldbach_Ordered_Void_Replay_2026-11-22.txt)

For later work on signed slack, Pintz's Theorem 2 gives a universal, unspecified interval length containing a recurring consecutive-prime difference. Applied just below an even \(E\), it yields \(E=p-q+X\) with an absolute bound on the nonnegative even \(X\) for all sufficiently large \(E\). It supplies neither a numerical width such as 120 nor zero slack at every target. For ordinary sums, Pintz gives a published gap bound of order \(g^{21/800}\) between consecutive Goldbach numbers. Applying it at the last represented even \(g\le E\) bounds the positive-pair bitmap remainder by \(O(E^{21/800})\). These deductions use external analytic theorems on paper. A local Lean import of those analytic results is pending. [Recurring differences, Theorem 2](https://arxiv.org/pdf/1305.6289) · [Positive sums, equations 1.2–1.5](https://www.impan.pl/shop/en/publication/transaction/download/product/82791)

The local `Github/OtherRepos/PrimeGapsLib` checkout uses Lean 4.33.0-rc1. Its documented bounded-gap results take Bombieri–Vinogradov as an input. The present checkpoint uses the ExactFlickerTheorem 4.36.0 environment. [External formalization scope](https://github.com/AxiomMath/PrimeGapsLib#main-results)

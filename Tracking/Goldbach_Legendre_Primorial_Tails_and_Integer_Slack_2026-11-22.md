# Primorial shell losses and integer Goldbach slack

22 November 2026 · Goldbach G2.24–G2.26 · Stage 11

**Goldbach.** Every even assigned to a consecutive-prime step of gap at most 534 has a representation by two positive primes with even slack at most 12. This is a native Lean theorem at an arbitrary position on the number line. An explicit prime-interval theorem from the literature also gives an all-even bound of \(18{,}500{,}000X<E\) for the least slack. Lean checks that second deduction with the two published one-prime bounds exposed as inputs. [Integer slack proofs](../Goldbach/Research/MirroredMUR/ExplicitIntervalSlack.lean)

**Legendre.** The earlier prime-pair products that can still kill a shell address have density zero in their own interval of eligible lower factors, uniformly as the shell index grows. This gives a sufficient lower bound on the *initial screened head* for each large shell. A separate use of the published prime interval bounds how many shells one must step back at every index. Goldbach at zero slack and Legendre at every index remain open in this project. [Primorial density](../Goldbach/Research/MirroredMUR/PrimorialTailDensity.lean) · [Shell-index bound](../Goldbach/Research/MirroredMUR/ExplicitIntervalSlack.lean#L225)

## Measuring the tail before the shell endpoints

For \(S\ge4\), set \(C=S+1-\lfloor\sqrt{2S+3}\rfloor\), \(L=S-C\), and let \(H_S\) be the odd physical addresses in \((S^2,(S+1)^2)\) clearing every square-onset pulse through \(C\). Each remaining composite is a distinct \(qr\) with \(C<q\le S\) and \(r=2(S+1)-q\), where both factors are prime. Write \(T_S\) for that earlier set of lower factors. The exact balance is \(\#\text{shell primes}=|H_S|-|T_S|\). The late composite products retain their physical addresses. [Earlier product bijection and count](../Goldbach/Research/MirroredMUR/SquareTailPairBudget.lean)

The two-clock theorem computes *exactly* \(T_S\) on the smaller integers \(q,r\). Both are at most \(B=2S+1-C\). Start with odd \(q\in(C,S]\), then keep it precisely when both factors have empty square-onset hit sets through \(\lfloor\sqrt B\rfloor\). A prime equal to one of the generators survives its own test because its square has yet to occur. At \(S=1{,}000{,}000\) the eligible interval has 1,413 integers, the smaller clock stops at 1,000, and the exact list has ten products. On a general clipped cofactor row, promoting the primorial by the next prime \(p\) removes precisely the eligible cofactors whose LPF is \(p\). If \(p\) is a head source, each deletion refunds a false capacity charge at the original \(qr\). [Two-clock forecast and LPF promotion](../Goldbach/Research/MirroredMUR/ShellHeadMatching.lean)

At any installed stage \(z\le C\), take the native primorial \(W\). Both \(q\) and \(2(S+1)-q\) must be coprime to \(W\) at their physical positions. Keeping just the first necessary condition gives the uniform one-arm upper bound

\[
 |T_S|\le \varphi(W)(\lfloor L/W\rfloor+1).
\]

Every full wave has its exact \(\varphi(W)\) unit phases. The allowance for a final partial wave is deliberately conservative. At the millionth shell the one-arm bound for \(W=210\) is 336. Enforcing both phases in the actual interval leaves 101 eligible factor positions. At \(W=223{,}092{,}870\) the physical bilateral count falls to 49, even though this wavelength exceeds the interval. [Clipped phase theorem](../Goldbach/Research/MirroredMUR/PrimorialTailDensity.lean#L22) · [Exact counts](Build_Audits/Goldbach_Primorial_Tails_and_Slack_Replay_2026-11-22.txt)

For every fixed positive integer \(k\), some finite primorial satisfies \(2k\varphi(W)<W\). The proof combines Euler's finite totient product with divergence of the sum of prime reciprocals. For that stage the following bound is explicit and holds for every positive FTDM receiver width.

\[
 S\ge \max\{9,2z,(W+1)^2\}\quad\Longrightarrow\quad k|T_S|<L.
\]

For \(k=2\) one may take \(z=7,W=210,S\ge44{,}521\). For \(k=3\), \(z=23,W=223{,}092{,}870,S\ge49{,}770{,}429{,}091{,}022{,}641\) suffices. These are upper estimates for the onset. Thus \(|T_S|/L\to0\), with \(L=\lfloor\sqrt{2S+3}\rfloor-1\). Along any unbounded sequence of empty shells the head counts would have to satisfy \(|H_S|/L\to0\) as well. One way to discharge Legendre above a base range would be a fixed \(k\) and a source-placement proof of \(k|H_S|\ge L\) there, together with coverage up to the applicable stage threshold. This sufficient estimate asks for more survivors than Legendre itself. For an individual shell the exact comparison \(|H_S|>|T_S|\) still suffices. [Uniform theorem and head criterion](../Goldbach/Research/MirroredMUR/PrimorialTailDensity.lean#L145)

The \(k=2\) sufficient head condition held in each of the first 128 shells beginning at 44,521. Its smallest measured \(2|H_S|-L\) was 7,857 at \(S=44{,}552\), from 4,077 head addresses and 297 eligible factor slots. A separate exact-target test took 3,000 consecutive evens from 3,964,595,060 through 3,964,601,058 and rounded both boundaries of the lower clip inward to full 210-waves. The fixed half-band estimate certified 1,557 of the targets. The sharper integer count \(48(\lfloor L/210\rfloor+1)\) on each arm certified all 3,000 using only the joint head population. At \(E=3{,}964{,}598{,}342\) the joint head had 204 rows against a total debit cap of 192, guaranteeing at least twelve exact pairs. The independent endpoint sieve found 204. These counts concern the tested targets. [General receiver bounds](../Goldbach/Research/MirroredMUR/PrimorialTailDensity.lean#L56) · [Verified 210-wave constants](../Goldbach/Research/MirroredMUR/PrimorialTailDensity.lean#L239) · [Physical clip data](Build_Audits/Goldbach_Primorial_Tails_and_Slack_Replay_2026-11-22.txt)

## Matching on a Goldbach strip

Choose lower physical addresses \(D\subseteq H_{S_l}\) and distinct companions \(f(a)\in H_{S_u}\), with \(E-2K\le a+f(a)\le E\). The total number of matched rows satisfies

\[
 |D|\le \#\{a\in D:a,f(a)\text{ prime}\}+|T_{S_l}|+|T_{S_u}|.
\]

An endpoint can consume only one earlier product charge on its own arm, even across several corrected target sums. A strict surplus therefore gives \(E=p+q+X\) with two positive primes and \(0\le X\le2K\) even. At \(K=0\) this yields an ordinary pair on the prescribed target. Counts are counts of matched physical rows. The orientation \(a\le f(a)\) also removes duplication of an unordered pair between the two arms. For two sufficiently large shells, a fixed \(k\) with \(k|D|\ge (S_l-C_l)+(S_u-C_u)\) guarantees a matched prime row by the uniform density theorem. [Matching and least-slack transfer](../Goldbach/Research/MirroredMUR/ShellHeadMatching.lean#L90) · [Two-shell density criterion](../Goldbach/Research/MirroredMUR/PrimorialTailDensity.lean#L205)

The test fixed a lower clip of four whole 210-address waves and its upper companion bank before selecting any pairs. With sorted endpoints the smallest remaining lower and the largest remaining upper can be matched whenever their sum belongs to the strip. If a maximum matching used both endpoints separately, its two partners can be exchanged because their new sum lies between the two previously legal sums. A sum above the strip rules out that upper endpoint with every remaining lower. A sum below the strip rules out that lower endpoint with every remaining upper. An independent augmenting-path implementation checked the matching cardinality in 15,360 small cases. [Replay driver](Build_Audits/audit_goldbach_shell_matching.py)

| Largest allowed even slack | Targets certified on the fixed clips, out of 6,000 |
|---:|---:|
| 0 | 1,374 |
| 2 | 4,006 |
| 4 | 5,597 |
| 6 | 5,923 |
| 12 | 6,000 |

The consecutive targets were 223,093,292 through 223,105,290, comprising 1,000 per even rail. At \(E=223{,}093{,}292\), the exact-target matching had four rows against a budget of four. Allowing two units gave sixteen rows against that same budget, including \(111{,}537{,}529+111{,}555{,}761+2=E\). The local sufficient certificate measures these specific clips. Prior work found exact pairs throughout this band on wider clips. [Six-rail receipt](Build_Audits/Goldbach_Primorial_Tails_and_Slack_Replay_2026-11-22.txt) · [Wider-clip study](Goldbach_Legendre_Twin_Phase_Prediction_2026-11-22.md#consecutive-target-replay)

## Explicit numerical slack for the two problems

For even \(E\ge6\), write \(P=\operatorname{floorPrime}(E-3)\) and \(c=E-P\). The legal MUR step already has this anchor. Choosing \(q=\operatorname{floorPrime}(c)\) gives \(0\le X_{\min}\le c-q\). For odd \(3\le c\le535\), a kernel-checked list of prime anchors with spacing at most 14 gives \(c-q\le12\). At 537 the predecessor is 523. Thus every assigned shift of *any* consecutive-prime step of length at most 534 has \(X_{\min}\le12\). [Finite offset lemma and unrestricted step locations](../Goldbach/Research/MirroredMUR/ExplicitIntervalSlack.lean#L92)

Put \(A=10{,}726{,}905{,}041\), \(D=28{,}314{,}000\), and write \(g(n)=n-\operatorname{floorPrime}(n)\). The published single-prime inputs give \(g(n)\le381\) for \(3\le n\le A\) and \(Dg(n)<n\) for \(n>A\). The run of 381 composites immediately below \(A\) has bounding primes separated by 382. The small-input statement uses the historical maximum-gap computation. Ramaré–Saouter's Theorem 3 handles every larger real argument and hence every larger integer. These are the two fields of `PredecessorWindows`. [Ramaré–Saouter, Theorem 3 and following paragraph](https://ramare-olivier.github.io/Maths/gap.pdf) · [Young–Potler, first-occurrence tables](https://www.ams.org/journals/mcom/1989-52-185/S0025-5718-1989-0947470-1/S0025-5718-1989-0947470-1.pdf)

Apply those bounds to \(E-3\), then independently to \(c=3+g(E-3)\). The case \(E=4\) has \(2+2\). For every even \(E\ge4\) this yields actual positive primes with even slack \(X\) satisfying all of the following.

- \(E\le15{,}063{,}048{,}003\) implies \(X\le12\).
- Either \(X\le380\) or \(801{,}682{,}596{,}000{,}000X<E+84{,}941{,}997\). In particular \(X\le380\) through \(E=306{,}242{,}751{,}587{,}058{,}003\).
- \(18{,}500{,}000X<E\) at every target. This round constant uses the existing native exact prefix through 223,093,290 to cover the smallest targets. The two preceding bounds require only the one-prime windows, the short offset anchors and MUR optimality. [All-even theorem and proof](../Goldbach/Research/MirroredMUR/ExplicitIntervalSlack.lean#L116)

The literature supplies both interval inputs unconditionally. Their proofs are external to the kernel. The larger published numerical verification of exact binary Goldbach through \(4\cdot10^{18}\) is a separate result. The universal ratio here uses the local native binary prefix, and the two-window deduction continues to arbitrary target size. [Published verification](https://www.ams.org/mcom/2014-83-288/S0025-5718-2013-02787-1/S0025-5718-2013-02787-1.pdf)

For Legendre take \(n=(S+1)^2-1\), \(t=\lfloor\sqrt{\operatorname{floorPrime}(n)}\rfloor\) and \(d=S-t\). The exact square geometry gives \(d(S+t+2)\le g(n)\). In the relative-window range this first gives \(Dd<S\), then \((2D-1)d\le S\) after substituting \(t=S-d\). In the initial range a gap of at most 381 suffices from \(S=191\), and Lean checks an explicit prime for each of the first 190 shells. Hence

\[
 56{,}627{,}999\,d\le S\qquad(S\ge1).
\]

This forces a prime strictly between the consecutive squares at every \(1\le S\le56{,}627{,}998\). Above that, the formula bounds the permitted shell displacement. Obtaining \(d=0\) for each index is the original conjecture. [All-index shell displacement](../Goldbach/Research/MirroredMUR/ExplicitIntervalSlack.lean#L225)

## Review of the incoming Stage 11 v0.4 package

All 14 regression tests passed. All eight archived CSV/JSON files across the three output directories reproduced byte for byte. At \(S=10{,}561,W=210\), the whole-shell margin is −84, the best of four whole rails is −12, the best of eight half-shell rails is zero, and a quarter-shell on rail 7 certifies at least five primes. With \(W=2{,}310\) the whole-shell margin is +91. At \(S=15{,}000,W=210\), 2,762 prospective charges split into 1,028 actual owner hits and 1,734 false charges. The initial rough population of 2,613 therefore contains 1,585 primes. [Incoming findings](../research/5UP_Stage11_DualClock_FTDM_G6_v0_4_Package/5UP_Stage11_DualClock_FTDM_G6_Findings_v0_4.md) · [Replay receipt](Build_Audits/Goldbach_Primorial_Tails_and_Slack_Replay_2026-11-22.txt)

Two integration details matter. The JSON field `eight_carrier_max` stores the maximum over the *four whole rails*. The eight-half-rail value is `levels[1].best_rail_margin` when that depth ran. The incoming Lean file has an unclosed unnamed `public section`. Adding one `end` before the final namespace terminator in a temporary copy makes the candidate pass strict compilation. The new isolated Goldbach module supplies the LPF and product-address claims directly on the existing quotient ledger. [Field assignment](../research/5UP_Stage11_DualClock_FTDM_G6_v0_4_Package/5UP_Stage11_DualClock_FTDM_Capacity_v0_4.py#L111) · [Native LPF theorem](../Goldbach/Research/MirroredMUR/ShellHeadMatching.lean#L55)

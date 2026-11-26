# Predicting square-shell losses from earlier prime pairs

22 November 2026 · Goldbach G2.22 and G2.23 · Stage 11

**Legendre and Twin Primes use the same divisor waves with different existence conditions.** At the shell indexed by \(S=6k-1\), the last integer \(N=(6k)^2-1\) survives the shortened source scan exactly when \(6k-1\) and \(6k+1\) are both prime. In that event \(N\) is a predicted semiprime loss for Legendre. At the smaller target \(12k\), its factors are a Goldbach pair. Each observation has its own physical address and role. [Twin boundary theorem](../Goldbach/Research/MirroredMUR/TwinShellBoundary.lean) · [Earlier FTDM table](../Goldbach/Research/MirroredMUR/SquareTailPairBudget.lean)

## What one earlier table predicts

Write \(C=S+1-\lfloor\sqrt{2S+3}\rfloor\). Let \(H_S\) be the odd addresses strictly between \(S^2\) and \((S+1)^2\) that clear the scheduled square-onset primes through \(C\). Define \(T_S\) from the earlier FTDM table at \(2(S+1)\) by taking the odd lower prime factors \(q\) with \(C<q\le S\) whose partner \(r=2(S+1)-q\) is prime. For every \(S\ge4\),

\[
 \{n\in H_S:n\text{ composite}\}
   =\{q(2(S+1)-q):q\in T_S\},\qquad
 \#\{n:S^2<n<(S+1)^2,\ n\text{ prime}\}=|H_S|-|T_S|.
\]

Every listed lower factor gives a different product. The proof uses the LPF, the cofactor cutoff and the single possible factor midpoint for this tail. It proves \((S+1)^2\le(C+1)^3\) throughout this range, so the head-clear losses have two prime factors. The smaller cases are incorporated in the Legendre equivalence. For binary Goldbach, take any oriented clip and let \(D\) contain its addresses that pass the two shortened heads for shells \(L,U\). If \(B_L,B_U\subseteq D\) are the actual hits from the two earlier tables, the winner count is \(|D|-|B_L|-|B_U|+|B_L\cap B_U|\). In particular a head population exceeding \(|T_L|+|T_U|\) forces a pair. [Shell bijection, exact fold and count bound](../Goldbach/Research/MirroredMUR/SquareTailPairBudget.lean)

## One source wave, two proof obligations

On a Legendre shell write the address \(n=S^2+t\), with \(1\le t\le2S\). A source \(p\le S\) fires when \(t\equiv-S^2\bmod p\). On a twin slot \(k\ge1\), a source \(p\ge5\) fires on the lower or upper arm when \(6k\equiv 1\) or \(-1\bmod p\), respectively. Both descriptions use the physical origin and a specified coordinate. The native quadratic decoder \(J_p(m,h)=m^2+(p-1)h^2\) reads divisibility of \((m-h)(m+h)\). The new theorem identifies this decoder with the Goldbach project's scheduled product pulses, including the contribution of 2 and the square-onset convention, throughout the native square-horizon wing. [Product and decoder equivalence](../Goldbach/Research/MirroredMUR/TwinShellBoundary.lean#L17) · [Native two-arm horizon](../TwinPrimes/Research/TwinSquareHorizonAndSingleHitBridge.lean)

For \(m=6k,\ h=1\), reading the product through \(\lfloor\sqrt{6k+1}\rfloor\) already determines whether the two factors are prime. The same yes/no signal predicts whether \(m^2-1\) remains in \(H_{m-1}\). That integer is composite in either case. Its survival in the head makes it one of the late losses. [Twin slot at the two cutoffs](../Goldbach/Research/MirroredMUR/TwinShellBoundary.lean#L69)

| Claim | Exact obligation |
|---|---|
| Legendre | \(|H_S|>|T_S|\) for every \(S\ge4\), with the smaller cases settled. |
| Infinitely many twin primes | For every \(B\), some \(k>B\) has \((6k)^2-1\in H_{6k-1}\). |
| Binary Goldbach | For each remaining even \(E\), produce one physical lower address clear on both arms. A positive earlier-table margin on any one valid clip suffices. |

The twin transfer accounts for one specific composite address. The stronger demand for a twin in every large dyadic interval would imply twin infinitude. Infinitude itself only asks for arbitrarily large occurrences. [Legendre count equivalence](../Goldbach/Research/MirroredMUR/SquareTailPairBudget.lean#L144) · [Unbounded twin equivalence](../Goldbach/Research/MirroredMUR/TwinShellBoundary.lean#L98)

### Checks on the supplied discussion

Hagedorn's table gives \(j(41\#)=74\) and \(j(43\#)=90\). Thus a translate with 89 consecutive noncoprime integers exists for the latter prefix. The square shell starting after \(43^2\) has 86 integer addresses. In the replay, its 141 raw strikes occupied 74 addresses and left 12 primes, beginning with 1861. The proposed inference from \(43\#\gg43^2\) would require a bound on where the first sufficiently long covered block can occur relative to the prescribed square origin. Period length alone gives no such bound. The arbitrary-translate construction and the fixed square-origin test have different quantifiers. [Hagedorn, Table 1](https://hagedorn.pages.tcnj.edu/files/2022/08/Jacobsthal.pdf) · [Ford, Green, Konyagin, Maynard and Tao, Definition 1 and equations (1.2)–(1.3)](https://arxiv.org/pdf/1412.5029#page=3) · [Physical replay](Build_Audits/Goldbach_Square_Tail_Prediction_Replay_2026-11-22.txt)

| Shell | Earlier surviving semiprime products | Prime addresses in the open shell |
|---|---|---:|
| \(S=41\) | \(37\cdot47=1739,\quad41\cdot43=1763\) | 11 |
| \(S=43\) | \(41\cdot47=1927\) | 12 |

The lower twin arm \(6k-1\) excludes every pure square. On the upper arm \(6k+1=T^2\) forces \(4\mid k\). Repeated factors still occur on the lower arm, for example \(6\cdot21-1=125\). An open Legendre shell excludes pure squares by its endpoints but can contain multiples of squares. A separate exact-rational check puts the first crossing of \(\sum_{5\le p\le s}1/p>1\) at \(s=109\). This sum measures raw capacity before counting overlapping strikes. [Existing mod-24 theorem](../TwinPrimes/TwinMod24ParityExclusion.lean#L116) · [Numerical checks](Build_Audits/audit_goldbach_square_tail_budget.py)

## Predicted bilateral square phases

At physical address \(a=b+Wj\), take square centers \(u,v\) and put \(x=u^2-a,\ c=u^2+v^2-E\bmod p\). Both arms exclude a square offset whenever \(x,c-x\) are quadratic nonresidues. For an odd prime \(p\), let \(N_p(c)\) count these phases and let \(\chi\) be the quadratic character. For \(c\ne0\), Lean proves

\[
 4N_p(c)=p-2+2\chi(c)-\chi(-1).
\]

At \(c=0\) the count is \((p-1)/2\) when \(-1\) is a square and zero otherwise. In particular every target has at least \((p-5)/4\) doubly protected phases at any \(p\equiv1\bmod4,\ p\ge13\). At 13 the exact possibilities are 2, 3 and 6. For a fresh source \(p\nmid W\), this counts copy phases on each fixed base \(b\). For \(p\mid W\), all copies of that base have the same result. In any \(d\) consecutive copies, even with a partial period, the lower bound is

\[
 \lfloor d/p\rfloor N_p(c)+\max(0,(d\bmod p)+N_p(c)-p).
\]

The bounds also cover multiple square centers and the union of multiple shields on the same physical copy rail. A copy on both shortened heads with odd endpoints and both deficits protected gives a native FTDM pair. These are different stages of the prediction. A surviving square phase by itself need not pass the smaller divisors. [Physical-copy counts and FTDM receiver](../Goldbach/Research/MirroredMUR/QuadraticFoldPhases.lean)

## Consecutive target replay

For each of the 30,000 consecutive even targets from 223,093,292 through 223,153,290, the audit chose the widest of three specified, oriented shell clips by geometry alone. It froze the winner sets predicted from the smaller factor tables before reading the separate endpoint sieve. All sets matched. The whole-shell earlier-pair debit gave a positive bound at every target. The raw late-source count gave a nonpositive bound at 2,534. The tightest earlier-table bound was one at \(E=223{,}127{,}228\), from 15 head rows against at most 14 losses. All 15 were winners on that clip. [Reproducible driver](Build_Audits/audit_goldbach_square_tail_budget.py) · [Results by target rail](Build_Audits/Goldbach_Square_Tail_Prediction_Replay_2026-11-22.txt)

At \(E=223{,}093{,}292\), the selected clip gave 38 pairs, including \(111{,}538{,}249+111{,}555{,}043\). Modulo 13 alone, twelve targets lacked a jointly protected winner in their selected clip. Adding the 17-shield covered all twelve. On the entire band, at least two winners per target passed one of the two shields. This is a finite Python verification. The Lean results establish the mechanism for arbitrary qualifying inputs. The all-even prefix formally recorded in the kernel is 223,093,290. [Full receipt](Build_Audits/Goldbach_Square_Tail_Prediction_Replay_2026-11-22.txt)

The next Legendre proof target is to bound the joint loss at the actual square-origin phases strongly enough to show \(|H_S|\ge |T_S|+1\) at each \(S\). For Goldbach the corresponding comparison uses the exact union on one physical fold per prescribed \(E\). For Twin Primes the target is recurrence of the head-clear boundary row. All three existence statements remain open here. [Scoreboard](Goldbach_Proof_Path_Scoreboard.md)

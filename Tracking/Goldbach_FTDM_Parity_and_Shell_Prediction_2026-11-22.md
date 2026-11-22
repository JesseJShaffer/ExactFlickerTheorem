# Forward prediction on the Legendre shell and the Goldbach fold

22 November 2026 · Goldbach G2.20–G2.21 · Stage 11

**For every \(S\ge3\), one square-deficit test and the prime sources through \(C(S)=S+1-\lfloor\sqrt{2S+3}\rfloor\) determine the complete prime set in \(S^2<n<(S+1)^2\).** The new Lean theorem constructs that set from the physical addresses. On the two arms at an even \(E\), intersecting the lower forecast with the reflected upper forecast gives precisely the native FTDM pairs on the chosen shell clips. The existing backward-slack result measures displacement after locating a prime. The forward score now determines whether the next shell resets that slack to zero or increments it. [Shell construction and equivalences](../Goldbach/Research/MirroredMUR/ShellClockPrediction.lean) · [Received parity and pair count](../Goldbach/Research/MirroredMUR/ShellParityContinuation.lean)

## How the earlier bitmap places a later composite

Take a late odd prime source \(q\le S\) and write \(j=S-q\). Every odd multiple of \(q\) inside the shell has a cofactor \(r=q+2j+2h\). The physical endpoints give the full range

\[
   \left\lfloor\frac{j^2}{2q}\right\rfloor+1
   \ \le h\le\
   \left\lfloor\frac{2q+j(j+2)}{2q}\right\rfloor.
\]

The identities \(q+r=2(S+h)\) and \(qr+(j+h)^2=(S+h)^2\) give both the earlier pair address and the later composite's exact placement. Suppose the head through \(z<q\) has cleared and \(qr<(z+1)^3\). The cofactor must then be prime. Conversely, an earlier FTDM winner with lower endpoint \(q\) at \(2(S+h)\) produces the indicated head-clear composite at \(qr\). The earlier target is strictly smaller than \(qr\). Thus an implementation can generate every loss from the previous prime table through \(\lfloor B/(z+1)\rfloor\), where \(B=(S+1)^2-1\). Prime squares are handled inclusively by the per-address onset when a general clip crosses a shell boundary. [Earlier-frame equivalence and reciprocal factors](../Goldbach/Research/MirroredMUR/ShellClockPrediction.lean#L123)

When \(j(j+2)<2q\), equivalently \(j^2+4j<2S\), the range contains only \(h=1\). This entire group can hit only at

\[
             n=(S+1)^2-(j+1)^2 .
\]

At the entry shell \(S=q\), the only possible head-clear strike is \(q(q+2)\), exactly when \(q+2\) is prime. For example \(11\cdot13=143=12^2-1\). When the inequality fails, the floor bounds retain all additional factor midpoints. At \(S=10{,}561,\ q=8{,}363\), \(h=289\) gives \(r=13{,}337,\ n=111{,}537{,}331\) and \(h=290\) gives \(r=13{,}339,\ n=111{,}554{,}057\). Both placements occur on the same shell. [One-midpoint theorem and general range](../Goldbach/Research/MirroredMUR/ShellClockPrediction.lean) · [Exact replay](Build_Audits/Goldbach_Parity_and_Signed_Offsets_Replay_2026-11-22.txt)

## Replacing the upper source rows by square tests

For \(S\ge3\), a square deficit \((S+1)^2-n=k^2\) in the open shell gives the proper factorization \((S+1-k)(S+1+k)\). Both factors are at least two. Every odd composite whose least factor is in the one-midpoint range has just such a deficit. Taking \(t=\lfloor\sqrt{2S+3}\rfloor-2\) makes \(t(t+4)<2S\). This accounts for all sources \(S-t\) through \(S\). Consequently the prime addresses are exactly the odd \(n\) with nonsquare deficit and no proper strike through \(S-t-1=C(S)\). This proof applies throughout the shell, including the higher composite species, independently of a cube screen.

There is also a theorem for **any number \(H\ge1\) of forward square centers**. Choose any \(t\ge0\) with

\[
                  t(t+2+2H)<2SH.
\]

An odd \(n\) is prime exactly when it clears the head through \(S-t-1\) and all the proper differences of squares at \(S+1,\ldots,S+H\). At center \(m\) reject \(n=m^2-k^2\) only if \(m-k\ge2\). This guard retains prime seeds even for a window large enough to reach \(m=(n+1)/2\). The greatest admissible \(t\) is \(\lfloor\sqrt{(H+1)^2+2SH-1}\rfloor-(H+1)\), by completing the square. At \(S=10{,}561\), \(H=1,4,30,210\) give source cutoffs **10,417, 10,275, 9,795, 8,655**. All four forecasts found the same 1,101 primes. \(H\) counts successive square centers. The primorial clock continues to carry the physical wave phase separately. [Parameterized theorem](../Goldbach/Research/MirroredMUR/ShellClockPrediction.lean#L258) · [Independent endpoint comparison](Build_Audits/audit_legendre_rail_prediction.py)

## What the parity predictor reads

Write \(n=Wj+b\). For a new source \(p\nmid W\), its firing copies satisfy \(j\equiv-bW^{-1}\pmod p\). A proper obstruction contributes only after \(p^2\le n\). At a general prime power \(m=p^e\), the phase of the shell opener is \(\alpha=(S^2+1)\bmod m\) and the displacement to the following opener is \(v=(2S+1)\bmod m\). The state advances to \((\alpha+v,v+2)\bmod m\). After \(h\) shells the depth pulse at slot \(i\) fires exactly when \(\alpha+h(2S+h)+i\equiv0\pmod m\). This state uses the relevant physical copy even on a clipped wave. [Clock and exact depth pulses](../Goldbach/Research/MirroredMUR/ShellClockPrediction.lean#L17)

On a head-clear subcubic row the phase schedule through the square root gives \(\sigma(n)=-1+2\sum_p[p^2\le n,\ p\mid n]=(-1)^{\Omega(n)}\). The only possible factor counts there are one and two. On the full carrier, summing the depths of the generated FTDM support, including its residual large prime if present, gives the full \(\Omega(n)\). In particular an odd factor count at an unrestricted address can also arise from three prime contributions. For the ordinary target \(E\), the paired forecast sums \((1-\sigma(a))(1-\sigma(E-a))\) over head-clear oriented rows. This is precisely four times the native pair count, including a prime diagonal once. The insertion formula accounts for sources hitting both arms. [Full carrier, subcubic parity and fold](../Goldbach/Research/MirroredMUR/ShellParityContinuation.lean)

## P(n+1) cofactor-rail prediction

Let \(\Phi_{W,a}(u)\) count positive cofactors through \(u\) on rail \(a\bmod12\) coprime to \(W\). It has joint period \(\operatorname{lcm}(W,12)\) in its counting increments. For a fresh prime \(p>3\) the exact recurrence is

\[
    \Phi_{W,a}(u)=\Phi_{Wp,a}(u)+\Phi_{W,pa\bmod12}(\lfloor u/p\rfloor).
\]

For an owner \(q\) on physical output rail \(a\) use cofactor rail \(qa\bmod12\) and subtract the prefix at \(\max(S,\lfloor(L-1)/q\rfloor)\) from that at \(\lfloor H_{\rm end}/q\rfloor\). The correction from \(p\) therefore uses only the old wheel at the two divided endpoints. The copy, quotient and clipping remain in the theorem. [Exact rail promotion](../Goldbach/Research/MirroredMUR/RailCofactorPrefix.lean) · [Incoming v0.3a research](../research/5UP_Stage11_FTDM_RailTensor_v0_3a_Package/5UP_Stage11_FTDM_RailTensor_G6_Findings_v0_3a.md)

On the supplied 5,000 shells \(5{,}001\le S\le10{,}000\), 4,485 had a positive whole-shell margin at \(W=210\), 493 more had a positive whole-shell rail, and 22 more had a positive half-shell rail. In the consecutive extension, \(S=10{,}561\) was the first index with all eight half-shell margins nonpositive. Projecting the next source from the old wheel gave the following margins in rail order \(1,5,7,11\). All 19,152 per-source comparisons agreed with physical enumeration.

| Physical half | \(W=210\) | After \(p=11\) | After \(p=13\) |
|---|---|---|---|
| Lower | −12, −10, −6, −12 | 9, 16, 16, 9 | 23, 30, 37, 29 |
| Upper | 0, −9, −7, −28 | 21, 13, 11, −4 | 36, 29, 30, 14 |

Across 1,002 shells, the one-square forecast matched all 1,101,438 physical primality classifications. The scan covered \(3\le S\le1{,}000\) and \(S=9{,}489,10{,}561,10{,}562,19{,}610\). At \(S=5\), lowering the prescribed cutoff from 3 to 2 admits \(33\). On the entire shell at \(S=10{,}562\), the finite head retained 1,932 rows, including 1,117 primes and 815 semiprimes. On the reflected clips for the six consecutive evens from 223,132,812 through 223,132,822, the predicted pair counts in target order were \(90,53,35,82,53,47\). [Research log and replay](Build_Audits/Goldbach_Parity_and_Signed_Offsets_Replay_2026-11-22.txt)

## Signed integer slack

A separate Lean deduction from the published unconditional \(\mathrm{DHL}[50,2]\) theorem gives a fixed set of at most **151 even corrections** across all even targets, and at most **70 corrections divisible by 420** across \(420k\). For a chosen \(X\le E\), the difference \(E-X\) recurs between primes with arbitrarily large endpoints. A zero difference allows equal endpoints. A separate theorem for all even \(E\ge4\) supplies distinct odd primes \(p>q\) and one absolute bound \(C\) with \(E=p-q+X,\ 0\le X<E,\ X\le C\). The cardinal bounds specify how many correction values suffice. Their largest value remains unspecified. The Lean declarations take the analytic prime-tuple statement as an explicit input. The local external PrimeGapsLib interface also takes Bombieri–Vinogradov as an input. [Signed deduction](../Goldbach/Research/MirroredMUR/SignedDifferenceOffsets.lean) · [Finite tuple extraction](../Goldbach/Research/MirroredMUR/AdmissibleWaveOffsets.lean) · [Polymath, Theorem 3.2(i)](https://arxiv.org/pdf/1407.4897#page=8) · [Pintz, Theorem 2 on intervals of recurring consecutive gaps](https://arxiv.org/pdf/1305.6289#page=3)

## Remaining pointwise obligation

Legendre now asks whether the explicit set \(\texttt{shortShellForecast}(S)\) is nonempty at every \(S\ge3\). The two smaller cases are proved directly. Goldbach asks whether some oriented \(a\) and \(E-a\) both survive their respective predictions at each required \(E\). The forecast proves which rows survive whenever the source schedule is evaluated. A pointwise lower bound or an invariant producing at least one such row on every required carrier remains open. One specific target is the supply of odd nonsquare-deficit addresses left by the shortened head, with the same address required on the mirrored wing for Goldbach. [Native reductions](../Goldbach/Research/MirroredMUR/ShellClockPrediction.lean) · [Test and kernel receipt](Build_Audits/Goldbach_Parity_and_Signed_Offsets_Replay_2026-11-22.txt)

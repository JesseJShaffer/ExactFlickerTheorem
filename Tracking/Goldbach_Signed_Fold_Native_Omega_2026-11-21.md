# Native Ω v4 on a physical Goldbach fold

21 November 2026. The signed P-ven patch gives an exact count of the owners on a clipped bank. Native Ω v4 and the FTDM square absorber give a sharp endpoint test. On the prefix through 13, that test recognizes every prime below **6,678,671**, including the head primes themselves. The first failure at equality is proved in Lean. The remaining Goldbach question is whether the two endpoint tests succeed together somewhere on every prescribed even. [Fold theorem](../Goldbach/Research/PairedContinuation/ScreenedRotorFold.lean#L247) · [Boundary theorem](../Goldbach/Research/PairedContinuation/ScreenedRotorFold.lean#L307)

## The fifth contributor

For a positive coordinate $n$, let $R(n)=i^{\Omega(n)}$. Its values at depths 1, 2, 3 and 4 are $i,-1,-i,1$. Its square is the Liouville sign $R(n)^2=(-1)^{\Omega(n)}$. Thus the first composite which can share the prime phase $+i$ has five prime contributions. If every prime factor is at least $b$, the raw positive-imaginary test is exact for $2\le n<b^5$. The first attainable boundary is $b^5$ when $b$ is the first eligible prime. [V4 rotor](../ExactSpecies/NativeOmegaV4_QuarterTurnRotor.lean) · [Rough fifth-power theorem](../Goldbach/Research/PairedContinuation/ScreenedRotorFold.lean#L39)

On each address read the signed head through $z$, the FTDM sample's `repeatDelta`, and the imaginary part of the V4 rotor built from that sample's `bigOmega`. Accept if the head has no proper first owner, `repeatDelta = 0`, and the imaginary part is $+1$. For $n\ge2$, the repeat condition is equivalent to the absence of every prime-square divisor. It catches $p^2q$, $p^3$ and all higher repetitions as well as an isolated prime square. A prime equal to an active source has the seed classification. The signed representation therefore retains $2,3,5$ when they occur on either arm. The exactness proof uses the complete decoded sample. A partial decomposition with an unresolved cofactor supplies only a prefix rotor. [FTDM sample](../FTDM_Orthogonal_WaveModulator/FTDMPulseLocalSet.lean#L53) · [Absorber equivalence](../Goldbach/Research/PairedContinuation/ScreenedRotorFold.lean#L61) · [Signed first owners](../Goldbach/Research/PairedContinuation/SignedPvenFoldLedger.lean#L92)

Write $K_5(z)$ for the product of the first five distinct primes above $z$. A surviving composite which passes the rotor has at least five different eligible factors, so it has size at least $K_5(z)$. Their product attains the bound and passes all three tests. This gives both directions of the sharp cutoff. Each native $P_{n+1}$ step adds its one new source. For any $z\ge1$ with $E\le(z+1)^5$, five successor steps certify a sufficient product, and both folded tests recover the whole FTDM winner set on any chosen physical bank. This is a bound on the size of the head needed for this classifier. The repeat and rotor fields still require the full FTDM read. [Contributor floor](../Goldbach/Research/PrimorialContinuation.lean#L20) · [Sharpness for every five-prime prefix](../Goldbach/Research/PairedContinuation/ScreenedRotorFold.lean#L203) · [Five-step continuation](../Goldbach/Research/PairedContinuation/ScreenedRotorFold.lean#L266)

| Screened prefix | First raw composite with phase $+i$ | First such composite after the square absorber |
|---|---:|---:|
| Through 5, period 30 | $7^5=16,807$ | $7\cdot11\cdot13\cdot17\cdot19=323,323$ |
| Through 13, period 30,030 | $17^5=1,419,857$ | $17\cdot19\cdot23\cdot29\cdot31=6,678,671$ |

At $E=6,678,674$ the seed 3 and the upper complement 6,678,671 both pass the head-13 test. Their row is absent from `frameWinners` because the upper number has five distinct prime factors. Promoting the head through 17 catches it. This example locates the first false endpoint on an actual even fold. The per-arm sign matters too. At $270=105+165$, both summands are squarefree and each has three prime factors. Multiplying their imaginary components gives $+1$. Testing each component for $+1$ rejects the row. [Concrete Lean boundary](../Goldbach/Research/PairedContinuation/ScreenedRotorFold.lean#L288) · [Independent replay](Build_Audits/audit_goldbach_signed_rotor_fold.py)

## Square phases and signed owner counts

For a rough upper root $t$, the lower complement is $E-t^2$. The tier counts refer to the eight invertible lower residues modulo 30. The root column counts the residues $t\bmod30$ for which that complement still lies on the wheel. For any supplied list of rough roots, filtering by those phases gives exactly the physically eligible roots in the list. [Exact tier counts](../Goldbach/Research/PairedContinuation/SignedPvenFoldLedger.lean#L21) · [Root phase and clipping](../Goldbach/Research/PairedContinuation/SignedPvenFoldLedger.lean#L80)

| $E\bmod30$ | Square-immune lower lanes | Allowed rough root phases per complete period |
|---|---:|---:|
| 4, 10, 16, 22, 28 | 8 | 0 |
| 6, 14, 24, 26 | 7 | 4 |
| 0, 2, 8, 12, 18, 20 | 6 | 8 |

At $E=66$, the only rough upper square with $33<t^2\le63$ is $49$, and $66-49=17$ lies on the wheel. This clipped interval retains its one eligible root even though a complete period has four allowed root phases. Lower exceptional primes can be handled by the full signed ledger. For example, $52-49=3$ on the eight-immune tier. The deployed square-onset identity also transports to the lower arm. For certified consecutive primes $p<q$ and $q^2\le E$, the strictly interior interval $(E-q^2,E-p^2)$ has no reflected **prime** square. Composite roots in that interval keep their own square classification. The input certifies adjacency. [Physical example in the deployed OMC bridge](../Operations/OMC/NativeOmegaV4_OSPBridge.lean) · [Reflected square-onset theorem](../Goldbach/Research/PairedContinuation/SignedPvenFoldLedger.lean#L205)

For any finite signed carrier $T$ with $|x|\le H$, the ledger counts zero, the two unit coordinates when present, signed primes, composites first owned through $z$, and composites first owned at a prime $z<d\le\lfloor\sqrt H\rfloor$. These five cardinalities sum to $|T|$. The signed classifier checks the quotient and divisibility on its actual ray. Looking up both physical endpoints in those two owner bands recovers every filtered winner including a prime midpoint. [Measured ledger](../Goldbach/Research/PairedContinuation/SignedPvenFoldLedger.lean#L133) · [Equality on folded rows](../Goldbach/Research/PairedContinuation/SignedPvenFoldLedger.lean#L178)

## Locating a different-owner double strike from smaller frames

Suppose $x,y$ are odd semiprimes on opposite arms in the open shell $(s^2,(s+1)^2)$, with $x+y=2M$. Order their different least owners as $q<h$. Write the products $qr,hl$ in that order. Both greatest factors exceed $s$. If $l\ge r$, then $hl-qr\ge2r>2s$, exceeding the distance available in the shell. Consequently $l<r$. The two earlier prime pairs are $(q,h)=(m-u,m+u)$ and $(l,r)=(n-v,n+v)$. Crossing their factors gives

$$
M=mn-uv,\qquad |x-M|=|mv-nu|.
$$

Given the two earlier frame centers and target $M$, put $D=mn-M>0$. In wings of half-width $w<n$, the only possible smaller-frame offsets $u$ are

$$
g=\left\lfloor\sqrt{\left\lfloor mD/n\right\rfloor}\right\rfloor
\quad\text{and}\quad g+1 .
$$

Check $u>0$, $u\mid D$, $v=D/u$, both earlier FTDM rows, and the physical wing. When $m+n>2w$, at most one divisor pair passes. Indeed increasing the integer $u$ forces $v$ to fall and moves the signed radius by at least $m+n$. In a common shell with $w\le s$, the separation follows from $mn=M+uv>s^2$. The Lean receiver certifies the two least owners and membership in the off-diagonal double-hit set. [Two root candidates](../Goldbach/Research/PairedContinuation/MixedOwnerRootFold.lean#L15) · [Uniqueness](../Goldbach/Research/PairedContinuation/MixedOwnerRootFold.lean#L44) · [Earlier-frame credit](../Goldbach/Research/PairedContinuation/MixedOwnerRootFold.lean#L69)

On the 30,030-slot wings at $M=10,000,100,000$, the independent segmented sieve found 47 double strikes. Earlier prime products reproduced all 47 with different first owners and distinct frame-center pairs. One has $m=33,558,n=309,429,u=6,451,v=59,482$. Its products are $27,107\cdot368,911=10,000,070,477$ and $40,009\cdot249,947=10,000,129,523$, at radius 29,523. At $E=2,244$ the 30-slot wings instead have one same-owner credit and zero different-owner credits. [Physical test results](Build_Audits/Goldbach_Signed_Rotor_Fold_2026-11-21.json) · [Earlier same-owner example](Legendre_Shell_Factor_Geometry_2026-11-21.md#a-30-slot-fold-that-gains-a-pair)

## Proof status and next comparison

For a clipped lower bank $C\subseteq[2,M]$, let $I$ be the set of its actual endpoints, $J$ the composite addresses in $I$, and $D_C$ the off-diagonal rows hit on both arms. The proved count is

$$
\#\mathrm{winners}+|J|=|C|+|D_C|.
$$

The new results give an exact endpoint test, the measured first-owner charge, and a way to count distinct different-owner credits using earlier frames. To deduce a pair on every remaining even by this route, one still needs a prescribed-target lower bound for those populated earlier frames, together with same-owner credits, strong enough that $|C|+|D_C|>|J|$ on some bank. Choosing a large enough prefix certifies the endpoint test for every target. A positive lower bound for the intersection of the two accepted endpoint sets remains open. For Legendre, the corresponding open question is positivity on every prescribed square shell. [Physical fold balance](../Goldbach/Research/PairedContinuation/LegendreBisectionOverlap.lean#L21) · [Scoreboard](Goldbach_Proof_Path_Scoreboard.md) · [Build and replay receipt](Build_Audits/Goldbach_Signed_Rotor_Fold_Replay_2026-11-21.txt)

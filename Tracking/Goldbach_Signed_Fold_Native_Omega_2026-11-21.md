# Native Ω v4 on a physical Goldbach fold

21 November 2026. The signed P-ven patch gives an exact count of the owners on a clipped bank. Native Ω v4 and the FTDM square absorber give a sharp endpoint test. On the prefix through 13, that test recognizes every prime below **6,678,671**, including the head primes themselves. The first failure at equality is proved in Lean. The remaining Goldbach question is whether the two endpoint tests succeed together somewhere on every prescribed even. [Fold theorem](../Goldbach/Research/PairedContinuation/ScreenedRotorFold.lean#L247) · [Boundary theorem](../Goldbach/Research/PairedContinuation/ScreenedRotorFold.lean#L307)

The Goldbach changes use the deployed v1.13.1 seven-way classifier, dual-band ledger, mod-30 square law and square-onset generator. The V4 consumer imports the new rotor through its OMC bridge. All new Lean lives in the opt-in Goldbach research subfolder. [Deferred Goldbach specification](/home/nothideokuze/Downloads/astra_deferred_goldbach_consumer_spec_v1_13_1_staging.md) · [Native Ω v4 specification](/home/nothideokuze/Downloads/5up_native_omega_specification_sheet_4_0.md) · [Deployed patch notes](Astra_Deferred_Goldbach_Patch_v1_13_1.md)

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

Once $d$ owns a signed lower coordinate $x$, the same source owns $y=E-x$ exactly when $d\mid E$, $d<|y|$, and every prime below $d$ clears $y$. This predicts the common owner from the target phase, the seed exception and earlier source rows. [Same-owner synchronization](../Goldbach/Research/PairedContinuation/SignedPvenFoldLedger.lean#L236)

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

On the 30,030-slot wings at $M=10,000,100,000$, the independent segmented sieve found 47 double strikes. Enumerating prime products from smaller sources gave the 47 pairs of frame centers independently of the segmented sieve. Applying the two-candidate divisor test at those centers recovered all 47 distinct-owner hits. One has $m=33,558,n=309,429,u=6,451,v=59,482$. Its products are $27,107\cdot368,911=10,000,070,477$ and $40,009\cdot249,947=10,000,129,523$, at radius 29,523. At $E=2,244$ the 30-slot wings instead have one same-owner credit and zero different-owner credits. [Physical test results](Build_Audits/Goldbach_Signed_Rotor_Fold_2026-11-21.json) · [Earlier same-owner example](Legendre_Shell_Factor_Geometry_2026-11-21.md#a-30-slot-fold-that-gains-a-pair)

## Two successive sources on one physical prefix phase

Take a prefix period $W$, a lower address $x$, and the copies $a_j=x+jW$ at a prescribed even $E$. The reflected address is $E-a_j$. An incoming prime $p$ coprime to $W$ strikes at the lower-address residues $0$ and $E\bmod p$. These are one residue when $p\mid E$ and two otherwise. On $N\le p$ consecutive copies, each residue occurs at most once. Thus five copies suffice to clear any two incoming primes at least 5 on both arms. Four can fail. On $E=842$, $x=289$, $W=6$, the first four copies are struck by 5 or 7. The fifth gives $313+529$, where the upper endpoint is $23^2$ and the Native Omega imaginary component is zero. [Short-clip theorem](../Goldbach/Research/PairedContinuation/TwoSourceReplay.lean) · [Four-copy boundary](../Goldbach/Research/PairedContinuation/TwoSourceReplayWitness.lean)

Let $q<h$ be the next two prime sources after the prefix. Across $qh$ consecutive copies each pair of residues mod $q,h$ occurs once. If both endpoints clear the prefix and exceed $h$, the number struck on **both** endpoints by true first owners in $\{q,h\}$ is

| Target phase | Double-struck copies |
| --- | ---: |
| $q\nmid E,\ h\nmid E$ | $2$ |
| $q\mid E,\ h\nmid E$ | $h$ |
| $q\nmid E,\ h\mid E$ | $q$ |
| $q\mid E,\ h\mid E$ | $q+h-1$ |

When both primes miss $E$, one copy has lower owner $q$ and upper owner $h$. The other reverses them. This count applies at any starting address satisfying the physical clip, including the negatively signed read of the reflected endpoint. If the whole replay fits on the lower half, deleting a possible midpoint leaves at least the tabulated count minus one genuine off-diagonal double strikes. Two native prime-successor steps discharge the source-coverage assumptions for $W=\prod_{p\le z}p$. [Full-period and physical fold theorems](../Goldbach/Research/PairedContinuation/TwoSourceReplay.lean)

The prefix phase itself has a constructive choice for every midpoint $M$. Put $r=\prod_{p\le z,\ p\ \mathrm{prime},\ p\nmid M}p$. Then $1\le r\le W$, and each prefix prime divides exactly one of $M$ and $r$. Both $M-r$ and $M+r$ therefore clear the whole prefix whenever $r\le M$. The $qh$ radii $r+jW$ remain on this phase, avoid the midpoint and fit within radius $Wqh$. For every $M>h+Wqh$ the table gives their exact double-owner count without supplying a phase or a surviving slot. For the square shell centered at $M=s(s+1)$, $s>Wqh$ places both arms strictly between the consecutive squares. In particular **every shell with $s\ge2311$ contains at least two distinct off-diagonal double strikes with owners in $\{7,11\}$** on the 30-clock. Both endpoints of each such row are composite, so each row supplies one overlap credit on the bank screened through 5. Spend this credit before promoting 7 and 11. After promotion, the same theorem uses the next two sources on the new bank when its wavelength fits. [Every midpoint and every fitting shell](../Goldbach/Research/PairedContinuation/PrimorialShieldReplay.lean)

For an arbitrary clip let $S_p$ be the copy indices struck on either arm by $p$. Charge $S_p$ after removing its intersections with selected smaller-source rows on the same strand. The first source striking an index always charges it. Selecting all earlier rows charges each lost copy exactly once. For $p\ge N$, **one earlier source per shared copy suffices to reproduce its exact first-incidence charge**, hence at most two sources, or one when $p\mid E$. This bounds how many earlier comparisons need to be retained. Selecting them still requires knowing which sources occupy those addresses. Summing the positive parts of the resulting lower bounds across admissible prefix phases gives a lower bound on actual FTDM pairs in the same physical interval once the tail covers its square root. This use of a head-clear subbank counts toward the full FTDM frame, which also contains eligible prime seeds and the diagonal. [Exact predecessor bound and all-phase sum](../Goldbach/Research/PairedContinuation/TwoSourceReplay.lean)

At $E=2{,}000{,}002{,}000{,}002$, the strand $a_j=1{,}000{,}000{,}998{,}091+30j$ with $0\le j<64$ costs 220 raw strikes through the square-root cutoff $1{,}000{,}000$. Crediting at most two earlier sources per incoming prime reduces the charge to 59, giving five pairs. Explicit Lucas witnesses verify all five in Lean at indices 16, 44, 45, 56 and 60. Both endpoints lie in $(1{,}000{,}000^2,1{,}000{,}001^2)$. On all six admissible base phases at this even the same limited comparison certifies at least 12 pairs. Charging first incidences exactly counts 19. [Five checked pairs](../Goldbach/Research/PairedContinuation/TwoSourceReplayWitness.lean) · [All six targets and replay details](Build_Audits/Goldbach_Two_Source_Replay_2026-11-21.json)

## Proof status and next comparison

For a clipped lower bank $C\subseteq[2,M]$, let $I$ be the set of its actual endpoints, $J$ the composite addresses in $I$, and $D_C$ the off-diagonal rows hit on both arms. The proved count is

$$
\#\mathrm{winners}+|J|=|C|+|D_C|.
$$

The new results give an exact endpoint test, the measured first-owner charge, and a way to count distinct different-owner credits using earlier frames. To deduce a pair on every remaining even by this route, one still needs a prescribed-target lower bound for those populated earlier frames, together with same-owner credits, strong enough that $|C|+|D_C|>|J|$ on some bank. Choosing a large enough prefix certifies the endpoint test for every target. A positive lower bound for the intersection of the two accepted endpoint sets remains open. For Legendre, the corresponding open question is positivity on every prescribed square shell. [Physical fold balance](../Goldbach/Research/PairedContinuation/LegendreBisectionOverlap.lean#L21) · [Scoreboard](Goldbach_Proof_Path_Scoreboard.md) · [Build and replay receipt](Build_Audits/Goldbach_Signed_Rotor_Fold_Replay_2026-11-21.txt)

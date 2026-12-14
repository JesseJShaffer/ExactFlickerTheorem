# V13 donor surplus on the reflected lower rail

Across the twelve frozen rows there are 5,702 eligible donor addresses and 4,760 obstructions. The 942 remaining addresses have prime lower endpoint and a semiprime or prime-square upper endpoint. A wide first-owner row can have zero remaining addresses, even at a factorial anchor with every prime cofactor clearing 6. A separate construction makes all three successive frames fail with primitive linear forms. Neither obstruction applies to the global PA–PA count across the number line.

## Physical carriers

Put \(E=2M\). For a prime \(\ell>3\) with \(\ell^2>M-1\), let
\[
 A=\max(\ell,\lfloor M/\ell\rfloor+1),\qquad
 U=\lfloor(E-3)/\ell\rfloor,\qquad
 P=\{k\text{ prime}: A\le k\le U\},\quad x=E-\ell k.
\]
Let \(D_6\) retain \((x,6)=1\), and let \(O\) retain its composite \(x\). The quantity computed is \(W=|D_6|-|O|\). If the mission's “prime reflected partner” includes the boundary prime 3, add the indicator for prime \(k=(E-3)/\ell\) in the rail with integral quotient. All historical and extended benchmarks have zero such correction. For \(M=19,\ell=5,k=7\) one has \(x=3\) and a unit correction.

For \(M\equiv0\pmod3\), \(D_6=P\). For the other two phases exactly one of the two *residue classes* of \(k\) survives. The actual class counts need not agree. At \(M=2,097,154,\ell=1,451\), the donor count is 95 of 189. At \(M=1,000,000,007\) it is 1,473 of 2,935. The donor address corresponds to \((x,\ell k)=(\mathrm P_A,\mathrm P_B)\) for \(k>\ell\) or \((\mathrm P_A,\mathrm{SQ}_A)\) for \(k=\ell\). The prime cofactor and the reflected prime live on different coordinate axes from a physical Goldbach PA–PA pair summing to \(E\).

## Unconditional fourth-root and frame identities

Let \(B=M-1,\ z=\lfloor B^{1/4}\rfloor\). Retain \(x\) with no head-prime strike \(p\mid x,\ p\le z,\ p^2\le x\) inside \(D_6\). This includes small prime seeds. For each surviving address count the distinct proper tail strikes \(h=\#\{p>z:p\mid x,\ p^2\le x\}\). Set \(M_i=\sum\binom{h}{i}\), \(i=0,1,2\). Let \(Q\) count head-cleared \(x=p^2t\) with *distinct* primes \(p,t>z\). The pointwise contribution to \(M_0-M_1+(2M_2+Q)/3\) is 1 for primes and 0 for every composite. The only possibilities for a composite are a semiprime, prime square, prime cube, repeated triprime or squarefree triprime. In either triprime all distinct factors are proper because any two factor occurrences exceed \(\sqrt B\) in product. Thus the last two types have respectively \(h=2,3\). The preceding three have \(h=1\). In particular
\[
 W=M_0-M_1+(2M_2+Q)/3,\qquad
 W\ge M_0-M_1+\left\lceil 2M_2/3\right\rceil.
\]
The loss in the integer lower bound is exactly \(\lfloor Q/3\rfloor\) **per row**.

The calculation intersects prime-cofactor heads through \(\sqrt U\) and reflected head clocks by complete-period CRT and original-phase remainder. The rank-one counts use independently clipped \(p^2\) onsets and the retained seeds. For a proper pair \(p<q\), any hit is \(x=pqt\) with prime \(t>z\). Since \(pq>\sqrt B\), \(t<\ell\). Hence the physical congruence \(t\equiv E(pq)^{-1}\pmod\ell\) has at most one candidate. Apply the true lower/upper clips and \(q^2\le x\), test \(t\) and the implied \(k\) for primality, and increment \(M_2\). Each \(t\in\{p,q\}\) increments \(Q\) once. The single-row verification also counts prime pairs of coordinates by a separate direct trial-division oracle. Production uses periods and clipped congruences. Trial division and the bounded verification examples still require finite computational work. All prime horizons and upper owners come from physical endpoints.

For any three eligible frames at fixed \(\ell\), intersect their three intervals and call the resulting common prime-cofactor count \(n\). Every address clears 3 in exactly two frames. Let \(B_2\) count addresses composite on both of those frames and \(P_2\) count addresses prime on both. The third frame is discarded by the modulo-3 donor rule. Then
\[
 \sum_{i=0}^2 W(M+i,\ell)\ \ge\ n-B_2+P_2\ \ge\ n-B_2.
\]
The left inequality is equality after adding the separately counted exterior donor surplus to the right-hand side. The independent calculation finds \(B_2\) by summing the three pairwise co-obstruction cardinalities on their common address. For each pair, use a joint CRT count with neither, first, second or both lower endpoints screened for primality, and combine with coefficients \((1,-1,-1,1)\). Proper edge seeds are restored. The pair starting at \(M\equiv1\pmod3\) with successive frames has exactly zero simultaneous obstructed addresses. On the other shared pairs the unlucky endpoints may be composite with different owners. Disjointness at the level of a single owner does not imply disjointness of the union.

## Exact finite receipts

| Midpoint | Owner | Prime cofactors | Donors clearing 6 | \(M_0\) | \(M_1\) | \(M_2\) | \(Q\) | Obstructions | Surplus |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|2,097,153|1,451|189|189|74|41|6|0|152|37|
|2,097,153|1,453|187|187|72|51|13|1|157|30|
|2,097,153|1,459|185|185|78|45|4|1|149|36|
|2,097,154|1,451|189|95|44|28|6|0|75|20|
|2,097,154|1,453|187|93|39|21|3|0|73|20|
|2,097,154|1,459|185|92|37|21|6|0|72|20|
|111,546,646|10,567|1,084|543|174|100|21|0|455|88|
|111,546,646|10,589|1,080|538|195|114|24|0|441|97|
|111,546,646|10,597|1,076|540|185|124|29|2|459|81|
|111,546,648|10,567|1,084|1,084|345|184|24|0|907|177|
|111,546,648|10,589|1,080|1,080|336|205|45|0|919|161|
|111,546,648|10,597|1,076|1,076|345|203|49|1|901|175|
|**Historical total**||**7,602**|**5,702**|**1,924**|**1,137**|**230**|**5**|**4,760**|**942**|
|1,000,000,007|31,627|2,935|1,473|407|263|66|0|1,285|188|
|1,000,000,008|31,627|2,935|2,935|986|633|160|1|2,475|460|

The historical total counts row-address incidences. The rowwise \(Q\)-free integer lower bounds already recover every listed surplus. The five corrections in the historical rows give total \(5/7,602\) relative to their cofactor incidence count.

| First midpoint | Owner | Common \(n\) | Both obstructed in pairs (01,02,12) | Guaranteed \(n-B_2\) | Both prime | Full three-frame surplus |
|---:|---:|---:|---|---:|---:|---:|
|2,097,153|1,451|189|60,52,0|77|4|81|
|2,097,153|1,453|187|58,65,0|64|4|68|
|2,097,153|1,459|185|58,60,0|67|5|72|
|111,546,646|10,567|1,084|0,382,377|325|26|351|
|111,546,646|10,589|1,080|0,377,375|328|25|353|
|111,546,646|10,597|1,076|0,387,368|321|21|342|
|1,000,000,006|31,627|2,935|0,1074,1070|791|57|848|

All seven have zero exterior contribution. Each guaranteed count uses finite simultaneous obstruction information on its physical row.

## An asymptotic estimate with its denominator specified

For an interval of length \(H\) and actual largest reflected endpoint \(X\le M-1\), a counted repeated prime satisfies \(z<p\le\sqrt{X/(z+1)}\). Since \(p<\ell\), its square selects one class \(k\equiv E\ell^{-1}\pmod {p^2}\). Discarding the cofactor primality and other vetoes gives the unconditional bound
\[
 Q\le\sum_{z<p\le\sqrt{X/(z+1)}}\left(1+\lfloor(H-1)/p^2\rfloor\right)
 \ll H/z+\sqrt{X/(z+1)}.
\]
The sum is empty when the upper cutoff is below the first eligible prime. For any fixed successor index above \(\sqrt{M-1}\), the new block certificate gives the denominator without the prime number theorem. Let \(c=1.00101\). The direct-prime certificate gives \(\vartheta(c^2y)-\vartheta(y)\gg_c y\) for every sufficiently large \(y\), hence \(\gg_c y/\log y\) distinct primes in \((y,c^2y]\). If block endpoints are restricted to square indices, rounding \(\sqrt y\) changes the prime log mass by at most \(O_c(\sqrt y\log y)=o(y)\). At \(y=\sqrt{M-1}\), this eventually places every fixed-index successor below \(1.01\sqrt M\), since \(c^2<1.01\). For any such owner the whole interval \([1.1\sqrt M,1.2\sqrt M]\) lies between the physical cofactor clips: the lower clip is at most \(1.01\sqrt M+O(1)\), and the upper clip is at least \((2/1.01)\sqrt M-O(1)\). Use the certificate a second time at \(y=1.1\sqrt M\); since \(1.1c^2<1.2\), every prime so counted is a valid cofactor. Consequently \(|P|\gg\sqrt M/\log M\) and
\[
 Q/|P|=O(M^{-1/8}\log M)\longrightarrow 0 .
\]
The prior direct ratio \(c=1.0042\) also satisfies both numerical constraints and suffices for this argument. The conclusion is asymptotic with no explicit onset supplied by these block certificates. The progression bound itself holds on thin rows too, but the little-o comparison there needs control of the prime-cofactor denominator. [Direct block derivation and certificate](../blocks/BLOCK_FLOOR.md)

As an optional stronger description of the denominator, the prime number theorem gives \(\ell/\sqrt M\to1\) for fixed successor index, whence \(|P|\sim\sqrt M/\log\sqrt M\). The two uses of the project’s fixed-ratio certificate already prove the displayed error estimate. [NIST DLMF 27.12](https://dlmf.nist.gov/27.12)

## Direct comparison with Run 36

We inspected the Run 36 W2 producer and its JSON. Its \(N_y\) counts lower primes \(x>\sqrt E\) in the specified carrier whose upper partners have cleared the small head through the first prime with fourth power at least \(E\). Its \(H\) is the *incidence count* of upper middle primes through \(\sqrt E\), without a separate \(q^2\le E-x\) clip. The source report gives \(H/N_y=11,455/17,373\) on its three sampled G1.4 blocks at \(E=75,562,772\). The dyadic reference 0.6858365440 is a comparison value. The log reports finite drift and keeps the pointwise inequality open. [Run 36 producer](https://drive.google.com/file/d/1rhDCuDkBdM9PnOXUiz75RaUGblA7hEzk/view) · [Run 36 receipt](https://drive.google.com/file/d/1FOnnqTu-_HB2fRmqEVHgay9UYt2cjps4/view) · [Run 36 research log](https://docs.google.com/document/d/1VvDG12aOz2Dy_0NIPzRVjYgZ72r31yzL/edit)

On the identical V13 address slice method, impose \(x>\sqrt E\) first. Every surviving prime lower partner of \(\ell k\) contributes one upper hit at \(\ell\) and a second exactly when \(\ell<k\le\sqrt E\). Its upper head is already clear. The combined historical same-address Run 36 count is therefore \(1,316/942\), exceeding the dyadic reference by \(1,316/942-0.6858365440\). These rows deliberately select an upper composite. The reflected *lower proper* first-moment ratio is \(1,137/1,924\), and its own exact unweighted prime yield is \(942/1,924\). A subtraction between these three ratios cannot be promoted to a global Goldbach margin. The JSON records the rational comparison on each eligible row. Source SHA-256 fingerprints are `e7efee798f8f236140e156de9ffb46357916d74594c531988ab931de504d5e61` (producer) and `3af0e339f456a37a7ac6946361a06997c25eebc3c6392da16d70141777e6b700` (receipt).

## Counterexamples and the remaining scope

**Wide first-owner rows.** For any prime \(\ell\equiv2\pmod3,\ \ell>3\), take \(M=\ell^2\). The prime cofactor rail is \(\ell+1\le k\le2\ell-1\). The lower endpoint \(\ell(2\ell-k)\) can only be prime when \(k=2\ell-1\), which is divisible by 3. Thus \(W=0\). Even on a full-clearance factorial anchor, for every prime \(\ell\equiv4\pmod {15}\) with \(\ell\ge19\), take \(M=\ell(\ell-1)\). This is the first eligible owner, \(3\mid M\), and \(\ell\le k\le2\ell-3\). The single possible reflected-prime cofactor \(2\ell-3\) is divisible by 5. At \((M,\ell)=(342,19)\), all four prime cofactors clear 6 and all four are obstructed. Dirichlet's theorem makes both families unbounded. [MIT, Dirichlet's theorem on primes in arithmetic progressions](https://ocw.mit.edu/courses/18-785-number-theory-i-fall-2021/mit18_785f21_lec18.pdf)

**Primitive three-frame rows.** For any prime \(\ell>121\), take \(2M=\ell^2+115\). At each of the three frames the only cofactor is \(k=\ell\), giving reflected endpoints \(115,117,119\). Each is composite. As a multiple-address check, \(M=3,319,\ell=73\) has prime cofactors \(73,79,83,89\), with donor counts \(2,2,4\) and obstructions \(2,2,4\) in its three frames. All three have \((\ell,2(M+i))=1\).

The absolute width in the primitive counterexample is freely prescribable. For any positive integer \(h\), choose distinct odd primes \(s_{j,i}\) for \(0\le j\le h,\ 0\le i\le2\). Choose a prime \(\ell\) sufficiently large compared with \(h\), the largest selected prime, and twice their product. Use CRT to choose an integer \(L\), of parity making \(\ell(\ell+h)+L\) even, with
\[
 L\equiv-\ell(h-j)-2i\pmod{s_{j,i}}
\]
for all pairs, and \(\max s_{j,i}<L<\ell-5\). Such a representative exists once \(\ell\) exceeds the modulus plus the two endpoint cushions. Define \(2M=\ell(\ell+h)+L\). Taking \(\ell\) sufficiently large ensures \(M+i<\ell^2\) in each frame. Its cofactor interval is exactly \([\ell,\ell+h]\). Each reflected value at \(k=\ell+j\) exceeds and is divisible by \(s_{j,i}\). All three upper-owner forms are primitive since \(0<L+2i<\ell\). The cofactor carrier contains at least the prime \(\ell\). Thus a lower bound on absolute width alone cannot ensure positive three-frame surplus; this construction does not force a prescribed *density* or number of prime cofactors. These primitive constructions use an arbitrary eligible owner. They do not assert failure for the first successor. The rails constructed here are thin relative to \(\ell\).

The unrestricted single-row strict surplus in the assignment is false. Primitive rows with a quantitative relative width and suitably combined ownership still need a positive correlated prime-supply argument. The fourth-root identity retains the exact parity-sensitive pair correlations; a sieve density on either leg, taken alone, does not supply them. The global native PA–PA receiver additionally needs a transfer into its strict lower/upper composite union inequality on the full carrier. This report supplies no such transfer or universal Goldbach conclusion.

## Replay

Run `python -B donors.py` in this directory. It regenerates every count and compares the complete JSON byte-for-byte. `crt_sets.py` reuses the earlier V13 clipped-progression and CRT cardinality routines. The standard-library check generates the upper rows dynamically and uses an independent finite literal oracle for each single-row prime count and all four strike and repetition statistics. The displayed ratios concern nonempty carriers only. Empty reciprocal rails have zero cardinalities, and the three-frame benchmark requires a nonempty common interval. The current source-level Run 36 comparison reads the stated producer and receipt; reproducing the entire external Run 36 laboratory is outside this local verifier.

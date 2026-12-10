# Primorial bisection, factor frames and folded FTDM counts

21 November 2026. The shell is the open interval \(I_s=(s^2,(s+1)^2)\), with \(2s\) integer addresses. A particularly useful consequence of choosing a primorial as the clock is that a composite on each side of the midpoint can remove the *same* radius. The smaller even \(204\) supplies such an overlap on the 30-slot wings at \(E=2244\).

## A 30-slot fold that gains a pair

Take \(E=2244\), midpoint \(M=1122\), and width \(W=5\#=30\) on either side. Each half has five 6-cycles and one 30-cycle. The midpoint is tested separately from the two wings. In shell \(33^2<n<34^2\), clear the source primes through \(\lfloor\sqrt[3]{1155}\rfloor=10\) on both arms. The four remaining radii have these physical addresses.

| Radius | Lower endpoint | Upper endpoint |
|---:|---:|---:|
| 1 | \(1121=19\cdot59\) | \(1123\) prime |
| 11 | \(1111=11\cdot101\) | \(1133=11\cdot103\) |
| 25 | \(1097\) prime | \(1147=31\cdot37\) |
| 29 | \(1093\) prime | \(1151\) prime |

The four composite addresses occupy three radii. The double strike at 11 is available from \(2244/11=204=101+103\) on the earlier FTDM frame. There are four candidate radii, four physical owner charges and one overlap, hence one winning radius. It gives \(1093+1151=2244\). This calculation preserves which side, factor and radius supplied each charge. [Folded FTDM theorem](../Goldbach/Research/PairedContinuation/LegendreBisectionOverlap.lean#L73) · [Earlier-even credit](../Goldbach/Research/PairedContinuation/OverlapCredit.lean#L20) · [Replay](Build_Audits/audit_legendre_factor_geometry.py)

The time unit can be \(W=p\#\) or \(m!\) integer ticks. Translation by \(W\) gives identical phases for each modulus dividing \(W\). A modulus \(d\) outside that set advances by \(W\bmod d\) at the next block and returns after \(d/\gcd(W,d)\) blocks. A \(2W\)-interval bisects into two complete periods. Promotion from a primorial width \(W\) to \(p_{\rm next}W\) enumerates \(p_{\rm next}\) consecutive copies, each with its physical quotient and incoming phase. For Goldbach, reflect at the actual target by sending \(x\) to \(2M-x\). The two wings \([M-W,M)\) and \((M,M+W]\) have leftmost addresses \(W+1\) apart. Reflection reverses their order, pairing left offset \(j\) with right offset \(W-1-j\). The midpoint has its own slot. [Full-block and phase counts](../Goldbach/Research/PairedContinuation/LegendrePrimorialFrameShield.lean#L216) · [Clock conventions and higher-power channels](Legendre_Shallow_Void_Review_2026-11-21.md#bisection-on-the-ftdm-clock)

## How many early frames fit in a square shell

Write an odd factor rectangle as \(n=qr=t^2-u^2\), with \(t=(q+r)/2\) and \(u=(r-q)/2\). At fixed integer half-gap \(u\), there is at most one center in the open shell. The first eligible square gives

\[
t=\lfloor\sqrt{s^2+u^2}\rfloor+1.
\]

Indeed \(t-1\ge s\) and \(s^2+u^2<t^2<(s+1)^2+u^2\). The distance between these consecutive center squares is at least \(2s+1\). Let \(A_B\) consist of the addresses with any integer rectangle in frames \(s+1\) through \(s+B\). Each such address comes from a positive \(u\) in the range

\[
1\le u\le D_s(B)=\left\lfloor\sqrt{\max(0,2sB+B^2-1)}\right\rfloor,\qquad |A_B|\le D_s(B).
\]

Constructing this set allows different rectangles to produce the same number. Its cardinality charges that number once. If \(2(s+B)\le s^2+1\), every address in \(A_B\) has two proper factors, so deleting these addresses preserves every prime in the shell. This bound applies before any choice of rail, owner or clipped endpoint set. [Center, catalog and composite-only proof](../Goldbach/Research/PairedContinuation/LegendreShellFactorGeometry.lean#L19)

For a physical period \(0<W\le s\) and phase set \(C\subseteq[0,W)\) of size \(a\), choose \(B=\lfloor sa^2/(12W^2)\rfloor\). In each complete period there are exactly \(a\) selected offsets. Across the shell at least \(sa/(2W)\) selected addresses remain outside \(A_B\). The proof uses \(D_s(B)^2\le3sB\) and \(\lfloor2s/W\rfloor W\ge s\). This choice works on an individual rail with its own measured density. The incoming phases of higher-power or successor channels can be retained when forming the mask. At the fixed 420 period, there are 24 residues on each active mod-12 rail that clear 5 and 7. For every \(s\ge210\), each of rails \(1,5,7,11\) has at least \(s/140\) such addresses outside \(A_{\lfloor s/1000\rfloor}\). These are survivors of a specified set of owners. [Adaptive period](../Goldbach/Research/PairedContinuation/LegendreShellFactorGeometry.lean#L138) · [Four-rail bound](../Goldbach/Research/PairedContinuation/LegendreShellFactorGeometry.lean#L190)

## Exact counts down to the square-root cutoff

Every ordered product of two primes in \(I_s\) satisfies \(q\le s<r\). Put \(b=\lfloor s^2/r\rfloor\). The multiplier at parity \(e=q\bmod2\) is forced to be \(q=b+1+((b+1+e)\bmod2)\). Thus a fixed greatest prime \(r\) has at most one address of each multiplier parity. For \(s\ge4\), it has at most one semiprime address across both parities. At \(s=3\), \(10=2\cdot5\) and \(15=3\cdot5\) both occur. Keeping the parity in the key covers that case. The full-shell audit includes prime seeds 2 and 3 and factors all even and odd addresses. The singleton 1 is outside every shell considered here. A selected rough subset additionally obeys its stated coprimality conditions. [Quotient and seed rules](../Goldbach/Research/PairedContinuation/LegendreShellFactorGeometry.lean#L198) · [Project species definitions](../../ES_Zeros/Notes/ExactExtract.md) · [Historical GPF quotient bands, pp. 6–7](../_a_NOTES/Conversations/IdeasConvoContinued.pdf#page=6)

For any selected \(T\subseteq I_s\) with upper endpoint \(H<(z+1)^3\), take the FTDM Band-1 survivors on \(T\) through \(z\). Equivalently in the formula below, require \(T\) itself to lie in that survivor set. A remaining composite has LPF \(z<q\le s\) and prime quotient \(r=n/q>s\). Enumerate the primes \(s<r\le H/(z+1)\) and test the two forced multipliers, retaining the physical membership \(qr\in T\). Write \(K(T)\) for this set of occupied greatest-factor columns. Under the proper-factor condition on \(B\), Lean gives the exact partition

\[
|T|=|\{n\in T:n\text{ prime}\}|+|T\cap A_B|+|K(T\setminus A_B)|.
\]

Here the native WaveShear theorem supplies the unique least owner and prime cofactor. The square-root screen through \(s=\lfloor\sqrt n\rfloor\) decides the remaining primality question. An independent species certificate assigning every composite on \(T\) to two primes also gives the column count outside the cube-rough hypothesis. This preserves the distinction between exact placement of all occupied columns and existence of an unoccupied slot. [FTDM extraction](../Goldbach/Research/PairedContinuation/LegendreShellFactorGeometry.lean#L314) · [Partition](../Goldbach/Research/PairedContinuation/LegendreShellFactorGeometry.lean#L343) · [Two-prime species input](../Goldbach/Research/PairedContinuation/LegendreShellFactorGeometry.lean#L274)

For a prescribed \(E=2M\), let \(C\subseteq[2,M]\) be any physical bank of lower slots, including a possible midpoint, and \(T=C\cup(2M-C)\) its endpoints. Suppose they share a square shell and satisfy the conditions above. Let \(O\) count the slots \(a<M\) for which both endpoints are composite. The exact native FTDM identity is

\[
|C\cap\mathrm{frameWinners}(E)| + |T\cap A_B|+|K(T\setminus A_B)|=|C|+O.
\]

The midpoint is an eligible row. Its composite charge occurs once and contributes zero to \(O\). A lower bound for \(O\) follows by lifting actual smaller pairs \(E/q=k+\ell\) for primes \(q\mid E\) with \(q\le k\le\ell\) and \(qk\in C\setminus\{M\}\). Distinct least owners give disjoint credits. The result also applies to clipped primorial or factorial wings and arbitrary specified even families. If the selected wings cross a square boundary the physical fold identity still holds, and the owner costs can be counted on the disjoint shell pieces with separate square-boundary charges. The single-shell Lean owner theorem takes one common shell. [Physical fold](../Goldbach/Research/PairedContinuation/LegendreBisectionOverlap.lean#L21) · [Smaller-even FTDM receiver](../Goldbach/Research/PairedContinuation/LegendreBisectionOverlap.lean#L89)

The entire overlap bitmap can also be read from the generated factor addresses. Let \(D\) be the union of \(T\cap A_B\) and the product addresses of the later columns. Every winning slot is precisely an \(a\in C\) with both \(a,2M-a\) outside \(D\). Every off-diagonal double strike is precisely an \(a\in C\setminus\{M\}\) with both addresses in \(D\). These are equalities of physical sets. The calculation uses the prime list for the smaller factors and the generated rectangles. It recovers the different-LPF overlaps as well as the same-LPF ones. [Exact address reconstruction](../Goldbach/Research/PairedContinuation/LegendreBisectionOverlap.lean#L116) · [Both FTDM bitmaps](../Goldbach/Research/PairedContinuation/LegendreBisectionOverlap.lean#L147)

## Reciprocal power strikes

For fixed positive cofactor \(v\) and exponent \(k\ge2\), at most one base \(d\) can give \(v d^k\in I_s\). For \(k=2\), once \(vd^2>s^2\) one has \(vd>s\), so the next square multiple is at least \(v(2d+1)>2s\) away. Higher powers satisfy the same uniqueness by factoring out \(d^{k-2}\) and using monotonicity. For \(H=s^2+2s\), the number of addresses in any subset each having some divisor \(d^k\) with \(d>Z\) is at most

\[
\sum_{Z<d\le Y}\left(\left\lfloor H/d^k\right\rfloor-\left\lfloor s^2/d^k\right\rfloor\right)
+\left\lfloor H/(Y+1)^k\right\rfloor .
\]

The last summand counts eligible cofactors for large bases, each charged at most once. The bases may be composite. This also bounds the prime-base \(X^k\) pulses. Taking \(Y=\lfloor H^{1/(k+1)}\rfloor\) and summing \(d^{-k}\) by the integral bound gives \(O_k(s/Z^{k-1}+s^{2/(k+1)})\) for \(Z\ge1\). The finite sum inequality is in Lean. [All-exponent power cap](../Goldbach/Research/PairedContinuation/LegendreShellPowerTail.lean#L37)

## What a sufficiently large miss would require

The following are paper deductions using published short-interval theorems. The Lean modules above prove the finite geometric inequalities and FTDM transfers. No effective onset is claimed for the analytic deductions.

**Legendre.** Iwaniec and Laborde's weighted sieve gives \(\gg x^{9/20}/\log x\) integers with at most two prime factors in \((x-x^{9/20},x]\). Their Lemma 1 and the positive final weight give the quantitative form. In (3) each term screens at least to \(D^{1/6}\), including the prime indexing a subtraction. Restricting to addresses with no smaller prime divisor preserves that weight, so Lemma 1 gives the same lower bound on this restricted support. At \(\theta=9/20\), (19) permits \(\log D/\log x\) arbitrarily close to \(19/35\), hence \(D^{1/6}>x^{1/12}\) with fixed slack. [Iwaniec and Laborde, sifting weights](https://www.numdam.org/article/AIF_1981__31_4_37_0.pdf#page=4) · [Choice of parameters and positive lower bound](https://www.numdam.org/article/AIF_1981__31_4_37_0.pdf#page=19)

Inside \(I_s\), place disjoint intervals with endpoints spaced \(2\lceil((s+1)^2)^{9/20}\rceil\) apart. There are \(\gg s^{1/10}\) and their lengths are comparable to \(s^{9/10}\). Altogether there are \(\gg s/\log s\) prime or two-prime addresses with least factor greater than \(s^{1/6}\). The four active rails are pooled here. The preceding square-tail bound can also delete all addresses with a repeated factor on this rough support at a cost \(O(s^{5/6}+s^{2/3})\). With \(B=\lfloor s/\log^4s\rfloor\), all first \(B\) frames combined cost \(O(s/\log^2s)\). In a prime-free shell the remaining \(\gg s/\log s\) addresses must therefore be distinct products with

\[
s^{1/6}<q\le s<r,\qquad r-q\gg s/\log^2s,\qquad 2(s+B)<q+r\ll s^{11/6}.
\]

Their greatest primes are distinct. Each fixed earlier half-sum \(t=(q+r)/2\) can receive at most \(1+\lfloor 2s/(2\lfloor\sqrt{2sB+B^2}\rfloor+1)\rfloor=O(\log^2s)\) of them. Indeed the half-gaps occupy an interval of squared width at most \(2s\) and increase in steps of at least one. Thus a miss would require \(\gg s/\log^3s\) distinct smaller even FTDM frames with actual pairs. The prime factors \(q,r\) witness the earlier even \(q+r\) at the exact product address \(qr\). [Late-frame FTDM witness and capacity](../Goldbach/Research/PairedContinuation/LegendreShellFactorGeometry.lean#L364)

**Goldbach.** For every sufficiently large even \(E\), Cai and Lu prove \(\gg U/\log^2E\) representations \(E=p+P_2\) with both terms within \(U=E^{0.972}\) of \(E/2\). Their singular factor has a positive absolute lower bound. On a binary miss each reflected \(n=E-p\) is a product of two odd primes. The band meets \(O(U/\sqrt E+1)\) square shells and has as many possible square boundaries. Discard the boundaries and the first \(B_s=\lfloor s/\log^6E\rfloor\) factor frames in each shell. The latter cost \(O(s/\log^3E)\) per shell, or \(O(U/\log^3E)\) across the band. [Cai and Lu, theorem (1.1)](https://matwbn.icm.edu.pl/ksiazki/aa/aa91/aa9142.pdf#page=1)

It follows that \(\gg U/(\sqrt E\log^2 E)\) different shells each contain \(\gg\sqrt E/\log^2E\) of the remaining products. To see both counts, choose a sufficiently small constant in the per-shell threshold. All below-threshold shells together then hold at most half the total mass, and each other shell has \(O(\sqrt E)\) physical addresses. Within each such shell the greatest primes are distinct. Since a single half-sum can supply only \(O(\log^3 E)\) late products there, each such shell needs \(\gg\sqrt E/\log^5 E\) distinct smaller witnessed evens \(F=q+r>2(s+B_s)\). For sufficiently large \(E\), \(F\le\sqrt n+n/3<E/2\). Both \(E-q\) and \(E-r\) would have to be composite on that miss. This gives many physically placed earlier inputs at one *prescribed* target. It still permits every reflected candidate at that target to be covered.

## Replay and remaining comparison

The independent factorization and the P(n+1) source generator agree on 268 shells. At \(s=100{,}000\), the cube-rough count is \(14{,}581=8{,}668+61+5{,}852\), for primes, early rectangles and late GPF columns respectively. There are 5,839 distinct earlier half-sums for those 5,852 late products. On each active rail at least 11,302 addresses survive the 420 prefix and the first 100 factor frames. On a 60,060-period mask the adaptive rule selects 19 frames and the smallest remaining rail has 9,536 addresses. [Full ledger](Build_Audits/Legendre_Shell_Factor_Geometry_2026-11-21.csv)

At \(E=20{,}000{,}200{,}000\), the two 30,030-slot wings have 321 bilateral cube-rough rows, 236 physical composite endpoints and 47 off-diagonal double strikes. They give \(321+47-236=132\) winning radii. A separate, wider reflected bank seeded by earlier primes has 650 rows, one early composite and 235 late composites, giving 414 pairs on that bank. One pair, \(10{,}000{,}002{,}647+10{,}000{,}197{,}353=20{,}000{,}200{,}000\), has explicit Lucas certificates checked in Lean and both endpoints lie in \(I_{100000}\). [Kernel-checked pair](../Goldbach/Research/PairedContinuation/LegendreShellFactorGeometry.lean#L463) · [Build and replay receipt](Build_Audits/Legendre_Shell_Factor_Geometry_Replay_2026-11-21.txt)

For a universal Goldbach proof by this fold, it suffices to find, at each remaining even, a clipped bank for which row supply plus certified overlap exceeds the two catalog costs. For a universal Legendre proof by this route, at each remaining shell one needs a populated phase set with at least one address outside its full catalog. The first-frame bound is uniform, the two catalog counts are exact, and the published lower bounds allow the remaining products to occupy every candidate. The specific comparison to pursue is a lower bound for the number of different-LPF double strikes forced by the reflected column addresses as the next prime enters. At shell 100,000 all 47 double strikes on the two 30,030-slot wings have different least owners on their two arms. [Research ledger](Goldbach_Python_Research_Log.md#square-shell-factor-frames-and-folded-owner-counts) · [Proof-path scoreboard](Goldbach_Proof_Path_Scoreboard.md)

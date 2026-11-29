# An all-conductor lower bound for the signed species count

Let \(-D\) be a negative fundamental discriminant, so \(D\ge3\), and let \(\chi=\chi_{-D}\). Take the full set \(R\) of integers \(D^2<n<D^6\) whose prime factors all exceed \(D^2\). Write \(P\) for its prime addresses and \(Q\) for its products of two distinct primes, counted once each. Thus \(A=\sum_{p\in P}\chi(p)\) and \(B=\sum_{n\in Q}\chi(n)\). For every such \(D\),
\[
\boxed{\quad |P|+A+|Q|-B\ \ge\ 2\bigl(\lfloor D^2/110\rfloor+1\bigr).\quad}       \tag{1}
\]
The proposed second solution makes the left side zero. In fact the prime addresses alone supply the entire asserted lower bound. With \(K_D=\#\{p\in P:\chi(p)=1\}\), every address is coprime to \(D\), so the left side equals \(2K_D+2\#\{n\in Q:\chi(n)=-1\}\). A prime square in \(R\) has sign \(+1\) and would contribute zero to this deficit if included on the \(B\) side. It suffices to prove \(K_D>D^2/110\).

## A bound for the small prime sources

Put \(y=D^2\) and choose the smallest dyadic integer \(m\ge y\). Let \(\psi(x)=\sum_{p^a\le x,\ a\ge1}\log p\), with \(p\) prime. For dyadic \(m\), \(\psi(m)\le2m\log 2\). Indeed, each power \(t<p^a\le2t\) contributes one to the factorial-valuation difference at that depth in \(\binom{2t}{t}\). All other depth contributions are nonnegative. Thus \(\psi(2t)-\psi(t)\le\log\binom{2t}{t}\le2t\log2\). Summing over successive doublings proves the estimate.

For an odd prime \(p\le y\) put \(s=\lfloor\log_p m\rfloor\). In the factorial-valuation formula the \(s\) floors lose at most \(s\) in total and the remaining geometric tail is \(m/[p^s(p-1)]<p/(p-1)\le3/2\). Therefore
\[
 \frac{m}{p-1}\le v_p(m!)+s+\frac32.
\]
After multiplying by \(\log p\) and summing over these primes, the three terms on the right sum to at most \(\log(m!)+\psi(m)+(3/2)\psi(m)\). Also \(\log(m!)\le m\log m-m+1+\log m\) by integration. Using \(m<2y\) gives
\[
 \sum_{3\le p\le y}\frac{\log p}{p-1}
 \le \log y-1+6\log2+\frac{1+\log m}{m}.                    \tag{2}
\]
The sum here and below runs over primes. For dyadic \(m=2^j\ge256\), \(j\le\sqrt m\) and \(1<2\log2\). Hence the last term is at most \((\log2)(\sqrt m+2)/m\le(18/256)\log2<(\log2)/12\).

## Forced split prime addresses for every \(D\ge512\)

Set \(Z=D^6\) and \(H=\lfloor(D^3-2)/2\rfloor\ge D^3/3\). Use \(n_i=2i\) for odd \(D\), \(n_i=2i-1\) for even \(D\), over \(1\le i\le H\), and put \(V=\prod_i(n_i^2+D)\). All factors are odd and lie strictly between \(i^2\) and \(Z\). Consequently \(\log V/(2H)>\log H-1\). For every odd prime \(p\) the physical addresses in this product satisfy
\[
 v_p(V)\le \frac{2H}{p-1}+2\lfloor\log_p Z\rfloor.            \tag{3}
\]
There are at most two root classes at each prime power. For \(p\nmid D\), each root modulo \(p\) has nonzero derivative and lifts uniquely at each depth. For \(p\mid D\), the fundamental discriminant has \(v_p(D)=1\), and the root \(0\bmod p\) has no lift. The stride \(2\) permutes classes at every odd prime power. Counting at most \(H/p^a+1\) copies of each class and summing over depths gives (3). [Detailed placement argument](split_window.md)

Let \(V_{>y}\) retain the prime factors of \(V\) above \(y\), with their full multiplicities. In (3), the total rounding charge from \(p\le y\), divided by \(2H\), is at most \(y\log Z/H\le18\log D/D\). Subtract (2) and that charge from \(\log V/(2H)\) to obtain
\[
 \frac{\log V_{>y}}{2H}>
 (1-18/D)\log D-\log3-(6+1/12)\log2
 \ \ge\ \frac{13}{216}\log D>\frac{\log D}{18}.              \tag{4}
\]
Here \(18/D\le1/24\), \(\log3<2\log2\), \(\log D\ge9\log2\), and \(23/24-97/108=13/216\).

Every prime dividing \(V_{>y}\) lies in \((D^2,D^6)\) and has a nonzero square root of \(-D\) modulo \(p\), namely the residue of some \(n_i\). Hence \(\chi(p)=1\). Such a source has at most two contributing depths since \(p^3>Z\). Its total log contribution is at most \((2H/y+4)6\log D\) by (3). Comparing the sum of these per-prime upper bounds with (4) gives
\[
 K_D>\frac{y}{108+216y/H}>\frac{y}{110},
\]
where \(216y/H\le648/D<2\). This bounds the number of distinct physical prime addresses even when many samples contain the same prime.

## Exact verification for \(3\le D\le511\)

For **every integer** in this initial interval the verifier constructs \(\lfloor D^2/110\rfloor+1\) strictly increasing primes \(D^2<p\le2D^2\) and checks a root \(0<r<p\) with \(p\mid r^2+D\). It tests primality independently of candidate generation by trial division through \(\lfloor\sqrt p\rfloor\). The 509 cases contain 405,807 certified \((D,p,r)\) triples. The count at \(D=511\) is 2,374. The receipt stores the digest of the ordered witness stream and the script regenerates and verifies each row. This supplies (1) for the remaining fundamental discriminants. [Verifier](check_split_count.py) · [Receipt](split_count_receipt.json)

~~~sh
set -o pipefail
python3 -B check_split_count.py | cmp - split_count_receipt.json
~~~

## A separate consequence for the ordinary quotient-zone receiver

Write \(S_\beta(T)=\sum_{1\le n\le T}r_D(n)n^{-\beta}\), \(r_D(n)=\sum_{d\mid n}\chi(d)\). The actual kernel uses \(M=D^2\), \(L=D^2\), \(U=D^8\), \(Y=D^{10}\) in the supplied specialization. On the sharp physical prefix, for \(0<\beta\le1\),
\[
 \frac{S_\beta(Y)}{S_\beta(M)}
 \ \ge\ 1+2\!\sum_{\substack{D^2<p<D^6\\\chi(p)=1}}\frac1p
             +\frac{1}{4D(1+2\log D)^2}.                      \tag{5}
\]
At \(\beta=1\), the kernel's disjoint copies \(p[1,M]\) supply the split-prime sum in (5) after normalizing by \(S_1(M)\). Each additional square \(k^2\) with \(D<k\le2D\) lies in \((M,Y]\) and is disjoint from every copy since \(p>D^2>2D\ge k\). The ordinary coefficient \(r_D(k^2)\ge1\), so the \(D\) squares contribute at least \(1/(4D)\). Since \(0\le r_D(n)\le\tau(n)\), where \(\tau\) counts divisors, \(S_1(M)\le\sum_{ab\le M}1/(ab)\le(1+\log M)^2\). Finally the factor \(n^{1-\beta}\) multiplies every positive tail weight by at least \(M^{1-\beta}\) and every prefix weight by at most \(M^{1-\beta}\). Thus \(S_\beta(Y)/S_\beta(M)\ge S_1(Y)/S_1(M)\). [Quotient-zone injection](../../RiemannHypothesis/Research/SiegelQuotientZoneRatioAndShiftParityBridge.lean#L192) · [Ordinary square positivity](../../RiemannHypothesis/Research/ExactFlickerEpsteinSiegelPositivityBridge.lean#L168)

Together with the [harmonic lower bound](split_window.md), (5) excludes a contour upper ratio \(1+\varepsilon\) whenever \(\varepsilon\le 1/(9360D^3)+1/[4D(1+2\log D)^2]\). Deriving an upper ratio of that precision from an exceptional zero remains open here. The signed bound (1) applies to the full specified \(R\). For an arbitrary clip, \(D=7\) and \(R=\{59,59\cdot61\}\) realize the exact corner in the question. The kernel review also gives a conductor where the eligible shift-flip set is empty despite the positive split-prime count. [Carrier and hypothesis audit](kernel_review.md)

Equations (1)–(5) are paper results. The finite count was verified in Python. The kernel replay covers the pre-existing Lean receivers. [Replay log](kernel_replay.txt)

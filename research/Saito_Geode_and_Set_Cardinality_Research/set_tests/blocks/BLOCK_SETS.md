# Removing the physical period from the block test

The v2 extrema executable read the primorial into a C++ signed `int`, built registers indexed through \(W/p_{\max}\), and accumulated the crest at every one of the \(W\) addresses. The first new case, \(29\#=6{,}469{,}693{,}230\), exceeds that input range. The block proof only needs an enclosure of the tail crest. It permits the following replacement, including for a period larger than \(2^{64}\).

## Conditional CRT fiber enclosure

Let \(W=HT\), \((H,T)=1\), and let \(n_d/D\) be the rational weight on each \(d\mid W\), written with common denominator \(D\). Assume \(\sum_dn_d/d=0\). The integer numerator height at \(j\) is \(h(j)=\sum_dn_d\lfloor j/d\rfloor\). Every support divisor is uniquely \(ab\) with \(a\mid H,\ b\mid T\). For each \(b\) put
\[
 s_b=\sum_{a\mid H}(H/a)n_{ab},\qquad
 F_b(k)=\sum_{a\mid H}n_{ab}\lfloor k/a\rfloor.
\]
The periodic part \(HF_b(k)-s_bk\) depends only on \(k\bmod H\). On the fiber \(j\bmod H=r\), writing \(u=j\bmod b\) and \(k=\lfloor j/b\rfloor\bmod H\) gives \(k\equiv(r-u)b^{-1}\pmod H\). Grouping all divisors above \(b\), and using \(\sum_b s_b/b=0\), gives the exact signed projection
\[
 Wh(j)=\sum_{b\mid T}\left[T(HF_b(k)-s_bk)-(T/b)s_bu\right].
\]
For fixed \(r,b\) and fixed \(u\bmod H\), the summand is affine in \(u\). Its range on \(0\le u<b\) is enclosed exactly by the first and last allowable representatives of that residue. The computation takes the minimum and maximum on this set, sums those lower and upper values over \(b\), then takes the outer extrema over \(r\). All the real addresses are covered. An extremal selection across different \(b\)'s can be incompatible since those \(b\)'s may share primes. That relaxation costs precision. Finally use that every \(Wh(j)\) is a multiple of \(W\) to round the bounds to integer height numerators. This last rounding prevents accidental truncation when the projections deliver a fractional endpoint.

The number of residue cells examined is \(H\sum_b\min(H,b)\le H^2\tau(T)\), with only supported \(b\)'s needed. The small conditional head here is \(H=30\). For \(23\#\) the cost is 54,030 cells. The resulting height range is contained in \([-2.976040,5.663837]\), compared with the v2 physical range \([-2.089132,4.776929]\), both rounded outwards here. Even the wider enclosure retains positive direct and net margins. The independent regression exhausts 60 small signed banks and 528 head choices, testing all reachable phases only on these small cases.

## Exact lcm contraction for the Schur solve

Write \(J=J_2(W)=\prod_{p\mid W}(p^2-1)\), and let \(\mu\) be the squarefree sign. The old Schur Gram sums on pairs \(d,e\) of pinned divisors require only their joined divisor \(l=\operatorname{lcm}(d,e)\). On the upper divisor set \(\{f:l\mid f\mid W\}\), one has \(\mu(f/d)\mu(f/e)=\mu(d)\mu(e)\). Also
\[
 \sum_{l\mid f\mid W}\frac{J}{J_2(f)}
   =\prod_{\substack{p\mid W\\p\nmid l}}\bigl(1+(p^2-1)\bigr)
   =(W/l)^2.
\]
Removing \(f=1\) gives the exact matrix
\[
 K(d,e)=\mu(d)\mu(e)\left[(W/l)^2-\mathbf 1_{d=e=1}J\right].
\]
Solve \(K_{\rm pins}\lambda=(\mu(d)W/d)_{d\ {\rm pinned}}\) by rational Bareiss elimination. The same identity contracts the inverse divisor transform, giving **every signed weight directly**:
\[
 b_d=\frac dW \sum_{e\ {\rm pinned}}K(d,e)\lambda_e,\qquad d\mid W.
\]
Indeed the right side equals \(d\sum_{d\mid f}\mu(f/d)z_f\) for the original Schur variables after their definition is substituted. This takes \(O(\tau(W)\#\mathrm{pins})\) matrix entries for all weights. The implementation recovers the original \(23\#\) coefficient digest, common denominator and directed drift ticks exactly and checks centering, pins and every jump through the first unsuppressed jump on each new bank.

## Receiver and scope

The test starts at the elementary prefix bounds \([1,6/5]\). All five old banks use new CRT enclosures, and the existing extrema fields are discarded before pricing. The previous 24 prefix refinements at 13,440 quotient slots and five at 53,760 are re-executed with the v2 dual-price verifier. Each larger bank starts from this same re-certified prefix and adds eight refinements of its own. The smaller coefficient table for the resolved quotient front is built by adding each divisor's weight along its multiples up to 53,760. General cell capacity and residual-tail inequalities are unchanged. Every objective sign uses integer and rational endpoints. Finite quotient-grid work remains, and the coefficient input itself has \(\tau(W)\) entries. Nothing in the running time forces a sweep of a full physical period.

The numerical objective in the table is the v2 limit inferior over growing blocks of square-shell indices. “Direct” means \((\psi(c^2x)-\psi(x))/(A_{30}x)\). “Net” uses the complete \(P-R-2F-Q\) native species margin and its original log normalization. Ticks are \(10^{-10}\). A positive answer gives at least one corresponding positive-mass shell in every sufficiently large fixed-ratio block. It does not select an individual shell.

| Fixed bank | CRT residue cells | Direct ratio and lower ticks | Full-net ratio and lower ticks |
|---|---:|---:|---:|
| 23# | 54,030 | 1.009 · +9,832,809 | 1.017 · +2,059,908 |
| 29# | 111,600 | 1.008 · +6,761,777 | 1.016 · +10,798,560 |
| 31# | 226,800 | 1.007 · +9,696,129 | 1.014 · +5,309,440 |
| 37# | 457,200 | 1.006 · +4,294,920 | 1.013 · +10,904,835 |
| 53# | 7,369,200 | **1.005 · +12,269,647** | **1.010 · +11,318,369** |

At 53# the period is 32,589,158,477,190,044,730, exceeding the unsigned 64-bit address range. There are 65,536 exact rational coefficients. At 1.010 the lower and upper direct ticks are 111,090,099 and 325,254,211, and the native debit is bounded by 1227/4000 times the upper estimate. The table gives separate assertions for each fixed bank as the block indices tend to infinity. It gives no uniformity across a varying bank schedule.

Read `block_set_receipt.json` for all five enclosures and every prefix step. The new-bank outputs are in `large_periods_receipt.json` and `wide_period_receipt.json`. A negative dual lower bound is inconclusive.

The included `receiver/` directory contains the v2 rational price checker, its bank inputs and its capacity proof. Run these commands from `blocks/`.

~~~sh
REPLAY=./receiver
python -B test_crest_fibers.py
python -B reprice.py --replay "$REPLAY" --output block_set_receipt.json
python -B large_periods.py --replay "$REPLAY" --prefix block_set_receipt.json --output large_periods_receipt.json
python -B large_periods.py --wide --replay "$REPLAY" --prefix block_set_receipt.json --output wide_period_receipt.json
~~~

Custom fixed prime heads and ratios are supported, e.g. add `--prime-head 41 --crt-head 30 --ratios 1005,1010` to the large-period command. The coefficient input grows with the number of divisors.

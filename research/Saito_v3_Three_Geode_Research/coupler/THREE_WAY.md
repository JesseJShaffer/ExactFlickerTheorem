# Two witnesses and a split-prime solution

The solution in this test is a prime \(p\in (Y,Z]\) with \(\chi_{-D}(p)=+1\), where \(Y=D^2,Z=D^8\). We test both a single-address interpretation and a two-coordinate interpretation. They give different answers even on the identical Exact Species data.

## The three sections

| Section | Physical address | Independent condition used in this test |
|---|---|---|
| Left witness \(L\) | Rough integer \(n\) below the upper clip | Every prime factor of \(n\) splits, equivalently \(r^{PX}(n)>0\) on this carrier |
| Right witness \(R\) | The same \(n\), with \(a=P^-(n)\) and \(b=P^+(n)\) | \(a<b\) and \(\chi_{-D}(a^2-1)>-1\); the full FLog offset is represented by the rational ratio \(b/a>1\) |
| Solution \(S\) | Prime \(p\) | Verified primality, \(Y<p\le Z\), and \(\chi_{-D}(p)=+1\) |

Since the integral character is in \(\{-1,0,+1\}\), the right shift gate admits a zero as well as a positive sign. No factorial-band jump is required. On the six named sets the seed primes are independently validated with trial division through their individual square roots, and the solution character uses the Jacobi algorithm. Among the generated products only a one-factor address can be prime: every other address presents an explicit proper factor. On the complete small test an independently constructed prime sieve generates the solution set before witness matching. Thus the executable computes the solution predicate independently. Mathematically, once the all-split left witness is given, primality and splitting of a true prime factor are already implied. This dependence rules out treating the solution section as a third independent probabilistic event.

**At one address** require \(p=n\). A prime has the same least and greatest prime factor, so its full FLog offset is zero. Consequently \(L\cap R\cap S=\varnothing\) for this right witness on every conductor. Also \(S\subseteq L\) at a prime address. Dropping the strict positive-offset condition would change the construction.

**At an incident endpoint** retain \(n\) and \(p\) as separate coordinates and require \(p\in\{a,b\}\). Each matched composite has two distinct prime endpoint solutions. No third prime can be attached to that composite merely because it satisfies the solution test elsewhere. The harmonic image counts each distinct \(p\) exactly once even if several composites or both endpoint roles expose it. In particular \(2\#(L\cap R)\) counts edges, and projecting those edges can yield far fewer primes. If the largest endpoint degree is \(d_{\max}>0\), the number of distinct solutions is at least \(\lceil2\#(L\cap R)/d_{\max}\rceil\).

At \(D=7\), the address \(n=3551=53\cdot67\) clears the fourth-root head 49. Its two distinct primes split and \(r^{PX}(3551)=4\). The centered right shift obeys \(\chi_{-7}(53^2-1)=+1\), and the FLog difference is \(\log(67/53)>0\). The two admitted solution tuples are \((3551,53)\) and \((3551,67)\). The prime 71 splits and lies in the interval, yet \(71\nmid3551\), so \((3551,71)\) is rejected. More generally, pairwise reported matches can all exist without any common fit: the three finite sets \(\{0,1\},\{1,2\},\{0,2\}\) have pairwise singleton intersections and empty triple intersection.

## Replayed fits and de-duplicated harmonic mass

Each of the six named supports contains the first four primes strictly above each of \(D^2,2D^2,D^3,2D^3\), taking the union, then every product of one through three of these primes satisfying the original upper clip. This gives 16 distinct generators in every named row. The final row uses the entire rough carrier.

| D | Two-witness composites | Incidences with a solution | Distinct prime solutions | Number of composites per prime, min–max | Distinct prime harmonic mass, outward ticks in units of 10⁻¹⁴ |
|---:|---:|---:|---:|---:|---:|
| 163 | 49 | 98 | 10 | 3–48 | [15134136267, 15134136268] |
| 427 | 43 | 86 | 8 | 3–32 | [1923963320, 1923963321] |
| 907 | 99 | 198 | 10 | 12–42 | [426044238, 426044239] |
| 1483 | 15 | 30 | 5 | 3–12 | [68295040, 68295041] |
| 2683 | 20 | 40 | 5 | 6–12 | [13904689, 13904690] |
| 5923 | 68 | 136 | 9 | 3–46 | [11402839, 11402840] |
| 7, complete | 64,793 | 129,586 | 5,141 | 1–6,269 | [51564768890342, 51564768895483] |

Across the six specified finite supports the minima are 15 compatible composite addresses, 30 endpoint incidences and five distinct certified prime solutions. Every projected solution in these six tests occurs at three or more distinct composite addresses. On the complete \(D=7\) carrier 4,158 of the 5,141 projected primes occur at two or more distinct composites. In the Liouville inert-desert control the split-prime solution set is empty, so every triple incidence count is zero. Repeating a successful finite triple increases the recorded edge count but adds no harmonic mass at its already-counted solution prime. A conductor-independent lower bound on that de-duplicated mass remains open. The 16-generator support has harmonic image at most \(16/D^2\) before any test, so that fixed diagnostic alone cannot supply the required positive constant as \(D\) grows.

Reproduce the figures with `python -B coupler/three_way.py` from the package root.

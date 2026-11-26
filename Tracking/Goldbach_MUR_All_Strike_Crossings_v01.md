# Option 1 · Physical crossings of the mirrored Flicker wave

22 November 2026. The all-strike FTDM profile gives an exact obstruction count on every finite lower carrier. On the two even rails 4 and 10 modulo 12, reading just one of the two nonzero prime residue classes modulo 3 on the upper arm detects every loss after the quarter-window head. A unit increase in the resulting count identifies the newly admitted Goldbach address. [All-strike profile](../Goldbach/Research/MirroredMUR/AllStrikeProfile.lean) · [Cardinal step](../Goldbach/Research/MirroredMUR/RailStrikeCrossing.lean#L114)

## What crosses on the circle

For $W>0$, writing $z_a=\exp(2\pi i a/W)$ gives $z_{E-a}=z_E\overline{z_a}$. If a continuous curve has one point of modulus below 1 and another above 1 on a connected parameter interval, the intermediate value theorem gives a parameter of modulus 1. That parameter can lie strictly between consecutive physical samples. On the discrete carrier the phase has multiple physical copies, and the quotient identifies the copy. [Paired read with mirror borrow](../Goldbach/Research/FlickerFTDMTransmission.lean#L400)

For example, take $E=370$ on rail 10 and $a=47+30j$ for $j=0,1$. Both addresses lie below the aligned quarter cut 90. At $j=0$ the pair is $(47,323)$ with $323=17\cdot19$. At $j=1$ it is $(77,293)$ with $77=7\cdot11$. The signed difference between the lower and upper numbers of proper sources goes from $-1$ to $+1$. The two sampled pairs each have one composite endpoint. A signed zero can also occur at a composite pair, as $25+35=60$ shows. [Replay script](Build_Audits/audit_goldbach_rail_strike_crossing.py)

## What the all-strike profile counts

Each physical arm emits its prime divisors with their exact depths, including a residual prime above the square root. Lower and upper entries have different tags. For requested positive prime powers, the intersection is exactly the subset of the carrier with $D_L\mid a$ and $D_U\mid E-a$, where each $D$ is the corresponding lcm. For exact depth $e$, require $p^e$ and exclude $p^{e+1}$. Selecting the least raw source in the supplied prime list recovers the historical charge on the very same copy. This projection uses the replay's divisibility convention. [Profile, threshold queries and copy projection](../Goldbach/Research/MirroredMUR/AllStrikeProfile.lean)

For the prime-pair count, an arm is charged by $p$ when $p\mid n$ and $p^2\le n$. A prime still emits its own depth-one pulse. At $25+35$, the three full entries are lower $(5,2)$ and upper $(5,1),(7,1)$. Both 5 labels satisfy square onset, giving two obstruction labels and one unit of credit. The upper 7 remains available for placement and GPF queries.

Let $m(a)$ count the proper arm/source labels, $G=C\cap\mathrm{frameWinners}(A,E)$, and $H_{s,p}$ be the physical rows carrying a label. The following form of the Lean identity also holds with truncating natural subtraction.

$$
|G|+\sum_{s,p}|H_{s,p}|=|C|+\sum_{a\in C}(m(a)-1)_+.
$$

Writing $L,U$ for the two sets of proper primes gives $(m-1)_+=|L\cap U|+(|L\cup U|-1)_+$. In particular, any selected prime divisor $p\mid E$ gives one guaranteed unit of credit at each lower multiple of $p$ in $C$ with $a\ge p^2$. These credits add even when several such primes strike at the same address. Complete depth profiles determine their lower integer by unique factorization. For counting repeated patterns use a selected set of pulses or a species projection, retaining the physical address for readback. [Credit from target divisors and exact count](../Goldbach/Research/MirroredMUR/AllStrikeProfile.lean)

## A cardinal crossing on the two square-excluded rails

Put $H=E-5\ge36$, $b=\lfloor\sqrt H/2\rfloor$, and $A_W=W\lfloor H/(4W)\rfloor$. Take any $C\subseteq[5,A_W)$ and let $V$ consist of its addresses that clear proper sources through $b$ on both arms. The established quarter theorem makes $a$ prime and $u=E-a$ either prime or $pq$ with $b<p\le q\le H/(b+1)$. For $E\equiv4\pmod6$, on a loss all three primes $a,p,q$ exceed 3. Since $a+pq\equiv1\pmod3$, we have $a\equiv pq\equiv2\pmod3$. Exactly one of $p,q$ is 1 modulo 3 and the other is 2. On a winning row the upper prime exceeds the operand ceiling. [Quarter classification](../Goldbach/Research/MirroredMUR/QuarterWindow.lean#L100) · [One mark per loss](../Goldbach/Research/MirroredMUR/RailStrikeCrossing.lean#L37)

Choose either $r=1$ or $r=2$. For $a\in V$, let $M_r(a)$ be the set of upper divisor pulses with $b<d\le H/(b+1)$ and $d\equiv r\pmod3$. It may be the GPF that gives the mark. For any $S\subseteq V$ the count

$$K_r(S)=|S|-\sum_{a\in S}|M_r(a)|$$

increases by one on adjoining a new winning address and by zero on adjoining a loss. This holds in any visitation order. Reading every prefix therefore localizes a crossing at the particular physical copy where it occurs. On a head-cleared loss the square-onset obstruction has only one owner. The second factor supplies independent placement information through its residue. [Cardinal step](../Goldbach/Research/MirroredMUR/RailStrikeCrossing.lean#L114)

There is also a sufficient test using a pool formed before the upper head is fully screened. Take any supplied $U\supseteq V$. Let $D_r$ contain the eligible table primes $d\equiv r\pmod3$ dividing at least one mirror from $U$. Suppose $C$ lies on $a=x+w j$, $0\le j<N\le b+1$, and $w$ is coprime to the pool primes in the selected class. Two physical copies then cannot spend the same $d$. Consequently

$$|G\cap V|\ \ge\ |V|-\min(|D_1|,|D_2|)$$

when the stride condition holds for both classes. A strict deficit in even one class gives a hit in the earlier prime bitmap for the prescribed legal shift $E=P+3+2s\le Q+1$. [Source bound and old-bitmap implication](../Goldbach/Research/MirroredMUR/RailStrikeCrossing.lean#L132)

## Regression and verification

The full physical carriers of all 1,199 evens from 4 through 2,400 contained 719,400 rows. Independent primality checks gave 36,229 winners, 2,102,940 proper arm/source incidences and 1,419,769 overlap credits. The script checked both the total identity and the shared-divisor formula at each row. It exercised empty pulse requests, repeated powers of one prime and clipped carriers. [Reproducible audit](Build_Audits/audit_goldbach_rail_strike_crossing.py)

The larger audit used two consecutive bands of 10,000 evens. It selected all legal composite offsets on rails 4 and 10. Each prefix added 240 physical addresses, equal to eight width-30 periods inward from $A_W$. For the independent pool, $U$ clears the full lower head $b$ and the upper head only through $\lfloor b/2\rfloor$. The pool uses divisibility in the earlier table. A separate segmented prime sieve checks the outcomes. In both bands the full lower interval was scanned, including addresses at which the head immediately fires.

| Inclusive band | Selected targets | Head rows across the 31-block window | Winning rows | Largest first successful block using one residue class |
| --- | ---: | ---: | ---: | ---: |
| 223,092,872–223,112,870 | 1,344 | 54,103 | 48,170 | 7 |
| 223,112,872–223,132,870 | 1,466 | 52,457 | 47,289 | 7 |

Of 87,110 cumulative prefixes, three passed the split-pool test while the combined test $2|V|>|D_1|+|D_2|$ was inconclusive. The first successful prefix for each target was the same under the two certificates in this run. At $E=223{,}109{,}038$ the two-block prefix had $|V|=1$, $D_1=\{27{,}427,27{,}481\}$ and $D_2=\varnothing$. The certified pair was $55{,}777{,}061+167{,}331{,}977$. At the earlier difficult target $223{,}092{,}946$, the first three prefix counts $(|V|,|D_1|,|D_2|,|G|)$ were $(1,2,1,0),(1,2,1,0),(2,2,1,1)$. [Test program](Build_Audits/audit_goldbach_rail_strike_crossing.py)

Lean 4.36.0 checked the five modules under `Goldbach/Research/MirroredMUR` with warnings as errors, followed by independent kernel replays. The main results use the standard foundations `propext`, `Classical.choice` and `Quot.sound`. Build objects were written in isolation using the project's pinned dependencies. Reproduce the numerical run from the project root with `PYTHONDONTWRITEBYTECODE=1 python3 Tracking/Build_Audits/audit_goldbach_rail_strike_crossing.py`.

## What a uniform continuation must establish

For any fixed positive number $k$ of contiguous width-30 periods inward from this same quarter cut, each of rails 4 and 10 has arbitrarily large legal shifts $E=P+9$ for which every lower address in those $k$ periods is composite. The file previously awaiting verification now has a kernel-checked proof, using Dirichlet's theorem in prescribed unit classes. Thus even a horizon chosen from the offset 9 alone can exhaust this particular physical window. Whole-target coverage requires a target-dependent choice of extent, origin or physical carriers and a proof that at least one crossing occurs. The seven-block observation is finite evidence for the tested bands. [Fixed-window theorem](../Goldbach/Research/MirroredMUR/FixedClipObstruction.lean#L118) · [Mathlib's Dirichlet theorem](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/LSeries/PrimesInAP.html#Nat.forall_exists_prime_gt_and_modEq)

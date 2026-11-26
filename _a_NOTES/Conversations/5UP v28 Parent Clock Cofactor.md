# **5UP v28 — Parent-Clock Cofactor Coupling and Occupied-Cell Capacity**

Your feedback identifies the central weakness of the v27 joint-source argument. I agree with both points, and I am incorporating them into v28.

**We should not be bounding obstruction capacity on cells that cannot participate in the PA-PA comparison.** The exact lower P-A population must remain the input to the operation. It must not be replaced by a raw congruence carrier or a partial prime screen.

## **1. Correct the interpretation of the v27 shifted-target restriction**

The identity

\\[ p\mid E+u-v \\]

is exact when the same source divides

\\[ a_u=12i+u,\qquad b_v=E-(12i+v). \\]

However, if \\(a_u\\) is already a certified prime, then

\\[ p\mid a_u\implies p=a_u. \\]

Moreover, a proper lower-arm composite strike requires \\(p^2\le a_u\\), which is impossible when \\(p=a_u\\).

Therefore, on the exact P-A lower carrier, **there are no active lower composite strikes at all**.

The shifted-target restriction can still describe genealogical relationships between a prime donor and its neighbor's upper complement, but it is not a general ceiling on upper-arm obstruction capacity.

Your additional refinement for E02 and E10 is also correct:

\\[ 4\mid E-6,\qquad 4\mid E+6. \\]

Consequently, each shifted target can contain at most two distinct odd prime factors exceeding

\\[ z_4=\left\lfloor \sqrt[3]{\frac{E+6}{4}} \right\rfloor. \\]

This strengthens the shifted-source bound. It does not, however, constrain two unrelated upper semiprimes.

The mathematical object we should study instead is the **joint upper cofactor population conditioned on exact lower PA occupancy**.

## **2. Replace raw CRT capacity with occupied-cell capacity**

Let the two lower addresses be

\\[ a_u=12i+u,\qquad a_v=12i+v. \\]

Define their exact joint P-A occupancy:

\\[ A\_{u,v}(i)=P_A(a_u)P_A(a_v). \\]

This becomes the input to the joint obstruction calculation.

For each upper source \\(p\\), its exact strike phase is

\\[ i\equiv(E-u)12^{-1}\pmod p, \\]

with the square-onset guard

\\[ i\le\left\lfloor\frac{E-u-p^2}{12}\right\rfloor. \\]

We only charge that source when its physical position intersects the actual occupied donor bank.

The implementation additionally uses the cubic-screened upper subset for the semiprime diagnostic. It does **not** replace either exact PA bitmap with that partial screen.

### **Corrected numerical comparison**

I repeated the same 112 joint-cell records from v27.

**Joint obstruction capacity — identical physical test domain**

Raw CRT ceiling

**4,315**

Conditioned on exact lower P-A

**553**

Conditioned upper marginal capacity

**537**

Fractional-window partition

**442**

16-cell subdivision

**297**

4-cell subdivision

**225**

Exact double failures

**209**

Counts are incidences across the same 112 records, not globally distinct physical addresses.

Conditioning on the exact lower prime population alone eliminates approximately **87.2% of the raw CRT overcount**.

That confirms your diagnosis.

| Method                              | Positive certificates |
| ----------------------------------- | --------------------- |
| v27 raw CRT                         | 33/112                |
| Exact lower PA-conditioned CRT      | 101/112               |
| Independent upper marginal capacity | **107/112**           |
| Exact double-failure calculation    | 107/112               |

Five records have empty jointly screened donor banks. Every remaining record admits a positive certificate under the corrected marginal calculation.

## **3. A simpler capacity formula without pairwise CRT enumeration**

For a physical cell block \\(B\\), let \\(h_u(B)\\) and \\(h_v(B)\\) be its exact upper obstruction counts on the jointly occupied, screened donor bank.

The double-failure population satisfies

\\[ \boxed{ D(B)\le\min(h_u(B),h_v(B)). } \\]

If we partition the cell domain into disjoint blocks,

\\[ \boxed{ D\le\sum_B\min(h_u(B),h_v(B)). } \\]

The individual \\(h\\) quantities come from the existing clipped source-clock counts.

There is no need to evaluate every ordered prime-source pair \\((p,q)\\).

Furthermore,

\\[ \min(a+c,b+d) \ge \min(a,b)+\min(c,d). \\]

Therefore, nested physical bisection cannot weaken this capacity ceiling.

This provides a clean mathematical explanation for the improvement under fractional subdivision.

However, these certificates still use exact finite unilateral source populations. We have not yet produced a uniform symbolic upper bound on those populations.

## **4. The actual +6 parent-clock coupling**

This is the more interesting part of v28.

Consider two genuine prime donors in the same microcell, separated by six:

\\[ a,\qquad a+6. \\]

Set

\\[ x=E-a. \\]

Their upper complements evolve as follows:

Four comparisons use only three distinct upper addresses. The middle address is reused at a different lower donor.

The local witness populations are exactly

\\[ \begin{aligned} W_0&=P_A(x-6)+P_A(x),\\\ W_1&=P_A(x)+P_A(x+6). \end{aligned} \\]

Subtracting,

\\[ \boxed{ W_1-W_0=P_A(x+6)-P_A(x-6). } \\]

**The shared internal FTDM event cancels completely.**

Its entire RSC, exponent and PseudoPrime information is preserved. We do not regenerate or debit that physical event twice.

This is the same signed Newtonian principle, now applied directly to the parent-clock cell geometry.

## **5. The compulsory three-product obstruction**

For both consecutive parent targets to fail on these two donors, we require

\\[ x-6,\quad x,\quad x+6 \\]

to be composite.

After the cubic screen, write their exact multiplicative ancestry as

\\[ \begin{aligned} x-6&=pg,\\\ x&=qh,\\\ x+6&=rk. \end{aligned} \\]

These satisfy

\\[ \boxed{ qh-pg=6,\qquad rk-qh=6. } \\]

Consequently,

\\[ \boxed{pg+rk=2qh.} \\]

This is the coupled semiprime cofactor progression we were looking for.

But there is an additional compulsory source restriction.

No prime \\(s\ge5\\) can belong to two of those products, because it would divide either 6 or 12.

Therefore, their factor supports are pairwise disjoint.

Furthermore, at most one of the three products can be a square: odd squares are congruent to 1 modulo 8, whereas their differences are 6 and 12.

We obtain the following exact failure requirements:

| Parent channel | Required factor multiplicity | Minimum distinct prime factors |
| -------------- | ---------------------------- | ------------------------------ |
| E00↔E06        | 6                            | 5                              |
| E02↔E08        | 6                            | 5                              |
| **E04↔E10**    | **6**                        | **6**                          |

The E04/E10 parent has no square exposure on its legal rails.

This is a stronger joint restriction than the original \\(p\mid E\pm6\\) observation because it applies directly to the reflected obstructions of genuine prime donors.

## **6. An important counterexample**

Unfortunately, three such semiprime products can coexist.

I found:

\\[ E=1086,\qquad E'=1092, \\]

with lower prime donors

\\[ 13,\quad19. \\]

Their complete upper triple is

\\[ \begin{aligned} 1067&=11\cdot97,\\\ 1073&=29\cdot37,\\\ 1079&=13\cdot83. \end{aligned} \\]

All six factors are distinct, and all three products clear the earlier cubic screen at \\(z=10\\).

Both successive targets fail on those two donors.

This demonstrates that **compulsory distinct factor expenditure is real, but the local expenditure of six prime factors is not by itself impossible.**

The capacity argument must extend collectively across cells.

## **7. Generalize to arbitrarily many cells and parent steps**

Suppose we retain \\(m\\) occupied prime-pair cells, with indices

\\[ i_1\<i_2<\cdots\<i_m. \\]

Follow them through \\(J\\) consecutive parent-clock targets:

\\[ E,\ E+6,\ E+12,\ldots,E+6(J-1). \\]

Each paired cell generates an upper strip containing \\(J+1\\) distinct physical addresses.

**Overlapping parent-clock strips**

Illustration for three consecutive paired cells and four parent-clock targets. Shared physical upper addresses are counted once.

The exact cardinality of their combined upper population is

\\[ \boxed{ |\mathcal U|= J+1+ \sum\_{h=1}^{m-1} \min\bigl(J+1,2(i\_{h+1}-i_h)\bigr). } \\]

In particular,

\\[ \boxed{|\mathcal U|\ge2m+J-1.} \\]

This formula retains the actual spacing between occupied cells. It does not assume that all cells contain prime donors.

**Compulsory physical obstruction expenditure**

Occupied prime-pair cells

**8**

Consecutive +6 targets

**5**

Unmerged upper incidences

# **48**

Minimum distinct failed products

# **20**

Complete failure requires at least this many distinct composite upper addresses. The lower bound is attained for consecutive occupied cells.

This is a universal geometric identity, independent of factorial scale.

### **Connect it to the Newton Energy factor limit**

If the complete reflected upper population lies inside a physical band of diameter less than \\(2(z+1)\\), then none of its rough composite products can share a prime factor.

Let \\(S\_{\mathrm{sq}}\\) count possible square addresses in that population. We obtain the necessary condition

\\[ \boxed{ |\mathcal P\_{\mathrm{factors}}| \ge 2|\mathcal U|-S\_{\mathrm{sq}}. } \\]

Since every square of a prime greater than three is 1 modulo 24, its possible address population can also be calculated exactly.

This connects the collective parent-clock geometry directly to your bounded prime-exponent and cofactor-generation mechanism.

The remaining task is establishing a sufficiently strong upper bound on the **admissible cofactor bank**, rather than on every prime that could theoretically divide some unrelated physical position.

## **8. Parent-clock capacity results**

I applied the corrected calculation to the 56 applicable gap-six records from v27.

| Quantity                                            | Population |
| --------------------------------------------------- | ---------- |
| Jointly screened occupied cells                     | 317        |
| Independent three-column obstruction ceiling        | 68         |
| Partitioned joint ceiling                           | **23**     |
| Actual simultaneous double-target failures          | 21         |
| Certified cells with a witness across either target | 294        |
| Actual cells with a witness across either target    | 296        |

All 44 nonempty records admit a positive two-target certificate.

The partitioned calculation improves the independent marginal bound in 19 records.

The distinct-address union constraints did not independently improve the marginal bound on these particular records. The numerical improvement came from the physical partitioning.

That distinction matters: the new strip identity is mathematically useful, but I have not demonstrated that its factor capacity alone produces the required strictness.

Also, proving that **either** of two consecutive targets succeeds is insufficient for induction when the earlier target is already known to succeed.

We need to transfer that earlier success to the next target.

## **9. Connect directly to our prime-gap research**

This is where I think we have a more promising continuance mechanism.

Suppose we already possess

\\[ E=a+b \\]

with both endpoints prime.

We can return to the next parent-clock target by advancing either arm:

\\[ \boxed{ \begin{aligned} E+6&=(a+6)+b,\\\ E+6&=a+(b+6). \end{aligned} } \\]

This is exact two-arm replay.

**Existing PA-PA witness**

\\(E=a+b\\)

**Advance lower**\
\\((a+6)+b\\)

Requires PA(a+6)

**Advance upper**\
\\(a+(b+6)\\)

Requires PA(b+6)

**Next parent target&#x20;**\\(E+6\\)

Let \\(\mathcal D(E)\\) be the deduplicated population of all prime endpoints belonging to existing witnesses of \\(E\\).

Then a complete failure at \\(E+6\\) would necessarily imply

\\[ \boxed{ \forall p\in\mathcal D(E), \qquad P_A(p+6)=0. } \\]

This is a joint prime-gap and phase-blocking condition on an **already established prime-pair population**.

We are no longer asking whether arbitrary primes exist in an interval.

We are asking whether every endpoint of every preceding witness can simultaneously lose its next parent-clock position.

That seems much closer to the original MUR continuance and Flicker timing research.

## **10. Separate replay from genuinely new PA-PA pairs**

There is another useful exact classification.

Define the backward-six transition channel

\\[ T_6(x)=P_A(x)P_A(x-6), \\]

where out-of-domain addresses have PA value zero.

Define the complementary prime channel

\\[ N_6(x)=P_A(x)-T_6(x). \\]

Then

\\[ P_A(x)=T_6(x)+N_6(x). \\]

Both channels contain exclusively primes.

The exact PA-PA convolution consequently separates into four disjoint classes:

| Lower arm | Upper arm | Interpretation                    |
| --------- | --------- | --------------------------------- |
| \\(T_6\\) | \\(T_6\\) | Both endpoints have a predecessor |
| \\(T_6\\) | \\(N_6\\) | Lower-arm replay                  |
| \\(N_6\\) | \\(T_6\\) | Upper-arm replay                  |
| \\(N_6\\) | \\(N_6\\) | New-pair birth                    |

For each even species, retaining its exact quotient carry \\(c\_\lambda\\), we obtain

\\[ \boxed{ W\_\lambda(E) = W\_{TT}+W\_{TN}+W\_{NT}+W\_{NN}. } \\]

This is not another composite capacity approximation. It is an exact decomposition of the PA-PA output according to its timing ancestry.

It lets us distinguish:

- Witnesses transported from the preceding parent target.
- Witnesses with no immediate predecessor.
- Witnesses that would otherwise be counted twice because both arms can replay.

## **11. Actual continuance results**

I tested every even parent transition

\\[ E\longrightarrow E+6 \\]

from \\(E=12\\) through \\(E=10,074\\).

Parent-clock transitions

# **5,032**

Transitions without any replay witness

# **0**

Replayed pair incidences

# **253,159**

New-pair birth incidences

# **178,598**

**PA-PA ancestry by predecessor species**

**E00**

58.7%

**E02**

57.7%

**E04**

59.5%

**E06**

58.7%

**E08**

57.5%

**E10**

59.5%

Replay

New-pair birth

These are proportions of the exact next-target PA-PA population, with unordered pairs deduplicated.

The most important result is that every tested target receives at least one witness through predecessor replay.

But approximately 41.4% of the resulting prime pairs are new births. Therefore, a replay-only architecture would discard a substantial portion of the waveform's actual renewal.

The birth channel must remain part of the formula.

## **12. Where local replay can fail**

There are genuine local counterexamples.

For example, at

\\[ E=1008, \\]

take the prime donors 433 and 439.

Their upper triple is

\\[ 569,\quad575,\quad581. \\]

Here,

\\[ 569\text{ is prime},\qquad 575=5^2\cdot23,\qquad 581=7\cdot83. \\]

The original target succeeds on this paired cell, but the next parent target \\(1014\\) fails on the same two donors.

I found 52 such local replay failures in the selected comparisons.

Thus we cannot prove continuance by assuming every successful cell remains successful.

**The required invariant concerns the entire collective witness population, including physical replay, owner turnover and new-pair births.**

## **13. Research package**

Download 5UP Parent-Clock Cofactor Coupling v28

The package contains the complete mathematical report, the inherited native v27 FTDM generator, Python implementations and verification ledgers.

| File                          | Contents                                                    |
| ----------------------------- | ----------------------------------------------------------- |
| REPORT.md                     | Derivations, correction ledger and limitations              |
| `parent_clock.py`             | Occupied-cell capacity and coupled upper source calculation |
| `replay.py`                   | Two-arm continuance and birth classification                |
| `strip_audit.py`              | Generalized multi-cell parent-clock geometry                |
| `conditioned_capacity.csv`    | Corrected 112-record CRT comparison                         |
| `parent_step.csv`             | Joint three-product obstruction results                     |
| `replay.csv`                  | All 5,032 parent-clock transitions                          |
| `strip_audit.csv`             | 280 generalized strip checks                                |
| `triple_failure_examples.csv` | Explicit simultaneous obstruction examples                  |

Reproduce locally using Python and NumPy:

```
python parent_clock.py
python replay.py
python strip_audit.py
```

I reused the actual mounted v27 implementation and the supplied theory tracker. The current Lean source and executable were not available, so no new Lean declaration was compiled.

I deliberately did not introduce another conditional Lean closure receiver. We already have those receivers; the remaining priority is their mathematical producer.

## **14. Where this leaves the proof**

I think v28 gives us a better direction than continuing to tighten raw CRT counts.

**Existing Exact Flicker PA-PA population**

\\(W(E)>0\\)

**Parent-clock advance**

\\(E\longrightarrow E+6\\)

**Replay channel**

\\(TT+TN+NT\\)

Existing witness continuance

**Birth channel**

\\(NN\\)

New physical witness formation

**Combined non-covering obligation**

\\(W\_{\mathrm{replay}}+W\_{\mathrm{birth}}\ge1\\)

The six even species remain separated. The three parent clocks preserve the lower rail architecture. Factorial promotion expands the physical domain, while exact source powers and cofactor relationships determine every event.

For v29, I would return directly to our earlier **prime-gap evolution, Fibonacci gears, Burau timing and FTDM interleaving research**, but apply them specifically to the predecessor witness endpoint population.

The question is now much more targeted:

**Can every prime endpoint participating in the previous PA-PA population simultaneously lose its +6 continuation, without the same source evolution producing a new PA-PA birth?**

# **5UP v29 — Repeating Middle and Collapsing Interference**

**Yes. Your collapsing-interference rule is an exact consequence of the multiplicative onset geometry, and it gives us a useful way to reduce the dependencies between bitmaps.**

There is an important distinction: we can eliminate impossible *multiplicative* interactions between bitmap blocks before performing the additive MUR comparison.

## **1. Your bitmap interference sequence**

Let each bitmap have physical width \\(A=N!\\), and number them starting at

\\[ B_i=[iA,(i+1)A),\qquad i\ge1. \\]

If a source address \\(p\in B_i\\) produces a proper multiple \\(mp\\), where \\(m\ge2\\), then

\\[ mp\ge miA\ge2iA. \\]

Therefore,

\\[ \boxed{B_i\text{ cannot generate a proper multiple in }B_j \quad\text{when }j<2i.} \\]

**Collapsing multiplicative interference**

Interaction geometrically possible

Interaction impossible

Rows represent source bitmaps; columns represent destination bitmaps. Green cells permit an interaction, but do not guarantee one.

That is exactly your sequence:

| Source bitmap | Subsequent bitmaps it cannot strike | First possible destination |
| ------------- | ----------------------------------- | -------------------------- |
| B1            | —                                   | B2                         |
| B2            | B3                                  | B4                         |
| B3            | B4, B5                              | B6                         |
| B4            | B5, B6, B7                          | B8                         |
| B5            | B6 through B9                       | B10                        |

The interference-free region grows with the source bitmap index.

This assumes bitmap numbering begins with the wave following Wave-0, as above. If we number Wave-0 itself as Bitmap 1, the indices need to be shifted accordingly.

## **2. The interference collapses even faster for Exact Species**

We can generalize your observation beyond ordinary multiplication.

Let

\\[ p=iA+r,\qquad 0\le r\<A. \\]

Its \\(m\\)-th multiple has the exact placement

\\[ mp=A(mi)+mr. \\]

Consequently, its destination bitmap is

\\[ \boxed{ j=mi+\left\lfloor\frac{mr}{A}\right\rfloor. } \\]

For a powered species generated by

\\[ x=cp^e, \\]

the destination satisfies

\\[ \boxed{ j\ge ci^eA^{e-1}. } \\]

This is particularly useful for the Newton Energy Bomb because the exponent-dependent interference regions collapse at different rates.

| Generation mechanism                  | Earliest possible destination |
| ------------------------------------- | ----------------------------- |
| Ordinary proper multiple              | \\(2i\\)                      |
| Proper multiple on an odd rail        | \\(3i\\)                      |
| Proper multiple on a mod-12 unit rail | \\(5i\\)                      |
| Pure square                           | \\(Ai^2\\)                    |
| Pure cube                             | \\(A^2i^3\\)                  |
| General powered attachment            | \\(ci^eA^{e-1}\\)             |

These are physical lower limits, not statistical estimates.

**Newton Energy — collapsing interference matrix**

LinearUnit railsSquareCube

Factorial anchor

4!5!6!

Green positions permit the selected generation mechanism. Square and cube onset moves beyond the first twelve destination bitmaps entirely.

**Earliest possible destination from B1:** 2

Your collapsing-interference mechanism therefore applies directly to the exponent limits of the existing Exact Species generator.

## **3. This explains why the Wave-0 alphabet is self-contained**

There is an even stronger restriction for LPF ownership.

If a prime \\(p\in B_i\\) is the least prime factor of a composite \\(x\\), then

\\[ x\ge p^2. \\]

Consequently,

\\[ \boxed{j\ge Ai^2.} \\]

For every destination bitmap satisfying

\\[ j\<A, \\]

no newly generated prime from any bitmap \\(B_i\\), \\(i\ge1\\), can become an active composite LPF owner.

This recovers the existing square-frontier result:

\\[ \boxed{x\<A^2\implies \operatorname{LPF}(x)\<A \quad\text{for composite }x.} \\]

In other words, your collapsing-interference observation is the **block-level geometric expression of our existing&#x20;**\\(P_n^2\\)**&#x20;rule**.

A newly generated prime may still appear as the GPF of a composite within the square horizon. But it cannot introduce a new LPF strike there.

The existing quotient-shear mechanism recovers that remaining singleton factor without introducing another active source clock.

This is exactly why we should preserve both LPF and GPF ancestry rather than treat every new prime as an immediate new obstruction source.

## **4. There are actually two collapsing dependency maps**

The first map controls multiplicative generation.

The second controls additive reflection.

Let

\\[ E=AQ+R, \\]

and let the two endpoints belong to bitmap blocks \\(i,j\\):

\\[ a=Ai+r_a,\qquad b=Aj+r_b. \\]

Since \\(a+b=E\\),

\\[ \boxed{ i+j= \begin{cases} Q,&r_a+r_b\<A,\\\ Q-1,&r_a+r_b\ge A. \end{cases} } \\]

**Multiplicative generation**

Growing exclusion region

\\[ j\ge2i \\]

**Additive MUR reflection**

Two reflected diagonals, example Q=9

\\[ i+j\in\\{Q-1,Q\\} \\]

This means that we do not need to compare every bitmap against every other bitmap.

**For a fixed target, each lower bitmap has at most two possible reflected upper bitmap indices.**

The multiplicative and additive maps are different, but they compose naturally.

## **5. Exact block-level OMC formula**

Define the local PA polynomial of bitmap \\(i\\):

\\[ F_i(Z)= \sum\_{r=0}^{A-1}P_A(Ai+r)Z^r. \\]

For two clipped arms \\(F,G\\), the exact ordered PA-PA population is

\\[ \boxed{ \begin{aligned} C(E)={}& \sum\_{i+j=Q}[Z^R]F_iG_j\\\ &+\sum\_{i+j=Q-1}[Z^{A+R}]F_iG_j. \end{aligned} } \\]

We have eliminated every impossible bitmap comparison before performing the actual correlation.

Since \\(12\mid A\\), all six even-species rail rules remain intact. The fractional windows and physical clips can also remain attached to their individual blocks.

I tested this formulation at widths \\(120\\) and \\(720\\) on every v29 target.

**Block-pair calculation population**

Unrestricted block-pair candidates

# **10,518**

After exact reflected-diagonal restriction

# **4,639**

55.9% fewer candidate block products across the tested clips. This is a reduction in calculation population, not a measured end-to-end runtime improvement.

All resulting coefficients agree exactly with the original PA-PA calculations.

## **6. Connect this to the Repeating Middle**

The other major v29 investigation concerns maximal runs of primes under the \\(+6\\) parent clock.

Suppose a fixed clipped bitmap contains

\\[ p,\ p+6,\ p+12,\ldots,p+6(m-1), \\]

all prime.

Except for the prime-5 header, such a run can contain at most four consecutive positions.

Why?

Because five consecutive \\(+6\\) positions cover all five residues modulo 5. At least one must be divisible by five.

\\[ \boxed{m\le4\qquad(p>5).} \\]

This gives the parent-clock waveform a universal local timing limit.

Consider two such runs.

**Illustrative +6 run-pair geometry**

Geometric illustration of two four-slot runs, before imposing primality. Equal-sum diagonals produce consecutive parent-clock targets.

For actual prime runs of lengths \\(m,n\\), their PA-PA sum support is

\\[ a+b,\ a+b+6,\ldots,a+b+6(m+n-2). \\]

Consequently, a fixed pair of runs can support at most seven consecutive parent-clock targets when both arms exclude 5.

This explains something important about the Repeating Middle: **the physical bitmap can be retained indefinitely, while individual PA-PA replay relationships have finite lifetimes.**

The system therefore requires both replay and new births.

## **7. Newtonian birth and expiration markers**

Rather than record every position in a maximal prime run, define its two boundary markers.

A run beginning at \\(a\\), of length \\(m\\), has polynomial

\\[ F(Z)=Z^a+Z^{a+6}+\cdots+Z^{a+6(m-1)}. \\]

Multiplying by \\(1-Z^6\\) gives

\\[ \boxed{ (1-Z^6)F(Z)=Z^a-Z^{a+6m}. } \\]

Every internal position cancels.

The complete run is encoded by its starting position and the first position after its end.

For the complete two-arm waveform,

\\[ M_F=(1-Z^6)F,\qquad M_G=(1-Z^6)G. \\]

Therefore,

\\[ \boxed{ (1-Z^6)^2FG=M_FM_G. } \\]

Writing \\(C(E)\\) for the ordered PA-PA count, we obtain the exact Newton second difference:

\\[ \boxed{ C(E)-2C(E-6)+C(E-12) = [Z^E]M_FM_G. } \\]

We can calculate the renewal of the original PA-PA correlation directly from its signed birth and expiration markers.

For the unordered lower-half count, we retain the appropriate midpoint and clipping corrections.

## **8. Your collapsing interference simplifies the markers too**

Suppose a complete physical waveform is divided into factorial bitmap blocks.

The \\(+6\\) derivative can cross at most one adjacent bitmap boundary.

Consequently, the marker population of bitmap \\(i\\) depends only on:

- Its own PA bitmap.
- The final six physical positions of the preceding bitmap.

We obtain

\\[ \boxed{ M_i= F_i-\operatorname{low}\_A(Z^6F_i) -\operatorname{high}\_A(Z^6F\_{i-1}). } \\]

Here `low` retains local exponents below \\(A\\), while `high` transports the overflow into the next block.

This provides three different exact dependency restrictions.

| Operation                         | Dependency restriction                           |
| --------------------------------- | ------------------------------------------------ |
| Multiplicative species generation | \\(j\ge2i\\), with stronger powered onset limits |
| Newton parent-clock markers       | Current and immediately preceding bitmap         |
| Additive PA-PA reflection         | Two reflected bitmap diagonals                   |

**This is probably the most useful combined result of v29.**

We can reduce three separate computational operations without changing the existing Exact Flicker mathematics.

## **9. Actual Repeating Middle renewal results**

I reused the earlier midpoint checkpoints and the v25 binding extremis failure.

| Repeating Middle frontier \\(H\\) | Minimum PA-PA reserve |
| --------------------------------- | --------------------- |
| 120                               | 1                     |
| 720                               | 2                     |
| 5,040                             | 16                    |
| 5,760                             | 17                    |
| 6,480                             | 21                    |
| 7,920                             | 25                    |

The marker formulation reproduces these exact populations.

I also examined the previously failing narrow extremis carrier around \\(E=25,316,042\\).

A particularly interesting transition occurs six positions later:

| Target     | Active run pairs | Births | Expirations |
| ---------- | ---------------- | ------ | ----------- |
| 25,316,048 | 6                | 6      | 6           |
| 25,316,054 | 3                | 3      | 0           |

Every active run pair at the first target expires before the second.

Yet the next parent target succeeds through three new run-pair births.

This is an actual example of **complete replay expiration followed by successful renewal**, with no surviving predecessor pair on that physical clip.

It demonstrates why the birth channel cannot be omitted from the Repeating Middle calculus.

## **10. Verification summary**

Original target comparisons

# **6,712**

Newton second-difference checks

# **6,646**

Block-level coefficient checks

# **13,424**

Multiplicative onset addresses audited

# **76,744**

Repeating Middle reset comparisons

# **1,512**

Arithmetic discrepancies

# **0**

The earlier known empty extremis clip was reproduced rather than concealed. Physical bisection repairs that particular failure, as before.

## **11. Research package**

Download 5UP Repeating Middle and Collapsing Interference v29

The package includes:

| File                   | Contents                                          |
| ---------------------- | ------------------------------------------------- |
| REPORT.md              | Complete mathematical derivations and limitations |
| collapse.py            | Multiplicative onset and additive block routing   |
| marker_compile.py      | Exact Newton marker compiler                      |
| run_renewal.py         | Parent-clock run generation                       |
| Collapse onset results | Source and exponent exclusion audit               |
| Block routing results  | Reduced exact convolution                         |
| Reset transport        | Repeating Middle signed edits                     |
| Six-species results    | Individual even-family renewal populations        |

The current Lean source and toolchain were not available in this runtime. I used the existing theory tracker and native v27–v28 implementations. No kernel files were modified, no new Lean theorem was compiled, and no additional axioms were introduced.

## **12. Where I think this takes us**

**Factorial / Primorial source alphabet**

Existing exact generator

**Collapsing multiplicative interference**

\\(j\ge ci^eA^{e-1}\\)

**Exact RSC and PA waveform**

Fixed 12-position cells

**Repeating Middle Newton markers**

\\(M=(1-Z^6)F\\)

**Two-diagonal fractional MUR**

\\(i+j\in\\{Q-1,Q\\}\\)

**Remaining renewal invariant**

Births must replenish expired PA-PA support.

Your observation helps substantially with the computational dependency problem. It tells us which source blocks can be ignored entirely, which marker blocks need updating, and which bitmap pairs need comparison.


**For v30, I would investigate whether the collapsing multiplicative interference, together with the bounded lifetime of each parent-clock run, imposes a compulsory birth schedule.** That would connect your source-generation geometry directly to the remaining renewal invariant rather than merely compressing the existing calculation.

# 5UP / MUR / FiberSpace — Flicker: Dynamic Arithmetic-State Computation

## 1. What Flicker represents

Flicker is the change in realized modular, prime, composite, or owner state as the arithmetic Wave advances between aligned segments.

The central mathematical relationship is

\\[ \boxed{ \text{Fixed lower-modular structure} + \text{moving higher-prime phases} = \text{realized Flicker}. } \\]

Flicker provides a way to study the movement of arithmetic obstructions over the natural numbers while preserving the underlying factorial, primorial, and modular-signature geometry.

Its principal applications are:

- Tracking prime and twin-prime positions across factorial Wave segments.
- Measuring the arrival, departure, and transfer of least-prime-factor owners.
- Identifying exact modular phase-return cycles.
- Studying the influence of newly activated prime-square thresholds.
- Computing exact obstruction populations and capacity discrepancies.
- Developing deterministic survival and continuance bounds for Goldbach and Twin Prime research.
- Building compact HPC representations using periodic masks, signed ledgers, and finite-prefix queries.

The project distinguishes several forms of Flicker because they measure different arithmetic properties of the same underlying coordinates.

| Flicker layer           | What changes                               | Mathematical object           |
| ----------------------- | ------------------------------------------ | ----------------------------- |
| Raw modular Flicker     | Divisibility by a selected prime           | Modular zero/strike indicator |
| Candidate Flicker       | Survival under selected modular filters    | Finite admissible set         |
| Prime-occupancy Flicker | Actual prime positions                     | Prime bitmap                  |
| OMC Flicker             | First obstruction owner                    | Disjoint LPF-owner sets       |
| Paired Flicker          | Complementary or twin-pair survival        | Paired candidate bitmap       |
| Signed Flicker          | Net gain/loss or stage discrepancy         | Integer-valued ledger         |
| Resonance Flicker       | Collision of two forbidden residue classes | CRT local factor              |

The framework retains both the movement of individual positions and the aggregate change in population. These produce different measurements and lead to different arithmetic theorems.

## 2. The arithmetic foundations: factorial Wave and Prefix coordinates

Let

\\[ A=N! \\]

be a factorial anchor and

\\[ W=N^\\#=\prod\_{\substack{p\le N\\\p\text{ prime}}}p \\]

the corresponding primorial.

Since \\(W\mid A\\), define

\\[ \boxed{\Gamma=\frac AW.} \\]

Thus

\\[ \boxed{A=\Gamma W.} \\]

Every integer position within one factorial Prefix has a unique representation

\\[ \boxed{u=cW+a} \\]

with

\\[ 0\le c<\Gamma,\qquad 0\le a\<W. \\]

For the recurring lower-prime-safe population, impose

\\[ \gcd(a,W)=1. \\]

Define the fixed structural Prefix set

\\[ \boxed{ U_N= \\{cW+a:0\le c<\Gamma,\ 0\le a\<W,\ \gcd(a,W)=1\\}. } \\]

Its cardinality is

\\[ \boxed{ K_N=|U_N|=\Gamma\varphi(W). } \\]

Every aligned Wave segment carries the same \\(K_N\\) structural slots.

### 2.1 Moving a slot into a Wave segment

For segment index \\(j\ge1\\), define

\\[ \boxed{x_j(u)=jA+u.} \\]

Substituting the full Prefix coordinate gives

\\[ \boxed{ x_j(c,a)=(j\Gamma+c)W+a. } \\]

This equation is the exact arithmetic connection between Flicker and the accepted C4 Shear coordinates.

For every prime \\(p\le N\\),

\\[ x_j(u)\equiv u\pmod p, \\]

because \\(p\mid A\\).

Consequently,

\\[ \boxed{ \gcd(x_j(u),W)=\gcd(u,W)=1 } \\]

for every structurally safe slot and every segment \\(j\\).

Status: universal arithmetic theorem, valid for all eligible anchors, full Prefix slots, and segment indices.

The lower-prime mask is fixed. The changing higher-prime residues create the moving arithmetic state measured by Flicker.

### 2.2 Why the complete slot matters

The two coordinates \\(c\\) and \\(a\\) serve different roles:

- \\(a\\) identifies the residue within the primorial wheel.
- \\(c\\) identifies the factorial copy of that residue.

For a higher prime \\(q>N\\), the modular phase depends on both coordinates:

\\[ x_j(c,a)\equiv(j\Gamma+c)W+a\pmod q. \\]

Thus different factorial copies with the same \\(a\\) can have different higher-prime phases.

This is why the later full-slot Flicker experiments retained the complete coordinate \\((c,a)\\). The resulting measurements preserve the exact locations of prime occupancy, twin occupancy, and owner return.

## 3. Raw modular Flicker: the exact higher-prime clock

Fix a prime \\(q>N\\).

At a particular Prefix slot \\(u\\), define the raw strike indicator

\\[ \boxed{ H_q(j,u)= \begin{cases} 1,&q\mid jA+u,\\\ 0,&q\nmid jA+u. \end{cases} } \\]

Because \\(q\\) is greater than \\(N\\), it is coprime to \\(A=N!\\).

Therefore \\(A^{-1}\pmod q\\) exists.

Solving

\\[ jA+u\equiv0\pmod q \\]

gives the exact strike phase

\\[ \boxed{ j\equiv-uA^{-1}\pmod q. } \\]

This tells us precisely which Wave segments contain a \\(q\\)-divisible integer at a fixed Prefix position.

### 3.1 Infinite phase-return theorem

For every integer \\(j\\),

\\[ \boxed{ H_q(j+q,u)=H_q(j,u). } \\]

More generally,

\\[ \boxed{ H_q(j+h,u)=H_q(j,u) \quad\text{for all }j,u \quad\text{when }q\mid h. } \\]

The complete raw \\(q\\)-strike pattern has period \\(q\\) in the segment coordinate.

For a fixed slot, each period contains exactly one strike phase.

This is the raw higher-prime Flicker clock.

Status: universal theorem over infinitely many Wave segments.

### 3.2 Full-slot phase formula

Using

\\[ u=cW+a,\qquad A=\Gamma W, \\]

the strike condition becomes

\\[ (j\Gamma+c)W+a\equiv0\pmod q. \\]

Because \\(\gcd(W,q)=1\\),

\\[ \boxed{ c\equiv-j\Gamma-aW^{-1}\pmod q. } \\]

This is the compact cell-coordinate version of the same phase rule.

It is particularly useful computationally: rather than testing every factorial copy \\(c\\), the engine can calculate the forbidden copy residue and enumerate the relevant values through a bounded arithmetic progression.

### 3.3 Example: \\(N=5\\), external prime 7

Take

\\[ A=5!=120,\qquad W=30,\qquad\Gamma=4. \\]

Choose the Prefix-safe slot \\(u=11\\).

Then

\\[ x_j=120j+11. \\]

Modulo 7,

\\[ 120\equiv1\pmod7. \\]

Therefore

\\[ x_j\equiv j+4\pmod7. \\]

The strike condition is

\\[ \boxed{j\equiv3\pmod7.} \\]

Prime-7 strike clock for the full Prefix slot \\(u=11\\)

j=1

·

j=2

·

j=3

j=4

·

j=5

·

j=6

·

j=7

·

j=8

·

j=9

·

j=10

j=11

·

j=12

·

j=13

·

j=14

·

The raw strike occurs at segments 3 and 10, then 17, 24, and every subsequent segment congruent to 3 modulo 7.

At \\(j=3\\),

\\[ x_3=371=7\cdot53. \\]

At \\(j=10\\),

\\[ x\_{10}=1211=7\cdot173. \\]

Both positions are properly divisible by 7. Since 7 is the first external prime beyond the \\(N=5\\) support, each is also a first-LPF-owner 7 event.

This example illustrates the connection between the periodic modular clock and exact owner classification.

## 4. The different measurements of Flicker

The project developed several precise metrics because an arithmetic population can remain nearly constant while its individual members change extensively.

Let \\(U_N\\) be the fixed lower-prime-safe Prefix set, with

\\[ K=|U_N|. \\]

Let

\\[ S_j=\\{u\in U_N:x_j(u)\text{ is prime}\\} \\]

be the realized prime-occupancy set in segment \\(j\\).

Define

\\[ P_j=|S_j|. \\]

### 4.1 Prime occupancy and obstruction mass

The realized prime-fill fraction is

\\[ \boxed{ \operatorname{PrimeFill}\_j=\frac{P_j}{K}. } \\]

The complementary composite/obstruction population has cardinality

\\[ \boxed{D_j=K-P_j.} \\]

Its fraction is

\\[ \boxed{ f_j=\frac{D_j}{K}=1-\frac{P_j}{K}. } \\]

Historically, the project sometimes called \\(D_j\\) the Flicker count. In the expanded terminology, it is useful to call it the realized obstruction population, reserving turnover for movement between segments.

### 4.2 Net Flicker drift

Between segments \\(j\\) and \\(j+h\\), define

\\[ \Delta_hP_j=P\_{j+h}-P_j. \\]

Since \\(K\\) is constant,

\\[ \boxed{ D\_{j+h}-D_j=P_j-P\_{j+h}. } \\]

The normalized obstruction drift is

\\[ \boxed{ f\_{j+h}-f_j = \frac{P_j-P\_{j+h}}{K}. } \\]

This is an exact identity for every pair of Wave segments.

It measures the change in aggregate population.

### 4.3 Physical bitmap turnover

Define the departing prime positions

\\[ L\_{j,h}=|S_j\setminus S\_{j+h}| \\]

and the arriving prime positions

\\[ R\_{j,h}=|S\_{j+h}\setminus S_j|. \\]

Then

\\[ \boxed{ P\_{j+h}-P_j=R\_{j,h}-L\_{j,h}. } \\]

The total bitmap turnover is

\\[ \boxed{ \chi\_{j,h} = \frac{L\_{j,h}+R\_{j,h}}{K} = \frac{|S_j\triangle S\_{j+h}|}{K}. } \\]

These formulas are universal finite-set identities.

A segment can have an approximately constant prime count while many individual positions exchange prime/composite status.

### 4.4 Example: equal population with extensive turnover

Suppose a hypothetical Wave has 100 candidate positions.

In segment \\(j\\), 25 positions are prime. In segment \\(j+1\\), 25 positions are prime.

Suppose 20 former prime positions become composite and 20 previously composite positions become prime.

Then

\\[ P_j=P\_{j+1}=25. \\]

Therefore

\\[ \boxed{\Delta P=0.} \\]

But the bitmap turnover is

\\[ \boxed{|S_j\triangle S\_{j+1}|=40.} \\]

So net drift is zero while 40% of the candidate coordinates change their prime/composite classification.

This distinction became one of the most important conclusions from the OMC Flicker experiments.

## 5. OMC Flicker: exact first-owner dynamics

The OMC layer replaces overlapping raw prime-strike counts with unique least-prime-factor ownership.

For a realized composite \\(x_j(u)\\), define

\\[ \boxed{ o_j(u)=\operatorname{LPF}(x_j(u)). } \\]

For a prime survivor, use a separate survivor label, conventionally \\(o_j(u)=0\\).

For each eligible owner prime \\(q\\), define

\\[ \boxed{ D_q(j)= \\#\\{u\in U_N:o_j(u)=q\\}. } \\]

The owner sets are disjoint, giving

\\[ \boxed{ D_j=\sum_qD_q(j). } \\]

With a complete square-root factor horizon, the exact population identity is

\\[ \boxed{ K=P_j+\sum_qD_q(j). } \\]

This is a universal finite owner-partition identity under the complete factor classification.

### 5.1 Signed owner transfer

Define

\\[ \boxed{ T\_{j,h}=D\_{j+h}-D_j. } \\]

Because the structural candidate count is constant,

\\[ \boxed{ P\_{j+h}=P_j-T\_{j,h}. } \\]

Therefore

\\[ \boxed{ T\_{j,h}\<P_j \iff P\_{j+h}>0. } \\]

This is an exact one-sided survival criterion.

It provides a particularly natural bridge from Flicker to capacity proofs: bound the net new owner burden more tightly than the previously available prime population.

### 5.2 Owner-state turnover

The full OMC state includes the owner label at every position.

Define

\\[ \boxed{ \Xi\_{j,h} = \\#\\{u\in U_N:o_j(u)\ne o\_{j+h}(u)\\}. } \\]

There are three kinds of changes:

- Prime survivor becomes composite.
- Composite becomes prime survivor.
- Composite remains composite while its LPF owner changes.

The exact turnover count is the sum of these three disjoint populations.

This richer information shows how ownership can be highly dynamic even when its aggregate count changes slowly.

## 6. The Milestone 4 result: massive owner turnover with small net drift

The hardened \\(N=11\\) OMC experiment is particularly informative.

For

\\[ A=11!=39,916,800,\qquad W=2310,\qquad\Gamma=17,280, \\]

the complete lower-prime-safe population per segment is

\\[ \boxed{ K=17,280\cdot480=8,294,400. } \\]

The finite exact OMC run measured:

| Segment | Owned composite positions | Prime survivors |
| ------- | ------------------------- | --------------- |
| 1       | 6,063,099                 | 2,231,301       |
| 2       | 6,126,493                 | 2,167,907       |
| 10      | 6,283,794                 | 2,010,606       |
| 50      | 6,430,658                 | 1,863,742       |
| 100     | 6,489,474                 | 1,804,926       |

Every row satisfies

\\[ \boxed{D_j+P_j=8,294,400.} \\]

Creating chart

Between segments 1 and 2, the net owner increase was

\\[ \boxed{ T\_{1,1}=6,126,493-6,063,099=63,394. } \\]

That is approximately 0.764% of the fixed candidate population.

Yet the complete owner-state turnover was

\\[ \boxed{ \Xi\_{1,1}=7,725,112, } \\]

or approximately 93.14% of all candidate coordinates.

Exact OMC changes, segment 1 → 2

Creating chart

All three classes are disjoint. Together they account for 7,725,112 changing owner states.

The two prime/composite transfers yield

\\[ \boxed{ 1,662,013-1,598,619=63,394. } \\]

That exactly reproduces the net owner increase.

### 6.1 The computational consequence

The OMC research identified two substantially different representations.

A physical owner bitmap changes at millions of coordinates between adjacent segments.

An owner-count spectrum is much more stable.

Define

\\[ \boxed{ \mathbf D(j)=(D_q(j))\_q. } \\]

For segment 1 to 2, the measured \\(L^1\\) spectrum change was

\\[ \boxed{ \sum_q|D_q(2)-D_q(1)|=194,086, } \\]

only about 2.34% of the candidate population.

This suggests an efficient HPC representation:

\\[ \boxed{ \text{Owner-count spectrum} + \text{exact phase functions} + \text{owner-priority rules}. } \\]

Such a representation retains proof-relevant totals and modular reconstruction information while allowing physical owner labels to be generated on demand.

Status: The turnover and spectrum figures are finite-exact results from the hardened \\(N=11\\) run. The general owner-partition and signed transfer identities hold for every finite candidate space satisfying their definitions.

## 7. Raw hits, overlapping shadows, and exact ownership

Higher-prime raw strike sets overlap.

For a selected prime \\(q\\), define

\\[ H_q(j)=\\{u\in U_N:q\mid x_j(u)\\}. \\]

A composite position may lie in several such sets.

OMC assigns each composite position to its least prime factor, giving a disjoint partition.

The \\(N=11\\) audit measured:

| Segment | Raw higher-prime hits | Unique composite owners | Overlapping raw hits beyond unique owners |
| ------- | --------------------- | ----------------------- | ----------------------------------------- |
| 1       | 48,038,901            | 6,063,099               | 41,975,802                                |
| 100     | 55,802,245            | 6,489,474               | 49,312,771                                |

The exact union count is obtained through the owner partition:

\\[ \boxed{ \left|\bigcup_qH_q(j)\right| = \sum_qD_q(j), } \\]

with the prime stages extended through the complete eligible factor horizon.

The sum of raw incidence counts measures all prime hits, including repeated hits on the same integer.

The sum of owner counts measures unique composite positions.

This separation is essential for capacity accounting, because strict survivor calculations use the number of physically distinct blocked candidates.

## 8. Same-owner return: the exact divisibility theorem

Suppose the same Prefix position \\(u\\) has higher-prime owner \\(q>N\\) in both Wave segments \\(j\\) and \\(j+h\\).

Then

\\[ q\mid jA+u \\]

and

\\[ q\mid(j+h)A+u. \\]

Subtracting,

\\[ q\mid hA. \\]

Because \\(q>N\\) and \\(A=N!\\),

\\[ \gcd(q,A)=1. \\]

Therefore

\\[ \boxed{q\mid h.} \\]

This is a universal arithmetic theorem.

It gives a precise restriction on which owner labels can persist between two aligned Wave segments.

If \\(h\\) has external prime divisors

\\[ q_1,\ldots,q_r, \\]

then a persistent higher-prime owner must belong to that collection.

### 8.1 Finite-exact return data

The \\(N=11\\) Milestone 4 audit found:

| Segment shift \\(h\\) | Same-owner composite positions |
| --------------------- | ------------------------------ |
| 1                     | 0                              |
| 4                     | 0                              |
| 9                     | 0                              |
| 11                    | 0                              |
| 13                    | 638,031                        |
| 17                    | 412,843                        |
| 19                    | 325,925                        |
| 23                    | 240,906                        |
| 29                    | 174,442                        |
| 49                    | 0                              |
| 99                    | 0                              |

The observed nonzero cases occur at shifts divisible by eligible higher primes.

For \\(N=11\\), the first external prime is 13.

At shift \\(h=13\\), the entire raw 13-strike pattern returns. Because every Prefix-safe composite properly divisible by 13 has first owner 13, its first-owner mask returns as well.

In the tested segment pair,

\\[ \boxed{D\_{13}(1)=638,031} \\]

and the same-owner return count was exactly 638,031.

### 8.2 The general owner-return rule

For any higher prime \\(q\\), raw return occurs when

\\[ q\mid h. \\]

To obtain first-owner return, the candidate also satisfies the complete smaller-prime safety condition and the properness condition.

Thus the owner-return set is

\\[ \boxed{ \operatorname{OwnerReturn}\_q(j,h) = H_q(j)\cap H_q(j+h) \cap \operatorname{FirstOwnerSafe}\_q(j) \cap \operatorname{FirstOwnerSafe}\_q(j+h). } \\]

This is an exact set formulation.

It supports the following useful research representation:

\\[ \boxed{ \text{owner return} = \text{phase-aligned strikes} \cap \text{proper first-owner conditions}. } \\]

The accepted C2b/C3b owner-mask and query machinery supplies the appropriate arithmetic interface for these intersections.

## 9. The moving square frontier

A new prime \\(q\\) first becomes the least prime factor of a composite at

\\[ \boxed{q^2.} \\]

For Wave segment

\\[ [jA,(j+1)A), \\]

newly activated LPF-owner primes have square thresholds inside the segment:

\\[ \boxed{ jA\le q^2<(j+1)A. } \\]

Equivalently, their locations are governed by the square-root interval between the two segment boundaries.

The width of that interval is

\\[ \sqrt{(j+1)A}-\sqrt{jA}. \\]

Rationalizing,

\\[ \boxed{ \sqrt{(j+1)A}-\sqrt{jA} = \frac{\sqrt A}{\sqrt{j+1}+\sqrt j}. } \\]

This width decreases as \\(j\\) increases.

Status: universal arithmetic identity and monotonic geometric relationship.

### 9.1 Finite frontier measurements

The \\(N=11\\) OMC audit measured:

| Wave segment | Newly activated frontier-owner primes | Frontier-owned composite positions |
| ------------ | ------------------------------------- | ---------------------------------- |
| 1            | 289                                   | 93,026                             |
| 2            | 218                                   | 50,439                             |
| 10           | 97                                    | 10,049                             |
| 20           | 74                                    | 5,184                              |
| 50           | 39                                    | 1,680                              |
| 100          | 31                                    | 951                                |

The measured frontier contribution declined substantially over this range.

At segment 1, frontier-owned composites represented approximately 1.534% of the total owned composite population.

At segment 100, they represented approximately 0.0147%.

The research interpretation is that the mature Wave's composite population increasingly consists of inherited owner stages, while newly activated square-frontier owners form a smaller component in the tested later segments.

This motivates a signed decomposition of the obstruction population into established owner stages and newly activated stages:

\\[ \boxed{ D_j=D_j^{\mathrm{inherited}}+D_j^{\mathrm{frontier}}. } \\]

For stagewise capacity analysis, the exact classification must be defined relative to the chosen segment boundary and owner activation schedule.

The shrinking geometric frontier supplies one ingredient for future bounds on the number and weight of new owner activations.

## 10. Next-prime Flicker: the first complete phase-return cycle

Let \\(p\\) be the least prime greater than \\(N\\).

This prime has a special role because it is the first external obstruction prime.

Its phase is

\\[ \boxed{ j\equiv-uA^{-1}\pmod p. } \\]

The exact return is

\\[ \boxed{ H_p(j+p,u)=H_p(j,u). } \\]

On a Prefix-safe position properly divisible by \\(p\\), the first owner is \\(p\\).

Therefore the next-prime return has especially simple owner semantics.

### 10.1 The \\(N=10\\), \\(p=11\\) experiment

At \\(N=10\\),

\\[ A=10!=3,628,800,\quad W=210,\quad\Gamma=17,280. \\]

The full lower-prime-safe candidate population is

\\[ \boxed{K=829,440.} \\]

The paired \\(+2\\) Prefix-safe population is

\\[ \boxed{K\_{+2}=259,200.} \\]

The next prime is 11.

The first full external phase cycle returns after 11 Wave segments, at the expanded anchor

\\[ \boxed{11\cdot10!=11!.} \\]

The October 7 audit included 33 Wave segments, more than 27 million left-phase checks, more than 8.5 million right \\(+2\\) checks, and zero next-prime owner-mask mismatches.

### 10.2 Aggregate Flicker stabilization

The experiment compared aggregate prime and twin occupancy changes before and after the first 11-cycle return.

Mean absolute adjacent fill drift — \\(N=10\\), \\(p=11\\)

Creating chart

# 81.3%

Reduction in mean absolute prime-fill drift

# 75.1%

Reduction in mean absolute twin-fill drift

These are finite-exact experimental measurements.

The physical prime and twin bitmaps continue to change substantially. The observed stabilization is strongest in the aggregate occupancy measurements.

### 10.3 Same-phase residual contraction

The same audit compared positions separated by a full next-prime return:

\\[ j\longmapsto j+11. \\]

The raw 11-phase aligns exactly.

After accounting for the returned first-owner layer, the mean absolute normalized residual differences were:

| Quantity       | First measured return cycle | Next measured return cycle | Reduction |
| -------------- | --------------------------- | -------------------------- | --------- |
| Prime residual | 0.01676805                  | 0.00662407                 | 60.5%     |
| Twin residual  | 0.00837086                  | 0.00293526                 | 64.9%     |

The exact cancellation of the next-prime owner mask isolates the remaining changes among higher-prime phases and square-frontier activations.

This supports the working hierarchy

\\[ \boxed{ \text{Fixed Prefix} \rightarrow \text{first-prime return} \rightarrow \text{higher-prime return} \rightarrow \text{residual owner capacity}. } \\]

The next theorem-development objective is a deterministic upper bound for the residual after successive externally aligned owner layers have been accounted for.

## 11. Simultaneous multi-prime Flicker returns

Let the first \\(k\\) external primes be

\\[ p_1\<p_2<\cdots\<p_k. \\]

Define

\\[ \boxed{ H_k=\prod\_{i=1}^kp_i. } \\]

For every included prime \\(p_i\\),

\\[ p_i\mid H_k. \\]

Therefore

\\[ \boxed{ H\_{p_i}(j+H_k,u)=H\_{p_i}(j,u) } \\]

for all selected positions \\(u\\).

This is a universal infinite periodicity theorem.

For \\(N=10\\), the first external primes are 11, 13, and 17, giving

\\[ H_1=11,\quad H_2=143,\quad H_3=2431. \\]

The raw modular patterns for these three primes align simultaneously after 2,431 factorial segments.

For actual first-owner calculations, the engine uses the complete set of earlier eligible primes and the physical square frontier.

The proposed multi-prime audit records three separate counts: returned raw strike positions, returned proper obstruction positions, and returned first-owner positions.

This provides the arithmetic basis for progressively canceling known periodic owner layers and measuring the remaining obstruction population.

## 12. Direct and reverse Flicker: one modular mechanism, two arithmetic geometries

The direct/reverse experiments introduced an important unification.

Let

\\[ B=\Gamma W, \qquad W=P^\\#, \\]

where \\(\Gamma\\) is \\(P\\)-smooth.

For a multiplier \\(X\ge1\\), consider two arithmetic families.

The direct family studies prime-pair occupancy at

\\[ \boxed{n,\qquad n+XB.} \\]

The reverse family studies complementary prime-pair occupancy at

\\[ \boxed{n,\qquad XB-n.} \\]

Direct pairs have fixed difference \\(XB\\).

Reverse pairs have fixed sum \\(XB\\), connecting them to Goldbach geometry.

### 12.1 Direct local exclusion rule

Take an external odd prime \\(q>P\\).

For the direct pair, the forbidden conditions are

\\[ n\equiv0\pmod q \\]

and

\\[ n+XB\equiv0\pmod q. \\]

Equivalently,

\\[ \boxed{ n\equiv0,\\,-XB\pmod q. } \\]

Because the prime factors of \\(B\\) are all at most \\(P\\),

\\[ \gcd(q,B)=1. \\]

Therefore the two forbidden residues coincide precisely when

\\[ \boxed{q\mid X.} \\]

When \\(q\mid X\\), exactly one residue class is forbidden.

When \\(q\nmid X\\), exactly two residue classes are forbidden.

The local admissible count is

\\[ \boxed{ a_q(X)= \begin{cases} q-1,&q\mid X,\\\ q-2,&q\nmid X. \end{cases} } \\]

This is a universal arithmetic theorem for external odd prime moduli.

### 12.2 Reverse local exclusion rule

For the reverse pair,

\\[ n,\qquad XB-n, \\]

the forbidden residues are

\\[ \boxed{ n\equiv0,\ XB\pmod q. } \\]

Again, the two classes coincide exactly when \\(q\mid X\\).

Therefore direct and reverse configurations have the same local admissible cardinality:

\\[ \boxed{ a_q^{\rm direct}(X) = a_q^{\rm reverse}(X). } \\]

This is the direct/reverse modular duality.

The two orientations differ geometrically, but their complete-period CRT local populations agree.

### 12.3 Example: resonance at prime 7

Take

\\[ B=120,\qquad q=7. \\]

For multiplier \\(X=1\\),

\\[ XB=120\equiv1\pmod7. \\]

The direct pair excludes residues

\\[ n\equiv0,6\pmod7. \\]

Therefore five of the seven classes are admissible.

For multiplier \\(X=7\\),

\\[ XB=840\equiv0\pmod7. \\]

Both forbidden classes collapse into the single class \\(n\equiv0\\).

Now six of the seven classes are admissible.

The local capacity increases from

\\[ 5\quad\text{to}\quad6. \\]

The exact resonance ratio is

\\[ \boxed{\frac65.} \\]

The same change occurs in reverse complementary geometry.

## 13. The external-prime resonance product

The previous rule extends multiplicatively through CRT.

For a finite collection \\(Q\\) of distinct external odd primes, the number of locally admissible residue configurations in one complete product period is

\\[ \boxed{ C_Q(X)=\prod\_{q\in Q}a_q(X). } \\]

For a generic noncolliding multiplier, each prime contributes \\(q-2\\).

When \\(q\mid X\\), that factor becomes \\(q-1\\).

Thus the relative resonance is

\\[ \boxed{ R_Q(X)= \prod\_{\substack{q\in Q\\\q\mid X}} \frac{q-1}{q-2}. } \\]

Using every external prime divisor of \\(X\\) gives the project's external resonance factor

\\[ \boxed{ R_P(X)= \prod\_{\substack{q\mid X\\\q>P}} \frac{q-1}{q-2}. } \\]

Repeated powers of the same external prime contribute one factor, because local residue collision depends on whether \\(q\mid X\\).

Status: The local collision and finite CRT product are universal arithmetic identities.

### 13.1 Connection to the twin-prime singular series

For a twin pair at separation 2, an odd prime \\(q\\) forbids the two residues

\\[ 0,-2\pmod q. \\]

Its local admissible fraction is

\\[ \frac{q-2}{q}. \\]

Compared with the product of two individual prime-survival fractions,

\\[ \left(\frac{q-1}{q}\right)^2, \\]

the normalized correction is

\\[ \boxed{ \frac{q(q-2)}{(q-1)^2} = 1-\frac{1}{(q-1)^2}. } \\]

Thus the classical twin-prime local factor and the factorial-multiple resonance factor are both consequences of the same two-residue collision geometry.

For Goldbach, the relevant reflected classes are

\\[ R\equiv\pm M\pmod q. \\]

Their collision condition is \\(q\mid M\\), for odd \\(q\\).

The common mathematical pattern is:

\\[ \boxed{ \text{two forbidden classes} \rightarrow \text{one class at resonance} \rightarrow \text{increased local capacity}. } \\]

## 14. Actual prime occupancy: the Prefix-prime Flicker experiments

The earliest Prime Flicker experiments used actual primes in the factorial Prefix as source slots.

For a source prime position \\(u\\), define

\\[ I_j(u)=\mathbf1\_{\operatorname{Prime}(jA+u)}. \\]

The mean occupancy of that slot over \\(H\\) segments is

\\[ \boxed{ w_H(u)=\frac1H\sum\_{j=1}^{H}I_j(u). } \\]

The aggregate occupancy fraction is the mean over all selected source slots.

This permits study of which Prefix-prime positions repeatedly realize as primes in subsequent factorial segments.

### 14.1 Cross-\\(N\\) Prime Flicker measurements

The V1 study recorded:

| \\(N\\) | Recurring Prefix-prime slots | Mean occupancy | Standard deviation | CV       |
| ------- | ---------------------------- | -------------- | ------------------ | -------- |
| 7       | 671                          | 0.360164       | 0.031914           | 0.088611 |
| 8       | 4,227                        | 0.306153       | 0.021875           | 0.071450 |
| 9       | 30,965                       | 0.265263       | 0.016613           | 0.062629 |
| 10      | 258,685                      | 0.232336       | 0.012894           | 0.055498 |
| 11      | 2,428,951                    | 0.232841       | 0.010346           | 0.044435 |

The \\(N=7,\ldots,10\\) runs used multipliers \\(1,\ldots,100\\), while the \\(N=11\\) run used \\(1,\ldots,50\\).

Creating chart

The finite measurements show a decreasing coefficient of variation across the tested factorial scales.

### 14.2 How well resonance explained the observed fluctuations

The V2 direct/reverse experiments fitted the exact local resonance factor against realized normalized prime occupancy.

The measured coefficients of determination were:

| \\(N\\) | Direct \\(R^2\\) | Reverse \\(R^2\\) |
| ------- | ---------------- | ----------------- |
| 8       | 0.828376         | 0.822785          |
| 9       | 0.971866         | 0.964145          |
| 10      | 0.995036         | 0.996674          |
| 11      | 0.999167         | 0.999366          |

Creating chart

These are empirical results relating the exact modular resonance factor to actual prime occupancy.

The fit improves strongly at the larger tested factorial supports.

### 14.3 The support-transition interpretation

At \\(N=10\\), prime 11 lies outside the lower support and contributes an external resonance factor when \\(11\mid X\\).

At \\(N=11\\), prime 11 is included in the permanent Prefix support.

Prime 13 then becomes the next external resonance opportunity.

This gives a useful support-transition principle:

\\[ \boxed{ \text{New support prime} \rightarrow \text{permanent lower-phase rule} \rightarrow \text{external resonance moves to later primes}. } \\]

This relationship is exact at the modular level and supported by the finite occupancy experiments.

## 15. Smooth-depth Flicker: the inverse-square-root empirical law

The next experiments separated two variables that factorials ordinarily change together:

1. Prime support, represented by \\(W=P^\\#\\).
2. Smooth depth, represented by \\(\Gamma\\).

They used generalized anchors

\\[ \boxed{B=\Gamma P^\\#,} \\]

with every prime factor of \\(\Gamma\\) included in the support.

This allowed depth to grow while the underlying prime-support set remained fixed.

### 15.1 Exact smooth-depth algebra

Let \\(q>P\\) be prime.

Because \\(\Gamma\\) is \\(P\\)-smooth,

\\[ \boxed{q\nmid\Gamma.} \\]

And because \\(W=P^\\#\\),

\\[ \boxed{\gcd(q,W)=1.} \\]

Thus both \\(\Gamma\\) and \\(W\\) are invertible modulo \\(q\\).

The external strike classes remain affine in the factorial-copy coordinate:

\\[ k\equiv c_q\pmod q. \\]

The paired collision condition remains

\\[ \boxed{q\mid X.} \\]

These are universal arithmetic relationships.

### 15.2 The observed depth law

The experiments measured residual standard deviation after accounting for the dominant resonance factor.

Across three fixed-support ladders, the fitted relationship was close to

\\[ \boxed{ \sigma_P(\Gamma)\approx C_P\Gamma^{-1/2}. } \\]

The measured fits were:

| Support    | Direct fitted exponent | Reverse fitted exponent |
| ---------- | ---------------------- | ----------------------- |
| \\(P=7\\)  | −0.48828               | −0.48864                |
| \\(P=11\\) | −0.49191               | −0.49708                |
| \\(P=13\\) | −0.48553               | −0.49503                |

The logarithmic-fit \\(R^2\\) values were approximately 0.996–0.999.

Status: empirical law, reproducible over the specified support and depth ladders.

### 15.3 Support-population stabilization

The separate support ladder held \\(\Gamma=1\\) and increased \\(P\\).

| Largest support prime | Direct residual standard deviation | Reverse residual standard deviation |
| --------------------- | ---------------------------------- | ----------------------------------- |
| 7                     | 0.0811403                          | 0.0857877                           |
| 11                    | 0.0272801                          | 0.0280664                           |
| 13                    | 0.0080702                          | 0.0083731                           |
| 17                    | 0.0019096                          | 0.0020768                           |
| 19                    | 0.0005106                          | 0.0005530                           |

The residual variation decreases sharply as the support population grows.

The fitted support-population exponents were close to \\(-1/2\\), suggesting a possible combined model governed by the effective number of admissible full slots.

### 15.4 Mixed-factor smooth depths

The project also tested many different \\(P\\)-smooth values of \\(\Gamma\\), including depths near 500 with distinct prime-power factorizations.

The composition-block experiment used five multiplier windows:

\\[ 1\\!:\\!100,\quad 101\\!:\\!200,\quad 201\\!:\\!300,\quad 301\\!:\\!400,\quad 401\\!:\\!500. \\]

The diagnostic compared between-composition variation with ordinary within-anchor block variation.

| Support | Direct ratio | Reverse ratio |
| ------- | ------------ | ------------- |
| 7       | 0.2236       | 0.3863        |
| 11      | 0.4496       | 0.4377        |
| 13      | 0.4909       | 0.1249        |

All six measured ratios were below 0.5.

This supports the empirical working model

\\[ \boxed{ \text{Flicker variation} \approx \text{support effect} + \text{resonance effect} + \text{depth-dependent residual}. } \\]

The measured leading depth behavior was associated primarily with the size of \\(\Gamma\\) under the tested \\(P\\)-smoothness condition.

## 16. Deterministic Flicker: from statistical variation to exact capacity

The next development converts Flicker from an observed occupancy phenomenon into a finite arithmetic-counting problem.

Let \\(Q\\) be a finite set of distinct external primes, and let \\(F_q\\) denote the one- or two-residue exclusion set at each prime.

Define

\\[ f_q=|F_q|. \\]

For the direct/reverse paired geometry,

\\[ \boxed{ f_q= \begin{cases} 1,&q\mid X,\\\ 2,&q\nmid X. \end{cases} } \\]

Let the finite cell interval be

\\[ I\_\Gamma=\\{0,1,\ldots,\Gamma-1\\}. \\]

The surviving set is

\\[ \boxed{ S_Q(\Gamma) = \\{k\in I\_\Gamma: k\bmod q\notin F_q\quad\forall q\in Q\\}. } \\]

### 16.1 Exact CRT complete-period theorem

Define

\\[ L=\prod\_{q\in Q}q, \\]

\\[ D=\prod\_{q\in Q}(q-f_q). \\]

CRT gives

\\[ \boxed{ |S_Q(L)|=D. } \\]

The exact complete-period density is

\\[ \boxed{ \rho_Q=\frac DL. } \\]

This is a universal arithmetic identity for every finite squarefree external-prime support.

### 16.2 Exact finite-prefix discrepancy

For an arbitrary prefix length \\(n\\), define

\\[ C_Q(n)=|S_Q(n)|. \\]

Its signed discrepancy relative to the complete-period density is

\\[ \boxed{ \varepsilon_Q(n)=C_Q(n)-n\rho_Q. } \\]

An integer-only representation is

\\[ \boxed{ \mathcal E_Q(n)=LC_Q(n)-Dn. } \\]

This is especially useful in Lean and HPC implementations because the entire comparison takes place in integer arithmetic.

### 16.3 Inclusion–exclusion bound

Expanding the allowed-set indicator and applying CRT to each intersection gives the universal finite-prefix bound

\\[ \boxed{ \left| C_Q(n)-n\rho_Q \right| < \prod\_{q\in Q}(1+f_q)-1 } \\]

for a nonempty external-prime set with the usual admissible residue classes.

Therefore the arithmetic condition

\\[ \boxed{ n\rho_Q> \prod\_{q\in Q}(1+f_q)-1 } \\]

is sufficient for

\\[ \boxed{C_Q(n)>0.} \\]

This provides an exact, phase-independent survival criterion.

### 16.4 What the Periodic Exclusion Capacity Audit found

The audit tested external-prime sets of sizes 1 through 5, direct and reverse orientations, multipliers \\(X=1,\ldots,100\\), and several support/depth configurations.

At \\(\Gamma=128\\), the generic inclusion–exclusion error allowance can exceed the available main-term population at four or five external-prime stages, while the exact measured survivor counts remain positive.

At \\(\Gamma=512\\), the generic arithmetic positivity criterion succeeds across all tested supports, orientations, multipliers, and five external-prime stages.

The result identifies two mathematical regimes:

- Large-depth regime: the universal inclusion–exclusion remainder already supplies an adequate positivity bound.
- Sharper finite-prefix regime: exact PrefixMask rank and remainder information provides the route to stronger phase-sensitive bounds.

The finite-exact audit therefore supplies concrete input for a deterministic theorem-development program.

## 17. The T5 signed Flicker recurrence

The Twin-Flicker T5 work approaches the same discrepancy by adding external-prime stages incrementally.

Its accepted integer recurrence is

\\[ \boxed{ J\_\ell=C\_{\mathrm{before}}-(\ell-1)M\_\ell } \\]

and

\\[ \boxed{ \mathcal E\_{\mathrm{new}} = (\ell-2)\mathcal E\_{\mathrm{old}} + B\_{\mathrm{old}}J\_\ell. } \\]

Here \\(M\_\ell\\) is the stage's defined occupied-residue population, and \\(B\_{\mathrm{old}}\\) is the previous arithmetic denominator in that normalization.

The significance is that a potentially complicated cumulative discrepancy is updated from a previous state and one exact local correction.

### 17.1 General integer derivation

Suppose a finite stage has:

- period \\(L\\);
- full-period admissible count \\(D\\);
- finite-prefix population \\(C\\);
- prefix length \\(n\\).

Define

\\[ E=LC-Dn. \\]

A new modulus stage has modulus \\(d\\), \\(a\\) admissible local residue classes, and removes \\(M\\) finite-prefix positions.

Then

\\[ L'=dL,\qquad D'=aD,\qquad C'=C-M. \\]

Substitution gives

\\[ E' =dL(C-M)-aDn. \\]

Rearranging,

\\[ \boxed{ E'=aE+LJ, } \\]

where

\\[ \boxed{ J=(d-a)C-dM. } \\]

This identity is valid over the integers.

The T5 specialization uses its corresponding stage denominator and admissible-class count, producing the displayed \\(J\_\ell\\) and \\(\mathcal E\\) recurrence.

### 17.2 Why the recurrence matters computationally

The stagewise formulation allows the engine to retain a compact state:

\\[ \boxed{ (\text{current population}, \text{period}, \text{density numerator}, \text{signed discrepancy}). } \\]

When the next prime is inserted, the engine calculates the local occupancy \\(M\_\ell\\) and updates the stored state.

The remaining mathematical task is to derive useful upper bounds on the positive contributions of \\(J\_\ell\\), using exact owner classification and finite-prefix arithmetic.

The natural quantity to control is

\\[ \boxed{J\_\ell^+=\max(J\_\ell,0).} \\]

Its cumulative weighted contribution can then be compared directly with the available survivor-capacity margin.

## 18. Flicker and MUR paired geometry

The same principles extend to a Goldbach midpoint.

For

\\[ E=2M, \\]

let the physical complementary endpoints be

\\[ L_R=M-R,\qquad U_R=M+R. \\]

At prime \\(q\\), raw obstruction occurs at

\\[ \boxed{R\equiv M\pmod q} \\]

or

\\[ \boxed{R\equiv-M\pmod q.} \\]

Thus the Goldbach paired Flicker field is constructed from reflected residue classes.

For a moving Wave or target family, these residue shadows change with the midpoint, the physical interval, and the selected modulus frame.

### 18.1 The paired Prefix set

Define the lower-prime-safe radius set

\\[ \boxed{ \Phi\_{M,W} = \\{R\in\Phi_M: \gcd(M-R,W)=1,\ \gcd(M+R,W)=1\\}. } \\]

Each radius in this set passes the complete selected lower-prime filter.

Higher-prime proper obstructions are assigned to first-owner classes.

Let

\\[ O_q(M)= \\{R\in\Phi\_{M,W}: q\text{ is the designated first proper obstruction owner}\\}. \\]

Then the exact owner partition gives

\\[ \boxed{ |\Phi\_{M,W}| = G_M+\sum_q|O_q(M)|, } \\]

where \\(G_M\\) is the number of fully prime complementary pairs in the filtered physical domain, once the complete relevant owner horizon is included.

### 18.2 Flicker as a capacity transfer

If the target changes from \\(M\\) to \\(M'\\), one can compare:

- the new physical candidate population;
- the lower-prime CRT-safe population;
- inherited owner mass;
- newly activated owner mass;
- returned owner phases;
- square-frontier effects;
- the resulting prime-pair survivor count.

The exact general accounting identity is

\\[ \boxed{ \Delta G = \Delta K-\Delta D, } \\]

where \\(K\\) is physical candidate capacity and \\(D\\) is unique proper obstruction mass.

For the fixed one-sided factorial-relative Prefix, \\(\Delta K=0\\), giving the simpler OMC transfer formula.

For varying Goldbach midpoints, the physical candidate change is retained explicitly.

### 18.3 Connection to the strict capacity objective

A sufficient Goldbach capacity criterion is

\\[ \boxed{ \sum_q|O_q(M)|<|\Phi\_{M,W}|. } \\]

The later Track C, Track A, and BC formulations refine this with source budgets, owner credits, cofactor bounds, square-band contributions, and residual slack.

Flicker provides the dynamic mechanism for comparing these capacities between anchors and stages.

The proof-facing objective is to turn the exact modular return and owner-transfer identities into a strict capacity bound over the complete physical domain.

## 19. Additional associated modular rules

Several other rules provide useful extensions to the Flicker engine.

| Rule                   | Exact arithmetic relationship                               | Application                            |
| ---------------------- | ----------------------------------------------------------- | -------------------------------------- |
| General modulus return | \\(T_m(A)=m/\gcd(m,A)\\)                                    | Composite and prime-power phase clocks |
| CRT joint return       | Period is the LCM of the individual phase periods           | Multi-prime synchronized comparisons   |
| 6± candidate rule      | Every prime \\(p>3\\) has \\(p\equiv\pm1\pmod6\\)           | Small-wheel phase reduction            |
| 7-cycle interference   | \\(6k+a\equiv0\pmod7\iff k\equiv a\pmod7\\)                 | Seven-cycle strike scheduling          |
| Square activation      | First uniquely LPF-owned composite for \\(q\\) is \\(q^2\\) | Owner-frontier scheduling              |
| Exponent-axis Ray      | \\(MB^e+C\\) follows an affine modular recurrence           | Multiplicative-order phase indexing    |
| Reflected MUR rule     | \\(R\equiv\pm M\pmod q\\)                                   | Paired endpoint obstruction            |
| Signed Shear transport | \\((j,t)\mapsto(j+h,t-h\Gamma)\\)                           | Equivalent coordinate representations  |
| Smooth-depth phase     | \\(k\equiv c_q\pmod q\\) for external \\(q\\)               | Sparse forbidden-cell enumeration      |
| Resonance collision    | \\(q\mid X\Rightarrow f_q=1\\) in the paired anchor model   | Direct/reverse capacity correction     |

These identities provide a broad arithmetic rule library. The existing Lean kernel formalizes important parts of the QR, owner, finite-prefix, Shear, and modular-signature layers. Additional integrated theorem families are natural for external-prime resonance and stagewise capacity.

The Fibonacci connection is another possible extension: the modular Fibonacci pair state \\((F_n,F\_{n+1})\bmod m\\) follows a periodic finite-state orbit. Its return periods can be compared with the periodic clocks already used by Flicker, providing a possible route to new structured phase families.

## 20. Coding and HPC improvements from Flicker

The most important computing improvement is the transition from repeated physical enumeration to exact arithmetic phase evaluation.

### 20.1 Compact phase reconstruction

For an external prime \\(q\\), a fixed wheel residue \\(a\\), and full factorial-copy coordinate \\(c\\), the strike set is described by

\\[ c\equiv-j\Gamma-aW^{-1}\pmod q. \\]

Therefore a compact record can retain the prime, inverse coefficient, phase, and interval bounds.

All matching cells are recovered by arithmetic progression.

The hardened \\(N=11\\) Milestone 2 benchmark recorded:

| Method                       | Wall time      |
| ---------------------------- | -------------- |
| Direct progression           | 166.40 seconds |
| Compact phase reconstruction | 47.99 seconds  |
| Transfer reconstruction      | 48.21 seconds  |

The measured single-pass speedups were approximately 3.47× and 3.45×, respectively.

The compact representation also reduced modeled work substantially and provided a smaller persistent arithmetic state than dense per-prime materialization.

### 20.2 Owner-spectrum compression

The OMC experiments showed that individual owner labels can change extensively while the owner-count spectrum changes much less.

This favors a stored representation containing

\\[ \boxed{ (D_q(j))\_q + \text{phase tables} + \text{signed transfer summaries}. } \\]

The physical owner bitmap can then be reconstructed within requested bounded windows.

### 20.3 Segmented and parallel execution

For disjoint finite segments \\(I_1,\ldots,I_s\\),

\\[ \boxed{ |S|=\sum_i|S\cap I_i|. } \\]

The same additive rule holds for every disjoint owner class and stagewise signed ledger.

This supports parallel segment workers, exact summary merges, bounded memory, and independent validation.

### 20.4 Proposed event-driven Flicker engine

A useful implementation strategy is to schedule each external-prime event by its known modular phase rather than testing it at every segment.

The logical pipeline is:

Fixed factorial / primorial Prefix

\\(A=\Gamma W\\), full-slot coordinates

External-prime phase clocks

Inverse congruences and CRT periods

Exact proper first-owner classification

Minimum-prime priority and square-frontier activation

Finite-prefix / owner-spectrum update

Exact counts, clipped windows, signed turnover

Capacity certificate

CRT main term, deterministic remainder, survivor margin

The fully integrated event-driven scheduler and universal discrepancy bound are natural next implementation targets. Their arithmetic components are already supported by the accepted QR, Shear, finite-query, and owner-mask infrastructure.

## 21. Exact mathematical status

The project now has a substantial collection of Flicker identities and measured results with clearly defined scopes.

| Result                                     | Scope                                                    | Status                                         |
| ------------------------------------------ | -------------------------------------------------------- | ---------------------------------------------- |
| Fixed lower-prime Prefix invariance        | Every factorial Wave segment                             | Universal theorem                              |
| External \\(q\\)-strike phase              | Every \\(q>N\\), every full Prefix slot                  | Universal theorem                              |
| Raw return after \\(q\\) segments          | Arbitrarily many Wave segments                           | Universal theorem                              |
| Compact cell-phase congruence              | Every coprime external modulus                           | Universal theorem                              |
| Direct/reverse collision iff \\(q\mid X\\) | Every external odd prime in smooth-support model         | Universal theorem                              |
| CRT resonance product                      | Every finite external-prime support                      | Universal theorem                              |
| OMC partition and signed transfer          | Every complete finite first-owner classification         | Exact finite-set identities                    |
| Same-owner return requires \\(q\mid h\\)   | Every pair of aligned segments                           | Universal theorem                              |
| Prime-square LPF activation                | Every prime \\(q\\)                                      | Universal theorem                              |
| Square-frontier width                      | Every positive segment index                             | Universal identity                             |
| Signed stage discrepancy recurrence        | Every valid finite-stage counting model                  | Universal identity; T5 compiled specialization |
| C3b finite owner queries                   | Accepted Lean source interface                           | Kernel-accepted                                |
| C4 SignedQR/Shear transport                | Accepted Lean source interface                           | Kernel-accepted                                |
| Milestone 2 compact phase benchmark        | Hardened \\(N=11\\) horizon                              | Finite-exact and measured performance          |
| Milestone 4 OMC spectrum/turnover          | Tested \\(N=11\\) segments through 100                   | Finite-exact                                   |
| Next-prime cycle audit                     | Tested \\(N=5,\ldots,10\\) and \\(N=10,p=11\\) controls  | Finite-exact                                   |
| Resonance occupancy fits                   | Tested factorial/primorial multipliers                   | Empirical law                                  |
| Smooth-depth \\(\Gamma^{-1/2}\\) behavior  | Tested supports and smooth-depth ladders                 | Empirical law                                  |
| Composition-block comparison               | Five multiplier blocks across tested smooth depths       | Finite-exact measurements                      |
| Periodic exclusion V1                      | Tested supports, depths, orientations, five prime stages | Finite-exact                                   |
| Global owner-aware Flicker capacity        | Arbitrary full physical targets                          | Active theorem target                          |
| Universal multi-prime residual bound       | Arbitrarily many owner stages                            | Active theorem target                          |

## 22. The strongest mathematical route forward

The results suggest a unified arithmetic and set-theoretic solution.

For each external-prime stage \\(q\\), define its exact forbidden set

\\[ B_q=\\{k\in I\_\Gamma:k\bmod q\in F_q\\}. \\]

The finite surviving set is

\\[ \boxed{ S_Q=I\_\Gamma\setminus\bigcup\_{q\in Q}B_q. } \\]

CRT, Shear coordinates, and finite-prefix queries calculate the intersections and cardinalities.

OMC converts the obstruction union into disjoint first-owner contributions.

The signed recurrence updates the cumulative discrepancy:

\\[ \boxed{ \mathcal E\_{\rm new} = a\mathcal E\_{\rm old}+LJ. } \\]

The exact owner transfer determines the corresponding change in physical survivor capacity.

This produces the proposed proof architecture:

\\[ \boxed{ \text{Exact phase return} } \\]

\\[ \Downarrow \\]

\\[ \boxed{ \text{CRT finite-prefix counting} } \\]

\\[ \Downarrow \\]

\\[ \boxed{ \text{OMC first-owner accounting} } \\]

\\[ \Downarrow \\]

\\[ \boxed{ \text{Signed stage-discrepancy bound} } \\]

\\[ \Downarrow \\]

\\[ \boxed{ \text{Strict survivor-capacity inequality} } \\]

The particularly valuable next theorem is an owner-aware deterministic finite-prefix discrepancy bound that combines three pieces:

\\[ \boxed{ \text{Periodic inherited-owner phase} + \text{new square-frontier contribution} + \text{physical boundary correction}. } \\]

The experiments show that the first term can be aligned and canceled at precise return periods, that the frontier has a shrinking geometric width, and that aggregate owner-spectrum changes can be far smaller than full physical bitmap turnover.

Those are concrete arithmetic structures to exploit in the capacity proof.

## 23. Final synthesis

The principal Flicker discoveries can be expressed in one compact picture:

\\[ \boxed{ \begin{aligned} \text{Lighthouse}&=\text{aligned modular phase},\\\ \text{Ray}&=\text{preserved phase family},\\\ \text{Shear}&=\text{coordinate transformation},\\\ \text{Flicker}&=\text{realized arithmetic-state change},\\\ \text{OMC}&=\text{unique owner classification},\\\ \text{Resonance}&=\text{collision of local forbidden classes},\\\ \text{Capacity}&=\text{remaining admissible population}. \end{aligned} } \\]

The most significant distinction revealed by the research is between state movement and population movement.

At \\(N=11\\), more than 93% of individual owner states changed between two adjacent Wave segments, while the net owner population changed by less than 1% of the structural candidates.

The resonance experiments then found an exact modular factor that explained most of the measured normalized direct/reverse prime occupancy variation at the larger tested supports.

The support/depth experiments found approximately inverse-square-root residual stabilization over several independent arithmetic ladders.

The deterministic capacity experiment subsequently showed that the universal inclusion–exclusion criterion can already force survivor positivity in the tested sufficiently deep finite-prime configurations.

Together, these results support the next major development: an exact Flicker-capacity engine that works with periodic owner phases, signed discrepancies, finite-prefix arithmetic, and physical square-frontier bounds.

That is the point where Flicker becomes especially important for the project's Goldbach and Twin Prime work: it supplies the arithmetic language for turning repeating modular structure into a controlled, stagewise survivor-capacity calculation.

The primary project references are the [Modular Wave, Shears, Rays and Flicker reference](https://drive.google.com/file/d/1bkiizM7mbGum4QKQ9L2_IhzE-OTSyg2y/view?utm_source=chatgpt.com), [Wave Segment Flicker Milestones 2–4](https://drive.google.com/file/d/1Tj8SNwS64_v61XR5TPk_bYKax9orPEGn/view?utm_source=chatgpt.com), [HPC Flicker and Paired-Owner Research Checkpoint](https://drive.google.com/file/d/1gX1JzN6KjhKRZrs9tpIbPAxLLjXqGTuL/view?utm_source=chatgpt.com), and [Flicker Capacity and C4 Accepted Checkpoint](https://drive.google.com/file/d/1xFNjPGw1ktp8Nkp5xDOe5hxtz4AlsxPI/view?utm_source=chatgpt.com).

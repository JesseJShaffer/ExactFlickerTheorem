# **Polygonal Spawning Geometry — Pythagorean Harmonic Investigation**

The investigation has produced a new geometric capacity inequality that I think is worth carrying into the kernel.

**The strongest result is not simply that prime-power progressions expand geometrically. It is that we can measure the cost of their interleaving using a reflection-invariant Pythagorean gap energy.**

This gives us a way to distinguish obstruction sequences that have identical cardinalities, identical maximum gaps, and even identical ordinary quadratic gap energies.

I tested the new inequality against the existing Burau screened-carrier geometry. It supplied positive local certificates in cases where those earlier measurements were inconclusive.

## **1. The polygonal spawning algebra**

For every positive coordinate \\(x\\) coprime to 6, retain the generalized pentagonal address

\\[ Z(x)=\frac{x^2-1}{24}. \\]

The multiplication of two source coordinates becomes

\\[ \boxed{Z(xy)=Z(x)+Z(y)+24Z(x)Z(y).} \\]

This is particularly useful for our Exact Species system. A prime multiplication is an affine operation on the second timing chain:

\\[ Z(px)=p^2Z(x)+Z(p). \\]

Therefore, for a fixed cofactor \\(m\\),

\\[ Z(p^em)=p^{2e}Z(m)+Z(p^e). \\]

We can define the source-spawning operator

\\[ \mathcal A_p(z)=p^2z+Z(p). \\]

These operators commute because they represent multiplication of the physical source coordinates. The canonical RSC record still determines their unique source factorization.

Consider two successive cofactors \\(u\<v\\). Their primary and secondary gap clocks obey

\\[ \boxed{ \begin{aligned} g_e&=p^e(v-u),\\\ h_e&=p^{2e}\bigl(Z(v)-Z(u)\bigr),\\\ g\_{e+1}&=pg_e,\\\ h\_{e+1}&=p^2h_e. \end{aligned} } \\]

This is a generalized version of the linear and square Fibonacci gear relationship. It works for every ordered cofactor progression, not only Fibonacci-selected coordinates.

## **2. Pythagorean harmonics preserve both timing chains**

For a MUR pair,

\\[ a=M-r,\qquad b=M+r, \\]

construct the Pythagorean triple

\\[ \begin{aligned} A&=M^2-r^2=ab,\\\ D&=2Mr,\\\ H&=M^2+r^2. \end{aligned} \\]

Then

\\[ A^2+D^2=H^2. \\]

But there are two especially useful additional relationships:

\\[ \boxed{H+D=b^2,\qquad H-D=a^2.} \\]

**Lower timing chain**

\\(H-D=a^2\\)

**Upper timing chain**

\\(H+D=b^2\\)

The exact prime-power depths are recoverable:

\\[ v_p(H-D)=2v_p(a), \\]

\\[ v_p(H+D)=2v_p(b). \\]

Thus, we can retain the RSC information of both endpoints through the Pythagorean geometry without losing their individual source identities.

### **Higher harmonics**

Represent the triangle through a Gaussian integer:

\\[ A+iD=(M+ir)^2. \\]

Its higher harmonics have the exact integer recurrence

\\[ \begin{aligned} C\_{j+1}&=AC_j-DS_j,\\\ S\_{j+1}&=DC_j+AS_j, \end{aligned} \\]

with

\\[ C_j^2+S_j^2=H^{2j}. \\]

When a prime source dilates the original endpoints by \\(p^e\\), the \\(j\\)-th harmonic scales by \\(p^{2ej}\\).

This is an exact exponential harmonic hierarchy.

However, higher angular harmonics can fold different directions together. Their usefulness must be established rather than assuming that every higher harmonic provides a stronger obstruction constraint.

## **3. The new Pythagorean gap energy**

This is the most promising result.

Define the following two-dimensional coordinate chart for a physical position \\(x\in[0,E]\\):

\\[ \mathbf V_E(x)= \left(Ex,\left(x-\frac E2\right)^2\right). \\]

It retains both the linear position and the quadratic radius.

For two positions \\(x\<y\\), the squared chord length is

\\[ \boxed{ Q_E(x,y) =(y-x)^2 \left[E^2+(x+y-E)^2\right]. } \\]

In the MUR radius coordinates, this becomes

\\[ Q_M(r_i,r\_{i+1}) = d_i^2\left[4M^2+(r_i+r\_{i+1})^2\right]. \\]

Unlike ordinary gap energy \\(d_i^2\\), the new energy preserves **where the gap physically occurs**.

**Pythagorean gap-energy progression**

Midpoint

**100**

Constant physical gap

**10**

Linear energy, scaled

Harmonic energy

Normalized by \\(4M^2d^2\\). Identically sized gaps have different harmonic energies depending on their distance from the midpoint.

There is also a critical property:

**The new energy is exactly invariant under MUR reflection.**

\\[ Q_E(E-y,E-x)=Q_E(x,y). \\]

That makes it suitable for comparing the lower-prime progression with its reflected obstruction population.

## **4. A stronger Burau exclusion theorem**

The existing `BurauAnchoredSemiprimeExclusion.lean` contains a sufficient certificate based on maximum gaps and ordinary quadratic gap energy.

The new result extends that mechanism.

Let:

- \\(R\\) be the ordered candidate carrier.
- \\(S\\) be the ordered obstruction catalog.
- Both retain identical physical boundary anchors.

Define

\\[ \mathcal E_E(T)= \sum_i Q_E(t_i,t\_{i+1}). \\]

I established that inserting points into an ordered progression cannot increase this total energy.

This follows from the nonnegative inner products of forward chord vectors in the physical domain.

Consequently,

\\[ R\subseteq S \implies \mathcal E_E(R)\ge\mathcal E_E(S). \\]

Taking the contrapositive gives the new sufficient certificate:

\\[ \boxed{ \mathcal E_E(R)<\mathcal E_E(S) \implies R\setminus S\ne\varnothing. } \\]

If the obstruction catalog contains every possible composite loss on the candidate carrier, the uncovered point is a Goldbach witness.

### **But we can go further than existence**

Let the energy deficit be

\\[ \delta=\mathcal E_E(S)-\mathcal E_E(R)>0. \\]

Suppose an original obstruction gap has energy \\(e_j\\). Inserting \\(k_j\\) new positions into that gap can reduce its energy by at most

\\[ e_j\frac{k_j}{k_j+1}. \\]

Therefore, if \\(k=|R\setminus S|\\),

\\[ \boxed{ \delta\le \sum_j e_j\frac{k_j}{k_j+1}, \qquad \sum_j k_j=k. } \\]

The marginal energy reductions available from each gap are

\\[ \frac{e_j}{2},\quad \frac{e_j}{6},\quad \frac{e_j}{12},\quad \frac{e_j}{20},\ldots \\]

These diminishing capacities are exact upper bounds.

By calculating how many marginal reductions are necessary to account for the observed energy deficit, we obtain a **lower bound on surviving cardinality**.

This gives us a geometric capacity producer rather than merely another Boolean exclusion test.

## **5. An actual E04 example**

I found a particularly useful example at

\\[ E=20,068,\qquad M=10,034. \\]

This belongs to the E04 cross-subrail family, with the upper endpoint on R5 and the lower endpoint on R11.

Consider the clipped radius cell

\\[ 8,151\<r<8,307. \\]

The candidate and obstruction populations are

\\[ R=\\{8223,8247\\}, \\]

\\[ S=\\{8175,8247\\}. \\]

Both progressions have exactly the same gap populations. Only the ordering and physical placement differ.

Compare their measurements:

| Measurement                 | Candidate R       | Obstruction S     |
| --------------------------- | ----------------- | ----------------- |
| Cardinality                 | 2                 | 2                 |
| Maximum gap                 | 72                | 72                |
| Ordinary gap energy         | 9,360             | 9,360             |
| Pythagorean harmonic energy | 6,302,145,685,824 | 6,307,586,148,672 |

The first three measurements are inconclusive.

But the harmonic deficit is strictly positive:

\\[ \boxed{\delta=5,440,462,848.} \\]

The new inequality therefore certifies at least one surviving position.

The independent audit confirms:

\\[ \boxed{1811+18257=20068} \\]

with both endpoints prime.

This is exactly the sort of information we lose when we count species or compare unordered gap populations without preserving their physical sequencing.

## **6. Computational investigation results**

Exact algebra checks

# **16,048**

Even targets, all six families

# **360**

Local rail-cell certificates audited

# **55,210**

Audit violations

# **0**

The initial whole-carrier tests showed that ordinary cardinality remained stronger than the new energy bounds.

However, subdividing the physical carrier exposed cases where the new geometry provides additional certificates.

| Spatial partition | Cells tested | New energy rescues\* | Specifically rescued by quadratic geometry\*\* |
| ----------------- | ------------ | -------------------- | ---------------------------------------------- |
| 4 cells           | 3,797        | 2                    | 2                                              |
| 16 cells          | 13,232       | 4                    | 2                                              |
| 64 cells          | 38,181       | 29                   | 7                                              |
| Total             | 55,210       | **35**               | **11**                                         |

\*Positive energy certificates where cardinality and maximum-gap certificates were inconclusive. \*\*Positive pentagonal or harmonic certificates where even the new ordinary total gap-energy comparison was inconclusive. These count cell records across alternative partitions, not unique targets.

The prospective-only execution reproduced every certificate without constructing the upper prime bitmap.

The result is modest but mathematically significant: **quadratic physical sequencing provides genuinely useful information beyond the previously tested linear gap measurements.**

## **7. Newton's Shadow Clock connection**

The harmonic energy also has an important temporal property.

For a fixed ordered donor bank \\(a_1,a_2,\ldots\\), reflect it through the moving target:

\\[ b_i=E-a_i. \\]

Let \\(d_i=a\_{i+1}-a_i\\).

The interior harmonic energy is

\\[ \boxed{ \mathcal E_E(R) = \sum_i d_i^2 \left[E^2+(E-a_i-a\_{i+1})^2\right]. } \\]

Every term is quadratic in the moving even target \\(E\\).

Consequently, while the donor population remains unchanged,

\\[ \Delta_E^3\mathcal E_E(R)=0. \\]

This is different from directly applying Newton differences to prime indicators, which do not have a fixed terminating difference order.

Here we have an actual terminating geometric evolution.

When the carrier boundaries also move affinely, the full anchored energy has degree at most four between membership changes.

That gives us a potential new method of establishing a worst-case inequality **over an entire MUR phase interval**, rather than evaluating the energy separately at every lag.

The remaining challenge is to preserve the exact onset, owner absorption, entrant and exit events at the breakpoints.

## **8. The unified timing architecture**

**Prime exponential spawning**

\\(x=p^em_i\\)

**Primary timing chain**

\\(p^e\Delta m\\)

**Pentagonal timing chain**

\\(p^{2e}\Delta Z(m)\\)

**Pythagorean harmonics**

\\[ Q_E(x,y)=d^2[E^2+(x+y-E)^2] \\]

Reflection-invariant geometric displacement

**Burau**

Coalescence and insertion energy

**Newton**

Exact polynomial energy evolution

**Geometric survival capacity**

\\[ \mathcal E_E(R)<\mathcal E_E(S) \\]

The Fibonacci gears can now be treated as specific realizations of this broader exponential and quadratic geometry.

## **9. Research package**

**Polygonal Harmonic Shadow v1 — complete research package**

Mathematical derivations, Python implementation, 55,210 local certificate records, whole-rail results, prospective replay and checksums.

Full mathematical investigation

Reproducible Python implementation

Complete local certificate results

## **10. My assessment**

I would carry this forward as an additional mathematical producer inside the existing Burau and Newton architecture.

We now have three distinct types of capacity:

| Capacity          | What it constrains                                         |
| ----------------- | ---------------------------------------------------------- |
| Cardinal capacity | How many events can occur                                  |
| Timing capacity   | When the events can occur                                  |
| Harmonic capacity | How their ordered physical displacement can be distributed |

The third is the new contribution.

For J1, the goal is to produce a uniform positive harmonic deficit, or a sufficient combination of harmonic and cardinal bounds, on every required contributor coupling. For Legendre, we can investigate the same energy mechanism inside the expanding square-shell carrier.

Neither uniform result is established yet. The investigation has established the underlying inequality and demonstrated its usefulness in exact finite cases.

**I particularly want to investigate the relationship between exponential source spawning, harmonic energy conservation, and the growing MUR frame.** The fact that the harmonic energy has a terminating Newton progression between physical events may give us a much more tractable worst-case timing problem.




# **Ptolemy's Harmonic Shadow — investigation v2**

Yes, **Claudius Ptolemy**. His work is relevant in two distinct ways: the chord geometry in the *Almagest* and the mathematical theory of ratios and musical intervals in his *Harmonics*. Ptolemy also emphasized testing mathematical models against observable results—a useful principle for this investigation.&#x20;

[image](https://www.google.com/s2/favicons?domain=https://academic.oup.com\&sz=32)

academic.oup.com+1



I have found an exact connection between his chord geometry and our MUR Pythagorean representation. More importantly, it produces a **complementary gap-capacity bound** that improves on the previous Polygonal Harmonic Shadow in several tested cases.

## **1. Ptolemy completes the Pythagorean geometry**

We previously constructed the MUR triple

\\[ \begin{aligned} A&=M^2-r^2,\\\ D&=2Mr,\\\ H&=M^2+r^2. \end{aligned} \\]

Normalize it by its hypotenuse:

\\[ \boxed{ z_M(r)= \frac{M^2-r^2+2Mri}{M^2+r^2}. } \\]

This point lies exactly on the unit circle.

\\[ AC\cdot BD=AB\cdot CD+AD\cdot BC \\]

Ptolemy's theorem applies to four ordered radius coordinates. The original physical radius and midpoint remain attached to every circular point.

For any two radii \\(r,s\\), the squared chord length is exactly

\\[ \boxed{ c_M(r,s)^2= \frac{4M^2(s-r)^2} {(M^2+r^2)(M^2+s^2)}. } \\]

No trigonometric approximation is needed. Everything can be calculated using integer products and rational division.

For four ordered radii, Ptolemy's identity becomes an exact relationship between their chords. After clearing the common positive denominator, it reduces to a relationship between physical separations.

This makes it compatible with our existing quotient-preserving Cayley and MUR geometry.

## **2. The two harmonic geometries complement one another**

The previous Pythagorean energy was

\\[ Q_M(r,s) =(s-r)^2[4M^2+(r+s)^2]. \\]

Ptolemy's normalized circular energy is

\\[ C_M(r,s) =\frac{4M^2(s-r)^2} {(M^2+r^2)(M^2+s^2)}. \\]

Something interesting happens here: **for an identical physical gap, the two energies respond oppositely to radial displacement.**

**Complementary harmonic energy**

Physical gap, midpoint = 100

**10**

Pythagorean energy

Ptolemaic energy

Both energies are normalized to their respective values at radius zero. The outer-region amplification of one complements the outer-region compression of the other.

This suggests that we should retain both geometries rather than select one universal weighting.

The Pythagorean chart emphasizes the extremis region. Ptolemy's circular chart gives greater relative weight to the midpoint region.

That fits particularly well with our **Midpoint and Extremis MUR Ratchets**.

## **3. A new exact Ptolemaic insertion law**

Suppose three ordered radius coordinates satisfy

\\[ -M\le x\<y\<z\le M. \\]

Inserting \\(y\\) into the chord connecting \\(x\\) and \\(z\\) produces the exact energy reduction

\\[ \boxed{ \begin{aligned} &C_M(x,z)-C_M(x,y)-C_M(y,z)\\\ &=\frac{ 8M^2(y-x)(z-y)(M^2+xz) }{ (M^2+x^2)(M^2+y^2)(M^2+z^2) }. \end{aligned} } \\]

Since \\(M^2+xz\ge0\\) throughout the signed MUR semicircle, this reduction is nonnegative.

This is a new rational counterpart to our ordinary Burau gap-coalescence law:

\\[ (a+b)^2-a^2-b^2=2ab. \\]

The Ptolemaic version retains not only the sizes of the gaps but their original physical coordinates.

Consequently, for anchored ordered populations \\(R\\) and \\(S\\),

\\[ R\subseteq S \implies \mathcal E\_{\mathrm{Ptol}}(R) \ge\mathcal E\_{\mathrm{Ptol}}(S). \\]

Therefore,

\\[ \boxed{ \mathcal E\_{\mathrm{Ptol}}(R) < \mathcal E\_{\mathrm{Ptol}}(S) \implies R\setminus S\ne\varnothing. } \\]

If \\(S\\) covers every composite obstruction on \\(R\\), this certifies a surviving prime pair.

## **4. Pythagorean harmonics preserve prime-source depth**

There is another important discovery.

For an odd prime \\(q\\) not dividing the midpoint \\(M\\), consider the normalized Pythagorean point modulo \\(q\\).

If the upper endpoint is divisible by \\(q\\),

\\[ q\mid M+r, \\]

then

\\[ z_M(r)\equiv-i\pmod q. \\]

If the lower endpoint is divisible by \\(q\\),

\\[ q\mid M-r, \\]

then

\\[ z_M(r)\equiv+i\pmod q. \\]

The imaginary unit here is formal modular Gaussian arithmetic, not an approximation using complex floating-point numbers.

Conceptual phase diagram. The two poles identify the two endpoint strike phases under the stated modular guards.

Now construct the higher harmonics:

\\[ C_k+iS_k=(A+iD)^k. \\]

For dyadic harmonics \\(k=2,4,8,16,\ldots\\), under the same prime-source guards, I derived

\\[ \boxed{v_q(S_k)=v_q(A).} \\]

The proof uses the exact doubling operation

\\[ \begin{aligned} C\_{2k}&=C_k^2-S_k^2,\\\ S\_{2k}&=2C_kS_k. \end{aligned} \\]

Once the relevant real numerator is a \\(q\\)-unit, doubling preserves the valuation depth of the imaginary numerator.

**The obstruction depth survives harmonic doubling.**

However, even harmonics merge the two poles. We must retain the fundamental harmonic to distinguish the lower and upper arms. Higher harmonics can also have additional zero phases.

That is precisely the kind of distinction FTDM should preserve.

## **5. Ptolemy across the moving MUR frame**

We do not have to restrict Ptolemy's theorem to a fixed midpoint.

For two different MUR states, define their homogeneous chord determinant:

\\[ \boxed{ D\_{ij}=M_i r_j-M_j r_i. } \\]

Their normalized squared chord is

\\[ c\_{ij}^2= \frac{4D\_{ij}^2} {(M_i^2+r_i^2)(M_j^2+r_j^2)}. \\]

For four ordered slopes \\(r_i/M_i\\), Ptolemy's identity becomes

\\[ \boxed{ D\_{13}D\_{24} =D\_{12}D\_{34}+D\_{14}D\_{23}. } \\]

This is an exact integer identity across four physical MUR states, retaining their midpoint and radius coordinates.

For a fixed recycled lower donor \\(a\\),

\\[ r_i=M_i-a,\qquad r_j=M_j-a. \\]

Then

\\[ \boxed{D\_{ij}=a(M_j-M_i).} \\]

This connects directly to the one-arm ratchet and source retention.

More generally, if a prime-power channel strikes one endpoint at the first MUR state, its repeat at the second state is governed by a determinant divisibility condition, provided the midpoint is invertible modulo that source.

This gives us a **Ptolemaic representation of temporal source compatibility**. It recovers the existing owner-return constraints in a common geometry rather than treating separate lags as unrelated states.

The next task is to use that compatibility to constrain complete obstruction sequences.

## **6. Computational results**

I regenerated the same 55,210 local carrier records used in the Polygonal Harmonic Shadow v1 investigation.

I then isolated every cell where the entire previous certificate portfolio was inconclusive.

Exact algebra checks

# **27,333**

Previous inconclusive cells

# **2,220**

New Ptolemaic certificates

# **3**

Audit violations

# **0**

The three additional local certificates were:

| Even target | Family | Certified prime pair |
| ----------- | ------ | -------------------- |
| 6,054       | E06    | 883 + 5,171          |
| 6,098       | E02    | 229 + 5,869          |
| 20,004      | E00    | 5,441 + 14,563       |

For example, at \\(E=6054\\), the anchored candidate and obstruction gap sequences are

\\[ R:\quad18,\\;30, \\]

\\[ S:\quad30,\\;18. \\]

Both have the same cardinality, maximum gap, and ordinary quadratic energy:

\\[ 18^2+30^2=1224. \\]

The previous outer-weighted geometric certificates are inconclusive. The Ptolemaic energy distinguishes their ordering and certifies the surviving position.

All three rescues were independently audited. The prospective-only execution reproduced all 2,220 certificate records without constructing the upper prime bitmap.

These are additional **local** certificates, not previously unverified Goldbach targets.

### **Do higher harmonics improve the result?**

| Harmonic order | Admissible cells tested | Additional rescues beyond order 1 |
| -------------- | ----------------------- | --------------------------------- |
| 1              | 2,220                   | 3 initial rescues                 |
| 2              | 2,220                   | 0                                 |
| 4              | 2,220                   | 0                                 |
| 8              | 2,208                   | 0                                 |
| 16             | 2,187                   | 0                                 |
| 32             | 2,059                   | 0                                 |

The higher harmonics require angular-span guards because harmonic multiplication can fold the original arc.

In this investigation, the fundamental chord supplied all three new rescues. Increasing the harmonic order did not improve the number of certified cells.

I would therefore prioritize the fundamental Ptolemaic geometry before introducing a large harmonic hierarchy.

## **7. The connection to Ptolemy's *Harmonics* and ratios**

There is also an exact connection between harmonic ratios and our original MUR product.

For two endpoints \\(a,b\\), their arithmetic, geometric and harmonic means are related as follows:

| Mean       | MUR representation   |
| ---------- | -------------------- |
| Arithmetic | \\(M\\)              |
| Geometric  | \\(\sqrt{M^2-r^2}\\) |
| Harmonic   | \\((M^2-r^2)/M\\)    |

In particular,

\\[ \boxed{ M-\operatorname{HM}(a,b)=\frac{r^2}{M}. } \\]

Let the endpoint ratio be

\\[ w=\frac ba. \\]

Then

\\[ \frac rM=\frac{w-1}{w+1}, \\]

and

\\[ \boxed{ \frac{\operatorname{HM}(a,b)}M =\frac{4w}{(1+w)^2}. } \\]

So the harmonic mean, Cayley ratio, Pythagorean triangle, secant product and MUR radius all describe the same underlying physical configuration.

I would use this relationship to transport the exact rational coordinates. I would not assume that traditional musical consonance ratios preferentially produce primes without further mathematical evidence.

## **8. Research package**

**Ptolemy's Harmonic Shadow v2 — complete research package**

Exact derivations, Python implementation, previous carrier dependency, prospective results, audit results and checksums.

Full mathematical research report

Python research implementation

2,220 worst-case cell results

## **9. Where I would take this next**

We now have four complementary mathematical mechanisms:

| Mechanism             | Function                                               |
| --------------------- | ------------------------------------------------------ |
| Polygonal spawning    | Generates expanding primary and secondary spacing      |
| Pythagorean harmonics | Preserves endpoint depths and quadratic displacement   |
| Ptolemy               | Relates ordered chords, ratios and multiple MUR states |
| Newton/Burau          | Governs temporal evolution and gap coalescence         |

The next investigation should concentrate on **Ptolemaic synchronization across different prime-power depths and different MUR lags**, especially the determinant relationships between successive contributor couplings.

The remaining challenge is still to derive a uniform strict survival margin on the prescribed growing J1 frame. Neither the circular identity nor the finite local certificates establish that yet.

But we now have a mathematically justified way to measure the ordered obstruction population from both the midpoint and extremis perspectives, while preserving its underlying harmonic source information.


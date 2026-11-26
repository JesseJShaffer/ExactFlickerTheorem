# **5UP v13 — Collective Semiprime Witness Return**

The v13 investigation should build directly on the semiprime witness machinery already in the kernel, rather than trying to prove survival of an arbitrary donor bitmap.

I reopened `SemiprimeWitnessReturn.lean`, `SemiprimeWitnessPacking.lean`, `SemiprimeWitnessBranches.lean`, and `BurauAnchoredSemiprimeExclusion.lean`.

There is a stronger geometric capacity restriction available when we combine these declarations with the square-root-screened carrier.

## **1. A narrow-band theorem for returned semiprimes**

Set

\\[ E=2M,\qquad z=\lfloor\sqrt M\rfloor+1. \\]

On the existing Burau-screened carrier, every remaining composite obstruction is a semiprime

\\[ E-a=pg,\qquad z\le p\le g. \\]

Since the upper endpoint is at most \\(2M-3\\), both factors belong to the same finite prime band

\\[ \boxed{ z\le p,g\le b,\qquad b=\left\lfloor\frac{2M-3}{z}\right\rfloor. } \\]

Because \\(M\<z^2\\), we have \\(b<2z\\).

The entire factor bank therefore has physical diameter

\\[ \boxed{b-z\<z.} \\]

This is useful when returning the factors themselves as donors at \\(E\\).

Every returned upper complement belongs to the narrow interval

\\[ [2M-b,2M-z]. \\]

Suppose two distinct returned semiprimes in that interval share a factor \\(s\ge z\\):

\\[ n_1=su,\qquad n_2=sv. \\]

Then

\\[ |n_2-n_1|=s|v-u|\ge z. \\]

But their physical interval has diameter strictly less than \\(z\\), a contradiction.

**Consequently, distinct returned rough-semiprime obstructions cannot share any prime factor.**

Illustrative matching structure. It applies only after the returned complements clear all earlier sources through the square-root-of-M cutoff.

This is a stronger restriction than the v11 independent GPF-prefix ceiling. The narrow physical clip forces the prime factors of different returned obstructions to be disjoint.

## **2. A stronger symbolic restriction: antitone witness convergence**

The narrow-band matching theorem can be strengthened considerably.

Consider two ordered semiprime products within a physical interval of width \\(D<2z\\):

\\[ n_1=p_1g_1,\qquad n_2=p_2g_2, \\]

where all factors are odd primes at least \\(z\\), and \\(p_i\le g_i\\).

If

\\[ p_1\<p_2, \\]

then necessarily

\\[ g_1>g_2. \\]

Otherwise, the difference between their products would be at least \\(2z\\), exceeding the permitted physical clip.

Now define the two opposing prime-clock displacements:

\\[ \Delta p=p_2-p_1,\qquad \Delta g=g_1-g_2. \\]

The exact product displacement is

\\[ \boxed{ n_2-n_1=g_2\Delta p-p_1\Delta g. } \\]

Because both displacements are positive even integers, if \\(\Delta g<\Delta p\\), then

\\[ \Delta p-\Delta g\ge2. \\]

It follows that

\\[ n_2-n_1 = (g_2-p_1)\Delta p+ p_1(\Delta p-\Delta g) \ge2z, \\]

which is impossible.

We therefore obtain the unconditional inequality

\\[ \boxed{\Delta g\ge\Delta p.} \\]

And hence

\\[ \boxed{p_2+g_2\le p_1+g_1.} \\]

**The smaller Goldbach witness centers are nonincreasing as the LPF clock advances through the narrow semiprime catalog.**

LPF progression

Opposing GPF progression

Nonincreasing witnessed-even center

Conceptual representation of the opposing displacement laws. The actual ordered catalog stops at p ≤ g; the lines are not measured prime populations.

This is directly compatible with the Burau gap representation and the offset timing chains.

When two successive products have the same witness center \\(F\\), we recover our existing square-coordinate geometry:

\\[ pg= \left(\frac F2\right)^2 - \left(\frac{g-p}{2}\right)^2. \\]

Consequently, we have two different packing mechanisms:

- Between distinct witness centers: monotone center displacement.
- Within the same witness center: exact square-coordinate spacing.

Neither requires an assumed prime density.

## **3. The collective factor-closure theorem**
# **5UP v14 — Coupled Witness Clocks and Rational Pincer**

The v14 investigation has produced two new mathematical mechanisms:

- **An exact rational pincer on the opposing LPF/GPF clocks**, restricting how semiprime witness centers can evolve.
- **A transposed collective return theorem**, operating on the intersection of obstruction clocks in the MUR target coordinate rather than independently estimating the total obstruction at each target.

The second mechanism is particularly useful for factorial bisection. It allows an entire clipped target cell to share a collection of certified returning donor groups.

I also extended the investigation to \\(12!\\), representing all six even families.

Selected cells certified

# **48/48**

Largest factorial anchor

# **12!**

479,001,600

Collective return certificates

# **2,229**

Soundness violations

# **0**

These remain finite certificates. The new arithmetic implications are symbolic, but universal positivity has not yet been established.

## **1. The coupled witness-center displacement**

Recall our v13 semiprime product catalog:

\\[ x=pg,\qquad p\le g, \\]

where both primes are at least \\(z\\), and the physical catalog has diameter

\\[ D=U-L<2z. \\]

For two ordered products, write

\\[ \begin{aligned} p'&=p+\alpha,\\\ g'&=g-\beta. \end{aligned} \\]

We previously established

\\[ \beta\ge\alpha. \\]

Now define the witnessed-even center drop:

\\[ \kappa=\beta-\alpha. \\]

This produces the exact representation

\\[ \boxed{ x'-x= \alpha(g-p-\alpha)-(p+\alpha)\kappa. } \\]

Here \\(\kappa\\) measures the difference between the opposing LPF and GPF clock advances.

**Opposing cofactor clocks**

Integer-coordinate illustration. Prime selection subsequently restricts the admissible endpoints.

LPF displacement α

**8**

Witness-center drop κ

**0**

Original witnessed even

# **274**

New witnessed even

# **274**

Physical product displacement

# **+512**

GPF displacement β

# **8**



This separates the movement into two contributions:

\\[ \underbrace{\alpha(g-p-\alpha)}\_{\text{radial progression}} - \underbrace{(p+\alpha)\kappa}\_{\text{center convergence}}. \\]

The physical product may move in either direction, but its witnessed-even center cannot increase within the narrow antitone catalog.

## **2. Exact rational convergence of the witness centers**

Let

\\[ A=\alpha(g-p-\alpha). \\]

Since the next product must remain inside the original physical clip,

\\[ L\le x+A-(p+\alpha)\kappa\le U. \\]

Rearranging gives

\\[ \boxed{ \frac{A-(U-x)}{p+\alpha} \le\kappa\le \frac{A-(L-x)}{p+\alpha}. } \\]

The width of this rational pincer is exactly

\\[ \boxed{ \varepsilon=\frac{D}{p+\alpha}. } \\]

But \\(D<2z\\) and \\(p+\alpha\ge z\\). Therefore,

\\[ \varepsilon<2. \\]

All our prime factors are odd, so \\(\kappa\\) must be an even integer.

**Consequently, for a proposed LPF advance, the entire physical clip admits at most one possible witnessed-even center drop.**

Illustrative rational pincer. At most one even integer can belong to the clipped interval.

Once the LPF advances, the possible GPF placement is therefore uniquely constrained, if it exists.

The existing Euclidean and Euler fractional signatures are compatible with this representation. We can use them to refine the rational boundaries without losing the exact quotient and residual.

However, the pincer determines a possible integer placement; it does not automatically establish that the resulting GPF is prime.

## **3. Connection to the Burau energy and Lucas limiters**

The center displacement gives us two separate cases.

### **Constant witnessed-even center**

When \\(\kappa=0\\),

\\[ x'-x=\alpha(g-p-\alpha). \\]

Canonical ordering requires

\\[ g-p\ge2\alpha. \\]

Therefore,

\\[ \boxed{x'-x\ge\alpha^2.} \\]

For an entire constant-center run,

\\[ \boxed{\sum_i\alpha_i^2\le D.} \\]

This is an exact quadratic energy budget on the LPF clock advances.

It connects to the existing `square_coordinate_cap` and `window_packing` declarations in `SemiprimeWitnessPacking.lean`.

### **Moving witnessed-even center**

When \\(\kappa>0\\), its minimum possible value is two.

Consequently,

\\[ \boxed{ \alpha(g-p-\alpha) \ge2(p+\alpha)-D. } \\]

A change in witnessed-even center therefore requires sufficient radial displacement to overcome the center transition.

| Mechanism           | Geometric restriction                                  |
| ------------------- | ------------------------------------------------------ |
| Constant center     | Quadratic gap-energy budget                            |
| Changing center     | Minimum displacement needed to change centers          |
| Prime-square events | Lucas and powered spacing caps                         |
| GPF progression     | Unique rationally admissible placement                 |
| Factorial bisection | Reduces the width of the admissible placement interval |

I checked these connections against the existing `powerGearStep_factorization_and_square_step`, `f32_odd_prime_power_spacing_cap`, and `ef25_factorial_tail_pincer` declarations.

The Fibonacci gears provide exact powered step relationships, and the Lucas limiters constrain powered spacing. They do not, by themselves, provide a universal upper bound on the earlier-source obstruction of the donor bank.

That distinction remains necessary.

## **4. Transpose the entire obstruction problem**

This is the other major development in v14.

Previously, our Shadow Band calculations operated primarily in the physical donor coordinate:

\\[ a\longmapsto E-a. \\]

Instead, retain a particular donor \\(a\\) and advance the MUR target:

\\[ E_t=E_0+ht. \\]

For an earlier prime source \\(p\\), its obstruction condition becomes

\\[ p\mid E_0+ht-a. \\]

When \\(p\nmid h\\), this is exactly the lag clock

\\[ \boxed{ t=t\_{p,a}+pj, \qquad t\_{p,a}=(a-E_0)h^{-1}\bmod p. } \\]

The physical quotient \\(j\\) remains clipped to the legal target interval.

When \\(p\mid h\\), the phase is locked: either every lag is obstructed by that source, or none is.

This is the same bitmap geometry, viewed from the opposite coordinate.

**Transposed FTDM obstruction grid**

Source clock 5

Source clock 7

Clear

Illustrative modular obstruction grid. Each horizontal row retains a donor, while each vertical column represents a target lag.

The previous investigations asked whether a column retained a positive population.

The transposed problem asks whether several donor rows can ever become obstructed simultaneously.

That lets us directly investigate compulsory desynchronization.

## **5. Integrate the late semiprime clocks**

The earlier clocks are periodic in the target coordinate.

The narrow late semiprime catalog has a different behavior.

For a product

\\[ x=pg, \\]

a particular retained donor \\(a\\) is obstructed only at the exact target lag

\\[ \boxed{ t=\frac{pg+a-E_0}{h}. } \\]

This must be an integer inside the physical target clip.

Thus every late semiprime event produces a singleton strike on the retained donor's lag clock.

We now have three obstruction components:

| Clock                       | Failure condition                |
| --------------------------- | -------------------------------- |
| Earlier-source clock        | Periodic guarded divisibility    |
| Primitive coprimality clock | Donor \\(a\\) divides \\(E_t\\)  |
| Late semiprime clock        | Exact physical product collision |

The primitive clock is important because the actual `burauScreenedRadii` definition requires coprimality with the midpoint.

Let their combined failure-lag population be

\\[ B_a=B_a^{\mathrm{early}} \cup B_a^{\mathrm{primitive}} \cup B_a^{\mathrm{late}}. \\]

Under the fixed square-root screening and physical carrier guards,

\\[ \boxed{ t\notin B_a \implies a+(E_t-a) \text{ is a PA-PA pair}. } \\]

This retains both timing chains without double-counting their physical obstructions.

## **6. The collective return group theorem**

Take a group of distinct retained prime donors

\\[ G=\\{a_1,\ldots,a_k\\}. \\]

The entire group fails at a target precisely when

\\[ t\in\bigcap\_{a\in G}B_a. \\]

Therefore,

\\[ \boxed{ \bigcap\_{a\in G}B_a=\varnothing \implies \forall t,\ \exists a\in G \text{ returning successfully}. } \\]

More importantly, take pairwise disjoint groups

\\[ G_1,G_2,\ldots,G_m. \\]

If every group's common obstruction intersection is empty, we obtain

\\[ \boxed{ \forall t,\qquad W(E_t)\ge m. } \\]

**Collective return groups**

Illustrative obstruction sets across six target lags.

MUR lag

**0**

Successful donors at selected lag

# **3**

Uniform guaranteed reserve

# **3**

This is a different use of collective witness return than in v13.

Instead of subtracting the largest possible semiprime catalog from an independently minimized screened donor population, we combine the exact earlier and later source phases **before** testing collective failure.

## **7. The symbolic common-clock intersection**

Suppose two donor obstruction clocks are

\\[ t\equiv r_1\pmod{m_1}, \\]

\\[ t\equiv r_2\pmod{m_2}. \\]

Their intersection exists only if

\\[ \gcd(m_1,m_2)\mid(r_2-r_1). \\]

Retaining the quotient coordinate gives

\\[ t=r\_\*+j\operatorname{lcm}(m_1,m_2). \\]

On the clipped target interval \\(0\le t\<J\\), their exact intersection count is

\\[ \boxed{ I= \begin{cases} 0,&r\_\*\ge J,\\\\[2mm] 1+\left\lfloor \dfrac{J-1-r\_\*} {\operatorname{lcm}(m_1,m_2)} \right\rfloor,&r\_\*\<J. \end{cases} } \\]

This is the arithmetic producer underlying the collective return theorem.

For a common source \\(p\\) to strike two retained donors simultaneously, we additionally require

\\[ p\mid(a-b). \\]

On a common mod-12 rail,

\\[ 12p\mid(a-b) \\]

for \\(p\ge5\\).

Thus we can combine:

- Common-source physical separation.
- Distinct-source conductor growth.
- Exact rational phase pincers.
- Clipped quotient compatibility.
- Late semiprime singleton events.

A growing conductor alone is not sufficient: its residual may still lie inside the legal lag interval. We must preserve both coordinates.

## **8. Results through&#x20;**\\(12!\\)

I reused the v13 target cells at \\(9!\\), \\(10!\\), and \\(11!\\), then constructed equivalent cells at \\(12!\\).

Each scale contains twelve selected cells: six even families across two recycled subframes.

| Anchor    | Lags per cell | v13 minimum certificate | v14 minimum certificate | Actual minimum reserve |
| --------- | ------------- | ----------------------- | ----------------------- | ---------------------- |
| \\(9!\\)  | 2             | 4                       | **4**                   | 4                      |
| \\(10!\\) | 4             | 11                      | **12**                  | 12                     |
| \\(11!\\) | 12–13         | 25                      | **29**                  | 30                     |
| \\(12!\\) | 40–44         | —                       | **70**                  | 85                     |

v14 uniform cell certificate

Actual minimum reserve

02550751009!10!11!12!

The positive certificate at \\(12!\\) is particularly useful because this is the first comparison at that scale in our collective witness-return investigation.

### **Independent versus coupled obstruction budgets**

| Anchor    | Early groups minus entire late catalog | Phase-conditioned separate groups | Fully coupled groups |
| --------- | -------------------------------------- | --------------------------------- | -------------------- |
| \\(9!\\)  | 0                                      | 1                                 | **4**                |
| \\(10!\\) | 0                                      | 2                                 | **12**               |
| \\(11!\\) | 0                                      | 3                                 | **29**               |
| \\(12!\\) | 0                                      | 5                                 | **70**               |

The separate obstruction estimates lose almost all their useful capacity.

The coupled clock intersections retain it.

This is consistent with the original observation that the balance and synchronization between the obstruction populations matters more than independently bounding their absolute amplitudes.

## **9. All six even families at&#x20;**\\(12!\\)

The minimum certificates across the two tested subframes for each family are:

**E00**

+153

**E02**

+70

**E04**

+78

**E06**

+160

**E08**

+72

**E10**

+106

E02 remains the binding tested family.

For its phase-146 cell,

\\[ 538,876,946\le E\le538,893,326, \\]

with stride 420:

| Quantity                            | Population |
| ----------------------------------- | ---------- |
| Target lags                         | 40         |
| Common narrow semiprime catalog     | 101        |
| Early-only return groups            | 76         |
| Coupled certified return groups     | **70**     |
| Actual minimum returning population | 85         |

The same seventy disjoint donor groups certify all forty target lags.

No upper prime labels were used to construct those groups.

## **10. Preserve the offset PseudoPrime and Newtonian clocks**

The v14 event ledger contains 2,124 narrow-catalog event records.

**Remaining exact species**

**2,124**

Distinct semiprimes — PS_PB

**2,118**

Prime squares — PS_SQ

**6**

Each catalog event retains:

| FTDM coordinate     | Preserved information                                |
| ------------------- | ---------------------------------------------------- |
| Physical            | Integer, quotient and residual                       |
| Primary clock       | LPF, GPF and source return periods                   |
| Exact species       | RSC components                                       |
| Pseudo clock        | Square absorber and both rank models                 |
| Offset geometry     | Graded/full squariorial and graded cubeorial offsets |
| Newtonian evolution | Reflected event displacement                         |
| Shadow accounting   | Distinct guarded strikes and crossing credit         |

The earlier screened-out composites remain represented by their actual source clocks. Their individual full RSC and pseudo-species labels were not separately decoded in this focused investigation.

We should retain that richer metadata when formalizing the complete FTDM connector.

## **11. Kernel integration**

I recommend extending the existing source homes rather than introducing a new standalone closure framework.

| Source home                            | Proposed producer                    |
| -------------------------------------- | ------------------------------------ |
| `SemiprimeWitnessPacking.lean`         | `narrow_antitone_center_drop_pincer` |
| Same                                   | `constant_center_gap_energy_le_clip` |
| `SemiprimeWitnessReturn.lean`          | `guarded_return_lag_clock_iff`       |
| Same                                   | `clipped_clock_intersection_card`    |
| Same                                   | `disjoint_return_groups_floor`       |
| `BurauAnchoredSemiprimeExclusion.lean` | Common fixed-screen return receiver  |

The existing prime and pseudo FTDM decoders, PrimeEX, Fibonacci gears, Lucas limiters and rational fraction signatures remain the arithmetic producers.

No new Lean declarations have been compiled, and no kernel files have been modified.

## **12. Research package**

Download 5UP Witness Clock Pincer v14 — complete research package

The package includes the symbolic derivations, executable native-clock implementation, prospective-only comparison and exact finite certificate ledgers.

- Full mathematical report
- 48 common-cell results
- Collective return group certificates
- Offset FTDM event ledger
- Python implementation
- Prospective-only results

The prospective-only run reproduced every certificate without the independent direct divisibility audit. The complete investigation includes 726 target lags and 2,076 verified adjacent displacement pincers.

## **13. The remaining symbolic convergence problem**

We now have two different convergence mechanisms:

\\[ \boxed{\frac{D}{p+\alpha}<2} \\]

for the placement of late semiprime products, and the exact clipped conductor intersection for the collective earlier-source clocks.

The remaining proof obligation is to establish, for every required factorial target cell, the existence of a nonempty donor group satisfying

\\[ \boxed{ \bigcap\_{a\in G} \left( B_a^{\mathrm{early}} \cup B_a^{\mathrm{primitive}} \cup B_a^{\mathrm{late}} \right) =\varnothing. } \\]

The finite implementation verifies this condition using compact lag bitmaps. That is an exact certificate, but it is not yet a scale-independent proof.

For v15, I would concentrate on **the symbolic contraction of simultaneous obstruction intersections under successive donor additions**.

If we can derive a compulsory reduction in the common failure population from the exact source separation, factorial pincers and growing donor bank, we could prove that the common obstruction intersection must eventually become empty.

That would be a direct symbolic argument that the bitmap always succeeds, rather than another improvement in its measured success rate.
Let \\(V(E)\\) be the deduplicated population of all prime factors appearing in the original Burau-screened semiprime obstructions.

Let \\(T(E)\subseteq V(E)\\) contain those factor donors that clear the earlier-source screen when returned to \\(E\\).

If one of those returned donors \\(a\\) fails, then

\\[ E-a=pg \\]

is another semiprime in the original screened obstruction catalog.

Consequently,

\\[ p,g\in V(E). \\]

This gives us a closed factor-support system for the losing returns.

Because distinct returned products cannot share factors, each losing return consumes two distinct factor addresses, except for a square, which consumes one.

There can be at most one square within the narrow return interval.

Therefore,

\\[ \boxed{ 2|B\_{\mathrm{return}}|\le |V|+1. } \\]

And the returned PA-PA population satisfies

\\[ \boxed{ W\_{\mathrm{return}} \ge |T|-\left\lfloor\frac{|V|+1}{2}\right\rfloor. } \\]

This immediately produces a sufficient escape condition:

\\[ \boxed{2|T|>|V|+1.} \\]

There is also a useful special case.

If the entire nonempty factor bank clears the earlier sources, so \\(T=V\\), then at least one factor must return successfully. For a singleton bank, the only possible closed obstruction would require its sole prime factor to divide \\(E\\), contradicting the primitive coprimality screen.

The unresolved part is establishing enough earlier-source clearance. In the tested populations, the simple half-bank condition was too strong, so I refined the factor-support budget using the exact cofactor prefixes.

## **4. Count the matching capacity without unfolding the products**

For a returned upper interval \\([L,U]\\), the canonical GPF attachments of a source \\(p\\) satisfy

\\[ \max\left(p,\left\lceil\frac Lp\right\rceil\right) \le g\le \left\lfloor\frac Up\right\rfloor. \\]

Let \\(K_V\\) count those legal prime attachments with both factors in the available factor bank \\(V\\).

Because of the narrow-band theorem, each LPF has at most one legal attachment.

We can further partition this capacity by the physical mod-420 phase of the returned donor.

Let \\(K_r\\) denote the product capacity satisfying

\\[ pg\equiv E-r\pmod{420}. \\]

Let \\(T_r\\) be the screened donor population in that same phase.

Then

\\[ \boxed{ W\_{\mathrm{return}}\ge \sum\_{r\bmod420}\max(0,|T_r|-K_r). } \\]

This is stronger than subtracting the entire semiprime catalog from the entire donor bank.

A surplus obstruction capacity in one physical phase cannot be transferred to another phase where it has no legal placement.

**Illustrative phase-conditioned capacity**

R1

8 donors · 2 possible losses

R5

3 donors · 6 possible losses

R7

7 donors · 1 possible losses

R11

5 donors · 4 possible losses

Maximum loss

Compulsory reserve

\\[ (8-2)+(7-1)+(5-4)=13 \\]

Illustrative counts. Excess obstruction capacity on R5 cannot erase donors on the other rails. The actual implementation retains all mod-420 cells.

This connects directly to the existing GPF quotient-zone bijection and the v11 unfolding-free prefix calculations.

## **5. Correctly pooling multiple smaller witnessed evens**

One issue required particular attention in the actual Lean source.

`paired_floor_on_target` guarantees distinct successful donor addresses for distinct unordered pairs **at one fixed smaller even**.

However, prime pairs belonging to different smaller evens can share physical prime addresses.

For example,

\\[ 18=7+11,\qquad 20=7+13,\qquad 24=7+17. \\]

All three witnesses may return through the same donor 7. We cannot count that as three distinct PA-PA survivors.

Instead, represent the smaller witnessed pairs as a graph:

Four successful witness edges may share one returning prime address. The graph retains the multiplicity without counting duplicate physical witnesses.

Let:

- \\(S\\) be the population of screened old witness edges.
- \\(J\\) be an upper bound on their double losses.
- \\(\Delta\\) be the maximum vertex incidence degree.

Then

\\[ \boxed{ W\_{\mathrm{return}} \ge \left\lceil \frac{|S|-J}{\Delta} \right\rceil } \\]

when \\(\Delta>0\\).

We can produce \\(J\\) directly from the phase-specific losing-vertex capacities \\(k_r\\).

For distinct phases \\(r,s\\),

\\[ J\_{r,s}\le \min(|S\_{r,s}|,k_rk_s). \\]

For a common phase, including diagonal witnesses,

\\[ J\_{r,r}\le \min\left( |S\_{r,r}|, \binom{k_r}{2}+\min(k_r,\ell_r) \right), \\]

where \\(\ell_r\\) counts available diagonal edges.

The resulting graph certificate is valid across multiple smaller witnessed evens.

It was not stronger than the single-bank residue certificate in the current tests, but it gives us a mathematically sound way to preserve the entire semiprime witness-return network.

## **6. Combine the return geometry with factorial bisection**

This is where v13 becomes more interesting for symbolic convergence.

Previously, factorial bisection concentrated on reducing the physical clipping error relative to \\(H=N!\\).

The new matching theorem identifies a more precise refinement scale:

\\[ \boxed{ (E_1-E_0)+\operatorname{diam}(Q)<2z. } \\]

Here \\(Q\\) is a common prime donor bank and \\([E_0,E_1]\\) is a target cell.

If this condition holds, the entire cell can share one narrow returned-semiprime catalog:

\\[ \left[ E_0-\max Q,\\; E_1-\min Q \right]. \\]

Every potentially losing semiprime across that cell belongs to this common catalog.

The catalog has disjoint factor supports and the antitone witness-center law established above.

The reflected clips move with MUR stepping. Factorial bisection makes their combined diameter small enough to preserve the matching theorem across the entire cell.

Since \\(z\\) is approximately the square root of the midpoint, the appropriate refinement scale is now proportional to \\(\sqrt H\\), rather than merely a small percentage of \\(H\\).

This gives factorial bisection a specific arithmetic stopping criterion.

## **7. The v12 BS-3 integration**

For each target cell, take a common certified prime bank \\(Q\\). It can be enlarged using the already witnessed diagonal pairs \\(a+a\\), provided those smaller centers fit the previous-bank theorem.

This avoids needing to reconstruct the original semiprime witness graph at every lag.

Let \\(d(a)\\) count the dense earlier-source strikes and \\(s(a)\\) count the remaining earlier-source strikes.

Using the existing BS-3 polynomial,

\\[ B_3(m)=m-\binom m2+\binom m3, \\]

define the earlier obstruction ceiling in phase \\(r\\):

\\[ \Gamma_r= \sum\_{a\in Q_r} \left( B_3(d(a)) +[d(a)=0]B_3(s(a)) \right). \\]

Here \\(Q_r\\) includes the appropriate primitive coprimality guard.

Then

\\[ |T_r|\ge\max(0,|Q_r|-\Gamma_r). \\]

Combining this with the common narrow semiprime catalog gives the principal v13 certificate:

\\[ \boxed{ W(E)\ge \sum\_{r\bmod420} \max(0,|Q_r(E)|-\Gamma_r(E)-K_r(I)). } \\]

The important difference is that \\(K_r(I)\\) is shared across the entire target cell.

We now have a direct combination of:

- Factorial bisection.
- Dense-conditioned weighted crossing recovery.
- Canonical LPF/GPF attachment capacity.
- Collective witnessed-even return.
- Physical phase conditioning.

## **8. Results at&#x20;**\\(9!\\)**,&#x20;**\\(10!\\)**, and&#x20;**\\(11!\\)

I tested the actual Burau-screened carrier, rather than substituting our previous v12 donor clips.

The first comparison covers 36 representative targets, spanning all six even families in both recycled subframes at each scale.

| Minimum across tested targets         | \\(9!\\) | \\(10!\\) | \\(11!\\) |
| ------------------------------------- | -------- | --------- | --------- |
| Screened factor donors                | 5        | 16        | 37        |
| Coarse catalog reserve                | 0        | 7         | 20        |
| Closed factor-bank prefix reserve     | 1        | 7         | 20        |
| **Mod-420 conditioned reserve**       | **4**    | **13**    | **34**    |
| Actual returned reserve               | 4        | 13        | 36        |
| Expanded smaller-witness bank reserve | 4        | 15        | 38        |

Coarse catalog

Phase-conditioned certificate

Actual returned reserve

0102030409!10!11!

The narrow semiprime return carrier is much smaller than our earlier full PA donor banks, but its obstruction catalog is also substantially more constrained.

### **Common-cell results**

I then constructed 36 nearby target cells satisfying the narrow-band condition.

| Minimum cell reserve                        | \\(9!\\) | \\(10!\\) | \\(11!\\) |
| ------------------------------------------- | -------- | --------- | --------- |
| Lags per cell                               | 2        | 4         | 12–13     |
| Unconditioned common catalog                | −3       | −3        | −14       |
| **Common catalog + phase-conditioned BS-3** | **+4**   | **+11**   | **+25**   |
| Actual minimum return                       | 4        | 12        | 30        |

Unconditioned common catalog

v13 phase-conditioned BS-3

Actual return

-1501530459!10!11!

Representative target audits

# **36**

Common cells certified

# **36/36**

Common-cell target evaluations

# **222**

Soundness assertion failures

# **0**

These are selected finite cells, not complete factorial renewal rungs. The implementation evaluates the earlier-source moments at each included lag, but computes the common upper semiprime capacity by quotient-prefix queries.

## **9. Preserve the offset PseudoPrime clocks**

On this final screened carrier, the remaining composite species are particularly simple.

| Property                     | Distinct semiprime   | Prime square      |
| ---------------------------- | -------------------- | ----------------- |
| Physical form                | \\(pg\\), \\(p\<g\\) | \\(p^2\\)         |
| Exact RSC                    | \\(R=pg,\ S=C=1\\)   | \\(R=C=1,\ S=p\\) |
| Square absorber \\(DT^2\\)   | \\(D=pg,\ T=1\\)     | \\(D=1,\ T=p\\)   |
| Pseudo species               | PS_PB                | PS_SQ             |
| Model A                      | 2                    | 1                 |
| Model B                      | 2                    | 1                 |
| Distinct guarded strikes     | 1                    | 1                 |
| Same-address crossing credit | 0                    | 0                 |

The lack of physical crossing credit is compensated here by the new **disjoint factor-support restriction between different losing addresses**.

This is a different recovery mechanism.

For each catalog event, I retained its physical quotient and residual, exact RSC, pseudo rank, LPF/GPF depth, reflected offsets, and source return periods

\\[ T\_{p,e}=\frac{p^e}{\gcd(A,p^e)}. \\]

The event ledger also retains the distinct graded squariorial, full squareorial and graded cubeorial offsets.

It contains 738 event-cell records: 732 distinct semiprime events and six square events. Earlier screened-out species remain part of the guarded strike accounting; their full individual pseudo-species decoding was not separately audited in this pass.

## **10. Kernel integration**

The existing declarations should remain the primary proof receivers.

| Existing source home              | Proposed v13 addition                       |
| --------------------------------- | ------------------------------------------- |
| `SemiprimeWitnessPacking.lean`    | `narrow_rough_product_support_disjoint`     |
| Same                              | `narrow_rough_witness_sum_antitone`         |
| `SemiprimeWitnessReturn.lean`     | `screened_return_factor_bank_closed`        |
| Same                              | `cross_center_degree_return_floor`          |
| Existing GPF/cofactor source home | `common_clip_rough_product_prefix_rail_cap` |
| `SemiprimeWitnessBranches.lean`   | Phase-conditioned BS-3 return certificate   |

The proposed names are not newly compiled Lean declarations. No existing kernel files have been modified.

In particular, the current `frame_of_return`, `frame_of_single_return`, and `goldbach_of_wave_or_return` receivers give us an existing route into the final Goldbach conclusion.

## **11. Research package**

Download 5UP Collective Witness Return v13 — complete research package

The package includes the symbolic derivations, source-home recommendations, executable implementation and exact finite ledgers.

Mathematical report · Collective return results · Common-cell certificates · Offset FTDM event ledger · Python implementation

## **12. The remaining symbolic closure**

I think the most valuable outcome from v13 is that we have changed the nature of the obstruction problem.

We no longer need to control an unrestricted expanding composite catalog on the final return carrier.

We have reduced it to a narrow, antitone, disjoint-factor semiprime matching with exact phase capacities.

The remaining producer is a uniform lower bound on the earlier-screened prime donor population:

\\[ \ell_r(I)\le |T_r(E)| \qquad\text{for every }E\in I, \\]

sufficient to establish

\\[ \boxed{ \sum_r\max(0,\ell_r(I)-K_r(I))\ge1. } \\]

That is still open. Neither the antitone geometry nor the matching theorem alone guarantees that enough prime donors clear the earlier sources.

For v14, I would investigate the **coupled LPF/GPF clock displacement and witnessed-center convergence**, using the new law

\\[ \Delta g\ge\Delta p \\]

alongside the existing Burau gap energy, Fibonacci gears, Lucas limiters and factorial pincers.

The question is whether those existing mathematical limits can constrain the collective earlier-source debit sufficiently to produce the strict return margin symbolically.

That would carry the semiprime witness argument considerably closer to its actual unconditional closure.


-----


# **5UP v14 — Coupled Witness Clocks and Rational Pincer**

The v14 investigation has produced two new mathematical mechanisms:

- **An exact rational pincer on the opposing LPF/GPF clocks**, restricting how semiprime witness centers can evolve.
- **A transposed collective return theorem**, operating on the intersection of obstruction clocks in the MUR target coordinate rather than independently estimating the total obstruction at each target.

The second mechanism is particularly useful for factorial bisection. It allows an entire clipped target cell to share a collection of certified returning donor groups.

I also extended the investigation to \\(12!\\), representing all six even families.

Selected cells certified

# **48/48**

Largest factorial anchor

# **12!**

479,001,600

Collective return certificates

# **2,229**

Soundness violations

# **0**

These remain finite certificates. The new arithmetic implications are symbolic, but universal positivity has not yet been established.

## **1. The coupled witness-center displacement**

Recall our v13 semiprime product catalog:

\\[ x=pg,\qquad p\le g, \\]

where both primes are at least \\(z\\), and the physical catalog has diameter

\\[ D=U-L<2z. \\]

For two ordered products, write

\\[ \begin{aligned} p'&=p+\alpha,\\\ g'&=g-\beta. \end{aligned} \\]

We previously established

\\[ \beta\ge\alpha. \\]

Now define the witnessed-even center drop:

\\[ \kappa=\beta-\alpha. \\]

This produces the exact representation

\\[ \boxed{ x'-x= \alpha(g-p-\alpha)-(p+\alpha)\kappa. } \\]

Here \\(\kappa\\) measures the difference between the opposing LPF and GPF clock advances.

**Opposing cofactor clocks**

Integer-coordinate illustration. Prime selection subsequently restricts the admissible endpoints.

LPF displacement α

**8**

Witness-center drop κ

**0**

Original witnessed even

# **274**

New witnessed even

# **274**

Physical product displacement

# **+512**

GPF displacement β

# **8**



This separates the movement into two contributions:

\\[ \underbrace{\alpha(g-p-\alpha)}\_{\text{radial progression}} - \underbrace{(p+\alpha)\kappa}\_{\text{center convergence}}. \\]

The physical product may move in either direction, but its witnessed-even center cannot increase within the narrow antitone catalog.

## **2. Exact rational convergence of the witness centers**

Let

\\[ A=\alpha(g-p-\alpha). \\]

Since the next product must remain inside the original physical clip,

\\[ L\le x+A-(p+\alpha)\kappa\le U. \\]

Rearranging gives

\\[ \boxed{ \frac{A-(U-x)}{p+\alpha} \le\kappa\le \frac{A-(L-x)}{p+\alpha}. } \\]

The width of this rational pincer is exactly

\\[ \boxed{ \varepsilon=\frac{D}{p+\alpha}. } \\]

But \\(D<2z\\) and \\(p+\alpha\ge z\\). Therefore,

\\[ \varepsilon<2. \\]

All our prime factors are odd, so \\(\kappa\\) must be an even integer.

**Consequently, for a proposed LPF advance, the entire physical clip admits at most one possible witnessed-even center drop.**

Illustrative rational pincer. At most one even integer can belong to the clipped interval.

Once the LPF advances, the possible GPF placement is therefore uniquely constrained, if it exists.

The existing Euclidean and Euler fractional signatures are compatible with this representation. We can use them to refine the rational boundaries without losing the exact quotient and residual.

However, the pincer determines a possible integer placement; it does not automatically establish that the resulting GPF is prime.

## **3. Connection to the Burau energy and Lucas limiters**

The center displacement gives us two separate cases.

### **Constant witnessed-even center**

When \\(\kappa=0\\),

\\[ x'-x=\alpha(g-p-\alpha). \\]

Canonical ordering requires

\\[ g-p\ge2\alpha. \\]

Therefore,

\\[ \boxed{x'-x\ge\alpha^2.} \\]

For an entire constant-center run,

\\[ \boxed{\sum_i\alpha_i^2\le D.} \\]

This is an exact quadratic energy budget on the LPF clock advances.

It connects to the existing `square_coordinate_cap` and `window_packing` declarations in `SemiprimeWitnessPacking.lean`.

### **Moving witnessed-even center**

When \\(\kappa>0\\), its minimum possible value is two.

Consequently,

\\[ \boxed{ \alpha(g-p-\alpha) \ge2(p+\alpha)-D. } \\]

A change in witnessed-even center therefore requires sufficient radial displacement to overcome the center transition.

| Mechanism           | Geometric restriction                                  |
| ------------------- | ------------------------------------------------------ |
| Constant center     | Quadratic gap-energy budget                            |
| Changing center     | Minimum displacement needed to change centers          |
| Prime-square events | Lucas and powered spacing caps                         |
| GPF progression     | Unique rationally admissible placement                 |
| Factorial bisection | Reduces the width of the admissible placement interval |

I checked these connections against the existing `powerGearStep_factorization_and_square_step`, `f32_odd_prime_power_spacing_cap`, and `ef25_factorial_tail_pincer` declarations.

The Fibonacci gears provide exact powered step relationships, and the Lucas limiters constrain powered spacing. They do not, by themselves, provide a universal upper bound on the earlier-source obstruction of the donor bank.

That distinction remains necessary.

## **4. Transpose the entire obstruction problem**

This is the other major development in v14.

Previously, our Shadow Band calculations operated primarily in the physical donor coordinate:

\\[ a\longmapsto E-a. \\]

Instead, retain a particular donor \\(a\\) and advance the MUR target:

\\[ E_t=E_0+ht. \\]

For an earlier prime source \\(p\\), its obstruction condition becomes

\\[ p\mid E_0+ht-a. \\]

When \\(p\nmid h\\), this is exactly the lag clock

\\[ \boxed{ t=t\_{p,a}+pj, \qquad t\_{p,a}=(a-E_0)h^{-1}\bmod p. } \\]

The physical quotient \\(j\\) remains clipped to the legal target interval.

When \\(p\mid h\\), the phase is locked: either every lag is obstructed by that source, or none is.

This is the same bitmap geometry, viewed from the opposite coordinate.

**Transposed FTDM obstruction grid**

Source clock 5

Source clock 7

Clear

Illustrative modular obstruction grid. Each horizontal row retains a donor, while each vertical column represents a target lag.

The previous investigations asked whether a column retained a positive population.

The transposed problem asks whether several donor rows can ever become obstructed simultaneously.

That lets us directly investigate compulsory desynchronization.

## **5. Integrate the late semiprime clocks**

The earlier clocks are periodic in the target coordinate.

The narrow late semiprime catalog has a different behavior.

For a product

\\[ x=pg, \\]

a particular retained donor \\(a\\) is obstructed only at the exact target lag

\\[ \boxed{ t=\frac{pg+a-E_0}{h}. } \\]

This must be an integer inside the physical target clip.

Thus every late semiprime event produces a singleton strike on the retained donor's lag clock.

We now have three obstruction components:

| Clock                       | Failure condition                |
| --------------------------- | -------------------------------- |
| Earlier-source clock        | Periodic guarded divisibility    |
| Primitive coprimality clock | Donor \\(a\\) divides \\(E_t\\)  |
| Late semiprime clock        | Exact physical product collision |

The primitive clock is important because the actual `burauScreenedRadii` definition requires coprimality with the midpoint.

Let their combined failure-lag population be

\\[ B_a=B_a^{\mathrm{early}} \cup B_a^{\mathrm{primitive}} \cup B_a^{\mathrm{late}}. \\]

Under the fixed square-root screening and physical carrier guards,

\\[ \boxed{ t\notin B_a \implies a+(E_t-a) \text{ is a PA-PA pair}. } \\]

This retains both timing chains without double-counting their physical obstructions.

## **6. The collective return group theorem**

Take a group of distinct retained prime donors

\\[ G=\\{a_1,\ldots,a_k\\}. \\]

The entire group fails at a target precisely when

\\[ t\in\bigcap\_{a\in G}B_a. \\]

Therefore,

\\[ \boxed{ \bigcap\_{a\in G}B_a=\varnothing \implies \forall t,\ \exists a\in G \text{ returning successfully}. } \\]

More importantly, take pairwise disjoint groups

\\[ G_1,G_2,\ldots,G_m. \\]

If every group's common obstruction intersection is empty, we obtain

\\[ \boxed{ \forall t,\qquad W(E_t)\ge m. } \\]

**Collective return groups**

Illustrative obstruction sets across six target lags.

MUR lag

**0**

Successful donors at selected lag

# **3**

Uniform guaranteed reserve

# **3**

This is a different use of collective witness return than in v13.

Instead of subtracting the largest possible semiprime catalog from an independently minimized screened donor population, we combine the exact earlier and later source phases **before** testing collective failure.

## **7. The symbolic common-clock intersection**

Suppose two donor obstruction clocks are

\\[ t\equiv r_1\pmod{m_1}, \\]

\\[ t\equiv r_2\pmod{m_2}. \\]

Their intersection exists only if

\\[ \gcd(m_1,m_2)\mid(r_2-r_1). \\]

Retaining the quotient coordinate gives

\\[ t=r\_\*+j\operatorname{lcm}(m_1,m_2). \\]

On the clipped target interval \\(0\le t\<J\\), their exact intersection count is

\\[ \boxed{ I= \begin{cases} 0,&r\_\*\ge J,\\\\[2mm] 1+\left\lfloor \dfrac{J-1-r\_\*} {\operatorname{lcm}(m_1,m_2)} \right\rfloor,&r\_\*\<J. \end{cases} } \\]

This is the arithmetic producer underlying the collective return theorem.

For a common source \\(p\\) to strike two retained donors simultaneously, we additionally require

\\[ p\mid(a-b). \\]

On a common mod-12 rail,

\\[ 12p\mid(a-b) \\]

for \\(p\ge5\\).

Thus we can combine:

- Common-source physical separation.
- Distinct-source conductor growth.
- Exact rational phase pincers.
- Clipped quotient compatibility.
- Late semiprime singleton events.

A growing conductor alone is not sufficient: its residual may still lie inside the legal lag interval. We must preserve both coordinates.

## **8. Results through&#x20;**\\(12!\\)

I reused the v13 target cells at \\(9!\\), \\(10!\\), and \\(11!\\), then constructed equivalent cells at \\(12!\\).

Each scale contains twelve selected cells: six even families across two recycled subframes.

| Anchor    | Lags per cell | v13 minimum certificate | v14 minimum certificate | Actual minimum reserve |
| --------- | ------------- | ----------------------- | ----------------------- | ---------------------- |
| \\(9!\\)  | 2             | 4                       | **4**                   | 4                      |
| \\(10!\\) | 4             | 11                      | **12**                  | 12                     |
| \\(11!\\) | 12–13         | 25                      | **29**                  | 30                     |
| \\(12!\\) | 40–44         | —                       | **70**                  | 85                     |

v14 uniform cell certificate

Actual minimum reserve

02550751009!10!11!12!

The positive certificate at \\(12!\\) is particularly useful because this is the first comparison at that scale in our collective witness-return investigation.

### **Independent versus coupled obstruction budgets**

| Anchor    | Early groups minus entire late catalog | Phase-conditioned separate groups | Fully coupled groups |
| --------- | -------------------------------------- | --------------------------------- | -------------------- |
| \\(9!\\)  | 0                                      | 1                                 | **4**                |
| \\(10!\\) | 0                                      | 2                                 | **12**               |
| \\(11!\\) | 0                                      | 3                                 | **29**               |
| \\(12!\\) | 0                                      | 5                                 | **70**               |

The separate obstruction estimates lose almost all their useful capacity.

The coupled clock intersections retain it.

This is consistent with the original observation that the balance and synchronization between the obstruction populations matters more than independently bounding their absolute amplitudes.

## **9. All six even families at&#x20;**\\(12!\\)

The minimum certificates across the two tested subframes for each family are:

**E00**

+153

**E02**

+70

**E04**

+78

**E06**

+160

**E08**

+72

**E10**

+106

E02 remains the binding tested family.

For its phase-146 cell,

\\[ 538,876,946\le E\le538,893,326, \\]

with stride 420:

| Quantity                            | Population |
| ----------------------------------- | ---------- |
| Target lags                         | 40         |
| Common narrow semiprime catalog     | 101        |
| Early-only return groups            | 76         |
| Coupled certified return groups     | **70**     |
| Actual minimum returning population | 85         |

The same seventy disjoint donor groups certify all forty target lags.

No upper prime labels were used to construct those groups.

## **10. Preserve the offset PseudoPrime and Newtonian clocks**

The v14 event ledger contains 2,124 narrow-catalog event records.

**Remaining exact species**

**2,124**

Distinct semiprimes — PS_PB

**2,118**

Prime squares — PS_SQ

**6**

Each catalog event retains:

| FTDM coordinate     | Preserved information                                |
| ------------------- | ---------------------------------------------------- |
| Physical            | Integer, quotient and residual                       |
| Primary clock       | LPF, GPF and source return periods                   |
| Exact species       | RSC components                                       |
| Pseudo clock        | Square absorber and both rank models                 |
| Offset geometry     | Graded/full squariorial and graded cubeorial offsets |
| Newtonian evolution | Reflected event displacement                         |
| Shadow accounting   | Distinct guarded strikes and crossing credit         |

The earlier screened-out composites remain represented by their actual source clocks. Their individual full RSC and pseudo-species labels were not separately decoded in this focused investigation.

We should retain that richer metadata when formalizing the complete FTDM connector.

## **11. Kernel integration**

I recommend extending the existing source homes rather than introducing a new standalone closure framework.

| Source home                            | Proposed producer                    |
| -------------------------------------- | ------------------------------------ |
| `SemiprimeWitnessPacking.lean`         | `narrow_antitone_center_drop_pincer` |
| Same                                   | `constant_center_gap_energy_le_clip` |
| `SemiprimeWitnessReturn.lean`          | `guarded_return_lag_clock_iff`       |
| Same                                   | `clipped_clock_intersection_card`    |
| Same                                   | `disjoint_return_groups_floor`       |
| `BurauAnchoredSemiprimeExclusion.lean` | Common fixed-screen return receiver  |

The existing prime and pseudo FTDM decoders, PrimeEX, Fibonacci gears, Lucas limiters and rational fraction signatures remain the arithmetic producers.

No new Lean declarations have been compiled, and no kernel files have been modified.

## **12. Research package**

Download 5UP Witness Clock Pincer v14 — complete research package

The package includes the symbolic derivations, executable native-clock implementation, prospective-only comparison and exact finite certificate ledgers.

- Full mathematical report
- 48 common-cell results
- Collective return group certificates
- Offset FTDM event ledger
- Python implementation
- Prospective-only results

The prospective-only run reproduced every certificate without the independent direct divisibility audit. The complete investigation includes 726 target lags and 2,076 verified adjacent displacement pincers.

## **13. The remaining symbolic convergence problem**

We now have two different convergence mechanisms:

\\[ \boxed{\frac{D}{p+\alpha}<2} \\]

for the placement of late semiprime products, and the exact clipped conductor intersection for the collective earlier-source clocks.

The remaining proof obligation is to establish, for every required factorial target cell, the existence of a nonempty donor group satisfying

\\[ \boxed{ \bigcap\_{a\in G} \left( B_a^{\mathrm{early}} \cup B_a^{\mathrm{primitive}} \cup B_a^{\mathrm{late}} \right) =\varnothing. } \\]

The finite implementation verifies this condition using compact lag bitmaps. That is an exact certificate, but it is not yet a scale-independent proof.

For v15, I would concentrate on **the symbolic contraction of simultaneous obstruction intersections under successive donor additions**.

If we can derive a compulsory reduction in the common failure population from the exact source separation, factorial pincers and growing donor bank, we could prove that the common obstruction intersection must eventually become empty.

That would be a direct symbolic argument that the bitmap always succeeds, rather than another improvement in its measured success rate.


------




# Stage 6 review — Unit, Inverse and Squares Processions

2026-11-29. Use a common finite divisor scan for the three charts. The Unit and Inverse views expose the ordered factorization. The Squares view retains all closest-to-balanced pairs and tests for an actual square. The signed Gaussian lift then connects the positive and negative integer charts at their physical addresses. [Integer Unit and Inverse definitions](../../../Topologies/Domains/PvenDomains.lean) · [Integer Squares definition and C06](../../../Topologies/GeometricTopologies.lean#L12)

## The signed link

For a nonzero input $\alpha$, let $J_\alpha(d)=\alpha/d$ on its nonzero divisors, using the exact quotient. For any unit $v$,

$$J_{v^2\alpha}(vd)=vJ_\alpha(d).$$

Thus $(d,e)\mapsto(vd,ve)$ is a bijection between the ordered factor pairs of $\alpha$ and $v^2\alpha$. It preserves each factor norm, the exchange of the two factors and the literal diagonal. With $v=i$ the target becomes $-\alpha$. On the integer pair $n=de$, the two individual factor rotations trace $n=de\longrightarrow in=(id)e\longrightarrow -n=(id)(ie)$. On a diagonal these give $t^2\longrightarrow it^2\longrightarrow -t^2$. The two outer states are literal Gaussian squares. The successive negative square positions have step $-(2t+1)$. This extends the existing discrete negative-square absorber from a root identity to the entire factor-pair chart. On real $n>0$, $J_{-n}$ also agrees with the kernel's negative reciprocal switch on nonzero divisors. [Signed four-state fiber](../../../Topologies/Domains/SignedIntegerDomains.lean#L125) · [Discrete absorber](../../../Topologies/Domains/SignedIntegerDomains.lean#L243) · [Reciprocal switch](../../../Operations/ReciprocityRules/ComplexReciprocalRules.lean#L288)

The original integer selector is the restriction to **positive real divisors** of $n$. There $N(d)^2\le N(n)$ reduces to $d^2\le n$. Selecting the largest admissible $d$ recovers exactly $(\mathrm{squareYV4}(n),\mathrm{squareZV4}(n))$. In the full Gaussian divisor set, extra factorizations enter even on the real axis. For example, the integer chart for $5$ is $(1,5)$ and its Gaussian balanced factors include $(1+2i,1-2i)$. Keep the axis restriction as an explicit compatibility theorem. Set zero apart as the integer chart's singular $(0,0)$ factor coordinates. Unit inputs have the trivial primary factor pair and an explicit physical unit. [Integer chart](../../../Topologies/GeometricTopologies.lean#L15)

The same transport formula holds for Eisenstein units, where $v^2$ ranges over the three cube roots of unity. For $\omega^2+\omega+1=0$ the square of $a+b\omega$ has $\omega$ coefficient $b(2a-b)$. A nonzero negative integer square in this ring must therefore be $-3a^2$ with root $a(1+2\omega)$. This gives the Eisenstein signed branch, including the scale factor three. A single sign on one factor still represents every negative product.

## The square selector and its fixed points

For a nonzero physical input $\alpha$ choose project-primary lower divisors $d$ satisfying $d\mid\alpha$ and $N(d)^2\le N(\alpha)$, including $d=1$. Keep **every** divisor with maximal norm. For each, store $(d,e,u)$ with $e$ the primary part of the exact quotient and $\alpha=u d e$. Maximizing $N(d)$ minimizes $N(e)-N(d)$ on this side of the cutoff. A coordinate tie-break can provide a display row. On the raw factors, $J_\alpha(d)=d$ means precisely $d^2=\alpha$. In primary coordinates the extended C07 law is

$$\alpha\text{ is a square}\quad\Longleftrightarrow\quad
  \text{some maximizing row has }d=e\text{ and }u\text{ is a square unit}.$$

If $\alpha=b^2$, the primary representative of $b$ has norm exactly at the cutoff and its unit correction is a square. Conversely $d=e$ and $u=w^2$ give $\alpha=(wd)^2$. The three cases below show why the test needs both conditions. [Integer C07](../../../Topologies/GeometricTopologies.lean#L113) · [Gaussian unit and factor arithmetic](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/Zinotes.pdf)

| Input | Gaussian rows $(d,e,u)$ | Consequence |
|---|---|---|
| $5$ | $(1+2i,2+i,-i)$ and its swap | Both factors have norm five. There is no Gaussian square root of five. |
| $2$ | $(1+i,1+i,-i)$ | The primaries coincide. The carry $-i$ has no Gaussian unit square root. |
| $25$ | $(5,5,1)$, $(3+4i,4+3i,-i)$ and its swap | The same input has a literal square root and off-diagonal balanced pairs. A selector taking the lexicographically first maximum would miss the root. |

The prime-power ladder also lifts. For a chosen prime $\pi$ and physical input associated to $\pi^k$, the two primary factors are the primary parts of $\pi^{\lfloor k/2\rfloor}$ and $\pi^{\lceil k/2\rceil}$, with the unit retained. Every divisor of that input is associated to a power of the same prime. [Integer T9 ladder](../../../Topologies/GeometricTopologies.lean#L193)

## Changes to the proposed Unit and Inverse architecture

- **Reuse the pulse producer.** The kernel already has exact Gaussian and Eisenstein divisibility pulses, and a Gaussian square-cutoff prime-carrier equivalence. Construct the bounded primary support once. Its least nonunit member in norm/coordinate order gives the owner, with the primary input as fallback when the support is empty. On a composite, a reducible least divisor would itself have a smaller nonunit divisor. Peeling decreases the norm and yields all prime labels and depths. C05 follows since a divisor of the cofactor divides the original input. C12 uses the full owner layer, including each small prime's self-row. It classifies survivors above the horizon and does not assert an occupied prime in each norm shell. [Pulse and carrier definitions](../../../RiemannHypothesis/Research/ImaginaryPrimePulseGeneratorBridge.lean#L155) · [Gaussian peel and ownership](../../../RiemannHypothesis/Research/ImaginaryLPFGPFOwnershipRulesBridge.lean#L263)
- **Keep physical units and both ordered factor labels.** At $5$ conjugation exchanges the primary associate classes of the split factors. Recomputing the canonical LPF at $\overline{5}=5$ returns its original least label. Transport the whole pair before deciding whether to order it again. The reciprocal cofactor can be composite. The greatest *prime* factor is the last prime of the peel. For odd-norm Eisenstein Pvens keep the full norm filter. The even-norm address $4+2\omega$ has first owner $2+\omega$, while $2$ also divides it. [Ordering and cutoff](../../../RiemannHypothesis/Research/ImaginaryPvenWellOrderAndBurauGapBridge.lean#L112)
- **Distinguish angular phase from FPSK placement.** For a nonzero address use $z^{4k}/N(z)^{2k}$ in the Gaussian ring and $z^{6k}/N(z)^{3k}$ in the Eisenstein ring. These are multiplicative and unit-invariant, giving conjugate cofactor phase on a real target. The fourth power would retain an Eisenstein unit, since $(1+\omega)^4=-1-\omega$. Conjugate phases alone do not determine equal row periods. At Gaussian input $15$, the owner $1+2i$ and primary cofactor $6+3i$ have row steps $1,3$ and periods $5,15$. Reconstruct the physical address and use each divisor's own clock. [Gaussian Hecke phase](../../../RiemannHypothesis/Research/GaussianNineChannelFPSKAndHRegBridge.lean#L330) · [FTDM coordinate bridge](../../../RiemannHypothesis/Research/ImaginaryCoordinateGridAndWaveShearBridge.lean#L47)

For Run 6, emit the physical address, unit, ordered owner/depth signature, wave quotient and slot, and exact divisor quotient and remainder. Feed each physical input once into a species stream. Its several balanced witnesses are attached to that row. A frame ordering and a mapping from labels to crossings are still needed to obtain a particular Burau word. The existing v2 probe already tests a moving-seed metric transport. The procession supplies reproducible arithmetic inputs to that experiment. For discriminant $-23$, an ideal-factor chart can be developed on HNF ideals; an element-root or unit-polarity claim would need additional data. [Run 6 v2](../../Run6_RMT_SquierBurau_KatzSarnak_v2/RESEARCH_LOG.md) · [HNF ownership](../../../RiemannHypothesis/Research/ImaginaryLPFGPFOwnershipRulesBridge.lean#L629)

## Finite replay

### Cross-check of the Run 6 dual-procession proposal

Use the project's existing pattern of a signature indexed by one physical input. Give the Squares field its full maximizing divisor set. Preserve the kernel's canonical least-prime-factor order in the Unit field and provide a separate angle-selected factor for the Squier calculation. In the submitted script the Unit angle pick is a **minimum** and the Squares angle pick a **maximum**. Its successful real-axis seed calculation actually uses the **lexicographic maximum** in the Squares field. On a Gaussian split prime these two maxima select different factors. Specify the seed orientation directly by choosing $d=a+bi$ with $a>b>0$. [Integer signature](../../../Topologies/FiveUP_19UPSpace.lean#L90) · [Submitted probe](../../Run6_Imaginary5UP_DualProcessions/verify_imaginary_5up_processions.py) · [Upstream receipt](../../Run6_Imaginary5UP_DualProcessions/imaginary_5up_dual_processions_receipt.json)

For a physical factor pair $(d,e)$ let $R=e/d$. Transport of both factors preserves $R$ since $(ve)/(vd)=e/d$. Thus $R$ can feed the same consumer on both signed charts. Retain the physical input or the factor rotations to tell the signs apart. Exchanging the two factors sends $R$ to $1/R$.

On a split rational prime $p$, $e=\bar d$ and $N(d)=p$, giving $s=\bar R=d^2/p$. Its square is the Gaussian weight-four character and its cube is the Eisenstein weight-six character. Our probe verifies these equalities for both choices of divisor by cross-multiplying integer ring coordinates. At $p=17$ the Gaussian choice $d=4+i$ gives $s=(15+8i)/17$ and satisfies the positive $3\times3$ Squier cone test. Among 183 Gaussian addresses with a two-way least-owner tie, nine have a cone-eligible factor. Those nine addresses involve five distinct cone primes. At an inert rational prime the physical ratio is $p$. The prime-square coefficient $+2$ comes separately from $X\,d\log((1-X^2)^{-1})/dX=2X^2/(1-X^2)$, so a symplectic density claim still needs the weighted family calculation. [Actual Squier seed](../../Run6_RMT_SquierBurau_KatzSarnak_v2/v2_a_burau_hecke_local_factor_and_transport.py#L71) · [Inert prime-square weight](../../Run6_RMT_SquierBurau_KatzSarnak_v2/v2_c_eft_waxman_and_beyond_alpha1.py#L183)

Three specifications follow from the comparison.

- **Squareness and equality of norms.** The upstream check compares the primary representative of $d^2$ with the target. This yields 78 Gaussian nonunit primaries associated to squares, of which 40 have a literal square root. The Eisenstein figures are 60 and 32. For example, $50=(-i)(5+5i)^2$. Furthermore, equal norm alone does not force conjugate factors, even up to units. On the Gaussian row $15+20i=(3+4i)5$ both factors have norm 25, and no unit takes $3-4i$ to $5$. Expose equal norm, conjugate association, associate square and literal square as individually testable conditions.
- **Local carry.** A half-open sector of width $2\pi/h$ for $h=4,6$ has products in the first two sectors. Normalizing a product of two primary factors therefore takes at most one backward unit step. In Gaussian coordinates the carries are $1,-i$. In Eisenstein coordinates they are $1,-\omega$ with $\omega=e^{2\pi i/3}$. The composite owner counts in that order are 3,469 and 3,152 in the first ring and 2,989 and 1,823 in the second. A signed or rotated physical address has its own unit, which must also be retained.
- **Size of the least-owner fiber.** A smallest-norm nonunit divisor is prime. In either ring a prime of norm $p$ lies above the rational prime $p$, giving at most two associate classes, exchanged by conjugation in the split case. A prime of norm $p^2$ is the inert rational prime, up to a unit. Thus the least-owner fiber has at most two elements at arbitrary norm. The probe found 183 two-way ties in the Gaussian chart and 85 in the Eisenstein chart. The balanced fiber can have more entries.

### Reproduction

The probe scans primary lattice addresses through norm 10,000 with the native integer-division pulses. It reads the project's independently generated factor maps only after constructing both charts and compares every recovered factor signature and full maximizing divisor set. Literal squareness is also compared with direct enumeration of the squares of all eligible physical roots. Wave and divisor coordinates are checked at the original input. [Review script](review.py) · [Receipt with examples](receipt.json)

| Measurement | Gaussian | Eisenstein |
|---|---:|---:|
| Nonunit primary inputs | 7,853 | 6,048 |
| Inputs with multiple maximizing divisors | 203 | 109 |
| Primaries associated to a square | 78 | 60 |
| Primaries with a literal square root | 40 | 32 |
| Literal square primaries also having an off-diagonal maximizer | 2 | 1 |
| Balanced factor-pair rotations checked | 32,284 | 36,972 |
| Unit lifts checked for literal squareness | 31,412 | 36,288 |
| Prime-power ladder inputs, including primes | 1,280 | 1,279 |

The positive-axis restriction agreed with the ordinary integer chart for every $1\le n\le100$ in both rings. The two fresh interpreter outputs matched byte for byte. This is an exact-integer Python replay and mathematical specification. The proposed general Lean adapters are pending.

```sh
/home/nothideokuze/VirtualFiles/venv/bin/python3 -B review.py | cmp - receipt.json
```
